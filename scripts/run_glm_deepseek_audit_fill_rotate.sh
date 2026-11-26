#!/usr/bin/env bash
# Audit-driven continuation for GLM-5.2 and DeepSeek-V4-Pro primary runs.
# Waits for the ordinary fill launcher, then force-reruns every task absent from
# the paper's strict audit.  Ark keys rotate after every individual task.
set -uo pipefail

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
CAV_ROOT="$(cd "$ROOT/../.." && pwd)"
PROFILE_CONFIG="${ARK_PROFILE_CONFIG:-$ROOT/config/ark_api/profiles.json}"
AUDIT_SCRIPT="${AUDIT_SCRIPT:-/home/yangfp/Overleaf/AAAI2027/scripts/collect_stats.py}"
DATASET="${DATASET:-humaneval}"
TIMEOUT="${TIMEOUT:-5400}"
MAX_AUDIT_CYCLES="${MAX_AUDIT_CYCLES:-3}"
STATE_FILE="${STATE_FILE:-$ROOT/output/glm_deepseek_fill_rotate.state}"
KEY_USAGE_STATE_FILE="${KEY_USAGE_STATE_FILE:-$ROOT/output/glm_deepseek_key_last_used.state}"
KEY_COOLDOWN_SECONDS="${KEY_COOLDOWN_SECONDS:-18000}"
STOP_FILE="${STOP_FILE:-$ROOT/output/stop_glm_deepseek_fill_rotate.flag}"
LOCK_FILE="${LOCK_FILE:-$ROOT/output/.glm_deepseek_fill_rotate.lock}"
PID_FILE="${PID_FILE:-$ROOT/output/glm_deepseek_audit_fill_rotate.pid}"

read -r -a ARK_KEYS <<< "${ARK_KEY_LIST:-1 5 6 7 8}"

mkdir -p "$ROOT/output"
printf '%s\n' "$$" > "$PID_FILE"
trap 'rm -f "$PID_FILE"' EXIT
exec 9>"$LOCK_FILE"
echo "[$(date '+%F %T %z')] WAIT for ordinary fill launcher"
flock 9

profile_for() {
  local model="$1" key="$2"
  if [[ "$model" == "deepseek-v4-pro" ]]; then
    if [[ "$key" == "6" ]]; then
      printf '%s\n' "ark-6-glm"
    else
      printf 'ark-%s-deepseek\n' "$key"
    fi
  else
    printf 'ark-%s-glm\n' "$key"
  fi
}

declare -A KEY_LAST_USED=()
if [[ -f "$KEY_USAGE_STATE_FILE" ]]; then
  while read -r saved_key saved_epoch; do
    if [[ "$saved_key" =~ ^[0-9]+$ && "$saved_epoch" =~ ^[0-9]+$ ]]; then
      KEY_LAST_USED["$saved_key"]="$saved_epoch"
    fi
  done < "$KEY_USAGE_STATE_FILE"
fi

save_key_usage_state() {
  local tmp key
  tmp="${KEY_USAGE_STATE_FILE}.tmp.$$"
  : > "$tmp"
  for key in "${ARK_KEYS[@]}"; do
    printf '%s %s\n' "$key" "${KEY_LAST_USED[$key]:-0}" >> "$tmp"
  done
  mv "$tmp" "$KEY_USAGE_STATE_FILE"
}

wait_for_next_key() {
  local now offset index key last ready soonest wait_seconds step
  while [[ ! -f "$STOP_FILE" ]]; do
    now="$(date +%s)"
    soonest=0
    for ((offset = 0; offset < ${#ARK_KEYS[@]}; offset++)); do
      index=$(((key_index + offset) % ${#ARK_KEYS[@]}))
      key="${ARK_KEYS[$index]}"
      last="${KEY_LAST_USED[$key]:-0}"
      ready=$((last + KEY_COOLDOWN_SECONDS))
      if [[ "$now" -ge "$ready" ]]; then
        SELECTED_KEY="$key"
        key_index=$(((index + 1) % ${#ARK_KEYS[@]}))
        return 0
      fi
      if [[ "$soonest" -eq 0 || "$ready" -lt "$soonest" ]]; then
        soonest="$ready"
      fi
    done

    wait_seconds=$((soonest - now))
    echo "[$(date '+%F %T %z')] KEY_WAIT no key is eligible; next eligibility in ${wait_seconds}s"
    while [[ "$wait_seconds" -gt 0 && ! -f "$STOP_FILE" ]]; do
      step=60
      [[ "$wait_seconds" -lt "$step" ]] && step="$wait_seconds"
      sleep "$step"
      wait_seconds=$((wait_seconds - step))
    done
  done
  return 1
}

load_audit_queue() {
  local queue_file
  queue_file="$(mktemp)"
  if ! python3 - "$CAV_ROOT" "$AUDIT_SCRIPT" > "$queue_file" <<'PY'
import importlib.util
import sys
from pathlib import Path

cav_root = Path(sys.argv[1])
audit_script = Path(sys.argv[2])
spec = importlib.util.spec_from_file_location("cav_fill_audit", audit_script)
if spec is None or spec.loader is None:
    raise SystemExit(f"cannot import {audit_script}")
audit = importlib.util.module_from_spec(spec)
sys.modules[spec.name] = audit
spec.loader.exec_module(audit)

targets = [
    ("main", cav_root / "main" / "CAV-bench", "deepseek-v4-pro"),
    ("main", cav_root / "main" / "CAV-bench", "glm-5.2"),
    ("2.0.3", cav_root / "2.0.3" / "CAV-bench", "deepseek-v4-pro"),
    ("2.0.3", cav_root / "2.0.3" / "CAV-bench", "glm-5.2"),
    ("2.0.4", cav_root / "2.0.4" / "CAV-bench", "deepseek-v4-pro"),
    ("2.0.4", cav_root / "2.0.4" / "CAV-bench", "glm-5.2"),
]
queues = []
for split, root, model in targets:
    tasks = audit.ground_truth_tasks(root)
    row = audit.summarize_config(
        "Claude Code", root / "results" / "claude" / model / "api", tasks, False
    )
    present = set(row.get("per_task", {})) if row else set()
    queues.append([split, root, model, sorted(set(tasks) - present)])

# Interleave model/split targets while preserving task order inside each target.
while any(queue for _split, _root, _model, queue in queues):
    for split, root, model, queue in queues:
        if queue:
            print(f"{split}|{root}|{model}|{queue.pop(0)}")
PY
  then
    rm -f "$queue_file"
    echo "[$(date '+%F %T %z')] audit queue generation failed" >&2
    return 1
  fi
  mapfile -t AUDIT_QUEUE < "$queue_file"
  rm -f "$queue_file"
}

key_index=0
if [[ -f "$STATE_FILE" ]]; then
  read -r saved_key_index _ < "$STATE_FILE" || true
  if [[ "${saved_key_index:-}" =~ ^[0-9]+$ ]]; then
    key_index=$((saved_key_index % ${#ARK_KEYS[@]}))
  fi
fi

echo "[$(date '+%F %T %z')] START strict-audit timeout=$TIMEOUT keys=${ARK_KEYS[*]} key_index=$key_index"

for ((cycle = 1; cycle <= MAX_AUDIT_CYCLES; cycle++)); do
  [[ -f "$STOP_FILE" ]] && break
  load_audit_queue || exit 1
  echo "[$(date '+%F %T %z')] AUDIT cycle=$cycle missing=${#AUDIT_QUEUE[@]}"
  if [[ ${#AUDIT_QUEUE[@]} -eq 0 ]]; then
    echo "[$(date '+%F %T %z')] COMPLETE strict audit has no missing GLM/DeepSeek tasks"
    exit 0
  fi

  for record in "${AUDIT_QUEUE[@]}"; do
    [[ -f "$STOP_FILE" ]] && break 2
    IFS='|' read -r split split_root model problem <<< "$record"
    wait_for_next_key || break 2
    key="$SELECTED_KEY"
    KEY_LAST_USED["$key"]="$(date +%s)"
    save_key_usage_state
    printf '%s 0\n' "$key_index" > "$STATE_FILE"
    profile="$(profile_for "$model" "$key")"
    extra_args=()
    if [[ "$model" == "deepseek-v4-pro" && "$key" == "6" ]]; then
      extra_args+=(--model deepseek-v4-pro)
    fi
    safe_split="${split//./_}"

    echo "[$(date '+%F %T %z')] ATTEMPT cycle=$cycle split=$split model=$model problem=$problem ark_key=$key profile=$profile"
    ARK_PROFILE_CONFIG="$PROFILE_CONFIG" \
    MAX_PROBLEMS=1 MAX_FAST_RETRIES=0 QUOTA_SLEEP_SECONDS=1 \
    BATCH_LOG_SUFFIX="audit_${safe_split}_${problem}" \
    LOCK_LABEL="audit_fill_${model}_${safe_split}" \
      "$split_root/scripts/batch_safe_verify.sh" \
        --dataset "$DATASET" --timeout "$TIMEOUT" --force \
        "${extra_args[@]}" "$profile" "$problem"
    rc=$?
    echo "[$(date '+%F %T %z')] ATTEMPT_DONE cycle=$cycle split=$split model=$model problem=$problem ark_key=$key rc=$rc next_key=${ARK_KEYS[$key_index]}"
  done
done

if [[ -f "$STOP_FILE" ]]; then
  echo "[$(date '+%F %T %z')] STOP stop_file=$STOP_FILE"
  exit 0
fi
echo "[$(date '+%F %T %z')] INCOMPLETE reached MAX_AUDIT_CYCLES=$MAX_AUDIT_CYCLES"
exit 1
