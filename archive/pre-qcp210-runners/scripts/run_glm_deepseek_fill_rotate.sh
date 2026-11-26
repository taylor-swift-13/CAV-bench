#!/usr/bin/env bash
# Fill missing Claude-harness GLM-5.2 and DeepSeek-V4-Pro primary-task runs.
# Exactly one task runs at a time.  The Ark key changes after every attempt and
# the next-key position is persisted so launcher restarts preserve rotation.
set -uo pipefail

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
CAV_ROOT="$(cd "$ROOT/../.." && pwd)"
PROFILE_CONFIG="${ARK_PROFILE_CONFIG:-$ROOT/config/ark_api/profiles.json}"
DATASET="${DATASET:-humaneval}"
TIMEOUT="${TIMEOUT:-5400}"
RETRY_DELAY_SECONDS="${RETRY_DELAY_SECONDS:-30}"
IDLE_DELAY_SECONDS="${IDLE_DELAY_SECONDS:-5}"

STATE_FILE="${STATE_FILE:-$ROOT/output/glm_deepseek_fill_rotate.state}"
STOP_FILE="${STOP_FILE:-$ROOT/output/stop_glm_deepseek_fill_rotate.flag}"
LOCK_FILE="${LOCK_FILE:-$ROOT/output/.glm_deepseek_fill_rotate.lock}"
PID_FILE="${PID_FILE:-$ROOT/output/glm_deepseek_fill_rotate.pid}"

read -r -a ARK_KEYS <<< "${ARK_KEY_LIST:-1 5 6 7 8}"

# Keep the two models interleaved across all three benchmark splits.  Completed
# targets are skipped, so after GLM's two missing tasks finish the same loop
# naturally continues with only DeepSeek work.
TARGETS=(
  "main|$CAV_ROOT/main/CAV-bench|deepseek-v4-pro"
  "main|$CAV_ROOT/main/CAV-bench|glm-5.2"
  "2.0.3|$CAV_ROOT/2.0.3/CAV-bench|deepseek-v4-pro"
  "2.0.3|$CAV_ROOT/2.0.3/CAV-bench|glm-5.2"
  "2.0.4|$CAV_ROOT/2.0.4/CAV-bench|deepseek-v4-pro"
  "2.0.4|$CAV_ROOT/2.0.4/CAV-bench|glm-5.2"
)

mkdir -p "$ROOT/output"
exec 9>"$LOCK_FILE"
if ! flock -n 9; then
  echo "[$(date '+%F %T %z')] another GLM/DeepSeek fill launcher is active"
  exit 1
fi
printf '%s\n' "$$" > "$PID_FILE"
trap 'rm -f "$PID_FILE"' EXIT

result_dir() {
  local split_root="$1"
  local model="$2"
  printf '%s/results/claude/%s/api\n' "$split_root" "$model"
}

next_missing_problem() {
  local split_root="$1"
  local model="$2"
  local results problem
  results="$(result_dir "$split_root" "$model")"
  while IFS= read -r problem; do
    if ! find "$results" -maxdepth 3 -type f \
      -path "*/verify_*_${problem}/logs/metrics.md" -print -quit 2>/dev/null \
      | grep -q .; then
      printf '%s\n' "$problem"
      return 0
    fi
  done < <(
    find "$split_root/input/$DATASET" -maxdepth 1 -type f -name '*.c' -printf '%f\n' \
      | sed 's/\.c$//' \
      | sort
  )
  return 1
}

completed_count() {
  local split_root="$1"
  local model="$2"
  local results
  results="$(result_dir "$split_root" "$model")"
  find "$results" -mindepth 1 -maxdepth 1 -type d -name 'verify_*' -printf '%f\n' 2>/dev/null \
    | sed -nE 's/^.*_(p[0-9]{3}_.*)$/\1/p' \
    | sort -u \
    | wc -l
}

profile_for() {
  local model="$1"
  local key="$2"
  if [[ "$model" == "deepseek-v4-pro" ]]; then
    if [[ "$key" == "6" ]]; then
      # Key 6 is stored under its GLM profile.  The coding endpoint also serves
      # DeepSeek when batch_safe_verify receives the explicit model override.
      printf '%s\n' "ark-6-glm"
    else
      printf 'ark-%s-deepseek\n' "$key"
    fi
  else
    printf 'ark-%s-glm\n' "$key"
  fi
}

key_index=0
target_index=0
if [[ -f "$STATE_FILE" ]]; then
  read -r saved_key_index saved_target_index < "$STATE_FILE" || true
  if [[ "${saved_key_index:-}" =~ ^[0-9]+$ ]]; then
    key_index=$((saved_key_index % ${#ARK_KEYS[@]}))
  fi
  if [[ "${saved_target_index:-}" =~ ^[0-9]+$ ]]; then
    target_index=$((saved_target_index % ${#TARGETS[@]}))
  fi
fi

echo "[$(date '+%F %T %z')] START timeout=$TIMEOUT keys=${ARK_KEYS[*]} key_index=$key_index target_index=$target_index"

while [[ ! -f "$STOP_FILE" ]]; do
  selected_split=""
  selected_root=""
  selected_model=""
  selected_problem=""

  for ((offset = 0; offset < ${#TARGETS[@]}; offset++)); do
    index=$(((target_index + offset) % ${#TARGETS[@]}))
    IFS='|' read -r split split_root model <<< "${TARGETS[$index]}"
    if problem="$(next_missing_problem "$split_root" "$model")"; then
      selected_split="$split"
      selected_root="$split_root"
      selected_model="$model"
      selected_problem="$problem"
      target_index=$(((index + 1) % ${#TARGETS[@]}))
      break
    fi
  done

  if [[ -z "$selected_problem" ]]; then
    echo "[$(date '+%F %T %z')] COMPLETE all requested GLM/DeepSeek runs are present"
    exit 0
  fi

  key="${ARK_KEYS[$key_index]}"
  key_index=$(((key_index + 1) % ${#ARK_KEYS[@]}))
  profile="$(profile_for "$selected_model" "$key")"
  printf '%s %s\n' "$key_index" "$target_index" > "$STATE_FILE"

  extra_args=()
  if [[ "$selected_model" == "deepseek-v4-pro" && "$key" == "6" ]]; then
    extra_args+=(--model deepseek-v4-pro)
  fi

  safe_split="${selected_split//./_}"
  echo "[$(date '+%F %T %z')] ATTEMPT split=$selected_split model=$selected_model problem=$selected_problem ark_key=$key profile=$profile completed=$(completed_count "$selected_root" "$selected_model")"
  ARK_PROFILE_CONFIG="$PROFILE_CONFIG" \
  MAX_PROBLEMS=1 MAX_FAST_RETRIES=0 QUOTA_SLEEP_SECONDS=1 \
  BATCH_LOG_SUFFIX="${safe_split}_${selected_problem}" \
  LOCK_LABEL="fill_${selected_model}_${safe_split}" \
    "$selected_root/scripts/batch_safe_verify.sh" \
      --dataset "$DATASET" \
      --timeout "$TIMEOUT" \
      "${extra_args[@]}" \
      "$profile" "$selected_problem"
  rc=$?
  echo "[$(date '+%F %T %z')] ATTEMPT_DONE split=$selected_split model=$selected_model problem=$selected_problem ark_key=$key rc=$rc next_key=${ARK_KEYS[$key_index]}"

  if [[ "$rc" -eq 0 ]]; then
    sleep "$IDLE_DELAY_SECONDS"
  else
    sleep "$RETRY_DELAY_SECONDS"
  fi
done

echo "[$(date '+%F %T %z')] STOP stop_file=$STOP_FILE"
