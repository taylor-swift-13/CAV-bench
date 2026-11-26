#!/usr/bin/env bash
# Fill the DeepSeek HumanEval result set for claude, codex, and opencode.
# Exactly one verify job runs at a time, and usable Ark keys rotate per attempt.
set -uo pipefail

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cd "$ROOT"

DATASET="${DATASET:-humaneval}"
TIMEOUT="${TIMEOUT:-5400}"
RETRY_DELAY_SECONDS="${RETRY_DELAY_SECONDS:-30}"
IDLE_DELAY_SECONDS="${IDLE_DELAY_SECONDS:-5}"
RESULTS_ROOT="${RESULTS_ROOT:-$ROOT/results}"
STOP_FILE="$ROOT/output/stop_deepseek_three_harness.flag"
LOCK_FILE="$ROOT/output/.deepseek_three_harness.lock"
PID_FILE="$ROOT/output/deepseek_three_harness.pid"

read -r -a HARNESSES <<< "${HARNESS_LIST:-claude codex opencode}"
# ark-2 is expired; ark-3 and ark-4 are excluded due to monthly usage.
read -r -a ARK_KEYS <<< "${ARK_KEY_LIST:-1 5 6 7 8}"

mkdir -p "$ROOT/output"
exec 9>"$LOCK_FILE"
if ! flock -n 9; then
  echo "[$(date '+%F %T %z')] another DeepSeek three-harness launcher is active"
  exit 1
fi
printf '%s\n' "$$" > "$PID_FILE"
trap 'rm -f "$PID_FILE"' EXIT

result_dir_for_harness() {
  printf '%s/%s/deepseek-v4-pro/api\n' "$RESULTS_ROOT" "$1"
}

next_missing_problem() {
  local harness="$1"
  local result_dir problem
  result_dir="$(result_dir_for_harness "$harness")"
  while IFS= read -r problem; do
    if ! find "$result_dir" -maxdepth 3 -type f \
      -path "*/verify_*_${problem}/logs/metrics.md" -print -quit 2>/dev/null \
      | grep -q .; then
      printf '%s\n' "$problem"
      return 0
    fi
  done < <(
    find "$ROOT/input/$DATASET" -maxdepth 1 -type f -name '*.c' -printf '%f\n' \
      | sed 's/\.c$//' \
      | sort
  )
  return 1
}

completed_count() {
  local harness="$1"
  local result_dir
  result_dir="$(result_dir_for_harness "$harness")"
  find "$result_dir" -mindepth 1 -maxdepth 1 -type d -name 'verify_*' -printf '%f\n' 2>/dev/null \
    | sed -nE 's/^.*_(p[0-9]{3}_.*)$/\1/p' \
    | sort -u \
    | wc -l
}

profile_for_key() {
  local key="$1"
  if [[ "$key" == "6" ]]; then
    # Key 6 is stored as a GLM profile, but its coding endpoint was also
    # verified to serve deepseek-v4-pro.
    printf '%s\n' "ark-6-glm"
  else
    printf 'ark-%s-deepseek\n' "$key"
  fi
}

config_for_attempt() {
  local harness="$1"
  local profile="$2"
  case "$harness" in
    claude) printf '%s\n' "$profile" ;;
    codex) printf 'codex-%s\n' "$profile" ;;
    opencode) printf 'opencode-%s\n' "$profile" ;;
  esac
}

echo "[$(date '+%F %T %z')] START dataset=$DATASET timeout=$TIMEOUT keys=${ARK_KEYS[*]} harnesses=${HARNESSES[*]}"

harness_index=0
key_index=0
while [[ ! -f "$STOP_FILE" ]]; do
  all_complete=1
  selected_harness=""
  selected_problem=""

  for ((offset = 0; offset < ${#HARNESSES[@]}; offset++)); do
    index=$(((harness_index + offset) % ${#HARNESSES[@]}))
    harness="${HARNESSES[$index]}"
    if problem="$(next_missing_problem "$harness")"; then
      selected_harness="$harness"
      selected_problem="$problem"
      harness_index=$(((index + 1) % ${#HARNESSES[@]}))
      all_complete=0
      break
    fi
  done

  if [[ "$all_complete" -eq 1 ]]; then
    echo "[$(date '+%F %T %z')] COMPLETE claude=$(completed_count claude) codex=$(completed_count codex) opencode=$(completed_count opencode)"
    exit 0
  fi

  key="${ARK_KEYS[$key_index]}"
  key_index=$(((key_index + 1) % ${#ARK_KEYS[@]}))
  profile="$(profile_for_key "$key")"
  config="$(config_for_attempt "$selected_harness" "$profile")"

  extra_args=()
  if [[ "$key" == "6" ]]; then
    extra_args+=(--model deepseek-v4-pro)
  fi

  echo "[$(date '+%F %T %z')] ATTEMPT harness=$selected_harness problem=$selected_problem ark_key=$key config=$config counts=claude:$(completed_count claude),codex:$(completed_count codex),opencode:$(completed_count opencode)"
  MAX_PROBLEMS=1 MAX_FAST_RETRIES=0 QUOTA_SLEEP_SECONDS=1 \
    "$ROOT/scripts/batch_safe_verify.sh" \
      --dataset "$DATASET" \
      --timeout "$TIMEOUT" \
      "${extra_args[@]}" \
      "$config" "$selected_problem"
  rc=$?
  echo "[$(date '+%F %T %z')] ATTEMPT_DONE harness=$selected_harness problem=$selected_problem ark_key=$key rc=$rc"

  if [[ "$rc" -eq 0 ]]; then
    sleep "$IDLE_DELAY_SECONDS"
  else
    sleep "$RETRY_DELAY_SECONDS"
  fi
done

echo "[$(date '+%F %T %z')] STOP stop_file=$STOP_FILE claude=$(completed_count claude) codex=$(completed_count codex) opencode=$(completed_count opencode)"
