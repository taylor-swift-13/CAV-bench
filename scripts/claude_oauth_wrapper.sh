#!/usr/bin/env bash
set -euo pipefail

args=()
for arg in "$@"; do
  if [[ "$arg" == "--bare" ]]; then
    continue
  fi
  args+=("$arg")
done

exec claude "${args[@]}"
