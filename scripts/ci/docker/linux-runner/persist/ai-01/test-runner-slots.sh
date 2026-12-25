#!/usr/bin/env bash
# Tests de la résolution des slots au démarrage du wrapper ai-01.
set -euo pipefail

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
WRAPPER="$ROOT/coursia-runner-start.sh"
UNIT="$ROOT/coursia-runner.service"
DROPINS=(
  "$ROOT/coursia-runner.service.d/10-sizing.conf"
  "$ROOT/coursia-runner.service.d/40-scale-14.conf"
  "$ROOT/coursia-runner.service.d/50-cap-10.conf"
)
TMP="$(mktemp -d)"
trap 'rm -rf "$TMP"' EXIT
REPO="$TMP/repo"
STATE="$TMP/state"
TRACE="$TMP/supervisor-args"
MASTER_ENV="$TMP/master.env"
mkdir -p "$REPO/scripts/ci/docker/linux-runner/persist" "$STATE"
printf 'GH_RUNNERS_ADMIN_TOKEN=unit-test-only\n' > "$MASTER_ENV"
printf '#!/usr/bin/env bash\nexit 0\n' > "$REPO/scripts/ci/docker/linux-runner/persist/link-guard-boot.sh"
printf '#!/usr/bin/env bash\nprintf "%%s\\n" "$*" >> "$TRACE_FILE"\n' > "$REPO/scripts/ci/docker/linux-runner/supervise.sh"
export TRACE_FILE="$TRACE"

run_wrapper() {
  local -a env_args=() wrapper_args=()
  while [ "$#" -gt 0 ]; do
    if [ "$1" = "--" ]; then
      shift
      wrapper_args=("$@")
      break
    fi
    env_args+=("$1")
    shift
  done
  env "${env_args[@]}" COURSIA_MASTER_ENV="$MASTER_ENV" COURSIA_REPO_DIR="$REPO" \
    COURSIA_RUNNER_STATE_DIR="$STATE" bash "$WRAPPER" "${wrapper_args[@]}"
}

: > "$TRACE"
run_wrapper -u COURSIA_RUNNER_SLOTS
[ "$(<"$TRACE")" = "start 1" ] || { printf 'default slot count failed: %s\n' "$(<"$TRACE")" >&2; exit 1; }

: > "$TRACE"
run_wrapper COURSIA_RUNNER_SLOTS=2
[ "$(<"$TRACE")" = "start 2" ] || { printf 'environment slot count failed: %s\n' "$(<"$TRACE")" >&2; exit 1; }

: > "$TRACE"
run_wrapper COURSIA_RUNNER_SLOTS=2 -- 1
[ "$(<"$TRACE")" = "start 1" ] || { printf 'explicit argument precedence failed: %s\n' "$(<"$TRACE")" >&2; exit 1; }

if run_wrapper COURSIA_RUNNER_SLOTS=3; then
  printf 'slot count above the ai-01 ceiling was accepted\n' >&2
  exit 1
else
  rc=$?
  [ "$rc" -eq 2 ] || { printf 'unexpected rejection code: %s\n' "$rc" >&2; exit 1; }
fi

for file in "$UNIT" "${DROPINS[@]}"; do
  if grep -Eq '^ExecStart=.*coursia-runner-start\.sh[[:space:]]+[0-9]+' "$file"; then
    printf 'fixed slot count remains in %s\n' "$file" >&2
    exit 1
  fi
done

grep -Eq '^ExecStart=/usr/local/bin/coursia-runner-start\.sh$' "$UNIT"
printf 'ai-01 runner slot tests passed\n'
