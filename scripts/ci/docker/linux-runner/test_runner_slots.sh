#!/usr/bin/env bash
# Tests de la résolution des slots au démarrage du wrapper ai-01.
#
# EMPLACEMENT : la racine `scripts/ci/docker/linux-runner/`, pas
# `persist/ai-01/`. Le job `runner-script-tests` du workflow
# `bash-syntax-advisory.yml` decouvre ses tests par
# `scripts/ci/docker/linux-runner/test_*.sh` : un nom porte un TIRET
# (`test-runner-slots.sh`) n'etait JAMAIS decouvert, et ce test ne tournait
# donc dans aucune CI -- sa protection etait imaginaire. Deplace ici le
# 2026-12-26 (review du coordinateur sur #34832, point 2).
set -euo pipefail

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
PERSIST="$ROOT/persist/ai-01"
WRAPPER="$PERSIST/coursia-runner-start.sh"
UNIT="$PERSIST/coursia-runner.service"
DROPINS=(
  "$PERSIST/coursia-runner.service.d/10-sizing.conf"
  "$PERSIST/coursia-runner.service.d/40-scale-14.conf"
  "$PERSIST/coursia-runner.service.d/50-cap-10.conf"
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
# Les deux faux doivent etre EXECUTABLES : le wrapper les lance (il les
# appelle par leur chemin), et un fichier sans bit d'execution echoue sur
# `Permission denied` -- le test passerait alors par un echec de wrapper,
# pas par une resolution de slots.
chmod +x "$REPO/scripts/ci/docker/linux-runner/persist/link-guard-boot.sh"
chmod +x "$REPO/scripts/ci/docker/linux-runner/supervise.sh"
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

# CONTROLE NEGATIF du plafond : un entier hors de la plage de bash. La forme
# (chiffres seulement) le laisse passer, et `[ N -gt 2 ]` y rend une erreur
# (code 2), que `if` lit comme « faux » -- le plafond etait saute pour les
# valeurs les plus eloignees de 2. Il doit etre refuse comme 3 : code 2, le
# plafond nomme, et le superviseur jamais lance.
: > "$TRACE"
rc=0
run_wrapper COURSIA_RUNNER_SLOTS=99999999999999999999 2>"$TMP/err-huge.txt" || rc=$?
[ "$rc" -eq 2 ] || { printf 'slot count beyond the bash integer range: rc=%s (supervisor args: %s)\n' "$rc" "$(<"$TRACE")" >&2; exit 1; }
grep -q 'au plus 2 slots' "$TMP/err-huge.txt" \
  || { printf 'the rejection of an out-of-range slot count does not name the ceiling\n' >&2; exit 1; }
[ ! -s "$TRACE" ] || { printf 'the supervisor was launched with an out-of-range slot count: %s\n' "$(<"$TRACE")" >&2; exit 1; }

for file in "$UNIT" "${DROPINS[@]}"; do
  if grep -Eq '^ExecStart=.*coursia-runner-start\.sh[[:space:]]+[0-9]+' "$file"; then
    printf 'fixed slot count remains in %s\n' "$file" >&2
    exit 1
  fi
done

grep -Eq '^ExecStart=/usr/local/bin/coursia-runner-start\.sh$' "$UNIT"
printf 'ai-01 runner slot tests passed\n'
