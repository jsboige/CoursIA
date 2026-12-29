#!/usr/bin/env bash
# Tests du plan de pose des cinq fichiers de la famille `start` ai-01.
#
# Ce script ne pose RIEN : il rend le plan lisible (`diff -u` des cinq
# fichiers, dans l'ordre wrapper -> unite -> drop-ins) et donne le controle
# final de l'unite effective (`--check-effective`). Les tests verifient donc
# deux choses : que le plan dit la verite, et que le geste n'a pas eu lieu.
#
# Les tests sont a la racine `scripts/ci/docker/linux-runner/` pour etre
# decouverts par le job `runner-script-tests` du workflow
# `bash-syntax-advisory.yml` (decouverte par `test_*.sh`).
#
# CONTROLE NEGATIF : un cas qui doit ECHOUER est present (source portant un
# ExecStart numerique, unite effective portant un ExecStart numerique). Sans
# eux, un script qui ne refuse jamais passerait vert.
set -uo pipefail

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
PERSIST="$ROOT/persist/ai-01"
POSE="$PERSIST/pose-runner-slots.sh"
[ -r "$POSE" ] || { printf 'FAIL: pose introuvable : %s\n' "$POSE" >&2; exit 1; }

TEST_DIR="/tmp/pose-runner-slots-$$"
trap 'rm -rf "$TEST_DIR"' EXIT
mkdir -p "$TEST_DIR/bin" "$TEST_DIR/root/etc/systemd/system/coursia-runner.service.d" \
         "$TEST_DIR/root/usr/local/bin" "$TEST_DIR/src"

RESULTS="$TEST_DIR/results"
: > "$RESULTS"
ok() { printf '  PASS: %s\n' "$1"; printf 'PASS %s\n' "$1" >> "$RESULTS"; }
ko() { printf '  FAIL: %s\n' "$1"; printf 'FAIL %s\n' "$1" >> "$RESULTS"; }

# --- fixtures ---------------------------------------------------------------
# Une cible « ancienne » : l'unite porte un ExecStart numerique, le wrapper
# existe deja. Le plan doit rendre le diff ET ne rien ecrire.
cat > "$TEST_DIR/root/usr/local/bin/coursia-runner-start.sh" <<'OLD'
#!/usr/bin/env bash
# ancienne version du wrapper
OLD
cat > "$TEST_DIR/root/etc/systemd/system/coursia-runner.service" <<'OLD'
[Unit]
Description=ancienne unite
[Service]
ExecStart=/usr/local/bin/coursia-runner-start.sh 14
[Install]
WantedBy=multi-user.target
OLD
for d in 10-sizing 40-scale-14 50-cap-10; do
  printf '# drop-in ancien\n' > "$TEST_DIR/root/etc/systemd/system/coursia-runner.service.d/$d.conf"
done

# Une source copiee, pour le cas negatif (ExecStart numerique).
cp -r "$PERSIST" "$TEST_DIR/src/persist"
sed -i 's#^ExecStart=.*#ExecStart=/usr/local/bin/coursia-runner-start.sh 14#' \
  "$TEST_DIR/src/persist/coursia-runner.service"

# --- cas 1 : le plan rend les cinq fichiers, dans l'ordre -------------------
out="$(COURSIA_POSE_ROOT="$TEST_DIR/root" bash "$POSE" --dry-run 2>&1)"
rc=$?
if [ "$rc" -eq 0 ]; then
  ok "cas 1 : --dry-run aboutit (rc=0)"
else
  ko "cas 1 : --dry-run a echoue (rc=$rc)"
fi

# `<<<` et non `printf | grep -q` : grep sort des la premiere ligne trouvee, printf
# recoit alors SIGPIPE et `pipefail` rend un faux echec.
for f in coursia-runner-start.sh coursia-runner.service 10-sizing.conf \
         40-scale-14.conf 50-cap-10.conf; do
  if grep -q -- "$f" <<< "$out"; then
    ok "cas 1 : le plan nomme $f"
  else
    ko "cas 1 : le plan ne nomme pas $f"
  fi
done

# Ordre de pose : le wrapper AVANT l'unite (sinon l'unite pointe un wrapper
# absent entre les deux gestes).
i_wrapper="$(printf '%s\n' "$out" | grep -n -- 'coursia-runner-start.sh ->' | head -1 | cut -d: -f1)"
i_unit="$(printf '%s\n' "$out" | grep -n -- 'coursia-runner.service ->' | head -1 | cut -d: -f1)"
if [ -n "$i_wrapper" ] && [ -n "$i_unit" ] && [ "$i_wrapper" -lt "$i_unit" ]; then
  ok "cas 1 : le wrapper est pose AVANT l'unite"
else
  ko "cas 1 : ordre de pose faux (wrapper=$i_wrapper unite=$i_unit)"
fi

# Le diff doit etre RENDU (c'est la demande du coordinateur) : un marqueur de
# diff unifie = une lignecommence par «--- » puis une par «+++ ».
if grep -qE '^--- ' <<< "$out" && grep -qE '^\+\+\+ ' <<< "$out"; then
  ok "cas 1 : le plan rend le diff -u de la cible"
else
  ko "cas 1 : le plan ne rend pas de diff unifie"
fi

# --- cas 2 : rien n'a ete ecrit ---------------------------------------------
sha_unit="$(sha256sum "$TEST_DIR/root/etc/systemd/system/coursia-runner.service" | awk '{print $1}')"
expected_sha="$sha_unit"
COURSIA_POSE_ROOT="$TEST_DIR/root" bash "$POSE" --dry-run >/dev/null 2>&1
after_unit="$(sha256sum "$TEST_DIR/root/etc/systemd/system/coursia-runner.service" | awk '{print $1}')"
if [ "$expected_sha" = "$after_unit" ]; then
  ok "cas 2 : la cible est inchangee apres le plan (rien n'a ete ecrit)"
else
  ko "cas 2 : la cible a CHANGE apres le plan -- le script ecrit"
fi
if [ -f "$TEST_DIR/root/etc/systemd/system/coursia-runner.service.d/10-sizing.conf" ] \
   && [ "$(cat "$TEST_DIR/root/etc/systemd/system/coursia-runner.service.d/10-sizing.conf")" = "# drop-in ancien" ]; then
  ok "cas 2 : le drop-in ancien est inchange"
else
  ko "cas 2 : le drop-in a ete ecrase"
fi

# --- cas 3 : une source portant un ExecStart numerique est REFUSEE ---------
out3="$(COURSIA_POSE_SRC="$TEST_DIR/src/persist" COURSIA_POSE_ROOT="$TEST_DIR/root" \
        bash "$POSE" --dry-run 2>&1)"
rc3=$?
if [ "$rc3" -ne 0 ]; then
  ok "cas 3 : le plan est refuse (rc=$rc3) quand une source porte un ExecStart numerique"
else
  ko "cas 3 : le plan a ACCEPTE une source portant un ExecStart numerique (rc=0)"
fi
if grep -q 'ExecStart numerique' <<< "$out3"; then
  ok "cas 3 : le refus nomme la cause (ExecStart numerique)"
else
  ko "cas 3 : le refus ne nomme pas la cause"
fi

# --- cas 4 : controle final de l'unite effective ----------------------------
mkdir -p "$TEST_DIR/bin"
cat > "$TEST_DIR/bin/systemctl" <<'STUB'
#!/usr/bin/env bash
printf '[Unit]\nDescription=unite\n[Service]\nExecStart=/usr/local/bin/coursia-runner-start.sh 14\n'
STUB
chmod +x "$TEST_DIR/bin/systemctl"
out4="$(PATH="$TEST_DIR/bin:$PATH" bash "$POSE" --check-effective 2>&1)"
rc4=$?
if [ "$rc4" -ne 0 ]; then
  ok "cas 4 : le controle final ECHOUE quand l'unite effective porte un ExecStart numerique (rc=$rc4)"
else
  ko "cas 4 : le controle final a ACCEPTE une unite effective numerique (rc=0)"
fi

cat > "$TEST_DIR/bin/systemctl" <<'STUB'
#!/usr/bin/env bash
printf '[Unit]\nDescription=unite\n[Service]\nExecStart=/usr/local/bin/coursia-runner-start.sh\n'
STUB
chmod +x "$TEST_DIR/bin/systemctl"
out5="$(PATH="$TEST_DIR/bin:$PATH" bash "$POSE" --check-effective 2>&1)"
rc5=$?
if [ "$rc5" -eq 0 ]; then
  ok "cas 5 : le controle final passe sur une unite effective sans ExecStart numerique"
else
  ko "cas 5 : le controle final a echoue a tort (rc=$rc5) : $out5"
fi

# --- verdict ----------------------------------------------------------------
failed="$(grep -c '^FAIL ' "$RESULTS" || true)"
passed="$(grep -c '^PASS ' "$RESULTS" || true)"
printf '%s ok, %s failed\n' "$passed" "$failed"
[ "$failed" -eq 0 ] || exit 1
printf 'pose-runner-slots tests passed\n'
