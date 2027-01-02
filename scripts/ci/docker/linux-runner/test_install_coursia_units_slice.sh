#!/usr/bin/env bash
# Test sans machine cible : install-coursia-units.sh gere correctement une
# slice (*.slice) sans [Install] -- `enable` ne doit JAMAIS etre tente sur
# une slice, et l'assertion A3 doit se satisfaire de `is-active` seul.
#
# Bug vise (#19440, review Hermes du 06/10) : avant le fix, le script
# (1) appelait `systemctl enable --now coursia-ci.slice` -- refuse par
# systemd (« The unit files have no [Install] section »), ce qui faisait
# sortir le script en `die` AVANT la verification A3 ; (2) meme sans le
# die, `is-enabled` rendait `static` pour la slice et l'assertion A3
# sortait en code 2 garanti.
#
# Le test monte un mini-persist/ qui imite le layout reel (persist/ai-01/
# pour les services machine, persist/ a la racine pour la slice et le
# daemon.json) et un stub systemctl qui rend les valeurs documentees.
# Si le fix est correct, le script sort en 0 sans jamais tenter
# `enable --now` sur la slice.

set -uo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"

TEST_DIR="/tmp/install-coursia-units-test-$$"
mkdir -p "$TEST_DIR/bin" "$TEST_DIR/persist/ai-01/coursia-runner.service.d"
RESULTS="$TEST_DIR/results"
: > "$RESULTS"
ok() { echo "  PASS: $1"; echo "PASS $1" >> "$RESULTS"; }
ko() { echo "  FAIL: $1"; echo "FAIL $1" >> "$RESULTS"; }

# Fixture : un service avec [Install] (reference pour le bon chemin) et une
# slice sans [Install] (le cas vise par le fix #19440). Layout fidele au
# reel : services de ai-01 sous persist/ai-01/, slice et daemon.json sous
# persist/ directement.

# Services ai-01 (avec [Install])
cat > "$TEST_DIR/persist/ai-01/coursia-runner.service" <<'UNIT'
[Unit]
Description=fixture runner service

[Service]
ExecStart=/bin/true

[Install]
WantedBy=multi-user.target
UNIT

cat > "$TEST_DIR/persist/ai-01/coursia-runner-start.sh" <<'SH'
#!/usr/bin/env bash
exit 0
SH
chmod +x "$TEST_DIR/persist/ai-01/coursia-runner-start.sh"

cat > "$TEST_DIR/persist/ai-01/coursia-waiters.service" <<'UNIT'
[Unit]
Description=fixture waiters service

[Service]
ExecStart=/bin/true

[Install]
WantedBy=multi-user.target
UNIT

cat > "$TEST_DIR/persist/coursia-waiters-start.sh" <<'SH'
#!/usr/bin/env bash
exit 0
SH
chmod +x "$TEST_DIR/persist/coursia-waiters-start.sh"

# Drop-in minimal (juste la presence compte). L'inventaire ai-01 de
# install-coursia-units.sh porte les TROIS drop-ins de la leg d'execution
# (10-sizing, 40-scale-14, 50-cap-10) : un fichier manquant ferait sortir
# l'installateur en ABANDON avant meme la verification A3.
cat > "$TEST_DIR/persist/ai-01/coursia-runner.service.d/10-sizing.conf" <<'CONF'
[Service]
CPUQuota=200%
CONF
cat > "$TEST_DIR/persist/ai-01/coursia-runner.service.d/40-scale-14.conf" <<'CONF'
[Service]
CPUQuota=200%
CONF
cat > "$TEST_DIR/persist/ai-01/coursia-runner.service.d/50-cap-10.conf" <<'CONF'
[Service]
CPUQuota=200%
CONF

# Slice SANS [Install] -- c'est precisement le cas teste.
cat > "$TEST_DIR/persist/coursia-ci.slice" <<'UNIT'
[Unit]
Description=fixture slice (test sans machine cible -- pas d'[Install] par construction)

[Slice]
CPUQuota=100%
UNIT

# daemon.json minimal
printf '{\n  "cgroup-parent": "coursia-ci.slice"\n}\n' > "$TEST_DIR/persist/daemon.json"

# Stub systemctl : rend les valeurs documentees pour les unites du test, et
# JOURNALISE chaque appel dans $SYSTEMCTL_LOG. La trace sert de preuve :
# `enable --now coursia-ci.slice` ne doit JAMAIS apparaitre.
cat > "$TEST_DIR/bin/systemctl" <<'STUB'
#!/usr/bin/env bash
echo "$*" >> "${SYSTEMCTL_LOG:-/tmp/icc-systemctl.log}"
# `is-enabled` : la slice rend `static` (pas d'[Install]), les services rendent `enabled`.
if [ "$1" = "is-enabled" ]; then
  case "$2" in
    coursia-ci.slice)        printf 'static\n'; exit 0 ;;
    coursia-runner.service|coursia-waiters.service) printf 'enabled\n'; exit 0 ;;
    *) printf 'disabled\n'; exit 0 ;;
  esac
fi
# `is-active` : tout est `active` (start reussi plus haut).
if [ "$1" = "is-active" ]; then
  case "$2" in
    coursia-ci.slice|coursia-runner.service|coursia-waiters.service) printf 'active\n'; exit 0 ;;
    *) printf 'inactive\n'; exit 0 ;;
  esac
fi
# `enable --now` : OK pour les services, REFUSE pour les slices (ce qu'aurait
# fait systemd sur la machine cible). Le bug vise consistait a appeler ce
# chemin pour les slices -- le test echoue si la trace le revele.
if [ "$1" = "enable" ] && [ "$2" = "--now" ]; then
  case "$3" in
    coursia-ci.slice)
      echo "Failed to enable unit: Unit file $3 has no [Install] section" >&2
      exit 1
      ;;
    coursia-runner.service|coursia-waiters.service) exit 0 ;;
    *) exit 0 ;;
  esac
fi
# `start` : OK partout.
if [ "$1" = "start" ]; then exit 0; fi
# `daemon-reload` : OK.
if [ "$1" = "daemon-reload" ]; then exit 0; fi
# `cat` : lecture de l'unite effective -- le CONTROLE FINAL du mode reel.
# Trois etats pilotes par ICC_TEST_CAT : `sain` (defaut ; unite lisible, sans
# ExecStart numerique), `fail` (systemctl en echec : la lecture n'a pas eu
# lieu) et `vide` (page vide sans erreur). Sans ce branch, le stub tombait
# dans le `exit 0` final sans rien imprimer -- c'est-a-dire l'etat `vide`.
if [ "$1" = "cat" ]; then
  case "${ICC_TEST_CAT:-sain}" in
    fail)
      echo "System has not been booted with systemd (PID 1). Can't operate." >&2
      exit 1
      ;;
    vide) exit 0 ;;
    *)
      printf '[Unit]\nDescription=fixture runner service\n\n[Service]\nExecStart=/bin/true\n\n[Install]\nWantedBy=multi-user.target\n'
      exit 0
      ;;
  esac
fi
exit 0
STUB
chmod +x "$TEST_DIR/bin/systemctl"

# Stub install(1) : simule l'installation reussie. (Le test ne tourne pas
# en root, donc le VRAI install(1) refuserait.)
cat > "$TEST_DIR/bin/install" <<'STUB'
#!/usr/bin/env bash
echo "install $*" >> "${INSTALL_LOG:-/tmp/icc-install.log}"
exit 0
STUB
chmod +x "$TEST_DIR/bin/install"

# Stub id(1) : faire croire au script qu'il est root (le die racine sinon).
cat > "$TEST_DIR/bin/id" <<'STUB'
#!/usr/bin/env bash
if [ "$1" = "-u" ]; then printf '0\n'; else printf 'uid=0(root) gid=0(root) groups=0(root)\n'; fi
STUB
chmod +x "$TEST_DIR/bin/id"

# Stub hostname : forcer ai-01 (la machine ou le bug se manifeste -- po-2024
# n'a pas de slice dans son inventaire, cf. L122-128 du script).
cat > "$TEST_DIR/bin/hostname" <<'STUB'
#!/usr/bin/env bash
printf 'myia-ai-01\n'
STUB
chmod +x "$TEST_DIR/bin/hostname"

# COURSIA_REPO_DIR : on pointe sur un depot qui contient le sous-arbre
# `scripts/ci/docker/linux-runner/persist/` (la fixture ci-dessus).
DEPO_FAKE="$TEST_DIR/depo"
mkdir -p "$DEPO_FAKE/scripts/ci/docker/linux-runner"
ln -s "$TEST_DIR/persist" "$DEPO_FAKE/scripts/ci/docker/linux-runner/persist"

export SYSTEMCTL_LOG="$TEST_DIR/systemctl.log"
export INSTALL_LOG="$TEST_DIR/install.log"
: > "$SYSTEMCTL_LOG"
: > "$INSTALL_LOG"

export PATH="$TEST_DIR/bin:$PATH"
export COURSIA_REPO_DIR="$DEPO_FAKE"

# On execute le script SANS --dry-run : le dry-run shunte `enable --now`,
# et le bug ne se manifeste qu'a l'execution reelle. Le stub systemctl rend
# l'environnement testable. `bash -e` attrape un die.
#
# HERMETICITE : le script ecrit sous /etc/systemd/system/ et /etc/docker/ --
# des chemins ABSOLUS, qu'aucune variable ne detourne. Tel quel, le test lit
# donc l'etat REEL de la machine : sur un poste ou les unites sont deja
# installees (po-2028, po-2024), le script trouve une cible divergente, refuse
# d'ecraser sans COURSIA_INSTALL_FORCE=1 (die, cf. l.228) et sort en rc=1,
# alors qu'il passe sur un poste ou /etc/systemd/system/ n'en porte aucune.
# Le resultat mesurait donc la machine, pas le fix #19440.
# On execute une copie dont les deux racines sont redirigees sous $TEST_DIR :
# le test ne lit plus rien du systeme. Aucune ecriture reelle n'est possible --
# `install(1)` est deja remplace par un stub qui ne fait que journaliser.
SCRIPT_ISO="$TEST_DIR/install-coursia-units-iso.sh"
sed -e "s#/etc/systemd/system#$TEST_DIR/root/etc/systemd/system#g" \
    -e "s#/etc/docker#$TEST_DIR/root/etc/docker#g" \
    -e "s#/usr/local/bin#$TEST_DIR/root/usr/local/bin#g" \
    "$SCRIPT_DIR/install-coursia-units.sh" > "$SCRIPT_ISO"
chmod +x "$SCRIPT_ISO"

echo "Test : install-coursia-units.sh gere une slice sans [Install] (#19440)"
(
  rc=0
  bash -e "$SCRIPT_ISO" --machine ai-01 \
    >"$TEST_DIR/out.log" 2>"$TEST_DIR/err.log" || rc=$?
  echo "rc=$rc"
) > "$TEST_DIR/run.log" 2>&1
run_rc="$(grep -m1 '^rc=' "$TEST_DIR/run.log" | sed 's/rc=//')"

# Assertion 1 : le script sort en code 0.
if [ "$run_rc" = "0" ]; then
  ok "script sort en rc=0 sur slice sans [Install]"
else
  ko "script sorti en rc=$run_rc (le bug #19440 est-il toujours la ?)"
  echo "  -- run.log --"; sed 's/^/    /' "$TEST_DIR/run.log"
fi

# Assertion 2 : `enable --now coursia-ci.slice` n'a JAMAIS ete appele.
# (Le fix doit exclure la slice du pattern enable ; si elle apparait dans la
# trace, soit le fix n'est pas applique, soit le stub est mal cable.)
if grep -q 'enable --now coursia-ci.slice' "$SYSTEMCTL_LOG"; then
  ko "enable --now coursia-ci.slice APPELE -- le fix ne couvre pas le pattern enable"
else
  ok "enable --now coursia-ci.slice JAMAIS appele (slice exclue du pattern)"
fi

# Assertion 3 : `enable --now` a ete appele pour les services (le fix ne
# doit pas les sur-exclure).
if grep -q 'enable --now coursia-runner.service' "$SYSTEMCTL_LOG" \
   && grep -q 'enable --now coursia-waiters.service' "$SYSTEMCTL_LOG"; then
  ok "enable --now appele pour les 2 services (services non touches par le fix)"
else
  ko "enable --now services MANQUANT -- le fix a sur-exclu"
fi

# Assertion 4 : la verification A3 declare la slice `active` (le `is-active`
# seul suffit apres le fix). Note : la log() du script ecrit sur stderr
# (cf. `printf ... >&2` en tete du script), donc la trace A3 vit dans
# $TEST_DIR/err.log, pas dans out.log.
if grep -q 'coursia-ci.slice  is-active=active' "$TEST_DIR/err.log"; then
  ok "verification A3 : slice verifiee via is-active seul (comportement attendu)"
else
  ko "A3 ne reconnait pas la slice comme active (rc=$run_rc)"
fi

# Assertion 5 : la verification A3 declare les services `enabled` ET `active`.
if grep -q 'coursia-runner.service  is-enabled=enabled  is-active=active' "$TEST_DIR/err.log" \
   && grep -q 'coursia-waiters.service  is-enabled=enabled  is-active=active' "$TEST_DIR/err.log"; then
  ok "verification A3 : services valides via is-enabled + is-active"
else
  ko "A3 ne valide pas les services (rc=$run_rc)"
fi

# Assertion 6 : la trace ne contient pas de `die` ni de refus.
if grep -q 'ABANDON' "$TEST_DIR/run.log"; then
  ko "le journal contient un ABANDON (le fix n'a pas tenu)"
else
  ok "aucun ABANDON dans le journal"
fi

# Assertion 7 (temoin positif du bloc qui suit) : unite lisible, le script va
# jusqu'au bout, `systemctl restart docker.service` compris. Sans ce temoin,
# l'absence du restart dans les cas illisibles ne prouverait rien.
if grep -q 'restart docker.service' "$SYSTEMCTL_LOG"; then
  ok "unite lisible : le script va jusqu'au systemctl restart docker.service"
else
  ko "temoin positif absent : pas de restart docker.service dans la trace de la passe saine"
fi

# --- controle final de l'unite effective : une unite ILLISIBLE arrete tout --
# Le controle final du mode reel lit `systemctl cat coursia-runner.service`.
# Jusqu'ici le stub n'avait PAS de branch `cat` : il tombait dans le `exit 0`
# final sans rien imprimer, et le script acceptait cette lecture VIDE comme
# "aucune ExecStart numerique" -- le test passait vert sur une unite que
# personne n'avait lue, et le script continuait jusqu'au restart de docker.
# Une lecture qui echoue (`fail`) et une page vide (`vide`) ne sont pas des
# mesures : dans les deux cas le script doit s'arreter AU controle, apres la
# pose (daemon-reload journalise) et AVANT le `systemctl restart docker.service`.
run_iso() {
  # $1 = valeur de ICC_TEST_CAT ; journalise dans run-$1.log, err-$1.log
  local tag="$1" rc=0
  : > "$SYSTEMCTL_LOG"
  ICC_TEST_CAT="$tag" bash -e "$SCRIPT_ISO" --machine ai-01 \
    >"$TEST_DIR/out-$tag.log" 2>"$TEST_DIR/err-$tag.log" || rc=$?
  printf 'rc=%s\n' "$rc" > "$TEST_DIR/run-$tag.log"
}

run_iso fail
rc_fail="$(sed 's/rc=//' "$TEST_DIR/run-fail.log")"
if [ "$rc_fail" = "1" ]; then
  ok "unite illisible (systemctl en echec) : le script s'arrete en rc=1"
else
  ko "unite illisible (systemctl en echec) : le script a continue (rc=$rc_fail)"
fi
if grep -q 'unite EFFECTIVE ILLISIBLE' "$TEST_DIR/err-fail.log" \
   && grep -q "Can't operate" "$TEST_DIR/err-fail.log"; then
  ok "unite illisible (systemctl en echec) : l'abandon nomme la cause et porte le mot de systemctl"
else
  ko "unite illisible (systemctl en echec) : l'abandon ne nomme pas la cause"
fi
if grep -q 'daemon-reload' "$SYSTEMCTL_LOG"; then
  ok "unite illisible (systemctl en echec) : la pose a eu lieu avant le controle (daemon-reload journalise)"
else
  ko "unite illisible (systemctl en echec) : le script s'est arrete avant la pose"
fi
if grep -q 'restart docker.service' "$SYSTEMCTL_LOG"; then
  ko "unite illisible (systemctl en echec) : systemctl restart docker.service APPELE apres un controle sans lecture"
else
  ok "unite illisible (systemctl en echec) : restart docker.service JAMAIS appele"
fi

run_iso vide
rc_vide="$(sed 's/rc=//' "$TEST_DIR/run-vide.log")"
if [ "$rc_vide" = "1" ]; then
  ok "unite illisible (lecture vide) : le script s'arrete en rc=1"
else
  ko "unite illisible (lecture vide) : le script a continue (rc=$rc_vide)"
fi
if grep -q 'unite EFFECTIVE ILLISIBLE' "$TEST_DIR/err-vide.log" \
   && grep -q 'lecture vide' "$TEST_DIR/err-vide.log"; then
  ok "unite illisible (lecture vide) : l'abandon nomme la cause (ILLISIBLE, lecture vide)"
else
  ko "unite illisible (lecture vide) : l'abandon ne nomme pas la cause"
fi
if grep -q 'daemon-reload' "$SYSTEMCTL_LOG"; then
  ok "unite illisible (lecture vide) : la pose a eu lieu avant le controle (daemon-reload journalise)"
else
  ko "unite illisible (lecture vide) : le script s'est arrete avant la pose"
fi
if grep -q 'restart docker.service' "$SYSTEMCTL_LOG"; then
  ko "unite illisible (lecture vide) : systemctl restart docker.service APPELE apres un controle sans lecture"
else
  ok "unite illisible (lecture vide) : restart docker.service JAMAIS appele"
fi

echo ""
echo "==="
PASS_COUNT="$(grep -c '^PASS' "$RESULTS" 2>/dev/null | tr -d '[:space:]' || echo 0)"
FAIL_COUNT="$(grep -c '^FAIL' "$RESULTS" 2>/dev/null | tr -d '[:space:]' || echo 0)"
PASS_COUNT="${PASS_COUNT:-0}"
FAIL_COUNT="${FAIL_COUNT:-0}"
echo "  $PASS_COUNT PASS / $FAIL_COUNT FAIL"
echo "==="

# Verdict agrégé : exit 0 si tout passe, exit 1 sinon. Le harnais CI agrege
# par le code de retour -- c'est le SEUL signal qu'il lit.
[ "$FAIL_COUNT" -eq 0 ]
