#!/usr/bin/env bash
# install-coursia-units.sh -- installeur des unites systemd du superviseur CoursIA.
#
# Pourquoi ce fichier existe (#14846, A2 seconde moitie)
# ------------------------------------------------------
# L'installation des unites systemd du superviseur CoursIA n'etait codee
# nulle part dans le depot : les commandes ne vivaient qu'en prose commentee
# dans scripts/ci/docker/linux-runner/persist/README.md (vers l. 248-272 au
# moment de l'ecriture), et le deployement d'ai-01 rapporte par #14981 etait un
# `systemctl enable --now` tape a la main. Un operateur sur une machine neuve
# suivait la prose et tapait les commandes -- l'ecart etait muet.
#
# Ce script ferme cet ecart : il porte la totalite de la sequence dans un
# seul artefact executable, versionne et revisable en PR. Il est idempotent
# (un fichier byte-identique a la cible est laisse tel quel), il refuse un
# non-root (les unites vivent sous /etc/systemd/system/), il n'ecrase pas
# une cible differente sans le demander, et il termine par la verification
# A3 (`systemctl is-enabled` + `systemctl is-active`) qui etait jusqu'ici un
# geste manuel de la lane qui deploye.
#
# PERIMETRE (cf. persist/README.md, table l.13-32)
# -- ai-01  : coursia-runner (leg d'execution, label coursia-linux),
#             coursia-waiters (pool d'attente PR-gate, label coursia-waiter),
#             coursia-ci.slice (budget agrege) + daemon.json.
# -- po-2024: coursia-runner, coursia-lean (leg Lean, label coursia-lean).
# -- po-2028: coursia-runner (leg d'execution, label coursia-linux),
#             coursia-ci.slice (budget agrege des conteneurs) + le drop-in
#             docker qui epingle le daemon sur /var/run/docker-ce.sock,
#             et /etc/docker/daemon.json (cgroup-parent + log-driver).
#             Inventaire releve sur la machine le 2026-10-29 (pour cette
#             machine seule ; les autres gardent leurs propres listes).
#
# Ce script ne touche PAS a po-2026 (pas d'unite systemd ; voir
# persist/po-2026/README.md pour la chaine de cette machine).
#
# ACCEPTANCE (cf. #14846, commentaires 5988958968 et 6003441571)
# -- A2 premiere moitie : l'unite survit a un redemarrage, portee par
#    `Restart=always` + `WantedBy=multi-user.target` (livree par #14981 pour
#    ai-01, par ce script pour les clones frais).
# -- A2 seconde moitie  : installation portee par un script du depot. C'est
#    l'acceptance que ce fichier ferme.
# -- A3                 : `systemctl is-enabled` rend `enabled` pour chaque
#    unite installee ; `systemctl is-active` rend `active` apres demarrage.
#    Verifie par le script en fin de course ; un echec fait sortir en code 2.

set -uo pipefail

log() { printf '[install-coursia-units] %s\n' "$*" >&2; }
die() { printf '[install-coursia-units][ABANDON] %s\n' "$*" >&2; exit 1; }

usage() {
  cat <<'EOF'
Usage : install-coursia-units.sh [--machine ai-01|po-2024|po-2028] [--dry-run]

Detection automatique de la machine via le hostname court (myia-ai-01,
myia-po-2024, myia-po-2028). Forcer via --machine si la machine est videe de
son prefixe myia- ou si elle n'est pas listee.

Variables d'environnement reconnues :
  COURSIA_INSTALL_MACHINE  : force la machine cible (meme valeurs que --machine).
  COURSIA_REPO_DIR          : chemin du depot sur la machine. Defaut dependant
                              de la machine : /mnt/d/dev/CoursIA-2 sur po-2028
                              (workspace migre sur D: le 2026-10-27), /mnt/d/CoursIA
                              ailleurs.
  COURSIA_NO_DOCKER_RESTART : si definie, ne PAS lancer `systemctl restart
                              docker.service` (la cible docker-ce porte peut-etre
                              des conteneurs en vol ; voir persist/README.md l.264-270).
  COURSIA_INSTALL_FORCE     : si definie et non nulle, ecrase une cible dont
                              la sha256 differe de la source (defaut : refuser).

Codes de retour :
  0  : succes, toutes les unites demandees sont `enabled` et `active`.
  1  : abandon (prereq, fichier source manquant, refu root, etc.).
  2  : installation reussie mais verification A3 en echec (voir log).
EOF
}

# --- detection machine ------------------------------------------------------
detect_machine() {
  case "${HOSTNAME:-$(hostname)}" in
    myia-ai-01|ai-01)            printf 'ai-01\n' ;;
    myia-po-2024|po-2024)        printf 'po-2024\n' ;;
    myia-po-2028|po-2028)        printf 'po-2028\n' ;;
    *)                           printf '\n' ;;
  esac
}

icc_MACHINE="${COURSIA_INSTALL_MACHINE:-}"
icc_DRY_RUN=0
while [ $# -gt 0 ]; do
  case "$1" in
    --machine) icc_MACHINE="$2"; shift 2 ;;
    --dry-run) icc_DRY_RUN=1; shift ;;
    -h|--help) usage; exit 0 ;;
    *) die "option inconnue : $1 (essayez --help)" ;;
  esac
done

[ -n "$icc_MACHINE" ] || icc_MACHINE="$(detect_machine)"
[ -n "$icc_MACHINE" ] || die "machine non detectee (hostname=${HOSTNAME:-inconnu}) ; passez --machine ai-01|po-2024|po-2028"
case "$icc_MACHINE" in
  ai-01|po-2024|po-2028) ;;
  *) die "machine non supportee par ce script : $icc_MACHINE (visees : ai-01, po-2024, po-2028)" ;;
esac

# --- prereq -----------------------------------------------------------------
# La garde de privilege ne porte que sur le mode REEL (#23342). Le dry-run d'un
# geste UAC-touchant doit etre evaluable sans privilege : sinon l'operateur ouvre
# une fenetre d'elevation pour la seule lecture de ce que le script installerait,
# ce qui est exactement ce que la discipline de flotte interdit. L'evaluation
# sans privilege est sure par construction : les six sites d'ecriture du script
# (install x2 l.203/l.226, daemon-reload l.252, restart docker l.261, start slice
# l.269, enable --now l.287) portent tous `[ "$icc_DRY_RUN" -eq 1 ] ||`.
[ "$icc_DRY_RUN" -eq 1 ] || [ "$(id -u)" -eq 0 ] || die "root requis (installation sous /etc/systemd/system/ et /etc/docker/)"
command -v systemctl >/dev/null 2>&1 || die "systemctl absent (systemd requis sur la machine cible)"
command -v install    >/dev/null 2>&1 || die "install(1) absent (coreutils requis)"

# Le defaut depend de la machine : po-2028 a migre son workspace sur D: le
# 2026-10-27 (/mnt/d/dev/CoursIA-2), et /mnt/d/CoursIA n'y existe pas. Un
# defaut unique faisait echouer la garde `[ -d ... ]` sur cette machine pour
# une raison sans rapport avec le depot.
case "$icc_MACHINE" in
  po-2028) icc_REPO_DIR="${COURSIA_REPO_DIR:-/mnt/d/dev/CoursIA-2}" ;;
  *)       icc_REPO_DIR="${COURSIA_REPO_DIR:-/mnt/d/CoursIA}" ;;
esac
[ -d "$icc_REPO_DIR" ] || die "depot introuvable : $icc_REPO_DIR"
icc_PERSIST_DIR="$icc_REPO_DIR/scripts/ci/docker/linux-runner/persist"
[ -d "$icc_PERSIST_DIR" ] || die "persist/ introuvable : $icc_PERSIST_DIR"

# --- inventaire des unites selon machine ------------------------------------
# Format : "TARGET_PATH|SRC_REL_PATH|DESCRIPTION"
# (separateur '|' choisi pour eviter les collisions avec les espaces des chemins)
collect_units() {
  case "$icc_MACHINE" in
    ai-01)
      # ORDRE : le WRAPPER d'abord, puis l'unite, puis les drop-ins.
      #
      # Le nombre de slots ne vit plus dans un ExecStart (2026-12-25) : il
      # est lu par le wrapper dans COURSIA_RUNNER_SLOTS, avec un defaut
      # d'un slot et un plafond de 2. Les deux drop-ins de la famille
      # (40-scale-14.conf, 50-cap-10.conf) sont DANS l'inventaire : sur la
      # machine ils portaient encore un ExecStart numerique, et une pose qui
      # les omet laisse ce nombre en place -- c'est-a-dire un pool que la
      # machine a refuse de porter.
      #
      # Deux etats partiels sont dangereux, par lecture : wrapper neuf avec
      # un drop-in ancien (ExecStart=... 10) donne une unite failed et 0
      # slot ; unite neuve avec wrapper ancien (ARG="${1:-8}") donne 8 slots
      # sans plafond. L'ordre wrapper-d'abord et l'inventaire complet sont
      # la parade ; le controle final (ExecStart numerique residuel) est
      # plus bas.
      cat <<'LIST'
/usr/local/bin/coursia-runner-start.sh|persist/ai-01/coursia-runner-start.sh|wrapper de la leg d'execution
/etc/systemd/system/coursia-runner.service|persist/ai-01/coursia-runner.service|leg d'execution (label coursia-linux)
/etc/systemd/system/coursia-runner.service.d/10-sizing.conf|persist/ai-01/coursia-runner.service.d/10-sizing.conf|drop-in cgroup (CPU+memoire) de la leg d'execution
/etc/systemd/system/coursia-runner.service.d/40-scale-14.conf|persist/ai-01/coursia-runner.service.d/40-scale-14.conf|drop-in des budgets inter-familles de la leg d'execution
/etc/systemd/system/coursia-runner.service.d/50-cap-10.conf|persist/ai-01/coursia-runner.service.d/50-cap-10.conf|drop-in du plafond de jobs concurrents de la leg d'execution
/etc/systemd/system/coursia-waiters.service|persist/ai-01/coursia-waiters.service|pool d'attente PR-gate (label coursia-waiter)
/usr/local/bin/coursia-waiters-start.sh|persist/coursia-waiters-start.sh|wrapper du pool d'attente
/etc/systemd/system/coursia-ci.slice|persist/coursia-ci.slice|budget agrege des conteneurs
/etc/docker/daemon.json|persist/daemon.json|cgroup-parent docker-ce + log-driver local
LIST
      ;;
    po-2024)
      cat <<'LIST'
/etc/systemd/system/coursia-runner.service|persist/coursia-runner.service|leg d'execution (label coursia-linux)
/usr/local/bin/coursia-runner-start.sh|persist/coursia-runner-start.sh|wrapper de la leg d'execution
/etc/systemd/system/coursia-lean.service|persist/coursia-lean.service|leg Lean (label coursia-lean)
/usr/local/bin/coursia-lean-start.sh|persist/coursia-lean-start.sh|wrapper de la leg Lean
LIST
      ;;
    po-2028)
      # Releve sur la machine le 2026-10-29 : /etc/systemd/system/coursia-runner.service
      # (enabled), /etc/systemd/system/coursia-ci.slice (static),
      # /usr/local/bin/coursia-runner-start.sh (0755), le drop-in docker
      # /etc/systemd/system/docker.service.d/coursia-socket.conf et
      # /etc/docker/daemon.json (0644). Il n'existe AUCUN drop-in
      # coursia-runner.service.d/ sur cette machine.
      #
      # daemon.json fait partie de l'inventaire, et pas seulement de la
      # liste ai-01 : c'est lui qui porte `cgroup-parent: coursia-ci.slice`,
      # donc ce qui fait atterrir les conteneurs DANS la slice dont
      # supervise.sh lit le budget agrege. Sans lui, une machine
      # reconstruite installe la slice mais aucun conteneur n'y tombe, et
      # `supervise.sh` refuse au demarrage avec « budget agrege
      # coursia-ci.slice INTROUVABLE ou sans io.max » (supervise.sh:1335,
      # garde l.1308-1340). La source est une copie PROPRE A CETTE MACHINE
      # (`persist/po-2028/daemon.json`, sha256 8265130873c6...), et non le
      # `persist/daemon.json` generique d'ai-01 : les deux sont equivalents
      # en semantique mais pas byte-identiques (mise en forme de
      # `log-opts`), et la garde d'installation compare par sha256 — sourcer
      # le fichier d'ai-01 aurait rendu un DIFF permanent sur cette machine.
      # La copie est byte-identique au fichier en service (verifie le
      # 2026-10-29), donc l'installation rend SKIP et non DIFF.
      cat <<'LIST'
/etc/systemd/system/coursia-runner.service|persist/po-2028/coursia-runner.service|leg d'execution (label coursia-linux)
/usr/local/bin/coursia-runner-start.sh|persist/po-2028/coursia-runner-start.sh|wrapper de la leg d'execution
/etc/systemd/system/coursia-ci.slice|persist/po-2028/coursia-ci.slice|budget agrege des conteneurs
/etc/systemd/system/docker.service.d/coursia-socket.conf|persist/po-2028/coursia-socket.conf|drop-in docker-ce : socket epingle sur /var/run/docker-ce.sock
/etc/docker/daemon.json|persist/po-2028/daemon.json|cgroup-parent coursia-ci.slice + log-driver local
LIST
      ;;
  esac
}

# --- install d'un fichier avec garde byte-identite --------------------------
# Usage : icc_install_unit <target> <src_rel> <desc>
icc_install_unit() {
  local target="$1" src_rel="$2" desc="$3"
  # L'inventaire (collect_units) documente les chemins avec le prefixe
  # 'persist/' -- c'est le layout du depot. Mais icc_PERSIST_DIR inclut deja
  # le sous-arbre persist/, donc on retire le prefixe ici pour eviter le
  # chemin double `persist/persist/...`. Sans ca, la garde `[ -r "$src" ]`
  # echoue sur TOUTES les unites (meme avec --dry-run), et le script sort en
  # ABANDON avant la verification A3. (#14846, fixe par ce PR.)
  src_rel="${src_rel#persist/}"
  local src="$icc_PERSIST_DIR/$src_rel"

  [ -r "$src" ] || die "$src_rel introuvable dans le depot (machine=$icc_MACHINE)"

  local mode=0644
  case "$target" in
    /usr/local/bin/*|/usr/bin/*) mode=0755 ;;
  esac

  if [ ! -e "$target" ]; then
    log "INSTALL  $target  ($desc)"
    [ "$icc_DRY_RUN" -eq 1 ] || install -m "$mode" "$src" "$target"
    return 0
  fi

  local src_sha tgt_sha
  src_sha="$(sha256sum "$src" | awk '{print $1}')"
  tgt_sha="$(sha256sum "$target" | awk '{print $1}')"

  if [ "$src_sha" = "$tgt_sha" ]; then
    log "SKIP     $target  (byte-identique, sha256=${src_sha:0:12})"
    return 0
  fi

  log "DIFF     $target  ($desc)"
  log "  src    $src  sha256=${src_sha:0:12}"
  log "  cible  $target  sha256=${tgt_sha:0:12}"
  diff -u "$target" "$src" >&2 || true

  if [ "${COURSIA_INSTALL_FORCE:-0}" -ne 1 ]; then
    die "cible differente ; posez COURSIA_INSTALL_FORCE=1 pour ecraser, ou corrigez la divergence d'abord"
  fi

  log "OVERWRITE $target"
  [ "$icc_DRY_RUN" -eq 1 ] || install -m "$mode" "$src" "$target"
}

# --- routine principale -----------------------------------------------------
log "machine   = $icc_MACHINE"
log "depot     = $icc_REPO_DIR"
log "persist   = $icc_PERSIST_DIR"
[ "$icc_DRY_RUN" -eq 1 ] && log "mode      = DRY-RUN (aucune ecriture)"
log ""

icc_failed=0
while IFS='|' read -r icc_target icc_src_rel icc_desc; do
  [ -n "$icc_target" ] || continue
  if ! icc_install_unit "$icc_target" "$icc_src_rel" "$icc_desc"; then
    icc_failed=1
  fi
done < <(collect_units)

if [ "$icc_failed" -ne 0 ]; then
  die "au moins une installation a echoue"
fi

# --- daemon-reload ----------------------------------------------------------
# Necessaire apres tout ajout sous /etc/systemd/system/.
log ""
log "systemctl daemon-reload"
[ "$icc_DRY_RUN" -eq 1 ] || systemctl daemon-reload

# --- controle final : aucun ExecStart numerique -----------------------------
# Le nombre de slots vit dans COURSIA_RUNNER_SLOTS (defaut 1, plafond 2). Un
# ExecStart numerique le ressusciterait : soit l'unite demarre avec un
# effectif que le wrapper refuse (unite failed, 0 slot), soit le wrapper
# est ancien et repart a 8 slots SANS plafond. Les deux etats sont dangers,
# et le second est celui que la machine a refuse de porter.
#
# En mode REEL, le controle porte sur l'ETAT EFFECTIF, apres daemon-reload :
# c'est la seule lecture qui dit ce qui s'applique vraiment.
#
# En DRY-RUN, rien n'a ete ecrit ni recharge : l'etat effectif est celui
# d'AVANT le geste, et un verdict dessus serait un faux rouge. Le controle
# porte alors sur les SOURCES que le geste installerait, et le dit.
if [ "$icc_DRY_RUN" -eq 1 ]; then
  icc_numeric=""
  while IFS='|' read -r icc_target icc_src_rel _unused; do
    [ -n "$icc_target" ] || continue
    case "$icc_target" in
      */coursia-runner.service|*/coursia-runner.service.d/*.conf) : ;;
      *) continue ;;
    esac
    icc_src="$icc_PERSIST_DIR/${icc_src_rel#persist/}"
    [ -r "$icc_src" ] || continue
    if grep -qE '^ExecStart=.*coursia-runner-start\.sh[[:space:]]+[0-9]+' "$icc_src"; then
      icc_numeric="$icc_numeric $icc_src_rel"
    fi
  done < <(collect_units)
  if [ -n "$icc_numeric" ]; then
    die "les SOURCES posees portent un ExecStart numerique :$icc_numeric
Le nombre de slots doit passer par COURSIA_RUNNER_SLOTS (defaut 1, plafond 2).
Le geste est refuse : l'unite demarrerait avec un effectif que le wrapper
refuse, ou -- avec un wrapper ancien -- sans aucun plafond."
  fi
  log "controle final (DRY-RUN) : aucune source posee ne porte d'ExecStart numerique"
else
  # La lecture de l'unite effective est prise sans `2>/dev/null || true` : elle
  # est une MESURE. Une lecture en echec ou vide s'arrete ici, AVANT le
  # `systemctl restart docker.service` des lignes qui suivent -- avec la forme
  # abregee, un `systemctl cat` muet donnait "aucune ExecStart numerique" sur
  # une unite que personne n'avait lue, et le script continuait.
  icc_effective="$(systemctl cat coursia-runner.service 2>&1)" && icc_cat_rc=0 || icc_cat_rc=$?
  if [ "$icc_cat_rc" -ne 0 ]; then
    die "unite EFFECTIVE ILLISIBLE : 'systemctl cat coursia-runner.service' a echoue (code $icc_cat_rc) -- rien n'a ete mesure.
$icc_effective
Un controle qui n'a pas lu l'unite effective ne peut pas la dire conforme."
  fi
  if [ -z "$icc_effective" ]; then
    die "unite EFFECTIVE ILLISIBLE : 'systemctl cat coursia-runner.service' a rendu une lecture vide -- rien n'a ete mesure.
Un controle qui n'a pas lu l'unite effective ne peut pas la dire conforme."
  fi
  if printf '%s\n' "$icc_effective" \
     | grep -qE '^ExecStart=.*coursia-runner-start\.sh[[:space:]]+[0-9]+'; then
    die "l'unite EFFECTIVE porte encore un ExecStart numerique :
$(printf '%s\n' "$icc_effective" | grep -E '^ExecStart=.*coursia-runner-start\.sh[[:space:]]+[0-9]+')
Le nombre de slots doit passer par COURSIA_RUNNER_SLOTS (defaut 1, plafond 2).
La pose est incomplete : un drop-in ancien a survecu, ou le daemon n'a pas
recharge. Refus -- un demarrage a 8 slots sans plafond n'est pas une pose."
  fi
  log "controle final : aucune ExecStart numerique dans l'unite effective"
fi

# --- restart docker.service (gated) ----------------------------------------
# L'unite coursia-ci.slice est referencee en cgroup-parent par daemon.json ;
# un daemon qui porte des conteneurs en vol survit grace a live-restore, mais
# la survie n'est pas verifiee ici -- d'ou la garde COURSIA_NO_DOCKER_RESTART
# (cf. persist/README.md l.264-270).
if [ -z "${COURSIA_NO_DOCKER_RESTART:-}" ]; then
  log "systemctl restart docker.service  (gated : posez COURSIA_NO_DOCKER_RESTART=1 pour sauter)"
  [ "$icc_DRY_RUN" -eq 1 ] || systemctl restart docker.service
else
  log "systemctl restart docker.service  (SAUTE -- COURSIA_NO_DOCKER_RESTART pose)"
fi

# --- start coursia-ci.slice (ai-01 uniquement) ------------------------------
if [ "$icc_MACHINE" = "ai-01" ]; then
  log "systemctl start coursia-ci.slice"
  [ "$icc_DRY_RUN" -eq 1 ] || systemctl start coursia-ci.slice
fi

# --- enable + start les unites, idempotent ---------------------------------
# Note A2-seconde-moitie (#19440) : seules les *unites avec [Install]* prennent
# `enable` -- les slices (*.slice) n'ont pas de [Install] par construction
# (cf. systemd.slice(5)), `systemctl enable` les refuse avec « The unit files
# have no [Install] section ». Le `start` de la section precedente suffit a
# activer une slice. On restreint donc le `enable --now` aux .service ; la
# verification A3 suit la meme ligne et accepte `static` pour la slice.
log ""
log "enable + start des unites :"
while IFS='|' read -r icc_target _unused _desc; do
  [ -n "$icc_target" ] || continue
  case "$icc_target" in
    /etc/systemd/system/*.service)
      icc_unit_name="$(basename "$icc_target")"
      log "  systemctl enable --now $icc_unit_name"
      [ "$icc_DRY_RUN" -eq 1 ] || systemctl enable --now "$icc_unit_name" || die "echec enable --now $icc_unit_name"
      ;;
  esac
done < <(collect_units)

# --- verification A3 ---------------------------------------------------------
# A3 verifie l'EFFET d'une installation qui vient d'avoir lieu. En DRY-RUN rien
# n'a ete installe ni demarre : les etats lus sont ceux d'AVANT le geste, et un
# echec y serait un faux rouge -- sur une machine neuve, le dry-run echouerait
# pour une raison sans rapport avec sa question (#23342). Le mode s'arrete donc
# ici, sur le plan evalue, sans revendiquer une installation qu'il n'a pas faite.
if [ "$icc_DRY_RUN" -eq 1 ]; then
  log "verification A3 : NON EVALUEE (mode DRY-RUN -- rien n'a ete installe ni demarre)"
  log ""
  log "OK -- machine=$icc_MACHINE : plan evalue en DRY-RUN, aucune ecriture."
  exit 0
fi
log ""
log "verification A3 (services : is-enabled + is-active ; slices : is-active seul) :"
icc_verify_failed=0
while IFS='|' read -r icc_target _unused _desc; do
  [ -n "$icc_target" ] || continue
  case "$icc_target" in
    /etc/systemd/system/*.service)
      icc_unit_name="$(basename "$icc_target")"
      icc_enabled_state="$(systemctl is-enabled "$icc_unit_name" 2>&1 || true)"
      icc_active_state="$(systemctl is-active "$icc_unit_name" 2>&1 || true)"
      log "  $icc_unit_name  is-enabled=$icc_enabled_state  is-active=$icc_active_state"
      if [ "$icc_enabled_state" != "enabled" ]; then
        log "  ECHEC A3 : $icc_unit_name is-enabled=$icc_enabled_state (attendu: enabled)"
        icc_verify_failed=1
      fi
      if [ "$icc_active_state" != "active" ]; then
        log "  ECHEC A3 : $icc_unit_name is-active=$icc_active_state (attendu: active)"
        icc_verify_failed=1
      fi
      ;;
    /etc/systemd/system/*.slice)
      # Slice sans [Install] : `is-enabled` rend `static` par construction,
      # pas `enabled` (cf. systemd.slice(5)). On verifie donc `is-active`
      # seul -- la slice a ete demarree par `systemctl start` plus haut.
      icc_unit_name="$(basename "$icc_target")"
      icc_active_state="$(systemctl is-active "$icc_unit_name" 2>&1 || true)"
      log "  $icc_unit_name  is-active=$icc_active_state  (slice : pas d'[Install], enable non requis)"
      if [ "$icc_active_state" != "active" ]; then
        log "  ECHEC A3 : $icc_unit_name is-active=$icc_active_state (attendu: active)"
        icc_verify_failed=1
      fi
      ;;
  esac
done < <(collect_units)

if [ "$icc_verify_failed" -ne 0 ]; then
  printf '[install-coursia-units][ECHEC A3] verification en echec (voir log ci-dessus) ; code de retour 2\n' >&2
  exit 2
fi

log ""
log "OK -- machine=$icc_MACHINE : unites installees, activees, verifiees."
exit 0