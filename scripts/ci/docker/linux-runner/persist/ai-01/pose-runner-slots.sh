#!/usr/bin/env bash
# pose-runner-slots.sh -- PLAN de pose des cinq fichiers de la famille
# `start` d'ai-01, et CONTROLE FINAL de l'unite effective.
#
# CE QUE CE SCRIPT FAIT, ET CE QU'IL NE FAIT PAS.
#
#   --dry-run (defaut) : affiche, pour les cinq fichiers, le `diff -u` entre
#                         la SOURCE du depot et la CIBLE de la machine, dans
#                         l'ordre de pose (le WRAPPER d'abord), puis controle
#                         que les SOURCES ne portent aucun `ExecStart`
#                         numerique. RIEN n'est ecrit.
#   --check-effective  : controle final de l'ETAT EFFECTIF -- lit
#                         `systemctl cat coursia-runner.service` et ECHOUE si
#                         un `ExecStart` numerique du wrapper y subsiste, ou
#                         si l'unite effective est ILLISIBLE (lecture en echec
#                         ou vide) : rien n'a alors ete mesure, et un controle
#                         qui n'a pas lu l'unite ne peut pas la dire conforme.
#
#   Il n'existe AUCUN mode d'ecriture : le geste de pose reste a Maintenance.
#   Ce script rend le plan lisible (le `diff -u` des cinq fichiers) et donne
#   le moyen de CONSTATER apres le geste ; il ne pose rien.
#
# L'ordre de pose est Wrapper -> Unite -> drop-ins. Le wrapper doit exister
# AVANT que l'unite ne le lance : poser l'unite d'abord laisserait une unite
# qui pointe vers un wrapper absent entre les deux gestes.
#
# Les chemins cibles sont prefixed par `COURSIA_POSE_ROOT` (defaut : vide).
# Ce prefixe rend l'instrument testable hors machine : les tests pointent la
# racine sur une arborescence de fixture. Il ne change pas la nature du
# controle : `systemctl cat` reste lu tel quel.

set -uo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
SRC_DIR="${COURSIA_POSE_SRC:-$SCRIPT_DIR}"
ROOT_PREFIX="${COURSIA_POSE_ROOT:-}"
MODE="dry-run"

usage() {
  cat <<'USAGE'
usage: pose-runner-slots.sh [--dry-run | --check-effective]

  --dry-run (defaut)  plan de pose : diff -u des cinq fichiers, rien d'ecrit
  --check-effective   controle final : refuse un ExecStart numerique vivant
USAGE
}

while [ "$#" -gt 0 ]; do
  case "$1" in
    --dry-run) MODE="dry-run" ;;
    --check-effective) MODE="check-effective" ;;
    -h|--help) usage; exit 0 ;;
    *) printf 'option inconnue : %s\n' "$1" >&2; usage >&2; exit 2 ;;
  esac
  shift
done

# --- inventaire : le wrapper d'abord, puis l'unite, puis les drop-ins -------
# Format : <source relative>|<cible absolue>|<mode>
FILES=(
  "coursia-runner-start.sh|/usr/local/bin/coursia-runner-start.sh|0755"
  "coursia-runner.service|/etc/systemd/system/coursia-runner.service|0644"
  "coursia-runner.service.d/10-sizing.conf|/etc/systemd/system/coursia-runner.service.d/10-sizing.conf|0644"
  "coursia-runner.service.d/40-scale-14.conf|/etc/systemd/system/coursia-runner.service.d/40-scale-14.conf|0644"
  "coursia-runner.service.d/50-cap-10.conf|/etc/systemd/system/coursia-runner.service.d/50-cap-10.conf|0644"
)

die() { printf '%s\n' "$*" >&2; exit 1; }
log() { printf '%s\n' "$*"; }

# --- mode : controle final de l'unite effective ----------------------------
if [ "$MODE" = "check-effective" ]; then
  log "== controle final : unite EFFECTIVE =="
  if ! command -v systemctl >/dev/null 2>&1; then
    die "systemctl absent : le controle de l'unite effective est impossible ici"
  fi
  # La lecture de l'unite effective est une MESURE, pas une formalite. Elle
  # est prise sans `2>/dev/null || true` : une lecture qui echoue ou qui rend
  # une page vide arrete le controle ici, en nommant la cause. Avec la forme
  # abregee, un `systemctl cat` en echec donnait une lecture vide, donc
  # "aucune ExecStart numerique", donc un OK et un code 0 sur une unite que
  # personne n'avait lue.
  effective="$(systemctl cat coursia-runner.service 2>&1)" && cat_rc=0 || cat_rc=$?
  if [ "$cat_rc" -ne 0 ]; then
    die "unite EFFECTIVE ILLISIBLE : 'systemctl cat coursia-runner.service' a echoue (code $cat_rc) -- rien n'a ete mesure.
$effective
Un controle qui n'a pas lu l'unite effective ne peut pas la dire conforme."
  fi
  if [ -z "$effective" ]; then
    die "unite EFFECTIVE ILLISIBLE : 'systemctl cat coursia-runner.service' a rendu une lecture vide -- rien n'a ete mesure.
Un controle qui n'a pas lu l'unite effective ne peut pas la dire conforme."
  fi
  numeric="$(printf '%s\n' "$effective" \
    | grep -E '^ExecStart=.*coursia-runner-start\.sh[[:space:]]+[0-9]+' || true)"
  if [ -n "$numeric" ]; then
    die "l'unite EFFECTIVE porte encore un ExecStart numerique :
$numeric
Le nombre de slots doit passer par COURSIA_RUNNER_SLOTS (defaut 1, plafond 2).
La pose est incomplete : un drop-in ancien a survecu, ou le daemon n'a pas
recharge. Refus -- un demarrage sans plafond n'est pas une pose."
  fi
  log "OK : aucune ExecStart numerique dans l'unite effective"
  exit 0
fi

# --- mode : plan de pose (rien n'est ecrit) --------------------------------
log "== plan de pose (dry-run) : rien n'est ecrit =="
log "source : $SRC_DIR"
log ""

# Compteur, pas drapeau : le plan dit COMBIEN de fichiers restent a poser.
# Un drapeau 0/1 annoncait "1 fichier(s) a poser" des qu'un seul differait,
# cinq compris -- le plan complet se lisait comme un geste d'un fichier.
to_pose=0
for entry in "${FILES[@]}"; do
  src_rel="${entry%%|*}"
  rest="${entry#*|}"
  target="${rest%%|*}"
  mode="${rest#*|}"
  src="$SRC_DIR/$src_rel"
  tgt="$ROOT_PREFIX$target"

  if [ ! -r "$src" ]; then
    die "source introuvable : $src"
  fi

  log "--- $src_rel -> $target (mode $mode)"
  src_sha="$(sha256sum "$src" | awk '{print $1}')"

  if [ ! -e "$tgt" ]; then
    log "    ABSENT sur la cible -- installation a prevoir"
    to_pose=$((to_pose + 1))
    continue
  fi

  tgt_sha="$(sha256sum "$tgt" | awk '{print $1}')"
  if [ "$src_sha" = "$tgt_sha" ]; then
    log "    IDENTIQUE (sha256=${src_sha:0:12}) -- rien a faire"
    continue
  fi
  to_pose=$((to_pose + 1))
  log "    DIFF (cible sha256=${tgt_sha:0:12}, source sha256=${src_sha:0:12})"
  diff -u "$tgt" "$src" || true
done

log ""
if [ "$to_pose" -ne 0 ]; then
  log "RESULTAT : $to_pose fichier(s) a poser -- le geste reste a Maintenance."
else
  log "RESULTAT : les cinq fichiers sont deja identiques a leurs cibles."
fi

# --- controle final sur les SOURCES ----------------------------------------
# Un `ExecStart` numerique dans une SOURCE poserait une unite qui demarre
# avec un effectif que le wrapper refuse (unite failed, 0 slot), ou -- avec un
# wrapper ancien -- repart sans aucun plafond. Le plan est donc refuse avant
# d'etre propose, pas apres la pose.
numeric_src=""
for entry in "${FILES[@]}"; do
  src_rel="${entry%%|*}"
  src="$SRC_DIR/$src_rel"
  [ -r "$src" ] || continue
  if grep -qE '^ExecStart=.*coursia-runner-start\.sh[[:space:]]+[0-9]+' "$src"; then
    numeric_src="$numeric_src $src_rel"
  fi
done
if [ -n "$numeric_src" ]; then
  die "les SOURCES portent un ExecStart numerique :$numeric_src
Le nombre de slots doit passer par COURSIA_RUNNER_SLOTS (defaut 1, plafond 2).
Le plan est refuse : la pose poserait une unite qui demarre avec un effectif
que le wrapper refuse."
fi

log "controle final (sources) : aucune ExecStart numerique -- plan valide"
exit 0
