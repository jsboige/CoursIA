#!/usr/bin/env bash
# Regenerer le film Gource de l'historique de CoursIA depuis un journal fige.
#
# Usage :
#   render-film.sh --check             verifie les prerequis et l'empreinte du journal, ne rend rien
#   render-film.sh --capture           (re)capture le journal a la revision figee, verifie son empreinte
#   render-film.sh                     rend le film depuis le journal (defaut)
#   render-film.sh --all               capture, verifie, puis rend
#
# Options :
#   --log FICHIER        journal a lire (defaut : gource-main.log)
#   --out FICHIER        film a ecrire (defaut : gource-coursia-history-v4-2160p.mp4)
#   --boxes FICHIER      journal des boites ecrit par le rendu (defaut : boxes-v4.tsv)
#   --dir-name-time S    duree d'affichage d'un nom de repertoire, en secondes (defaut : 0.6 ;
#                        la variante v5 livree le 01/12 vaut 0.3)
#   --rev SHA            revision de capture (defaut : c65f61c8320afd7ed71b785a640644562941181e)
#   --sha256 EMPREINTE   empreinte attendue du journal (defaut : celle du journal fige)
#   --gource BIN         binaire a invoquer (defaut : gource du PATH)
#   --allow-log-mismatch rendre malgre une empreinte differente de celle attendue (le dit)
#   --headless           rendre sans affichage : gource tourne dans un serveur X virtuel
#                        (xvfb-run, paquet xvfb), DISPLAY et WAYLAND_DISPLAY retires, si bien
#                        qu'aucune fenetre ne s'ouvre ; l'OpenGL est alors celui de Mesa
#                        (llvmpipe, sur le processeur)
#
# Prerequis : un binaire gource compile par build-gource.sh (les neuf options des patches),
# ffmpeg dans le PATH, un clone COMPLET du depot, et un affichage OpenGL (WSLg sous WSL2)
# ou, avec --headless, xvfb-run.
# --check ne compile rien, ne capture rien et ne rend rien : il mesure.
#
# L'empreinte d'un journal se calcule fins de ligne normalisees (LF) : le binaire officiel
# de Windows ecrit le journal en CRLF, un binaire Linux en LF, pour un contenu identique.
#
# Ce que le script garantit, c'est l'entree du rendu : la revision, le journal et son
# empreinte, les reglages. Pas le film : un rendu OpenGL multi-echantillonne n'est pas
# reproductible a l'octet, et cette egalite n'a pas ete mesuree.
set -euo pipefail

here=$(dirname "$(readlink -f "$0")")

REV=c65f61c8320afd7ed71b785a640644562941181e
# Empreinte du journal fige, fins de ligne normalisees. La copie du dossier Drive, ecrite
# en CRLF par le binaire de Windows, porte a l'octet f7692da995cdc665c88ceb27562cd275bdd076e8f34c723904f48e6b92e170a2.
LOG_SHA=327513db98364bd7506e14e14453f880f5d1d45750627cddd4343d48fc70363e
LOG=gource-main.log
OUT=gource-coursia-history-v4-2160p.mp4
BOXES=boxes-v4.tsv
DNT=0.6
GOURCE=gource
MODE=render
ALLOW=0
HEADLESS=0

die() { echo "ERREUR : $*" >&2; exit 1; }
note() { echo "-- $*"; }

while [ $# -gt 0 ]; do
  case "$1" in
    --check)             MODE=check; shift ;;
    --capture)           MODE=capture; shift ;;
    --render)            MODE=render; shift ;;
    --all)               MODE=all; shift ;;
    --log)               [ $# -ge 2 ] || die "--log attend un chemin"; LOG=$2; shift 2 ;;
    --out)               [ $# -ge 2 ] || die "--out attend un chemin"; OUT=$2; shift 2 ;;
    --boxes)             [ $# -ge 2 ] || die "--boxes attend un chemin"; BOXES=$2; shift 2 ;;
    --dir-name-time)     [ $# -ge 2 ] || die "--dir-name-time attend une valeur"; DNT=$2; shift 2 ;;
    --rev)               [ $# -ge 2 ] || die "--rev attend un SHA"; REV=$2; shift 2 ;;
    --sha256)            [ $# -ge 2 ] || die "--sha256 attend une empreinte"; LOG_SHA=$2; shift 2 ;;
    --gource)            [ $# -ge 2 ] || die "--gource attend un chemin"; GOURCE=$2; shift 2 ;;
    --allow-log-mismatch) ALLOW=1; shift ;;
    --headless)          HEADLESS=1; shift ;;
    -h|--help)           sed -n '2,/^set -euo/p' "$0" | sed '$d'; exit 0 ;;
    *)                   die "option inconnue : $1 (voir --help)" ;;
  esac
done

case "$DNT" in
  ''|*[!0-9.]*) die "--dir-name-time attend un nombre de secondes, recu : $DNT" ;;
esac

have_gource() {
  command -v "$GOURCE" >/dev/null 2>&1 \
    || die "gource introuvable ($GOURCE) : compiler le binaire etiquete avec ${here}/build-gource.sh"
  local help
  help=$("$GOURCE" -H 2>&1 || true)
  case "$help" in
    *--dir-name-decollide*) ;;
    *) die "le binaire gource ne porte pas les options des patches 0002/0003 : compiler avec ${here}/build-gource.sh" ;;
  esac
}

have_ffmpeg() {
  command -v ffmpeg >/dev/null 2>&1 || die "ffmpeg introuvable dans le PATH"
}

have_repo() {
  git rev-parse --is-inside-work-tree >/dev/null 2>&1 \
    || die "le repertoire courant n'est pas un clone git (lancer depuis la racine du depot)"
  git cat-file -e "${REV}^{commit}" 2>/dev/null \
    || die "revision ${REV} absente : un clone superficiel ne la contient pas, et Gource rendrait alors une animation tronquee sans erreur"
}

warn_display() {
  [ "$(uname -s)" = Darwin ] && return 0
  [ "$HEADLESS" = 1 ] && return 0
  if [ -z "${DISPLAY:-}" ] && [ -z "${WAYLAND_DISPLAY:-}" ]; then
    echo "AVERTISSEMENT : aucun affichage detecte (DISPLAY/WAYLAND_DISPLAY vides)." >&2
    echo "                Gource est un client OpenGL : le rendu echouera sans WSLg ni serveur graphique ;" >&2
    echo "                --headless le fait tourner dans un serveur X virtuel (xvfb-run)." >&2
  fi
}

have_xvfb() {
  [ "$HEADLESS" = 1 ] || return 0
  command -v xvfb-run >/dev/null 2>&1 \
    || die "--headless demande xvfb-run (paquet xvfb sous Debian/Ubuntu)"
}

# Fins de ligne normalisees : un journal CRLF et sa copie LF ont la meme empreinte.
log_sha() { tr -d '\r' <"$1" | sha256sum | cut -d' ' -f1; }

check_log() {
  [ -f "$LOG" ] || die "journal absent : $LOG (utiliser --capture, ou --log pour en designer un)"
  local got
  got=$(log_sha "$LOG")
  if [ "$got" != "$LOG_SHA" ]; then
    if [ "$ALLOW" = 1 ]; then
      echo "AVERTISSEMENT : empreinte du journal differente (attendu ${LOG_SHA}, lu ${got}) — poursuite autorisee par --allow-log-mismatch." >&2
    else
      die "empreinte du journal differente (attendu ${LOG_SHA}, lu ${got}) : recapturer a la revision ${REV}, ou --allow-log-mismatch en connaissance de cause"
    fi
  else
    note "journal conforme : ${LOG} (${LOG_SHA})"
  fi
}

# Un worktree cree avec --no-checkout n'a aucun fichier extrait : git le voit comme
# « modified or untracked » et refuse de le retirer sans --force, que ce depot interdit.
# On retire donc ce que ce script a lui-meme cree quelques lignes plus haut : le seul
# fichier .git du worktree, puis le repertoire vide, puis l'entree de registre.
drop_worktree() {
  local wt=$1
  if git worktree remove "$wt" 2>/dev/null; then
    return 0
  fi
  if [ -f "$wt/.git" ]; then
    note "retrait du worktree non extrait : ${wt}/.git"
    rm -f "$wt/.git"
  fi
  rmdir "$wt" 2>/dev/null || true
  git worktree prune
  [ -e "$wt" ] && echo "AVERTISSEMENT : ${wt} n'a pas pu etre retire entierement" >&2
  return 0
}

capture_log() {
  have_gource
  have_repo
  local scratch wt
  scratch=$(mktemp -d "${TMPDIR:-/tmp}/gource-capture.XXXXXX")
  wt="$scratch/wt"
  git worktree add --no-checkout --detach "$wt" "$REV" >/dev/null
  note "capture de ${REV} vers ${LOG}"
  if ! "$GOURCE" --output-custom-log "$LOG" "$wt"; then
    drop_worktree "$wt"
    rmdir "$scratch" 2>/dev/null || true
    die "capture interrompue par gource"
  fi
  drop_worktree "$wt"
  rmdir "$scratch" 2>/dev/null || true
  note "journal ecrit : ${LOG} ($(wc -l <"$LOG") lignes, $(log_sha "$LOG"))"
  check_log
}

render_film() {
  have_gource
  have_ffmpeg
  have_xvfb
  check_log
  warn_display
  # Sans affichage : un serveur X virtuel a la taille du cadre, et aucune variable
  # d'affichage heritee, pour que la fenetre ne s'ouvre pas sur le bureau (WSLg).
  local -a runner=()
  if [ "$HEADLESS" = 1 ]; then
    runner=(env -u DISPLAY -u WAYLAND_DISPLAY xvfb-run -a -s "-screen 0 3840x2160x24")
  fi
  note "rendu ${LOG} -> ${OUT} (--dir-name-time ${DNT}, boites -> ${BOXES}$([ "$HEADLESS" = 1 ] && echo ', sans affichage'))"
  ${runner[@]+"${runner[@]}"} "$GOURCE" --log-format custom --viewport 3840x2160 --multi-sampling \
         --hide filenames,usernames,mouse \
         --dir-name-depth 5 --dir-name-time "$DNT" --dir-name-direct \
         --dir-name-hubs 100 --dir-name-hub-alpha 0.35 \
         --dir-name-decollide --dir-name-gap 8 \
         --dir-label-boxes "$BOXES" --dir-label-boxes-every 1 \
         --dir-font-size 20 --file-font-size 12 --max-file-lag 0.3 \
         -s 0.25 -r 30 --stop-at-end --output-ppm-stream - "$LOG" \
    | ffmpeg -y -v error -r 30 -f image2pipe -vcodec ppm -i - \
             -c:v libx264 -crf 18 -preset medium -pix_fmt yuv420p \
             "$OUT"
  [ -s "$OUT" ] || die "le rendu n'a rien ecrit : ${OUT}"
  note "film ecrit : ${OUT} ($(wc -c <"$OUT") octets)"
  if command -v ffprobe >/dev/null 2>&1; then
    ffprobe -v error -count_frames -select_streams v:0 \
            -show_entries stream=nb_read_frames,width,height \
            -show_entries format=duration,size -of default=nw=1 "$OUT"
  fi
  [ -f "$BOXES" ] && note "journal des boites : ${BOXES} ($(wc -l <"$BOXES") lignes)"
}

check_all() {
  have_gource
  have_ffmpeg
  have_repo
  have_xvfb
  warn_display
  check_log
  note "revision : ${REV}"
  note "reglages : --dir-name-time ${DNT}, sortie ${OUT}, boites ${BOXES}$([ "$HEADLESS" = 1 ] && echo ', sans affichage (xvfb-run)')"
  note "verification seule : rien n'a ete capture ni rendu"
}

case "$MODE" in
  check)   check_all ;;
  capture) capture_log ;;
  render)  render_film ;;
  all)     capture_log; render_film ;;
esac
