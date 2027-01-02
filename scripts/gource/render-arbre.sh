#!/usr/bin/env bash
# Rendre l'arbre des carnets colore par langage : journal, film, derniere trame, image legendee.
#
# Usage :
#   render-arbre.sh DOSSIER             ecrit arbre.log, arbre.mp4, arbre.png et arbre.jpg dans DOSSIER
#
# Variables :
#   GOURCE      binaire a invoquer (defaut : gource du PATH), compile par build-gource.sh
#   PYTHON      interpreteur, avec Pillow 10.1 ou plus (defaut : python3)
#   PROFONDEUR  niveaux de dossiers nommes : 1 = series (defaut), 2 = sous-series
#   CADENCE     secondes de film par jour d'historique (defaut : 0.05)
#   COTE        cote du cadre carre, en pixels (defaut : 2400)
#   ARBRE_JOURNAL  journal deja ecrit par journal_par_noyau.py, pour rendre sans depot git
#
# Prerequis : ffmpeg, xvfb-run, et un clone COMPLET (Gource lit tout l'historique).
# Le rendu se fait toujours sans affichage, dans un serveur X virtuel.
#
# Les noms restent allumes du debut a la fin : --dir-name-time depasse la duree du film.
# Le placement des branches est une simulation de forces : deux rendus du meme journal
# donnent le meme arbre (memes carnets, memes couleurs), pas la meme silhouette.
set -euo pipefail

case "${1:-}" in
  ''|-h|--help) sed -n '2,/^set -euo/p' "$0" | sed '$d'; [ $# -gt 0 ] && exit 0 || exit 2 ;;
esac

here=$(dirname "$(readlink -f "$0")")
GOURCE=${GOURCE:-gource}
PYTHON=${PYTHON:-python3}
COTE=${COTE:-2400}
mkdir -p "$1"
sortie=$(readlink -f "$1")

aide=$("$GOURCE" -H 2>&1 || true)
case "$aide" in
  *--dir-name-decollide*) ;;
  *) echo "ERREUR : $GOURCE absent ou sans les patches 0002/0003 : le compiler avec ${here}/build-gource.sh" >&2; exit 1 ;;
esac

if [ -n "${ARBRE_JOURNAL:-}" ]; then
  cp "$ARBRE_JOURNAL" "$sortie/arbre.log"
else
  "$PYTHON" "$here/journal_par_noyau.py" --out "$sortie/arbre.log"
fi

env -u DISPLAY -u WAYLAND_DISPLAY xvfb-run -a -s "-screen 0 ${COTE}x${COTE}x24" \
  "$GOURCE" --log-format custom --viewport "${COTE}x${COTE}" --multi-sampling \
    --hide filenames,usernames,users,mouse,progress,date \
    --dir-name-depth "${PROFONDEUR:-1}" --dir-font-size $((COTE / 150)) --dir-colour E6EFE8 \
    --dir-name-time 1000000 --dir-name-decollide --dir-name-gap 4 --dir-name-position 1.0 \
    --background-colour 0E1512 --bloom-multiplier 0.5 --bloom-intensity 0.35 \
    --file-idle-time 0 --max-file-lag 0.1 --auto-skip-seconds 0.1 --padding 1.08 \
    -s "${CADENCE:-0.05}" -r 30 --stop-at-end --output-ppm-stream - "$sortie/arbre.log" \
  | ffmpeg -y -v error -r 30 -f image2pipe -vcodec ppm -i - \
      -c:v libx264 -crf 18 -preset medium -pix_fmt yuv420p "$sortie/arbre.mp4"

ffmpeg -y -v error -sseof -1 -i "$sortie/arbre.mp4" -update 1 "$sortie/arbre.png"
"$PYTHON" "$here/legender_arbre.py" --journal "$sortie/arbre.log" --trame "$sortie/arbre.png" --out "$sortie/arbre.jpg"
