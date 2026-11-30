#!/usr/bin/env bash
# PORTE DE LANCEMENT -- garde de lien facture (issue #28916).
#
# Ce que ce fichier EST : la porte qui sepose AVANT un demarrage de runner.
# Elle lit le verdict (link-verdict.sh, qui appelle le contrat publie cote
# roo-extensions) et rend UNE decision :
#
#     UNBILLED  -> GO      (code de sortie 0)
#     BILLED    -> REFUSE  (code de sortie 4)
#     UNKNOWN   -> REFUSE  (code de sortie 4)   <-- fail-closed
#
# Pourquoi UNKNOWN refuse ici : le contrat publie dit que la sonde doit avoir
# TROIS issues, et que « the caller decides ». Un appelant qui DOIT proteger
# un budget tranche « UNKNOWN = facture » ; un appelant qui doit faire
# avancer une file tranche « UNKNOWN = non facture ». Cette porte protege un
# budget : elle refuse. Le defaut mesure (#28916) est justement un lien
# facture non vu -- on ne rejoue pas l'a priori.
#
# Pourquoi la porte vit dans un fichier separe : elle doit etre REJOUABLE
# seule (test_link_verdict_guard.sh), et lisible sans le superviseur. Le
# superviseur ne decide rien : il appelle la porte, et il obeyit.
#
# Variables d'environnement :
#   LINK_GUARD_VERDICT_CMD  commande de lecture du verdict (defaut : le
#                           lecteur jumeau link-verdict.sh, a cote de ce fichier)
set -uo pipefail

ICI="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
LECTEUR="${LINK_GUARD_VERDICT_CMD:-bash '$ICI/link-verdict.sh'}"

sortie="$(bash -c "$LECTEUR" 2>&1)"
code=$?

# Lire les deux canaux : un code 0 ne peut pas effacer un mot BILLED.
#
# MÊME RÈGLE DE PLIEMENT QUE LA VEILLE (link-watch.sh) ET QUE LE LECTEUR
# (link-verdict.sh) : le MOT fait foi, le code sert de contre-verification,
# et la preuve la plus stricte l'emporte (BILLED > UNKNOWN > UNBILLED).
# Les lignes qui ne portent pas un verdict reconnu (banniere, avertissement)
# sont IGNOREES, comme chez le lecteur jumeau -- sinon une ligne d'avertissement
# ferait tomber un BILLED en UNKNOWN.
ligne="$(printf '%s\n' "$sortie" | grep -iE '^(UNBILLED|BILLED|UNKNOWN)([[:space:]]|$)' | head -1)"
mot="$(printf '%s' "$ligne" | awk '{print toupper($1)}')"
reste="$(printf '%s' "$ligne" | awk '{$1=""; sub(/^[[:space:]]+/, ""); print}')"
[ -n "$mot" ] || mot=UNKNOWN
case "$code" in
  0) mot_code=UNBILLED ;;
  3) mot_code=BILLED ;;
  *) mot_code=UNKNOWN ;;
esac
rang() {
  case "$1" in
    UNBILLED) echo 0 ;;
    BILLED)   echo 2 ;;
    *)        echo 1 ;;
  esac
}
if [ "$(rang "$mot")" -ge "$(rang "$mot_code")" ]; then verdict="$mot"; else verdict="$mot_code"; fi

case "$verdict" in
  UNBILLED)
    echo "GO link-unbilled ${reste}"
    exit 0
    ;;
  BILLED)
    echo "REFUSE link-billed ${reste}" >&2
    exit 4
    ;;
  *)
    echo "REFUSE link-verdict-unknown word=${mot:-absent} reader_exit=$code ${reste}" >&2
    exit 4
    ;;
esac
