#!/usr/bin/env bash
# LANCEUR DE LA PORTE DE LIEN FACTURE ET DE LA VEILLE (#28916).
#
# UN SEUL point d'appel pour TOUS les sieges de la flotte.
#
# POURQUOI CE FICHIER EXISTE (mesure po-2027 du 27/11 18:02Z) : sur un lien
# facture (partage USB du telephone), les runners CI ont tourne environ 45 min
# et consomme 3,6 Go (debit hote 52,23 MiB/min ; RX 2 859,4 MiB a 17:50:16Z
# puis 3 589,2 MiB a 17:56:31Z). Trois defauts distincts, tous mesures :
#   1. le verdict n'etait rendu qu'AU DEMARRAGE -- le pont avait pris sa
#      branche LAUNCH deux fois a 17:06:53Z, 86 s apres le boot, et le meme
#      test rendait BILLED a 17:46Z puis a 17:59Z sans que personne le
#      relise ;
#   2. le holder contournait `systemctl disable` : hold-runner.ps1 lance
#      lui-meme `systemctl start coursia-runner` (lignes 33 et 40) ;
#   3. un verdict BILLED n'arretait rien : un SKIP empeche un LANCEMENT, il ne
#      stoppe pas un runner deja en marche.
#
# La porte ferme le defaut 1 par le haut (aucun lancement sans verdict lu) et
# la veille le ferme par le bas (verdict relu periodiquement, arret reel sur
# BILLED). Les deux sont fail-closed : si le verdict ne peut pas etre lu, le
# runner ne demarre pas -- la regle du dispatch : « no launch without a
# verdict read ».
#
# POURQUOI UN LANCEUR ET NON UN BLOC DUPIQUE DANS CHAQUE WRAPPER : le bloc
# historique etait colle dans une seule copie de wrapper, et sa condition
# `if [ "${1:-start}" = "start" ]` etait FAUSSE sur ai-01, dont l'ExecStart
# passe un NOMBRE DE SLOTS (14) et non le mot `start` : la porte y etait
# court-circuitee en silence. Six copies d'un meme bloc, c'est six occasions
# de diverger a nouveau. Ici il y a UN bloc, et chaque wrapper l'appelle.
#
# Le refus est NOMME, jamais muet : un checkout perime ou un fichier absent
# doit se diagnostiquer en une ligne, sans intervention physique sur la
# machine.
#
# Variables d'environnement :
#   COURSIA_RUNNER_STATE_DIR  ou ecrire le journal de veille
#                              (defaut /var/lib/coursia-runner)
#   LINK_WATCH_INTERVAL       secondes entre deux lectures de la veille
#                              (defaut 60)
set -uo pipefail

ICI="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
GARDE="$ICI/link-guard.sh"
VEILLE="$ICI/link-watch.sh"
STATE_DIR="${COURSIA_RUNNER_STATE_DIR:-/var/lib/coursia-runner}"

# Les organes doivent etre presents : une porte absente n'est pas une porte
# ouverte, c'est une porte inconnue, et l'inconnu refuse.
if [ ! -r "$GARDE" ] || [ ! -r "$VEILLE" ]; then
  echo "FATAL: garde ou veille de lien facturation introuvable dans le checkout ($ICI) -- demarrage refuse (fail-closed) ; mettre le checkout a jour." >&2
  exit 4
fi

# La porte tranche : UNBILLED -> GO, BILLED ou UNKNOWN -> refus (fail-closed).
if ! bash "$GARDE"; then
  echo "FATAL: verdict de lien facturation -- demarrage refuse (le motif est sur la ligne REFUSE ci-dessus)." >&2
  exit 4
fi

mkdir -p "$STATE_DIR"

# La veille est un enfant de l'unite : elle meurt avec elle (KillMode
# control-group par defaut, qui tue tout le groupe, petit-enfant compris),
# elle ne survit donc pas a l'arret du runner.
nohup bash "$VEILLE" >>"$STATE_DIR/link-watch.log" 2>&1 &
echo "veille de lien demarree (pid $!) -- re-verification toutes les ${LINK_WATCH_INTERVAL:-60} s, journal dans $STATE_DIR/link-watch.log"
exit 0
