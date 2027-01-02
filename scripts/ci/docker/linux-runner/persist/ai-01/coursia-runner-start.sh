#!/usr/bin/env bash
# Lanceur du superviseur de runners Linux -- version ai-01 (systemd/Ubuntu WSL2).
# Copie de REFERENCE : l'original vit dans la distro Ubuntu de l'hote, sous
# /usr/local/bin/coursia-runner-start.sh.
#
# CE QUI DISTINGUE CETTE COPIE DE persist/coursia-runner-start.sh
# ---------------------------------------------------------------
# La copie a la racine de persist/ est celle de po-2024 : depot sous
# /mnt/d/Dev/CoursIA, prefixe myia-po-2024-linux-docker, et surtout un
# `exec "$SUPERVISE" "$@"` qui relaie n'importe quelle sous-commande. Celle-ci
# vit sur ai-01 : depot sous /mnt/d/CoursIA, prefixe myia-ai-01-wsl, et le
# premier argument est le NOMBRE DE SLOTS, pas une sous-commande.
#
# Les deux ne sont pas interchangeables, et c'est ce qui a fait qu'un correctif
# porte sur la copie po-2024 (#15094) ne changeait rien a ce qui tourne ici.
# persist/README.md dresse la table de correspondance ; ce commentaire existe
# pour que la question se pose meme sans lire le README.
#
# LE DEFAUT QUE CETTE VERSION CORRIGE (#15091)
# --------------------------------------------
# La version deployee ne connaissait que le demarrage. L'unite routait donc son
# ExecStop directement vers supervise.sh, SANS COURSIA_RUNNER_STATE_DIR --
# lequel retombe alors sur $HOME/.coursia-runner. Or supervise.sh fait lui-meme
# `mkdir -p "$STATE_DIR"` : l'arret CREAIT /root/.coursia-runner/, y posait le
# sentinel, et rendait rc=0. Mesure ai-01 du 2026-09-07 : le repertoire
# n'existait pas avant la sonde, il existait apres, et le superviseur -- qui
# surveille /var/lib/coursia-runner/stop -- n'a jamais rien vu.
#
# L'arret gracieux etait donc inerte depuis son deploiement, en annoncant le
# succes. `systemctl stop` retombait sur le SIGTERM de KillMode=mixed, c'est-a-dire
# exactement ce que le sentinel existe pour eviter : un job en vol tue net, qui
# rend un rouge ne voulant rien dire.
#
# La reparation est la branche `stop` ci-dessous : l'arret repasse par le
# wrapper, donc par le meme STATE_DIR que le demarrage. C'est la forme qu'a
# deja coursia-waiters-start.sh, et la raison pour laquelle la jambe waiters,
# elle, s'arrete proprement.
#
# LE SECRET NE SE DUPLIQUE PAS. GH_RUNNERS_ADMIN_TOKEN est relu dans master.env
# a chaque demarrage plutot que recopie dans un EnvironmentFile : une seconde
# copie serait une seconde chose a rotater et a proteger. `gh auth token` est
# inutilisable ici -- le trousseau gh est attache a la session utilisateur, que
# precisement ce service n'a plus.
set -uo pipefail

MASTER_ENV="${COURSIA_MASTER_ENV:-/mnt/d/CoursIA/.secrets/master.env}"
REPO_DIR="${COURSIA_REPO_DIR:-/mnt/d/CoursIA}"
# Le superviseur est lance par un CHEMIN ABSOLU, jamais relatif. Le
# predicat per-checkout (#21527) reconnait un superviseur par la forme
# "$REPO_DIR/scripts/ci/docker/linux-runner/supervise.sh <mode>" de sa
# cmdline : un argv relatif (`./scripts/...`) porte un chemin qui ne
# contient pas REPO_DIR, donc le predicat ne voit pas le superviseur
# qu'il a lui-meme lance -- faux negatif, et purge a tort de la
# sentinelle alors que le superviseur est vivant. Un argv relatif est de
# plus indiscernable entre deux checkouts, ce que le predicat refuse par
# construction : le chemin absolu est la seule forme admise.
SUPERVISE="$REPO_DIR/scripts/ci/docker/linux-runner/supervise.sh"
# Le service systemd ne fixe plus N dans ExecStart : la configuration de
# demarrage passe par COURSIA_RUNNER_SLOTS (drop-in Environment=), avec un
# defaut prudent d'un seul slot. Un argument explicite reste prioritaire pour
# les invocations manuelles existantes.
ARG="${1:-${COURSIA_RUNNER_SLOTS:-1}}"
if [ "$ARG" != "stop" ] && [[ ! "$ARG" =~ ^[1-9][0-9]*$ ]]; then
  echo "COURSIA_RUNNER_SLOTS doit etre un entier positif (recu: $ARG)" >&2
  exit 2
fi
# Le plafond se lit d'abord par LONGUEUR : `[ "$ARG" -gt 2 ]` rend une erreur
# (code 2) sur un entier hors de la plage de bash, et `if` lit cette erreur
# comme « faux » -- le plafond etait saute pour les valeurs les plus eloignees
# (un nombre de slots a vingt chiffres passait le filtre de forme ci-dessus).
# La forme est deja verifiee : plus d'un chiffre signifie 10 ou plus.
if [ "$ARG" != "stop" ] && { [ "${#ARG}" -gt 1 ] || [ "$ARG" -gt 2 ]; }; then
  echo "ai-01 autorise au plus 2 slots (budget Maintenance); recu: $ARG" >&2
  exit 2
fi

[ -r "$MASTER_ENV" ] || { echo "master.env illisible : $MASTER_ENV" >&2; exit 1; }

# Extraction ciblee : on ne source PAS le fichier entier (des dizaines de
# secrets sans rapport n'ont rien a faire dans l'environnement d'un runner).
GH_TOKEN="$(sed -n 's/^GH_RUNNERS_ADMIN_TOKEN=//p' "$MASTER_ENV" | head -1 | tr -d '"'"'"'\r')"
[ -n "$GH_TOKEN" ] || { echo "GH_RUNNERS_ADMIN_TOKEN absent de master.env -- abandon" >&2; exit 1; }
export GH_TOKEN

# Daemon EPINGLE. Sans cela, si l'integration WSL de Docker Desktop est activee
# sur Ubuntu, elle remplace /var/run/docker.sock par le socket de SON daemon :
# les conteneurs runner repartiraient sur Docker Desktop -- donc a nouveau
# attaches a la session utilisateur, ce que cette installation existe
# precisement pour supprimer. L'echec serait muet.
#
# L'epinglage porte aussi la resolution du device d'I/O : les deux daemons de
# la machine annoncent le MEME DockerRootDir, et c'est le socket qui decide
# lequel repond a `docker info`.
export DOCKER_HOST="${DOCKER_HOST:-unix:///var/run/docker-ce.sock}"

export COURSIA_RUNNER_NAME_PREFIX="${COURSIA_RUNNER_NAME_PREFIX:-myia-ai-01-wsl}"
export COURSIA_RUNNER_STATE_DIR="${COURSIA_RUNNER_STATE_DIR:-/var/lib/coursia-runner}"

# --- Bornes #15091 ---------------------------------------------------------
# ai-01 ARME ce que supervise.sh laisse inerte par defaut. Le script ne suppose
# rien : ses defauts sont vides, po-2024 garde donc son comportement en tirant
# la meme version. C'est ici, sur la machine qui a gele deux fois, que les
# bornes sont declarees.
#
# 1. Budget agrege EXIGE. La slice est appliquee par defaut du daemon
#    (/etc/docker/daemon.json), pas par un drapeau ; le superviseur la VERIFIE
#    et refuse de demarrer si elle manque ou ne porte pas d'io.max. Un pool non
#    borne est exactement ce qui a gele la machine : un refus lisible vaut
#    mieux qu'un demarrage silencieux.
export COURSIA_RUNNER_CGROUP_PARENT="${COURSIA_RUNNER_CGROUP_PARENT:-coursia-ci.slice}"
export COURSIA_RUNNER_REQUIRE_CGROUP_BUDGET="${COURSIA_RUNNER_REQUIRE_CGROUP_BUDGET:-1}"

# 2. Plafond PAR CONTENEUR : 40 Mio/s en ecriture, 80 Mio/s en lecture. Il ne
#    remplace pas le budget agrege (12 conteneurs conformes un a un saturent
#    quand meme le disque) -- il empeche UN slot d'emporter a lui seul la part
#    de toute la famille. Le device est resolu par `docker info` a travers le
#    socket epingle ci-dessus ; le nommer en dur ici masquerait un mauvais
#    epinglage.
export COURSIA_RUNNER_DEVICE_WRITE_BPS="${COURSIA_RUNNER_DEVICE_WRITE_BPS:-41943040}"
export COURSIA_RUNNER_DEVICE_READ_BPS="${COURSIA_RUNNER_DEVICE_READ_BPS:-83886080}"

# 3. Budget CPU inter-familles : 8 vCPU sur les 16 de la machine, la meme
#    moitie que CPUQuota=800% dans la slice. Les deux bornes disent la meme
#    chose a deux endroits differents -- la slice l'impose au kernel, ce budget
#    la fait REFUSER au demarrage, avec un message qui nomme les termes de la
#    somme. Sans lui, `waiters 12` puis `lean 2` sont conformes chacun et
#    demandent 24 coeurs ensemble.
export COURSIA_RUNNER_CPU_BUDGET="${COURSIA_RUNNER_CPU_BUDGET:-8}"

mkdir -p "$COURSIA_RUNNER_STATE_DIR"

cd "$REPO_DIR" || exit 1

# La branche `stop` : c'est elle qui rend l'arret gracieux reel (cf. en-tete).
if [ "$ARG" = "stop" ]; then
  exec "$SUPERVISE" stop
fi
# --- PURGE SENTINELLE PERIMEE (#15163) -----------------------------
# supervise.sh pose "$STATE_DIR/stop" a l'arret gracieux et REFUSE de demarrer
# tant qu'elle est la. La sentinelle est un FICHIER : elle survit au reboot.
# Un arret gracieux suivi d'un redemarrage machine laissait donc l'unite
# echouer, et le pool restait a ZERO jusqu'a intervention humaine.
#
# Mesure ai-01 du 2026-09-07 :
#   22:37:01  stop gracieux (sentinelle posee)
#   <reboot>
#   22:53:29  Started coursia-runner.service
#   22:53:30  ERREUR: sentinel STOP_FILE present -- status=1/FAILURE
#
# C'est arrive QUATRE fois dans cette seule journee, chaque fois avec un
# deplacement physique jusqu'a la machine pour la redemarrer. C'est le defaut
# que ce bloc existe pour fermer.
#
# Un ExecStart est une demande EXPLICITE de demarrage : si aucun superviseur
# n'est vivant, la sentinelle ne protege plus rien -- elle wedge. On la retire.
# Si un superviseur EST vivant, un arret est en cours : on n'interfere pas, et
# on sort en erreur plutot que de lui couper l'herbe sous le pied.
#
# LE PREDICAT EST PAR-JAMBE, PAS FLOTTE-ENTIERE (#15163).
# La sentinelle, elle, etait deja par-jambe : /var/lib/coursia-runner/stop et
# /var/lib/coursia-waiters/stop sont deux fichiers distincts. Un predicat
# `supervise\.sh (start|waiters)` repondrait « un superviseur QUELCONQUE
# vit-il ? » -- si bien que chaque jambe refuserait de purger SA PROPRE
# sentinelle perimee tant que L'AUTRE tourne. Un verrou par jambe garde par un
# test global ne garde rien : il wedge.
#
# Les deux formes ne divergent que sur (waiters vivant, runner mort) : c'est le
# symetrique du wedge reellement observe sur la jambe waiters cette nuit-la --
# meme mecanisme, autre jambe. Un futur `supervise.sh lean` prendra son propre
# predicat, pour la meme raison.
if [ -e "$COURSIA_RUNNER_STATE_DIR/stop" ]; then
  # #21527 : le predicat ne doit voir que le superviseur de CE CHECKOUT.
  # `pgrep -f 'supervise\.sh start'` reconnaissait les orphelins de tests
  # lances depuis d'autres worktrees (etat sous /tmp, 6-11 h) et bloquait le
  # purge : service reste en failed, pool a zero. Le predicat par-cmdline
  # filtre par le REPO_DIR de ce lanceur.
  #
  # Repli CONSERVATEUR : si l'organe n'est pas lisible (depot perime sur la
  # machine, ou wrapper deploye avant la mise a jour du checkout), on retombe
  # sur le predicat per-machine. Le repli peut REFUSER un purge a tort ; il
  # ne peut pas PURGER a tort.
  #
  # L'organe est lu par `bash`, pas execute : son bit executable est 100644
  # dans l'index, donc le noyau ne le rend pas executable sur un checkout
  # Linux natif ; un exec refuse rendrait le predicat FAUX -- il repondrait
  # « aucun superviseur vivant » et purgerait a tort.
  HELPER="$REPO_DIR/scripts/ci/docker/linux-runner/persist/supervisor_live_for.sh"
  SUPERVISOR_ALIVE=0
  if [ -r "$HELPER" ]; then
    if bash "$HELPER" "$REPO_DIR" start >/dev/null 2>&1; then SUPERVISOR_ALIVE=1; fi
  else
    if pgrep -f 'supervise\.sh start' >/dev/null 2>&1; then SUPERVISOR_ALIVE=1; fi
  fi
  if [ "$SUPERVISOR_ALIVE" -eq 1 ]; then
    echo "sentinelle presente ET superviseur vivant -- arret en cours, on n'interfere pas" >&2
    exit 1
  fi
  echo "sentinelle perimee (aucun superviseur vivant) -- purge avant demarrage" >&2
  rm -f "$COURSIA_RUNNER_STATE_DIR/stop"
fi
# ---------------------------------------------------------------------------

# --- PORTE DE LIEN FACTURE ET VEILLE (#28916) -- DEBUT ---
# La porte refuse un LANCEMENT sur lien facture ; la veille relit le verdict
# et ARRETE un runner deja en marche.
#
# Sur CE siege, l'ExecStart passait un NOMBRE DE SLOTS (14, via le drop-in
# 40-scale-14.conf qui remplacait ExecStart= de 10-sizing.conf) et non le mot
# `start` : la condition historique `if [ "${1:-start}" = "start" ]` y etait
# donc FAUSSE, et la porte comme la veille etaient court-circuitees en
# silence. La condition est desormais « pas stop » : elle vaut sur tous les
# sieges, que l'argument soit `start`, un nombre de slots, ou rien.
#
# DEPUIS LE 2026-12-25, l'ExecStart de ce siege passe le MOT `start` : le
# nombre de slots n'est plus dans la ligne de commande mais dans
# `COURSIA_RUNNER_SLOTS` (defaut 1, plafond 2), que le wrapper resout. Aucun
# drop-in ne redefinit plus ExecStart -- un ExecStart numerique le
# ressusciterait (voir `pose-runner-slots.sh --check-effective`). L'historique
# des 14 slots est donc celui du 2026-10-14, pas l'etat courant.
#
# Le detail de la porte, de la veille et du deployement par siege vit dans
# scripts/ci/docker/linux-runner/persist/link-guard-boot.sh.
if [ "${1:-start}" != "stop" ]; then
  LANCEUR="$REPO_DIR/scripts/ci/docker/linux-runner/persist/link-guard-boot.sh"
  if [ ! -r "$LANCEUR" ]; then
    echo "FATAL: lanceur de garde de lien facturation introuvable ($LANCEUR) -- demarrage refuse (fail-closed) ; mettre le checkout a jour." >&2
    exit 4
  fi
  bash "$LANCEUR" || exit 4
fi
# --- PORTE DE LIEN FACTURE ET VEILLE (#28916) -- FIN ---

exec "$SUPERVISE" start "$ARG"
