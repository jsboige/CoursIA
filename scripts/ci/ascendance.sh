#!/usr/bin/env bash
# Tire l'historique que lisent les jambes de `scripts-tests.yml` (T-K), sans les
# branches du depot : l'ascendance de la tete (`GITHUB_SHA`) et `main`.
#
# `--unshallow` porte sur les refs donnees : il fait disparaitre le bord du clone
# superficiel pour elles. Sur un dossier de travail reutilise, les objets sont deja
# la et la negociation ne ramene rien.
#
# La tete est tiree par son SHA et non par sa ref : l'API accepte un SHA comme
# source (c'est ce que fait actions/checkout), et `refs/pull/<N>/merge` peut ne pas
# exister quand la PR est en conflit.
#
# Trois essais (#25510). Un silence du reseau pendant ce tirage tuait la jambe avant
# son premier test, apres des heures de file (run 50936055480, 22/12 : `curl 28`,
# 300 s sans un octet, 672 lignes de journal et aucun test joue). Ce tirage ne ramene
# aucun blob : mesure sur 120 jambes le 22/12, mediane 4 s, p95 66 s. La fenetre de
# silence y est donc plus courte que celle du checkout, qui attend un arbre entier.
set -euo pipefail

ESSAIS="${ASCENDANCE_ESSAIS:-3}"
PAUSE_S="${ASCENDANCE_PAUSE_S:-15}"
export GIT_HTTP_LOW_SPEED_LIMIT=1
export GIT_HTTP_LOW_SPEED_TIME="${ASCENDANCE_SILENCE_S:-150}"

essai=1
while :; do
  # Relu a chaque essai : un tirage interrompu peut avoir deja efface le bord.
  deepen=""
  if [ -f "$(git rev-parse --git-path shallow)" ]; then deepen="--unshallow"; fi
  if git fetch --filter=blob:none --no-tags ${deepen} origin \
      "+${GITHUB_SHA}:refs/remotes/origin/tete" \
      "+refs/heads/main:refs/remotes/origin/main"; then
    exit 0
  fi
  if [ "$essai" -ge "$ESSAIS" ]; then
    echo "::error::ascendance non tiree apres ${ESSAIS} essais -- panne de reseau du runner, aucun test n'a ete joue"
    exit 1
  fi
  echo "::warning::ascendance : essai ${essai} sur ${ESSAIS} en echec, reprise dans ${PAUSE_S} s"
  essai=$((essai + 1))
  sleep "$PAUSE_S"
done
