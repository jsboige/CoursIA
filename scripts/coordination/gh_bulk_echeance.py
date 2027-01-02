"""Politique d'echeance des appels de `gh_bulk` (#28114, I6 ; T1 de #26364).

Les plafonds d'appel et l'echeance monotone unique d'un tirage : un seul
module porte ces nombres et le calcul du timeout restant. `gh_bulk` les
re-exporte sous leurs adresses historiques (`TIMEOUT_S`, `_timeout`, ...).
"""
from __future__ import annotations

import time

#: Le plafond d'UN appel (`gh api`, `git log`) : un appel qui depasse est
#: coupe, pas attendu. A ne pas confondre avec la duree d'un ETAGE : c'est
#: l'echeance partagee qui borne l'etage (#28114, I6).
TIMEOUT_S = 15
#: Le `git fetch` est un aller-retour reseau (mesure du 22/11 : 18 a 20 s) :
#: il a son propre plafond, plus large que celui d'un appel.
FETCH_TIMEOUT_S = 90
#: Un appel qui porte des **CORPS** (la page du pool, la qualification d'un lot,
#: la page des PRs ouvertes) dure plus longtemps qu'un appel de metadonnees :
#: mesures du 23/11 sur ce siege, 3,76 s pour la page du pool (50 issues, corps
#: + 12 commentaires) et 2,05 s pour la qualification d'un lot de 50 ; et du
#: 24/11, 41 s pour la page 1 des PRs ouvertes (100 corps de PR). Le plafond
#: de 15 s les couperait sur un reseau lent : ils gardent le plafond large.
TIMEOUT_S_CORPS = 90
#: L'echeance UNIQUE d'un tirage de lane, partagee par ses etages.
MUR_TIRAGE_S = 60


def _timeout(echeance: float | None, plafond: float = TIMEOUT_S,
             horloge=time.monotonic) -> int:
    """Le timeout d'un appel : le plus petit du plafond et du temps restant.

    L'echeance est **monotone et unique** : elle est posee une fois pour tout
    le tirage et partagee par ses etages. Le temps restant est recalcule
    avant chaque appel, donc un etage qui a consomme sa part voit l'etage
    suivant etre coupe plutot qu'attendu (#28114, I6).

    Sans echeance (un appel isole), le plafond de l'appel s'applique seul.
    """
    if echeance is None:
        return int(plafond)
    return max(1, int(min(plafond, echeance - horloge())))
