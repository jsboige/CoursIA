"""La forme des sous-séries : A (sous-domaine) ou B (banc de recherche).

La doctrine des deux formes est dans `.claude/rules/notebook-accretion-numbering.md`
§4ter (PR #30623) : l'escalier d'une sous-série de forme A entre **tôt** dans la
numérotation de la série mère ; pour une forme B, un capstone en fin de
numérotation est **admis** et ne constitue pas un défaut.

Ce module est la partie lisible par machine de l'analyse des formes (issue
#29933, commentaire « Livrable 1 » du 2026-12-05). Les conclusions de cette
analyse restent une **proposition de lecture** : l'arbitrage appartient au
mainteneur. Une sous-série absente du registre est **non classée** : elle
garde la lecture par défaut — la forme A est le cas général (doctrine §4ter) —
et l'organe qui la consomme le signale au lieu de la laisser passer en silence.

Le registre ne classe que des sous-séries dont la forme a été lue dans leurs
carnets ; l'analyse étendue aux autres séries racines (critère C1 de la revue
de clôture de `myia-ai-01`) viendra alimenter ce même registre.
"""

from __future__ import annotations

FORME_A = "A"
FORME_B = "B"
FORME_MIXTE = "mixte"

FORMES = (FORME_A, FORME_B, FORME_MIXTE)

# Cle = chemin de dossier relatif à `MyIA.AI.Notebooks` ; la correspondance se
# fait par suffixe de chemin, du plus spécifique au moins spécifique
# (`Probas/Applications/Percolation` prime sur `Probas/Applications`).
#
# Source des six premières entrées : issue #29933, commentaire « Livrable 1 »
# du 2026-12-05 (analyse de la forme de chaque sous-série lue dans ses
# carnets, sur `origin/main` au commit `ec99c4a8d0e`).
SUB_SERIES_FORMS: dict[str, str] = {
    "Probas/DecisionTheory": FORME_A,
    "Probas/Causalite": FORME_A,
    "Probas/Fondations": FORME_A,
    "Probas/Applications": FORME_MIXTE,
    "Probas/Applications/Percolation": FORME_B,
    "RL/PostTraining": FORME_A,
}


def forme_de(subseries: str) -> str | None:
    """La forme d'une sous-série (chemin de dossier), ou `None` si non classée.

    La clé du registre est relative à `MyIA.AI.Notebooks` ; la correspondance
    accepte le chemin complet du dépôt comme le chemin relatif à la série.
    """
    norm = subseries.replace("\\", "/").strip("/")
    for cle, forme in sorted(SUB_SERIES_FORMS.items(), key=lambda kv: -len(kv[0])):
        if norm == cle or norm.endswith("/" + cle):
            return forme
    return None


def escalier_admis(forme: str | None) -> bool:
    """Vrai si l'escalier en fin de numérotation est admis pour cette forme.

    La forme B est la seule pour laquelle un capstone de fin est accepté
    (doctrine §4ter) ; une sous-série non classée garde la lecture par défaut
    (forme A, le cas général) : le capstone reste un défaut à signaler.
    """
    return forme == FORME_B
