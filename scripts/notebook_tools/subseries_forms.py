"""La forme des sous-séries : A (sous-domaine) ou B (banc de recherche).

La doctrine des deux formes est dans `.claude/rules/notebook-accretion-numbering.md`
§4ter (PR #30623) : l'escalier d'une sous-série de forme A entre **tôt** dans la
numérotation de la série mère ; pour une forme B, un capstone en fin de
numérotation est **admis** et ne constitue pas un défaut.

**Ce que l'exemption couvre exactement** : une sous-série **née ex nihilo**.
Une sous-série née d'une descente garde le palier de la descente, quelle que
soit sa forme — son capstone n'est pas renvoyé à la fin (§4ter, dernier
alinéa) : pour elle la forme ne décide rien, et un escalier en fin reste un
défaut. `escalier_admis` porte donc les deux conditions, et rien d'autre.

Ce module est la partie lisible par machine de l'analyse des formes (issue
#29933, commentaire « Livrable 1 » du 2026-12-05). Les conclusions de cette
analyse restent une **proposition de lecture** : l'arbitrage appartient au
mainteneur. Une sous-série absente du registre est **non classée** : elle
garde la lecture par défaut — la forme A est le cas général (doctrine §4ter) —
et l'organe qui la consomme le signale au lieu de la laisser passer en silence.

Le registre ne classe que des sous-séries dont la forme a été lue dans leurs
carnets ; l'analyse étendue aux autres séries racines (critère C1 de la revue
de clôture de `myia-ai-01`) alimente ce même registre, tranche par tranche :
la première (19/12, `GameTheory`, `Probas`, `IIT/ICT-Series`) et la troisième
(30/12, séries racines restantes) sont en place ; la deuxième (séries avec
sous-séries visibles au recensement) n'a rien à classer. Restent sans entrée
les dossiers qui ne sont pas des sous-séries au sens de la doctrine §4ter, et
les sous-séries de second niveau, qui n'ont pas été lues une par une.
"""

from __future__ import annotations

FORME_A = "A"
FORME_B = "B"
# `mixte` n'est PAS une forme de la doctrine : §4ter n'en connait que deux.
# C'est l'etat d'une sous-serie dont les carnets ne se lisent pas d'une seule
# forme (`Probas/Applications`, analyse du 05/12). La doctrine ne tranche pas
# pour elle : l'organe prend la lecture conservatrice, pas d'exemption
# (`escalier_admis` rend Faux), jusqu'a ce que le registre la scinde en entrees
# de forme distincte — la cle la plus specifique prime, `Percolation` (forme B)
# est ainsi rangee sous `Applications` (mixte).
FORME_MIXTE = "mixte"

FORMES = (FORME_A, FORME_B, FORME_MIXTE)

# Cle = chemin de dossier relatif à `MyIA.AI.Notebooks` ; la correspondance se
# fait par suffixe de chemin, du plus spécifique au moins spécifique
# (`Probas/Applications/Percolation` prime sur `Probas/Applications`).
#
# Source des six premières entrées : issue #29933, commentaire « Livrable 1 »
# du 2026-12-05 (analyse de la forme de chaque sous-série lue dans ses
# carnets, sur `origin/main` au commit `ec99c4a8d0e`).
#
# Source des onze entrées suivantes : issue #29933, commentaire « Livrable 1
# (suite) — tranche 1 » du 2026-12-19 (commentaire 7868375564), qui étend
# l'analyse aux séries racines `GameTheory`, `Probas` et `IIT/ICT-Series`, sur
# `origin/main` au commit `f78aa92a8a`. Le registre en porte dix : la onzième
# est retirée (voir le commentaire de `GameTheory`, ci-dessous).
#
# Source des entrées de la tranche 3 : issue #29933, commentaires « Livrable 1
# (suite) — tranche 3a, 3b et 3c » du 2026-12-30 (commentaires 8222092466,
# 8222099244 et 8222108937), qui étend l'analyse aux séries racines restantes
# (`GenAI`, `ML`, `SymbolicAI`, `QuantConnect`, `Search`, `SciencesCalcul`,
# `cross-series`), sur `origin/main` au commit `e6a31efec585`. Le coordinateur
# retient ces formes le 2026-12-31 (commentaire 8240730584). Les dossiers qui
# ne sont pas des sous-séries au sens de la doctrine §4ter (portage, hub,
# conteneur, archive, catalogue, palier de la série mère, projet d'un carnet)
# et `SymbolicAI/Lean`, hors périmètre, restent sans entrée.
SUB_SERIES_FORMS: dict[str, str] = {
    "Probas/DecisionTheory": FORME_A,
    "Probas/Causalite": FORME_A,
    "Probas/Fondations": FORME_A,
    "Probas/Applications": FORME_MIXTE,
    "Probas/Applications/Percolation": FORME_B,
    "ML/ApprentissageParRenforcement/PostTraining": FORME_A,
    # `GameTheory` — les quatre sous-séries du dossier. La cinquième clé de la
    # tranche (`GameTheory/GameTheory-17-MultiAgent-RL`) est retirée depuis le
    # renommage #33166 : le dossier `MultiAgentRL` porte un préfixe propre
    # (`MultiAgentRL-01`, …), le recensement le lit comme une série à part et
    # ne consulte plus le registre à son sujet.
    "GameTheory/SocialChoice": FORME_A,
    "GameTheory/Coalitions": FORME_MIXTE,
    "GameTheory/Dynamics": FORME_A,
    "GameTheory/Metajeux": FORME_B,
    # `Probas` — les deux sous-séries que l'analyse du 05/12 n'avait pas lues.
    "Probas/PyMC": FORME_A,
    "Probas/Infer": FORME_A,
    # `IIT/ICT-Series` — la série et trois de ses sous-dossiers.
    "IIT/ICT-Series": FORME_B,
    "IIT/ICT-Series/lentilles": FORME_MIXTE,
    "IIT/ICT-Series/ICT-08-ValenceFieldsAndAnimats": FORME_A,
    "IIT/ICT-Series/ICT-11-Capstone-PhiFK": FORME_B,
    # Tranche 3 — `GenAI`.
    "GenAI/00-GenAI-Environment": FORME_A,
    "GenAI/Image": FORME_A,
    "GenAI/Audio": FORME_A,
    "GenAI/Video": FORME_A,
    "GenAI/Texte": FORME_A,
    "GenAI/SemanticKernel": FORME_A,
    "GenAI/FineTuning": FORME_A,
    "GenAI/PostTraining": FORME_A,
    "GenAI/Vibe-Coding": FORME_A,
    "GenAI/RAG-et-Memoire-Semantique": FORME_A,
    "GenAI/Plateformes-Conversationnelles": FORME_A,
    "GenAI/CaseStudies": FORME_A,
    "GenAI/Security": FORME_A,
    "GenAI/3D": FORME_B,
    "GenAI/FallacyDetection": FORME_B,
    "GenAI/HumorDetection": FORME_B,
    # Tranche 3 — `ML`.
    "ML/PythonDonnees": FORME_A,
    "ML/ApprentissageProfond": FORME_A,
    "ML/Vision": FORME_A,
    "ML/Vision/Scattering": FORME_A,
    "ML/AgentsDonnees": FORME_A,
    "ML/OrchestrationAgents": FORME_A,
    "ML/ML.Net": FORME_A,
    "ML/ApprentissageSymbolique": FORME_A,
    "ML/ApprentissageParRenforcement": FORME_A,
    # Tranche 3 — `SymbolicAI`.
    "SymbolicAI/Tweety": FORME_A,
    "SymbolicAI/SolveursSMT": FORME_A,
    "SymbolicAI/SymPy": FORME_A,
    "SymbolicAI/ArgumentAnalysis": FORME_A,
    "SymbolicAI/Planners": FORME_A,
    "SymbolicAI/SemanticWeb": FORME_A,
    "SymbolicAI/SmartContracts": FORME_A,
    # Tranche 3 — `QuantConnect`. Deux clés y sont imbriquées : la plus
    # spécifique prime, `Python/research` (banc de recherche) sous `Python`
    # (sous-domaine).
    "QuantConnect/Python": FORME_A,
    "QuantConnect/research": FORME_B,
    "QuantConnect/ML-Training-Pipeline": FORME_B,
    "QuantConnect/Python/research": FORME_B,
    # Tranche 3 — `Search`.
    "Search/Part1-Foundations": FORME_A,
    "Search/Part2-CSP": FORME_A,
    "Search/Part3-Cas-pratiques": FORME_A,
    "Search/Part4-Metaheuristics": FORME_A,
    "Search/Part5-Frontieres": FORME_B,
    # Tranche 3 — `SciencesCalcul`, `cross-series`.
    "SciencesCalcul/Mathematiques": FORME_A,
    "SciencesCalcul/Physique": FORME_A,
    "SciencesCalcul/Biologie": FORME_A,
    "SciencesCalcul/Informatique": FORME_A,
    "SciencesCalcul/Droit": FORME_A,
    "SciencesCalcul/Geographie": FORME_A,
    "cross-series/AgentSystems": FORME_A,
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


def escalier_admis(forme: str | None, *, nee_d_une_descente: bool) -> bool:
    """Vrai si l'escalier en fin de numérotation est admis (doctrine §4ter).

    Deux conditions, toutes deux nécessaires :

    - la sous-série est de **forme B**, la seule pour laquelle un capstone de
      fin est accepté ; une sous-série non classée garde la lecture par défaut
      (forme A, le cas général) et `mixte` n'est pas tranché par la doctrine ;
    - elle est **née ex nihilo** (`nee_d_une_descente` faux). Née d'une
      descente, elle garde le palier de la descente quelle que soit sa forme.

    Le paramètre est obligatoire et nommé : l'appelant doit dire laquelle des
    deux naissances il mesure, la forme seule ne suffit pas.
    """
    return forme == FORME_B and not nee_d_une_descente
