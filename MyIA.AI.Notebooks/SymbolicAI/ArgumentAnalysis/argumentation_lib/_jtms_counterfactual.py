# =============================================================================
# Adaptation locale déclarée d'EPITA-IS (2025-Epita-Intelligence-Symbolique)
# Sources amont (pin 9f1ecd05a16600b1bc47f86bca2c2e51e495a898) :
#   - producteur : argumentation_analysis/orchestration/invoke_callables.py
#                  L3812-L3949, `_jtms_counterfactual_withdrawals` (issue #3547)
#   - lecteur    : argumentation_analysis/reporting/restitution/
#                  act3_conclusion_plugin.py L2014-L2077,
#                  `_jtms_counterfactual_finding` (issues #3547, #3570)
#   - témoin     : tests/unit/argumentation_analysis/orchestration/
#                  test_jtms_counterfactual_u5.py
# Source LICENSE: MIT (Copyright (c) 2025 jsboigeEpita)
# CoursIA copy: MyIA.AI.Notebooks/SymbolicAI/ArgumentAnalysis/argumentation_lib/
#               _jtms_counterfactual.py
# Copy LICENSE : MIT (inherited from upstream)
# Issue de pilotage #16457 (tronc EPITA, lot 4) -- See #16457, See #29732
#
# NOT-VERBATIM : adaptation locale déclarée, pas un re-vendor du tronc. Les
# deux fonctions amont vivent dans des fichiers qui ne sont pas vendés ici
# (`invoke_callables.py` pèse 18 010 lignes et tient la session Tweety via
# jpype ; `act3_conclusion_plugin.py` dépend de `StructuredArgFinding`, de la
# taxonomie de rendu et de la lecture des joueurs). Le geste de l'amont est
# conservé -- retirer chaque prémisse UNE PAR UNE sur une COPIE du réseau, lire
# ce qui tombe, n'écrire « le reste tient » que s'il reste quelque chose -- et
# les écarts sont ceux de l'organe disponible ici, nommés un par un :
#
# 1. Le réseau n'est pas une session Tweety mais tout objet exposant la surface
#    du moteur de la série (`Argumentation-06-JTMS`, cellule [2]) : `beliefs`
#    (noms itérables), `justifications` (objets à `conclusion`, `in_list`,
#    `out_list`), `label() -> {nom: "IN"/"OUT"}`, `retract(nom)`. Le carnet
#    passe donc son propre `JTMS`, sans qu'aucune classe ne soit dupliquée ici.
# 2. La copie est `copy.deepcopy` + `retract(prémisse)`, là où l'amont appelle
#    `jtms.copy()` puis `set_belief_validity(prémisse, False)`. Le moteur local
#    n'a pas de couche de faits : l'étiquetage est un point fixe recalculé, donc
#    la passe de « libération sur la structure » de l'amont (#3570) n'a pas
#    d'objet ici -- rien ne reste IN sur une justification morte.
# 3. Pas de croyances de comptabilité (`FALLACY:*`, `defeat:*`,
#    `_CONTRADICTION_`) : le moteur local n'en produit aucune. Les candidates
#    sont les croyances IN qui prémissent au moins une arête de support.
# 4. Les chutes sont rendues en ordre de cascade (profondeur depuis la prémisse
#    retirée, puis nom) -- même lecture que `retraction_chain` de la cellule
#    [2], et l'amont les rend déjà « falls in cascade order ».
# 5. Pas de `premise_unit_id` ni de clause de persona : le moteur local nomme
#    ses croyances et ne porte pas les joueurs de l'acte III. La phrase rendue
#    est celle de l'issue, jusqu'à « le reste tient » inclus.
# =============================================================================
"""Contrefactuel JTMS : ce qui tomberait si une prémisse était retirée (#3547).

Le carnet 06-JTMS enseigne la cascade dans le sens où elle arrive : un
sophisme discrédite une prémisse, la chaîne de rétractation nomme ce qui EST
tombé. Ce module répond à l'autre question : quelle prémisse porte un poids
qu'elle n'affiche pas, c'est-à-dire laquelle, retirée, ferait perdre à
d'autres croyances leur seule justification ? La réponse se mesure sur une
COPIE du réseau ; les étiquettes, la chaîne et la trace du réseau d'origine ne
bougent pas.

Un réseau à deux croyances `A -> B` n'a pas de reste : la phrase s'arrête à la
chute, elle n'écrit pas « le reste tient » sur un vide (#3570).
"""

from __future__ import annotations

import copy
from typing import Any, Callable, Dict, List, Optional, Set, Tuple

#: #3570 -- la borne de la passe amont, reprise telle quelle. Le coût croît avec
#: la population de croyances (200 croyances = 28,67 s mesurés en amont sur des
#: chaînes synthétiques) ; quand la borne tire, le troisième terme du retour le
#: dit, et le compte dénombre les prémisses INTERROGÉES, jamais la population.
COUNTERFACTUAL_PREMISE_CAP = 25

_FAR = float("inf")


def _positive_deps(network: Any) -> Dict[str, Set[str]]:
    """Arêtes de dépendance POSITIVE : prémisse -> conclusion.

    Même lecture que `_positive_deps` du moteur de la cellule [2] : le
    `out_list` exprime une défense, pas un soutien, et n'entre pas ici.
    """
    deps: Dict[str, Set[str]] = {name: set() for name in network.beliefs}
    for justification in network.justifications:
        for premise in justification.in_list:
            deps.setdefault(premise, set()).add(justification.conclusion)
    return deps


def _depth_from(premise: str, deps: Dict[str, Set[str]]) -> Dict[str, float]:
    """Distance de cascade depuis `premise`, en largeur (les plus proches d'abord)."""
    depth: Dict[str, float] = {premise: 0.0}
    frontier = [premise]
    level = 0.0
    while frontier:
        level += 1.0
        following: List[str] = []
        for cause in frontier:
            for conclusion in sorted(deps.get(cause, ())):
                if conclusion in depth:
                    continue
                depth[conclusion] = level
                following.append(conclusion)
        frontier = following
    return depth


def counterfactual_withdrawals(
    network: Any,
    *,
    text_of: Optional[Callable[[str], str]] = None,
    cap: int = COUNTERFACTUAL_PREMISE_CAP,
) -> Tuple[List[Dict[str, Any]], int, bool]:
    """Ce qui perdrait sa seule justification si une prémisse était retirée.

    Pour chaque croyance IN qui premisse au moins une arête de support, retire
    la prémisse sur une copie du réseau, ré-étiquette la copie, et relève les
    croyances qui sont passées de IN à OUT. Une croyance qui garde un second
    support vivant ne tombe pas : la passe mesure la structure des
    justifications, pas l'accessibilité du graphe (contrôle de mutation).

    Une croyance jamais IN avant le retrait n'est jamais une chute : la
    question ne porte que sur ce qui tenait.

    Args:
        network: objet exposant `beliefs`, `justifications` (`conclusion`,
            `in_list`, `out_list`), `label()` et `retract(nom)`.
        text_of: rend le texte affichable d'un nom (défaut : le nom).
        cap: nombre maximal de prémisses interrogées.

    Returns:
        ``(withdrawals, tested, capped)`` -- les retraits qui font tomber au
        moins une croyance (prémisse, texte, chutes en ordre de cascade,
        ``rest_stands``), le nombre de prémisses interrogées, et le drapeau qui
        dit si la borne a arrêté la passe.
    """
    text_of = text_of or (lambda name: name)
    before = network.label()
    deps = _positive_deps(network)

    premised: Set[str] = set()
    for justification in network.justifications:
        premised.update(justification.in_list)

    candidates = [
        name
        for name in sorted(network.beliefs)
        if before.get(name) == "IN" and name in premised
    ]

    withdrawals: List[Dict[str, Any]] = []
    tested = 0
    for premise in candidates:
        if tested >= cap:
            break
        tested += 1
        copie = copy.deepcopy(network)
        copie.retract(premise)
        after = copie.label()
        depth = _depth_from(premise, deps)

        fallen = [
            name
            for name in network.beliefs
            if name != premise
            and before.get(name) == "IN"
            and after.get(name) == "OUT"
        ]
        if not fallen:
            continue
        fallen.sort(key=lambda name: (depth.get(name, _FAR), name))
        rest_stands = any(
            name != premise
            and before.get(name) == "IN"
            and after.get(name) == "IN"
            for name in network.beliefs
        )
        withdrawals.append(
            {
                "premise": premise,
                "text": text_of(premise),
                "falls": [{"name": name, "text": text_of(name)} for name in fallen],
                "rest_stands": rest_stands,
            }
        )
    return withdrawals, tested, tested < len(candidates)


def counterfactual_sentence(entry: Dict[str, Any]) -> str:
    """La phrase canonique de l'issue pour un retrait mesuré (#3547).

    « si « P » est retiré, « Q » perd sa seule justification ; le reste tient ».
    « le reste tient » n'est écrit que sur un reste réel (#3570) : sur un
    réseau à deux croyances, la chute emporte tout et la phrase s'arrête là.
    """
    premise = str(entry.get("text") or entry.get("premise") or "").strip()
    falls = [
        str(fall.get("text") or fall.get("name") or "").strip()
        for fall in entry.get("falls") or []
        if str(fall.get("text") or fall.get("name") or "").strip()
    ]
    if not premise or not falls:
        return ""
    listed = " et ".join(f"« {text} »" for text in falls)
    verb = (
        "perd sa seule justification"
        if len(falls) == 1
        else "perdent leur seule justification"
    )
    sentence = f"si « {premise} » est retiré, {listed} {verb}"
    if entry.get("rest_stands", True):
        sentence += " ; le reste tient"
    return sentence
