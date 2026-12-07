"""Décisions pures de l'organe d'édition par plage de lignes.

Ce module porte la *décision* de ``TacticTools.file_replace_lines`` : la
validation des bornes, le calcul de la plage de lignes, la forme des
messages de refus et la forme du résultat. Il ne fait **aucune** action :
il ne lit ni n'écrit de fichier, n'appelle pas l'organe de compilation,
ne journalise rien, ne consulte aucune horloge et n'ouvre aucune connexion.

Pourquoi un module à part
-------------------------
``tools.py`` est un module épais : il mélange la décision (ce que l'agent
peut faire) et l'exécution (lecture et écriture disque, appel à l'organe
de compilation, journalisation). Une décision pure doit être testable
seule, sans Lean 4, sans réseau et sans le harnais ; c'est ce que permet
ce module.

Il est **stdlib-only et sans aucun import relatif** : il se charge donc
aussi bien par chemin de fichier (comme ``forensic_guards.py`` et
``size_guard.py``, voir leur docstring) que par le paquet
``prover.replace_lines_policy``. Un test de pureté sur l'arbre syntaxique
vérifie cette promesse (voir ``tests/test_prover_replace_lines_policy.py``).

Ce que le module ne fait pas
----------------------------
Les *mesures* restent dans l'organe : compter les ``sorry`` d'un texte
(``lean_utils.count_real_sorries``), compter les ``axiom``
(``forensic_guards._count_axiom_declarations``) et détecter une
relocation de ``sorry`` (``forensic_guards._check_sorry_relocation``)
sont des lectures de l'état du monde, pas des décisions. L'organe les
effectue et passe les valeurs mesurées ici ; ce module en tire le verdict.
"""

from __future__ import annotations

import json
import re
from dataclasses import dataclass
from typing import Any, Dict, List, Optional, Sequence, Set, Tuple

__all__ = [
    "ReplacementPlan",
    "axiom_guard_refusal",
    "build_failure_result",
    "context_boundary_refusal",
    "no_file_configured",
    "old_range",
    "relocation_guard_refusal",
    "replacement_plan",
    "size_guard_refusal",
    "sorry_ceiling",
    "sorry_guard_refusal",
    "structural_boundary_refusal",
    "stub_guard_refusal",
    "success_result",
    "unexpected_failure",
]


# Facteur d'élargissement de la fenêtre du sorry visé pour les éditions par
# plage : plus large que pour l'édition d'un sorry unique.
# Wider for range edits (Feature 2: raised from *4)
_RANGE_EDIT_BOUNDARY_FACTOR = 6

# Mots-clés qui ouvrent une structure Lean : remplacer une plage qui les
# traverse revient à remplacer plusieurs théorèmes d'un coup. Même liste que
# celle utilisée par l'organe avant l'extraction (#26364, tranche T7).
_STRUCTURE_KEYWORDS = re.compile(
    r'^\s*(theorem|lemma|def|instance|section|end|namespace|open|'
    r'variable|abbreviation|structure|class|inductive)\b'
)

# Marqueurs de commentaires « protégés » : ils portent une explication
# humaine qui doit survivre à la réécriture du bloc de preuve.
_PROTECTED_MARKERS = (
    "PROOF STRATEGY", "TODO:", "FIXME:", "NOTE:",
    "KEY LEMMAS", "KEY MATHLIB", "STRATEGY:",
    "RECOMMENDED SUB-LEMMAS", "CRITICAL ERROR", "CRITICAL RULES",
)


@dataclass(frozen=True)
class ReplacementPlan:
    """Résultat du calcul de la plage remplacée.

    ``new_file_content`` est le contenu complet du fichier après
    remplacement ; ``preserved`` liste les lignes de commentaire protégées
    qui ont été réinsérées en tête du remplacement (vide si aucune).
    """

    new_file_content: str
    preserved: Tuple[str, ...]


def no_file_configured() -> str:
    """Refus quand aucun fichier cible n'est configuré."""
    return json.dumps({"error": "No file configured"})


def context_boundary_refusal(start: int, end: int, target: int,
                             context_boundary: int) -> Optional[str]:
    """Refus quand la plage sort de la fenêtre du sorry visé.

    ``context_boundary`` est la demi-fenêtre de l'organe (40 par défaut) ;
    la fenêtre appliquée aux éditions par plage est élargie par
    ``_RANGE_EDIT_BOUNDARY_FACTOR``. ``target`` est la ligne du sorry visé.
    Renvoie ``None`` quand la plage est acceptée.
    """
    boundary = context_boundary * _RANGE_EDIT_BOUNDARY_FACTOR
    if end < target - boundary or start > target + boundary:
        return json.dumps({
            "error": f"BLOCKED: range {start}-{end} is too far from target sorry at line {target}. "
                     f"Only modify lines within ±{boundary} of the sorry.",
        }, ensure_ascii=False)
    return None


def structural_boundary_refusal(content: str, start: int,
                                 end: int) -> Optional[str]:
    """Refus quand la plage traverse des mots-clés structurels.

    Une plage large qui contient au moins un mot-clé structurel et qui
    couvre plus de trois lignes est refusée : l'agent doit utiliser
    ``file_replace_sorry()`` ou demander explicitement le franchissement
    structurel. Renvoie ``None`` quand la plage est acceptée.
    """
    lines_precheck = content.split("\n")
    range_size = end - start + 1
    range_structs = sum(
        1 for i in range(start - 1, min(end, len(lines_precheck)))
        if _STRUCTURE_KEYWORDS.match(lines_precheck[i])
    )
    # Block large ranges crossing structural boundaries
    if range_structs > 0 and range_size > 3:
        struct_lines = [
            f"L{i+1}: {lines_precheck[i].strip()[:60]}"
            for i in range(start - 1, min(end, len(lines_precheck)))
            if _STRUCTURE_KEYWORDS.match(lines_precheck[i])
        ]
        return json.dumps({
            "error": f"BLOCKED: range {start}-{end} contains structural keywords "
                     f"(theorem/end/section/def). Use file_replace_sorry() instead "
                     f"or set allow_structural=True. Structural lines found:\n"
                     + "\n".join(struct_lines),
        }, ensure_ascii=False)
    return None


def old_range(content: str, start: int, end: int) -> Tuple[List[str], str]:
    """Calcule la plage visée et son texte brut.

    Les bornes sont 1-based et inclusives. Une borne ``end`` supérieure au
    fichier est ramenée à la fin du fichier ; une plage vide (borne
    supérieure inférieure à la borne inférieure) donne une liste vide et un
    texte vide. Renvoie ``(lignes remplacées, texte remplacé)``.
    """
    lines = content.split("\n")
    old_lines = lines[start - 1:end] if end <= len(lines) else lines[start - 1:]
    return old_lines, "\n".join(old_lines)


def replacement_plan(content: str, start: int, end: int, new_content: str,
                     old_lines: Sequence[str]) -> ReplacementPlan:
    """Calcule le contenu du fichier après remplacement de la plage.

    Comment preservation guard (Cycle 25 ai-01 trace fix): detect protected
    comment markers in old_lines that the agent would silently strip. Markers
    indicate human-curated explanations that must survive proof-block
    rewrites. If found AND absent from new_content, prepend them to the
    replacement to preserve the documentation.
    """
    lines = content.split("\n")
    new_lines = new_content.split("\n")

    protected = []
    for line in old_lines:
        stripped = line.strip()
        if not stripped.startswith("--"):
            continue
        for marker in _PROTECTED_MARKERS:
            if marker in stripped:
                protected.append(line)
                break
    preserved: List[str] = []
    if protected:
        preserved = [p for p in protected if p.strip() not in new_content]
    if preserved:
        new_lines = preserved + new_lines

    lines[start - 1:end if end <= len(lines) else len(lines)] = new_lines
    return ReplacementPlan(new_file_content="\n".join(lines),
                           preserved=tuple(preserved))


def size_guard_refusal(message: str) -> str:
    """Enveloppe de refus du garde de taille de fichier."""
    return json.dumps({"error": message}, ensure_ascii=False)


def stub_guard_refusal(message: str, start: int, end: int) -> str:
    """Enveloppe de refus du garde de placeholder non compilable."""
    return json.dumps({"error": message,
                       "replaced_lines": f"{start}-{end}"},
                      ensure_ascii=False)


def axiom_guard_refusal(new_axiom_count: int, original_axiom_count: int,
                        start: int, end: int) -> Optional[str]:
    """Refus quand l'édition introduit de nouvelles déclarations ``axiom``.

    Axiom guard: block edits that introduce new ``axiom`` declarations. The
    prover can game sorry_guard by replacing ``lemma foo := by sorry`` with
    ``axiom foo`` (sorry count drops, build passes, proof lost).

    Renvoie ``None`` quand le compteur n'augmente pas.
    """
    if new_axiom_count > original_axiom_count:
        return json.dumps({
            "error": f"BLOCKED by axiom guard: {new_axiom_count} axioms > original {original_axiom_count}. "
                     f"Replacing `lemma ... := by sorry` with `axiom ...` is not a valid proof. "
                     f"Decompose the goal with `have` sub-goals instead.",
            "replaced_lines": f"{start}-{end}",
            "axiom_count": new_axiom_count,
            "original_axiom_count": original_axiom_count,
        }, ensure_ascii=False)
    return None


def relocation_guard_refusal(is_relocation: bool, sorry_defs: Set[str],
                              called: Set[str], sorry_count: int,
                              start: int, end: int) -> Optional[str]:
    """Refus quand l'édition relocalise un ``sorry`` au lieu de le prouver.

    Le prover peut fermer un ``sorry`` existant en appelant un nouveau
    lemme défini avec ``sorry`` ailleurs : le compteur global baisse sans
    que le problème mathématique soit résolu. Renvoie ``None`` quand il
    n'y a pas de relocation.
    """
    if not is_relocation:
        return None
    return json.dumps({
        "error": f"BLOCKED by sorry-relocation guard: replacement calls fresh sorry "
                 f"definition(s): {called}. These are defined with sorry elsewhere in the file. "
                 f"This is sorry relocation, not a proof. "
                 f"Prove the sorry inline with real tactics instead of calling another sorry lemma.",
        "replaced_lines": f"{start}-{end}",
        "global_sorry": sorry_count,
        "fresh_sorry_defs": list(sorry_defs),
        "called_sorry_defs": list(called),
    }, ensure_ascii=False)


def sorry_ceiling(original_sorry_count: int,
                   decomposition_budget: int) -> int:
    """Calcule le plafond de ``sorry`` autorisé après édition.

    Remplacer un ``sorry`` par N sous-``sorry`` qui compilent est un
    progrès structurel légitime : l'agent décompose le but. Seul le cas où
    le compteur dépasse le budget de décomposition signale que le prover
    arrose des ``sorry`` au lieu de décomposer.
    """
    return original_sorry_count + decomposition_budget


def sorry_guard_refusal(sorry_count: int, ceiling: int,
                        original_sorry_count: int, decomposition_budget: int,
                        start: int, end: int) -> Optional[str]:
    """Refus quand le compteur de ``sorry`` dépasse le plafond.

    Renvoie ``None`` quand le compteur reste dans le budget de
    décomposition.
    """
    if sorry_count > ceiling:
        return json.dumps({
            "error": f"BLOCKED by sorry guard: {sorry_count} sorry > ceiling {ceiling}. "
                     f"You have a {decomposition_budget}-sorry decomposition budget on top of the {original_sorry_count} originals; you've exhausted it. "
                     f"Discharge some of the sub-sorries before adding more, or rewrite the replacement to be flatter.",
            "replaced_lines": f"{start}-{end}",
            "sorry_count": sorry_count,
            "ceiling": ceiling,
        }, ensure_ascii=False)
    return None


def build_failure_result(build_error: Dict[str, Any], start: int,
                         end: int) -> str:
    """Enveloppe de l'échec de compilation : le diagnostic plus la plage."""
    build_error["replaced_lines"] = f"{start}-{end}"
    return json.dumps(build_error, ensure_ascii=False)


def success_result(start: int, end: int, old_text: str, sorry_count: int,
                   best_sorry_count: int, build_check: bool) -> str:
    """Forme du résultat réussi de l'édition par plage."""
    return json.dumps({
        "replaced_lines": f"{start}-{end}",
        "old_text_preview": old_text[:200],
        "new_sorry_count": sorry_count,
        "best_sorry_count": best_sorry_count,
        "build_check": "passed" if build_check else "skipped",
        "snapshot_updated": build_check,
    }, ensure_ascii=False)


def unexpected_failure(message: str) -> str:
    """Enveloppe de l'échec inattendu de l'édition (exception propagée)."""
    return json.dumps({"error": message})
