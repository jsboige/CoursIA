"""Décisions pures de l'organe d'édition d'un sorry.

Ce module porte la *décision* de `TacticTools.file_replace_sorry` : la
borne de contexte, la visée du sorry (et son repli quand la ligne demandée
ne porte pas de sorry), l'indentation relative du remplacement, le
traitement d'un sorry « inline » (une déclaration qui porte son sorry sur
la même ligne), la forme des messages de refus et la forme du résultat. Il ne
fait **aucune** action : il ne lit ni n'écrit de fichier, n'appelle pas
l'organe de compilation, ne journalise rien, ne consulte aucune horloge et
n'ouvre aucune connexion.

Pourquoi un module à part
---------------------------
`tools.py` est un module épais : il mélange la décision (ce que l'agent
peut faire) et l'exécution (lecture et écriture disque, appel à l'organe
de compilation, journalisation). Une décision pure doit être testable
seule, sans Lean 4, sans réseau et sans le harnais ; c'est ce que permet
ce module.

Il est **stdlib-only et sans aucun import relatif** : il se charge donc
aussi bien par chemin de fichier (comme `forensic_guards.py` et
`size_guard.py`, voir leur docstring) que par le paquet
`prover.replace_sorry_policy`. Un test de pureté sur l'arbre syntaxique
vérifie cette promesse (voir
`tests/test_prover_replace_sorry_policy.py`).

Ce que le module ne fait pas
----------------------------
Les *mesures* restent dans l'organe : dire si le sorry visé est le corps
d'une définition (`lean_utils.sorry_is_def_body`), compter les
`sorry` d'un texte (`lean_utils.count_real_sorries`), compter les
`axiom` (`forensic_guards._count_axiom_declarations`) et détecter
une relocation de `sorry`
(`forensic_guards._check_sorry_relocation`) sont des lectures de l'état
du monde, pas des décisions. L'organe les effectue et passe les valeurs
mesurées ici ; ce module en tire le verdict.
"""

from __future__ import annotations

import json
import re
from dataclasses import dataclass
from typing import Any, Dict, List, Optional, Sequence, Set, Tuple

__all__ = [
    "InlineDeclarationPlan",
    "axiom_guard_refusal",
    "build_failure_result",
    "context_boundary_refusal",
    "def_body_guard_refusal",
    "indentation_of",
    "inline_declaration_plan",
    "line_out_of_range_refusal",
    "nearest_sorry_line",
    "no_file_configured",
    "no_sorry_nearby_refusal",
    "rebase_replacement",
    "relocation_guard_refusal",
    "size_guard_refusal",
    "spliced_content",
    "stub_guard_refusal",
    "sorry_guard_refusal",
    "success_result",
    "unexpected_failure",
]


# Déclaration « inline » : une ligne qui porte à la fois l'en-tête
# `theorem`/`lemma` et le `sorry` à remplacer. Le groupe 1 garde
# l'en-tête jusqu'au `:=` ; la preuve est réécrite sous l'en-tête.
_INLINE_DECLARATION_RE = re.compile(
    r"^(\s*(?:theorem|lemma)\s+[^\n]*?\s*:=\s*)(?:by\s+)?sorry\s*(?:--.*)?$"
)

# Un remplacement d'un sorry inline ne peut pas être une déclaration :
# cela réécrirait le théorème au lieu de le prouver.
_DECLARATION_HEAD_RE = re.compile(
    r"(?:theorem|lemma|def|abbrev|instance|axiom)\b"
)


@dataclass(frozen=True)
class InlineDeclarationPlan:
    """Résultat du traitement d'un sorry « inline ».

    `replacement_lines` est la liste des lignes qui remplacent le sorry ;
    elle est vide quand `refusal` est non vide (le cas ordinaire n'a pas
    de plan : la liste du remplacement est reprise telle quelle).
    """

    replacement_lines: Tuple[str, ...]
    refusal: Optional[str]


def no_file_configured() -> str:
    """Refus quand aucun fichier cible n'est configuré."""
    return json.dumps({"error": "No file configured"})


def context_boundary_refusal(sorry_line: int, target: int,
                              context_boundary: int) -> Optional[str]:
    """Refus quand la ligne visée est trop loin du sorry visé.

    `target` est la ligne du sorry de la session (`_sorry_ctx`) ;
    `context_boundary` est la demi-fenêtre de l'organe (40 par défaut).
    Renvoie `None` quand la ligne est acceptée.
    """
    if abs(sorry_line - target) > context_boundary:
        return json.dumps({
            "error": f"BLOCKED: line {sorry_line} is too far from target sorry at line {target}. "
                     f"Only modify lines within ±{context_boundary} of the sorry.",
        }, ensure_ascii=False)
    return None


def line_out_of_range_refusal(sorry_line: int,
                               line_count: int) -> Optional[str]:
    """Refus quand la ligne demandée est hors du fichier.

    Les bornes sont 1-based et inclusives ; `line_count` est le nombre de
    lignes du fichier lu. Renvoie `None` quand la ligne existe.
    """
    if sorry_line < 1 or sorry_line > line_count:
        return json.dumps({"error": f"Line {sorry_line} out of range"})
    return None


def nearest_sorry_line(lines: Sequence[str], sorry_line: int,
                       real_sorry_lines: Optional[Set[int]] = None
                       ) -> Optional[int]:
    """Trouve la ligne qui porte réellement un `sorry`.

    La ligne demandée peut viser à côté : les numéros de ligne changent
    (insertion, suppression) et l'agent vise l'ancienne position. On
    cherche alors la ligne qui porte un `sorry`, la plus proche de la
    ligne demandée ; à distance égale, la plus basse l'emporte.

    ``real_sorry_lines`` (#1453, passe 40) : ensemble 1-based des lignes
    porteuses d'un VRAI jeton, rendu par ``lean_utils.find_real_sorry_lines``
    (scanner de commentaires sur le fichier entier). Quand il est fourni,
    seules ces lignes sont candidates : la prose « sorry » d'une docstring
    n'est pas le trou. Sans lui, le test historique par sous-chaîne
    ``"sorry" in line`` reste en place (appelants 2-arguments).

    Renvoie `None` quand aucune ligne ne porte de `sorry`.
    """
    candidates = []
    for index, line in enumerate(lines):
        number = index + 1
        is_match = (number in real_sorry_lines
                    if real_sorry_lines is not None else "sorry" in line)
        if is_match:
            candidates.append((abs(number - sorry_line), number))
    if not candidates:
        return None
    candidates.sort()
    return candidates[0][1]


def no_sorry_nearby_refusal(sorry_line: int, sorry_text: str) -> str:
    """Refus quand la ligne demandée ne porte pas de `sorry`.

    `sorry_text` est le texte de la ligne demandée ; il est tronqué à
    80 caractères, comme dans le message d'origine.
    """
    return json.dumps({
        "error": f"Line {sorry_line} doesn't contain 'sorry' and no sorry found nearby: "
                 f"{sorry_text[:80]}",
    })


def indentation_of(text: str) -> int:
    """Indentation (nombre de blancs à gauche) d'une ligne."""
    return len(text) - len(text.lstrip())


def def_body_guard_refusal(sorry_line: int, sorry_text: str) -> str:
    """Refus quand le sorry visé est le corps d'une définition.

    Remplir le corps d'une `def`/`abbrev`/`instance`/`structure`/
    `inductive`/`class` est un acte de conception, pas une preuve : ce
    que l'objet *est* relève d'un humain (#12658).
    """
    return json.dumps({
        "error": (f"BLOCKED by def-body guard: the sorry at line "
                  f"{sorry_line} IS the body of a definition "
                  f"(def/abbrev/instance/structure/inductive/"
                  f"class, after its ':='). Filling a definition "
                  f"body is a design decision, not a proof — a "
                  f"human must decide what the object IS (#12658)."),
        "replaced": sorry_text.strip(),
    }, ensure_ascii=False)


def rebase_replacement(replacement: str, indent: int) -> List[str]:
    """Recale l'indentation du remplacement sur celle du sorry visé.

    L'indentation *relative* du remplacement est conservée : la plus petite
    indentation des lignes non vides sert de base, et chaque ligne est
    décalée de `indent`. Les lignes vides sont sautees.
    """
    raw_lines = replacement.rstrip().split("\n")
    non_empty = [line for line in raw_lines if line.strip()]
    min_indent = min((len(line) - len(line.lstrip()) for line in non_empty),
                      default=0)

    replacement_lines: List[str] = []
    for line in raw_lines:
        if line.strip():
            relative_indent = len(line) - len(line.lstrip()) - min_indent
            new_indent = " " * (indent + max(0, relative_indent))
            replacement_lines.append(new_indent + line.strip())
    return replacement_lines


def inline_declaration_plan(old_line: str, replacement_lines: Sequence[str],
                             indent: int) -> InlineDeclarationPlan:
    """Traite un sorry porté par une déclaration sur la même ligne.

    Quand la ligne visée est de la forme `theorem ... := by sorry`, le
    remplacement doit être une *preuve* : l'en-tête est conservé et la
    preuve est écrite dessous. Un remplacement qui serait lui-même une
    déclaration est refusé, car il réécrirait le théorème au lieu de le
    prouver.
    """
    inline_decl = _INLINE_DECLARATION_RE.match(old_line)
    if inline_decl is None:
        return InlineDeclarationPlan(replacement_lines=tuple(replacement_lines),
                                     refusal=None)

    lines = list(replacement_lines)
    if not lines or _DECLARATION_HEAD_RE.match(lines[0].lstrip()):
        return InlineDeclarationPlan(
            replacement_lines=(),
            refusal=json.dumps({
                "error": "BLOCKED: replace the inline sorry with proof tactics, not a declaration",
                "replaced": old_line.strip(),
            }, ensure_ascii=False))

    if lines[0] == "by":
        lines = lines[1:]
    elif lines[0].startswith("by "):
        lines[0] = lines[0][3:]
    if not lines:
        return InlineDeclarationPlan(
            replacement_lines=(),
            refusal=json.dumps({"error": "BLOCKED: inline sorry requires proof tactics"}))

    body_indent = min(len(line) - len(line.lstrip()) for line in lines)
    proof_indent = " " * (indent + 2)
    return InlineDeclarationPlan(
        replacement_lines=(inline_decl.group(1).rstrip() + " by",
                           *(proof_indent + line[body_indent:] for line in lines)),
        refusal=None)


def spliced_content(content: str, sorry_line: int,
                    replacement_lines: Sequence[str]) -> str:
    """Contenu du fichier après remplacement du sorry visé.

    La ligne visée est remplacée par les lignes du remplacement (une ligne
    peut en donner plusieurs).
    """
    lines = content.split("\n")
    lines[sorry_line - 1:sorry_line] = list(replacement_lines)
    return "\n".join(lines)


def size_guard_refusal(message: str) -> str:
    """Enveloppe de refus du garde de taille de fichier."""
    return json.dumps({"error": message}, ensure_ascii=False)


def stub_guard_refusal(message: str, replaced: str) -> str:
    """Enveloppe de refus du garde de placeholder non compilable."""
    return json.dumps({"error": message,
                       "replaced": replaced},
                      ensure_ascii=False)


def axiom_guard_refusal(new_axiom_count: int, original_axiom_count: int,
                        replaced: str) -> Optional[str]:
    """Refus quand l'édition introduit de nouvelles déclarations `axiom`.

    Axiom guard: block edits that introduce new `axiom` declarations. The
    prover can game sorry_guard by replacing `lemma foo := by sorry` with
    `axiom foo` (sorry count drops, build passes, proof lost).

    Renvoie `None` quand le compteur n'augmente pas.
    """
    if new_axiom_count > original_axiom_count:
        return json.dumps({
            "error": f"BLOCKED by axiom guard: {new_axiom_count} axioms > original {original_axiom_count}. "
                     f"Replacing `lemma ... := by sorry` with `axiom ...` is not a valid proof. "
                     f"Decompose the goal with `have` sub-goals instead.",
            "replaced": replaced,
            "axiom_count": new_axiom_count,
            "original_axiom_count": original_axiom_count,
        }, ensure_ascii=False)
    return None


def relocation_guard_refusal(is_relocation: bool, sorry_defs: Set[str],
                              called: Set[str], sorry_count: int,
                              replaced: str) -> Optional[str]:
    """Refus quand l'édition relocalise un `sorry` au lieu de le prouver.

    Le prover peut fermer un `sorry` existant en appelant un nouveau
    lemme défini avec `sorry` ailleurs : le compteur global baisse sans
    que le problème mathématique soit résolu. Renvoie `None` quand il
    n'y a pas de relocation.
    """
    if not is_relocation:
        return None
    return json.dumps({
        "error": f"BLOCKED by sorry-relocation guard: replacement calls fresh sorry "
                 f"definition(s): {called}. Sorry relocation is not a proof. "
                 f"Prove the sorry inline with real tactics.",
        "replaced": replaced,
        "global_sorry": sorry_count,
        "fresh_sorry_defs": list(sorry_defs),
        "called_sorry_defs": list(called),
    }, ensure_ascii=False)


def sorry_guard_refusal(sorry_count: int, ceiling: int,
                        original_sorry_count: int, decomposition_budget: int,
                        replaced: str) -> Optional[str]:
    """Refus quand le compteur de `sorry` dépasse le plafond.

    Le plafond est le compteur d'origine plus le budget de décomposition :
    décomposer un `sorry` en sous-`sorry` qui compilent est un progrès
    structurel légitime. Renvoie `None` quand le compteur reste dans le
    budget.
    """
    if sorry_count > ceiling:
        return json.dumps({
            "error": f"BLOCKED by sorry guard: {sorry_count} sorry > ceiling {ceiling}. "
                     f"You have a {decomposition_budget}-sorry decomposition budget on top of the {original_sorry_count} originals; you've exhausted it. "
                     f"Discharge some sub-sorries before adding more.",
            "replaced": replaced,
            "sorry_count": sorry_count,
            "ceiling": ceiling,
        }, ensure_ascii=False)
    return None


def build_failure_result(build_error: Dict[str, Any], replaced: str) -> str:
    """Enveloppe de l'échec de compilation : le diagnostic plus la ligne."""
    payload = dict(build_error)
    payload["replaced"] = replaced
    return json.dumps(payload, ensure_ascii=False)


def success_result(replaced: str, new_lines: int, sorry_count: int,
                   best_sorry_count: int, build_check: bool) -> str:
    """Forme du résultat réussi de l'édition d'un sorry."""
    return json.dumps({
        "replaced": replaced,
        "new_lines": new_lines,
        "new_sorry_count": sorry_count,
        "best_sorry_count": best_sorry_count,
        "build_check": "passed" if build_check else "skipped",
        "snapshot_updated": build_check,
    }, ensure_ascii=False)


def unexpected_failure(message: str) -> str:
    """Enveloppe de l'échec inattendu de l'édition (exception propagée)."""
    return json.dumps({"error": message})
