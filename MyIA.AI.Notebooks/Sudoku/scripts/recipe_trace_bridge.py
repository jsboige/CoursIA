"""Pont entre les recettes candidates et le controle de derivation natif (#32086).

Le controle de derivation natif (``trace_document``) ne connait que les noms de
``InferenceSolver.RULE_ORDER`` ; sa fidelite est stricte : la regle nommee,
rejouee sur l'etat declare de l'etape, doit produire **exactement** les
placements et eliminations declares (``_check_fidelity``). Une inference de
recette (``recipe_kernel``) n'est donc representable dans un document de trace
que si une regle nommee produit le meme effet sur le meme etat.

Le module rend cette correspondance mesurable, sans la supposer :

- une inference de recette qui **egale** l'effet d'une regle nommee sur l'etat
  est ``represented`` : un document de trace portant ce nom la couvre ;
- une inference **vraie** (compatible avec la solution unique) qu'aucune regle
  nommee ne reproduit est refusee par le controle de fidelite, sous deux formes
  distinctes :
  - ``true_but_other_effect`` : la recette est la transcription d'une regle
    connue, mais la regle nommee choisit une autre prise sur cet etat (ordre de
    liaison different) ;
  - ``non_representable`` : la recette n'a pas de transcription nommee ;
- une inference qui contredit la solution unique est ``invalid`` : l'oracle la
  rejette.

Trois grandeurs sont rapportees separement, comme la feuille le demande :
fidelite (la regle nommee reproduit-elle l'effet ?), correction sur l'instance
(l'effet est-il compatible avec la solution unique ?) et couverture du domaine
(six transcriptions pour cinq noms, dont deux orientations de ``pointing_pair``,
pas les vingt-huit de ``RULE_ORDER``). ``transcribed_rule`` ne conserve que le
nom, pas l'orientation. Le classement va de la recette vers les regles : une
recette muette est ``no_match`` meme si sa regle nommee tire. Un exemple
fini ne prouve pas une correction generale ; l'oracle exact recherche lui-meme,
ce qui ne transforme pas la trace de l'inference en recherche sans gomme.
"""
from __future__ import annotations

import sys
from collections.abc import Sequence
from dataclasses import dataclass, field
from pathlib import Path
from typing import Optional

_SCRIPTS = Path(__file__).resolve().parent
_SUDOKU = _SCRIPTS.parent
for _path in (str(_SUDOKU), str(_SUDOKU / "scripts")):
    if _path not in sys.path:
        sys.path.insert(0, _path)

import recipe_kernel as rk                                    # noqa: E402
import recipe_search as rs                                    # noqa: E402
import trace_document as td                                   # noqa: E402
from inference_trace import InferenceSolver, grid_to_string   # noqa: E402

KIND_REPRESENTED = "represented"
KIND_TRUE_OTHER = "true_but_other_effect"
KIND_NON_REPRESENTABLE = "non_representable"
KIND_INVALID = "invalid"
KIND_NO_MATCH = "no_match"


@dataclass
class BridgeVerdict:
    """Verdict d'une inference de recette confrontee au controle natif."""

    recipe: str
    puzzle: str
    kind: str
    rule: Optional[str] = None
    transcribed_as: Optional[str] = None
    recipe_placements: list[tuple[int, int, int]] = field(default_factory=list)
    recipe_eliminations: list[tuple[int, int, int]] = field(default_factory=list)
    rule_placements: list[tuple[int, int, int]] = field(default_factory=list)
    rule_eliminations: list[tuple[int, int, int]] = field(default_factory=list)
    oracle_valid: Optional[bool] = None
    reasons: list[str] = field(default_factory=list)


def _triplets(pairs: Sequence[tuple[int, int]]) -> list[tuple[int, int, int]]:
    return sorted((cell // 9, cell % 9, digit) for cell, digit in pairs)


def transcribed_rule(recipe: rk.Recipe) -> Optional[str]:
    """Nom de la regle nommee dont ``recipe`` est la transcription, sinon None."""
    key = rs.canonical_key(recipe)
    for candidate in rk.TRANSCRIPTIONS:
        if rs.canonical_key(candidate) == key:
            return candidate.name
    return None


def rule_effects(puzzle: str, rule: str
                 ) -> Optional[tuple[list[tuple[int, int, int]],
                                     list[tuple[int, int, int]]]]:
    """Effet du premier pas de ``rule`` sur l'etat initial de ``puzzle``.

    Rend ``None`` si la regle ne tire pas sur cet etat.
    """
    if rule not in InferenceSolver.RULE_ORDER:
        raise rk.RecipeError(f"regle inconnue : {rule}")
    trace = InferenceSolver(puzzle).solve(rules=[rule], max_steps=1)
    if not trace.steps:
        return None
    step = trace.steps[0]
    return (sorted(tuple(p) for p in step.placements),
            sorted(tuple(e) for e in step.eliminations))


def valid_against_solution(placements: Sequence[tuple[int, int, int]],
                           eliminations: Sequence[tuple[int, int, int]],
                           solution: Sequence[int]) -> bool:
    """Compatibilite d'un effet avec la solution unique (81 cases, valeurs 1..9)."""
    if any(solution[9 * r + c] != d for r, c, d in placements):
        return False
    if any(solution[9 * r + c] == d for r, c, d in eliminations):
        return False
    return True


def classify(recipe: rk.Recipe, puzzle: str, solution: Sequence[int]) -> BridgeVerdict:
    """Classe l'inference de ``recipe`` sur l'etat initial de ``puzzle``.

    L'ordre des verdicts est : ``no_match`` (la recette ne mord pas), puis
    ``invalid`` (l'effet contredit la solution unique), puis ``represented``
    (une regle nommee produit exactement le meme effet), puis
    ``true_but_other_effect`` / ``non_representable`` (effet vrai qu'aucune
    regle nommee ne reproduit : le controle de fidelite le refuse).
    """
    state = rk.State.from_puzzle(puzzle)
    inference = rs._first_progress(recipe, state)
    transcribed = transcribed_rule(recipe)
    if inference is None:
        return BridgeVerdict(recipe=recipe.name, puzzle=puzzle,
                             kind=KIND_NO_MATCH, transcribed_as=transcribed)
    placements = _triplets(inference.placements)
    eliminations = _triplets(inference.eliminations)
    valid = valid_against_solution(placements, eliminations, solution)
    base = dict(recipe=recipe.name, puzzle=puzzle, transcribed_as=transcribed,
                recipe_placements=placements, recipe_eliminations=eliminations,
                oracle_valid=valid)
    if not valid:
        return BridgeVerdict(kind=KIND_INVALID, **base,
                             reasons=["effet incompatible avec la solution unique"])
    order = [transcribed] if transcribed else []
    order += [name for name in InferenceSolver.RULE_ORDER if name not in order]
    for rule in order:
        effect = rule_effects(puzzle, rule)
        if effect is not None and effect[0] == placements and effect[1] == eliminations:
            return BridgeVerdict(kind=KIND_REPRESENTED, rule=rule, **base,
                                 rule_placements=effect[0],
                                 rule_eliminations=effect[1])
    own = rule_effects(puzzle, transcribed) if transcribed else None
    if transcribed:
        kind = KIND_TRUE_OTHER
        reasons = [f"la regle nommee '{transcribed}' produit un autre effet sur cet etat"]
    else:
        kind = KIND_NON_REPRESENTABLE
        reasons = ["aucune regle nommee ne reproduit cette inference et la recette "
                   "n'a pas de transcription nommee"]
    return BridgeVerdict(kind=kind, rule=None, **base,
                         rule_placements=own[0] if own else [],
                         rule_eliminations=own[1] if own else [],
                         reasons=reasons)


def recipe_document_step(verdict: BridgeVerdict, rule: Optional[str] = None) -> dict:
    """Construit le pas initial depuis l'effet de recette, pas depuis la regle.

    ``rule`` permet de tester une attribution candidate ; sans elle, seul un
    verdict represented fournit un nom. Le controle natif reste juge final.
    """
    name = rule if rule is not None else verdict.rule
    if name not in InferenceSolver.RULE_ORDER:
        raise rk.RecipeError("une regle native connue est requise")
    if not verdict.recipe_placements and not verdict.recipe_eliminations:
        raise rk.RecipeError("une inference de recette non vide est requise")
    solver = InferenceSolver(verdict.puzzle)
    before = grid_to_string(solver.grid)
    candidates = td.candidates_snapshot(solver.cands)
    td._apply_step(solver, verdict.recipe_placements, verdict.recipe_eliminations)
    return {
        "index": 0, "rule": name, "premises": f"recette {verdict.recipe}",
        "placements": [list(p) for p in verdict.recipe_placements],
        "eliminations": [list(e) for e in verdict.recipe_eliminations],
        "grid_before": before, "candidates_before": candidates,
        "grid_after": grid_to_string(solver.grid),
    }


def verified_trace_document(puzzle: str, rule_order: Optional[Sequence[str]] = None
                            ) -> tuple[dict, td.DocumentVerdict]:
    """Document de trace natif d'une resolution complete, et son verdict."""
    rules = tuple(rule_order) if rule_order is not None else InferenceSolver.RULE_ORDER
    trace = InferenceSolver(puzzle).solve(rules=list(rules))
    doc = td.to_document(trace, rule_order=rules)
    return doc, td.verify_document(doc)
