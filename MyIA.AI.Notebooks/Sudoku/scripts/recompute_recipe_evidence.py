"""Recalcule les plages ``evidence`` des recettes de ``recipe_language.py``.

Chaque ``Recipe("nom", ..., "inference_trace.py:A-B")`` cite les lignes de
l'organe qui fondent la recette (issue #30995). Ces plages derivent des que du
code est insere au-dessus des methodes : les lots 7 a 10 de #27533 les ont
perimees une a une, sans qu'aucun test ne le voie.

Ce module est l'organe unique de la mesure : le test
``Sudoku/tests/test_recipe_language.py`` l'importe et exige que chaque plage
citee soit exactement ``[def .. derniere ligne non vide]`` de la methode cible.
La cible est la methode du meme nom, sauf pour les recettes qui enveloppent une
implementation partagee : elles citent alors le helper qui porte l'algorithme
(``SHARED_TARGETS``).

Usage :
    python recompute_recipe_evidence.py --root <racine-depot>            # mesure
    python recompute_recipe_evidence.py --root <racine-depot> --apply    # ecrit

Sans ``--apply``, rien n'est ecrit : la commande rend le tableau ancien/nouveau.
"""

from __future__ import annotations

import argparse
import re
from pathlib import Path
from typing import Dict, List, Tuple

# Recettes qui enveloppent une implementation partagee : recette -> methode citee.
SHARED_TARGETS: Dict[str, str] = {
    "x_wing": "_x_wing_base",
    "swordfish": "_fish",
    "jellyfish": "_fish",
    "naked_triple": "_naked_tuple",
    "naked_quad": "_naked_tuple",
    "hidden_pair": "_hidden_tuple",
    "hidden_triple": "_hidden_tuple",
    "hidden_quad": "_hidden_tuple",
    "finned_x_wing": "_finned_fish",
    "finned_swordfish": "_finned_fish",
}

EVIDENCE_RE = re.compile(r"inference_trace\.py:(\d+)-(\d+)")
_DEF_RE = re.compile(r"    def (\w+)\(")
_RECIPE_RE = re.compile(r'Recipe\("(\w+)"')

TRACE_REL = "MyIA.AI.Notebooks/Sudoku/scripts/inference_trace.py"
RECIPES_REL = "MyIA.AI.Notebooks/Sudoku/scripts/recipe_language.py"


def method_spans(lines: List[str]) -> Dict[str, Tuple[int, int]]:
    """Rend, par methode de l'organe, la plage ``[def, derniere ligne non vide]``."""
    starts: Dict[str, int] = {}
    for i, line in enumerate(lines, 1):
        m = _DEF_RE.match(line)
        if m:
            starts[m.group(1)] = i
    order = sorted(starts.items(), key=lambda kv: kv[1])
    spans: Dict[str, Tuple[int, int]] = {}
    for j, (name, start) in enumerate(order):
        end = order[j + 1][1] - 1 if j + 1 < len(order) else len(lines)
        while end > start and not lines[end - 1].strip():
            end -= 1
        spans[name] = (start, end)
    return spans


def expected_evidence(root: Path) -> Dict[str, str]:
    """Rend, par recette, la plage ``evidence`` attendue pour la tete mesuree.

    Une recette sans methode cible est laissee hors du dictionnaire : c'est au
    test de dire qu'elle est fautive, pas a cette fonction de l'inventer.
    """
    spans = method_spans((root / TRACE_REL).read_text(encoding="utf-8").splitlines())
    expected: Dict[str, str] = {}
    for name in _recipe_names(root):
        target = SHARED_TARGETS.get(name, "_" + name)
        if target in spans:
            start, end = spans[target]
            expected[name] = f"inference_trace.py:{start}-{end}"
    return expected


def _recipe_names(root: Path) -> List[str]:
    text = (root / RECIPES_REL).read_text(encoding="utf-8")
    return [m.group(1) for m in _RECIPE_RE.finditer(text)]


def current_evidence(root: Path) -> Dict[str, str]:
    """Rend, par recette, la plage ``evidence`` ecrite dans le fichier."""
    text = (root / RECIPES_REL).read_text(encoding="utf-8")
    heads = [(m.start(), m.group(1)) for m in _RECIPE_RE.finditer(text)]
    found: Dict[str, str] = {}
    for idx, (pos, name) in enumerate(heads):
        stop = heads[idx + 1][0] if idx + 1 < len(heads) else len(text)
        m = EVIDENCE_RE.search(text, pos, stop)
        found[name] = m.group(0) if m else ""
    return found


def plan(root: Path) -> List[Tuple[str, str, str]]:
    """Rend ``(recette, plage ecrite, plage attendue)`` pour les plages a corriger."""
    expected = expected_evidence(root)
    current = current_evidence(root)
    return [
        (name, current.get(name, ""), want)
        for name, want in expected.items()
        if current.get(name, "") != want
    ]


def apply(root: Path) -> int:
    """Reecrit les plages perimees ; rend le nombre de plages corrigees."""
    recipes = root / RECIPES_REL
    text = recipes.read_text(encoding="utf-8")
    expected = expected_evidence(root)
    heads = [(m.start(), m.group(1)) for m in _RECIPE_RE.finditer(text)]
    edits: List[Tuple[int, int, str]] = []
    for idx, (pos, name) in enumerate(heads):
        stop = heads[idx + 1][0] if idx + 1 < len(heads) else len(text)
        m = EVIDENCE_RE.search(text, pos, stop)
        if m is None or name not in expected:
            continue
        if m.group(0) != expected[name]:
            edits.append((m.start(), m.end(), expected[name]))
    for start, end, new in reversed(edits):
        text = text[:start] + new + text[end:]
    recipes.write_text(text, encoding="utf-8", newline="")
    return len(edits)


def main(argv: List[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--root", type=Path, default=Path(__file__).resolve().parents[3],
                        help="racine du depot (defaut : deduite de l'emplacement du script)")
    parser.add_argument("--apply", action="store_true",
                        help="ecrit les plages corrigees (defaut : mesure seule)")
    args = parser.parse_args(argv)

    corrections = plan(args.root)
    for name, old, new in corrections:
        print(f"{name:22} {old or '(absente)':28} -> {new}")
    print(f"\n{len(corrections)} plage(s) a corriger")
    if not args.apply:
        print("mesure seule : rien ecrit (ajouter --apply)")
        return 0
    written = apply(args.root)
    print(f"ecrit : {args.root / RECIPES_REL} ({written} plage(s))")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
