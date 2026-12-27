"""Recalcule les plages ``evidence`` des recettes de ``recipe_language.py``.

Chaque ``Recipe("nom", ..., "inference_trace.py:A-B")`` cite les lignes de
l'organe qui fondent la recette (issue #30995). Ces plages derivent des que du
code est insere au-dessus des methodes : les lots 7 a 10 de #27533 les ont
perimees une a une, sans qu'aucun test ne le voie.

Ce module est l'organe unique de la mesure : le test
``Sudoku/tests/test_recipe_language.py`` l'importe et exige que chaque plage
citee soit exactement ``[def .. derniere ligne de code]`` de la methode cible.
La cible est la methode du meme nom, sauf pour les recettes qui enveloppent une
implementation partagee : elles citent alors le helper qui porte l'algorithme
(``SHARED_TARGETS``).

Les deux se lisent sur l'arbre syntaxique de l'organe, jamais sur une decoupe
par expression rationnelle :

* la plage (``method_spans``) : cles par ``(classe, nom)``. Une homonyme d'une
  autre classe ne peut pas la voler, et la plage ne deborde ni sur le bloc qui
  suit la classe ni sur un commentaire de fin de corps ;
* la cible (``target_gaps``) : la methode citee est celle que ``solve()`` joue
  pour la regle, et une recette a helper cite le helper que son enveloppe
  appelle, pour son propre nom de regle.

Ce que l'organe ne mesure pas : que l'algorithme du helper dit ce que la
recette en dit. C'est une lecture.

Cout de fusion : les plages sont liees a l'arbre. Apres un rebase ou une
fusion de ``main`` qui decale ``inference_trace.py``, la suite rougit jusqu'au
``--apply`` : c'est le garde qui parle, pas une regression du code. Recette :
(1) rebaser ou fusionner, (2) lancer ``--apply``, (3) committer les plages
dans un commit dedie, separe du commit de code.

Usage :
    python recompute_recipe_evidence.py --root <racine-depot>            # mesure
    python recompute_recipe_evidence.py --root <racine-depot> --apply    # ecrit

Sans ``--apply``, rien n'est ecrit : la commande rend le tableau ancien/nouveau.
``--apply`` n'ecrit rien (sortie 1) tant qu'un ecart de cible reste : l'organe
n'ecrit pas la plage d'une methode dont il n'atteste pas qu'elle est jouee.
"""

from __future__ import annotations

import argparse
import ast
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

# La classe dont les methodes portent les regles, et celle qui les distribue.
SOLVER_CLASS = "InferenceSolver"
DISPATCH_METHOD = "solve"

EVIDENCE_RE = re.compile(r"inference_trace\.py:(\d+)-(\d+)")
_RECIPE_RE = re.compile(r'Recipe\("(\w+)"')

TRACE_REL = "MyIA.AI.Notebooks/Sudoku/scripts/inference_trace.py"
RECIPES_REL = "MyIA.AI.Notebooks/Sudoku/scripts/recipe_language.py"

Method = Tuple[str, str]   # (classe, nom)
Span = Tuple[int, int]     # [ligne du def, derniere ligne de code]
_DEF_KINDS = (ast.FunctionDef, ast.AsyncFunctionDef)


def _class_defs(source: str) -> List[ast.ClassDef]:
    return [node for node in ast.parse(source).body if isinstance(node, ast.ClassDef)]


def method_spans(source: str) -> Dict[Method, Span]:
    """Rend, par ``(classe, methode)``, la plage ``[def, derniere ligne de code]``.

    Les bornes sont celles de l'arbre syntaxique. La plage d'une methode ne
    peut donc ni deborder sur la classe ou le module qui suivent, ni etre
    remplacee par celle d'une homonyme d'une autre classe. Une banniere de
    section (``# -- lot 11 (#27533) : ...``) ou un commentaire laisse en fin de
    corps n'appartient a aucune : la preuve est le code, pas la prose.

    Deux definitions du meme nom dans une classe levent ``ValueError`` : la
    derniere gagnerait a l'execution, en silence, et la plage a citer serait
    ambigue.
    """
    spans: Dict[Method, Span] = {}
    for cls in _class_defs(source):
        for item in cls.body:
            if not isinstance(item, _DEF_KINDS):
                continue
            key = (cls.name, item.name)
            if key in spans:
                raise ValueError(
                    f"{cls.name}.{item.name} est definie deux fois (lignes "
                    f"{spans[key][0]} et {item.lineno}) : la plage a citer est ambigue")
            spans[key] = (item.lineno, item.end_lineno or item.lineno)
    return spans


def _dispatch_entries(table: ast.Dict) -> Dict[str, str]:
    """Lit un literal ``{"regle": self._methode, ...}`` ; toute autre forme est refusee."""
    entries: Dict[str, str] = {}
    for key, value in zip(table.keys, table.values):
        if not (isinstance(key, ast.Constant) and isinstance(key.value, str)
                and isinstance(value, ast.Attribute)
                and isinstance(value.value, ast.Name) and value.value.id == "self"):
            raise ValueError(
                "entree de ``dispatch`` d'une forme non lue "
                f"(ligne {value.lineno}) : la table ne se lit plus sans executer le code")
        entries[key.value] = value.attr
    return entries


def dispatch_table(source: str) -> Dict[str, str]:
    """Rend, par regle, la methode que ``solve()`` joue pour elle."""
    for cls in _class_defs(source):
        if cls.name != SOLVER_CLASS:
            continue
        for func in cls.body:
            if not isinstance(func, ast.FunctionDef) or func.name != DISPATCH_METHOD:
                continue
            for stmt in func.body:
                if (isinstance(stmt, ast.Assign) and isinstance(stmt.value, ast.Dict)
                        and any(isinstance(t, ast.Name) and t.id == "dispatch"
                                for t in stmt.targets)):
                    return _dispatch_entries(stmt.value)
    raise ValueError(f"table ``dispatch`` introuvable dans {SOLVER_CLASS}.{DISPATCH_METHOD}")


def _solver_methods(source: str) -> Dict[str, ast.FunctionDef | ast.AsyncFunctionDef]:
    solver = next((cls for cls in _class_defs(source) if cls.name == SOLVER_CLASS), None)
    if solver is None:
        raise ValueError(f"classe {SOLVER_CLASS} introuvable dans l'organe")
    return {item.name: item for item in solver.body if isinstance(item, _DEF_KINDS)}


def _calls_self_method(node: ast.AST, name: str) -> bool:
    return (isinstance(node, ast.Call) and isinstance(node.func, ast.Attribute)
            and node.func.attr == name
            and isinstance(node.func.value, ast.Name) and node.func.value.id == "self")


def _passes_rule_name(call: ast.Call, position: int, name: str) -> bool:
    """Vrai si l'argument en ``position`` (``self`` compte) vaut la constante ``name``."""
    index = position - 1     # par position, ``self`` n'est pas repasse
    value = (call.args[index] if len(call.args) > index
             else next((kw.value for kw in call.keywords if kw.arg == "rule_name"), None))
    return isinstance(value, ast.Constant) and value.value == name


def target_gaps(source: str, recipes: List[str], shared: Dict[str, str]) -> List[str]:
    """Rend les ecarts entre les methodes citees et ce que ``solve()`` joue.

    Vide quand, pour chaque recette : ``solve()`` joue sa methode homonyme ;
    et, quand elle cite un helper partage, cette methode appelle ce helper, en
    lui passant le nom de la recette la ou il attend ``rule_name`` (un helper
    commun a deux regles ne les distingue que par la).
    """
    dispatch = dispatch_table(source)
    methods = _solver_methods(source)
    gaps: List[str] = []
    for name in recipes:
        wrapper = "_" + name
        if dispatch.get(name) != wrapper:
            gaps.append(f"{name} : {DISPATCH_METHOD}() joue {dispatch.get(name) or 'aucune methode'}")
            continue
        helper = shared.get(name)
        if helper is None or wrapper not in methods or helper not in methods:
            # Une cible absente de la classe est le fait du temoin de plage, pas d'ici.
            continue
        calls = [node for node in ast.walk(methods[wrapper])
                 if _calls_self_method(node, helper)]
        if not calls:
            gaps.append(f"{name} : {wrapper} n'appelle pas {helper}")
            continue
        params = [arg.arg for arg in methods[helper].args.args]
        if "rule_name" in params and not all(
                _passes_rule_name(call, params.index("rule_name"), name) for call in calls):
            gaps.append(f"{name} : {helper} est appele sans le nom de la recette en rule_name")
    return gaps


def expected_evidence(root: Path) -> Dict[str, str]:
    """Rend, par recette, la plage ``evidence`` attendue pour la tete mesuree.

    Une recette sans methode cible dans la classe du solveur est laissee hors
    du dictionnaire : c'est au test de dire qu'elle est fautive, pas a cette
    fonction de l'inventer.
    """
    spans = method_spans((root / TRACE_REL).read_text(encoding="utf-8"))
    expected: Dict[str, str] = {}
    for name in _recipe_names(root):
        span = spans.get((SOLVER_CLASS, SHARED_TARGETS.get(name, "_" + name)))
        if span is not None:
            expected[name] = f"inference_trace.py:{span[0]}-{span[1]}"
    return expected


def dispatch_gaps(root: Path) -> List[str]:
    """Rend les ecarts de cible de la tete mesuree ; vide quand chaque cible est attestee."""
    return target_gaps((root / TRACE_REL).read_text(encoding="utf-8"),
                       _recipe_names(root), SHARED_TARGETS)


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

    gaps = dispatch_gaps(args.root)
    for gap in gaps:
        print(f"ecart de cible : {gap}")
    if gaps:
        print(f"{len(gaps)} ecart(s) de cible")
        if args.apply:
            print("rien ecrit : la cible d'une recette n'est pas atteste (voir plus haut)")
            return 1
    if not args.apply:
        print("mesure seule : rien ecrit (ajouter --apply)")
        return 0
    written = apply(args.root)
    print(f"ecrit : {args.root / RECIPES_REL} ({written} plage(s))")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
