"""recipe_budget_curve -- grilles resolues sur 186 en fonction du budget k de la recette.

Etape 2 de l'EPIC #26242 (issue #30417, volet recherche). Le langage de motifs de
l'etape 1 (#30423) chiffre chaque regle d'inference par la longueur de sa *recette*.
Ce module repond a la question posee par le mainteneur : **un budget k de recette
suffit-il a predire la couverture d'inference pure ?**

Un budget `k` retient les regles dont le score de recette vaut **au plus** `k`
(`recipe_language.scores`). Deux regles de methode :

- l'**ordre d'application** reste `InferenceSolver.RULE_ORDER`, l'ordre du solveur :
  le budget choisit un sous-ensemble, il ne reordonne rien. Un ordre par score
  serait un second choix, non mesure ici ;
- la mesure est **fail-closed** : une regle de `RULE_ORDER` sans recette scoree
  fait echouer la courbe au lieu de disparaitre silencieusement du sous-ensemble.
  C'est la meme garde que `rule_class_coverage.partition_errors` pour les classes.

Ce que la courbe mesure, et ce qu'elle ne mesure pas
----------------------------------------------------
Elle mesure la **couverture de l'inference pure** (aucune recherche, aucun essai,
aucun retour arriere) sous un budget de description. Elle ne dit pas qu'une regle
courte est *meilleure* : elle dit combien de grilles une famille de recettes
courtes resout, et ou se situe le saut.

Composition d'organes (regle organ-first) : la resolution et la verification de
chaque trace viennent de `inference_trace.measure_coverage` (oracle exact
`dlx_certificates`, deja certifie #22375) ; la deduplication du corpus et le
comptage par corpus viennent de `rule_class_coverage` -- importes, jamais
recopies. Aucun solveur, aucun verificateur, aucun compteur n'est reimplemente.

Usage :

    python scripts/recipe_budget_curve.py --markdown
    python scripts/recipe_budget_curve.py --json /chemin/courbe.json
    python scripts/recipe_budget_curve.py --limit 10 --markdown
    python scripts/recipe_budget_curve.py --budgets 3,5,7,11,17
"""
from __future__ import annotations

import argparse
import json
import sys
from pathlib import Path
from typing import Dict, List, Optional, Sequence, Tuple

_SUDOKU = Path(__file__).resolve().parents[1]
for _p in (str(_SUDOKU), str(_SUDOKU / "scripts")):
    if _p not in sys.path:
        sys.path.insert(0, _p)

import recipe_language  # noqa: E402
import rule_class_coverage  # noqa: E402
from inference_trace import InferenceSolver  # noqa: E402
from path_profile import load_puzzles  # noqa: E402


def distinct_puzzles(corpus_dir: Path, limit: Optional[int] = None
                     ) -> Tuple[List[str], Dict[str, str], int]:
    """Les grilles distinctes des six corpus du pilote, avec leur corpus d'origine.

    Meme deduplication que `rule_class_coverage.run` (cle = forme rendue par le
    solveur, cf. son `_key`), et meme ordre de corpus (`CORPUS_PILOTE`).
    """
    puzzles: List[str] = []
    origin: Dict[str, str] = {}
    n_lines = 0
    for name in rule_class_coverage.CORPUS_PILOTE:
        rows, _skipped = load_puzzles(corpus_dir / name)
        n_lines += len(rows)
        for puzzle in rows:
            key = rule_class_coverage._key(puzzle)
            if key not in origin:
                origin[key] = name
                puzzles.append(key)
    if limit is not None:
        puzzles = puzzles[:limit]
        origin = {p: origin[p] for p in puzzles}
    return puzzles, origin, n_lines


def rules_for_budget(budget: int, scores: Dict[str, int]) -> List[str]:
    """Regles dont la recette coute au plus `budget`, dans l'ordre du solveur.

    Fail-closed : une regle de `RULE_ORDER` absente de `scores` leve, plutot que
    d'etre omise (une omission deplacerait la courbe sans le dire).
    """
    missing = [rule for rule in InferenceSolver.RULE_ORDER if rule not in scores]
    if missing:
        raise ValueError("regle(s) sans recette scoree : " + ", ".join(missing))
    return [rule for rule in InferenceSolver.RULE_ORDER if scores[rule] <= budget]


def run(corpus_dir: Path, budgets: Optional[Sequence[int]] = None,
        limit: Optional[int] = None) -> Dict[str, object]:
    """Courbe complete : un point de mesure par budget."""
    scores = recipe_language.scores()
    if budgets is None:
        budgets = sorted(set(scores.values()))
    puzzles, origin, n_lines = distinct_puzzles(corpus_dir, limit=limit)
    points: List[Dict[str, object]] = []
    previous: Optional[int] = None
    for budget in sorted(budgets):
        rules = rules_for_budget(budget, scores)
        counted = rule_class_coverage._counted(rules, puzzles, origin)
        solved = int(counted["resolues"])
        point = {
            "budget": budget,
            "n_regles": counted["n_regles"],
            "regles": list(rules),
            "resolues": solved,
            "gain": None if previous is None else solved - previous,
            "traces_refusees": counted["traces_refusees"],
            "par_corpus": counted["par_corpus"],
        }
        points.append(point)
        previous = solved
    return {
        "corpus_dir": str(corpus_dir),
        "grids": {"lignes": n_lines if limit is None else len(puzzles),
                  "distinctes": len(puzzles), "limite": limit},
        "rule_order": list(InferenceSolver.RULE_ORDER),
        "scores": scores,
        "points": points,
    }


def render_markdown(result: Dict[str, object]) -> str:
    """Tableau de la courbe, gains marginaux compris."""
    grids = result["grids"]
    lines: List[str] = []
    lines.append(f"Grilles distinctes : {grids['distinctes']}")
    lines.append("")
    lines.append("| Budget k | Regles retenues | Grilles resolues | Gain | Traces refusees |")
    lines.append("|---:|---:|---:|---:|---:|")
    for point in result["points"]:
        gain = "-" if point["gain"] is None else f"+{point['gain']}"
        lines.append(f"| {point['budget']} | {point['n_regles']} | "
                     f"{point['resolues']} / {grids['distinctes']} | {gain} | "
                     f"{point['traces_refusees']} |")
    lines.append("")
    return "\n".join(lines)


def _parse_budgets(text: str) -> List[int]:
    return [int(part) for part in text.split(",") if part.strip()]


def main(argv: Optional[Sequence[str]] = None) -> int:
    parser = argparse.ArgumentParser(
        description="Grilles resolues sur le corpus pilote en fonction du budget "
                    "de recette (#26242 etape 2).")
    parser.add_argument("--corpus-dir", type=Path,
                        default=_SUDOKU / "Puzzles",
                        help="dossier des six corpus du pilote (defaut : Sudoku/Puzzles)")
    parser.add_argument("--budgets", type=_parse_budgets, default=None,
                        help="budgets a mesurer, separes par des virgules "
                             "(defaut : tous les scores distincts du langage)")
    parser.add_argument("--limit", type=int, default=None,
                        help="borne le nombre de grilles distinctes (diagnostic rapide)")
    parser.add_argument("--json", type=Path, default=None,
                        help="ecrit la courbe complete dans ce fichier")
    parser.add_argument("--markdown", action="store_true",
                        help="imprime le tableau en markdown")
    args = parser.parse_args(argv)

    result = run(args.corpus_dir, budgets=args.budgets, limit=args.limit)
    if args.json is not None:
        args.json.write_text(json.dumps(result, indent=1, ensure_ascii=False),
                             encoding="utf-8")
    if args.markdown:
        print(render_markdown(result))
    else:
        print(" ".join(f"k={p['budget']}:{p['resolues']}/{result['grids']['distinctes']}"
                       for p in result["points"]))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
