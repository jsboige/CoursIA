"""rule_class_coverage -- trois comptes de couverture par classe de regle (#27214).

L'Epic #26242 definit la frontiere « sans gomme » ainsi : une regle qui
encapsule une recherche, une tentative de valeur suivie d'un retour arriere ou
une preuve par cas n'est pas de l'inference pure au sens de l'Epic. Ce module
mesure trois comptes cumulatifs sur le corpus pilote, cote a cote :

  (a) denombrement, intersections, propagation et chaines ;
  (b) (a) plus les cas bornes ;
  (c) (b) plus les techniques d'unicite.

Le compte de tete est (a). (b) et (c) sont annonces comme ce qu'ils sont : des
mesures elargies a des classes que l'Epic exclut du compte principal.

Chaque grille est resolue par l'organe natif ``InferenceSolver.solve`` avec le
sous-ensemble de regles de la classe, dans l'ordre de ``RULE_ORDER``, et chaque
trace est controlee independamment par l'oracle exact via
``inference_trace.measure_coverage`` -- aucune reimplementation du solveur ni
du verificateur ici.

La partition est fail-closed : une regle ajoutee a ``RULE_ORDER`` sans classe
declaree fait echouer la mesure au lieu d'etre silencieusement omise du compte.
C'est la garde des lots suivants (#27533) : la 26e regle choisit sa classe
avant que le chiffre de tete puisse bouger. Elle a ete exercee au lot 10 : les
regles 26 et 27 (``finned_x_wing``, ``finned_swordfish``) sont declarees
``cas_borne``, la preuve examinant deux cas (aucun aileron vrai, un aileron
vrai) ; le chiffre de tete (classe `a`) ne bouge donc pas. Elle l'est a nouveau
au lot 11 : la 28e regle (``empty_rectangle``) est declaree ``cas_borne``, sa
preuve supposant la cible porte la valeur pour en tirer une contradiction ; le
chiffre de tete ne bouge pas davantage.

Le critere de classement est celui que les docstrings du module nomment deja :

  - ``xy_chain`` : « preuve par cas bornee (deux cas) » ;
  - ``w_wing`` : « dans tous les cas une aile porte l'autre valeur » ;
  - ``remote_pairs`` / ``x_chain`` / ``skyscraper`` / ``two_string_kite`` :
    chaines de liens forts et faibles sur une valeur, aucun cas examine ;
  - ``simple_coloring`` : liens forts d'une valeur, coloration bipartite et
    conflit de couleur -- chaine, comme ``x_chain`` dont elle est la variante
    coloriee ; son pas de conflit conclut un placement par reductio sur la
    dichotomie des couleurs, ce que le commentaire de mesure signale ;
  - ``empty_rectangle`` : rectangle vide plus paire conjuguee, dont la
    conclusion est une preuve par un cas borne (la cible porte la valeur, d'ou
    contradiction) -- cas borne, comme ``xy_chain``, et non chaine : le pas
    examine explicitement une hypothese de valeur, la ou ``skyscraper`` et
    ``two_string_kite`` concluent par propagation sans hypothese ;
  - les trois rectangles : supposent la grille a solution unique.

Usage :

    python scripts/rule_class_coverage.py --markdown
    python scripts/rule_class_coverage.py --json /chemin/mesure.json
    python scripts/rule_class_coverage.py --limit 10 --markdown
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

from inference_trace import (  # noqa: E402
    InferenceSolver,
    grid_to_string,
    measure_coverage,
    parse_grid,
)
from path_profile import load_puzzles  # noqa: E402


def _key(puzzle: str) -> str:
    """Forme sous laquelle le solveur rend une grille dans sa trace.

    ``Trace.puzzle`` est la grille reserialisee par le solveur (points et
    espaces retirés) ; une ligne de corpus ecrite avec des points n'est donc
    pas egale a sa propre trace. La cle d'une grille est cette forme, et non
    un remplacement ecrit ici.
    """
    return grid_to_string(parse_grid(puzzle))

# Les six corpus du pilote, du plus facile au plus dur (protocole §10.1).
CORPUS_PILOTE = (
    "Sudoku_gen_facile.txt", "Sudoku_gen_moyen.txt", "Sudoku_gen_difficile.txt",
    "Sudoku_Easy51.txt", "Sudoku_hardest.txt", "Sudoku_top95.txt",
)

# Classes de regles, dans l'ordre de l'Epic. Les libelles servent au rendu.
CLASS_LABELS: Dict[str, str] = {
    "denombrement": "Denombrement et intersections",
    "chaine": "Propagation et chaines",
    "cas_borne": "Cas bornes",
    "unicite": "Unicite",
}

# Partition complete des 31 regles nommees de ``InferenceSolver.RULE_ORDER``.
# Le critere de chaque affectation est cite dans la docstring du module.
RULE_CLASSES: Dict[str, str] = {
    # Denombrement et intersections : aucune hypothese, aucun cas examine.
    "naked_single": "denombrement",
    "hidden_single": "denombrement",
    "naked_pair": "denombrement",
    "naked_triple": "denombrement",
    "naked_quad": "denombrement",
    "hidden_pair": "denombrement",
    "hidden_triple": "denombrement",
    "hidden_quad": "denombrement",
    "pointing_pair": "denombrement",
    "locked_claiming": "denombrement",
    "x_wing": "denombrement",
    "swordfish": "denombrement",
    "jellyfish": "denombrement",
    # Propagation et chaines : liens entre candidats, sans cas examines.
    "x_chain": "chaine",
    "remote_pairs": "chaine",
    "simple_coloring": "chaine",
    "xor_coloring": "chaine",
    "aic": "chaine",
    "skyscraper": "chaine",
    "two_string_kite": "chaine",
    # Cas bornes : deux ou trois cas examines explicitement, sans essai.
    "xy_wing": "cas_borne",
    "xyz_wing": "cas_borne",
    "xy_chain": "cas_borne",
    "w_wing": "cas_borne",
    # Lot 10 (#27533) : la preuve examine deux cas -- aucun aileron vrai (le
    # motif redevient un fish ordinaire) ou un aileron vrai (il ferme son bloc).
    "finned_x_wing": "cas_borne",
    "finned_swordfish": "cas_borne",
    # Lot 11 (#27533) : la preuve suppose la cible porte la valeur et en tire
    # une contradiction -- un cas examine, comme ``xy_chain``.
    "empty_rectangle": "cas_borne",
    # Unicite : suppose la grille a solution unique (hypothese du corpus).
    "unique_rectangle": "unicite",
    "hidden_rectangle": "unicite",
    "avoidable_rectangle": "unicite",
    "bug_plus_one": "unicite",
}

# Comptes cumulatifs demandes par le tour de recette du 04/12.
CUMS: Tuple[Tuple[str, Tuple[str, ...]], ...] = (
    ("a", ("denombrement", "chaine")),
    ("b", ("denombrement", "chaine", "cas_borne")),
    ("c", ("denombrement", "chaine", "cas_borne", "unicite")),
)


def partition_errors(rule_order: Optional[Sequence[str]] = None) -> List[str]:
    """Regles sans classe, classes inconnues ou manquantes. Vide = partition saine.

    Fail-closed : le premier motif non vide empeche la mesure, plutot que de
    rendre un compte qui omet une regle sans le dire.
    """
    order = list(InferenceSolver.RULE_ORDER if rule_order is None else rule_order)
    errors: List[str] = []
    for rule in order:
        if rule not in RULE_CLASSES:
            errors.append(f"regle sans classe : {rule}")
    for rule in RULE_CLASSES:
        if rule not in order:
            errors.append(f"classe declaree pour une regle absente de RULE_ORDER : {rule}")
    used = {RULE_CLASSES[r] for r in order if r in RULE_CLASSES}
    for cls in sorted(used):
        if cls not in CLASS_LABELS:
            errors.append(f"libelle manquant pour la classe : {cls}")
    for cls in CLASS_LABELS:
        if cls not in used:
            errors.append(f"classe declaree sans aucune regle : {cls}")
    return errors


def rules_for(count: str, rule_order: Optional[Sequence[str]] = None) -> List[str]:
    """Regles du compte cumulatif ``count`` (``a``, ``b`` ou ``c``), ordre RULE_ORDER.

    Leve ``KeyError`` sur un compte inconnu et ``ValueError`` si la partition
    est incomplete : aucun compte partiel n'est rendu.
    """
    classes = dict(CUMS)
    if count not in classes:
        raise KeyError(f"compte inconnu : {count} (attendu : {sorted(classes)})")
    errors = partition_errors(rule_order)
    if errors:
        raise ValueError("partition incomplete : " + " ; ".join(errors))
    order = list(InferenceSolver.RULE_ORDER if rule_order is None else rule_order)
    wanted = set(classes[count])
    return [rule for rule in order if RULE_CLASSES[rule] in wanted]


def _counted(rules: Sequence[str], puzzles: Sequence[str],
             origin: Dict[str, str]) -> Dict[str, object]:
    """Compte cumulatif d'un sous-ensemble de regles sur les grilles donnees."""
    rows = measure_coverage(list(puzzles), rules=list(rules))
    solved = [row.puzzle for row in rows if row.solved_by_inference]
    refused = [row.puzzle for row in rows if not row.trace_accepted]
    by_corpus: Dict[str, int] = {}
    for puzzle in solved:
        name = origin[puzzle]
        by_corpus[name] = by_corpus.get(name, 0) + 1
    return {"n_regles": len(rules), "resolues": len(solved),
            "traces_refusees": len(refused), "par_corpus": by_corpus}


def run(corpus_dir: Path, limit: Optional[int] = None) -> Dict[str, object]:
    """Trois comptes cote a cote sur les six corpus du pilote."""
    errors = partition_errors()
    if errors:
        raise ValueError("partition incomplete : " + " ; ".join(errors))
    puzzles: List[str] = []
    origin: Dict[str, str] = {}
    n_lines = 0
    for name in CORPUS_PILOTE:
        rows, _skipped = load_puzzles(corpus_dir / name)
        n_lines += len(rows)
        for puzzle in rows:
            key = _key(puzzle)
            if key not in origin:
                origin[key] = name
                puzzles.append(key)
    if limit is not None:
        puzzles = puzzles[:limit]
        origin = {p: origin[p] for p in puzzles}
    result: Dict[str, object] = {
        "corpus_dir": str(corpus_dir),
        "rule_order": list(InferenceSolver.RULE_ORDER),
        "classes": dict(RULE_CLASSES),
        "grids": {"lignes": n_lines if limit is None else len(puzzles),
                  "distinctes": len(puzzles), "limite": limit},
        "counts": {},
    }
    for count, _classes in CUMS:
        result["counts"][count] = _counted(rules_for(count), puzzles, origin)
    return result


def render_markdown(result: Dict[str, object]) -> str:
    """Tableau des trois comptes, precedent du classement des regles."""
    counts = result["counts"]
    grids = result["grids"]
    lines: List[str] = []
    lines.append("### Classement des regles")
    lines.append("")
    lines.append("| Classe | Regles |")
    lines.append("|---|---|")
    for cls, label in CLASS_LABELS.items():
        rules = [r for r, c in result["classes"].items() if c == cls]
        lines.append(f"| {label} | {len(rules)} : {', '.join('`' + r + '`' for r in rules)} |")
    lines.append("")
    lines.append("### Trois comptes cumulatifs")
    lines.append("")
    lines.append("| Compte | Regles | Grilles resolues | Traces refusees | Lecture |")
    lines.append("|---|---:|---:|---:|---|")
    labels = {"a": "denombrement + intersections + propagation et chaines",
              "b": "= (a) + cas bornes",
              "c": "= (b) + unicite"}
    for count in ("a", "b", "c"):
        row = counts[count]
        lines.append(f"| ({count}) | {row['n_regles']} | {row['resolues']} / "
                     f"{grids['distinctes']} | {row['traces_refusees']} | {labels[count]} |")
    lines.append("")
    lines.append("### Par corpus (grilles distinctes resolues)")
    lines.append("")
    lines.append("| Corpus | (a) | (b) | (c) |")
    lines.append("|---|---:|---:|---:|")
    for name in CORPUS_PILOTE:
        cells = []
        for count in ("a", "b", "c"):
            cells.append(str(counts[count]["par_corpus"].get(name, 0)))
        lines.append(f"| {name} | " + " | ".join(cells) + " |")
    lines.append("")
    return "\n".join(lines)


def main(argv: Optional[Sequence[str]] = None) -> int:
    parser = argparse.ArgumentParser(
        description="Trois comptes de couverture par classe de regle (#27214).")
    parser.add_argument("--corpus-dir", type=Path,
                        default=_SUDOKU / "Puzzles",
                        help="dossier des six corpus du pilote (defaut : Sudoku/Puzzles)")
    parser.add_argument("--limit", type=int, default=None,
                        help="borne le nombre de grilles distinctes (diagnostic rapide)")
    parser.add_argument("--json", type=Path, default=None,
                        help="ecrit la mesure complete dans ce fichier")
    parser.add_argument("--markdown", action="store_true",
                        help="imprime les tableaux en markdown")
    args = parser.parse_args(argv)

    result = run(args.corpus_dir, limit=args.limit)
    if args.json is not None:
        args.json.write_text(json.dumps(result, indent=1, ensure_ascii=False),
                             encoding="utf-8")
    if args.markdown:
        print(render_markdown(result))
    else:
        counts = result["counts"]
        print(f"grilles distinctes={result['grids']['distinctes']} "
              + " ".join(f"({c})={counts[c]['resolues']}/{counts[c]['n_regles']}r"
                         for c in ("a", "b", "c")))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
