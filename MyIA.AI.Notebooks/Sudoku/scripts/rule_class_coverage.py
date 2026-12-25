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
chiffre de tete ne bouge pas davantage. Sur le corpus pilote mesure le
24/12/2026, avant et apres la documentation de ``xor_coloring``, les comptes
(a), (b), (c) restent respectivement 145, 150 et 152 grilles sur 186 : ecart
nul pour cette modification, qui ne change ni les regles ni leur classement.

Le critere de classement est celui que les docstrings du module nomment deja :

  - ``xy_chain`` : « preuve par cas bornee (deux cas) » ;
  - ``w_wing`` : « dans tous les cas une aile porte l'autre valeur » ;
  - ``remote_pairs`` / ``x_chain`` / ``skyscraper`` / ``two_string_kite`` :
    chaines de liens forts et faibles sur une valeur, aucun cas examine ;
  - ``simple_coloring`` : liens forts d'une valeur, coloration bipartite et
    conflit de couleur -- chaine, comme ``x_chain`` dont elle est la variante
    coloriee ; son pas de conflit conclut un placement par reductio sur la
    dichotomie des couleurs, ce que le commentaire de mesure signale ;
  - ``xor_coloring`` : coloration bipartite de liens exclusifs entre candidats
    de plusieurs chiffres ; la dichotomie des couleurs classe la regle parmi
    les chaines, en prolongement de ``simple_coloring`` ;
  - ``empty_rectangle`` : rectangle vide plus paire conjuguee, dont la
    conclusion est une preuve par un cas borne (la cible porte la valeur, d'ou
    contradiction) -- cas borne, comme ``xy_chain``, et non chaine : le pas
    examine explicitement une hypothese de valeur, la ou ``skyscraper`` et
    ``two_string_kite`` concluent par propagation sans hypothese ;
  - ``sue_de_coq`` : denombrement -- N cases pour N valeurs qui y figurent
    chacune au plus une fois, donc exactement une fois, sans hypothese ;
  - ``als_xz`` : deux ensembles presque verrouilles, meme critere -- la preuve
    suppose la cible porte Z, ce qui force le candidat restreint dans les deux
    ensembles ;
  - les trois rectangles : supposent la grille a solution unique.

Un quatrieme compte, (l), est celui du lac Lean ``sudoku_lean`` : les quinze regles
gelees comme cible de T7 de #29197, chacune nommee avec son theoreme de
justification dans ``LAKE_THEOREMS``. Il n'est pas cumulatif par classe : il prend
les treize regles de ``denombrement`` qui precedent ``sue_de_coq`` et les deux
ailes. Le lac prouve aussi les
cinq chaines d'avant la fusion de main et deux rectangles d'unicite ; ils
restent hors de ce compte par perimetre, pas par preuve. ``xor_coloring`` et
``aic`` sont egalement hors du compte : aucun theoreme de justification pour ces
regles n'est declare dans le lac, et ``sue_de_coq`` n'y a pas de theoreme non
plus. Le compte omet donc sept chaines du solveur et une regle de denombrement.
``lake_frontier`` releve en plus, pour chaque grille non resolue, l'etat ou ces
regles s'arretent et le nombre de solutions de cet etat, compte sur la grille
partielle sans ses candidats par une recherche exacte epuisee (limite 2) : ce
nombre vaut 1 par construction pour une trace acceptee, et la recherche reste
comme garde. Un etat arrete qui garde une solution unique dit que les regles du lac
ne decident pas la solvabilite ; le temoin Lean a prouver est pris parmi les etats
les plus simples que rend la mesure.

Usage :

    python scripts/rule_class_coverage.py --markdown
    python scripts/rule_class_coverage.py --json /chemin/mesure.json
    python scripts/rule_class_coverage.py --limit 10 --markdown
    python scripts/rule_class_coverage.py --markdown --witnesses 5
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

import dlx_certificates as dlx  # noqa: E402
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

# Partition complete des 33 regles nommees de ``InferenceSolver.RULE_ORDER``.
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
    # Sue de Coq : compte exact de N cases pour N valeurs, aucun cas examine.
    "sue_de_coq": "denombrement",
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
    # ALS-XZ : la preuve suppose la cible porte Z et en tire que le candidat
    # restreint figure dans les deux ensembles -- meme critere.
    "als_xz": "cas_borne",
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

# Les quinze regles gelees comme cible de T7 de #29197, chacune reliee au theoreme
# qui la justifie. Les deux singles : ``Sudoku/Singles.lean`` ; les cinq fournees de
# T5 : ensembles nus (``NakedSets.lean``), ensembles caches (``HiddenSets.lean``),
# candidats verrouilles (``LockedCandidates.lean``), poissons (``Fish.lean``), ailes
# (``Wings.lean``). Le lac prouve aussi cinq chaines (``Chains.lean``) et deux
# rectangles d'unicite (``Rectangles.lean``) : elles restent hors de ce compte par
# perimetre, pas par preuve. Les chaines ``xor_coloring`` et ``aic`` sont hors
# du compte sans theoreme de justification declare ; le test d'ecart d'ensemble
# verifie ces exclusions. Les
# tests verifient aussi que chaque theoreme nomme existe bien dans les sources du
# lac : une regle du solveur qui perd sa preuve fait echouer le test.
LAKE_THEOREMS: Dict[str, str] = {
    "naked_single": "naked_single_justified",
    "hidden_single": "hidden_single_justified",
    "naked_pair": "naked_pair_elim_justified",
    "naked_triple": "naked_triple_elim_justified",
    "naked_quad": "naked_quad_elim_justified",
    "hidden_pair": "hidden_pair_elim_justified",
    "hidden_triple": "hidden_triple_elim_justified",
    "hidden_quad": "hidden_quad_elim_justified",
    "pointing_pair": "pointing_elim_justified",
    "locked_claiming": "claiming_elim_justified",
    "x_wing": "x_wing_elim_justified",
    "swordfish": "swordfish_elim_justified",
    "jellyfish": "jellyfish_elim_justified",
    "xy_wing": "xy_wing_elim_justified",
    "xyz_wing": "xyz_wing_elim_justified",
}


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


def lake_errors(rule_order: Optional[Sequence[str]] = None) -> List[str]:
    """Regles du lac absentes de ``RULE_ORDER``. Vide = sous-ensemble sain."""
    order = list(InferenceSolver.RULE_ORDER if rule_order is None else rule_order)
    return [f"regle du lac absente de RULE_ORDER : {rule}"
            for rule in LAKE_THEOREMS if rule not in order]


def lake_rules(rule_order: Optional[Sequence[str]] = None) -> List[str]:
    """Les quinze regles gelees comme cible de T7, dans l'ordre ``RULE_ORDER``.

    Leve ``ValueError`` si l'une d'elles a quitte ``RULE_ORDER`` : aucun compte du
    lac n'est rendu sur un sous-ensemble ampute.
    """
    errors = lake_errors(rule_order)
    if errors:
        raise ValueError("regles du lac incompletes : " + " ; ".join(errors))
    order = list(InferenceSolver.RULE_ORDER if rule_order is None else rule_order)
    return [rule for rule in order if rule in LAKE_THEOREMS]


def lake_frontier(puzzles: Sequence[str], origin: Dict[str, str],
                  rule_order: Optional[Sequence[str]] = None) -> Dict[str, object]:
    """Compte du lac et etats ou ses regles s'arretent (T7 de #29197).

    Le compte passe par ``measure_coverage``, comme les comptes cumulatifs : la
    trace de chaque grille est controlee par l'oracle exact. Une grille non resolue
    a trace acceptee est ensuite rejouee pour relever son etat d'arret -- la grille
    partiellement remplie, ses cases vides et ses candidats -- et le nombre de
    solutions de cet etat, compte par l'organe exact ``dlx_certificates``
    (recherche epuisee, limite 2) : 1 = solution unique, 2 = au moins deux, 0 =
    etat sans solution. Ce nombre porte sur la grille partielle sans ses candidats
    et vaut 1 par construction pour une trace acceptee d'une grille a solution
    unique : la recherche exacte reste comme garde. Une trace refusee ne donne
    aucun etat : l'etat releve n'est pas celui que les regles atteignent legitiment.

    ``etats`` est triee du plus simple au plus complexe (cases vides, puis
    candidats) : le temoin Lean de T7 se prend en tete.
    """
    rules = lake_rules(rule_order)
    rows = measure_coverage(list(puzzles), rules=rules)
    solved = [row.puzzle for row in rows if row.solved_by_inference]
    refused = [row.puzzle for row in rows if not row.trace_accepted]
    by_corpus: Dict[str, int] = {}
    for puzzle in solved:
        name = origin[puzzle]
        by_corpus[name] = by_corpus.get(name, 0) + 1
    stopped: List[Dict[str, object]] = []
    by_solutions: Dict[str, int] = {}
    not_stalled = 0
    for row in rows:
        if row.solved_by_inference or not row.trace_accepted:
            continue
        solver = InferenceSolver(row.puzzle)
        trace = solver.solve(rules=rules)
        if not trace.stalled:
            not_stalled += 1
            continue
        state = grid_to_string(solver.grid)
        cert = dlx.solve_certificate(state, find_all=True, limit=2)
        n_solutions = 0 if cert is None else cert.solutions_found
        key = str(n_solutions)
        by_solutions[key] = by_solutions.get(key, 0) + 1
        stopped.append({
            "corpus": origin[row.puzzle], "puzzle": row.puzzle, "etat": state,
            "cases_vides": sum(1 for ch in state if ch == "0"),
            "candidats": sum(len(c) for line in solver.cands for c in line),
            "pas": len(trace.steps), "solutions": n_solutions,
            "statut": "" if cert is None else str(cert.status),
        })
    stopped.sort(key=lambda d: (d["cases_vides"], d["candidats"], d["puzzle"]))
    return {"n_regles": len(rules), "resolues": len(solved),
            "traces_refusees": len(refused), "par_corpus": dict(by_corpus),
            "etats_arretes": len(stopped), "non_arretes": not_stalled,
            "solutions_des_etats_arretes": dict(by_solutions), "etats": stopped}


def run(corpus_dir: Path, limit: Optional[int] = None) -> Dict[str, object]:
    """Trois comptes cote a cote sur les six corpus du pilote, plus le compte du lac."""
    errors = partition_errors()
    if errors:
        raise ValueError("partition incomplete : " + " ; ".join(errors))
    errors = lake_errors()
    if errors:
        raise ValueError("regles du lac incompletes : " + " ; ".join(errors))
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
    result["lake"] = lake_frontier(puzzles, origin)
    return result


def render_markdown(result: Dict[str, object], n_temoins: int = 3) -> str:
    """Tableaux des trois comptes et du compte du lac, apres le classement des regles.

    ``n_temoins`` borne les etats d'arret imprimes ; ``--json`` les rend tous.
    """
    counts = result["counts"]
    grids = result["grids"]
    lake = result["lake"]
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
    lines.append("| Corpus | (a) | (b) | (c) | (l) |")
    lines.append("|---|---:|---:|---:|---:|")
    for name in CORPUS_PILOTE:
        cells = [str(counts[count]["par_corpus"].get(name, 0)) for count in ("a", "b", "c")]
        cells.append(str(lake["par_corpus"].get(name, 0)))
        lines.append(f"| {name} | " + " | ".join(cells) + " |")
    lines.append("")
    n_unique = lake["solutions_des_etats_arretes"].get("1", 0)
    lines.append("### Compte du lac Lean (les quinze regles visees par T7)")
    lines.append("")
    lines.append("| Compte | Regles | Grilles resolues | Traces refusees | "
                 "Etats arretes | Dont a solution unique |")
    lines.append("|---|---:|---:|---:|---:|---:|")
    lines.append(f"| (l) | {lake['n_regles']} | {lake['resolues']} / "
                 f"{grids['distinctes']} | {lake['traces_refusees']} | "
                 f"{lake['etats_arretes']} | {n_unique} |")
    lines.append("")
    if n_unique > 0:
        lines.append(f"{n_unique} etat(s) arrete(s) sur {lake['etats_arretes']} "
                     "garde(nt) une solution unique : les regles du lac ne decident "
                     "pas la solvabilite. Le compte porte sur la grille partielle "
                     "sans ses candidats et vaut 1 par construction pour une trace "
                     "acceptee ; la recherche exacte epuisee sous limite 2 reste "
                     "comme garde.")
        lines.append("")
    montres = lake["etats"][:max(n_temoins, 0)]
    if montres:
        lines.append(f"Etats arretes les plus simples ({len(montres)} premiers sur "
                     f"{lake['etats_arretes']}) :")
        lines.append("")
        lines.append("| Corpus | Cases vides | Candidats | Pas | Solutions | Grille | Etat |")
        lines.append("|---|---:|---:|---:|---:|---|---|")
        for etat in montres:
            lines.append(f"| {etat['corpus']} | {etat['cases_vides']} | {etat['candidats']} | "
                         f"{etat['pas']} | {etat['solutions']} | `{etat['puzzle']}` | "
                         f"`{etat['etat']}` |")
        lines.append("")
    return "\n".join(lines)


def main(argv: Optional[Sequence[str]] = None) -> int:
    parser = argparse.ArgumentParser(
        description="Trois comptes de couverture par classe de regle (#27214), "
                    "plus le compte du lac Lean et ses etats d'arret (#29197).")
    parser.add_argument("--corpus-dir", type=Path,
                        default=_SUDOKU / "Puzzles",
                        help="dossier des six corpus du pilote (defaut : Sudoku/Puzzles)")
    parser.add_argument("--limit", type=int, default=None,
                        help="borne le nombre de grilles distinctes (diagnostic rapide)")
    parser.add_argument("--json", type=Path, default=None,
                        help="ecrit la mesure complete dans ce fichier")
    parser.add_argument("--markdown", action="store_true",
                        help="imprime les tableaux en markdown")
    parser.add_argument("--witnesses", type=int, default=3,
                        help="etats d'arret imprimes en markdown (defaut 3 ; "
                             "--json les rend tous)")
    args = parser.parse_args(argv)

    result = run(args.corpus_dir, limit=args.limit)
    if args.json is not None:
        args.json.write_text(json.dumps(result, indent=1, ensure_ascii=False),
                             encoding="utf-8")
    if args.markdown:
        print(render_markdown(result, n_temoins=args.witnesses))
    else:
        counts = result["counts"]
        lake = result["lake"]
        print(f"grilles distinctes={result['grids']['distinctes']} "
              + " ".join(f"({c})={counts[c]['resolues']}/{counts[c]['n_regles']}r"
                         for c in ("a", "b", "c"))
              + f" (l)={lake['resolues']}/{lake['n_regles']}r"
              + f" etats_arretes={lake['etats_arretes']}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
