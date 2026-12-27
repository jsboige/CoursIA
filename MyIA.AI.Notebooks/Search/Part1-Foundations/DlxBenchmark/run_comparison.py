"""Comparaison reproductible DlxLib / moteur DLX du depot / temoins independants.

Ce pilote construit le banc C# (net48 sous Windows, net10.0 ailleurs) qui
execute reellement DlxLib (la bibliotheque de couverture exacte, MIT, NuGet),
puis le compare au moteur Dancing Links ecrit en Python dans le depot
(``MyIA.AI.Notebooks/Sudoku/dlx_certificates.py``) sur des instances
communes.

Trois regles de mesure, appliquees identiquement aux deux moteurs :

* l'**encodage** (construction de la matrice 0/1 de couverture exacte) est
  mesure separement de la **resolution** ;
* la resolution est mesuree apres un **echauffement**, et le resultat retenu
  est la **mediane** de plusieurs repetitions ;
* les **solutions** sont comparees par leur contenu (ensemble des
  placements), pas par leur ordre d'enumeration : les deux moteurs
  explorent les colonnes dans un ordre different (la colonne de taille
  minimale n'est pas la meme), donc l'ordre des solutions n'est pas une
  donnee comparable.

Un temoin independant (enumeration par force brute, ou le second encodeur du
depot) verifie chaque comptage : aucun des deux moteurs n'est son propre
témoin.

Usage :

    python run_comparison.py [--repeats N] [--warmup N] [--limit N]

Sorties : ``results/dlx_comparison.json`` et ``results/dlx_comparison.md``.
"""

from __future__ import annotations

import argparse
import json
import platform
import shutil
import statistics
import subprocess
import sys
import time
from dataclasses import dataclass, field
from itertools import combinations
from pathlib import Path
from typing import Dict, List, Optional, Sequence, Tuple

BENCH_DIR = Path(__file__).resolve().parent
REPO_ROOT = BENCH_DIR.parents[3]
SUDOKU_DIR = REPO_ROOT / "MyIA.AI.Notebooks" / "Sudoku"
PUZZLE_DIR = SUDOKU_DIR / "Puzzles"
BUILD_DIR = BENCH_DIR / "build"
RESULTS_DIR = BENCH_DIR / "results"

sys.path.insert(0, str(SUDOKU_DIR))
import dlx_certificates as organ  # noqa: E402  (import apres ajustement de sys.path)

#: Matrice (3) du papier Dancing Links de Knuth (6 x 7), aussi l'exemple de la
#: documentation XML de DlxLib ; ``knuthPapier`` dans Search-08.
#: Une seule couverture exacte : {0, 3, 4}.
KNUTH_MATRIX = [
    "0 0 1 0 1 1 0",
    "1 0 0 1 0 0 1",
    "0 1 1 0 0 1 0",
    "1 0 0 1 0 0 0",
    "0 1 0 0 0 0 1",
    "0 0 0 1 1 0 1",
]

#: Matrice d'exemple du README de DlxLib (6 x 4) ; ``readmeDlxLib`` dans
#: Search-08. Couvertures exactes : {0, 3, 4}, {1, 2} et {2, 4, 5}.
DLXLIB_README_MATRIX = [
    "1 0 0 0",
    "0 1 1 0",
    "1 0 0 1",
    "0 0 1 1",
    "0 1 0 0",
    "0 0 1 0",
]

#: Grilles 4x4 retenues : une unique, une a plusieurs solutions, une
#: sans solution. Les comptes attendus sont verifies a l'execution par le
#: temoin par force brute du depot.
PUZZLES_4X4 = [
    ("s4_unique", "1234341221434321"),
    ("s4_multi", "0000000000000000"),
    ("s4_none", "1234123412340000"),
]


@dataclass
class Instance:
    """Une instance de couverture exacte, partagee par tous les moteurs."""

    ident: str
    kind: str                      # "matrix" ou "sudoku"
    size: int = 0                  # n pour un Sudoku
    rows: List[str] = field(default_factory=list)   # lignes 0/1 pour "matrix"
    puzzle: str = ""               # grille pour "sudoku"
    label: str = ""                # description lisible


@dataclass
class EngineResult:
    """Mesure et solutions d'un moteur sur une instance."""

    engine: str
    ident: str
    count: int
    capped: bool
    encode_ms: float
    solve_ms: float
    solutions: List[Tuple[int, ...]] = field(default_factory=list)


# ---------------------------------------------------------------------------
# 1. Instances
# ---------------------------------------------------------------------------


def build_instances() -> Tuple[List[Instance], List[str]]:
    """Construit le jeu d'instances commun aux moteurs.

    Les instances Sudoku proviennent du corpus du depot (fichiers
    ``Puzzles/Sudoku_top95.txt`` et ``Puzzles/Sudoku_hardest.txt``), lu
    sans modification : le benchmark mesure les memes grilles que le reste
    de la serie.

    Retourne ``(instances, sources_absentes)`` : une source de corpus
    absente n'est jamais sautee en silence — elle est signalee sur stderr
    et nommee dans le second element, que ``main`` inscrit dans le rapport
    et traduit par un code de retour 1.
    """
    skipped: List[str] = []
    instances = [
        Instance(
            ident="knuth",
            kind="matrix",
            rows=list(KNUTH_MATRIX),
            label="matrice (3) du papier de Knuth (6x7)",
        ),
        Instance(
            ident="readme_dlxlib",
            kind="matrix",
            rows=list(DLXLIB_README_MATRIX),
            label="exemple du README de DlxLib (6x4)",
        ),
    ]
    for ident, puzzle in PUZZLES_4X4:
        instances.append(
            Instance(
                ident=ident,
                kind="sudoku",
                size=4,
                puzzle=puzzle,
                label=f"grille 4x4 ({ident})",
            )
        )
    for source, count in (("Sudoku_top95.txt", 3), ("Sudoku_hardest.txt", 2)):
        path = PUZZLE_DIR / source
        if not path.exists():
            skipped.append(source)
            print(f"GRILLE ABSENTE : {path} (source {source} ignoree)", file=sys.stderr)
            continue
        for index, line in enumerate(path.read_text(encoding="utf-8").splitlines()[:count]):
            puzzle = line.strip().replace(".", "0")
            if len(puzzle) != 81:
                continue
            instances.append(
                Instance(
                    ident=f"p9x9_{Path(source).stem.lower()}_{index}",
                    kind="sudoku",
                    size=9,
                    puzzle=puzzle,
                    label=f"grille 9x9 ({source}, ligne {index + 1})",
                )
            )
    return instances, skipped


# ---------------------------------------------------------------------------
# 2. Encodage canonique partage
# ---------------------------------------------------------------------------


def sudoku_canonical_rows(puzzle: str, n: int) -> List[int]:
    """Indices canoniques des lignes candidates retenues pour un Sudoku.

    L'index canonique d'un triplet cellule (r, c) = valeur d est
    ``(r * n + c) * n + (d - 1)``. Les triplets incompatibles avec les
    indices donnes sont retires : la matrice de couverture exacte porte
    alors 4 * n^2 colonnes et au plus n^3 lignes.
    """
    box = int(round(n ** 0.5))
    cells = n * n
    allowed = [False] * (cells * n)
    for r in range(n):
        for c in range(n):
            clue = int(puzzle[r * n + c])
            if clue != 0:
                allowed[(r * n + c) * n + (clue - 1)] = True
                continue
            for d in range(n):
                allowed[(r * n + c) * n + d] = True
    for r in range(n):
        for c in range(n):
            b = (r // box) * box + (c // box)
            for d in range(n):
                idx = (r * n + c) * n + d
                if not allowed[idx]:
                    continue
                value = d + 1
                for k in range(cells):
                    if k == r * n + c:
                        continue
                    kr, kc = k // n, k % n
                    kb = (kr // box) * box + (kc // box)
                    clue = int(puzzle[k])
                    if clue == 0:
                        continue
                    same = kr == r or kc == c or kb == b
                    if same and clue == value:
                        allowed[idx] = False
                        break
    return [idx for idx, keep in enumerate(allowed) if keep]


def encode_instance(instance: Instance) -> Tuple[int, List[List[int]], List[int]]:
    """Produit (nombre de colonnes, colonnes par ligne, index canonique par ligne).

    Cette fonction est l'exact equivalent Python de l'encodage du banc C#
    (``Program.cs``) : meme nombre de colonnes, meme ensemble de lignes
    candidates, meme convention d'index canonique. La construction de la
    matrice dense puis l'extraction des colonnes par ligne reproduit le
    meme volume de travail que le banc.
    """
    if instance.kind == "matrix":
        n_rows = len(instance.rows)
        n_cols = len(instance.rows[0].split())
        dense = [
            [value == "1" for value in row.split()]
            for row in instance.rows
        ]
        columns = [[c for c, keep in enumerate(row) if keep] for row in dense]
        return n_cols, columns, list(range(n_rows))

    n = instance.size
    cells = n * n
    box = int(round(n ** 0.5))
    canonical = sudoku_canonical_rows(instance.puzzle, n)
    dense = [[False] * (4 * cells) for _ in canonical]
    for i, idx in enumerate(canonical):
        r = idx // (n * n)
        rem = idx % (n * n)
        c = rem // n
        d = rem % n
        cell = r * n + c
        b = (r // box) * box + (c // box)
        dense[i][cell] = True
        dense[i][cells + r * n + d] = True
        dense[i][2 * cells + c * n + d] = True
        dense[i][3 * cells + b * n + d] = True
    columns = [[c for c, keep in enumerate(row) if keep] for row in dense]
    return 4 * cells, columns, canonical


# ---------------------------------------------------------------------------
# 3. Moteur Python (organe du depot)
# ---------------------------------------------------------------------------


def run_python_engine(instance: Instance, repeats: int, warmup: int, limit: int) -> EngineResult:
    """Execute le moteur Dancing Links du depot sur une instance."""
    encode_samples: List[float] = []
    solve_samples: List[float] = []
    solutions: List[Tuple[int, ...]] = []
    capped = False

    for run_index in range(warmup + repeats):
        start = time.perf_counter()
        n_cols, columns, canonical = encode_instance(instance)
        encoded = time.perf_counter()

        dlx = organ.DancingLinks(n_cols)
        for row_id, cols in enumerate(columns):
            dlx.add_row(canonical[row_id], cols)
        # Le moteur du depot interprete limit=0 comme "arreter immediatement" :
        # un plafond sans borne est rendu par une valeur hors de portee.
        dlx.search2(find_all=True, limit=limit if limit > 0 else 10 ** 9)
        resolved = time.perf_counter()

        if run_index >= warmup:
            encode_samples.append((encoded - start) * 1000.0)
            solve_samples.append((resolved - encoded) * 1000.0)
        solutions = [tuple(sorted(sol)) for sol in dlx.solutions_found]
        capped = limit > 0 and len(solutions) >= limit

    return EngineResult(
        engine="python_dlx",
        ident=instance.ident,
        count=len(solutions),
        capped=capped,
        encode_ms=round(statistics.median(encode_samples), 3),
        solve_ms=round(statistics.median(solve_samples), 3),
        solutions=solutions,
    )


# ---------------------------------------------------------------------------
# 4. Banc DlxLib (processus .NET separe)
# ---------------------------------------------------------------------------


def build_harness() -> List[str]:
    """Compile le banc et rend la commande qui le lance."""
    if shutil.which("dotnet") is None:
        raise RuntimeError("dotnet introuvable : le SDK .NET est requis pour compiler le banc")
    BUILD_DIR.mkdir(parents=True, exist_ok=True)
    command = [
        "dotnet", "build", str(BENCH_DIR / "DlxBenchmark.csproj"),
        "-c", "Release", "-o", str(BUILD_DIR), "--nologo", "-v", "quiet",
    ]
    completed = subprocess.run(
        command, capture_output=True, text=True, encoding="utf-8", errors="replace"
    )
    if completed.returncode != 0:
        raise RuntimeError(
            "echec de la compilation du banc:\n" + completed.stdout + completed.stderr
        )
    # net48 (Windows) produit un executable. Ailleurs, la DLL net10.0 est lancee
    # par `dotnet` : l'executable natif genere ne trouve pas le runtime quand le
    # SDK est installe hors des emplacements standard (~/.dotnet par exemple).
    windows = sys.platform == "win32"
    binary = BUILD_DIR / ("DlxBenchmark.exe" if windows else "DlxBenchmark.dll")
    if not binary.exists():
        raise RuntimeError("banc compile mais binaire absent : " + str(binary))
    return [str(binary)] if windows else ["dotnet", str(binary)]


def harness_protocol(instances: Sequence[Instance], repeats: int, warmup: int, limit: int) -> str:
    """Serialise les instances dans le protocole lu par le banc."""
    lines = [f"OPTIONS {repeats} {warmup} {limit}"]
    for instance in instances:
        if instance.kind == "matrix":
            lines.append(f"INSTANCE {instance.ident} matrix {len(instance.rows)} {len(instance.rows[0].split())}")
            lines.extend(instance.rows)
        else:
            lines.append(f"INSTANCE {instance.ident} sudoku {instance.size}")
            lines.append(instance.puzzle)
    return "\n".join(lines) + "\n"


def run_harness(
    command: List[str], instances: Sequence[Instance], repeats: int, warmup: int, limit: int
) -> Tuple[Dict[str, EngineResult], Dict[str, str]]:
    """Execute le banc et parse sa sortie."""
    completed = subprocess.run(
        command,
        input=harness_protocol(instances, repeats, warmup, limit),
        capture_output=True,
        text=True,
        encoding="utf-8",
        errors="replace",
    )
    if completed.returncode != 0:
        raise RuntimeError("le banc a echoue:\n" + completed.stdout + completed.stderr)

    meta: Dict[str, str] = {}
    results: Dict[str, EngineResult] = {}
    for line in completed.stdout.splitlines():
        parts = line.split()
        if not parts:
            continue
        if parts[0] == "META":
            meta[parts[1]] = " ".join(parts[2:])
        elif parts[0] == "RESULT":
            ident = parts[1]
            results[ident] = EngineResult(
                engine="dlxlib",
                ident=ident,
                count=int(parts[2]),
                capped=parts[3] == "1",
                encode_ms=float(parts[4]),
                solve_ms=float(parts[5]),
            )
        elif parts[0] == "SOL":
            ident = parts[1]
            results[ident].solutions.append(tuple(int(x) for x in parts[2:]))
    return results, meta


# ---------------------------------------------------------------------------
# 5. Temoins independants
# ---------------------------------------------------------------------------


def placements_4x4(canonical_rows: Sequence[int], n: int) -> Tuple[int, ...]:
    """Decode un ensemble de lignes canoniques Sudoku en placements (cellule, valeur 0-based)."""
    return tuple(sorted((idx // (n * n), idx % n) for idx in canonical_rows))


def witness_matrix(rows: Sequence[str]) -> Dict[str, object]:
    """Temoin d'une matrice : enumeration de tous les sous-ensembles de lignes."""
    dense = [[int(value) for value in row.split()] for row in rows]
    covers = [
        list(indices)
        for size in range(1, len(dense) + 1)
        for indices in combinations(range(len(dense)), size)
        if all(sum(dense[i][c] for i in indices) == 1 for c in range(len(dense[0])))
    ]
    return {"brute_force_count": len(covers), "brute_force_covers": covers}


def witness_4x4(puzzle: str) -> Dict[str, object]:
    """Temoin 4x4 : encodeur dedie du depot + enumeration par force brute."""
    dlx_solutions, status = organ.solve_4x4_all(puzzle, limit=100000)
    brute = organ.enumerate_4x4_independent(puzzle)
    dlx_set = {tuple(sorted(sol)) for sol in dlx_solutions}
    brute_set = {tuple(sorted(sol)) for sol in brute}
    return {
        "organ_dlx_count": len(dlx_solutions),
        "organ_dlx_status": status,
        "brute_force_count": len(brute),
        "agree": dlx_set == brute_set,
    }


def witness_9x9(puzzle: str) -> Dict[str, object]:
    """Temoin 9x9 : second encodeur du depot (324 colonnes, encodage non filtre)."""
    grid = organ.SudokuGrid.from_string(puzzle)
    dlx, row_info = organ.DLXSudokuSolver()._build_matrix(grid)
    dlx.search2(find_all=True, limit=2)
    first = dlx.solutions_found[0] if dlx.solutions_found else None
    placements = None
    if first is not None:
        placements = tuple(sorted((r * 9 + c, v - 1) for r, c, v in (row_info[rid] for rid in first)))
    return {
        "organ_dlx_count_up_to_2": len(dlx.solutions_found),
        "organ_first_solution": list(placements) if placements else None,
    }


# ---------------------------------------------------------------------------
# 6. Comparaison et rapport
# ---------------------------------------------------------------------------


def compare(
    instance: Instance,
    dlxlib: EngineResult,
    python_result: EngineResult,
    witness: Optional[Dict[str, object]],
) -> Dict[str, object]:
    """Compare les deux moteurs et le temoin sur une instance."""
    if instance.kind == "matrix":
        dlxlib_set = {tuple(sorted(sol)) for sol in dlxlib.solutions}
        python_set = {tuple(sorted(sol)) for sol in python_result.solutions}
    else:
        n = instance.size
        dlxlib_set = {placements_4x4(sol, n) for sol in dlxlib.solutions}
        python_set = {placements_4x4(sol, n) for sol in python_result.solutions}

    agreement = {
        "counts_equal": dlxlib.count == python_result.count,
        "solutions_equal": dlxlib_set == python_set,
    }
    if witness is not None:
        if "brute_force_count" in witness:
            agreement["witness_count"] = witness["brute_force_count"]
            agreement["witness_count_equal"] = dlxlib.count == witness["brute_force_count"]
        if "agree" in witness:
            agreement["witness_agrees_with_organ"] = bool(witness["agree"])
        if "brute_force_covers" in witness:
            covers = {tuple(cover) for cover in witness["brute_force_covers"]}
            agreement["witness_solutions_equal"] = dlxlib_set == covers
        if "organ_dlx_count_up_to_2" in witness:
            agreement["witness_count"] = witness["organ_dlx_count_up_to_2"]
            agreement["witness_count_equal"] = dlxlib.count == witness["organ_dlx_count_up_to_2"]

    return {
        "ident": instance.ident,
        "label": instance.label,
        "kind": instance.kind,
        "dlxlib": {
            "count": dlxlib.count,
            "capped": dlxlib.capped,
            "encode_ms": dlxlib.encode_ms,
            "solve_ms": dlxlib.solve_ms,
        },
        "python_dlx": {
            "count": python_result.count,
            "capped": python_result.capped,
            "encode_ms": python_result.encode_ms,
            "solve_ms": python_result.solve_ms,
        },
        "agreement": agreement,
        "witness": witness,
    }


def render_markdown(report: Dict[str, object]) -> str:
    """Rend le tableau de synthese en Markdown."""
    lines = [
        "# Comparaison DlxLib / moteur DLX du depot",
        "",
        f"- DlxLib : version {report['meta']['dlxlib_version']}, "
        f"runtime {report['meta']['runtime']}",
        f"- Machine : {report['meta']['machine']}",
        f"- Python : {report['meta']['python']}",
        f"- Protocole : {report['protocol']['repeats']} repetitions mesurees, "
        f"{report['protocol']['warmup']} echauffement(s), mediane retenue",
        "",
        "| Instance | Solutions (DlxLib / Python) | Encodage ms (DlxLib / Python) | "
        "Resolution ms (DlxLib / Python) | Temoin | Comptages d'accord | Solutions identiques |",
        "|---|---|---|---|---|---|---|",
    ]
    for row in report["instances"]:
        dlxlib = row["dlxlib"]
        python_result = row["python_dlx"]
        agreement = row["agreement"]
        witness = row["witness"] or {}
        witness_label = ""
        if "brute_force_count" in witness:
            witness_label = f"force brute : {witness['brute_force_count']}"
        elif "organ_dlx_count_up_to_2" in witness:
            witness_label = f"encodeur du depot : {witness['organ_dlx_count_up_to_2']}"
        lines.append(
            f"| {row['ident']} | {dlxlib['count']} / {python_result['count']} | "
            f"{dlxlib['encode_ms']:.3f} / {python_result['encode_ms']:.3f} | "
            f"{dlxlib['solve_ms']:.3f} / {python_result['solve_ms']:.3f} | "
            f"{witness_label} | "
            f"{'oui' if agreement.get('counts_equal') else 'NON'} | "
            f"{'oui' if agreement.get('solutions_equal') else 'NON'} |"
        )
    lines += [
        "",
        "Les temps sont exprimes en millisecondes et medianes sur les repetitions mesurees.",
        "L'encodage est mesure separement de la resolution dans les deux moteurs.",
        "",
    ]
    return "\n".join(lines)


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repeats", type=int, default=5)
    parser.add_argument("--warmup", type=int, default=2)
    parser.add_argument("--limit", type=int, default=0, help="0 = aucune limite de solutions")
    args = parser.parse_args()

    instances, skipped_sources = build_instances()
    command = build_harness()
    dlxlib_results, meta = run_harness(command, instances, args.repeats, args.warmup, args.limit)

    rows: List[Dict[str, object]] = []
    for instance in instances:
        python_result = run_python_engine(instance, args.repeats, args.warmup, args.limit)
        dlxlib_result = dlxlib_results[instance.ident]
        if instance.kind == "sudoku":
            witness = witness_4x4(instance.puzzle) if instance.size == 4 else witness_9x9(instance.puzzle)
        else:
            witness = witness_matrix(instance.rows)
        rows.append(compare(instance, dlxlib_result, python_result, witness))

    report = {
        "meta": {
            "dlxlib_version": meta.get("dlxlib_version", "inconnue"),
            "runtime": meta.get("runtime", "inconnu"),
            "machine": meta.get("machine", "inconnu"),
            "python": f"{platform.python_implementation()} {platform.python_version()}",
            "platform": platform.platform(),
            "sources_grilles_absentes": skipped_sources,
        },
        "protocol": {
            "repeats": args.repeats,
            "warmup": args.warmup,
            "limit": args.limit,
        },
        "instances": rows,
    }

    RESULTS_DIR.mkdir(parents=True, exist_ok=True)
    (RESULTS_DIR / "dlx_comparison.json").write_text(
        json.dumps(report, indent=2, ensure_ascii=False) + "\n", encoding="utf-8"
    )
    (RESULTS_DIR / "dlx_comparison.md").write_text(
        render_markdown(report), encoding="utf-8"
    )

    failures = [
        row["ident"]
        for row in rows
        if not row["agreement"]["counts_equal"]
        or not row["agreement"]["solutions_equal"]
        or not row["agreement"].get("witness_count_equal", True)
        or not row["agreement"].get("witness_solutions_equal", True)
    ]
    for row in rows:
        print(
            f"{row['ident']}: DlxLib={row['dlxlib']['count']} "
            f"Python={row['python_dlx']['count']} "
            f"identiques={row['agreement']['solutions_equal']}"
        )
    if failures:
        print("DESACCORD sur : " + ", ".join(failures), file=sys.stderr)
        return 1
    if skipped_sources:
        print(
            "GRILLES ABSENTES : " + ", ".join(skipped_sources)
            + " — comparaison incomplete, sources du corpus manquantes.",
            file=sys.stderr,
        )
        return 1
    print("Toutes les instances concordent (comptes et solutions).")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
