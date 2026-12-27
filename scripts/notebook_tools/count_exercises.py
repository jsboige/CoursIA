#!/usr/bin/env python3
"""Count exercises per pedagogical notebook (issue #2161 tooling).

Counts exercise cells -- the convention is >= 3 exercises per notebook. This
tool exists because the historical scan used a strict `^#+\\s*Exercice` regex
that UNDERCOUNTED two real cases (the G.1 finding from the #2161 audit cycle):

  1. Exercise headers in forms the strict regex misses, e.g.
        `## 8. Exercice : ...`   (numbered section header)
        `### Exercice - Exploration`  (dash separator, no number)
     The strict `^#+\\s*Exercice` requires the word right after the hashes with
     no intervening number/dash, so `## 8. Exercice` was missed.
  2. Exercise CODE cells with NO markdown header at all -- a stub code cell
     whose first comment is `# Exercice ...` (Python/F#/Lean) or
     `// Exercice ...` (C# / .NET Interactive) but is not preceded by any
     markdown "Exercice" header. A header-only counter never sees these.

This tool counts `\bexercice\b` ANYWHERE in a markdown header (numbered or not)
PLUS stub code cells whose source comments reference an exercise, then
de-duplicates so an exercise that is both a markdown header AND the following
code cell counts once.

An exercise is defined here as a STUB (work for the student), per the
exercise/example labeling convention:
  - markdown "Exercice" header whose following code cell is a stub, OR
  - a stub code cell whose own source comments contain "Exercice".

The "Exemple" side of that convention is NOT re-guessed here (#23398). A code
cell placed under a CREDITED example header (``### Exemple ... (credite #N)``)
is EXAMPLE content, never an exercise: the digestion of the student work
(#15042) keeps the student's code VERBATIM there -- original ``# Exercice N``
header included -- so counting it as an exercise would invent a workload that
does not exist. The ATTRIBUTION has ONE owner, ``check_credited_examples``
(``is_credited_example_header``), which this counter CONSUMES. Without an
attribution the example header says nothing about the role of the code: the
CONTENT decides (a stub stays an exercise), exactly as for the reading organ
(``check_split_reading_cells.is_exercise_cell``).

Usage:
    python count_exercises.py                                  # all pedagogical notebooks
    python count_exercises.py --family IIT                     # single family
    python count_exercises.py MyIA.AI.Notebooks/IIT/IIT-01-IntroToPyPhi-Python.ipynb   # single notebook
    python count_exercises.py --threshold 3                    # default: flag < 3
    python count_exercises.py --json                           # machine-readable
    python count_exercises.py --check                          # exit 1 if any sub-threshold

Exit codes:
    0 -- no sub-threshold notebooks (or non-check mode)
    1 -- one or more pedagogical notebooks below threshold (--check only)

Excludes (same convention as count_notebooks_by_series.py): .ipynb_checkpoints,
research, archive, _output, partner-course, examples, obj, bin, .git, plus
`.QuantConnect`/`TrashBin` (QuantConnect CLI app-data + recycle bin of deleted
project notebooks -- not pedagogical content).

Beyond those directory exclusions, each remaining notebook is classified into
the pedagogical corpus or out of it (see "Corpus scope" below), because the
convention answers two questions and not one: which notebooks are course
material, and what minimum applies to those that are. The count of what scope
removed is reported as `Out of corpus`, so a narrowed run stays distinguishable
from a clean one.
"""

from __future__ import annotations

import argparse
import json
import re
import sys
from dataclasses import dataclass, field
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parent.parent.parent
NOTEBOOKS_DIR = REPO_ROOT / "MyIA.AI.Notebooks"

# La convention d'attribution d'un exemple guide a UN proprietaire (#23398) :
# ce module. On la CONSOMME au lieu de rededuire « un titre Exemple suivi de
# code » -- deux deductions qui divergent (compteur vs organe de lecture).
sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_credited_examples import is_credited_example_header  # noqa: E402


# Tranche T7 (#26364) : la COUCHE DE DÉCISION du comptage sort dans
# `scripts/notebook_tools/exercises_count_decision.py`, un module PUR : il
# reçoit des structures déjà lues (le texte d'une cellule, les cellules d'un
# carnet, les parties d'un chemin) et rend des structures. L'organe garde la
# LECTURE du carnet, la MESURE du chemin et les EFFETS.
import exercises_count_decision  # noqa: E402

# Le contrat d'EXPORT est verrouillé par
# `scripts/tests/test_count_exercises_stub_gate.py::test_discriminators_are_exported` :
# les trois discriminant doivent rester importables DEPUIS l'organe. Ils sont
# DÉCIDÉS dans le module pur -- l'organe en garde les NOMS (même fonction).
from exercises_count_decision import (  # noqa: E402
    ExerciseHit,
    code_cell_mentions_exercise as _code_cell_mentions_exercise,
    exercise_number as _exercise_number,
    is_stub_code as _is_stub_code,
)

#: Standard exercise budget for an ordinary course notebook (#2161).
DEFAULT_THRESHOLD = 3

EXCLUDE_DIRS = {
    ".ipynb_checkpoints", ".git", "__pycache__", "obj", "bin",
    "_output", "research", "archive", "partner-course", "examples",
    ".venv", "node_modules",
    # QuantConnect CLI app-data: the hidden `.QuantConnect/` directory holds the
    # CLI's metadata + `TrashBin/` (a recycle bin of deleted project research.ipynb).
    # Counting 450+ trashed notebooks as "pedagogical" inflated the sub-threshold
    # tally (false sub-3) -- same class of artifact gap as `_output.ipynb`.
    ".QuantConnect", "TrashBin",
}


#: Kinds that carry no exercise budget: they are outside the corpus entirely.
OUT_OF_CORPUS_KINDS = frozenset(
    {"artifact", "template", "vendored", "archive", "legacy", "tooling", "student"}
)


def classify_notebook(path: Path) -> tuple[str, int | None]:
    """Return ``(kind, threshold)`` for a notebook path.

    ``threshold`` is ``None`` when the notebook is outside the pedagogical
    corpus (kind in :data:`OUT_OF_CORPUS_KINDS`); such notebooks are never
    sub-threshold because the convention does not apply to them.

    ``standard_threshold`` applies to ordinary course notebooks. Setup and Lean
    notebooks stay in the corpus -- they ARE course material -- but carry a
    minimum of 0 per :data:`KIND_MINIMUM`, so raising ``--threshold`` never
    invents an exercise budget for a notebook the rule exempts.
    """
    return _classify(path, standard_threshold=DEFAULT_THRESHOLD)


def _scope_parts(path: Path, root: Path | None = None) -> tuple[str, ...]:
    """Path components that may carry classification signal.

    The directory rules below (underscore, legacy, `groupe-`) must only see the
    part of the path INSIDE the scanned tree. The absolute prefix above it
    belongs to whoever cloned the repo, and it is not signal: a checkout under
    `.../_worktrees/` or `.../legacy-box/` would otherwise classify every
    notebook in the repository as archive -- silently, and with a green
    `--check`, since an empty corpus cannot fail. Caught by a unit test whose
    own `tmp_path` happened to contain the substring `legacy`.
    """
    for anchor in (root, NOTEBOOKS_DIR, REPO_ROOT):
        if anchor is None:
            continue
        try:
            return path.resolve().relative_to(anchor.resolve()).parts
        except (ValueError, OSError):
            continue
    return path.parts


def _classify(
    path: Path, standard_threshold: int, root: Path | None = None
) -> tuple[str, int | None]:
    """Genre et seuil d'un carnet : la MESURE est ici, la DÉCISION est dans le
    module pur.

    Tranche T7 (#26364) : la DÉCISION du genre sort dans
    `scripts/notebook_tools/exercises_count_decision.py`. Cette fonction ne
    fait plus que MESURER : elle résout le chemin, le relativise à la racine
    du corpus, et passe ces mesures au module, qui applique les règles du
    genre (archive, legacy, student, template, artifact, tooling, setup,
    lean, statut déclaré, standard).
    """
    parts = _scope_parts(path, root)
    stem = path.stem
    # La TOPOLOGIE de MyIA.AI.Notebooks/ est une MESURE : elle se lit sur le
    # chemin résolu. Le module pur ne touche pas au disque.
    try:
        notebooks_parts = path.resolve().relative_to(NOTEBOOKS_DIR.resolve()).parts
    except (ValueError, OSError):
        notebooks_parts = ()  # outside NOTEBOOKS_DIR entirely -> not top-level
    return exercises_count_decision.classify_notebook_kind(
        parts,
        stem,
        notebooks_depth=len(notebooks_parts),
        standard_threshold=standard_threshold,
    )


@dataclass
class NotebookCount:
    """Exercise count for one notebook with per-hit evidence."""

    path: Path
    exercises: list[ExerciseHit] = field(default_factory=list)
    #: Markdown exercise_instance lines that named a subject but found no paired
    #: stub ("declared subject with no write-space"). Distinguishes a notebook
    #: whose three exercise headers are all orphans (CSK: 01-GitHub-Copilot-SDK
    #: -Binding) from one with genuinely no exercise at all (R05b demo): both
    #: render `count == 0` but mean opposite things (#15080 D01, acceptance 3).
    unpaired_markdown_instances: int = 0
    parse_error: str | None = None

    @property
    def count(self) -> int:
        return len(self.exercises)

    @property
    def conforming(self) -> bool:
        # parse errors are reported separately, never a silent conform
        return self.parse_error is None




def _governing_header(cells: list[dict], idx: int) -> dict | None:
    """En-tete markdown qui commande la cellule `idx` (None s'il n'y en a pas).

    Remontee en arriere : les cellules markdown SANS titre sont ignorees
    (c'est de la prose, pas un en-tete) ; le premier TITRE markdown trouve
    commande la cellule. Une cellule de CODE interrompt la remontee : le lien
    de section est rompu, et l'on ne rattache pas la cellule a un titre qui
    precede une autre section de code.

    MEME REGLE que ``check_split_reading_cells._governing_header`` (organe de
    lecture) -- la duplication est VOLONTAIRE : le compteur ne doit pas
    dependre de l'organe de lecture (qui a ses propres dependances), mais la
    CONVENTION d'attribution, elle, est consommee chez son proprietaire.
    """
    for j in range(idx - 1, -1, -1):
        cell = cells[j]
        if cell.get("cell_type") == "code":
            return None
        if cell.get("cell_type") != "markdown":
            continue
        src = "".join(cell.get("source", [])).strip()
        if not src:
            continue
        if src.split("\n", 1)[0].lstrip().startswith("#"):
            return cell
    return None


def _credited_example_code_indices(cells: list[dict]) -> set[int]:
    """Indices des cellules de code qui sont du contenu d'EXEMPLE GUIDE CREDITE.

    Une cellule de code placee sous un en-tete d'exemple GUIDE CREDITE n'est
    pas un exercice : la digestion des travaux etudiants (#15042) y conserve
    le code de l'etudiant VERBATIM, en-tete d'origine « # Exercice N » compris.
    L'ATTRIBUTION est le discriminant, et elle a UN proprietaire :
    ``check_credited_examples.is_credited_example_header`` (#23398).

    Sans attribution, l'en-tete d'exemple ne dit rien du role du code : c'est
    le CONTENU qui tranche (un stub reste un exercice), exactement comme pour
    l'organe de lecture (``check_split_reading_cells.is_exercise_cell``).
    """
    out: set[int] = set()
    for idx, cell in enumerate(cells):
        if cell.get("cell_type") != "code":
            continue
        header = exercises_count_decision.section_header(cells, idx)
        if header is not None and is_credited_example_header(header):
            out.add(idx)
    return out


def count_exercises_in_notebook(path: Path) -> NotebookCount:
    """Count exercises in one notebook, with per-cell evidence.

    Deduplication: an exercise may appear as BOTH a markdown header AND an
    adjacent code stub. We pair them so it counts once. Pairing covers two
    layouts -- the common one (header at cell i, stub at cell i+1) and the
    "fill-in box then description" layout (stub at cell i, header at cell i+1).
    The backward layout is gated by a matching exercise NUMBER so a stub
    belonging to the *previous* exercise in a sequential layout (header N ->
    stub N -> header N+1) is never absorbed. A code-cell exercise with no
    paired header is its own exercise.

    Tranche T7 (#26364) : la LECTURE du carnet reste ici -- c'est elle qui
    touche au disque -- et la DÉCISION sort dans
    `scripts/notebook_tools/exercises_count_decision.py`, qui reçoit les
    cellules déjà lues.
    """
    result = NotebookCount(path=path)
    try:
        with open(path, "r", encoding="utf-8-sig") as f:
            nb = json.load(f)
    except (json.JSONDecodeError, UnicodeDecodeError) as exc:
        result.parse_error = f"Failed to parse notebook: {exc}"
        return result

    cells = nb.get("cells", [])
    # Les cellules de code qui sont du contenu d'exemple guide CRÉDITÉ sont
    # une MESURE : la convention d'attribution a UN propriétaire
    # (`check_credited_examples`), l'organe la consomme chez lui.
    credited_example_indices = _credited_example_code_indices(cells)
    decision = exercises_count_decision.decide_exercises(
        cells, credited_example_indices)
    result.exercises.extend(decision.exercises)
    result.unpaired_markdown_instances = decision.unpaired_markdown_instances
    return result


def iter_pedagogical_notebooks(root: Path) -> list[Path]:
    """Yield pedagogical .ipynb paths, applying the standard exclusions.

    Excludes execution-artifact notebooks whose filename ends in `_output.ipynb`
    (the papermill convention used in this repo: each lab has both
    `LabN-Name.ipynb` and `LabN-Name_output.ipynb`; counting both double-counts).

    Also excludes notebooks that :func:`classify_notebook` places outside the
    pedagogical corpus (research artifacts, quantbooks, templates, probes,
    vendored sub-repos, archives). Without that filter the default target list
    is not the corpus, and every aggregate computed from it -- conforming count,
    sub-threshold tally, ``--check`` exit code -- carries a denominator that
    silently includes material the convention never applied to.
    """
    return corpus_scope(root)[0]


def corpus_scope(root: Path) -> tuple[list[Path], dict[str, int]]:
    """Return ``(corpus, removed_by_kind)`` for a tree.

    The second element is the part a plain filter throws away. Reporting the
    corpus size alone would leave the reader unable to tell a tool that
    inspected everything from one that quietly narrowed its own scope -- the
    failure this change exists to fix, so it must not be reintroduced by the
    fix itself. `--check` prints it as `Out of corpus`.
    """
    out: list[Path] = []
    removed: dict[str, int] = {}
    if not root.exists():
        return out, removed
    for nb_path in sorted(root.rglob("*.ipynb")):
        # #8858-class guard: root.rglob yields ABSOLUTE paths, so filtering
        # on nb_path.parts (absolute components) matches the repo's ABSOLUTE
        # path whenever the clone lives under a skip-named ancestor (e.g.
        # .../archive/CoursIA/... or .../research/...) and silently empties
        # the entire corpus -- a false-empty corpus then passes --check
        # trivially. Filter on the path RELATIVE to the scan root instead.
        rel_parts = nb_path.relative_to(root).parts
        if any(exc in rel_parts for exc in EXCLUDE_DIRS):
            continue
        if nb_path.stem.endswith("_output"):
            continue
        kind, _ = _classify(nb_path, standard_threshold=DEFAULT_THRESHOLD, root=root)
        if kind in OUT_OF_CORPUS_KINDS:
            removed[kind] = removed.get(kind, 0) + 1
            continue
        out.append(nb_path)
    return out, removed


def _family_of(path: Path, notebooks_dir: Path) -> str:
    try:
        rel = path.relative_to(notebooks_dir)
        return rel.parts[0] if rel.parts else "_root"
    except ValueError:
        return "_root"


def _display_path(path: Path) -> Path:
    """Repo-relative form for reporting, falling back to the path itself.

    `relative_to` raises for an absolute path outside the repo, so reporting a
    target collected from elsewhere would crash the run rather than print it.
    """
    if not path.is_absolute():
        return path
    try:
        return path.relative_to(REPO_ROOT)
    except ValueError:
        return path


def run(
    targets: list[Path],
    threshold: int,
    json_out: bool,
    check: bool,
    root: Path | None = None,
    removed_by_kind: dict[str, int] | None = None,
) -> int:
    """Execute the count over the given targets. Returns exit code for --check.

    ``root`` is the tree the targets were collected from; it anchors path-based
    classification so the prefix above it never carries signal (:func:`_scope_parts`).
    """
    if json_out:
        return _run_json(targets, threshold, root, removed_by_kind)
    return _run_text(targets, threshold, check, root, removed_by_kind)


def _run_text(
    targets: list[Path],
    threshold: int,
    check: bool,
    root: Path | None = None,
    removed_by_kind: dict[str, int] | None = None,
) -> int:
    sub_threshold: list[tuple[Path, NotebookCount, str, int]] = []
    parse_errors: list[tuple[Path, str]] = []
    exempt: list[tuple[Path, str]] = []
    by_kind: dict[str, int] = {}
    total_notebooks = 0
    total_exercises = 0

    for nb_path in targets:
        kind, effective = _classify(nb_path, standard_threshold=threshold, root=root)
        by_kind[kind] = by_kind.get(kind, 0) + 1
        if effective is None:
            exempt.append((nb_path, kind))
            continue
        total_notebooks += 1
        cnt = count_exercises_in_notebook(nb_path)
        if cnt.parse_error:
            parse_errors.append((nb_path, cnt.parse_error))
            continue
        total_exercises += cnt.count
        if cnt.count < effective:
            sub_threshold.append((nb_path, cnt, kind, effective))

    print(f"Notebooks in corpus : {total_notebooks}")
    print(f"Total exercises     : {total_exercises}")
    print(
        f"Threshold           : >= {threshold} for course notebooks "
        f"(setup / Lean exempt -- #2161 table)"
    )
    print(
        f"Conforming          : "
        f"{total_notebooks - len(sub_threshold) - len(parse_errors)}"
    )
    print(f"Sub-threshold       : {len(sub_threshold)}")
    if parse_errors:
        print(f"Parse errors        : {len(parse_errors)}")
    # The denominator, spelled out: without it, "N sub-threshold" is not
    # actionable because it silently mixes exempt material into the tally.
    removed = dict(removed_by_kind or {})
    for _, kind in exempt:  # explicitly-passed paths the scan never saw
        removed[kind] = removed.get(kind, 0) + 1
    if removed:
        detail = ", ".join(f"{k}={v}" for k, v in sorted(removed.items()))
        print(f"Out of corpus       : {sum(removed.values())} ({detail})")

    if sub_threshold:
        print("\n--- Sub-threshold notebooks (with evidence) ---")
        for nb_path, cnt, kind, effective in sub_threshold:
            rel = _display_path(nb_path)
            print(f"\n[{cnt.count}/{effective}] ({kind}) {rel}")
            if cnt.unpaired_markdown_instances:
                print(
                    f"    ! {cnt.unpaired_markdown_instances} exercise heading(s) "
                    f"with no paired stub (subject declared, no cell to write in)"
                )
            for hit in cnt.exercises:
                print(f"    cell {hit.cell_index:>3} ({hit.cell_type:<8} {hit.detected_by}): {hit.preview}")
    else:
        print("\nAll scanned notebooks meet the threshold.")

    if parse_errors:
        print("\n--- Parse errors (investigate manually) ---")
        for nb_path, err in parse_errors:
            print(f"  {nb_path}: {err[:120]}")

    if check and sub_threshold:
        return 1
    return 0


def _run_json(
    targets: list[Path],
    threshold: int,
    root: Path | None = None,
    removed_by_kind: dict[str, int] | None = None,
) -> int:
    payload = {
        "threshold": threshold,
        "out_of_corpus": dict(sorted((removed_by_kind or {}).items())),
        "notebooks": [],
    }
    for nb_path in targets:
        kind, effective = _classify(nb_path, standard_threshold=threshold, root=root)
        cnt = count_exercises_in_notebook(nb_path)
        entry = {
            "path": str(_display_path(nb_path)),
            "count": cnt.count,
            #: Exercise-instance headers with no paired stub -- a subject declared
            #: but no cell to write in. Distinguishes `count == 0` for a notebook
            #: whose exercises are detached headings (CSK) from one with no
            #: exercise at all (R05b demo) (#15080 D01, acceptance 3).
            "declared_markdown_instances": cnt.unpaired_markdown_instances,
            "kind": kind,
            # None => outside the pedagogical corpus, so never sub-threshold.
            "effective_threshold": effective,
            "in_corpus": effective is not None,
            "conforming": effective is None
            or (cnt.count >= effective and cnt.parse_error is None),
            "parse_error": cnt.parse_error,
            "evidence": [
                {
                    "cell_index": h.cell_index,
                    "cell_type": h.cell_type,
                    "detected_by": h.detected_by,
                    "number": h.number,
                    "preview": h.preview,
                }
                for h in cnt.exercises
            ],
        }
        payload["notebooks"].append(entry)
    print(json.dumps(payload, indent=2, ensure_ascii=False))
    return 0


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Count exercises per pedagogical notebook (#2161).",
    )
    parser.add_argument(
        "paths",
        nargs="*",
        help="Notebook paths or directories. Defaults to all pedagogical notebooks.",
    )
    parser.add_argument(
        "--family",
        help="Restrict to a top-level family under MyIA.AI.Notebooks/ (e.g. IIT, ML).",
    )
    parser.add_argument(
        "--threshold",
        type=int,
        default=DEFAULT_THRESHOLD,
        help=(
            f"Minimum exercises for an ordinary course notebook "
            f"(default: {DEFAULT_THRESHOLD}, per #2161). Setup and Lean "
            f"notebooks are exempt by the rule's exception table and are never "
            f"flagged, whatever value is passed here."
        ),
    )
    parser.add_argument(
        "--json",
        dest="json_out",
        action="store_true",
        help="Emit machine-readable JSON.",
    )
    parser.add_argument(
        "--check",
        action="store_true",
        help="Exit 1 if any notebook is below threshold (for CI / gates).",
    )
    args = parser.parse_args(argv)

    # Resolve targets.
    targets: list[Path] = []
    removed_by_kind: dict[str, int] = {}
    scan_root: Path | None = None

    def _absorb(root: Path) -> None:
        found, removed = corpus_scope(root)
        targets.extend(found)
        for kind, n in removed.items():
            removed_by_kind[kind] = removed_by_kind.get(kind, 0) + n

    if args.paths:
        for raw in args.paths:
            p = Path(raw)
            if not p.exists():
                print(f"warning: {raw} does not exist, skipping", file=sys.stderr)
                continue
            if p.is_dir():
                _absorb(p)
            elif p.suffix == ".ipynb":
                targets.append(p)
    elif args.family:
        scan_root = NOTEBOOKS_DIR / args.family
        _absorb(scan_root)
    else:
        scan_root = NOTEBOOKS_DIR
        _absorb(scan_root)

    if not targets:
        print("No notebooks matched the given targets.", file=sys.stderr)
        return 0

    return run(
        targets,
        threshold=args.threshold,
        json_out=args.json_out,
        check=args.check,
        root=scan_root,
        removed_by_kind=removed_by_kind,
    )


if __name__ == "__main__":
    sys.exit(main())
