"""Tests for scripts/notebook_tools/scan_md_hierarchy.py.

Locks in the COLLAPSED-MARKDOWN detector added for #3966: a markdown cell
whose newlines were stripped (heading + prose + GFM table separator + fenced
code glued onto ONE line) must be flagged, while legitimate tables, blockquoted
tables, and fenced ASCII art (all with their newlines intact) must stay SILENT.
Also guards the pre-existing H1-DEEP / MULTI-H1 / HINT-AS-HEADING checks.
"""

import json
import sys
import tempfile
from pathlib import Path

import pytest

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
from scan_md_hierarchy import (  # noqa: E402
    iter_notebooks, scan_notebook, _has_collapsed_markdown, main)


# ---------------------------------------------------------------------------
# Helpers
# ---------------------------------------------------------------------------

def _md(source) -> dict:
    # Match the real notebook convention: source is a list of lines (str stayed
    # joined is also accepted by the scanner). Default to list-of-lines.
    if isinstance(source, str):
        source = [source]
    return {"cell_type": "markdown", "source": source}


def _code(source: str) -> dict:
    return {"cell_type": "code", "source": [source], "execution_count": 1, "outputs": []}


def _write_nb(cells: list[dict]) -> str:
    nb = {"cells": cells, "metadata": {}, "nbformat": 4, "nbformat_minor": 5}
    f = tempfile.NamedTemporaryFile(
        mode="w", suffix=".ipynb", delete=False, encoding="utf-8")
    json.dump(nb, f)
    f.close()
    return f.name


def _kinds(path: str) -> list[str]:
    return [f["kind"] for f in scan_notebook(path)]


# ---------------------------------------------------------------------------
# COLLAPSED-MARKDOWN — true positives (must flag)
# ---------------------------------------------------------------------------

def test_collapsed_heading_plus_table_on_one_line():
    """The canonical #3966 defect: heading + prose + table rows glued."""
    collapsed = (
        "### Analyse### Détail| Méthode | Rôle ||---------|------|"
        "| init() | construit |"
    )
    path = _write_nb([_md(collapsed)])
    assert "COLLAPSED-MARKDOWN" in _kinds(path)


def test_collapsed_heading_plus_fence_on_one_line():
    """Heading + fenced code opener + glued table rows (GenAI payoff diagrams).

    The detector keys on the glued GFM table separator (its documented
    signature); the heading+fence glue alone is a different, out-of-scope
    defect. This cell is flagged because the table rows are also collapsed.
    """
    collapsed = (
        "### Diagramme des payoffs  ``` LONG CALL ... LONG PUT ... ```  "
        "| Stratégie | Payoff ||-----------|--------|| Call | +∞ |"
    )
    assert _has_collapsed_markdown(collapsed)


def test_heading_fence_glue_without_table_out_of_scope():
    """Heading + fence glued but NO table-separator fragment -> not flagged.

    Documents the detector's scope: it catches table-separator collapse
    (#3966), not pure heading/fence gluing. The latter is a separate defect.
    """
    glued = "### Diagramme des payoffs  ``` LONG CALL (Achat d'un Call)"
    assert not _has_collapsed_markdown(glued)


def test_collapsed_multiple_headings_on_one_line():
    """Multiple section headers glued (no table, but separator fragment absent)."""
    # No table-separator fragment here -> NOT a collapsed-markdown case per the
    # detector's signature (it keys on a glued table separator). This documents
    # the detector's scope: it catches table-collapse, not heading-only gluing.
    glued = "## Partie 4### 4.1 Concept Lorem ipsum"
    assert not _has_collapsed_markdown(glued)


# ---------------------------------------------------------------------------
# COLLAPSED-MARKDOWN — false positives (must stay SILENT)
# ---------------------------------------------------------------------------

def test_clean_table_not_flagged():
    """A well-formed GFM table with its separator on its own line is clean."""
    clean = (
        "| Colonne A | Colonne B |\n"
        "|-----------|-----------|\n"
        "| 1         | 2         |\n"
    )
    assert not _has_collapsed_markdown(clean)


def test_clean_blockquoted_table_not_flagged():
    """A blockquoted table (`> |---|---|`) is a legit table, not collapsed."""
    clean = (
        "> | Avantage | Inconvénient |\n"
        "> |----------|--------------|\n"
        "> | rapide   | coûteux      |\n"
    )
    assert not _has_collapsed_markdown(clean)


def test_clean_aligned_table_not_flagged():
    """Alignment colons in the separator are still a clean separator row."""
    clean = (
        "| Gauche | Centre | Droite |\n"
        "|:-------|:------:|-------:|\n"
        "| a      | b      | c      |\n"
    )
    assert not _has_collapsed_markdown(clean)


def test_clean_table_without_trailing_pipes_not_flagged():
    """GFM allows tables without trailing pipes (`|---|---`, no closing `|`).

    Regression guard: an earlier version of CLEAN_SEP_LINE_RE required a trailing
    pipe and false-positived on these, caught on Sudoku-06 cell 1 (a valid table).
    """
    clean = (
        "| Composant | Description | Taille\n"
        "|-----------|-------------|-------\n"
        "| **Variables** | $X_{i,j}$ | 81\n"
        "| **Domaines** | $D_{i,j}$ | 9\n"
    )
    assert not _has_collapsed_markdown(clean)


def test_clean_table_no_trailing_pipe_and_aligned_not_flagged():
    """Mix: no trailing pipe + alignment colons is still a clean separator."""
    clean = (
        "| Algo | Type\n"
        "|:-----|----:\n"
        "| BT   | Recherche\n"
    )
    assert not _has_collapsed_markdown(clean)


def test_clean_fence_with_table_inside_not_flagged():
    """A fenced code block documenting a table (newlines intact) is clean."""
    clean = (
        "Exemple de tableau markdown :\n"
        "```\n"
        "| a | b |\n"
        "|---|---|\n"
        "| 1 | 2 |\n"
        "```\n"
    )
    assert not _has_collapsed_markdown(clean)


def test_clean_file_tree_in_fence_not_flagged():
    """A fenced ASCII file tree (`|-- file`) is CODE, not a collapsed table.

    Regression guard: without fence-aware stripping, the `|--` of a file tree
    triggered the table-separator fragment and false-positived. Caught on
    Lean-12 cell 16 (Lean port file listing). Tilde fences too.
    """
    clean = (
        "### Architecture du port\n\n"
        "```\n"
        "sensitivity_lean/\n"
        "|-- lakefile.lean\n"
        "|-- MainTheorem.lean\n"
        "|-- Hypercube.lean\n"
        "```\n\n"
        "Le port s'inspire de Mathlib.\n"
    )
    assert not _has_collapsed_markdown(clean)


def test_clean_tilde_fence_file_tree_not_flagged():
    """Tilde fences (~~~) are also respected."""
    clean = (
        "Arbre :\n~~~\n|-- a\n|-- b\n~~~\n"
    )
    assert not _has_collapsed_markdown(clean)


def test_collapsed_fence_glued_still_flagged():
    # A truly collapsed cell (fence opener glued to a heading, no newlines) is
    # still flagged: the glued line does not start with a fence marker so the
    # fence-stripping leaves it intact, and the glued table fragment is detected.
    collapsed = (
        "### Architecture ``` sensitivity_lean/ |-- lakefile | Fichier | Lignes ||---|---|"
    )
    assert _has_collapsed_markdown(collapsed)


def test_clean_cell_without_any_table_not_flagged():
    """A normal prose+heading cell with no table is never flagged."""
    clean = "## Introduction\n\nDu paragraphe normal ici.\n"
    assert not _has_collapsed_markdown(clean)


# ---------------------------------------------------------------------------
# Integration — scan_notebook end-to-end
# ---------------------------------------------------------------------------

def test_scan_clean_notebook_no_findings():
    cells = [
        _md("# Titre du notebook\n"),
        _md("## Section\n\n| A | B |\n|---|---|\n| 1 | 2 |\n"),
        _code("print('ok')"),
    ]
    assert _kinds(_write_nb(cells)) == []


def test_scan_collapsed_cell_flagged_integration():
    cells = [
        _md("# Titre\n"),
        _md("## Synthèse| Cas | Verdict ||-----|---------|| a | ok |"),
    ]
    kinds = _kinds(_write_nb(cells))
    assert "COLLAPSED-MARKDOWN" in kinds


# ---------------------------------------------------------------------------
# Regression guard — pre-existing checks still work
# ---------------------------------------------------------------------------

def test_h1_deep_still_detected():
    """An H1 in the 2nd markdown cell (not the first) is still H1-DEEP."""
    cells = [
        _md("# Premier titre\n"),
        _md("Texte\n"),
        _md("# Deuxième H1 profond\n"),
    ]
    assert "H1-DEEP" in _kinds(_write_nb(cells))


def test_multi_h1_still_detected():
    cells = [_md("# H1 un\n"), _md("# H1 deux\n")]
    assert "MULTI-H1" in _kinds(_write_nb(cells))


def test_hint_as_heading_still_detected():
    """A bare `## Note` aside is still HINT-AS-HEADING."""
    cells = [_md("# Titre\n"), _md("## Note\n")]
    assert "HINT-AS-HEADING" in _kinds(_write_nb(cells))


def test_titled_step_not_hint():
    """`## Étape 3 : Titre` is a real section header, not a bare aside."""
    cells = [_md("# Titre\n"), _md("## Étape 3 : Installation\n")]
    assert "HINT-AS-HEADING" not in _kinds(_write_nb(cells))


def test_titled_step_no_colon_not_hint():
    """`### Step 1 Import configuration...` (no colon) is a real section header.

    Regression guard for c.754 / #3966 follow-up: the original TITLED_STEP_RE
    required a colon (`Step 1: Title`), which false-positived on `Step N
    <descriptive verb phrase>` (no colon) section headers — the same
    pedagogical pattern, just without punctuation. G.1 firsthand on
    GenAI/SemanticKernel/dotnet/notebooks/00-AI-settings.ipynb cells 1/3/5/7
    confirmed `### Step 1 Import configuration packages and classes` is a
    tutorial section header (prose body underneath), same as `### Step 4:
    Save Configuration to settings.json`.
    """
    cells = [_md("# Titre\n"), _md("### Step 1 Import configuration packages and classes\n")]
    assert "HINT-AS-HEADING" not in _kinds(_write_nb(cells))


def test_bare_step_aside_still_hint():
    """`## Étape 3` (bare number, no title) remains a bare aside, still flagged.

    Regression guard: extending TITLED_STEP_RE to also match the no-colon
    variant must not relax the bare-aside rule. A bare `## Étape 3` has no
    title after the number and stays HINT-AS-HEADING.
    """
    cells = [_md("# Titre\n"), _md("## Étape 3\n")]
    assert "HINT-AS-HEADING" in _kinds(_write_nb(cells))


def test_titled_step_no_colon_with_glued_colon_not_hint():
    """`### Step 1:Import...` (glued colon, no space) also matches — GFM-style."""
    cells = [_md("# Titre\n"), _md("### Step 1:Import configuration\n")]
    assert "HINT-AS-HEADING" not in _kinds(_write_nb(cells))


def test_titled_piste_not_hint():
    """`### Piste N : Titre (niveau)` is a real numbered exercise section.

    Regression guard for #16472 (2026-10-11): the four `### Piste 1..4 : ...`
    headings of GenAI/Texte/Texte-11-Quantization-Python.ipynb cell 46 open real exercise
    sections (numbered instructions, GPU-scope preamble) and were re-confirmed
    false positives 22 consecutive feeder wakes. Corpus-bounded: they are the
    only `Piste` headings in MyIA.AI.Notebooks/.
    """
    cells = [_md("# Titre\n"), _md("### Piste 1 : Quantification avec llmcompressor (intermediaire)\n")]
    assert "HINT-AS-HEADING" not in _kinds(_write_nb(cells))


def test_titled_piste_no_colon_not_hint():
    """`### Piste 2 Deploiement vLLM` (no colon) — same class as Step-no-colon."""
    cells = [_md("# Titre\n"), _md("### Piste 2 Deploiement vLLM\n")]
    assert "HINT-AS-HEADING" not in _kinds(_write_nb(cells))


def test_bare_piste_aside_still_hint():
    """`## Piste` (bare, no number, no title) remains a bare aside, still flagged.

    Regression guard: extending TITLED_STEP_RE to `piste` must not relax the
    bare-aside rule — only the numbered+titled form is a real section header.
    """
    cells = [_md("# Titre\n"), _md("## Piste\n")]
    assert "HINT-AS-HEADING" in _kinds(_write_nb(cells))


# ---------------------------------------------------------------------------
# CLI contract — an EMPTY scan is never reported as a CLEAN scan
#
# The scanner used to print `=== 0/0 notebooks flagged ===` and exit 0 whenever
# it had been handed nothing to look at: no argument at all, a mistyped path, a
# flag swallowed as a positional. That output reads as an all-clear while
# nothing was scanned. Same defect class as the vacuous `scanner reports 0`
# acceptance criterion of #3968 (see HINT_RE in the scanner).
# ---------------------------------------------------------------------------

def _run(argv: list[str]) -> int:
    """Run main(argv), returning its exit code (argparse errors -> SystemExit)."""
    try:
        return main(argv)
    except SystemExit as exc:  # argparse.error() / --help
        return exc.code


def test_no_argument_is_an_error_not_an_all_clear():
    assert _run([]) == 2


def test_mistyped_path_is_an_error_not_an_all_clear():
    """A path that designates nothing must fail, not scan zero notebooks."""
    assert _run(["MyIA.AI.Notebook"]) == 2  # missing final 's'


def test_directory_without_notebooks_is_an_error():
    with tempfile.TemporaryDirectory() as empty:
        assert _run([empty]) == 2


def test_clean_notebook_exits_zero():
    nb = _write_nb([_md("# Titre\n"), _md("Du texte ordinaire.\n")])
    assert _run([nb]) == 0


def test_findings_stay_non_fatal_by_default():
    """Census mode: the CI reads the summary line and must not be broken."""
    nb = _write_nb([_md("# Titre\n"), _md("### Indices\n")])
    assert _run([nb]) == 0


def test_fail_on_findings_exits_one():
    nb = _write_nb([_md("# Titre\n"), _md("### Indices\n")])
    assert _run([nb, "--fail-on-findings"]) == 1


def test_fail_on_findings_still_zero_when_clean():
    nb = _write_nb([_md("# Titre\n"), _md("Du texte ordinaire.\n")])
    assert _run([nb, "--fail-on-findings"]) == 0


def test_summary_is_the_last_stdout_line(capsys):
    """The CI census does `... | tail -1`: the summary must stay last."""
    nb = _write_nb([_md("# Titre\n"), _md("### Indices\n")])
    _run([nb])
    assert capsys.readouterr().out.rstrip().splitlines()[-1] == (
        "=== 1/1 notebooks flagged ===")


# ---------------------------------------------------------------------------
# #16633 — gitignore-aware walk (canonical notebook_walk, #8650)
# ---------------------------------------------------------------------------

def test_walk_skips_untracked_executed_artifacts(tmp_path):
    """Fondateur #16633 : le `+1 H1-DEEP` portait sur un `*_executed.ipynb`
    UNTRACKED dans un worktree de lane. Le rglob local le comptait ; le
    marche canonique (git ls-files) ne doit rendre que le notebook tracke.
    Defaut de l'EMETTEUR, pas du .gitignore (c.16633-1)."""
    import subprocess
    try:
        subprocess.run(["git", "--version"], capture_output=True, check=True)
    except (OSError, subprocess.CalledProcessError):
        pytest.skip("git indisponible")
    clean = {"cells": [_md("# Titre\n"), _md("Texte.\n")],
             "metadata": {}, "nbformat": 4, "nbformat_minor": 5}
    (tmp_path / "Serie-1-Source.ipynb").write_text(
        json.dumps(clean), encoding="utf-8")
    # Copie artefact de run : meme contenu, suffixe _executed, NON commitee.
    (tmp_path / "Serie-1-Source_executed.ipynb").write_text(
        json.dumps(clean), encoding="utf-8")
    for cmd in (
        ["git", "init", "-q"],
        ["git", "add", "Serie-1-Source.ipynb"],
        ["git", "-c", "user.email=t@t", "-c", "user.name=t", "commit", "-qm", "x"],
    ):
        subprocess.run(cmd, cwd=tmp_path, capture_output=True, check=True)
    found = [p.name for p in iter_notebooks([str(tmp_path)])]
    assert found == ["Serie-1-Source.ipynb"]


def test_walk_degrades_to_disk_scan_without_git(tmp_path):
    """Hors repo git (fixtures tmp, tarball) : degrace a l'ancien rglob --
    les deux fichiers sont vus, avec le warning stderr documente (#8650).
    Le comportement pre-#16633 est preserve hors repo, pas silencieusement
    change."""
    clean = {"cells": [_md("# Titre\n")], "metadata": {},
             "nbformat": 4, "nbformat_minor": 5}
    (tmp_path / "A.ipynb").write_text(json.dumps(clean), encoding="utf-8")
    (tmp_path / "B_executed.ipynb").write_text(json.dumps(clean), encoding="utf-8")
    found = sorted(p.name for p in iter_notebooks([str(tmp_path)]))
    assert found == ["A.ipynb", "B_executed.ipynb"]
