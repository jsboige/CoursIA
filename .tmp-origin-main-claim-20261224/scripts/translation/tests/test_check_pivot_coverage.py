"""Couverture de pivots déclarés sur de vrais arbres Git (#30933)."""

import csv
import json
import subprocess
import sys
from pathlib import Path

import pytest


TRANSLATION = Path(__file__).resolve().parents[1]
CHECK = TRANSLATION / "check_pivot_coverage.py"
REMAP = TRANSLATION / "remap_renamed_notebooks.py"


def git(repo, *args):
    return subprocess.check_output(["git", "-c", "core.quotePath=false", *args], cwd=repo)


@pytest.fixture
def repo(tmp_path):
    git(tmp_path, "init", "-q")
    git(tmp_path, "config", "user.email", "test@example.org")
    git(tmp_path, "config", "user.name", "Test")
    return tmp_path


def add_notebook(repo, path):
    notebook = repo / path
    notebook.parent.mkdir(parents=True, exist_ok=True)
    notebook.write_text(json.dumps({"cells": [
        {"cell_type": "markdown", "id": "cell-1", "source": ["texte"], "metadata": {}}
    ], "metadata": {}, "nbformat": 4, "nbformat_minor": 5}), encoding="utf-8")


def add_pivot(repo, path, references):
    pivot = repo / path
    pivot.parent.mkdir(parents=True, exist_ok=True)
    with pivot.open("w", encoding="utf-8", newline="") as output:
        writer = csv.writer(output, lineterminator="\n")
        writer.writerow(["notebook", "cell_id", "cell_type", "src_lang", "src_hash"])
        for nb in references:
            writer.writerow([nb, "cell-1", "markdown", "fr", "h1"])


def cli(repo, *args):
    return subprocess.run([sys.executable, str(CHECK), "--repo", str(repo), *args],
                          cwd=repo, capture_output=True, text=True, encoding="utf-8")


def test_coverage_counts_pivots_not_rows(repo):
    shared = "cours/Étude à deux.ipynb"
    missing = "cours/B.ipynb"
    outside = "cours-archive/A.ipynb"
    for nb in [shared, missing, outside]:
        add_notebook(repo, nb)
    first, second = "a/partie.csv", "b/partie.csv"
    for pivot, refs in [(first, [shared, shared]), (second, [shared]),
                        ("ancien.csv", ["perdu.ipynb"]), ("vide.csv", []),
                        ("externe.csv", [outside, "supprimé.ipynb"])]:
        add_pivot(repo, pivot, refs)
    git(repo, "add", ".")
    git(repo, "commit", "-qm", "Périmètre")
    # Un checkout sparse n'enlève pas les carnets du périmètre HEAD.
    (repo / shared).unlink()
    (repo / outside).unlink()
    args = ("--series", "cours", "--series", "cours/.", "--pivot", first,
            "--pivot", second, "--pivot", first, "--pivot", "ancien.csv",
            "--pivot", "vide.csv", "--pivot", "externe.csv")
    before = git(repo, "status", "--porcelain=v1", "-z")
    result = cli(repo, *args, "--json")
    assert result.returncode == 1, result.stderr
    data = json.loads(result.stdout)
    assert data["notebooks"] == {shared: [first, second], missing: []}
    assert data["missing"] == [missing] and data["multiple"] == [shared]
    assert data["entirely_stale"] == ["ancien.csv"] and data["empty"] == ["vide.csv"]
    assert data["pivots"]["externe.csv"] == {
        "referenced": 2, "in_scope": 0, "outside_scope": 1, "stale": ["supprimé.ipynb"]}
    assert data["pivots"][first]["referenced"] == 1
    assert "Pivot entièrement périmé : ancien.csv" in cli(repo, *args).stdout
    assert git(repo, "status", "--porcelain=v1", "-z") == before


def test_coverage_before_and_after_official_repair(repo):
    old, new = "cours/old.ipynb", "cours/new.ipynb"
    pivot = "translations/demo/demo.csv"
    add_notebook(repo, old)
    add_pivot(repo, pivot, [old])
    git(repo, "add", ".")
    git(repo, "commit", "-qm", "Avant le déplacement")
    git(repo, "mv", old, new)
    git(repo, "commit", "-qm", "Déplacement du carnet")
    args = ("--series", "cours", "--pivot", pivot, "--json")
    before = cli(repo, *args)
    assert before.returncode == 1
    assert json.loads(before.stdout)["entirely_stale"] == [pivot]
    assert json.loads(before.stdout)["missing"] == [new]
    subprocess.run([sys.executable, str(REMAP), "--repo", str(repo), "--repair-main",
                    "--apply"], check=True, capture_output=True)
    after = cli(repo, *args)
    assert after.returncode == 0, after.stderr
    assert json.loads(after.stdout)["notebooks"] == {new: [pivot]}
    assert json.loads(after.stdout)["entirely_stale"] == []


@pytest.mark.parametrize("content", [
    b"", b"notebook,notebook\nabc,xyz\n", b"cell_id\nx\n",
    b'notebook,cell_id\n"unterminated\n', b"notebook,cell_id\n,42\n",
    b"notebook,cell_id\nempty-row.ipynb\n", b"notebook\n\xff\n",
])
def test_invalid_csv_does_not_produce_a_coverage_verdict(repo, content):
    add_notebook(repo, "nb/a.ipynb")
    git(repo, "add", ".")
    git(repo, "commit", "-qm", "Carnet")
    (repo / "pivot.csv").write_bytes(content)
    result = cli(repo, "--series", "nb", "--pivot", "pivot.csv", "--json")
    assert result.returncode == 2
    assert "pivot.csv" in result.stderr and not result.stdout


def test_declarations_and_inputs_are_required(repo):
    add_notebook(repo, "nb/a.ipynb")
    add_pivot(repo, "pivot.csv", ["nb/a.ipynb"])
    git(repo, "add", ".")
    git(repo, "commit", "-qm", "Carnet")
    for args in [("--series", "nb"), ("--pivot", "pivot.csv"),
                 ("--series", "absent", "--pivot", "pivot.csv"),
                 ("--series", "nb", "--pivot", "absent.csv"),
                 ("--series", "../nb", "--pivot", "pivot.csv")]:
        result = cli(repo, *args, "--json")
        assert result.returncode == 2 and result.stderr and not result.stdout


def test_report_can_cover_two_declared_series_and_a_bom(repo):
    for nb in ("à/a.ipynb", "b/b.ipynb", "c/c.ipynb"):
        add_notebook(repo, nb)
    (repo / "pivot.csv").write_text(
        'cell_id,notebook,texte\n1,à/a.ipynb,"ligne 1\nligne 2"\n2,b/b.ipynb,texte\n',
        encoding="utf-8-sig")
    git(repo, "add", ".")
    git(repo, "commit", "-qm", "Séries")
    result = cli(repo, "--series", "à", "--series", "b", "--pivot", "pivot.csv", "--json")
    assert result.returncode == 0, result.stderr
    assert json.loads(result.stdout)["notebooks"] == {
        "à/a.ipynb": ["pivot.csv"], "b/b.ipynb": ["pivot.csv"]}


def test_long_translated_cell_counts_once(repo):
    add_notebook(repo, "nb/a.ipynb")
    with (repo / "pivot.csv").open("w", encoding="utf-8", newline="") as stream:
        writer = csv.writer(stream)
        writer.writerow(["notebook", "text_fr"])
        writer.writerow(["nb/a.ipynb", "x" * 150_000])
    git(repo, "add", ".")
    git(repo, "commit", "-qm", "Cellule longue")
    result = cli(repo, "--series", "nb", "--pivot", "pivot.csv", "--json")
    assert result.returncode == 0, result.stderr
    assert json.loads(result.stdout)["notebooks"] == {"nb/a.ipynb": ["pivot.csv"]}


def test_subdirectory_cannot_supply_a_namesake_pivot_for_the_root(repo):
    add_notebook(repo, "nb/a.ipynb")
    add_pivot(repo, "pivot.csv", ["ancien.ipynb"])
    add_pivot(repo, "autre/pivot.csv", ["nb/a.ipynb"])
    git(repo, "add", ".")
    git(repo, "commit", "-qm", "Pivots homonymes")
    args = ("--series", "nb", "--pivot", "pivot.csv", "--json")
    root_result = cli(repo, *args)
    assert root_result.returncode == 1
    assert json.loads(root_result.stdout)["entirely_stale"] == ["pivot.csv"]
    nested_result = cli(repo / "autre", *args)
    assert nested_result.returncode == 2
    assert "racine du dépôt" in nested_result.stderr and not nested_result.stdout


HEADER = """Périmètre mesuré : `nb`

| Pivot | Série | Carnets de la série | Carnets du pivot | Références périmées |
|---|---|---|---|---|
"""
OVERLAPS = """
| Pivot A | Pivot B | Carnets communs | Cellules communes |
|---|---|---|---|
"""
ROWS = ["| `a.csv` | `nb/s` | 2 | 2 | 1 |",
        "| `b.csv` | `nb/s` | 2 | 1 | 0 |",
        "| `(aucun)` | `nb/z` | 1 | 1 | 0 |"]
SHARED = "| `a.csv` | `b.csv` | 1 | 1 |"


def declare(repo, rows=ROWS, shared=(SHARED,)):
    text = HEADER + "\n".join(rows) + "\n" + OVERLAPS + "\n".join(shared) + "\n"
    (repo / "translations/PERIMETER.md").write_text(text, encoding="utf-8")


@pytest.fixture
def declared(repo):
    for nb in ("nb/s/1.ipynb", "nb/s/2.ipynb", "nb/z/3.ipynb"):
        add_notebook(repo, nb)
    add_pivot(repo, "translations/a.csv", ["nb/s/1.ipynb", "nb/s/2.ipynb", "nb/s/parti.ipynb"])
    add_pivot(repo, "translations/b.csv", ["nb/s/1.ipynb"])
    add_pivot(repo, "translations/ailleurs.csv", ["autre/x.ipynb"])
    git(repo, "add", ".")
    git(repo, "commit", "-qm", "Carnets")
    declare(repo)
    return repo


def test_matching_declaration_accepts_declared_overlap_and_gaps(declared):
    result = cli(declared, "--json")
    assert result.returncode == 0, result.stdout + result.stderr
    data = json.loads(result.stdout)
    assert data["divergences"] == []
    assert data["multiple"] == ["nb/s/1.ipynb"] and data["missing"] == ["nb/z/3.ipynb"]


@pytest.mark.parametrize("rows, shared, expected", [
    ([ROWS[0].replace("| 2 | 2 |", "| 3 | 2 |"), *ROWS[1:]], [SHARED], "3 carnet(s) déclaré(s)"),
    ([ROWS[0].replace("| 2 | 1 |", "| 1 | 1 |"), *ROWS[1:]], [SHARED], "a.csv : 1 carnet(s)"),
    ([ROWS[0].replace("| 1 |", "| 0 |"), *ROWS[1:]], [SHARED], "périmée(s) déclarée(s)"),
    (ROWS[:2], [SHARED], "carnet hors des séries déclarées"),
    ([ROWS[0], ROWS[2]], [], "pivot non déclaré : b.csv"),
    (ROWS, [], "non déclaré, mesuré 1 carnet(s) / 1 cellule(s)"),
    (ROWS, [SHARED.replace("| 1 | 1 |", "| 1 | 9 |")], "déclaré 1/9"),
])
def test_diverging_declaration_fails(declared, rows, shared, expected):
    declare(declared, rows, shared)
    result = cli(declared)
    assert result.returncode == 1, result.stdout + result.stderr
    assert expected in result.stdout


@pytest.mark.parametrize("content", [None, "# Périmètre\n", HEADER + OVERLAPS])
def test_absent_declaration_fails(declared, content):
    path = declared / "translations/PERIMETER.md"
    if content is None:
        path.unlink()
    else:
        path.write_text(content, encoding="utf-8")
    result = cli(declared, "--json")
    assert result.returncode == 2 and result.stderr and not result.stdout


def test_repository_declaration_leaves_the_language_matrix_alone():
    sys.path.insert(0, str(TRANSLATION))
    from check_perimeter import parse_perimeter
    from check_pivot_coverage import parse_declaration
    path = TRANSLATION.parents[1] / "translations/PERIMETER.md"
    root, affectations, _ = parse_declaration(path)
    assert root == "MyIA.AI.Notebooks/Search" and affectations
    assert all(key.startswith("translations/") for key in parse_perimeter(path))
    assert not any("search" in key for key in parse_perimeter(path))
