"""Tests de scripts/coordination/parity_queue.py (sans reseau ni lecture de carnet)."""
from __future__ import annotations

import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "coordination"))

import parity_queue as pq  # noqa: E402

FILES = [
    "MyIA.AI.Notebooks/Search/Part1/Search-01-A-Python.ipynb",
    "MyIA.AI.Notebooks/Search/Part1/Search-01-A-CSharp.ipynb",
    "MyIA.AI.Notebooks/Search/Part1/Search-02-B-Python.ipynb",
    "MyIA.AI.Notebooks/Physique/Chaines/Chaines-16-C-Python.ipynb",
    "MyIA.AI.Notebooks/GenAI/Audio/Audio-01-D-Python.ipynb",
    "MyIA.AI.Notebooks/Sudoku/Sudoku-21-E-Python.ipynb",
    "MyIA.AI.Notebooks/Sudoku/Sudoku-21-E-Rust.ipynb",
]


def test_twin_path_and_stem():
    p = "MyIA.AI.Notebooks/Search/Part1/Search-02-B-Python.ipynb"
    assert pq.twin_path(p, "csharp").endswith("Search-02-B-CSharp.ipynb")
    assert pq.twin_path(p, "rust").endswith("Search-02-B-Rust.ipynb")
    assert pq.stem_of(p) == "Search-02-B"


def test_missing_twins_per_target():
    cs = pq.missing_twins(FILES, "csharp")
    assert "MyIA.AI.Notebooks/Search/Part1/Search-01-A-Python.ipynb" not in cs
    assert "MyIA.AI.Notebooks/Sudoku/Sudoku-21-E-Python.ipynb" in cs
    rust = pq.missing_twins(FILES, "rust")
    assert "MyIA.AI.Notebooks/Sudoku/Sudoku-21-E-Python.ipynb" not in rust


def test_family_match_dir_component_and_prefix():
    assert pq.family_match("Physique/Chaines/Chaines-16-C-Python.ipynb", ["Chaines"])
    assert pq.family_match("InformationCalcul/Compression/x-Python.ipynb",
                           ["InformationCalcul/Compression"])
    # un jeton ne vise pas un fragment de nom de fichier
    assert not pq.family_match("Search/Part1/Sudoku-like-Python.ipynb", ["Sudoku"])
    assert not pq.family_match("Search/Part1/x-Python.ipynb", [])


def test_parity_issues_reads_title_and_language():
    issues = [{"number": 29175, "title": "Parité C# : Sudoku-21-E"},
              {"number": 29914, "title": "Parite C# : Search-03f -- un stub"},
              {"number": 27000, "title": "Parité Rust : Search-02-B"},
              {"number": 1, "title": "[EPIC] Marathon de parité II"}]
    cs = pq.parity_issues(issues, "csharp")
    assert cs == {"Sudoku-21-E": 29175, "Search-03f": 29914}
    assert pq.parity_issues(issues, "rust") == {"Search-02-B": 27000}


def test_prs_naming_needs_the_whole_name():
    prs = [{"number": 1, "title": "Add(notebooks,#1): Search-02-B-CSharp -- portage"},
           {"number": 2, "title": "Fix: Search-02-Bis"}]
    assert pq.prs_naming("Search-02-B", prs) == [1]


def test_build_queue_status_order_and_exclusions():
    issues = [{"number": 29175, "title": "Parité C# : Sudoku-21-E"}]
    prs = [{"number": 9, "title": "Add: Chaines-16-C-CSharp portage"}]
    cells = {"MyIA.AI.Notebooks/Search/Part1/Search-02-B-Python.ipynb": 12,
             "MyIA.AI.Notebooks/Physique/Chaines/Chaines-16-C-Python.ipynb": 3,
             "MyIA.AI.Notebooks/Sudoku/Sudoku-21-E-Python.ipynb": 5}
    rows = pq.build_queue(FILES, "csharp", ["Sudoku", "Search", "Chaines"], ["GenAI"],
                          issues, prs, lambda f: cells[f])
    assert [r["stem"] for r in rows] == ["Sudoku-21-E", "Search-02-B", "Chaines-16-C"]
    by = {r["stem"]: r for r in rows}
    assert by["Sudoku-21-E"]["statut"] == "ISSUE" and by["Sudoku-21-E"]["issue"] == 29175
    assert by["Search-02-B"]["statut"] == "LIBRE"
    assert by["Chaines-16-C"]["statut"] == "PR" and by["Chaines-16-C"]["prs"] == [9]
    assert all("GenAI" not in r["source"] for r in rows)


def test_exclusion_reads_dirs_and_name_segments():
    assert pq.excluded("GenAI/Audio/Audio-01-D-Python.ipynb", ["GenAI"])
    assert pq.excluded("Search/Part1/Search-09d-BeckFiala-Lean-Python.ipynb", ["Lean"])
    assert not pq.excluded("Search/Part1/Search-09d-Leaner-Python.ipynb", ["Lean"])


def test_delivered_issues_names_open_issues_whose_twin_exists():
    issues = [{"number": 29175, "title": "Parité C# : Sudoku-21-E"},
              {"number": 29114, "title": "Parité C# : Chaines-16-C"}]
    files = FILES + ["MyIA.AI.Notebooks/Sudoku/Sudoku-21-E-CSharp.ipynb"]
    dead = pq.delivered_issues(files, "csharp", issues)
    assert [d["issue"] for d in dead] == [29175]


def test_build_queue_without_families_orders_small_first():
    rows = pq.build_queue(FILES, "csharp", [], ["GenAI"], [], [],
                          lambda f: 3 if "Chaines" in f else 7)
    assert rows[0]["stem"] == "Chaines-16-C"
