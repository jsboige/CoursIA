from __future__ import annotations

import importlib.util
import json
import subprocess
import sys
from pathlib import Path

import pytest

HERE = Path(__file__).resolve()
TOOLS = HERE.parents[1]
if str(TOOLS) not in sys.path:
    sys.path.insert(0, str(TOOLS))

import readme_project_scope as scope  # noqa: E402


def _load(name: str, filename: str):
    spec = importlib.util.spec_from_file_location(name, TOOLS / filename)
    module = importlib.util.module_from_spec(spec)
    assert spec.loader
    spec.loader.exec_module(module)
    return module


check = _load("readme_project_form", "check_readme_project_form.py")
series_check = _load("readme_series_form_for_project_scope", "check_readme_series_form.py")

PROJECTS = "MyIA.AI.Notebooks/QuantConnect/projects"
EXAMPLES = "MyIA.AI.Notebooks/QuantConnect/partner-course-quant-trading/examples"

FR_FULL = """# Projet de test

## Description

Stratégie momentum sur actions.

## Comment exécuter

Ouvrir le carnet.

## Fichiers

- [quantbook.ipynb](quantbook.ipynb)
- [research.ipynb](research.ipynb)

## Références

Documentation QuantConnect.

## Mesures

Résultats de backtest commentés.
"""

EN_FULL = """# Test project

## Overview

Momentum strategy on equities.

## How to Run

Open the notebook.

## Files

- [quantbook.ipynb](quantbook.ipynb)
- [research.ipynb](research.ipynb)

## References

QuantConnect documentation.

## Backtest Metrics

Annotated backtest results.
"""

INCOMPLETE_README = """# Projet incomplet

## Description

Rien d'autre.
"""

SERIES_README = """# Série de test

## Comment lire ce README

Lire le parcours.

| # | Notebook | Ce qu'on y apprend |
|---|---|---|
| 01 | [A](a.ipynb) | Apprendre |

## Approfondissements

Rien de plus.
"""


@pytest.mark.parametrize(
    "path",
    [
        f"{PROJECTS}/AllWeather/README.md",
        f"{PROJECTS}/Portfolio-IBKR-Coinbase-Hybrid/paper_harness/README.md",
        f"{EXAMPLES}/Sector-Momentum/README.md",
        f"{EXAMPLES}/Sector-Momentum/sous-dossier/README.md",
        f"./{PROJECTS}/AllWeather/README.md",
    ],
)
def test_predicate_readme_true(path):
    assert scope.is_project_readme(path) is True


@pytest.mark.parametrize(
    "path",
    [
        f"{PROJECTS}/README.md",  # l'index des projets n'est pas un README de projet
        f"{EXAMPLES}/README.md",  # la racine des exemples n'en est pas un non plus
        # Chemins synthétiques : un littéral pointant un fichier réel du dépôt
        # est compté par le census des lectures hors filtre (#31204, volet b).
        "MyIA.AI.Notebooks/QuantConnect/Python-synthetique/README.md",
        f"{PROJECTS}/AllWeather/README.en.md",
        "MyIA.AI.Notebooks/GameTheory-synthetique/README.md",
        f"{PROJECTS}/AllWeather",
        PROJECTS,
    ],
)
def test_predicate_readme_false(path):
    assert scope.is_project_readme(path) is False


@pytest.mark.parametrize(
    "folder",
    [
        f"{PROJECTS}/AllWeather",
        f"{PROJECTS}/Portfolio-IBKR-Coinbase-Hybrid/paper_harness",
        f"{EXAMPLES}/Sector-Momentum",
    ],
)
def test_predicate_folder_true(folder):
    assert scope.is_project_folder(folder) is True


@pytest.mark.parametrize(
    "folder",
    [
        PROJECTS,
        EXAMPLES,
        "MyIA.AI.Notebooks/QuantConnect/Python",
        "MyIA.AI.Notebooks/GameTheory",
    ],
)
def test_predicate_folder_false(folder):
    assert scope.is_project_folder(folder) is False


def test_conforming_french_readme():
    item = check.inspect_text("p/README.md", FR_FULL, ["quantbook.ipynb", "research.ipynb"])
    assert item == {"path": "p/README.md", "conforming": True, "missing": [], "uncovered": []}


def test_conforming_english_readme():
    item = check.inspect_text("p/README.md", EN_FULL, ["quantbook.ipynb", "research.ipynb"])
    assert item == {"path": "p/README.md", "conforming": True, "missing": [], "uncovered": []}


def test_at_least_three_markers_of_five():
    trois = "# Projet\n\n## Description\n\n## Fichiers\n\n## Références\n"
    item = check.inspect_text("p/README.md", trois)
    assert item["conforming"] is True
    assert item["missing"] == ["execution", "mesures"]
    deux = "# Projet\n\n## Description\n\n## Fichiers\n"
    item = check.inspect_text("p/README.md", deux)
    assert item["conforming"] is False
    assert item["missing"] == ["execution", "sources", "mesures"]


ACCEPTED_HEADINGS = {
    "description": ["Description", "Présentation", "Objectif", "Objectifs", "Overview",
                    "Vue d'ensemble", "Résumé"],
    "execution": ["Comment exécuter", "How to Run", "Exécution", "Lancer", "Utilisation",
                  "Getting Started"],
    "inventaire": ["Fichiers", "Files", "Contenu", "Structure", "Arborescence"],
    "sources": ["Références", "References", "Sources", "Liens"],
    "mesures": ["Métriques de backtest", "Backtest Metrics", "Performance", "Résultats",
                "Mesure", "Mesures"],
}


@pytest.mark.parametrize(
    "marker,heading",
    [(marker, heading) for marker, headings in ACCEPTED_HEADINGS.items() for heading in headings],
)
def test_marker_motifs_fr_and_en(marker, heading):
    item = check.inspect_text("p/README.md", f"# Projet\n\n## {heading}\n")
    assert marker not in item["missing"]


@pytest.mark.parametrize(
    "heading,marker",
    [
        ("DESCRIPTION", "description"),
        ("how to run", "execution"),
        ("FILES", "inventaire"),
        ("RÉFÉRENCES", "sources"),
        ("PERFORMANCE", "mesures"),
    ],
)
def test_marker_case_insensitive(heading, marker):
    item = check.inspect_text("p/README.md", f"## {heading}\n")
    assert marker not in item["missing"]


def test_markers_require_headings():
    item = check.inspect_text(
        "p/README.md",
        "Une description en prose qui cite les fichiers, les références et les mesures.\n")
    assert item["missing"] == ["description", "execution", "inventaire", "sources", "mesures"]


def test_coverage_requires_each_direct_notebook():
    item = check.inspect_text("p/README.md", FR_FULL,
                              ["quantbook.ipynb", "research.ipynb", "extra.ipynb"])
    assert item["uncovered"] == ["extra.ipynb"]
    assert item["conforming"] is False


def test_coverage_accepts_filename_or_relative_link():
    text = ("# Projet\n\n## Description\n\n## Comment exécuter\n\n## Fichiers\n\n"
            "- recherche : `quantbook.ipynb`\n- [research](./research.ipynb)\n")
    item = check.inspect_text("p/README.md", text, ["quantbook.ipynb", "research.ipynb"])
    assert item["uncovered"] == []
    assert item["conforming"] is True


def test_research_en_does_not_cover_research():
    text = FR_FULL.replace("research.ipynb", "research_en.ipynb")
    item = check.inspect_text("p/README.md", text, ["quantbook.ipynb", "research.ipynb"])
    assert item["uncovered"] == ["research.ipynb"]


def _git(path: Path, *args: str) -> None:
    subprocess.run(["git", *args], cwd=path, check=True, capture_output=True)


def _repo(tmp_path: Path) -> Path:
    repo = tmp_path / "repo"
    (repo / PROJECTS).mkdir(parents=True)
    _git(repo, "init", "-q")
    _git(repo, "config", "user.email", "test@example.com")
    _git(repo, "config", "user.name", "Test")
    return repo


def _commit_base(repo: Path) -> str:
    _git(repo, "add", ".")
    _git(repo, "commit", "-qm", "base")
    return subprocess.run(["git", "rev-parse", "HEAD"], cwd=repo, check=True, text=True,
                          encoding="utf-8", errors="replace", capture_output=True).stdout.strip()


def _project(repo: Path, name: str, notebooks=("quantbook.ipynb", "research.ipynb"),
             readme: str = FR_FULL, prefix: str = PROJECTS) -> Path:
    folder = repo / prefix / name
    folder.mkdir(parents=True, exist_ok=True)
    for notebook in notebooks:
        (folder / notebook).write_text("{}")
    (folder / "README.md").write_text(readme)
    return folder


def _point(monkeypatch, repo: Path) -> None:
    monkeypatch.setattr(check, "ROOT", repo)


def test_delta_ignores_preexisting_backlog_and_partial_improvement(tmp_path, monkeypatch):
    repo = _repo(tmp_path)
    folder = _project(repo, "AllWeather", readme=INCOMPLETE_README)
    base = _commit_base(repo)
    _point(monkeypatch, repo)
    # Aucun README modifié : le backlog historique reste inerte.
    assert check._delta(base, None) == []
    (folder / "README.md").write_text(INCOMPLETE_README + "\nNote ajoutée.\n")
    assert check._delta(base, None) == []
    # Amélioration partielle : un marqueur et les carnets cités, mais toujours
    # sous le seuil de trois marqueurs — aucun écart nouveau.
    (folder / "README.md").write_text(
        INCOMPLETE_README + "\n## Fichiers\n\n"
        "- [quantbook.ipynb](quantbook.ipynb)\n- [research.ipynb](research.ipynb)\n")
    assert check._delta(base, None) == []


def test_delta_marks_introduced_gap_red(tmp_path, monkeypatch, capsys):
    repo = _repo(tmp_path)
    folder = _project(repo, "AllWeather")
    base = _commit_base(repo)
    _point(monkeypatch, repo)
    (folder / "README.md").write_text(
        "# Projet\n\n## Description\n\n## Comment exécuter\n\n## Références\n\n## Mesures\n")
    path = f"{PROJECTS}/AllWeather/README.md"
    findings = check._delta(base, None)
    assert len(findings) == 1
    finding = findings[0]
    assert finding["path"] == path
    assert finding["introduced"] == ["inventaire", "quantbook.ipynb", "research.ipynb"]
    assert check.main(["--base-ref", base, "--json"]) == 1
    data = json.loads(capsys.readouterr().out)
    assert [x["path"] for x in data["delta"]] == [path]
    assert data["delta"][0]["introduced"] == finding["introduced"]


def test_delta_marks_new_uncited_notebook_red(tmp_path, monkeypatch):
    repo = _repo(tmp_path)
    folder = _project(repo, "AllWeather")
    base = _commit_base(repo)
    _point(monkeypatch, repo)
    (folder / "extra.ipynb").write_text("{}")
    _git(repo, "add", ".")
    findings = check._delta(base, None)
    assert [f["introduced"] for f in findings] == [["extra.ipynb"]]


def test_delta_respects_paths_scope(tmp_path, monkeypatch):
    repo = _repo(tmp_path)
    _project(repo, "Included")
    excluded = _project(repo, "Excluded")
    base = _commit_base(repo)
    _point(monkeypatch, repo)
    (excluded / "README.md").write_text(INCOMPLETE_README)
    assert check._delta(base, None, [f"{PROJECTS}/Included"]) == []
    assert check._delta(base, None, [f"{PROJECTS}/Excluded"])


def test_census_reports_project_readmes_and_ignores_index(tmp_path, monkeypatch, capsys):
    repo = _repo(tmp_path)
    _project(repo, "AllWeather")
    _project(repo, "Broken", readme=INCOMPLETE_README)
    _project(repo, "Portfolio/paper_harness", notebooks=(), readme=FR_FULL)
    _project(repo, "Sector-Momentum", prefix=EXAMPLES)
    (repo / PROJECTS / "README.md").write_text("# Index des projets\n")
    series = repo / "MyIA.AI.Notebooks" / "Series"
    series.mkdir(parents=True)
    (series / "a.ipynb").write_text("{}")
    (series / "b.ipynb").write_text("{}")
    (series / "README.md").write_text("# Série\n")
    base = _commit_base(repo)
    _point(monkeypatch, repo)

    expected = {
        f"{PROJECTS}/AllWeather/README.md",
        f"{PROJECTS}/Broken/README.md",
        f"{PROJECTS}/Portfolio/paper_harness/README.md",
        f"{EXAMPLES}/Sector-Momentum/README.md",
    }
    assert check.main(["--base-ref", base, "--head-ref", base, "--json"]) == 0
    data = json.loads(capsys.readouterr().out)
    assert {x["path"] for x in data["results"]} == expected
    assert data["delta"] == []
    by_path = {x["path"]: x for x in data["results"]}
    assert by_path[f"{PROJECTS}/AllWeather/README.md"]["conforming"] is True
    assert by_path[f"{PROJECTS}/Broken/README.md"]["conforming"] is False
    assert by_path[f"{PROJECTS}/Broken/README.md"]["uncovered"] == ["quantbook.ipynb", "research.ipynb"]

    # Le recensement du worktree rend les mêmes clés, index et série exclus.
    assert check.main(["--base-ref", base, "--json"]) == 0
    data = json.loads(capsys.readouterr().out)
    assert {x["path"] for x in data["results"]} == expected
    assert check._project_readmes_at(None, worktree=True).keys() == check._project_readmes_at(base).keys()


def test_p2_only_requires_direct_notebooks(tmp_path, monkeypatch):
    repo = _repo(tmp_path)
    folder = _project(repo, "AllWeather")
    (folder / "sub").mkdir()
    (folder / "sub" / "extra.ipynb").write_text("{}")
    base = _commit_base(repo)
    _point(monkeypatch, repo)
    item = check._project_readmes_at(base)[f"{PROJECTS}/AllWeather/README.md"]
    assert item["conforming"] is True
    assert item["uncovered"] == []


def test_paths_mode_skips_index_and_out_of_scope(tmp_path, monkeypatch, capsys):
    repo = _repo(tmp_path)
    _project(repo, "AllWeather")
    (repo / PROJECTS / "README.md").write_text("# Index des projets\n")
    base = _commit_base(repo)
    _point(monkeypatch, repo)

    assert check.main(["--base-ref", base, "--paths", PROJECTS, "--json"]) == 0
    data = json.loads(capsys.readouterr().out)
    assert [x["path"] for x in data["results"]] == [f"{PROJECTS}/AllWeather/README.md"]
    assert check.main(["--base-ref", base, "--paths", f"{PROJECTS}/README.md", "--json"]) == 0
    data = json.loads(capsys.readouterr().out)
    assert data["results"] == []


def test_series_checker_excludes_project_folders(tmp_path, monkeypatch, capsys):
    repo = _repo(tmp_path)
    _project(repo, "AllWeather", readme="# Projet\n")
    series = repo / "MyIA.AI.Notebooks" / "Series"
    series.mkdir(parents=True)
    (series / "a.ipynb").write_text("{}")
    (series / "b.ipynb").write_text("{}")
    (series / "README.md").write_text(SERIES_README)
    base = _commit_base(repo)
    monkeypatch.setattr(series_check, "ROOT", repo)
    monkeypatch.setattr(series_check, "NOTEBOOKS", repo / "MyIA.AI.Notebooks")

    assert set(series_check._series_at(None, worktree=True)) == {"MyIA.AI.Notebooks/Series/README.md"}
    assert set(series_check._series_at(base)) == {"MyIA.AI.Notebooks/Series/README.md"}

    (repo / PROJECTS / "AllWeather" / "README.md").write_text("# Projet modifié\n")
    assert series_check._delta(base, None) == []

    for args in (
        ["--base-ref", base, "--paths", PROJECTS, "--json"],
        ["--base-ref", base, "--head-ref", base, "--paths", f"{PROJECTS}/AllWeather/README.md", "--json"],
    ):
        assert series_check.main(args) == 0
        data = json.loads(capsys.readouterr().out)
        assert data["results"] == []
        assert data["delta"] == []
