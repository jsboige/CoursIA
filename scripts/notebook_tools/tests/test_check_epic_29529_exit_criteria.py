"""Tests de check_epic_29529_exit_criteria.py (fille #33466)."""

from __future__ import annotations

import json
import shutil
import subprocess
import sys
from pathlib import Path

import pytest

SCRIPT = (
    Path(__file__).resolve().parents[1] / "check_epic_29529_exit_criteria.py"
)
sys.path.insert(0, str(SCRIPT.parent))

import check_epic_29529_exit_criteria as organ  # noqa: E402


def _make_notebook(directory: Path, name: str = "X-01-Python.ipynb") -> Path:
    directory.mkdir(parents=True, exist_ok=True)
    target = directory / name
    target.write_text("{}", encoding="utf-8")
    return target


def _make_tree(root: Path) -> Path:
    base = root / "MyIA.AI.Notebooks"
    for subserie in ("Mathematiques", "Physique", "Biologie", "InformationCalcul"):
        _make_notebook(base / "SciencesCalcul" / subserie)
        (base / "SciencesCalcul" / subserie / "README.md").write_text(
            "# Plan de la serie\n", encoding="utf-8"
        )
    _make_notebook(base / "SymbolicAI" / "Lean")
    (base / "SymbolicAI" / "Lean" / "README.md").write_text(
        "# Plan Lean\n", encoding="utf-8"
    )
    return base


def test_critere_2_satisfait_quatre_sous_series(tmp_path: Path) -> None:
    _make_tree(tmp_path)
    critere = organ._measure_criterion_2(tmp_path)
    assert critere["statut"] == "SATISFAIT"
    assert set(critere["sous_series"]) == set(organ.FOUR_SUBSERIES)


def test_critere_2_rompu_sous_serie_manquante(tmp_path: Path) -> None:
    _make_tree(tmp_path)
    shutil.rmtree(tmp_path / "MyIA.AI.Notebooks" / "SciencesCalcul" / "Biologie")
    critere = organ._measure_criterion_2(tmp_path)
    assert critere["statut"] == "NON_SATISFAIT"
    assert "Biologie" in critere["mesure"]


def test_critere_3_sans_plan_signale(tmp_path: Path) -> None:
    _make_tree(tmp_path)
    _make_notebook(tmp_path / "MyIA.AI.Notebooks" / "Mini" / "Petite")
    critere = organ._measure_criterion_3(tmp_path)
    assert critere["statut"] == "NON_SATISFAIT"
    assert any("Petite" in item["repertoire"] for item in critere["sans_plan"])


def test_critere_3_plan_par_readme_reprise(tmp_path: Path) -> None:
    _make_tree(tmp_path)
    petite = tmp_path / "MyIA.AI.Notebooks" / "Mini" / "Petite"
    _make_notebook(petite)
    (petite / "README.md").write_text("Reprise prevue le 2027-01-09.\n", encoding="utf-8")
    critere = organ._measure_criterion_3(tmp_path)
    assert critere["sans_plan_total"] == 0


def test_critere_1_non_mesurable_meme_avec_readme(tmp_path: Path) -> None:
    _make_tree(tmp_path)
    critere = organ._measure_criterion_1(tmp_path)
    assert critere["statut"] == "NON_MESURABLE"
    assert critere["series"][0]["readme"] is True


def test_main_exit_1_sur_arbre_rompu(tmp_path: Path) -> None:
    _make_tree(tmp_path)
    _make_notebook(tmp_path / "MyIA.AI.Notebooks" / "Mini" / "Petite")
    assert organ.main(["--root", str(tmp_path)]) == 1


def test_main_exit_2_hors_depot(tmp_path: Path) -> None:
    assert organ.main(["--root", str(tmp_path)]) == 2


def test_json_parseable(tmp_path: Path) -> None:
    _make_tree(tmp_path)
    result = subprocess.run(
        [sys.executable, str(SCRIPT), "--root", str(tmp_path), "--json"],
        capture_output=True,
        text=True,
        encoding="utf-8",
        errors="replace",
    )
    assert result.returncode == 1
    rapport = json.loads(result.stdout)
    assert rapport["epic"] == 29529
    assert [c["numero"] for c in rapport["criteres"]] == [1, 2, 3, 4]


def test_help_exit_0() -> None:
    result = subprocess.run(
        [sys.executable, str(SCRIPT), "--help"],
        capture_output=True,
        text=True,
        encoding="utf-8",
        errors="replace",
    )
    assert result.returncode == 0
    assert "29529" in result.stdout
