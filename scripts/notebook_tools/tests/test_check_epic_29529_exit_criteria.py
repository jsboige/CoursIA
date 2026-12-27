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
    for subserie, directory in organ.FOUR_SUBSERIES.items():
        _make_notebook(base / "SciencesCalcul" / directory)
        (base / "SciencesCalcul" / directory / "README.md").write_text(
            "# Plan\n", encoding="utf-8"
        )
    _make_notebook(base / "SymbolicAI" / "Lean")
    (base / "SymbolicAI" / "Lean" / "README.md").write_text(
        "# Plan\n", encoding="utf-8"
    )
    return base


def test_critere_2_satisfait_quatre_sous_series(tmp_path: Path) -> None:
    _make_tree(tmp_path)
    math = tmp_path / "MyIA.AI.Notebooks" / "SciencesCalcul" / "Mathematiques"
    _make_notebook(math / "Sous-serie")
    _make_notebook(math / "_archive")
    _make_notebook(math / "Cours" / ".ipynb_checkpoints")
    critere = organ._measure_criterion_2(tmp_path)
    assert critere["statut"] == "NON_MESURABLE"
    assert critere["sous_series"]["Mathematiques"] == 2
    assert critere["sous_series"]["InformationCalcul"] == 1
    assert set(critere["sous_series"]) == set(organ.FOUR_SUBSERIES)
    assert "liens entrants non mesures" in critere["mesure"]


def test_critere_2_rompu_sous_serie_manquante(tmp_path: Path) -> None:
    _make_tree(tmp_path)
    shutil.rmtree(
        tmp_path / "MyIA.AI.Notebooks" / "SciencesCalcul" / organ.FOUR_SUBSERIES["Biologie"]
    )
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
    (petite / "README.md").write_text(
        "**Date de reprise :** 2027-01-09.\n", encoding="utf-8"
    )
    critere = organ._measure_criterion_3(tmp_path)
    assert critere["sans_plan_total"] == 0


def test_critere_3_les_mentions_dans_la_prose_ne_suffisent_pas(tmp_path: Path) -> None:
    _make_tree(tmp_path)
    petite = tmp_path / "MyIA.AI.Notebooks" / "Mini" / "Petite"
    _make_notebook(petite)
    (petite / "README.md").write_text(
        "il n'annonce pas de plan de la grille.\n"
        "Les deux carnets disposent du plan de la grille.\n"
        "Du premier mot a la reprise d'une conversation.\n"
        "Une entreprise applique une planification annuelle.\n",
        encoding="utf-8",
    )
    critere = organ._measure_criterion_3(tmp_path)
    assert critere["statut"] == "NON_SATISFAIT"
    assert any(
        Path(item["repertoire"]).parts[-2:] == ("Mini", "Petite")
        for item in critere["sans_plan"]
    )


def test_critere_3_detecte_plan_en_titre(tmp_path: Path) -> None:
    _make_tree(tmp_path)
    petite = tmp_path / "MyIA.AI.Notebooks" / "Mini" / "Petite"
    _make_notebook(petite)
    (petite / "README.md").write_text("# Plan\n", encoding="utf-8")
    critere = organ._measure_criterion_3(tmp_path)
    assert not any(
        Path(item["repertoire"]).parts[-2:] == ("Mini", "Petite")
        for item in critere["sans_plan"]
    )


def test_critere_4_non_mesurable_par_presence_de_fichier(tmp_path: Path) -> None:
    _make_tree(tmp_path)
    assert organ._measure_criterion_4()["statut"] == "NON_MESURABLE"
    assert organ.main(["--root", str(tmp_path)]) == 1


def test_critere_1_non_mesurable_meme_avec_readme(tmp_path: Path) -> None:
    base = _make_tree(tmp_path)
    symbolic = base / "SymbolicAI"
    for name in ("ext_tools", "libs", "scripts"):
        _make_notebook(symbolic / name)
    empty = symbolic / "empty"
    empty.mkdir()
    (empty / "README.md").write_text("# Empty\n", encoding="utf-8")

    critere = organ._measure_criterion_1(tmp_path)
    assert critere["statut"] == "NON_MESURABLE"
    assert [serie["serie"] for serie in critere["series"]] == ["Lean"]


def test_measure_ignores_untracked_notebooks(tmp_path: Path) -> None:
    base = _make_tree(tmp_path)
    petite = base / "Mini" / "Petite"
    tracked = _make_notebook(petite)
    subprocess.run(["git", "init", str(tmp_path)], check=True, capture_output=True)
    subprocess.run(
        ["git", "-C", str(tmp_path), "add", "MyIA.AI.Notebooks"],
        check=True,
        capture_output=True,
    )
    _make_notebook(petite, "Untracked.ipynb")

    rapport = organ.measure(tmp_path)
    criterion_3 = next(c for c in rapport["criteres"] if c["numero"] == 3)
    assert criterion_3["sans_plan_total"] == 1
    assert criterion_3["sans_plan"][0]["carnets"] == 1
    assert tracked.resolve() in organ._tracked_notebook_paths(tmp_path.resolve())


def test_main_detecte_la_casse_et_le_code_0_reste_inaccessible(tmp_path: Path) -> None:
    _make_tree(tmp_path)
    rapport_sans_casse = organ.measure(tmp_path)
    critere_3_sain = next(c for c in rapport_sans_casse["criteres"] if c["numero"] == 3)
    assert critere_3_sain["statut"] == "SATISFAIT"
    assert critere_3_sain["sans_plan_total"] == 0

    _make_notebook(tmp_path / "MyIA.AI.Notebooks" / "Mini" / "Petite")
    rapport = organ.measure(tmp_path)
    critere_3 = next(c for c in rapport["criteres"] if c["numero"] == 3)
    assert critere_3["statut"] == "NON_SATISFAIT"
    assert critere_3["sans_plan_total"] == 1
    assert any(
        Path(item["repertoire"]).parts[-2:] == ("Mini", "Petite")
        for item in critere_3["sans_plan"]
    )
    assert all(
        c["statut"] != "SATISFAIT"
        for c in rapport["criteres"]
        if c["numero"] in (1, 2, 4)
    )
    # Le code 0 reste inaccessible tant que les criteres 1 et 4 sont non mesurables.
    assert organ.main(["--root", str(tmp_path)]) == 1


def test_main_annonce_les_repertoires_omis(tmp_path: Path, capsys) -> None:
    _make_tree(tmp_path)
    for index in range(27):
        _make_notebook(tmp_path / "MyIA.AI.Notebooks" / f"Mini-{index:02d}")

    assert organ.main(["--root", str(tmp_path)]) == 1
    assert "... et 2 autre(s) ; total : 27" in capsys.readouterr().out


def test_json_sans_plan_liste_complete_au_dela_de_25(tmp_path: Path) -> None:
    _make_tree(tmp_path)
    for index in range(27):
        _make_notebook(tmp_path / "MyIA.AI.Notebooks" / f"Mini-{index:02d}")

    result = subprocess.run(
        [sys.executable, str(SCRIPT), "--root", str(tmp_path), "--json"],
        capture_output=True,
        text=True,
        encoding="utf-8",
        errors="replace",
    )
    assert result.returncode == 1
    rapport = json.loads(result.stdout)
    critere_3 = next(c for c in rapport["criteres"] if c["numero"] == 3)
    assert critere_3["sans_plan_total"] == 27
    assert len(critere_3["sans_plan"]) == 27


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
