"""Témoins synthétiques de la garde advisory des crédits étudiants."""
from __future__ import annotations

import importlib.util
import json
import subprocess
import sys
from pathlib import Path

spec = importlib.util.spec_from_file_location(
    "check_student_credit", Path(__file__).resolve().parent.parent / "check_student_credit.py"
)
assert spec is not None and spec.loader is not None
module = importlib.util.module_from_spec(spec)
spec.loader.exec_module(module)
lines = module.lines
suspect = module.suspect


def test_nom_avec_et_sans_login() -> None:
    assert suspect("Contribution étudiante de Alice EXEMPLE (@alice-exemple), PR #1234.")
    assert suspect("Contribution étudiante de Alice Exemple, PR #1234.")
    assert suspect("Contribution étudiante de ALICE EXEMPLE, PR #1234.")
    assert suspect("Contributions étudiantes de Alice Exemple et @bob, PR #1234.")


def test_logins_et_coauteur_sans_nom() -> None:
    assert not suspect("Contribution étudiante de @alice-exemple et un co-auteur, PR #1234.")
    assert not suspect("Contribution étudiante de @alice et @bob, PR #1234.")


def test_autre_texte_et_contenu_code_ignores(tmp_path: Path) -> None:
    assert not suspect("Un exemple fictif avec Alice Exemple.")
    path = tmp_path / "sample.ipynb"
    path.write_text(json.dumps({"cells": [
        {"cell_type": "code", "source": ["Contribution étudiante de Alice Exemple"]},
        {"cell_type": "markdown", "source": ["Contribution étudiante de Alice Exemple"]},
    ]}), encoding="utf-8")
    assert [(cell, number) for cell, number, line in lines(path) if suspect(line)] == [("1", 1)]


def test_cli_signalement_sans_divulgation(tmp_path: Path) -> None:
    readme = tmp_path / "README.md"
    readme.write_text("Contribution étudiante de Alice Exemple, PR #1234.\n", encoding="utf-8")
    result = subprocess.run(
        [sys.executable, module.__file__, str(tmp_path)],
        capture_output=True, text=True, encoding="utf-8", check=False,
    )
    assert result.returncode == 1
    assert "README.md" in result.stdout
    assert "Alice" not in result.stdout + result.stderr


def test_cli_notebook_malforme(tmp_path: Path) -> None:
    (tmp_path / "invalid.ipynb").write_text('{"cells": [null]}', encoding="utf-8")
    result = subprocess.run(
        [sys.executable, module.__file__, str(tmp_path)],
        capture_output=True, text=True, encoding="utf-8", check=False,
    )
    assert result.returncode == 2
    assert "Lecture impossible" in result.stderr
    assert "Traceback" not in result.stderr


def test_cli_liste_cellules_invalide(tmp_path: Path) -> None:
    (tmp_path / "invalid.ipynb").write_text('{"cells": {}}', encoding="utf-8")
    result = subprocess.run(
        [sys.executable, module.__file__, str(tmp_path)],
        capture_output=True, text=True, encoding="utf-8", check=False,
    )
    assert result.returncode == 2
    assert "Lecture impossible" in result.stderr
    assert "Traceback" not in result.stderr


def test_cli_source_markdown_invalide(tmp_path: Path) -> None:
    (tmp_path / "invalid.ipynb").write_text(
        json.dumps({"cells": [{"cell_type": "markdown"}]}),
        encoding="utf-8",
    )
    result = subprocess.run(
        [sys.executable, module.__file__, str(tmp_path)],
        capture_output=True, text=True, encoding="utf-8", check=False,
    )
    assert result.returncode == 2
    assert "Lecture impossible" in result.stderr
    assert "Traceback" not in result.stderr


def test_cli_aucun_signalement(tmp_path: Path) -> None:
    (tmp_path / "README.md").write_text(
        "Contribution étudiante de @alice, PR #1234.\n", encoding="utf-8"
    )
    result = subprocess.run(
        [sys.executable, module.__file__, str(tmp_path)],
        capture_output=True, text=True, encoding="utf-8", check=False,
    )
    assert result.returncode == 0
    assert "0 signalement(s)" in result.stdout


def test_cli_dossier_inexistant(tmp_path: Path) -> None:
    result = subprocess.run(
        [sys.executable, module.__file__, str(tmp_path / "absent")],
        capture_output=True, text=True, encoding="utf-8", check=False,
    )
    assert result.returncode == 2
    assert "introuvable" in result.stderr
