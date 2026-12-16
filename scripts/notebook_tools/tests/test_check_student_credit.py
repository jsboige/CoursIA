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
    assert suspect("Contribution de Alice Exemple (TP, PR étudiante #1234).")


def test_formes_anglaise_gras_et_credites() -> None:
    assert suspect("*Student contribution by Alice EXEMPLE (@alice) and Bob Exemple (PR #1234).*")
    assert suspect("*Student contribution from Alice Exemple (@alice), PR #1234.*")
    assert suspect("Les exemples reprennent les contributions de **Alice Exemple**, [PR #1234](x).")
    assert suspect("- **Exemples guides credites** a Alice EXEMPLE et Bob EXEMPLE (PR #1234).")
    assert not suspect("*Student contribution by @alice and a co-author (PR #1234).*")
    assert not suspect("*Student contribution from the group of PR #1234, integrated as a guided example.*")
    assert not suspect("- **Exemples guides credites** a @alice et un co-auteur (PR #1234).")


def test_titre_avant_le_credit_ignore() -> None:
    assert not suspect(
        "Without the **Fort Boyard narrative frame**, guided example 1 (contribution from"
        " PR #1234) replaces the duo with a **Detective** and a **Witness**."
    )


def test_logins_et_coauteur_sans_nom() -> None:
    assert not suspect("Contribution étudiante de @alice-exemple et un co-auteur, PR #1234.")
    assert not suspect("Contribution étudiante de @alice et @bob, PR #1234.")
    assert not suspect("Contribution de @alice (TP, PR étudiante #1234).")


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


def test_cli_credit_sur_deux_lignes(tmp_path: Path) -> None:
    (tmp_path / "sample.ipynb").write_text(json.dumps({"cells": [
        {"cell_type": "markdown", "source": [
            "> Contribution de **Alice Exemple** (TP,\n",
            "> PR étudiante #1234).\n",
        ]},
    ]}), encoding="utf-8")
    result = subprocess.run(
        [sys.executable, module.__file__, str(tmp_path)],
        capture_output=True, text=True, encoding="utf-8", check=False,
    )
    assert result.returncode == 1
    assert "Alice" not in result.stdout + result.stderr


def test_cli_credit_sur_deux_lignes_readme(tmp_path: Path) -> None:
    (tmp_path / "README.md").write_text(
        "Contribution de Alice Exemple (TP,\nPR étudiante #1234).\n",
        encoding="utf-8",
    )
    result = subprocess.run(
        [sys.executable, module.__file__, str(tmp_path)],
        capture_output=True, text=True, encoding="utf-8", check=False,
    )
    assert result.returncode == 1
    assert "1 signalement(s)" in result.stdout
    assert "Alice" not in result.stdout + result.stderr


def test_cli_credit_sur_deux_lignes_avec_login_seul(tmp_path: Path) -> None:
    (tmp_path / "sample.ipynb").write_text(json.dumps({"cells": [
        {"cell_type": "markdown", "source": [
            "> Contribution de @alice (TP,\n",
            "> PR étudiante #1234).\n",
        ]},
    ]}), encoding="utf-8")
    result = subprocess.run(
        [sys.executable, module.__file__, str(tmp_path)],
        capture_output=True, text=True, encoding="utf-8", check=False,
    )
    assert result.returncode == 0


def test_cli_ne_joint_pas_deux_cellules(tmp_path: Path) -> None:
    (tmp_path / "sample.ipynb").write_text(json.dumps({"cells": [
        {"cell_type": "markdown", "source": ["Contribution de Alice Exemple (TP,"]},
        {"cell_type": "markdown", "source": ["PR étudiante #1234)."]},
    ]}), encoding="utf-8")
    result = subprocess.run(
        [sys.executable, module.__file__, str(tmp_path)],
        capture_output=True, text=True, encoding="utf-8", check=False,
    )
    assert result.returncode == 0


def test_cli_notebook_malforme(tmp_path: Path) -> None:
    (tmp_path / "invalid.ipynb").write_text('{"cells": [null]}', encoding="utf-8")
    result = subprocess.run(
        [sys.executable, module.__file__, str(tmp_path)],
        capture_output=True, text=True, encoding="utf-8", check=False,
    )
    assert result.returncode == 2
    assert "Lecture impossible" in result.stderr
    assert "Traceback" not in result.stderr


def test_cli_racine_json_non_objet(tmp_path: Path) -> None:
    (tmp_path / "IdentiteFictive.ipynb").write_text("[]", encoding="utf-8")
    result = subprocess.run(
        [sys.executable, module.__file__, "--counts-only", str(tmp_path)],
        capture_output=True, text=True, encoding="utf-8", check=False,
    )
    assert result.returncode == 2
    assert "1 erreur(s)" in result.stdout
    assert result.stderr == ""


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


def test_cli_type_cellule_absent(tmp_path: Path) -> None:
    (tmp_path / "invalid.ipynb").write_text(
        json.dumps({"cells": [{"source": ["Contribution étudiante de Alice Exemple"]}]}),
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


def test_cli_compteurs_masquent_chemins_et_erreurs(tmp_path: Path) -> None:
    dossier = tmp_path / "IdentiteFictive"
    dossier.mkdir()
    (dossier / "README.md").write_text(
        "Contribution étudiante de Alice Exemple.\n", encoding="utf-8"
    )
    (dossier / "SecretFictif.ipynb").write_text("invalid", encoding="utf-8")
    result = subprocess.run(
        [sys.executable, module.__file__, "--counts-only", str(tmp_path)],
        capture_output=True, text=True, encoding="utf-8", check=False,
    )
    assert result.returncode == 2
    assert "1 signalement(s) ; 1 erreur(s)" in result.stdout
    assert "IdentiteFictive" not in result.stdout + result.stderr
    assert "SecretFictif" not in result.stdout + result.stderr
    assert "Alice" not in result.stdout + result.stderr
    assert result.stderr == ""


def test_cli_compteurs_masquent_credit_multiligne(tmp_path: Path) -> None:
    dossier = tmp_path / "IdentiteFictive"
    dossier.mkdir()
    (dossier / "README.md").write_text(
        "Contribution de Alice Exemple (TP,\nPR étudiante #1234).\n",
        encoding="utf-8",
    )
    result = subprocess.run(
        [sys.executable, module.__file__, "--counts-only", str(tmp_path)],
        capture_output=True, text=True, encoding="utf-8", check=False,
    )
    assert result.returncode == 1
    assert "1 signalement(s)" in result.stdout
    assert "IdentiteFictive" not in result.stdout + result.stderr
    assert "Alice" not in result.stdout + result.stderr


def test_lecture_impossible_sans_divulgation(tmp_path: Path, monkeypatch, capsys) -> None:
    (tmp_path / "README.md").write_text("texte", encoding="utf-8")

    def fail_read(self, **kwargs):
        raise OSError("IdentiteFictive")

    monkeypatch.setattr(Path, "read_text", fail_read)
    monkeypatch.setattr(sys, "argv", ["check_student_credit", "--counts-only", str(tmp_path)])
    assert module.main() == 2
    captured = capsys.readouterr()
    assert "IdentiteFictive" not in captured.out + captured.err
    assert "1 erreur(s)" in captured.out


def test_recursion_json_sans_divulgation(tmp_path: Path, monkeypatch, capsys) -> None:
    (tmp_path / "IdentiteFictive.ipynb").write_text("{}", encoding="utf-8")

    def fail_parse(_text):
        raise RecursionError("IdentiteFictive")

    monkeypatch.setattr(module.json, "loads", fail_parse)
    monkeypatch.setattr(sys, "argv", ["check_student_credit", "--counts-only", str(tmp_path)])
    assert module.main() == 2
    captured = capsys.readouterr()
    assert "IdentiteFictive" not in captured.out + captured.err
    assert "1 erreur(s)" in captured.out


def test_enumeration_impossible_sans_divulgation(tmp_path: Path, monkeypatch, capsys) -> None:
    def fail_enumeration(root, *, onerror):
        onerror(OSError("IdentiteFictive"))
        return iter(())

    monkeypatch.setattr(module.os, "walk", fail_enumeration)
    monkeypatch.setattr(sys, "argv", ["check_student_credit", "--counts-only", str(tmp_path)])
    assert module.main() == 2
    captured = capsys.readouterr()
    assert "IdentiteFictive" not in captured.out + captured.err
    assert "1 erreur(s)" in captured.out


def test_cli_dossier_inexistant(tmp_path: Path) -> None:
    result = subprocess.run(
        [sys.executable, module.__file__, str(tmp_path / "absent")],
        capture_output=True, text=True, encoding="utf-8", check=False,
    )
    assert result.returncode == 2
    assert "introuvable" in result.stderr
