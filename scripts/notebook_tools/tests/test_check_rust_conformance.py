"""Tests pour scripts/notebook_tools/check_rust_conformance.py.

L'organe de conformite differentielle est le point 2 du pli 3 (#27098). Le pli
exige de lui deux controles : un **controle positif** sur le pilote
`Sudoku-02-DancingLinks-Rust.ipynb`, et un **controle negatif** -- une sortie
alteree doit etre detectee, jamais passee sous silence.

Les tests sont ecrits dans les deux sens :

- **controle positif** : le registre reel est conforme, et le pilote en
  particulier ;
- **controles negatifs** : une sortie alteree, un fichier absent et une
  grandeur hors tolerance doivent produire une divergence nommee ;
- **controle de tolerance** : un ecart declare est accepte sous sa tolerance et
  refuse au-dela ;
- **controles d'instrument** : une entree inconnue, un registre vide et un
  registre introuvable rendent 2, jamais un vert muet (fail-CLOSED) ;
- **controle de declaration** : un cote declare `absent:` avec son motif
  n'echoue pas -- l'absence declaree est un fait, pas une mesure.
"""

import json
import sys
from pathlib import Path

import pytest

REPO_ROOT = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(REPO_ROOT / "scripts" / "notebook_tools"))

from check_rust_conformance import (  # noqa: E402
    DEFAULT_REGISTRY,
    check_entry,
    load_registry,
    main,
    run,
)

PILOT_NAME = "Sudoku-02 DancingLinks"
PILOT_RUST = (
    REPO_ROOT
    / "MyIA.AI.Notebooks"
    / "Sudoku"
    / "Sudoku-02-DancingLinks-Rust.ipynb"
)
PILOT_PYTHON = (
    REPO_ROOT
    / "MyIA.AI.Notebooks"
    / "Sudoku"
    / "Sudoku-02-DancingLinks-Python.ipynb"
)


def _read(path: Path) -> dict:
    return json.loads(path.read_text(encoding="utf-8"))


def _write_notebook(path: Path, cells: list[dict]) -> None:
    """Ecrit un carnet minimal : seules les cellules code avec sorties comptent."""
    notebook = {
        "cells": cells,
        "metadata": {},
        "nbformat": 4,
        "nbformat_minor": 5,
    }
    path.write_text(json.dumps(notebook, ensure_ascii=False), encoding="utf-8")


def _stream_cell(text: str) -> dict:
    return {
        "cell_type": "code",
        "execution_count": 1,
        "metadata": {},
        "outputs": [{"name": "stdout", "output_type": "stream", "text": [text]}],
        "source": [],
    }


def _pilot_entry() -> dict:
    for entry in load_registry(DEFAULT_REGISTRY):
        if entry.get("name") == PILOT_NAME:
            return entry
    raise AssertionError(
        f"entree {PILOT_NAME!r} absente du registre {DEFAULT_REGISTRY}")


def _numeric_entry(rust_path: str, tolerance: float) -> dict:
    return {
        "name": "synthetique",
        "python": "python.ipynb",
        "rust": rust_path,
        "measures": [
            {
                "id": "valeur",
                "description": "grandeur numerique synthetique",
                "tolerance": tolerance,
                "reference": "python",
                "sides": {
                    "python": {"cell": 0, "pattern": "([-0-9.]+)", "transform": "float"},
                    "rust": {"cell": 0, "pattern": "([-0-9.]+)", "transform": "float"},
                },
            }
        ],
    }


# --- controle positif ---------------------------------------------------------

def test_registre_complet_est_conforme():
    """Le registre reel, en entier, ne rend aucune divergence (controle a l'echelle)."""
    rc, report = run(DEFAULT_REGISTRY, REPO_ROOT)

    assert rc == 0, [r["findings"] for r in report["entries"] if r["findings"]]
    assert report["divergences"] == 0
    assert report["conformes"] == len(report["entries"])
    assert report["conformes"] >= 90, (
        "le registre doit rester large : un effondrement du nombre d'entrees "
        "serait une perte de couverture, pas une conformite")


def test_controle_positif_sur_le_pilote():
    """Le pilote du pli, seul, est conforme sur ses deux cotes publies."""
    rc, report = run(DEFAULT_REGISTRY, REPO_ROOT, only="Sudoku-02")

    assert rc == 0
    assert len(report["entries"]) == 1
    entry = report["entries"][0]
    assert entry["status"] == "OK"
    assert entry["findings"] == []
    assert entry["measures"], "le pilote doit declarer au moins une grandeur"
    for measure in entry["measures"]:
        assert measure["status"] == "OK"
        assert "python" in measure["values"]
        assert "rust" in measure["values"]


def test_selection_par_nom_de_fichier():
    """`--entry` accepte aussi le nom du fichier de registre, pas seulement le nom."""
    rc, report = run(DEFAULT_REGISTRY, REPO_ROOT,
                     only="sudoku-02-dancinglinks")

    assert rc == 0
    assert [e["source"] for e in report["entries"]] == ["sudoku-02-dancinglinks.yaml"]


# --- controle negatif : sortie alteree ---------------------------------------

def test_sortie_alteree_est_detectee(tmp_path):
    """Une grille resolue perturbee dans le carnet Rust doit faire diverger l'organe."""
    mutated = tmp_path / "Sudoku-02-DancingLinks-Rust.ipynb"
    notebook = _read(PILOT_RUST)

    # La grille est mesuree sur la cellule declaree par le registre (index dans
    # la liste complete des cellules, markdown comprises). On y remplace le
    # premier chiffre de la premiere ligne de la grille par un autre : la
    # valeur extraite change, elle ne peut plus coincider avec le cote Python.
    entry = _pilot_entry()
    measure = next(m for m in entry["measures"] if m["id"] == "solution_grid")
    cell = notebook["cells"][measure["sides"]["rust"]["cell"]]
    def _output_text(output: dict) -> str:
        return "".join(output.get("text", []))

    grid_output = next(
        output for output in cell["outputs"]
        if len(_output_text(output).strip()) == 9
        and set(_output_text(output).strip()) <= set("0123456789"))
    digits = _output_text(grid_output).strip()
    altered = ("7" if digits[0] != "7" else "3") + digits[1:]
    grid_output["text"] = [altered + "\n"]
    _write_notebook(mutated, notebook["cells"])

    entry = dict(entry)
    entry["rust"] = str(mutated)
    result = check_entry(entry, REPO_ROOT)

    assert result["status"] == "DIVERGENCE"
    solution = next(m for m in result["measures"] if m["id"] == "solution_grid")
    assert solution["status"] == "DIVERGENCE"
    assert any(f.startswith("rust != python") for f in solution["failures"]), (
        solution["failures"])


def test_sortie_alteree_rend_rc_1(tmp_path):
    """Le meme carnage, passe par `run`, rend 1 et non 0."""
    registry = tmp_path / "registre"
    registry.mkdir()
    _write_notebook(tmp_path / "rust.ipynb", [_stream_cell("resultat : 42\n")])
    _write_notebook(tmp_path / "python.ipynb", [_stream_cell("resultat : 41\n")])
    (registry / "synthetique.yaml").write_text(
        json.dumps({"name": "synthetique",
                    "python": "python.ipynb",
                    "rust": "rust.ipynb",
                    "measures": [{
                        "id": "valeur",
                        "reference": "python",
                        "tolerance": 0,
                        "sides": {
                            "python": {"cell": 0, "pattern": "([0-9]+)",
                                       "transform": "int"},
                            "rust": {"cell": 0, "pattern": "([0-9]+)",
                                     "transform": "int"},
                        },
                    }]}),
        encoding="utf-8")

    rc, report = run(registry, tmp_path)

    assert rc == 1
    assert report["divergences"] == 1


def test_fichier_jumeau_absent_est_une_anomalie():
    """Un cote declare dont le fichier manque est signale, il n'est pas ignore."""
    entry = dict(_pilot_entry())
    entry["rust"] = "MyIA.AI.Notebooks/Sudoku/Sudoku-02-DancingLinks-Rust-ABSENT.ipynb"

    result = check_entry(entry, REPO_ROOT)

    assert result["status"] == "DIVERGENCE"
    assert any("fichier absent" in finding for finding in result["missing"])


# --- tolerance declaree -------------------------------------------------------

def test_ecart_sous_tolerance_est_accepte(tmp_path):
    """Un ecart numerique dans la tolerance declaree ne fait pas diverger."""
    _write_notebook(tmp_path / "python.ipynb", [_stream_cell("resultat : 42.0\n")])
    _write_notebook(tmp_path / "rust.ipynb", [_stream_cell("resultat : 42.4\n")])

    result = check_entry(_numeric_entry("rust.ipynb", tolerance=0.5), tmp_path)

    assert result["status"] == "OK"
    assert result["measures"][0]["values"] == {"python": 42.0, "rust": 42.4}


def test_ecart_au_dela_de_la_tolerance_est_refuse(tmp_path):
    """Le meme ecart, hors tolerance, est une divergence nommee."""
    _write_notebook(tmp_path / "python.ipynb", [_stream_cell("resultat : 42.0\n")])
    _write_notebook(tmp_path / "rust.ipynb", [_stream_cell("resultat : 42.6\n")])

    result = check_entry(_numeric_entry("rust.ipynb", tolerance=0.5), tmp_path)

    assert result["status"] == "DIVERGENCE"
    failures = result["measures"][0]["failures"]
    assert any(f.startswith("rust != python") for f in failures), failures


# --- declaration d'absence ----------------------------------------------------

def test_cote_absent_declare_ne_fait_pas_diverger():
    """Le pilote declare le cote C# absent avec son motif : ce n'est pas un echec."""
    result = check_entry(_pilot_entry(), REPO_ROOT)

    assert result["status"] == "OK"
    absent = {side for m in result["measures"] for side in m["absent"]}
    assert "csharp" in absent, "le pilote doit porter son absence C# declaree"
    assert not any("csharp" in f for m in result["measures"] for f in m["failures"])


# --- fail-CLOSED de l'instrument ---------------------------------------------

def test_entree_inconnue_rend_2():
    """Une selection qui ne mesure rien n'est pas un vert."""
    rc, report = run(DEFAULT_REGISTRY, REPO_ROOT, only="entree-qui-nexiste-pas")

    assert rc == 2
    assert report["entries"] == []
    assert "error" in report


def test_registre_vide_rend_2(tmp_path):
    """Un registre vide ne rend jamais 0."""
    empty = tmp_path / "vide"
    empty.mkdir()

    rc, report = run(empty, tmp_path)

    assert rc == 2
    assert report["error"] == "registre vide"


def test_registre_introuvable_rend_2(tmp_path):
    """Un registre introuvable est une panne d'instrument, pas une conformite."""
    rc, report = run(tmp_path / "absent", tmp_path)

    assert rc == 2
    assert report["entries"] == []


def test_main_json_rend_un_rapport_parseable(capsys):
    """`--json` produit un rapport que l'appelant peut lire, et le rc suit."""
    rc = main(["--json", "--entry", "Sudoku-02"])

    assert rc == 0
    report = json.loads(capsys.readouterr().out)
    assert report["divergences"] == 0
    assert report["entries"][0]["name"] == PILOT_NAME
