"""Tests de l'organe de deplacement de cellule (#33471).

Le contrat tient en une phrase : deplacer une cellule ne doit RIEN changer de
la cellule elle-meme (id, metadata, source, sorties) ni des autres cellules ;
seul l'ordre change. Ces tests sont le temoin qui echoue avant le correctif
(l'edition manuelle / le couple remove_cell + add_cell du MCP re-identifie la
cellule) et passe apres.
"""
from __future__ import annotations

import json
import subprocess
import sys
from pathlib import Path

import nbformat
import pytest

REPO_ROOT = Path(__file__).resolve().parents[3]
TOOL = REPO_ROOT / "scripts" / "notebook_tools" / "move_notebook_cell.py"

sys.path.insert(0, str(REPO_ROOT / "scripts" / "notebook_tools"))

from move_notebook_cell import move_cell  # noqa: E402


def _write_notebook(path: Path) -> Path:
    """Carnet minimal : une cellule code (avec sortie) et deux cellules markdown."""
    nb = nbformat.v4.new_notebook()
    code = nbformat.v4.new_code_cell(
        source="print('bonjour')",
        execution_count=3,
        outputs=[nbformat.v4.new_output("stream", name="stdout", text="bonjour\n")],
    )
    code.id = "code-01"
    head = nbformat.v4.new_markdown_cell(source="## References\n\nOsborne (1994).")
    head.id = "head-01"
    tail = nbformat.v4.new_markdown_cell(source="## A retenir\n\nUn jeu.")
    tail.id = "tail-01"
    nb.cells = [head, code, tail]
    nb.metadata["kernelspec"] = {"name": "python3"}
    with path.open("w", encoding="utf-8", newline="\n") as handle:
        nbformat.write(nb, handle)
    return path


def test_deplacement_preserve_identifiant_et_contenu(tmp_path):
    path = _write_notebook(tmp_path / "carnet.ipynb")
    before = json.loads(path.read_text(encoding="utf-8"))

    result = move_cell(path, cell_id="head-01", before_heading="## A retenir", apply=True)

    assert result["status"] == "ecrit", result
    after = json.loads(path.read_text(encoding="utf-8"))
    assert [cell["id"] for cell in after["cells"]] == ["code-01", "head-01", "tail-01"]
    moved = next(cell for cell in after["cells"] if cell["id"] == "head-01")
    base_moved = next(cell for cell in before["cells"] if cell["id"] == "head-01")
    assert moved["source"] == base_moved["source"]
    assert moved["metadata"] == base_moved["metadata"]
    # Les autres cellules (sorties comprises) sont intactes.
    code_after = next(cell for cell in after["cells"] if cell["id"] == "code-01")
    code_before = next(cell for cell in before["cells"] if cell["id"] == "code-01")
    assert code_after == code_before
    assert code_after["execution_count"] == 3
    assert code_after["outputs"]


def test_dry_run_ecrit_rien(tmp_path):
    path = _write_notebook(tmp_path / "carnet.ipynb")
    before = path.read_bytes()

    result = move_cell(path, cell_id="head-01", before_heading="## A retenir")

    assert result["status"] == "plan", result
    assert result["ecrit"] is False
    assert path.read_bytes() == before


def test_cellule_introuvable_refuse_sans_ecrire(tmp_path):
    path = _write_notebook(tmp_path / "carnet.ipynb")
    before = path.read_bytes()

    result = move_cell(path, cell_id="inexistant", before_heading="## A retenir", apply=True)

    assert result["status"] == "refus"
    assert path.read_bytes() == before


def test_cible_introuvable_refuse_sans_ecrire(tmp_path):
    path = _write_notebook(tmp_path / "carnet.ipynb")
    before = path.read_bytes()

    result = move_cell(path, cell_id="head-01", before_heading="## Titre absent", apply=True)

    assert result["status"] == "refus"
    assert path.read_bytes() == before


def test_cli_signale_le_refus_avec_un_code_de_sortie(tmp_path):
    path = _write_notebook(tmp_path / "carnet.ipynb")

    proc = subprocess.run(
        [sys.executable, str(TOOL), str(path), "--cell-id", "inexistant",
         "--before-heading", "## A retenir", "--apply"],
        capture_output=True, text=True, encoding="utf-8",
    )

    assert proc.returncode == 1
    assert "REFUS" in proc.stdout


def test_cli_dry_run_n_ecrit_pas(tmp_path):
    path = _write_notebook(tmp_path / "carnet.ipynb")
    before = path.read_bytes()

    proc = subprocess.run(
        [sys.executable, str(TOOL), str(path), "--cell-id", "head-01",
         "--before-heading", "## A retenir"],
        capture_output=True, text=True, encoding="utf-8",
    )

    assert proc.returncode == 0, proc.stdout + proc.stderr
    assert "PLAN" in proc.stdout
    assert path.read_bytes() == before


def test_carnet_44_sans_id_refuse_sans_ecrire(tmp_path):
    path = tmp_path / "ancien.ipynb"
    nb = nbformat.v4.new_notebook()
    nb.nbformat_minor = 4
    nb.cells = [nbformat.v4.new_markdown_cell("A"), nbformat.v4.new_markdown_cell("B")]
    for cell in nb.cells:
        del cell["id"]
    nbformat.write(nb, path)
    before = path.read_bytes()
    result = move_cell(path, from_index=0, to_index=1, apply=True)
    assert result["status"] == "refus"
    assert path.read_bytes() == before


def test_verification_echouee_restaure_octets(tmp_path, monkeypatch):
    import move_notebook_cell as tool

    path = _write_notebook(tmp_path / "carnet.ipynb")
    before = path.read_bytes()
    monkeypatch.setattr(tool, "find_index_by_cell_id", lambda cells, wanted: None)
    result = move_cell(path, from_index=0, to_index=1, apply=True)
    assert result["status"] == "refus"
    assert "verification post-ecriture" in result["raison"]
    assert path.read_bytes() == before


def test_index_negatif_et_cible_par_id(tmp_path):
    path = _write_notebook(tmp_path / "carnet.ipynb")
    assert move_cell(path, from_index=0, to_index=-1, apply=True)["status"] == "ecrit"
    assert [c.id for c in nbformat.read(path, as_version=4).cells] == ["code-01", "tail-01", "head-01"]
    assert move_cell(path, from_index=2, before_cell_id="tail-01", apply=True)["status"] == "ecrit"
    assert [c.id for c in nbformat.read(path, as_version=4).cells] == ["code-01", "head-01", "tail-01"]


if __name__ == "__main__":
    sys.exit(pytest.main([__file__, "-q"]))
