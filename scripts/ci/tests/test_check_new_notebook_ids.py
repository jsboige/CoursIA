"""Tests de la garde CI en cliquet des identifiants stables (#30906 tranche 1).

La garde reutilise deux organes deja testes (filtre PR-introduit, lecteur
d'identifiant) ; on teste sa logique propre : la selection des carnets AJOUTES
(A seulement, ni M ni R), le respect du filtre d'appartenance a la PR, et les
trois sorties de `main` (propre / carnet sans id ou hors format / fichier
absent au checkout).
"""
from __future__ import annotations

import io
import json
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))  # scripts/ci
sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "notebook_tools"))

import check_new_notebook_ids as guard  # noqa: E402


def _mk_nb(dirpath: Path, name: str, with_id: bool) -> Path:
    dirpath.mkdir(parents=True, exist_ok=True)
    p = dirpath / name
    metadata = (
        {"coursia": {"id": "nb-0123456789"}} if with_id else {"kernelspec": {"name": "python3"}}
    )
    nb = {"cells": [], "metadata": metadata, "nbformat": 4, "nbformat_minor": 5}
    p.write_text(json.dumps(nb, indent=2), encoding="utf-8")
    return p


# --- selection des carnets ajoutes ---


def test_new_notebook_paths_only_added():
    rows = [
        ("A", "S/A.ipynb", "S/A.ipynb"),
        ("M", "S/B.ipynb", "S/B.ipynb"),
        ("R100", "S/old.ipynb", "S/new.ipynb"),
    ]
    assert guard.new_notebook_paths(rows, None) == ["S/A.ipynb"]


def test_new_notebook_paths_respects_owned():
    rows = [
        ("A", "S/A.ipynb", "S/A.ipynb"),
        ("A", "S/B.ipynb", "S/B.ipynb"),
    ]
    # B n'est pas propre a la PR : le filtre le retire avant la selection A.
    assert guard.new_notebook_paths(rows, {"S/A.ipynb"}) == ["S/A.ipynb"]


def test_new_notebook_paths_deletion_not_added():
    rows = [("D", "S/gone.ipynb", "S/gone.ipynb")]
    assert guard.new_notebook_paths(rows, None) == []


# --- sorties de main ---


def _run_main(tmp_path, stdin_text, owned, monkeypatch, capsys):
    import filter_pr_introduced_notebooks as fpi

    monkeypatch.setattr(fpi, "pr_owned_paths", lambda *a, **k: owned)
    monkeypatch.setattr(sys, "stdin", io.StringIO(stdin_text))
    code = guard.main(["--base", "origin/main", "--repo-root", str(tmp_path)])
    return code, capsys.readouterr()


def test_main_added_with_id_passes(tmp_path, monkeypatch, capsys):
    _mk_nb(tmp_path / "S", "A.ipynb", with_id=True)
    code, out = _run_main(tmp_path, "A\tS/A.ipynb\n", {"S/A.ipynb"}, monkeypatch, capsys)
    assert code == 0, out


def test_main_added_without_id_fails(tmp_path, monkeypatch, capsys):
    _mk_nb(tmp_path / "S", "A.ipynb", with_id=False)
    code, out = _run_main(tmp_path, "A\tS/A.ipynb\n", {"S/A.ipynb"}, monkeypatch, capsys)
    assert code == 1
    assert "sans identifiant" in out.err


def test_main_added_bad_format_fails(tmp_path, monkeypatch, capsys):
    p = _mk_nb(tmp_path / "S", "A.ipynb", with_id=True)
    nb = json.loads(p.read_text(encoding="utf-8"))
    nb["metadata"]["coursia"]["id"] = "nb-TOOLONG"
    p.write_text(json.dumps(nb), encoding="utf-8")
    code, out = _run_main(tmp_path, "A\tS/A.ipynb\n", {"S/A.ipynb"}, monkeypatch, capsys)
    assert code == 1
    assert "hors format" in out.err


def test_main_modified_notebook_ignored(tmp_path, monkeypatch, capsys):
    # Un M sans id n'est PAS un ajout : le cliquet ne le vise pas.
    _mk_nb(tmp_path / "S", "B.ipynb", with_id=False)
    code, _ = _run_main(tmp_path, "M\tS/B.ipynb\n", {"S/B.ipynb"}, monkeypatch, capsys)
    assert code == 0


def test_main_added_missing_file_exit2(tmp_path, monkeypatch, capsys):
    code, out = _run_main(tmp_path, "A\tS/ghost.ipynb\n", {"S/ghost.ipynb"}, monkeypatch, capsys)
    assert code == 2
    assert "absent au checkout" in out.err


def test_main_added_copy_duplicate_fails(tmp_path, monkeypatch, capsys):
    # Témoin du point 1 : un jumeau/decoupage cree par COPIE herite l'identifiant
    # de sa source ; la garde (format seul ne suffirait pas) detecte le doublon,
    # nomme l'autre porteur et donne le remede `mint --reissue`.
    base = tmp_path / "MyIA.AI.Notebooks" / "S"
    _mk_nb(base, "source.ipynb", with_id=True)   # source pre-existante, id nb-0123456789
    _mk_nb(base, "copy.ipynb", with_id=True)      # copie : MEME identifiant
    rel = "MyIA.AI.Notebooks/S/copy.ipynb"
    code, out = _run_main(tmp_path, f"A\t{rel}\n", {rel}, monkeypatch, capsys)
    assert code == 1, out
    assert "deja porte par" in out.err
    assert "MyIA.AI.Notebooks/S/source.ipynb" in out.err
    assert "mint --reissue" in out.err
