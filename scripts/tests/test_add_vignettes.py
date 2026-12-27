"""Tests de l'organe add_vignettes.py (#27750) — reserves Hermes R1 et R4.

R1 : ``--cwd`` doit faire atterrir le PNG SOUS la racine donnee, quel que soit
le cwd du processus (avant le fix, ``os.path.relpath`` resolvait la serie
contre le cwd du processus et ecrivait hors de l'arbre).
R4 : l'identifiant de la cellule ``raw`` inseree est l'identifiant FIXE
``quarto-vignette`` (convention du depot, serie Search), pas un hex aleatoire.
"""

from __future__ import annotations

import base64
import json
import sys
from pathlib import Path

import pytest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "notebook_tools"))
from prose import add_vignettes as mod  # noqa: E402

# 1x1 PNG valide
PNG_B64 = (
    "iVBORw0KGgoAAAANSUhEUgAAAAEAAAABCAYAAAAfFcSJ"
    "AAAADUlEQVR42mNkYPhfDwAChwGA6mE4kgAAAABJRU5ErkJggg=="
)


def _make_notebook(root: Path, rel: str) -> Path:
    nb = {
        "cells": [
            {
                "cell_type": "code",
                "id": "cell-1",
                "metadata": {},
                "source": ["x = 1\n"],
                "outputs": [
                    {
                        "data": {"image/png": [PNG_B64]},
                        "execution_count": 1,
                        "output_type": "execute_result",
                    }
                ],
                "execution_count": 1,
            }
        ],
        "metadata": {},
        "nbformat": 4,
        "nbformat_minor": 5,
    }
    path = root / rel
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(nb, indent=1), encoding="utf-8")
    return path


def test_png_written_under_root_when_cwd_differs(tmp_path: Path, monkeypatch) -> None:
    root = tmp_path / "repo"
    rel = "MyIA.AI.Notebooks/GameTheory/Sub/nb.ipynb"
    _make_notebook(root, rel)

    other_cwd = tmp_path / "elsewhere"
    other_cwd.mkdir()
    monkeypatch.chdir(other_cwd)

    rc = mod.main([rel, "--cwd", str(root)])

    assert rc == 0
    expected = root / "MyIA.AI.Notebooks/GameTheory/assets/vignettes/nb.png"
    assert expected.is_file(), "le PNG doit etre sous la racine --cwd"
    assert expected.read_bytes() == base64.b64decode(PNG_B64)
    assert not (other_cwd / "MyIA.AI.Notebooks").exists(), (
        "aucun fichier ne doit atterrir dans le cwd du processus"
    )


def test_inserted_cell_has_fixed_id(tmp_path: Path, monkeypatch) -> None:
    root = tmp_path / "repo"
    rel = "MyIA.AI.Notebooks/GameTheory/nb.ipynb"
    path = _make_notebook(root, rel)
    monkeypatch.chdir(root)

    rc = mod.main([rel, "--cwd", str(root)])
    assert rc == 0

    nb = json.loads(path.read_text(encoding="utf-8"))
    first = nb["cells"][0]
    assert first["cell_type"] == "raw"
    assert first["id"] == "quarto-vignette"
    assert "image:" in "".join(first["source"])


def test_idempotent_skip(tmp_path: Path, monkeypatch) -> None:
    root = tmp_path / "repo"
    rel = "MyIA.AI.Notebooks/GameTheory/nb.ipynb"
    _make_notebook(root, rel)
    monkeypatch.chdir(root)

    assert mod.main([rel, "--cwd", str(root)]) == 0
    assert mod.main([rel, "--cwd", str(root)]) == 0  # SKIP, pas d'ecriture
