"""Tests de ``check_prose_walls.py`` (organe de l'Epic #18703, issue #29036).

Porte les controles positifs/negatifs de l'acceptance :
  - controle positif : une cellule markdown de 4001 caracteres est un mur ;
  - controle negatif 1 : un enonce « ## Exercice N » de meme taille ne l'est pas
    (derogation #17777) ;
  - controle negatif 2 : un jumeau ``_en`` est exclu du perimetre.
"""

from __future__ import annotations

import json
import sys
from pathlib import Path

import pytest

# Rendre l'organe importable depuis le repertoire de tests.
sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

import check_prose_walls as cwp  # noqa: E402


def _write_nb(dir_path: Path, name: str, cells) -> Path:
    nb = {
        "cells": [{"cell_type": t, "source": s, "metadata": {}} for t, s in cells],
        "metadata": {},
        "nbformat": 4,
        "nbformat_minor": 5,
    }
    p = dir_path / name
    p.write_text(json.dumps(nb, ensure_ascii=False), encoding="utf-8")
    return p


def _census(root: Path) -> dict:
    return cwp.census(
        root,
        tracked_only=False,
        min_wall_chars=cwp.DEFAULT_MIN_WALL_CHARS,
        min_cells=cwp.DEFAULT_MIN_CELLS,
        image_threshold=cwp.DEFAULT_IMAGE_THRESHOLD,
        size_threshold=cwp.DEFAULT_SIZE_THRESHOLD,
    )


def test_positive_control_4001_chars_is_a_wall(tmp_path):
    """Controle positif : 4001 caracteres > seuil 4000 = un mur."""
    _write_nb(tmp_path, "positive.ipynb", [("markdown", "x" * (cwp.DEFAULT_MIN_WALL_CHARS + 1))])
    out = _census(tmp_path)
    assert out["one_wall"] == 1


def test_negative_control_exercise_prompt_is_not_a_wall(tmp_path):
    """Controle negatif 1 : un enonce « ## Exercice 1 » est exclu (derogation #17777)."""
    body = "## Exercice 1\n" + "x" * (cwp.DEFAULT_MIN_WALL_CHARS + 1)
    _write_nb(tmp_path, "exercise.ipynb", [("markdown", body)])
    out = _census(tmp_path)
    assert out["one_wall"] == 0
    assert out["two_walls"] == 0


def test_negative_control_en_twin_is_excluded(tmp_path):
    """Controle negatif 2 : un jumeau « _en.ipynb » est hors perimetre."""
    long = "x" * (cwp.DEFAULT_MIN_WALL_CHARS + 1)
    _write_nb(tmp_path, "twin_en.ipynb", [("markdown", long)])
    out = _census(tmp_path)
    assert out["tracked"] == 0
    assert out["one_wall"] == 0


def test_at_threshold_is_not_a_wall(tmp_path):
    """4000 caracteres = au seuil, PAS un mur (« plus de 4000 » est strict)."""
    _write_nb(tmp_path, "exact.ipynb", [("markdown", "x" * cwp.DEFAULT_MIN_WALL_CHARS)])
    out = _census(tmp_path)
    assert out["one_wall"] == 0


def test_control_point_is_not_a_wall(tmp_path):
    """Une cellule « Point de controle » longue n'est pas un mur."""
    body = "## Point de contrôle\n" + "x" * (cwp.DEFAULT_MIN_WALL_CHARS + 1)
    _write_nb(tmp_path, "control.ipynb", [("markdown", body)])
    out = _census(tmp_path)
    assert out["one_wall"] == 0


def test_first_image_fraction_and_no_image(tmp_path):
    """Premiere image a 50 % du carnet ; un carnet sans image est signale."""
    half = 1000
    # 1000 car. de texte, puis une cellule markdown avec image, puis 1000 car.
    _write_nb(
        tmp_path,
        "img.ipynb",
        [
            ("markdown", "t" * half),
            ("markdown", "![fig](img.png)"),
            ("markdown", "u" * half),
        ],
    )
    _write_nb(tmp_path, "plain.ipynb", [("markdown", "t" * 2000)])
    out = _census(tmp_path)
    assert out["no_image"] == 1  # plain.ipynb
    # img.ipynb : premiere image a 1000/2001 ~ 0.4997, >= 0.40.
    assert out["first_image_at_threshold"] == 1


if __name__ == "__main__":
    raise SystemExit(pytest.main([__file__, "-v"]))
