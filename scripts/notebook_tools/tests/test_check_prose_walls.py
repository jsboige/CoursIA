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


def test_strata_order_and_fenced_heading() -> None:
    cells = [{"cell_type": "markdown", "source": "## Annexe A\n```\n## Introduction\n```\n## Introduction"}]
    headings = cwp.strata(cells)
    assert [h["kind"] for h in headings] == ["annexe", "principal"]
    assert len(cwp.strata_inversions(headings)) == 1


def test_delta_real_git(tmp_path: Path) -> None:
    import subprocess

    def git(*args: str) -> str:
        return subprocess.run(["git", *args], cwd=tmp_path, check=True,
                              capture_output=True, text=True,
                              encoding="utf-8", errors="replace").stdout.strip()

    git("init")
    git("config", "user.email", "test@example.invalid")
    git("config", "user.name", "Test")
    _write_nb(tmp_path, "a.ipynb", [("markdown", "## Annexe A\n## Introduction")])
    git("add", ".")
    git("commit", "-m", "base")
    base = git("rev-parse", "HEAD")
    _write_nb(tmp_path, "a.ipynb", [("markdown", "## Introduction\n## Annexe A")])
    git("add", ".")
    git("commit", "-m", "head")
    result = cwp.delta(tmp_path, base, "HEAD", 4000)
    assert result["notebooks"][0]["change"]["inversions"] == -1
    assert result["strata_regression"] is False
    assert cwp.delta(tmp_path, "HEAD", "HEAD", 4000)["strata_regression"] is False
    _write_nb(tmp_path, "a.ipynb", [("markdown", "## Annexe A\n## Introduction")])
    git("add", ".")
    git("commit", "-m", "regression")
    result = cwp.delta(tmp_path, "HEAD~1", "HEAD", 4000)
    assert result["strata_regression"] is True
    assert result["notebooks"][0]["added_inversions"] == [
        {"before": "Annexe A", "after": "Introduction", "count": 1}
    ]


def test_census_strata_and_unmarked(tmp_path: Path) -> None:
    _write_nb(tmp_path, "inverted.ipynb", [("markdown", "## Annexe A\n## Introduction")])
    _write_nb(tmp_path, "normal.ipynb", [("markdown", "## Introduction\n## Annexe A")])
    _write_nb(tmp_path, "unknown.ipynb", [("markdown", "texte sans marqueur")])
    result = _census(tmp_path)
    assert result["strata_marked_notebooks"] == 2
    assert result["strata_unmarked_notebooks"] == 1
    assert result["strata_inversions"] == 1
    assert result["strata_inverted_notebooks"] == ["inverted.ipynb"]


def test_nested_results_are_not_principal() -> None:
    cells = [{"cell_type": "markdown", "source": (
        "## Approfondissement\n### Résultats\n#### Introduction\n"
        "## Annexe A\n### Résultats\n## Introduction"
    )}]
    headings = cwp.strata(cells)
    assert [h["kind"] for h in headings] == ["approfondissement", "annexe", "principal"]
    assert len(cwp.strata_inversions(headings)) == 2


def test_delta_cli_exit_codes(tmp_path: Path) -> None:
    import shutil
    import subprocess

    def git(*args: str) -> str:
        return subprocess.run(["git", *args], cwd=tmp_path, check=True,
                              capture_output=True, text=True,
                              encoding="utf-8", errors="replace").stdout.strip()

    git("init")
    git("config", "user.email", "test@example.invalid")
    git("config", "user.name", "Test")
    tool = tmp_path / "scripts" / "notebook_tools" / "check_prose_walls.py"
    tool.parent.mkdir(parents=True)
    shutil.copyfile(Path(cwp.__file__), tool)
    _write_nb(tmp_path, "a.ipynb", [("markdown", "## Introduction\n## Annexe A")])
    git("add", ".")
    git("commit", "-m", "base")
    base = git("rev-parse", "HEAD")
    _write_nb(tmp_path, "a.ipynb", [("markdown", "## Annexe A\n## Introduction")])
    git("add", "a.ipynb")
    git("commit", "-m", "regression")

    def cli(base_ref: str, head_ref: str) -> subprocess.CompletedProcess:
        return subprocess.run([sys.executable, str(tool), "--delta", "--base", base_ref,
                               "--head", head_ref], cwd=tmp_path, capture_output=True,
                              text=True, encoding="utf-8")

    positive = cli(base, "HEAD")
    assert positive.returncode == 1
    assert json.loads(positive.stdout)["strata_regression"] is True
    negative = cli("HEAD", "HEAD")
    assert negative.returncode == 0
    assert json.loads(negative.stdout)["strata_regression"] is False
    error = cli("missing-ref", "HEAD")
    assert error.returncode == 2
    assert "delta non mesuré" in error.stderr


def test_advisory_registration() -> None:
    import yaml

    path = Path(__file__).resolve().parents[2] / "ci/fast_lane_registry.d/tranche59.yaml"
    guards = yaml.safe_load(path.read_text(encoding="utf-8"))["guards"]
    guard = next(g for g in guards if g["name"] == "Prose strata delta advisory")
    assert guard["blocking"] is False
    assert guard["needs_base"] is True
    assert "**/*.ipynb" in guard["paths"]


if __name__ == "__main__":
    raise SystemExit(pytest.main([__file__, "-v"]))
