"""Tests de ``check_prose_walls.py`` (organe de l'Epic #18703, issue #29036).

Porte les controles positifs/negatifs de l'acceptance :
  - controle positif : une cellule markdown de 4001 caracteres est un mur ;
  - controle negatif 1 : un enonce « ## Exercice N » de meme taille ne l'est pas
    (derogation #17777) ;
  - controle negatif 2 : un jumeau ``_en`` est exclu du perimetre.

Les comptes portent sur les carnets d'au moins ``min_cells`` cellules (lignes
emboitees du constat) : les carnets de controle sont donc completes a 15
cellules par ``_padded``, sans quoi ils seraient hors population et leur
verdict ne dirait rien du critere teste.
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


def _padded(cells, n_cells: int = cwp.DEFAULT_MIN_CELLS):
    return cwp._padded(cells, n_cells)


def _census(root: Path, **overrides) -> dict:
    kwargs = dict(
        tracked_only=False,
        min_wall_chars=cwp.DEFAULT_MIN_WALL_CHARS,
        min_cells=cwp.DEFAULT_MIN_CELLS,
        image_threshold=cwp.DEFAULT_IMAGE_THRESHOLD,
        size_threshold=cwp.DEFAULT_SIZE_THRESHOLD,
    )
    kwargs.update(overrides)
    return cwp.census(root, **kwargs)


def test_positive_control_4001_chars_is_a_wall(tmp_path):
    """Controle positif : 4001 caracteres > seuil 4000 = un mur."""
    _write_nb(tmp_path, "positive.ipynb", _padded([("markdown", "x" * (cwp.DEFAULT_MIN_WALL_CHARS + 1))]))
    out = _census(tmp_path)
    assert out["one_wall"] == 1


def test_negative_control_exercise_prompt_is_not_a_wall(tmp_path):
    """Controle negatif 1 : un enonce « ## Exercice 1 » est exclu (derogation #17777)."""
    body = "## Exercice 1\n" + "x" * (cwp.DEFAULT_MIN_WALL_CHARS + 1)
    _write_nb(tmp_path, "exercise.ipynb", _padded([("markdown", body)]))
    out = _census(tmp_path)
    assert out["one_wall"] == 0
    assert out["two_walls"] == 0


def test_negative_control_en_twin_is_excluded(tmp_path):
    """Controle negatif 2 : un jumeau « _en.ipynb » est hors perimetre."""
    long = "x" * (cwp.DEFAULT_MIN_WALL_CHARS + 1)
    _write_nb(tmp_path, "twin_en.ipynb", _padded([("markdown", long)]))
    out = _census(tmp_path)
    assert out["tracked"] == 0
    assert out["one_wall"] == 0


def test_at_threshold_is_not_a_wall(tmp_path):
    """4000 caracteres = au seuil, PAS un mur (« plus de 4000 » est strict)."""
    _write_nb(tmp_path, "exact.ipynb", _padded([("markdown", "x" * cwp.DEFAULT_MIN_WALL_CHARS)]))
    out = _census(tmp_path)
    assert out["one_wall"] == 0


def test_control_point_is_not_a_wall(tmp_path):
    """Une cellule « Point de controle » longue n'est pas un mur."""
    body = "## Point de contrôle\n" + "x" * (cwp.DEFAULT_MIN_WALL_CHARS + 1)
    _write_nb(tmp_path, "control.ipynb", _padded([("markdown", body)]))
    out = _census(tmp_path)
    assert out["one_wall"] == 0


def test_first_image_fraction_and_no_image(tmp_path):
    """Premiere image a la cellule 7 sur 15 ; un carnet sans image est signale."""
    cells = [("markdown", "t")] * 7 + [("markdown", "![fig](img.png)")]
    _write_nb(tmp_path, "img.ipynb", _padded(cells))
    _write_nb(tmp_path, "plain.ipynb", _padded([("markdown", "t" * 2000)]))
    out = _census(tmp_path)
    assert out["no_image"] == 1  # plain.ipynb
    # img.ipynb : premiere image au rang 7/15 ~ 0.467, >= 0.40.
    assert out["first_image_at_threshold"] == 1


def test_image_position_cells_vs_chars(tmp_path):
    """Les deux bases divergent : rang de cellule 7/15, mais 7 car. sur ~10 000.

    Le constat se rejoue par rang de cellule (357 pour 356 au commit
    ``51513d8d3d03``, contre 365 par cumul de caracteres).
    """
    cells = ([("markdown", "t")] * 7 + [("markdown", "![fig](img.png)")]
             + [("code", "y" * 10000)])
    _write_nb(tmp_path, "late-by-rank.ipynb", _padded(cells))
    by_cells = _census(tmp_path)
    by_chars = _census(tmp_path, image_position="chars")
    assert by_cells["criteria"]["image_position"] == "cells"
    assert by_cells["first_image_at_threshold"] == 1
    assert by_chars["first_image_at_threshold"] == 0
    with pytest.raises(ValueError):
        _census(tmp_path, image_position="pixels")


def test_image_rank_threshold_is_zero_based_and_inclusive(tmp_path):
    """Rang 6 sur 15 = 0,40 exactement : compte ; rang 5 sur 15 = 0,33 : ne compte pas.

    Le rang se compte a partir de 0 et le seuil de 40 % est inclusif. Un rang
    compte a partir de 1 ferait entrer le rang 5 (6/15) ; un seuil strict ferait
    sortir le rang 6. La ligne « 1re image a 40 % ou plus » du constat (357 pour
    356) depend de ces deux conventions.
    """
    image = ("markdown", "![fig](img.png)")
    at_six, at_five = tmp_path / "rank6", tmp_path / "rank5"
    at_six.mkdir()
    at_five.mkdir()
    _write_nb(at_six, "rank6.ipynb", _padded([("markdown", "t")] * 6 + [image], 15))
    _write_nb(at_five, "rank5.ipynb", _padded([("markdown", "t")] * 5 + [image], 15))
    assert _census(at_six)["first_image_at_threshold"] == 1
    assert _census(at_five)["first_image_at_threshold"] == 0


def test_chars_base_excludes_the_image_cell(tmp_path):
    """En base caracteres, la cellule porteuse de l'image n'entre pas dans le cumul.

    Avant l'image : 3000 caracteres sur 10 075 (0,298, sous le seuil). En y
    ajoutant la cellule de l'image (2015 caracteres), le cumul passerait a
    5015 (0,498) et le carnet serait compte. Le temoin positif place 4100
    caracteres avant une image courte (0,447) : il compte.
    """
    flips, control = tmp_path / "flips", tmp_path / "control"
    flips.mkdir()
    control.mkdir()
    bulk = ("code", "c" * 5000)
    _write_nb(flips, "flips.ipynb", _padded(
        [("markdown", "a" * 3000), ("markdown", "![fig](img.png)" + "b" * 2000), bulk], 15))
    _write_nb(control, "control.ipynb", _padded(
        [("markdown", "a" * 4100), ("markdown", "![fig](img.png)"), bulk], 15))
    assert _census(flips, image_position="chars")["first_image_at_threshold"] == 0
    assert _census(control, image_position="chars")["first_image_at_threshold"] == 1


def test_population_is_min_cells(tmp_path):
    """Un carnet de 14 cellules est hors population ; a 15 cellules, il compte.

    Les deux tailles sont ecrites en litteral : tirees de la constante, elles
    suivraient une constante mutee et le test ne la verrait pas bouger.
    """
    wall = ("markdown", "x" * (cwp.DEFAULT_MIN_WALL_CHARS + 1))
    _write_nb(tmp_path, "fourteen.ipynb", _padded([wall], 14))
    out = _census(tmp_path)
    assert (out["read"], out["min_cells"], out["one_wall"], out["no_image"]) == (1, 0, 0, 0)
    _write_nb(tmp_path, "fifteen.ipynb", _padded([wall], 15))
    out = _census(tmp_path)
    assert (out["read"], out["min_cells"], out["one_wall"], out["no_image"]) == (2, 1, 1, 1)


def test_three_criteria_needs_two_walls(tmp_path):
    """« Trois criteres » prolonge « 2 murs+ » : un seul mur ne suffit pas."""
    wall = ("markdown", "x" * (cwp.DEFAULT_MIN_WALL_CHARS + 1))
    bulk = ("code", "y" * cwp.DEFAULT_SIZE_THRESHOLD)
    late_image = ("markdown", "![fig](img.png)")
    # Image au rang 10 sur 15 (0.667), taille > 60 000 : seul le nombre de murs varie.
    one = [wall, bulk] + [("markdown", "t")] * 8 + [late_image]
    two = [wall, wall, bulk] + [("markdown", "t")] * 7 + [late_image]
    _write_nb(tmp_path, "one-wall.ipynb", _padded(one))
    _write_nb(tmp_path, "two-walls.ipynb", _padded(two))
    out = _census(tmp_path)
    assert out["criteria"]["three_criteria_min_walls"] == 2
    assert out["first_image_at_threshold_and_size"] == 2
    assert out["three_criteria_notebooks"] == ["two-walls.ipynb"]


def test_census_at_ref_reads_blobs_not_worktree(tmp_path):
    """``ref`` mesure les blobs du commit, pas l'arbre de travail."""
    import subprocess

    def git(*args: str) -> str:
        return subprocess.run(["git", *args], cwd=tmp_path, check=True,
                              capture_output=True, text=True,
                              encoding="utf-8", errors="replace").stdout.strip()

    git("init")
    git("config", "user.email", "test@example.invalid")
    git("config", "user.name", "Test")
    wall = ("markdown", "x" * (cwp.DEFAULT_MIN_WALL_CHARS + 1))
    _write_nb(tmp_path, "a.ipynb", _padded([wall]))
    _write_nb(tmp_path, "a_en.ipynb", _padded([wall]))
    (tmp_path / "broken.ipynb").write_text("{", encoding="utf-8")
    git("add", ".")
    git("commit", "-m", "base")
    # L'arbre de travail diverge apres le commit : le mur disparait.
    _write_nb(tmp_path, "a.ipynb", _padded([("markdown", "court")]))
    at_ref = _census(tmp_path, ref="HEAD")
    worktree = _census(tmp_path)
    assert at_ref["ref"] == "HEAD"
    assert (at_ref["tracked"], at_ref["read"], at_ref["one_wall"]) == (2, 1, 1)
    assert worktree["one_wall"] == 0
    with pytest.raises(subprocess.CalledProcessError):
        _census(tmp_path, ref="missing-ref")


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
