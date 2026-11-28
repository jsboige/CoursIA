"""Tests for scripts/notebook_tools/check_prose_walls.py (#29036).

Ce que ce fichier pinle
------------------------
1. **Le mur** -- une cellule markdown de plus de 4000 caracteres est un mur ;
   4000 exactement ne l'est pas ; une cellule de code n'en est jamais un.
2. **La derogation #17777** -- un enonce d'exercice (`## Exercice`) n'est pas
   un mur, mais un titre d'exercice qui n'ouvre PAS la cellule n'enleve pas le
   statut de mur a cette cellule.
3. **Le corpus** -- les `_archive/`, `_output/`, `.ipynb_checkpoints/`,
   `*_output.ipynb` et jumeaux `_en.ipynb` sont exclus ; seuls les fichiers
   **suivis** sont lus.
4. **Les trois mesures** -- le volume compte toutes les cellules, la figure est
   une **sortie** `image/*` (pas une image markdown) et sa position est
   l'indice de la cellule divise par le nombre de cellules.

Ce que ce fichier ne pinle pas
-------------------------------
Les comptes du corpus : ils evoluent avec le corpus (le census du constat de
#29036 est rejouable par l'organe lui-meme, `--ref <commit>`).
"""
from __future__ import annotations

import json
import subprocess
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
import check_prose_walls as organ  # noqa: E402

REPO_ROOT = Path(__file__).resolve().parents[3]


def md(source: str) -> dict:
    """Cellule markdown synthetique."""
    return {"cell_type": "markdown", "source": source.splitlines(True)}


def code(source: str) -> dict:
    """Cellule de code synthetique."""
    return {"cell_type": "code", "source": source.splitlines(True),
            "outputs": [], "execution_count": None}


def image_cell() -> dict:
    """Cellule de code portant une sortie image (PNG)."""
    cell = code("plot()")
    cell["outputs"] = [{"output_type": "display_data",
                        "data": {"image/png": "iVBORw0KGgo="}}]
    return cell


def notebook(cells: list) -> dict:
    """Carnet synthetique."""
    return {"cells": cells, "metadata": {}, "nbformat": 4, "nbformat_minor": 5}


# ---------------------------------------------------------------------------
# 1. Le mur de prose
# ---------------------------------------------------------------------------


def test_cellule_de_4001_caracteres_est_un_mur():
    """Le seuil du constat : plus de 4000 caracteres de source markdown."""
    metrics = organ.measure(notebook([md("x" * 4001)]))
    assert metrics["wall_count"] == 1
    assert metrics["walls"][0]["chars"] == 4001


def test_cellule_de_4000_caracteres_nest_pas_un_mur():
    """Le seuil est strict : 4000 exactement reste sous la borne."""
    assert organ.measure(notebook([md("y" * 4000)]))["wall_count"] == 0


def test_cellule_de_code_nest_jamais_un_mur():
    """Un mur de prose est une cellule MARKDOWN."""
    assert organ.measure(notebook([code("z" * 5000)]))["wall_count"] == 0


# ---------------------------------------------------------------------------
# 2. La derogation des enonces d'exercice (#17777)
# ---------------------------------------------------------------------------


def test_enonce_d_exercice_est_exempt():
    """`## Exercice` en tete de cellule : pas un mur."""
    assert organ.measure(
        notebook([md("## Exercice 3\n\n" + "x" * 4001)]))["wall_count"] == 0


def test_enonce_d_exercice_sans_numero_est_exempt():
    """La derogation ne demande pas de numero d'exercice."""
    assert organ.measure(
        notebook([md("## Exercice\n\n" + "x" * 4001)]))["wall_count"] == 0


def test_exercice_non_en_tete_laisse_le_mur():
    """Un titre d'exercice au milieu de la cellule n'exempte pas la cellule."""
    source = "## A retenir\n\n" + "x" * 4001 + "\n\n## Exercice 1\n"
    assert organ.measure(notebook([md(source)]))["wall_count"] == 1


def test_titre_exercices_au_pluriel_nest_pas_exempt():
    """`## Exercices` est un bloc d'exercices, pas un enonce : le mur reste."""
    assert organ.measure(
        notebook([md("## Exercices\n\n" + "x" * 4001)]))["wall_count"] == 1


# ---------------------------------------------------------------------------
# 3. Le corpus
# ---------------------------------------------------------------------------


def test_exclusions_du_corpus():
    """Archives, sorties, points de controle et jumeaux `_en` sont exclus."""
    assert organ.is_excluded("Serie/Foo_en.ipynb")
    assert organ.is_excluded("Serie/Foo_output.ipynb")
    assert organ.is_excluded("Serie/_archive/Foo.ipynb")
    assert organ.is_excluded("Serie/_output/Foo.ipynb")
    assert organ.is_excluded("Serie/.ipynb_checkpoints/Foo-checkpoint.ipynb")
    assert not organ.is_excluded("Serie/Foo.ipynb")


def _git(repo: Path, *args: str) -> None:
    subprocess.run(["git", "-C", str(repo), *args], check=True,
                   capture_output=True)


def _init_repo(repo: Path) -> None:
    repo.mkdir(parents=True, exist_ok=True)
    _git(repo, "init", "-q")
    _git(repo, "config", "user.email", "test@local.invalid")
    _git(repo, "config", "user.name", "test")


def _write_notebook(path: Path, nb: dict) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(nb), encoding="utf-8")


def test_le_census_ne_lit_que_les_fichiers_suivis(tmp_path: Path):
    """Un carnet non suivi n'entre pas dans le census ; un `_en` non plus."""
    repo = tmp_path / "clone"
    _init_repo(repo)
    root = "MyIA.AI.Notebooks"
    long_text = "x" * 4001
    _write_notebook(repo / root / "Serie" / "Mur.ipynb",
                    notebook([md(long_text)] * 16))
    _write_notebook(repo / root / "Serie" / "Mur_en.ipynb",
                    notebook([md(long_text)] * 16))
    _write_notebook(repo / root / "Serie" / "Jumeau.ipynb",
                    notebook([md("court")]))
    _git(repo, "add", "-A")
    _git(repo, "commit", "-q", "-m", "init")
    # Hors suivi : ne doit pas etre lu.
    _write_notebook(repo / root / "Serie" / "NonSuivi.ipynb",
                    notebook([md(long_text)] * 16))

    result = organ.census(root=root, repo_root=str(repo))
    counts = result["counts"]
    assert counts["tracked"] == 3          # les trois fichiers SUIVIS
    assert counts["excluded"] == 1         # le jumeau `_en`
    assert counts["read"] == 2             # Mur + Jumeau
    assert counts["min_cells"] == 1        # Mur (16 cellules) ; Jumeau en a 1
    assert counts["one_wall"] == 1
    assert counts["two_walls"] == 1
    assert [item["path"] for item in result["two_walls_and_volume"]] == [
        "MyIA.AI.Notebooks/Serie/Mur.ipynb"]
    assert "NonSuivi.ipynb" not in json.dumps(result, ensure_ascii=False)


# ---------------------------------------------------------------------------
# 4. Les trois mesures de l'Epic
# ---------------------------------------------------------------------------


def test_le_volume_compte_toutes_les_cellules():
    """Markdown + code : le volume est le total des caracteres de source."""
    metrics = organ.measure(notebook([md("a" * 30000), code("b" * 30000)]))
    assert metrics["volume"] == 60000


def test_une_image_markdown_nest_pas_une_figure():
    """La figure est une SORTIE image/* ; le markdown `![]()` n'en est pas une."""
    metrics = organ.measure(notebook([md("![schema](schema.png)"), code("x=1")]))
    assert metrics["first_image"] is None
    assert metrics["position"] is None


def test_une_sortie_image_est_une_figure():
    """Une sortie `image/png` porte la figure."""
    metrics = organ.measure(notebook([code("x=1"), image_cell()]))
    assert metrics["first_image"] == 1


def test_la_position_est_l_indice_divise_par_le_nombre_de_cellules():
    """Position = indice de la premiere figure / nombre de cellules."""
    cells = [code("c%d" % i) for i in range(8)] + [image_cell()]
    metrics = organ.measure(notebook(cells))
    assert metrics["first_image"] == 8
    assert round(metrics["position"], 3) == 0.889


# ---------------------------------------------------------------------------
# 5. Le controle interne
# ---------------------------------------------------------------------------


def test_self_test_passes():
    """Le controle interne de l'organe passe."""
    assert organ.self_test() == 0
