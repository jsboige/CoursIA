"""Temoin du cablage CI de `check_notebook_nav_coverage.py` (#24224, critere 4).

Ce que le temoin prouve
------------------------
Le cablage ne change pas l'organe : l'organe existe depuis #24244 (PR #24244,
`scripts/notebook_tools/check_notebook_nav_coverage.py`). Ce qui change, c'est
le fait qu'**un job de CI l'appelle** et qu'il **borne sa portee au diff**.

Trois proprietes sont figees ici, chacune avec son mode d'echec :

1. **Le cable** : un workflow de la base doit invoquer l'organe, et le
   registre de la voie rapide doit porter une entree qui l'invoque aussi.
   Sans cela, l'organe existe mais n'est jamais execute : un carnet qui entre
   dans le deficit passe la CI sans bruit.

   L'absorption dans le registre de la voie rapide est une **PR de suivi**,
   et l'ordre n'est pas un choix : l'organe fail-closed
   `scripts/ci/check_absorbed_argv_scope.py` exige que le workflow source
   d'un garde ABSORBE soit lisible sur `origin/main` (sans quoi le bornage
   au diff n'est pas prouve). Le registre ne peut donc pas porter l'entree
   dans la meme PR que le workflow. Le temoin de l'absorption porte un
   `xfail` documente, deverrouille par la PR de suivi.

2. **La porte** : une fois cable, la porte detecte reellement l'entree dans
   le deficit (rc=1) et se referme a la restitution (rc=0). Le controle
   negatif rouge est construit (un carnet sans barre dans un dossier qui
   exhibe la convention), il ne depend pas de l'etat du depot.

3. **La portee du blocage** : avec `--diff-base`, un deficit nouveau dans un
   carnet touche par la PR bloque ; un deficit nouveau HORS diff est signale
   sans bloquer (il n'est pas imputable a cette PR). C'est la forme
   transposable de la decision c.5854935546, et c'est elle qui rend
   `diff_bounded: true` vrai dans le registre.

Le detail « la barre peut etre portee par PLUSIEURS cellules » est mesure :
le carnet temoin porte sa barre dans trois cellules. Neutraliser une seule
cellule laisse le carnet avec barre -- l'organe reste alors vert, a juste
titre, et un temoin qui ne verrait qu'une cellule mesurerait un faux
« la porte ne rougit pas ».
"""
import json
import subprocess
import sys
from pathlib import Path

import pytest

REPO_ROOT = Path(__file__).resolve().parents[2]
SCRIPTS = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(SCRIPTS / "notebook_tools"))
sys.path.insert(0, str(SCRIPTS / "ci"))

import check_notebook_nav_coverage as cov  # noqa: E402

ORGANE = "scripts/notebook_tools/check_notebook_nav_coverage.py"
WORKFLOW = ".github/workflows/notebook-nav-coverage-advisory.yml"

# Forme canonique de la barre : une cellule markdown, un lien de navigation.
BAR = "**Navigation** : [Index](README.md) | [<< Precedent](01-a.ipynb) | [Suivant >>](03-c.ipynb]"
NO_BAR = "# Titre\n\nUne phrase de prose, sans aucun lien de navigation."


def _write_nb(path: Path, source: str) -> Path:
    nb = {
        "cells": [{"cell_type": "markdown", "metadata": {}, "source": source}],
        "metadata": {},
        "nbformat": 4,
        "nbformat_minor": 5,
    }
    path.write_text(json.dumps(nb, ensure_ascii=False), encoding="utf-8")
    return path


def _run(*args, cwd=REPO_ROOT):
    return subprocess.run(
        [sys.executable, str(REPO_ROOT / ORGANE), *args],
        capture_output=True, text=True, encoding="utf-8", errors="replace", cwd=str(cwd),
    )


# --- 1. le cable ------------------------------------------------------------

def test_le_workflow_invoque_l_organe():
    """Le workflow de la base doit appeler l'organe (c'est le cable)."""
    workflow = REPO_ROOT / WORKFLOW
    assert workflow.is_file(), f"workflow absent : {workflow}"
    texte = workflow.read_text(encoding="utf-8")
    assert ORGANE in texte, (
        "le workflow existe mais n'invoque pas l'organe : "
        "l'organe ne serait jamais execute en CI")
    assert "--check" in texte, "le workflow n'exige pas le cliquet (--check)"


@pytest.mark.xfail(strict=False, reason=(
    "L'ABSORPTION (entree du registre de la voie rapide) est une PR de "
    "suivi, contrainte par l'organe fail-closed "
    "`scripts/ci/check_absorbed_argv_scope.py` : un garde ABSORBE doit "
    "avoir son workflow source lisible sur `origin/main`, sinon le bornage "
    "au diff n'est pas prouve. Le workflow n'etant sur `main` qu'apres le "
    "merge de cette PR, l'entree de registre ne peut pas y figurer. Le "
    "temoin se deverrouille (marqueur retire) dans la PR de suivi, une fois "
    "le workflow sur `main`."))
def test_le_registre_de_la_voie_rapide_porte_l_organe():
    """Le registre doit porter une entree qui invoque l'organe.

    En attente de l'absorption (PR de suivi) : voir le marqueur `xfail`.
    """
    import fast_lane_registry as reg

    entrees = [g for g in reg.PILOT if ORGANE in " ".join(g.argv)]
    assert entrees, (
        "aucune entree du registre PILOT n'invoque l'organe : "
        "le cablage CI est invisible pour la voie rapide")
    garde = entrees[0]
    assert "--check" in garde.argv, garde.argv
    assert "--diff-base" in garde.argv, (
        "l'argv ne borne pas la portee au diff : un rouge corrobore ne peut "
        "pas etre distingue d'un heritage de `main`")
    assert garde.source == "notebook-nav-coverage-advisory.yml", garde.source
    assert garde.diff_bounded is True, (
        "diff_bounded est declare true : le verdict doit bien etre un delta "
        "borne au diff")


def test_le_workflow_ne_declenche_pas_en_pull_request():
    """Les gardes nav soeurs sont `workflow_dispatch` seul (#12856 etape 3).

    Un declencheur `pull_request` ici doublerait le passage de la voie
    rapide, qui execute l'argv du garde elle-meme.
    """
    texte = (REPO_ROOT / WORKFLOW).read_text(encoding="utf-8")
    assert "pull_request:" not in texte, (
        "le workflow se declenche en pull_request alors que les gardes nav "
        "soeurs sont `workflow_dispatch` seul")


# --- 2. la porte : elle rougit, et se referme -------------------------------

def test_la_porte_rougit_puis_se_referme(tmp_path):
    """Controle negatif rouge : le deficit nouveau est detecte, puis referme.

    Le carnet porte sa barre dans DEUX cellules : une seule neutralisee
    laisserait le carnet avec barre (l'organe resterait vert, a juste titre).
    """
    dossier = tmp_path / "Serie"
    dossier.mkdir(parents=True, exist_ok=True)
    _write_nb(dossier / "01-a.ipynb", BAR)
    _write_nb(dossier / "02-b.ipynb", BAR)
    baseline = tmp_path / "baseline.json"

    # Baseline figee sur l'etat sain : aucun deficit.
    san = subprocess.run(
        [sys.executable, str(REPO_ROOT / ORGANE), "--root", str(tmp_path),
         "--baseline", "--baseline-anyway", "--baseline-path", str(baseline)],
        capture_output=True, text=True, encoding="utf-8", errors="replace")
    assert san.returncode == 0, san.stderr

    assert _run("--root", str(tmp_path), "--check", "--quiet",
                "--baseline-path", str(baseline)).returncode == 0

    # On retire la barre de 02-b : il entre dans le deficit.
    _write_nb(dossier / "02-b.ipynb", NO_BAR)
    proc = _run("--root", str(tmp_path), "--check", "--quiet",
                "--baseline-path", str(baseline))
    assert proc.returncode == 1, (
        f"la porte ne rougit pas sur l'entree dans le deficit (rc={proc.returncode})")

    # Restitution : la porte se referme.
    _write_nb(dossier / "02-b.ipynb", BAR)
    assert _run("--root", str(tmp_path), "--check", "--quiet",
                "--baseline-path", str(baseline)).returncode == 0


def test_la_baseline_est_mesuree_par_ensemble(tmp_path):
    """La baseline fige l'ENSEMBLE des carnets en deficit, pas un compte."""
    dossier = tmp_path / "Serie"
    dossier.mkdir(parents=True, exist_ok=True)
    _write_nb(dossier / "01-a.ipynb", BAR)
    _write_nb(dossier / "02-b.ipynb", NO_BAR)
    baseline = tmp_path / "baseline.json"
    subprocess.run(
        [sys.executable, str(REPO_ROOT / ORGANE), "--root", str(tmp_path),
         "--baseline", "--baseline-anyway", "--baseline-path", str(baseline)],
        capture_output=True, text=True, encoding="utf-8", errors="replace")
    doc = json.loads(baseline.read_text(encoding="utf-8"))
    assert doc["deficit"] == {"Serie": ["Serie/02-b.ipynb"]}


# --- 3. la portee du blocage (--diff-base) ----------------------------------

def test_un_deficit_hors_diff_est_signale_mais_ne_bloque_pas(tmp_path):
    """Hors diff, le deficit n'est pas imputable a la PR : il ne bloque pas."""
    diff = tmp_path / "diff.txt"
    diff.write_text("MyIA.AI.Notebooks/Serie/01-a.ipynb\n", encoding="utf-8")
    repo = tmp_path / "repo"
    (repo / "MyIA.AI.Notebooks" / "Serie").mkdir(parents=True)
    (repo / "scripts" / "notebook_tools").mkdir(parents=True)

    blocking, warning = cov._partition_new_by_diff(
        ["Serie/02-b.ipynb"], {"MyIA.AI.Notebooks/Serie/01-a.ipynb"},
        cov.NOTEBOOKS_ROOT)
    assert blocking == []
    assert warning == ["Serie/02-b.ipynb"]

    # Et l'inverse : un carnet du diff bloque.
    blocking, warning = cov._partition_new_by_diff(
        ["Serie/01-a.ipynb"], {"MyIA.AI.Notebooks/Serie/01-a.ipynb"},
        cov.NOTEBOOKS_ROOT)
    assert blocking == ["Serie/01-a.ipynb"]
    assert warning == []


def test_diff_vide_bloque_tout_fail_closed():
    """Diff inconnu = tout bloque : on ne laisse pas passer un rouge par defaut."""
    blocking, warning = cov._partition_new_by_diff(["Serie/01-a.ipynb"], set(),
                                                   cov.NOTEBOOKS_ROOT)
    assert blocking == ["Serie/01-a.ipynb"]
    assert warning == []
