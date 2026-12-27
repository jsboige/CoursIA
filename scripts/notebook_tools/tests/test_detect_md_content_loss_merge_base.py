"""Regression #29309 : le garde compare a la BASE DE FUSION, pas a la pointe.

Le constat (issue #29309, PR #29216, run 46210293555 du 29/11 08:38Z) : le
garde ``No markdown content loss in changed notebooks`` rendait un
``LOST_NAV_LINKS`` BLOQUANT sur une PR qui ne touchait pas la ligne de
navigation. La cause : ``scan_notebook`` lisait le carnet de base dans le
blob de ``base_ref`` (la POINTE de ``main``), pas dans la base de fusion.
Sur une branche en retard, tout ce que ``main`` a gagne depuis le point de
branchement passait pour une perte de la PR.

Les deux sens sont pins ici, dans un depot git reel :

  - une branche partie AVANT l'ajout d'un lien sur ``main`` ne doit produire
    AUCUN ``LOST_NAV_LINKS`` (le gain de ``main` n'est pas une perte) ;
  - une branche qui retire elle-meme le lien doit en produire UN (le garde
    ne doit pas devenir aveugle).

Le test de discrimination (`test_le_scenario_est_discriminant`) prouve que le
premier scenario n'est pas vide : la pointe de ``main`` porte bien le lien
que la tete ne porte pas.
"""

from __future__ import annotations

import json
import subprocess
import sys
from pathlib import Path

import pytest

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
import detect_md_content_loss as dml  # noqa: E402


NB = "Series/Nav-01.ipynb"
TARGET = "Series/Nav-02.ipynb"

# Cellule de navigation assez longue pour que le retrait d'un lien ne passe
# pas sous le seuil de troncature (le scenario doit isoler la perte de lien).
FILLER = "Texte de navigation explicite. " * 20
BODY = "## Corps\n\n" + ("Contenu pedagogique substantiel. " * 20)


def _nb_source(with_link: bool) -> str:
    link = "- [Serie 02](Nav-02.ipynb)\n" if with_link else "- (aucun lien)\n"
    cells = [
        "## Navigation\n\n" + link + "\n" + FILLER,
        BODY,
    ]
    payload = {
        "cells": [{"cell_type": "markdown", "source": c, "metadata": {}}
                  for c in cells],
        "metadata": {},
        "nbformat": 4,
        "nbformat_minor": 5,
    }
    return json.dumps(payload, ensure_ascii=False, indent=1) + "\n"


def _git(repo: Path, *args: str) -> str:
    proc = subprocess.run(["git", *args], cwd=repo, capture_output=True,
                          text=True, check=False,
                          encoding="utf-8", errors="replace")
    if proc.returncode != 0:
        raise AssertionError(f"git {' '.join(args)} a echoue : {proc.stderr}")
    return proc.stdout.strip()


def _write(repo: Path, rel: str, content: str) -> None:
    path = repo / rel
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(content, encoding="utf-8")


def _commit(repo: Path, message: str) -> str:
    _git(repo, "add", "-A")
    _git(repo, "commit", "-m", message)
    return _git(repo, "rev-parse", "HEAD")


@pytest.fixture
def repo(tmp_path, monkeypatch):
    """Depot git minimal (`main` + une branche de travail), CWD = racine.

    Le detecteur lit ses blobs par ``git show <ref>:<chemin relatif>`` depuis
    le CWD du processus : le test DOIT donc travailler a la racine du depot
    avec un chemin RELATIF de carnet.
    """
    root = tmp_path / "repo"
    root.mkdir()
    try:
        _git(root, "init", "-b", "main")
    except AssertionError:  # git < 2.28 : pas d'option -b
        _git(root, "init")
        _git(root, "checkout", "-b", "main")
    _git(root, "config", "user.email", "test@example.invalid")
    _git(root, "config", "user.name", "Test")
    _git(root, "config", "commit.gpgsign", "false")
    monkeypatch.chdir(root)
    return root


def _lost_nav(result: dict) -> list[dict]:
    return [f for f in result["findings"] if f["kind"] == "LOST_NAV_LINKS"]


def test_branche_en_retard_ne_signale_pas_le_gain_de_main(repo):
    """Le lien ajoute sur `main` apres le branchement n'est pas une perte."""
    _write(repo, NB, _nb_source(with_link=False))
    _write(repo, TARGET, _nb_source(with_link=False))
    fork = _commit(repo, "A: carnet sans lien de navigation")

    # La branche part ici et ne touche pas le carnet.
    _git(repo, "checkout", "-b", "feature/late")

    # main avance : le lien vers 02 est ajoute APRES le branchement.
    _git(repo, "checkout", "main")
    _write(repo, NB, _nb_source(with_link=True))
    _commit(repo, "B: main ajoute le lien de navigation")

    result = dml.scan_notebook(Path(NB), "main", "feature/late")

    assert _lost_nav(result) == [], (
        "le gain de main sur une branche en retard ne doit pas etre signale "
        f"comme une perte (trouve: {_lost_nav(result)!r})")
    assert result["merge_base"] == fork, (
        "la base de comparaison doit etre le point de branchement")
    assert result["base_ref"] == "main"


def test_branche_qui_retire_le_lien_produit_un_finding(repo):
    """Le garde reste operant : une suppression de lien par la PR est signalee."""
    _write(repo, NB, _nb_source(with_link=True))
    _write(repo, TARGET, _nb_source(with_link=False))
    fork = _commit(repo, "A: carnet avec lien de navigation")

    # La branche retire elle-meme le lien.
    _git(repo, "checkout", "-b", "feature/drop")
    _write(repo, NB, _nb_source(with_link=False))
    _commit(repo, "C: la branche retire le lien de navigation")

    # main avance sur un AUTRE fichier : la branche est en retard.
    _git(repo, "checkout", "main")
    _write(repo, "Series/README.md", "# Serie\n")
    _commit(repo, "B: main avance sur un autre fichier")

    result = dml.scan_notebook(Path(NB), "main", "feature/drop")

    lost = _lost_nav(result)
    assert len(lost) == 1, (
        "le retrait d'un lien par la PR doit rester signale "
        f"(trouve: {result['findings']!r})")
    assert lost[0]["delta"] == 1
    assert any(t.endswith("Nav-02.ipynb") for t in lost[0]["lost_targets"])
    assert result["merge_base"] == fork


def test_le_scenario_est_discriminant_sur_la_pointe_de_main(repo):
    """Le scenario du premier test DISCRIMINE : la pointe porte le lien.

    Sans cette preuve, le vert du premier test pourrait venir d'un scenario
    qui ne declenche rien du tout (lien absent des deux cotes).
    """
    _write(repo, NB, _nb_source(with_link=False))
    _write(repo, TARGET, _nb_source(with_link=False))
    fork = _commit(repo, "A: carnet sans lien de navigation")

    _git(repo, "checkout", "-b", "feature/late")
    _git(repo, "checkout", "main")
    _write(repo, NB, _nb_source(with_link=True))
    _commit(repo, "B: main ajoute le lien de navigation")

    tip_map = (dml._collect_motifs(dml.read_notebook_at_ref(Path(NB), "main"))
               .get("nav_map") or {})
    fork_map = (dml._collect_motifs(dml.read_notebook_at_ref(Path(NB), fork))
                .get("nav_map") or {})

    assert any(t.endswith("Nav-02.ipynb") for t in tip_map), (
        "la pointe de main doit porter le lien (sinon le scenario ne "
        "discrimine pas)")
    assert not any(t.endswith("Nav-02.ipynb") for t in fork_map), (
        "le point de branchement ne doit pas porter le lien")


def test_merge_base_illisible_conserve_la_base_fournie(monkeypatch):
    """Un merge-base illisible ne doit pas DESARMER le garde (#29309).

    On compare alors a la base fournie -- le comportement d'avant, plus
    strict -- au lieu de ne comparer a rien.
    """
    calls = []

    def fake_run(cmd, **kwargs):
        calls.append(cmd)
        return subprocess.CompletedProcess(cmd, 128, "",
                                           "fatal: Could not read deadbeef")

    monkeypatch.setattr(subprocess, "run", fake_run)

    assert dml.resolve_base("origin/main", "abc123") == "origin/main"
    assert calls == [["git", "merge-base", "origin/main", "abc123"]]


def test_merge_base_sans_tete_explicite_utilise_head(monkeypatch):
    """Working tree : la tete lue est HEAD (le checkout de la CI)."""
    calls = []

    def fake_run(cmd, **kwargs):
        calls.append(cmd)
        return subprocess.CompletedProcess(cmd, 0, "deadbeef\n", "")

    monkeypatch.setattr(subprocess, "run", fake_run)

    assert dml.resolve_base("origin/main") == "deadbeef"
    assert calls == [["git", "merge-base", "origin/main", "HEAD"]]


def test_carnet_cree_par_main_apres_le_branchement_reste_compare(repo):
    """`main` cree le carnet apres le branchement : il ne doit pas passer
    pour un carnet NEUF (le carnetAbsent de la base de fusion ne doit pas
    desarmer la comparaison -- sinon la perte de couverture est silencieuse).
    """
    # La branche part d'un etat ou le carnet n'existe pas encore.
    _write(repo, "Series/README.md", "# Serie\n")
    fork = _commit(repo, "A: la serie n'a pas encore son carnet")

    # La branche cree le carnet, SANS le lien de navigation.
    _git(repo, "checkout", "-b", "feature/own-carnet")
    _write(repo, NB, _nb_source(with_link=False))
    _commit(repo, "C: la branche cree le carnet sans le lien")

    # main cree le carnet AVEC le lien, apres le branchement.
    _git(repo, "checkout", "main")
    _write(repo, NB, _nb_source(with_link=True))
    _write(repo, TARGET, _nb_source(with_link=False))
    _commit(repo, "B: main cree le carnet avec le lien")

    result = dml.scan_notebook(Path(NB), "main", "feature/own-carnet")

    assert not result.get("new_file"), (
        "le carnet present sur la pointe de main ne doit pas passer pour "
        "un carnet neuf")
    lost = _lost_nav(result)
    assert len(lost) == 1, (
        "la perte du lien par rapport a la version que la fusion reprend doit "
        f"rester signalee (trouve: {result['findings']!r})")
    assert result["merge_base"] == "main", (
        "la base de comparaison retombe sur la pointe de main quand le carnet "
        "y est absent de la base de fusion")
    assert fork
