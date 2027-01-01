#!/usr/bin/env python3
"""Tests de la construction de cible prefixe (#31801 livrable 3).

Le module `scripts/notebook_tools/nommage/rename_notebooks_plan.py` est PUR. Ces tests
couvrent `prefix_target` (cible `<P>-<NN><lettre>-<Titre>-<Noyau>` pour un index
nu ou decimal) et son integration dans `propose_table` sous `prefix_build` :
le filtre de serie c0337 est conserve, la lettre traverse, le majeur decimal
egal au dossier se retire, jamais de renumerotation ni de cible inventee.

Fichier NOUVEAU (tranche disjoncte de #32023, qui conteste les deux fichiers de
tests existants) : il n'importe pas l'organe `rename_notebooks`, seulement la
couche de PLAN -- les tests restent valides quel que soit l'etat de l'organe.
"""
from __future__ import annotations

import sys
from pathlib import Path

_OUTILS = Path(__file__).resolve().parent.parent
if str(_OUTILS) not in sys.path:
    sys.path.insert(0, str(_OUTILS))

from nommage import rename_notebooks_plan as plan  # noqa: E402


def _nb(kernelspec: str = "python3", cells: list | None = None) -> dict:
    """Un carnet minimal, deja charge."""
    return {
        "cells": cells or [],
        "nbformat": 4,
        "nbformat_minor": 5,
        "metadata": {"kernelspec": {"name": kernelspec,
                                    "display_name": kernelspec}},
    }


# ---------------------------------------------------------------------------
# prefix_target : la cible construite d'un index nu ou decimal
# ---------------------------------------------------------------------------

def test_prefix_target_index_nu_zero_pad():
    """Index nu `1-Titre` -> `MLC-01-Titre-Python` (zero-pad, jamais renumerote)."""
    assert plan.prefix_target("1-Titre.ipynb", "python", "MLC") \
        == "MLC-01-Titre-Python.ipynb"


def test_prefix_target_index_nu_deux_chiffres():
    """Index nu `11-Titre` -> `MLC-11-Titre-Python` (deja deux chiffres, inchange)."""
    assert plan.prefix_target("11-Titre.ipynb", "python", "MLC") \
        == "MLC-11-Titre-Python.ipynb"


def test_prefix_target_index_nu_trois_chiffres_non_tronque():
    """Index nu `100-Titre` -> `MLC-100-Titre-Python` (zero-pad ne tronque pas)."""
    assert plan.prefix_target("100-Titre.ipynb", "python", "MLC") \
        == "MLC-100-Titre-Python.ipynb"


def test_prefix_target_index_nu_separateur_underscore():
    """Index nu avec separateur `_` (`22_Evaluating`, cf canon) ->
    `MLC-22-Evaluating-Python`."""
    assert plan.prefix_target("22_Evaluating.ipynb", "python", "MLC") \
        == "MLC-22-Evaluating-Python.ipynb"


def test_prefix_target_decimal_majeur_egale_dossier():
    """Index decimal `2.11-Titre`, dossier 2 -> majeur retire -> `MLC-11-Titre-Python`."""
    assert plan.prefix_target("2.11-Titre.ipynb", "python", "MLC", dossier=2) \
        == "MLC-11-Titre-Python.ipynb"


def test_prefix_target_decimal_lettre_traverse():
    """`2.9b-GenEFT`, dossier 2 -> lettre b traverse -> `MLC-09b-GenEFT-Python`."""
    assert plan.prefix_target("2.9b-GenEFT-Theorie-Effective.ipynb", "python", "MLC",
                              dossier=2) \
        == "MLC-09b-GenEFT-Theorie-Effective-Python.ipynb"


def test_prefix_target_decimal_majeur_diffrent_dossier():
    """`3.11-Titre`, dossier 2 -> majeur != dossier -> None (index inter-dossiers)."""
    assert plan.prefix_target("3.11-Titre.ipynb", "python", "MLC", dossier=2) is None


def test_prefix_target_decimal_sans_dossier():
    """`2.11-Titre`, dossier inconnu -> None (pas de majeure sur pour retirer)."""
    assert plan.prefix_target("2.11-Titre.ipynb", "python", "MLC") is None


def test_prefix_target_n_prefixe_pas_construit():
    """Stem deja prefixe de serie (`ML-7-Titre`) : pas un index nu -> None."""
    assert plan.prefix_target("ML-7-Titre.ipynb", "python", "MLC") is None


def test_prefix_target_hors_index():
    """Stem sans index en tete (`Titre.ipynb`) -> None."""
    assert plan.prefix_target("Titre.ipynb", "python", "MLC") is None


def test_prefix_target_suffixe_noyau_deja_present():
    """`2.11-X-Python.ipynb` -> suffixe retire puis reapplique (idempotent)."""
    assert plan.prefix_target("2.11-X-Python.ipynb", "python", "MLC", dossier=2) \
        == "MLC-11-X-Python.ipynb"


def test_prefix_target_garde_la_part():
    """`2.11-X-Part2.ipynb` -> la Part est conservee dans la cible."""
    assert plan.prefix_target("2.11-X-Part2.ipynb", "python", "MLC", dossier=2) \
        == "MLC-11-X-Part2-Python.ipynb"


def test_prefix_target_titre_vide_non_construit():
    """`2.11.ipynb` (pas de titre) -> None (rien a construire)."""
    assert plan.prefix_target("2.11.ipynb", "python", "MLC", dossier=2) is None


def test_prefix_target_noyau_csharp():
    """Suffixe de noyau CSharp : `2.8-X.ipynb`, dossier 2 -> `MLC-08-X-CSharp`."""
    assert plan.prefix_target("2.8-X.ipynb", "csharp", "MLC", dossier=2) \
        == "MLC-08-X-CSharp.ipynb"


# ---------------------------------------------------------------------------
# propose_table sous prefix_build : integration + filtre c0337 conserve
# ---------------------------------------------------------------------------

def _table_build(entries: list, prefix: str = "MLC",
                 dossier: int | None = 2) -> str:
    return plan.propose_table(entries, prefix=prefix, prefix_build=True,
                              dossier=dossier)


def test_propose_table_prefix_build_construit_decimal():
    table = _table_build(
        [plan.NotebookEntry("02-ML-Cours/2.11-Regularisation.ipynb", _nb())])
    assert "RENOMMAGE" in table
    assert "MLC-11-Regularisation-Python.ipynb" in table


def test_propose_table_prefix_build_construit_nu():
    table = _table_build(
        [plan.NotebookEntry("02-ML-Cours/1-Workflow.ipynb", _nb())])
    assert "MLC-01-Workflow-Python.ipynb" in table


def test_propose_table_prefix_build_conserve_filtre_serie_differente():
    """Un stem d'AUTRE serie (`PyDS-3-X`) reste filtree, jamais re-prefixe."""
    table = _table_build(
        [plan.NotebookEntry("02-ML-Cours/PyDS-3-X.ipynb", _nb())])
    assert "PyDS-03-X" not in table
    assert "MLC-" not in table


def test_propose_table_prefix_build_desactive_filtre_c0337():
    """prefix_build=False (defaut) : les index nus/decimaux restent filtres."""
    table = plan.propose_table(
        [plan.NotebookEntry("02-ML-Cours/2.11-Regularisation.ipynb", _nb())],
        prefix="MLC")
    assert "MLC-11" not in table


def test_propose_table_prefix_build_conforme_inchange():
    """Un carnet deja `MLC-01-...` reste CONFORME (passé par le chemin normal)."""
    table = _table_build(
        [plan.NotebookEntry("02-ML-Cours/MLC-01-Workflow-Python.ipynb", _nb())])
    assert "CONFORME" in table


def test_propose_table_prefix_build_collision():
    """Deux cibles construites identiques -> la seconde est A TRANCHER."""
    table = _table_build([
        plan.NotebookEntry("02-ML-Cours/2.8-X.ipynb", _nb()),
        plan.NotebookEntry("02-ML-Cours/8-X.ipynb", _nb()),
    ])
    assert "collision avec" in table


def test_propose_table_prefix_build_lean_claim_filtre():
    """Un stem `-Lean` sous noyau python sans preuve reste filtree (non construit)."""
    table = _table_build(
        [plan.NotebookEntry("02-ML-Cours/2.11-X-Lean.ipynb", _nb())])
    assert "MLC-11-X-Python" not in table


def test_propose_table_prefix_build_cible_non_canonique():
    """Un titre portant un noyau en infixe -> A TRANCHER (cible non canonique)."""
    table = _table_build(
        [plan.NotebookEntry("02-ML-Cours/2.11-Lean-X.ipynb", _nb())])
    assert "A TRANCHER" in table