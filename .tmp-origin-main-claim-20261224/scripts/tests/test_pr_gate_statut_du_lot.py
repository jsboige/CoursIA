#!/usr/bin/env python3
"""Temoignage du point 2 de #33864 -- qui a pose le statut du lot.

La porte (`scripts/pr_gate.py`) lit le statut `Lot (tests mutualises)` que le
lot de PRs pose sur une tete. Tout jeton du depot peut poser un statut de ce
nom : seul celui du COORDINATEUR fait foi -- c'est le controle que
`scripts/ci/lot_reel.py::statut_du_lot` applique deja, sur la meme surface.

Ce que ce fichier atteste, c'est la selection : la liste `/statuses` est
rendue de la plus recente a la plus ancienne, et un statut du meme contexte
pose par un tiers ne doit pas ecraser l'attribution du coordinateur. Avant le
correctif, le code retenait le PREMIER statut du contexte, quel que soit son
auteur : un tiers poster plus tot rendait le lot vert du coordinateur
incredite, et la porte bloquait sur des jambes annulees que le lot avait
mesurees.

Fail-CLOSED conserve : sans statut pose par le coordinateur, le check reste
SANS auteur, et `matrix_legs.lot_credible` ne le credite pas.

Run: python -m pytest scripts/tests/test_pr_gate_statut_du_lot.py
"""
from __future__ import annotations

import sys
from pathlib import Path

import pytest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "ci"))

import matrix_legs  # noqa: E402
import pr_gate  # noqa: E402

CONTEXTE = matrix_legs.CONTEXTE_DU_LOT
# La constante vit dans `matrix_legs` (source UNIQUE, #33984) : le temoin la
# lit la, pour que le rejeu contre l'ancien `pr_gate.py` echoue sur
# l'ASSERTION et non sur un symbole manquant.
COORDINATEUR = matrix_legs.COORDINATEUR


def _statut(context: str, login: str, state: str = "success") -> dict:
    """Un statut de commit, comme `GET /commits/<sha>/statuses` le rend."""
    return {"context": context, "state": state, "creator": {"login": login}}


def _check(nom: str = CONTEXTE) -> list[dict]:
    return [{"name": nom, "status": "completed", "conclusion": "success"}]


def _attribuer(monkeypatch, statuts):
    monkeypatch.setattr(pr_gate, "_gh_api", lambda *_args, **_kwargs: statuts)
    checks = _check()
    pr_gate._attribuer_le_statut_du_lot(checks, "jsboige/CoursIA", "abc123")
    return checks[0]


def test_le_tiers_plus_recent_ne_masque_pas_le_coordinateur(monkeypatch):
    """Le cas que le correctif ferme.

    Un tiers pose un statut du meme contexte, plus recemment que le
    coordinateur. La liste est rendue du plus recent au plus ancien : le code
    d'avant retenait le statut du TIER, et le lot vert du coordinateur
    n'etait pas credite.
    """
    check = _attribuer(monkeypatch, [
        _statut(CONTEXTE, "un-tiers"),
        _statut(CONTEXTE, COORDINATEUR),
    ])
    assert check["auteur"] == COORDINATEUR
    assert matrix_legs.lot_credible(check)


def test_sans_statut_du_coordinateur_le_check_reste_sans_auteur(monkeypatch):
    """Fail-CLOSED : seul un tiers a parle, le check n'est pas credite."""
    check = _attribuer(monkeypatch, [_statut(CONTEXTE, "un-tiers")])
    assert "auteur" not in check or check["auteur"] is None
    assert not matrix_legs.lot_credible(check)


def test_un_lot_rouge_du_coordinateur_nest_pas_credite(monkeypatch):
    """Le dernier statut du coordinateur fait foi, meme en echec.

    Un tiers a pose un vert apres : il ne remplace pas le rouge du
    coordinateur, et rien n'est credite.
    """
    check = _attribuer(monkeypatch, [
        _statut(CONTEXTE, "un-tiers"),
        _statut(CONTEXTE, COORDINATEUR, state="failure"),
    ])
    assert "auteur" not in check or check["auteur"] is None
    assert not matrix_legs.lot_credible(check)


def test_le_plus_recent_des_statuts_du_coordinateur_est_retenu(monkeypatch):
    """Deux statuts du coordinateur : le plus recent gagne.

    La liste est rendue du plus recent au plus ancien : le lot rejoue pose un
    second statut, et c'est le DERNIER qui parle -- ici un vert, qui annule le
    rouge plus ancien.
    """
    check = _attribuer(monkeypatch, [
        _statut(CONTEXTE, COORDINATEUR),
        _statut(CONTEXTE, COORDINATEUR, state="failure"),
    ])
    assert check["auteur"] == COORDINATEUR
    assert matrix_legs.lot_credible(check)


def test_une_liste_illisible_laisse_le_check_sans_auteur(monkeypatch):
    """Fail-CLOSED : une liste illisible n'attribue personne."""
    check = _attribuer(monkeypatch, {"message": "rate limite"})
    assert "auteur" not in check or check["auteur"] is None
    assert not matrix_legs.lot_credible(check)


def test_un_autre_contexte_ne_leve_pas_le_coordinateur(monkeypatch):
    """Un statut du coordinateur sur un AUTRE contexte ne vaut rien ici."""
    check = _attribuer(monkeypatch, [_statut("Autre contexte", COORDINATEUR)])
    assert "auteur" not in check or check["auteur"] is None
    assert not matrix_legs.lot_credible(check)


def test_seul_le_check_du_lot_recoit_un_auteur(monkeypatch):
    """Les autres checks de la tete restent sans auteur."""
    monkeypatch.setattr(
        pr_gate, "_gh_api", lambda *_args, **_kwargs: [_statut(CONTEXTE, COORDINATEUR)]
    )
    checks = _check() + [{"name": "PR gate", "status": "completed", "conclusion": "success"}]
    pr_gate._attribuer_le_statut_du_lot(checks, "jsboige/CoursIA", "abc123")
    assert checks[0]["auteur"] == COORDINATEUR
    assert "auteur" not in checks[1]


if __name__ == "__main__":
    sys.exit(pytest.main([__file__, "-v"]))
