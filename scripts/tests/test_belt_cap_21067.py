#!/usr/bin/env python3
"""Le cap par lane cible dans ``belt_queues.record`` (#21067).

Le troisieme refus de la repartition : un grain dont la charge en vol pour la
lane servie atteint le cap (K = 2 sur l'item, K = 4 sur la famille) n'entre
pas dans la file. Les quatre temoins portent chacun un piege mesure le 04/12,
celui qui ne se voit pas a la lecture :

1. un grain **hors tirage** n'a pas d'entree dans le belt -- l'item doit etre
   bati sur le numero de la FILE, sinon la cle << item >> s'eteint en silence
   exactement quand le cap doit mordre (un enchainement hors tapis) ;
2. un EPIC de **consolidation** est exempte, et le tapis rapide ne porte pas
   de labels mais un booleen ``consolidation`` : sans traduction, l'exemption
   serait aveugle sur cette source ;
3. **une seule passe reseau** pour toutes les lanes : le fetteur est memoise,
   et c'est le meme objet qui sert toutes les lanes ;
4. l'**etat** de la mesure est ecrit (``mesuree`` / ``partielle`` /
   ``non mesuree``) : le cap est fail-OPEN, un cap inactif ne doit pas se lire
   comme un cap respecte.

Aucun test n'appelle ``gh`` : ``charge_en_vol`` est remplace, et le fetteur
memoise est exerce sur un faux fetcheur.
"""
from __future__ import annotations

import sys
from datetime import datetime, timezone
from pathlib import Path

import pytest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "coordination"))

import belt_cap as bc  # noqa: E402
import belt_queues as bq  # noqa: E402

NOW = datetime(2026, 12, 7, 14, 0, tzinfo=timezone.utc)
LANE = "myia-po-2026:CoursIA"


def _assignment(lanes: dict[str, list[int]]) -> dict:
    return {"lanes": {lane: {"arc": "a", "queue": list(q)} for lane, q in lanes.items()}}


def test_un_grain_hors_tirage_mord_au_cap(monkeypatch):
    """Piege 1 : le grain n'est pas dans le belt, et le cap mord quand meme."""
    monkeypatch.setattr(bc.cap, "charge_en_vol",
                        lambda lane, now, prs, run=None, **k: {42: 5})
    belt = {"picks": []}  # #42 n'a AUCUNE entree dans le tirage
    with pytest.raises(ValueError) as exc:
        bq.record(_assignment({LANE: [42]}), belt, NOW, open_prs=None, avec_cap=True)
    assert "#42" in str(exc.value) or "42" in str(exc.value)


def test_un_epic_de_consolidation_est_exempte(monkeypatch):
    """Piege 2 : le tapis rapide porte `consolidation`, pas de labels."""
    monkeypatch.setattr(bc.cap, "charge_en_vol",
                        lambda lane, now, prs, run=None, **k: {7: 9})
    belt = {"grains": [{"numero": 7, "titre": "[consolidation] serie", "consolidation": True}]}
    resultat = bq.record(_assignment({LANE: [7]}), belt, NOW, open_prs=None, avec_cap=True)
    assert [q["number"] for q in resultat["lanes"][LANE]["queue"]] == [7]


def test_une_seule_passe_reseau_pour_toutes_les_lanes(monkeypatch):
    """Piege 3 : le meme fetteur sert toutes les lanes (il est memoise)."""
    vus = []

    def faux_charge(lane, now, prs, run=None, **k):
        vus.append(run)
        return {}

    monkeypatch.setattr(bc.cap, "charge_en_vol", faux_charge)
    bq.record(_assignment({"a": [1], "b": [2], "c": [3]}), {"picks": []}, NOW,
              open_prs=None, avec_cap=True)
    assert len(vus) == 3
    assert len({id(f) for f in vus}) == 1


def test_le_fetteur_memoise_par_intervalle(monkeypatch):
    """Piege 3, au ras de l'organe : un intervalle = une lecture."""
    appels = []

    def base(since, until):
        appels.append((since, until))
        return []

    monkeypatch.setattr(bc.cap, "_fetteur_cap", lambda run_commande=None: base)
    fetteur = bc.fetteur_memoise()
    fetteur("a", "b")
    fetteur("a", "b")
    fetteur("a", "c")
    assert appels == [("a", "b"), ("a", "c")]


def test_letat_de_la_mesure_est_dit(monkeypatch):
    """Piege 4 : mesuree / partielle / non mesuree, jamais un silence."""
    monkeypatch.setattr(bc.cap, "charge_en_vol", lambda *a, **k: None)
    r = bq.record(_assignment({LANE: [1]}), {"picks": []}, NOW, open_prs=None, avec_cap=True)
    assert r["charge"][LANE] == bc.ETAT_NON_MESUREE

    monkeypatch.setattr(bc.cap, "charge_en_vol", lambda *a, **k: {})
    r = bq.record(_assignment({LANE: [1]}), {"picks": []}, NOW, open_prs=None, avec_cap=True)
    assert r["charge"][LANE] == bc.ETAT_PARTIELLE

    r = bq.record(_assignment({LANE: [1]}), {"picks": []}, NOW, open_prs=[], avec_cap=True)
    assert r["charge"][LANE] == bc.ETAT_MESUREE


def test_sans_cap_aucune_mesure(monkeypatch):
    """Le comportement d'avant est preserve quand `avec_cap` est faux."""
    monkeypatch.setattr(bc.cap, "charge_en_vol",
                        lambda *a, **k: pytest.fail("aucune mesure sans avec_cap"))
    r = bq.record(_assignment({LANE: [1]}), {"picks": []}, NOW, open_prs=None)
    assert "charge" not in r
