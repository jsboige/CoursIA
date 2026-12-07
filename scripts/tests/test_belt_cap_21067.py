#!/usr/bin/env python3
"""Le cap par lane cible dans ``belt_queues.record`` (#21067).

**Un avertissement, jamais un troisieme refus** (revue du 07/12) : un grain dont
la charge de la lane atteint le cap (K = 2 sur l'item, K = 4 sur la famille)
n'entre pas moins -- il entre, et la repartition le dit sous
``avertissements_cap``. Le mandat user du 30/11 n'autorise que deux exclusions,
par label ; un desequilibre se corrige par une decision datee.

Les quatre temoins portent chacun un piege mesure le 04/12, celui qui ne se
voit pas a la lecture :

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

Deux temoins de plus portent la revue du 07/12 : le grain plafonne **reste**
dans la file et l'ecart n'emporte pas les autres lanes (le refus tout-ou-rien
disparait) ; et la cle de FAMILLE lit ``parent``, que
``normaliser_grains_tapis`` recopie (sans quoi elle s'eteignait en silence sur
la source du tapis rapide).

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


def test_un_grain_hors_tirage_avertit_sans_etre_refuse(monkeypatch):
    """Piege 1 : le grain n'est pas dans le belt, le cap mord et AVERTIT.

    Le grain reste dans la file (le mandat user du 30/11 n'autorise que deux
    exclusions, par label), et le depassement est ecrit sous
    ``avertissements_cap`` -- c'est ce qui rend la mesure visible au
    coordinateur sans la transformer en filtre.
    """
    monkeypatch.setattr(bc.cap, "charge_en_vol",
                        lambda lane, now, prs, run=None, **k: {42: 5})
    belt = {"picks": []}  # #42 n'a AUCUNE entree dans le tirage
    r = bq.record(_assignment({LANE: [42]}), belt, NOW, open_prs=None, avec_cap=True)
    assert [q["number"] for q in r["lanes"][LANE]["queue"]] == [42]
    av = r["avertissements_cap"]
    assert len(av) == 1 and av[0]["lane"] == LANE and av[0]["number"] == 42
    assert "42" in av[0]["motif"]
    # La portee de la mesure est dite (revue du 07/12, point 3) : « en vol » ne
    # disait pas ce qui est compte -- PR ouvertes + fusionnees, ou fusionnees
    # seules quand les ouvertes sont illisibles.
    assert bc.PORTEE_PARTIELLE in av[0]["motif"]


def test_la_portee_de_la_mesure_est_dite(monkeypatch):
    """Point 3 de la revue : le libelle dit ce qui est compte, selon l'etat."""
    monkeypatch.setattr(bc.cap, "charge_en_vol",
                        lambda lane, now, prs, run=None, **k: {42: 5})
    avec = bq.record(_assignment({LANE: [42]}), {"picks": []}, NOW,
                     open_prs=[], avec_cap=True)["avertissements_cap"][0]["motif"]
    sans = bq.record(_assignment({LANE: [42]}), {"picks": []}, NOW,
                     open_prs=None, avec_cap=True)["avertissements_cap"][0]["motif"]
    assert bc.PORTEE_MESUREE in avec and bc.PORTEE_PARTIELLE not in avec
    assert bc.PORTEE_PARTIELLE in sans and bc.PORTEE_MESUREE not in sans


def test_un_depassement_n_emporte_pas_les_autres_lanes(monkeypatch):
    """Le refus tout-ou-rien disparait : la repartition entiere est enregistree."""
    monkeypatch.setattr(bc.cap, "charge_en_vol",
                        lambda lane, now, prs, run=None, **k: {42: 5})
    r = bq.record(_assignment({LANE: [42], "autre:lane": [1]}), {"picks": []},
                  NOW, open_prs=None, avec_cap=True)
    assert [q["number"] for q in r["lanes"][LANE]["queue"]] == [42]
    assert [q["number"] for q in r["lanes"]["autre:lane"]["queue"]] == [1]
    assert [a["lane"] for a in r["avertissements_cap"]] == [LANE]


def test_le_tableau_montre_la_charge_en_ligne_d_avertissement(monkeypatch):
    """La sortie de `board` porte la charge de la lane, et le dit sans refuser."""
    monkeypatch.setattr(bc.cap, "charge_en_vol",
                        lambda lane, now, prs, run=None, **k: {42: 5})
    monkeypatch.setattr(bq, "gh_open_prs", lambda: [])
    r = bq.board({"picks": []}, [LANE], None, NOW, recette=lambda lane: {},
                 open_prs=[], avec_cap=True)
    assert r["lanes"][LANE]["cap"] == {"etat": bc.ETAT_MESUREE, "charge": 5}
    texte = bq.render_board(r)
    assert f"cap : 5 ({bc.PORTEE_MESUREE})" in texte
    assert "avertissement, jamais un refus" in texte


def test_normaliser_grains_tapis_recopie_le_parent(monkeypatch):
    """La cle de FAMILLE du cap lit `parent`, absent du tapis rapide sans copie."""
    monkeypatch.setattr(bc.cap, "charge_en_vol",
                        lambda lane, now, prs, run=None, **k: {7: 9})
    belt = {"grains": [{"numero": 7, "titre": "fille", "parent": 40,
                        "famille": 40}]}
    assert bq.grains_du_belt(belt)[0]["parent"] == 40
    r = bq.record(_assignment({LANE: [7]}), belt, NOW, open_prs=None, avec_cap=True)
    assert [q["number"] for q in r["lanes"][LANE]["queue"]] == [7]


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
