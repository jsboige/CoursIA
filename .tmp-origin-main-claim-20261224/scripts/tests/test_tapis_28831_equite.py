"""Temoins de l'ARBITRAGE EQUITE (#28831) -- claims et marathons hors du controle.

Issue : #28831 (plan de remediation de l'organe de defilement, #28114).
Arbitrage du coordinateur (10/12, commentaire 7577449047) : **Equite : (a)**
-- le controle d'equite exclut les claims de la lane et la classe marathon,
que le rapport nomme deja. "Vos claims en tete" et "marathons hors
equilibrage" sont des choix de conception ECRITS, pas des defauts de tri.

Ce que ces temoins portent :

- un **claim** deja visite ne peut plus etre un temoin d'equite ;
- un **marathon** jamais visite, qui part a la fin du tour, ne peut plus
  faire d'un grain ordinaire deja visite un temoin (c'est l'effet mesure :
  sa presence en fin de file relevait le maximum des "jamais visitees") ;
- le rapport **continue de nommer** les deux classes, avec leurs effectifs :
  la garde ne s'aveugle pas, une classe qui grossit reste visible ;
- le controle **n'est pas aveugle** : un grain hors de ces deux classes reste
  un temoin, et l'equite rompue est toujours signalee.

Les deux premiers temoins **echouent sur le code d'avant** l'arbitrage.
"""
from __future__ import annotations

import sys
from datetime import UTC, datetime
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from coordination import tapis_defilement, tapis_rapide

NOW = datetime(2026, 12, 10, 8, 0, tzinfo=UTC)
LANE = "myia-ai-01:CoursIA-2"
MARATHON = 26070  # racine de parite C# (#26070, #26510)


def _etat(n: int, *, visites: int = 0, consolidation: bool = False,
          conteneur: bool = False, claim: bool = False,
          cree: str = "2026-11-01T00:00:00Z") -> tapis_rapide.Etat:
    """Un etat du tapis, construit a la main (aucune lecture reseau)."""
    e = tapis_rapide.Etat(n, f"Grain {n}", [], cree, None, n, conteneur, consolidation)
    e.visites = visites
    e.visites_total = visites
    e.mon_claim = claim
    return e


def test_un_claim_deja_visite_n_est_pas_un_temoin_d_equite():
    """TEMOIN : le claim de la lane est servi en tete, il n'est pas un temoin.

    `tapis_rapide.ardonner` commence par les claims ("vos claims en tete") :
    un claim deja visite precede donc, par DESIGN, une issue jamais visitee.
    L'arbitrage le retire du controle d'equite.
    """
    claim = _etat(7107, visites=2, claim=True)
    jamais = _etat(7108, visites=0)
    r = tapis_defilement.ordre([claim, jamais], LANE, NOW, grains=8)
    assert r["file"][0] == 7107, "un claim est servi en tete"
    assert r["equite"]["ok"] is True, (
        f"le claim est exempt du controle d'equite : {r['equite']['temoins']}")
    assert 7107 not in r["equite"]["temoins"]


def test_un_marathon_jamais_visite_ne_cree_pas_de_faux_temoin():
    """TEMOIN : le marathon, en fin de tour, ne fait pas de faux temoin.

    Le marathon est a niveau infini : il part a la FIN du tour. Sa presence
    relevait le maximum des positions "jamais visitees", et tout grain deja
    visite servi avant lui devenait un temoin d'equite -- a tort : le grain
    jamais visite etait deja servi devant lui.
    """
    deja = _etat(7109, visites=3)
    jamais = _etat(7110, visites=0)
    marathon = _etat(MARATHON, visites=0)
    r = tapis_defilement.ordre([deja, jamais, marathon], LANE, NOW, grains=8)
    assert r["marathon"]["hors_equilibrage"] == [MARATHON], (
        "le marathon doit etre nomme par le rapport")
    assert r["equite"]["ok"] is True, (
        f"le marathon ne doit pas creer de faux temoin : {r['equite']['temoins']}")
    assert 7109 not in r["equite"]["temoins"]


def test_un_grain_hors_classes_exemptes_reste_un_temoin(monkeypatch):
    """Le controle n'est pas aveugle : la violation ordinaire est signalee.

    L'exemption porte sur DEUX classes nommees, pas sur le controle : un
    grain ordinaire deja visite servi devant un grain jamais visite reste
    un temoin, et l'equite reste rompue.
    """
    jamais = _etat(7111, visites=0)
    deja = _etat(7112, visites=4)
    monkeypatch.setattr(tapis_rapide, "ordonner",
                        lambda *a, **k: [deja, jamais])
    r = tapis_defilement.ordre([jamais, deja], LANE, NOW, grains=8)
    assert r["equite"]["ok"] is False, "l'equite rompue doit etre signalee"
    assert 7112 in r["equite"]["temoins"], "le temoin doit nommer l'issue fautive"
    assert r["rompu"] is True


def test_le_rapport_nomme_les_deux_classes_avec_leurs_effectifs():
    """La garde ne s'aveugle pas : les deux classes restent NOMMEEes.

    L'arbitrage exige que le rapport continue de nommer les claims et la
    classe marathon, avec leurs effectifs -- une classe qui grossit doit
    rester visible meme quand elle n'est plus comptee comme violation.
    """
    claim = _etat(7113, visites=1, claim=True)
    marathon = _etat(MARATHON, visites=0)
    grain = _etat(7114, visites=0)
    r = tapis_defilement.ordre([claim, marathon, grain], LANE, NOW, grains=8)
    assert r["claims_en_tete"]["numeros"] == [7113]
    assert r["claims_en_tete"]["nombre"] == 1
    assert r["marathon"]["hors_equilibrage"] == [MARATHON]
    assert r["marathon"]["nombre"] == 1
    assert r["equite"]["exemptes"] == sorted([7113, MARATHON])
    assert r["equite"]["exemptes_nombre"] == 2
    # Le marathon n'est toujours pas ecarte du pool : il reste servi.
    assert MARATHON not in r["exclusions_numeros"]


def test_le_texte_du_rapport_nomme_l_exemption():
    """Le rapport texte dit POURQUOI un temoin n'est pas un temoin.

    Un lecteur qui voit un claim servi en tete doit pouvoir lire pourquoi
    le controle ne le signale pas : la decision nommee, pas une excuse.
    """
    claim = _etat(7115, visites=2, claim=True)
    jamais = _etat(7116, visites=0)
    r = tapis_defilement.ordre([claim, jamais], LANE, NOW, grains=8)
    rapport = {"ordre": r, "defilement": {"ouvertes": 2, "attendues": 2, "servies": 2,
                                          "exclues": [], "tours": 1, "secondes": 0.1,
                                          "borne_s": 60, "complet": True, "manquantes": []},
               "maintenant": "2026-12-10T08:00:00Z"}
    texte = tapis_defilement._texte(rapport, "temoin")
    assert "exemptes par arbitrage #28831" in texte
    assert "claims de la lane" in texte
    assert "marathons" in texte
