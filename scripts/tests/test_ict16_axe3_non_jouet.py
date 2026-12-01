"""Temoin de l'axe 3 (#20300) -- l'instrument separe-t-il la structure de son temoin apparié ?

Ce test est le temoin du harnais `ict16_axe3_non_jouet.py`. Il rejoue le meme
instrument (`ict.mdl.fit_markov_order`, le module de la serie ICT) sur trois
sources de geometrie connue :

  - une chaine de Markov d'ordre 1 **structuree** : l'instrument doit y voir
    un ordre > 0 ;
  - la **permutation** de cette meme chaine (meme alphabet, meme marginale,
    meme longueur, seule la structure d'ordre disparait) : l'instrument ne
    doit y voir que l'ordre 0 -- sinon il fabrique de la structure ;
  - un nul **i.i.d.** sur le meme alphabet : meme exigence.

La discrimination (structure vue sur la source, ordre 0 sur les deux
temoins) doit etre vraie sur la premiere et fausse sur les deux autres.
Le verdict derive est ensuite verifie sur une liste de points synthetique :
la detection de la **bande** de regime de denombrement.

L'organe natif est le harnais lui-meme : ce test ne reimplementa pas
`fit_markov_order`, il l'appelle.
"""

from __future__ import annotations

import importlib.util
import sys
from pathlib import Path

import numpy as np
import pytest

RACINE = Path(__file__).resolve().parents[2]
HARNESS = (RACINE / "MyIA.AI.Notebooks/IIT/ICT-Series/scripts"
           / "ict16_axe3_non_jouet.py")


def _charger():
    """Charge le harnais depuis son fichier (il n'est pas un paquet installe)."""
    spec = importlib.util.spec_from_file_location("ict16_axe3_non_jouet", HARNESS)
    assert spec is not None and spec.loader is not None
    module = importlib.util.module_from_spec(spec)
    sys.modules[spec.name] = module
    spec.loader.exec_module(module)
    return module


H = _charger()


def _chaine_ordre1(n: int, k: int, rng, p_peak: float = 0.85) -> list[int]:
    """Chaine de Markov d'ordre 1 : le symbole suivant depend du precedent."""
    s = [int(rng.integers(0, k))]
    for _ in range(n - 1):
        peak = (s[-1] + 1) % k
        s.append(peak if rng.random() < p_peak else int(rng.integers(0, k)))
    return s


def test_la_source_structuree_est_vue():
    """L'instrument selectionne un ordre > 0 sur une source structuree."""
    rng = np.random.default_rng(4242)
    src = _chaine_ordre1(4000, 4, rng)
    mesures = [H.mesurer(src[i:i + 2000], 1) for i in (0, 2000)]
    assert all(m["best_mdl_order"] > 0 for m in mesures), mesures


def test_la_permutation_appariee_ne_declenche_pas():
    """La permutation de la source ne doit porter aucun ordre > 0.

    C'est le temoin apparié : memes tokens, meme marginale, meme longueur,
    seule la structure d'ordre disparait. Un instrument qui y selectionne un
    ordre > 0 **fabrique** de la structure.
    """
    rng = np.random.default_rng(4242)
    src = _chaine_ordre1(4000, 4, rng)
    permute = H.source_permutee(src, rng)
    assert sorted(permute) == sorted(src), "la permutation doit rester appariee"
    mesures = [H.mesurer(permute[i:i + 2000], 1) for i in (0, 2000)]
    assert all(m["best_mdl_order"] == 0 for m in mesures), mesures


def test_la_discrimination_ne_vient_que_de_la_source_structuree():
    """Le verdict de discrimination est vrai sur la structuree, faux sur ses temoins."""
    rng = np.random.default_rng(4242)
    src = _chaine_ordre1(4000, 4, rng)

    reg_struct = H.regime(src, 1, 2000, 2, 7)
    assert reg_struct["reel"]["taux_ordre_0"] < 1.0, reg_struct
    assert reg_struct["permute"]["taux_ordre_0"] == 1.0, reg_struct
    assert reg_struct["iid"]["taux_ordre_0"] == 1.0, reg_struct
    assert H._discrimination(reg_struct)["discrimination"] is True

    reg_permute = H.regime(H.source_permutee(src, rng), 1, 2000, 2, 7)
    assert H._discrimination(reg_permute)["discrimination"] is False
    assert H._discrimination(reg_permute)["cause_echec"], "l'echec doit etre nomme"


def test_le_jeu_temoigne_rend_les_memes_taux_que_le_carnet():
    """Le jouet du carnet (protocole 6bis) : G1 = G2 = G3 = 100 %."""
    j = H.regime_jouet(20, 1000, 4)
    assert j["G1_temoin_positif"] == 1.0, j
    assert j["G2_temoin_negatif"] == 1.0, j
    assert j["G3_coincidence"] == 1.0, j


def _point(n_v: float, tient: bool) -> dict:
    return {
        "corpus": "synthetique",
        "regime": f"balayage_V{int(n_v)}",
        "alphabet": int(n_v),
        "n_apprentissage_sur_V": n_v,
        "discrimination": tient,
        "cause_echec": "" if tient else "cause de test",
        "voit_la_structure": tient,
        "taux_permute_ordre_0": 1.0,
        "taux_iid_ordre_0": 1.0,
        "ordres_reel": [1 if tient else 0],
    }


def test_le_verdict_encadre_la_bande_de_regime():
    """Le verdict derive detecte la bande : un regime tient, les autres echouent."""
    points = [_point(2.0, False), _point(9.0, False), _point(20.0, True),
              _point(24.0, True), _point(36.0, False)]
    v = H.verdict(points)
    assert v["n_regimes_tenus"] == 2
    assert v["seuil_bas_tenu"] == 20.0
    assert v["seuil_haut_tenu"] == 24.0
    assert v["monotone"] is False, "la bande est bornee des deux cotes"
    assert "bande" in v["lecture"]


def test_le_verdict_sans_echec_est_neutre():
    """Aucun regime ne tient : le verdict le dit, il n'invente pas de seuil."""
    v = H.verdict([_point(2.0, False), _point(9.0, False)])
    assert v["n_regimes_tenus"] == 0
    assert "NE TIENT dans aucun regime" in v["lecture"]


@pytest.mark.parametrize("tient,attendu", [
    (True, True), (False, False),
])
def test_la_discrimination_depend_des_trois_conditions(tient, attendu):
    """Une seule condition fausse suffit a casser la discrimination."""
    base = {
        "reel": {"ordre_mdl_par_fenetre": [1, 1, 0, 1, 1]},
        "permute": {"taux_ordre_0": 1.0},
        "iid": {"taux_ordre_0": 1.0},
    }
    reg = {**base}
    if not tient:
        reg["permute"] = {"taux_ordre_0": 0.6}
    assert H._discrimination(reg)["discrimination"] is attendu
