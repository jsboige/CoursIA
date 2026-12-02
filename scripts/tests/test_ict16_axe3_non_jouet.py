"""Temoin de l'axe 3 (#20300) -- l'instrument separe-t-il la structure de son temoin apparié ?

Ce test est le temoin du harnais `ict16_axe3_non_jouet.py`. Il rejoue le meme
instrument (`ict.mdl.fit_markov_order`, le module de la serie ICT) sur trois
sources de geometrie connue :

  - une chaine de Markov d'ordre 1 **structuree** : l'instrument doit y voir
    un ordre > 0 ;
  - la **permutation** de cette meme chaine (meme alphabet, meme marginale,
    meme longueur, seule la structure d'ordre disparait) : l'instrument ne
    doit y voir que l'ordre 0 -- sinon il fabrique de la structure ;
  - un nul **i.i.d. apparié a la marginale** de la source (meme loi de
    frequence, aucun ordre) : meme exigence. Le nul i.i.d. **uniforme**,
    lui, n'est pas apparié (la marginale de la prose est en Zipf) : il est
    garde en diagnostic, il ne decide pas.

La discrimination (structure vue sur la source, ordre 0 sur les deux
temoins) doit etre vraie sur la premiere et fausse sur les deux autres.
Le verdict derive est ensuite verifie sur une liste de points synthetique :
la detection de la **bande** de regime de denombrement.

L'organe natif est le harnais lui-meme : ce test ne reimplementa pas
`fit_markov_order`, il l'appelle.
"""

from __future__ import annotations

import importlib.util
import json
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
    assert reg_struct["iid_marge"]["taux_ordre_0"] == 1.0, reg_struct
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
        "taux_iid_marge_ordre_0": 1.0,
        "taux_iid_unif_ordre_0": 1.0,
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


def test_le_cas_croissant_est_un_seuil():
    """Une discrimination qui s'allume quand le regime croit est un SEUIL.

    C'est la forme que la regle « n_app >> 4^k » predit : la condition est
    **croissante** en n_app/V, donc un seuil s'allume quand le regime
    denombrement croit. C'est le cas que le parcours inverse des regimes
    (decroissant) rejetait.
    """
    v = H.verdict([_point(2.0, False), _point(20.0, True)])
    assert v["monotone"] is True, "la discrimination s'allume en croissant le regime"
    assert "s'allume" in v["lecture"]
    assert "seuil" in v["lecture"]


def test_le_cas_croissant_avec_plateau_est_un_seuil():
    """Une discrimination qui s'allume et **reste** allumee est un seuil."""
    v = H.verdict([_point(2.0, False), _point(20.0, True), _point(40.0, True)])
    assert v["monotone"] is True


def test_le_cas_decroissant_nest_pas_un_seuil():
    """Une discrimination qui s'eteint quand le regime croit n'est pas un seuil.

    C'est la forme que `ict/mdl.py` documente comme instable (a regime trop
    pauvre, l'ordre eleve peut gagner par chance) : elle ne doit pas etre
    certifiee comme un seuil.
    """
    v = H.verdict([_point(2.0, True), _point(20.0, False)])
    assert v["monotone"] is False
    assert "s'eteint" in v["lecture"]


def test_l_artefact_publie_reste_une_bande():
    """L'artefact publie reste une bande apres le correctif du sens.

    Le verdict **rederive** de ses propres points doit donc rendre le meme
    monotonie et la meme lecture que l'artefact committe (le suffixe des
    doublons est ajoute par le harnais, pas par `verdict`).
    """
    artefact = (RACINE / "MyIA.AI.Notebooks/IIT/ICT-Series/results/ict16"
                / "axe3_non_jouet.json")
    publie = json.loads(artefact.read_text(encoding="utf-8"))
    v = H.verdict(publie["verdict"]["points"])
    assert v["monotone"] is False, "la bande reste bornee des deux cotes"
    assert "bande" in v["lecture"]
    assert publie["verdict"]["lecture"].startswith(v["lecture"]), (
        publie["verdict"]["lecture"], v["lecture"])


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
        "iid_marge": {"taux_ordre_0": 1.0},
        "iid_unif": {"taux_ordre_0": 1.0},
    }
    reg = {**base}
    if not tient:
        reg["permute"] = {"taux_ordre_0": 0.6}
    assert H._discrimination(reg)["discrimination"] is attendu


def test_le_nul_appari_preserve_la_marginale():
    """Le nul i.i.d. apparié a la meme loi de frequence que la source.

    C'est la propriete qui fait de ce temoin un temoin **apparié** : meme
    alphabet, meme loi marginale, aucun ordre. La permutation fait de meme
    (elle preserve le multiset) ; c'est elle qui decide, avec le nul
    marginal, de la discrimination.
    """
    rng = np.random.default_rng(4242)
    src = _chaine_ordre1(4000, 4, rng)
    nul = H.source_iid_marginale(src, rng)
    assert len(nul) == len(src)
    assert set(nul) <= set(src), "le nul doit rester sur l'alphabet de la source"
    # la loi marginale est la meme : on compare les effectifs, pas l'ordre
    def _effets(seq):
        out = {}
        for t in seq:
            out[t] = out.get(t, 0) + 1
        return out
    reels, nuls = _effets(src), _effets(nul)
    assert set(reels) == set(nuls)
    ecart = max(abs(reels[s] - nuls[s]) / reels[s] for s in reels)
    assert ecart < 0.20, (reels, nuls, ecart)


def test_max_order_derive_suit_le_regime_de_denombrement():
    """`max_order_derive` est couvert directement, pas seulement par effet.

    La regle : le plus grand ordre `k` tel que `n_app / V**k >= seuil`. Elle
    doit etre **monotone decroissante** en `n_app` et **croissante** en `V`.
    """
    assert H.max_order_derive(1000, 4) == 4          # 1000/4**4 = 3.9 >= 3
    assert H.max_order_derive(100, 4) == 2            # 100/4**3 = 1.56 < 3
    assert H.max_order_derive(10, 1000) == 1          # 10/1000 < 3 -> ordre 1
    for n_app in (30, 100, 300, 1000, 3000):
        for v in (4, 16, 64, 256):
            k = H.max_order_derive(n_app, v)
            assert 1 <= k <= 8
            if k > 1:
                assert n_app / v ** k >= 3.0, (n_app, v, k)
                assert n_app / v ** (k + 1) < 3.0, (n_app, v, k)
    # un regime plus denombre tient un ordre plus grand
    assert H.max_order_derive(10_000, 8) > H.max_order_derive(1_000, 8)


def test_le_doublon_de_regime_est_designe():
    """Un regime mesure deux fois est retire une fois, et **nommé**.

    `lexique_restreint` (V=32) et `balayage_V32` mesurent le meme regime ;
    les compter deux fois gonflerait le nombre de regimes tenus.
    """
    def _pt(regime, V, n_v, max_order=1):
        return {
            "corpus": "synthetique", "regime": regime, "alphabet": V,
            "max_order": max_order, "n_apprentissage_sur_V": n_v,
            "discrimination": True, "cause_echec": "",
            "taux_permute_ordre_0": 1.0, "taux_iid_marge_ordre_0": 1.0,
            "taux_iid_unif_ordre_0": 1.0, "ordres_reel": [1],
        }
    points = [_pt("lexique_restreint", 32, 24.06),
              _pt("balayage_V32", 32, 24.06),
              _pt("balayage_V48", 48, 18.46)]
    distincts, doublons = H._dedoublonner(points)
    assert len(distincts) == 2, distincts
    assert len(doublons) == 1, doublons
    assert doublons[0]["regime"] == "balayage_V32"
    assert doublons[0]["doublon_de"] == "lexique_restreint"
