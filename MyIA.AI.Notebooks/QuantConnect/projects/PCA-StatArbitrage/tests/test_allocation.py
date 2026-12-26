"""Tests de l'allocation de ``residuals.py`` (issue #31791, tranche 2b).

Le mode ``long`` doit reproduire a l'identique l'allocation d'origine de
``main.py`` : meme poids, au signe pres (l'ancien ``_trade`` passait
``-weight`` a ``set_holdings``). Les modes neutres sont verifies sur leurs
proprietes : neutralite en dollars, norme L1 de 1, exposition au beta nulle.

Lancer depuis la racine du depot ::

    python -m pytest MyIA.AI.Notebooks/QuantConnect/projects/PCA-StatArbitrage/tests -v
"""
from __future__ import annotations

import sys
from pathlib import Path

import numpy as np
import pandas as pd
import pytest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
sys.path.insert(0, str(Path(__file__).resolve().parent))

from residuals import (  # noqa: E402
    ALLOCATIONS,
    allocate_weights,
    basket_betas,
    pca_residuals,
    zscore_signal,
)
from test_residuals import _panier, _poids_avant_extraction  # noqa: E402


def _scores(seed: int, n_composantes: int = 3) -> pd.Series:
    return zscore_signal(pca_residuals(_panier(seed), n_composantes).residuals)


# --- mode long : l'allocation d'origine, au signe pres --------------------


@pytest.mark.parametrize("seed", [0, 1, 7, 42, 99])
@pytest.mark.parametrize("num_components,seuil", [(3, 1.5), (5, 1.0)])
def test_long_reproduit_les_ordres_d_origine(seed, num_components, seuil):
    history = _panier(seed)
    avant = _poids_avant_extraction(history, num_components, seuil)
    scores = zscore_signal(pca_residuals(history, num_components).residuals)
    cibles = allocate_weights(scores, seuil, "long")
    if isinstance(avant, dict):
        assert cibles.empty
        return
    # Les cibles d'origine etaient ``-weight`` : comparer valeur par valeur,
    # a l'egalite exacte (la negation d'un flottant est exacte).
    ordres_avant = {symbole: -poids for symbole, poids in avant.items()}
    assert dict(cibles.items()) == ordres_avant
    # Meme ordre d'iteration que l'ancien ``weights.sort_values()``.
    assert list(cibles.index) == list(avant.index)


def test_long_est_le_defaut():
    scores = _scores(0)
    pd.testing.assert_series_equal(
        allocate_weights(scores, 1.0), allocate_weights(scores, 1.0, "long")
    )


def test_long_somme_a_un_et_reste_positif():
    cibles = allocate_weights(_scores(7), 1.0, "long")
    assert not cibles.empty
    assert (cibles > 0).all()
    assert cibles.sum() == pytest.approx(1.0)


# --- modes neutres --------------------------------------------------------


@pytest.mark.parametrize("seed", [0, 1, 7, 42, 99])
def test_long_short_neutre_en_dollars(seed):
    scores = _scores(seed)
    cibles = allocate_weights(scores, 1.0, "long_short")
    if cibles.empty:
        return
    longs, shorts = cibles[cibles > 0], cibles[cibles < 0]
    assert longs.sum() == pytest.approx(0.5)
    assert shorts.sum() == pytest.approx(-0.5)
    assert cibles.abs().sum() == pytest.approx(1.0)
    # Jambe longue = scores sous -seuil, jambe courte = scores au-dessus.
    assert set(longs.index) == set(scores[scores < -1.0].index)
    assert set(shorts.index) == set(scores[scores > 1.0].index)


def test_long_short_pondere_par_le_score():
    scores = pd.Series({"A": -3.0, "B": -1.0, "C": 2.0, "D": 0.1})
    cibles = allocate_weights(scores, 0.5, "long_short")
    assert cibles["A"] == pytest.approx(0.375)
    assert cibles["B"] == pytest.approx(0.125)
    assert cibles["C"] == pytest.approx(-0.5)
    assert "D" not in cibles.index
    assert list(cibles.index) == ["A", "B", "C"]


def test_jambe_vide_rend_une_serie_vide():
    seulement_longs = pd.Series({"A": -3.0, "B": -2.0, "C": 0.0})
    for mode in ("long_short", "beta_neutral"):
        betas = pd.Series(1.0, index=seulement_longs.index)
        assert allocate_weights(seulement_longs, 1.0, mode, betas).empty


@pytest.mark.parametrize("seed", [0, 1, 7, 42, 99])
def test_beta_neutral_annule_l_exposition(seed):
    history = _panier(seed)
    scores = _scores(seed)
    betas = basket_betas(history)
    cibles = allocate_weights(scores, 1.0, "beta_neutral", betas)
    if cibles.empty:
        return
    assert cibles.abs().sum() == pytest.approx(1.0)
    assert (cibles * betas.reindex(cibles.index)).sum() == pytest.approx(0.0, abs=1e-12)


def test_beta_neutral_reequilibre_les_jambes():
    scores = pd.Series({"A": -2.0, "B": 2.0})
    betas = pd.Series({"A": 1.5, "B": 0.5})
    cibles = allocate_weights(scores, 1.0, "beta_neutral", betas)
    # Exposition longue 0,5 x 1,5 = 0,75 ; il faut 1,5 de court a beta 0,5.
    assert cibles["A"] == pytest.approx(0.25)
    assert cibles["B"] == pytest.approx(-0.75)


def test_beta_neutral_refuse_des_betas_degeneres():
    scores = pd.Series({"A": -2.0, "B": 2.0})
    assert allocate_weights(scores, 1.0, "beta_neutral", pd.Series({"A": 1.0})).empty
    assert allocate_weights(
        scores, 1.0, "beta_neutral", pd.Series({"A": 1.0, "B": -0.5})
    ).empty


def test_modes_inconnus_et_betas_absents_levent():
    scores = _scores(0)
    with pytest.raises(ValueError):
        allocate_weights(scores, 1.0, "short_only")
    with pytest.raises(ValueError):
        allocate_weights(scores, 1.0, "beta_neutral")
    assert ALLOCATIONS == ("long", "long_short", "beta_neutral")


def test_au_moins_un_cas_neutre_produit_des_poids():
    """Garde contre des tests de proprietes vides."""
    produits = [
        allocate_weights(_scores(seed), 1.0, "beta_neutral", basket_betas(_panier(seed)))
        for seed in [0, 1, 7, 42, 99]
    ]
    assert any(not cibles.empty for cibles in produits)


# --- betas ----------------------------------------------------------------


def test_betas_du_panier_moyennent_a_un():
    betas = basket_betas(_panier(3))
    assert betas.mean() == pytest.approx(1.0)


def test_betas_retrouvent_une_exposition_connue():
    rng = np.random.default_rng(11)
    marche = rng.normal(0, 0.01, 250)
    vrais = np.array([0.5, 1.0, 1.5])
    rendements = marche[:, None] * vrais + rng.normal(0, 0.001, (250, 3))
    prix = pd.DataFrame(100 * np.exp(np.cumsum(rendements, axis=0)), columns=list("ABC"))
    betas = basket_betas(prix)
    np.testing.assert_allclose(betas.to_numpy(), vrais, atol=0.05)


def test_betas_panier_plat_rend_nan():
    prix = pd.DataFrame(np.full((30, 3), 50.0), columns=list("ABC"))
    assert basket_betas(prix).isna().all()
