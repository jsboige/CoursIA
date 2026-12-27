"""Tests de ``PCA-StatArbitrage/residuals.py`` (issue #31791).

``pca_residuals`` est extraite de ``PCAStatArbitrageAlgorithm._get_weights``.
Le test d'equivalence compare les poids produits par la nouvelle chaine a ceux
d'une copie verbatim de l'ancienne methode (``_poids_avant_extraction``,
reprise de ``main.py`` a ``github/main`` 42f5170299c, sans le trace du
graphique) : l'extraction ne doit changer aucun ordre.

Lancer depuis la racine du depot ::

    python -m pytest MyIA.AI.Notebooks/QuantConnect/projects/PCA-StatArbitrage/tests -v
"""
from __future__ import annotations

import sys
from pathlib import Path

import numpy as np
import pandas as pd
import pytest
from sklearn.decomposition import PCA
from sklearn.linear_model import LinearRegression

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from residuals import pca_residuals  # noqa: E402


def _poids_avant_extraction(history: pd.DataFrame, num_components: int, seuil: float):
    """Copie verbatim de l'ancien ``_get_weights`` (sans ``self.plot``)."""
    sample = np.log(history.dropna(axis=1))
    if sample.empty or sample.shape[1] < num_components:
        return {}
    sample -= sample.mean()
    pca_model = PCA().fit(sample)
    factors = np.dot(sample, pca_model.components_.T)[:, :num_components]
    residuals = {}
    for ticker in sample.columns:
        model = LinearRegression()
        model.fit(factors, sample[ticker])
        predictions = model.predict(factors)
        residuals[ticker] = sample[ticker] - predictions
    resids = pd.DataFrame(residuals)
    zscores = ((resids - resids.mean()) / resids.std()).iloc[-1]
    selected = zscores[zscores < -seuil]
    if selected.empty:
        return {}
    weights = selected * (1 / selected.abs().sum())
    return weights.sort_values()


def _poids_apres_extraction(history: pd.DataFrame, num_components: int, seuil: float):
    """La chaine de ``main.py`` apres extraction, sans ``self.plot``."""
    result = pca_residuals(history, num_components)
    if result is None:
        return {}
    resids = result.residuals
    zscores = ((resids - resids.mean()) / resids.std()).iloc[-1]
    selected = zscores[zscores < -seuil]
    if selected.empty:
        return {}
    weights = selected * (1 / selected.abs().sum())
    return weights.sort_values()


def _panier(seed: int, n_jours: int = 60, n_titres: int = 40, n_facteurs: int = 3) -> pd.DataFrame:
    """Prix synthetiques a structure factorielle, strictement positifs."""
    rng = np.random.default_rng(seed)
    facteurs = rng.normal(0, 0.01, size=(n_jours, n_facteurs))
    expositions = rng.normal(1, 0.5, size=(n_facteurs, n_titres))
    bruit = rng.normal(0, 0.01, size=(n_jours, n_titres))
    log_prix = np.log(rng.uniform(10, 200, size=n_titres)) + np.cumsum(facteurs @ expositions + bruit, axis=0)
    index = pd.bdate_range("2023-01-02", periods=n_jours)
    return pd.DataFrame(np.exp(log_prix), index=index, columns=[f"T{i:02d}" for i in range(n_titres)])


@pytest.mark.parametrize("seed", [0, 1, 7, 42, 99])
@pytest.mark.parametrize("num_components,seuil", [(3, 1.5), (5, 1.0)])
def test_extraction_ne_change_aucun_poids(seed, num_components, seuil):
    history = _panier(seed)
    avant = _poids_avant_extraction(history, num_components, seuil)
    apres = _poids_apres_extraction(history, num_components, seuil)
    if isinstance(avant, dict):
        assert apres == {}
        return
    pd.testing.assert_series_equal(avant, apres)


def test_au_moins_un_cas_produit_des_poids():
    """Garde contre un test d'equivalence vide : des poids non nuls existent."""
    produits = [
        _poids_apres_extraction(_panier(seed), 3, 1.0)
        for seed in [0, 1, 7, 42, 99]
    ]
    assert any(not isinstance(w, dict) and not w.empty for w in produits)


def test_colonnes_incompletes_ecartees():
    history = _panier(3)
    history.iloc[5, 2] = np.nan
    result = pca_residuals(history, 3)
    assert result is not None
    assert history.columns[2] not in result.residuals.columns
    assert result.residuals.shape == (60, 39)


def test_trop_peu_de_titres_rend_none():
    assert pca_residuals(_panier(4, n_titres=2), 3) is None


def test_lookback_ne_garde_que_les_dernieres_seances():
    history = _panier(5, n_jours=90)
    complet = pca_residuals(history.iloc[-60:], 3)
    borne = pca_residuals(history, 3, lookback=60)
    pd.testing.assert_frame_equal(complet.residuals, borne.residuals)
    np.testing.assert_allclose(complet.explained_variance_ratio, borne.explained_variance_ratio)


def test_residus_centres():
    """Propriete OLS : chaque residu est centre (constante dans la regression)."""
    result = pca_residuals(_panier(6), 3)
    np.testing.assert_allclose(result.residuals.mean().to_numpy(), 0.0, atol=1e-12)
