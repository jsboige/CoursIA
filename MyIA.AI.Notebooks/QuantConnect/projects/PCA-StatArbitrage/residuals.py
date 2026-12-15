"""Residus d'ACP d'un panier d'actions : la brique commune de l'arbitrage statistique.

Ce module ne depend que de ``numpy``, ``pandas`` et ``scikit-learn`` (pas de
``AlgorithmImports``). L'algorithme ``PCAStatArbitrageAlgorithm`` (``main.py``)
l'appelle sur QC Cloud, et un carnet de recherche peut l'importer tel quel :
une seule implementation, pas de copie (issue #31791).

Ecarts au papier de reference (Guijarro-Ordonez, Pelger, Zanotti, « Deep
Learning Statistical Arbitrage », arXiv:2106.04028v2), a documenter et non a
masquer :

- la regression porte sur des **log-prix centres dans la fenetre d'estimation**,
  la ou le papier cumule des rendements residuels hors echantillon sur 30
  seances ;
- l'algorithme qui consomme ces residus est **long seul** (z-scores negatifs),
  la ou le papier alloue long-short sous contraintes.
"""
from __future__ import annotations

from typing import NamedTuple

import numpy as np
import pandas as pd
from sklearn.decomposition import PCA
from sklearn.linear_model import LinearRegression


class PCAResiduals(NamedTuple):
    """Sortie de :func:`pca_residuals`."""

    residuals: pd.DataFrame
    """Residus de la regression de chaque titre sur les facteurs (index : dates)."""

    explained_variance_ratio: np.ndarray
    """Part de variance expliquee par chaque composante de l'ACP complete."""


def pca_residuals(
    prices: pd.DataFrame,
    n_components: int,
    lookback: int | None = None,
) -> PCAResiduals | None:
    """Residus d'un panier de prix apres retrait de ses ``n_components`` premiers facteurs.

    Etapes, identiques a celles de l'algorithme d'origine :

    1. passage au log des prix et centrage colonne par colonne ;
    2. ACP sur l'echantillon centre ;
    3. projection sur les ``n_components`` premieres composantes (les facteurs) ;
    4. regression lineaire de chaque titre sur ces facteurs ; le residu est
       l'ecart entre le log-prix centre et sa prediction.

    Args:
        prices: prix de cloture, une colonne par titre, une ligne par seance.
            Les colonnes qui contiennent au moins une valeur manquante sont
            ecartees.
        n_components: nombre de facteurs retires.
        lookback: si renseigne, seules les ``lookback`` dernieres seances sont
            utilisees.

    Returns:
        Les residus et la variance expliquee, ou ``None`` si l'echantillon est
        vide ou compte moins de titres que de facteurs.
    """
    if lookback is not None:
        prices = prices.iloc[-lookback:]
    sample = np.log(prices.dropna(axis=1))
    if sample.empty or sample.shape[1] < n_components:
        return None
    sample = sample - sample.mean()

    pca_model = PCA().fit(sample)
    factors = np.dot(sample, pca_model.components_.T)[:, :n_components]

    residuals = {}
    for ticker in sample.columns:
        model = LinearRegression()
        model.fit(factors, sample[ticker])
        residuals[ticker] = sample[ticker] - model.predict(factors)

    return PCAResiduals(pd.DataFrame(residuals), pca_model.explained_variance_ratio_)
