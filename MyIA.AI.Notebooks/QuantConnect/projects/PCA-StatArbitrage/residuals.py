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


# ---------------------------------------------------------------------------
# Extraction du signal (element (2) du papier) -- tranche 2 de #31791
# ---------------------------------------------------------------------------
# Le papier compare trois extracteurs appliques aux MEMES residus : un filtre
# parametrique (Ornstein-Uhlenbeck), un filtre de Fourier et un transformer
# convolutionnel. Les deux premiers sont ici des fonctions pures qui rendent,
# pour chaque titre, un score a la derniere seance : plus il est negatif, plus
# le titre est sous son niveau de reference et candidat a l'achat. L'allocation
# (seuil, long seul) reste celle de l'algorithme.


def zscore_signal(series: pd.DataFrame) -> pd.Series:
    """Score z de la derniere seance, moyenne et ecart-type pris sur toute la fenetre.

    C'est l'extracteur d'origine de l'algorithme (l'etalon parametrique du
    papier) : le niveau de reference est la moyenne de la fenetre.
    """
    return ((series - series.mean()) / series.std()).iloc[-1]


def fourier_signal(series: pd.DataFrame, window: int = 30, keep: int = 3) -> pd.Series:
    """Ecart de la derniere seance a la tendance basse frequence, en ecart-types.

    Sur les ``window`` dernieres seances de chaque colonne, la tendance est la
    reconstruction par les ``keep`` premieres frequences (frequence nulle
    comprise) ; le score est le dernier point de la composante haute frequence,
    divise par l'ecart-type de cette composante sur la fenetre.

    La transformee porte sur l'extension paire de la fenetre (la fenetre suivie
    de son miroir), ce qui revient a une transformee en cosinus : sans elle, la
    periodicite implicite de la FFT tirerait la tendance du dernier point vers
    le premier point de la fenetre, precisement la ou le score se lit.

    Le papier extrait des coefficients de Fourier des residus cumules sur 30
    seances et les donne a une allocation apprise ; ici le filtre rend un score
    scalaire, consomme par la meme allocation a seuil que le score z.

    Args:
        series: une colonne par titre, une ligne par seance.
        window: nombre de seances filtrees (30 dans le papier).
        keep: nombre de frequences conservees dans la tendance (>= 1).

    Returns:
        Le score de chaque titre ; NaN pour une colonne sans variation haute
        frequence.
    """
    if keep < 1:
        raise ValueError("keep doit valoir au moins 1")
    values = series.iloc[-window:].to_numpy(dtype=float)
    n = values.shape[0]
    mirrored = np.concatenate([values, values[::-1]], axis=0)
    spectrum = np.fft.rfft(mirrored, axis=0)
    spectrum[keep:] = 0
    trend = np.fft.irfft(spectrum, n=2 * n, axis=0)[:n]
    high = values - trend
    std = high.std(axis=0, ddof=1)
    with np.errstate(divide="ignore", invalid="ignore"):
        score = np.where(std > 0, high[-1] / std, np.nan)
    return pd.Series(score, index=series.columns)


def centered_log_prices(prices: pd.DataFrame, lookback: int | None = None) -> pd.DataFrame | None:
    """Log-prix centres colonne par colonne, sans retrait de facteurs.

    C'est l'entree « rendements bruts » du contraste central du papier : meme
    preparation que :func:`pca_residuals` (fenetre, colonnes completes, log,
    centrage), mais sans l'ACP ni la regression.
    """
    if lookback is not None:
        prices = prices.iloc[-lookback:]
    sample = np.log(prices.dropna(axis=1))
    if sample.empty:
        return None
    return sample - sample.mean()


def permute_rows(series: pd.DataFrame, rng: np.random.Generator) -> pd.DataFrame:
    """Melange l'ordre des seances (meme permutation pour toutes les colonnes).

    Temoin negatif : la distribution de chaque titre et la coupe transversale
    de chaque seance sont conservees, l'ordre temporel est detruit. Un
    extracteur qui lit un signal temporel doit retomber au hasard.
    """
    order = rng.permutation(len(series))
    return pd.DataFrame(series.to_numpy()[order], index=series.index, columns=series.columns)
