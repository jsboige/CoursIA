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
- l'algorithme qui consomme ces residus est **long seul** par defaut (z-scores
  negatifs), la ou le papier alloue long-short sous contraintes ; les modes
  neutres de :func:`allocate_weights` (tranche 2b) detiennent les titres
  eux-memes, pas des portefeuilles de residus.
"""
from __future__ import annotations

from datetime import datetime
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
# a seuil est l'objet de la section suivante.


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


# ---------------------------------------------------------------------------
# Allocation (element (3) du papier) -- tranche 2b de #31791
# ---------------------------------------------------------------------------
# La tranche 2a a mesure que le temoin permute ne tombe pas a zero tant que le
# portefeuille est long seul : la permutation casse le choix du moment, pas
# l'exposition au marche, qui reste entiere. Les deux modes neutres retirent
# cette exposition, pour que le temoin puisse retomber vers zero et que l'ecart
# entre extracteurs se lise contre lui.
#
# Ecart au papier : le papier detient des portefeuilles de residus, neutres aux
# facteurs par construction ; ici on detient les titres eux-memes, et la
# neutralite porte sur le dollar (``long_short``) ou sur le beta face au panier
# (``beta_neutral``), pas sur chacun des facteurs de l'ACP.

ALLOCATIONS = ("long", "long_short", "beta_neutral")
"""Modes d'allocation acceptes par :func:`allocate_weights`."""


def basket_betas(prices: pd.DataFrame, lookback: int | None = None) -> pd.Series:
    """Beta de chaque titre face au panier equipondere, sur les rendements log de la fenetre.

    Le marche est la moyenne des rendements log des titres du panier, a chaque
    seance. Par construction, la moyenne des betas du panier vaut 1.

    Args:
        prices: prix de cloture, une colonne par titre ; les colonnes
            incompletes sont ecartees, comme dans :func:`pca_residuals`.
        lookback: si renseigne, seules les ``lookback`` dernieres seances sont
            utilisees.

    Returns:
        Le beta de chaque titre ; NaN partout si le panier ne varie pas.
    """
    if lookback is not None:
        prices = prices.iloc[-lookback:]
    returns = np.log(prices.dropna(axis=1)).diff().iloc[1:]
    market = returns.mean(axis=1)
    variance = market.var()
    if not np.isfinite(variance) or variance <= 0:
        return pd.Series(np.nan, index=returns.columns)
    return returns.apply(lambda column: column.cov(market)) / variance


def allocate_weights(
    scores: pd.Series,
    threshold: float,
    mode: str = "long",
    betas: pd.Series | None = None,
) -> pd.Series:
    """Poids cibles a partir des scores : positif = achat, negatif = vente a decouvert.

    Trois modes :

    - ``long`` (defaut) : l'allocation d'origine de l'algorithme. Les titres dont
      le score est sous ``-threshold`` sont achetes, chacun au prorata de son
      score ; la somme des poids vaut 1. Le calcul reprend l'ancien a
      l'identique (meme produit par l'inverse de la somme, puis changement de
      signe), pour ne changer aucun ordre.
    - ``long_short`` : jambe longue (score sous ``-threshold``) a +0,5, jambe
      courte (score au-dessus de ``threshold``) a -0,5, chaque jambe ponderee
      par la valeur absolue du score. Le portefeuille est neutre en dollars et
      sa norme L1 vaut 1, la normalisation des poids du papier.
    - ``beta_neutral`` : comme ``long_short``, puis la jambe courte est mise a
      l'echelle pour que l'exposition au beta (``betas``) s'annule, et le tout
      est ramene a une norme L1 de 1.

    Dans les deux modes neutres, une jambe vide, un beta manquant ou des betas
    de jambe de mauvais signe rendent une serie vide : mieux vaut ne pas
    rebalancer que detenir en silence un portefeuille expose au marche.

    Args:
        scores: score de chaque titre a la derniere seance (z-score, Fourier...).
        threshold: seuil de selection, commun aux deux jambes.
        mode: un des :data:`ALLOCATIONS`.
        betas: beta de chaque titre, requis par ``beta_neutral``.

    Returns:
        Les poids cibles, du plus grand au plus petit ; une serie vide si rien
        n'est a detenir.
    """
    if mode not in ALLOCATIONS:
        raise ValueError(f"unknown allocation: {mode}")
    if mode == "beta_neutral" and betas is None:
        raise ValueError("beta_neutral demande les betas")
    empty = pd.Series(dtype=float)

    long_leg = scores[scores < -threshold]
    if mode == "long":
        if long_leg.empty:
            return empty
        weights = -(long_leg * (1 / long_leg.abs().sum()))
        return weights.sort_values(ascending=False)

    short_leg = scores[scores > threshold]
    if long_leg.empty or short_leg.empty:
        return empty
    long_weights = 0.5 * long_leg.abs() / long_leg.abs().sum()
    short_weights = -0.5 * short_leg.abs() / short_leg.abs().sum()

    if mode == "beta_neutral":
        long_betas = betas.reindex(long_weights.index)
        short_betas = betas.reindex(short_weights.index)
        if long_betas.isna().any() or short_betas.isna().any():
            return empty
        long_exposure = float((long_weights * long_betas).sum())
        short_exposure = float((short_weights * short_betas).sum())
        if long_exposure <= 0 or short_exposure >= 0:
            return empty
        short_weights = short_weights * (-long_exposure / short_exposure)

    weights = pd.concat([long_weights, short_weights])
    weights = weights / weights.abs().sum()
    return weights.sort_values(ascending=False)


# ---------------------------------------------------------------------------
# Fenetre de backtest -- tranche 2c de #31791
# ---------------------------------------------------------------------------
# Les tranches 2a et 2b ont toutes tourne sur 2015-2024 : le candidat qu'elles
# laissent (Fourier sur log-prix bruts, neutre au beta) a ete choisi sur cette
# fenetre. Pour le confronter a des seances qu'aucun run n'a vues, la fenetre
# devient un parametre QC ; son defaut reste celui d'origine.

DEFAULT_START = "2015-01-01"
DEFAULT_END = "2024-01-01"


def parse_backtest_date(text: str) -> tuple[int, int, int]:
    """Lit une date ``AAAA-MM-JJ`` et rend ``(annee, mois, jour)``.

    Une date invalide (format, mois 13, 30 fevrier) leve ``ValueError`` : un
    backtest lance sur une fenetre mal lue ne doit jamais tourner en silence.
    """
    parsed = datetime.strptime(str(text).strip(), "%Y-%m-%d")
    return parsed.year, parsed.month, parsed.day


def backtest_window(
    start: str = DEFAULT_START, end: str = DEFAULT_END
) -> tuple[tuple[int, int, int], tuple[int, int, int]]:
    """Rend la fenetre ``(debut, fin)`` lue par :func:`parse_backtest_date`.

    Leve ``ValueError`` si la fin ne suit pas strictement le debut.
    """
    first = parse_backtest_date(start)
    last = parse_backtest_date(end)
    if last <= first:
        raise ValueError(f"fenetre vide : fin {end} avant ou egale au debut {start}")
    return first, last
