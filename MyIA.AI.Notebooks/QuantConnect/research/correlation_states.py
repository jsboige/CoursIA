"""
correlation_states.py - Organe reutilisable : etats de marche lus dans la
structure de correlation.

D'apres Münnix, M. C., Shimada, T., Schäfer, R., Leyvraz, F., Seligman, T. H.,
Guhr, T. G. & Stanley, H. E. (2012), "Identifying States of a Financial Market",
*Scientific Reports* 2:644, doi:10.1038/srep00644.

L'angle mort que l'organe ferme : un regime de marche peut se lire dans la
**structure de correlation** entre titres, et pas seulement dans la distribution
des rendements. Deux periodes de rendement moyen voisin peuvent avoir des
structures tres differentes (correlation forte et generale en crise, blocs
sectoriels en periode calme), et c'est la structure qui decide de ce que la
diversification protege.

Ce module expose les primitives que le carnet
QCResearch-27-Correlation-States-Python.ipynb appelle directement (sans
re-implementation) :

- local_normalisation(returns, n) : normalisation locale glissante.
- matrices_correlation(z, window, step) : une matrice de correlation par fenetre.
- distance_similarity(matrices) : distance de similarite entre matrices
  (1 - correlation des entrees).
- correlation_states(returns, window, local_n, step, k, seeds) : etiquettes des
  etats, matrices, indexes et inerties par graine.
- state_statistics(states, ...) : repartition et separation des crises.
- temporal_persistence(labels, n_perm, seed) : la partition est-elle un simple
  decoupage chronologique ?
- erc_weights(covariance) : poids Equal Risk Contribution.
- dm_test(loss_a, loss_b, lag) : test de Diebold-Mariano sur la difference de
  pertes, ecart-type HAC (Newey-West).
- backtest_monthly(returns, weights_by_strategy, dates, cost_bps) : portefuilles
  mensuels ponderes, couts de transaction inclus.
- performance_metrics(series) : cumul, CAGR, Sharpe, pire baisse, volatilite.

Le module ne depend que de numpy, pandas, scipy et scikit-learn au niveau des
primitives ; `yfinance` n'est importe que par `download_prices`, qui n'est
appelee que par le carnet.

Usage :
    python correlation_states.py
"""

from __future__ import annotations

from dataclasses import dataclass, field

import numpy as np
import pandas as pd
from scipy import stats
from sklearn.cluster import KMeans
from sklearn.metrics import silhouette_score

DEFAULT_WINDOW = 42
DEFAULT_LOCAL_N = 13
DEFAULT_STEP = 21
DEFAULT_SEEDS = (0, 1, 2, 3)


@dataclass
class CorrelationStates:
    """Resultat de l'etiquetage : matrices, indexes, etiquettes, inerties."""

    matrices: np.ndarray
    indexes: list[tuple[int, int]]
    labels: np.ndarray
    k: int
    seed: int
    inertia: float
    silhouette: float
    silhouette_by_k: pd.DataFrame = field(default_factory=pd.DataFrame)


def download_prices(
    tickers: list[str],
    start: str,
    end: str,
    retries: int = 3,
    pause: float = 2.0,
) -> pd.DataFrame:
    """Telecharge des prix de cloture ajustes, ticker par ticker.

    `yfinance` echoue parfois sur un lot complet : un ticker rate y revient
    avec des colonnes vides. On telecharge donc chaque ticker separement, avec
    reprises, et on echoue explicitement si un ticker reste introuvable.
    """
    import time

    import yfinance as yf

    frames: dict[str, pd.Series] = {}
    echecs: list[str] = []
    for ticker in tickers:
        serie: pd.Series | None = None
        for _ in range(retries):
            try:
                brut = yf.download(
                    ticker, start=start, end=end, progress=False,
                    auto_adjust=True, actions=False,
                )
            except Exception:  # noqa: BLE001 - reprise de reseau
                brut = None
            if brut is not None and not brut.empty:
                colonne = brut["Close"]
                if isinstance(colonne, pd.DataFrame):
                    colonne = colonne.iloc[:, 0]
                candidat = colonne.dropna()
                if not candidat.empty:
                    serie = candidat
                    break
            time.sleep(pause)
        if serie is None or serie.empty:
            echecs.append(ticker)
            continue
        frames[ticker] = serie
    if echecs:
        raise RuntimeError(f"telechargement impossible pour {echecs}")
    return pd.DataFrame(frames).dropna(how="all")


def local_normalisation(returns: pd.DataFrame, n: int = DEFAULT_LOCAL_N) -> pd.DataFrame:
    """Normalisation locale : moyenne et ecart-type glissants sur n points.

    Section "Local normalization" de l'article : chaque serie de rendements est
    normalisee par ses statistiques locales avant que la correlation ne soit
    agregee sur la fenetre.
    """
    moyenne = returns.rolling(n).mean()
    ecart = returns.rolling(n).std(ddof=1)
    z = (returns - moyenne) / ecart
    return z.replace([np.inf, -np.inf], np.nan)


def matrices_correlation(
    z: pd.DataFrame,
    window: int = DEFAULT_WINDOW,
    step: int = DEFAULT_STEP,
) -> tuple[np.ndarray, list[tuple[int, int]]]:
    """Une matrice de correlation par fenetre de `window` seances, pas de `step`."""
    indexes: list[tuple[int, int]] = []
    lignes: list[np.ndarray] = []
    for debut in range(0, len(z) - window + 1, step):
        bloc = z.iloc[debut: debut + window]
        if bloc.isna().any().any():
            continue
        indexes.append((debut, debut + window - 1))
        lignes.append(bloc.corr().values)
    if not lignes:
        raise ValueError("aucune fenetre complete : fenetre trop longue ou series lacunaires")
    return np.stack(lignes), indexes


def triangle_unique(matrice: np.ndarray) -> np.ndarray:
    """Entrees uniques d'une matrice de correlation (triangle strict, sans diagonale).

    Une matrice K x K de correlation porte K(K-1)/2 informations independantes ;
    aplatir la matrice entiere repeterait chaque paire deux fois et la fixerait
    a 1 sur la diagonale.
    """
    k = matrice.shape[1]
    iu = np.triu_indices(k, k=1)
    return matrice[:, iu[0], iu[1]]


def distance_similarity(matrices: np.ndarray) -> np.ndarray:
    """Distance entre matrices : 1 - correlation des entrees.

    Deux matrices tres proches (meme structure de correlation) ont une distance
    proche de 0 ; deux matrices opposees s'eloignent de 2.
    """
    m = len(matrices)
    distance = np.zeros((m, m))
    for i in range(m):
        for j in range(i + 1, m):
            a = matrices[i].ravel()
            b = matrices[j].ravel()
            if np.std(a) < 1e-12 or np.std(b) < 1e-12:
                d = 1.0
            else:
                d = 1.0 - float(np.corrcoef(a, b)[0, 1])
            distance[i, j] = distance[j, i] = d
    return distance


def correlation_states(
    returns: pd.DataFrame,
    window: int = DEFAULT_WINDOW,
    local_n: int = DEFAULT_LOCAL_N,
    step: int = DEFAULT_STEP,
    k: int = 4,
    seeds: tuple[int, ...] = DEFAULT_SEEDS,
) -> CorrelationStates:
    """Etiquette les fenetres par etat de structure de correlation.

    Le k-means porte sur les matrices aplaties (distance euclidienne) ; le
    classement des etats (silhouette) est mesure avec la distance de
    similarite de l'article. Les quatre graines rendent la variabilite de
    l'initialisation visible au lieu de la cacher.
    """
    z = local_normalisation(returns, local_n)
    matrices, indexes = matrices_correlation(z, window=window, step=step)
    distance = distance_similarity(matrices)
    features = triangle_unique(matrices)

    par_k: list[dict] = []
    for nombre in range(2, k + 3):
        for graine in seeds:
            modele = KMeans(n_clusters=nombre, n_init=10, random_state=graine)
            etiquettes = modele.fit_predict(features)
            par_k.append({
                "k": nombre,
                "graine": graine,
                "inertie": float(modele.inertia_),
                "silhouette": float(
                    silhouette_score(distance, etiquettes, metric="precomputed")
                ),
            })
    tableau = pd.DataFrame(par_k)

    modeles: list[tuple[int, float, float, np.ndarray]] = []
    for graine in seeds:
        modele = KMeans(n_clusters=k, n_init=10, random_state=graine)
        etiquettes = modele.fit_predict(features)
        silhouette = float(silhouette_score(distance, etiquettes, metric="precomputed"))
        modeles.append((graine, float(modele.inertia_), silhouette, etiquettes))
    meilleure = min(modeles, key=lambda m: m[1])

    return CorrelationStates(
        matrices=matrices,
        indexes=indexes,
        labels=meilleure[3],
        k=k,
        seed=meilleure[0],
        inertia=meilleure[1],
        silhouette=meilleure[2],
        silhouette_by_k=tableau,
    )


def state_statistics(
    labels: np.ndarray,
    spy_returns: pd.Series,
    indexes: list[tuple[int, int]],
    seuil_crise: float = -0.05,
) -> pd.DataFrame:
    """Repartition des etats et separation des fenetres de crise.

    Une fenetre est dite « de crise » quand le cumul du rendement SPY sur la
    fenetre passe sous `seuil_crise`.
    """
    table = pd.DataFrame({
        "fin": [spy_returns.index[b] for _, b in indexes],
        "etat": labels,
        "rendement_spy": [
            float(spy_returns.iloc[a: b + 1].sum()) for a, b in indexes
        ],
    })
    table["crise"] = table["rendement_spy"] < seuil_crise
    resume = table.groupby("etat").agg(
        n_fenetres=("crise", "size"),
        n_crise=("crise", "sum"),
        part_crise=("crise", "mean"),
        rendement_moyen=("rendement_spy", "mean"),
    )
    resume["part_crise"] = resume["part_crise"].round(4)
    resume["rendement_moyen"] = resume["rendement_moyen"].round(4)
    return resume


def temporal_persistence(
    labels: np.ndarray,
    n_perm: int = 2000,
    seed: int = 20261216,
) -> dict:
    """P(etiquette identique sur deux fenetres consecutive) contre permutations.

    Un decoupage purement chronologique donnerait 1 ; une partition qui ignore
    le temps donnerait 1/k. La mesure dit donc si les etats sont des « epochs »
    ou s'ils reapparaissent.
    """
    rng = np.random.default_rng(seed)
    observe = float(np.mean(labels[1:] == labels[:-1]))
    permutations = np.empty(n_perm)
    for i in range(n_perm):
        melange = rng.permutation(labels)
        permutations[i] = float(np.mean(melange[1:] == melange[:-1]))
    return {
        "observe": observe,
        "permutation_moyenne": float(permutations.mean()),
        "permutation_ic_95": (
            float(np.percentile(permutations, 2.5)),
            float(np.percentile(permutations, 97.5)),
        ),
        "z": float((observe - permutations.mean()) / (permutations.std() + 1e-18)),
    }


def erc_weights(covariance: np.ndarray, iterations: int = 2000, tol: float = 1e-12) -> np.ndarray:
    """Poids Equal Risk Contribution (Maillard, Roncalli & Teiletche, 2010).

    La condition ERC est `w_i (Sigma w)_i = 1/n` pour tout i : chaque actif
    porte la meme part de la variance du portefeuille. On la resout par
    l'iteration de point fixe de Spinu (2013), `w <- b / (Sigma w)` avec
    `b = 1/n`, amortie d'un facteur 2 : sans amortissement l'iteration oscille
    entre deux points sur certaines matrices.

    Témoin : sur une covariance diagonale, la solution ERC est exactement
    l'egalite des variances, donc `w_i` proportionnel a `1 / volatilite_i`.
    """
    n = covariance.shape[0]
    b = np.full(n, 1.0 / n)
    variances = np.diag(covariance)
    if np.any(variances <= 0):
        return np.ones(n) / n
    poids = 1.0 / np.sqrt(variances)
    poids = poids / poids.sum()
    for _ in range(iterations):
        marginal = covariance @ poids
        if np.any(marginal <= 0):
            break
        candidat = b / marginal
        candidat = candidat / candidat.sum()
        nouveau = 0.5 * poids + 0.5 * candidat
        ecart = float(np.max(np.abs(nouveau - poids)))
        poids = nouveau
        if ecart < tol:
            break
    return poids


def inverse_vol_weights(returns: pd.DataFrame) -> np.ndarray:
    """Ponderation inverse-volatilite (reference naive de l'allocation)."""
    vol = returns.std(ddof=1).values
    if np.any(vol <= 0):
        return np.ones(returns.shape[1]) / returns.shape[1]
    poids = 1.0 / vol
    return poids / poids.sum()


def dm_test(
    perte_a: np.ndarray,
    perte_b: np.ndarray,
    lag: int | None = None,
) -> dict:
    """Test de Diebold-Mariano sur la difference de pertes (ecart-type HAC).

    `perte_a` et `perte_b` sont deux series de pertes de meme longueur ; la
    difference est `perte_a - perte_b`, donc une moyenne negative signifie que
    la premiere estimation est meilleure.
    """
    d = np.asarray(perte_a, dtype=float) - np.asarray(perte_b, dtype=float)
    n = len(d)
    if n < 3:
        raise ValueError("series trop courte pour un test de Diebold-Mariano")
    moyenne = float(d.mean())
    ecarts = d - moyenne
    gamma0 = float((ecarts @ ecarts) / n)
    if lag is None:
        lag = int(np.floor(4 * (n / 100) ** (2 / 9)))
    variance = gamma0
    for k in range(1, lag + 1):
        covariance = float((ecarts[k:] @ ecarts[:-k]) / n)
        variance += 2 * (1.0 - k / (lag + 1)) * covariance
    variance = max(variance, 1e-18)
    dm = moyenne / np.sqrt(variance / n)
    return {
        "n": n,
        "moyenne_diff": moyenne,
        "dm": float(dm),
        "p_value": float(2 * (1 - stats.norm.cdf(abs(dm)))),
        "lag": lag,
    }


def backtest_monthly(
    returns: pd.DataFrame,
    dates_rebalance: list,
    weights_by_strategy: dict[str, list],
    cost_bps: float = 10.0,
) -> dict:
    """Portefeuilles mensuels ponderes, couts de transaction inclus.

    `weights_by_strategy[nom]` est une liste alignee sur `dates_rebalance` ; un
    element `None` signifie « pas de nouvelle estimation ce mois-ci » : les
    poids precedents sont reconduits. Le cout vaut `cost_bps` par unite de
    tour de portefeuille et s impute au premier jour de la periode.

    Le tour compte seulement le changement de poids cible d'une date a l'autre.
    Entre deux dates, le portefeuille est suppose ramene chaque jour a ses poids
    cibles, sans frais : le cout est donc sous-estime, y compris pour
    l'equiponderation, dont le cout affiche est nul.
    """
    cout = cost_bps / 10000.0
    n_assets = returns.shape[1]
    resultats = {nom: pd.Series(0.0, index=returns.index) for nom in weights_by_strategy}
    poids_precedents: dict[str, np.ndarray | None] = {nom: None for nom in weights_by_strategy}
    couts: dict[str, float] = {nom: 0.0 for nom in weights_by_strategy}

    for i, date_r in enumerate(dates_rebalance):
        idx_r = int(returns.index.get_loc(date_r))
        # Les poids decides a la cloture de `date_r` courent jusqu'a la cloture de la
        # date suivante INCLUSE : la seance de rebalancement appartient encore a la
        # periode qui se termine (sinon son rendement ne va a aucun portefeuille).
        fin = (
            int(returns.index.get_loc(dates_rebalance[i + 1])) + 1
            if i + 1 < len(dates_rebalance) else len(returns)
        )
        for nom, serie_poids in weights_by_strategy.items():
            poids = serie_poids[i]
            if poids is None:
                poids = poids_precedents[nom]
                if poids is None:
                    poids = np.ones(n_assets) / n_assets
            else:
                poids = np.asarray(poids, dtype=float)
            poids_avant = poids_precedents[nom]
            if fin > idx_r + 1:
                bloc = returns.iloc[idx_r + 1: fin]
                resultats[nom].iloc[idx_r + 1: fin] = bloc.values @ poids
            if poids_avant is not None:
                cout_t = cout * float(np.sum(np.abs(poids - poids_avant)))
                couts[nom] += cout_t
                if idx_r + 1 < len(resultats[nom]):
                    resultats[nom].iloc[idx_r + 1] -= cout_t
            poids_precedents[nom] = poids
    return {"rendements": resultats, "couts": couts}


def performance_metrics(series: pd.Series, periods_per_year: int = 252) -> dict:
    """Cumul, CAGR, Sharpe, pire baisse et volatilite d'une serie de rendements."""
    serie = series.dropna()
    if serie.empty:
        return {"cumul": 0.0, "cagr": 0.0, "sharpe": 0.0, "maxdd": 0.0, "vol": 0.0}
    capital = (1.0 + serie).cumprod()
    annees = len(serie) / periods_per_year
    ecart = float(serie.std(ddof=1))
    # Une serie quasi constante donne un ecart-type de l'ordre de 1e-19 :
    # le seuil relatif evite un Sharpe de 1e17.
    seuil = 1e-12 * max(1.0, float(abs(serie.mean())))
    return {
        "cumul": float(capital.iloc[-1] - 1.0),
        "cagr": float(capital.iloc[-1] ** (1.0 / annees) - 1.0) if annees > 0 else 0.0,
        "sharpe": (
            float(serie.mean() / ecart * np.sqrt(periods_per_year))
            if ecart > seuil else 0.0
        ),
        "maxdd": float((capital / capital.cummax() - 1.0).min()),
        "vol": ecart * np.sqrt(periods_per_year),
    }


def monthly_rebalance_dates(returns: pd.DataFrame) -> list:
    """Derniere seance de chaque mois couvert par les rendements."""
    groupes = returns.index.to_series().groupby(
        [returns.index.year, returns.index.month]
    ).max()
    return list(groupes)


if __name__ == "__main__":  # pragma: no cover - usage manuel
    import sys
    from pathlib import Path

    sys.path.insert(0, str(Path(__file__).resolve().parent))
    from correlation_states import correlation_states, download_prices  # noqa: PLC0415

    tickers = ["SPY", "XLB", "XLE", "XLF", "XLI", "XLK", "XLP", "XLU", "XLV", "XLY", "XLRE"]
    prix = download_prices(tickers, "2015-07-01", "2026-12-01").dropna()
    rendements = prix.pct_change().dropna()
    etats = correlation_states(rendements)
    print(f"k = {etats.k} (graine {etats.seed}), silhouette = {etats.silhouette:.4f}")
    print("tailles des etats :", np.bincount(etats.labels))
