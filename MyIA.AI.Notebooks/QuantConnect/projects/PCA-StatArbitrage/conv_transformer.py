"""Extracteur « transformer convolutionnel » de l'arbitrage statistique (issue #31791, tranche 3a).

Reference : Guijarro-Ordonez, Pelger, Zanotti, « Deep Learning Statistical
Arbitrage », arXiv:2106.04028v2. Ce qui suit vient de la copie archivee
(section III.A, annexes C.1 et C.2, tableau A.II) :

- un CNN a 2 couches, D = 8 filtres de taille 2, avec biais, normalisation
  d'instance avant chaque ReLU et connexion residuelle (equations A.1 a A.3) ;
- un transformer a une couche, H = 4 tetes, couche intermediaire de 2D unites,
  dropout 0,25 (annexe C.2) ;
- le signal est la sortie du transformer au dernier pas de la fenetre, h_L
  (section II, note 9 : la matrice complete donne des resultats semblables) ;
- signal et allocation sont estimes ensemble sur un objectif de Sharpe, avec
  des poids normes en L1 (equations 4 et 5), par Adam : taux 0,001,
  100 epoques, lots de 125 seances, 30 seances lues.

Ecarts au papier, ecrits ici pour ne pas etre masques :

- l'allocation est une couche lineaire sur h_L ; le papier y met un petit
  reseau feedforward ;
- l'algorithme ``main.py`` reequilibre chaque mois : l'objectif porte sur le
  rendement des ``horizon`` seances suivantes (21 par defaut), et non du jour
  suivant ;
- on detient les titres eux-memes, pas des portefeuilles de residus : les poids
  sont centres en coupe (neutres en dollars) puis normes en L1, et l'objectif
  porte sur les rendements centres en coupe, pour que le reseau ne puisse pas
  apprendre une simple exposition au marche ;
- l'entrainement couvre 500 seances, contre 1 000 dans le papier, et ne garde
  qu'une seance d'echantillon sur 5 (parametre ``stride``), pour tenir le
  temps de calcul d'un noeud de backtest : mesure du 21/12/2026 sur 2 coeurs,
  1,7 s par pas pour 100 titres et 125 seances, dont 95 % dans le
  transformer ; un entrainement complet prend 536 s si l'on garde toutes les
  seances (pres de la limite de 10 minutes par boucle de LEAN, et 18
  entrainements par backtest), 120 s au pas de 5 ; les residus d'entrainement
  viennent d'une seule ACP sur cette fenetre (les facteurs voient toute la
  fenetre d'entrainement, jamais la seance de decision).

Le module ne depend que de ``numpy``, ``pandas`` et ``torch`` ; il ne connait
pas ``AlgorithmImports``, et un carnet de recherche peut l'importer tel quel.
"""
from __future__ import annotations

from typing import NamedTuple

import numpy as np
import pandas as pd
import torch
from torch import nn

LOOKBACK = 30
"""Seances lues par le reseau (LKB du tableau A.II)."""

FILTERS = 8
"""Filtres de chaque couche convolutionnelle (D)."""

FILTER_SIZE = 2
"""Taille des filtres, en seances (Dsize)."""

HEADS = 4
"""Tetes d'attention du transformer (ATT)."""

HIDDEN = 2 * FILTERS
"""Unites de la couche intermediaire du transformer (HDN = 2D)."""

DROPOUT = 0.25
"""Taux de dropout du transformer (DRP)."""

LEARNING_RATE = 1e-3
"""Taux d'apprentissage d'Adam (LR)."""

EPOCHS = 100
"""Epoques d'optimisation (EPCH)."""

BATCH_DAYS = 125
"""Seances par lot (BTCH)."""


class ConvTransformer(nn.Module):
    """CNN causal a 2 couches suivi d'un transformer a une couche ; une sortie par fenetre.

    L'entree est un lot de fenetres de ``L`` seances (forme ``(lot, L)``) ; la
    sortie est le poids brut de chaque fenetre (forme ``(lot,)``), avant la
    normalisation en coupe de :func:`neutral_l1`.
    """

    def __init__(
        self,
        filters: int = FILTERS,
        filter_size: int = FILTER_SIZE,
        heads: int = HEADS,
        hidden: int = HIDDEN,
        dropout: float = DROPOUT,
    ) -> None:
        super().__init__()
        if filters % heads:
            raise ValueError("le nombre de tetes doit diviser le nombre de filtres")
        self.filter_size = filter_size
        # Equations A.1 et A.2 : convolution causale avec biais, puis
        # normalisation d'instance sur les L seances et ReLU.
        self.conv0 = nn.Conv1d(1, filters, filter_size)
        self.conv1 = nn.Conv1d(filters, filters, filter_size)
        self.norm0 = nn.InstanceNorm1d(filters)
        self.norm1 = nn.InstanceNorm1d(filters)
        # Annexe C.2 : un transformer a une couche (Vaswani et al., 2017).
        self.encoder = nn.TransformerEncoderLayer(
            d_model=filters,
            nhead=heads,
            dim_feedforward=hidden,
            dropout=dropout,
            batch_first=True,
        )
        # Allocation : lineaire sur h_L (ecart au papier, voir le module).
        self.allocation = nn.Linear(filters, 1)

    def forward(self, x: torch.Tensor) -> torch.Tensor:
        x0 = x.unsqueeze(1)
        # Remplissage a gauche seulement : la sortie au pas l ne lit que les
        # seances l, l-1, ... (convolution causale).
        pad = (self.filter_size - 1, 0)
        x1 = torch.relu(self.norm0(self.conv0(nn.functional.pad(x0, pad))))
        x2 = torch.relu(self.norm1(self.conv1(nn.functional.pad(x1, pad))))
        # Equation A.3 : connexion residuelle, l'entree ajoutee a chaque filtre.
        features = (x2 + x0).transpose(1, 2)
        hidden = self.encoder(features)
        return self.allocation(hidden[:, -1, :]).squeeze(-1)


def cumulative_windows(values: np.ndarray, lookback: int = LOOKBACK) -> np.ndarray:
    """Fenetres cumulees de chaque colonne, une par seance de fin possible.

    La fenetre qui finit a la seance ``t`` vaut ``values[t-lookback+1 : t+1]``
    moins ``values[t-lookback]`` : le chemin parcouru depuis la veille de la
    fenetre, comme les residus cumules du papier, qui partent de zero.

    Args:
        values: tableau ``(T, N)``, une ligne par seance, une colonne par titre.
        lookback: longueur des fenetres.

    Returns:
        Un tableau ``(T - lookback, N, lookback)`` ; la fenetre d'indice ``k``
        finit a la seance ``k + lookback``.
    """
    if values.shape[0] <= lookback:
        return np.empty((0, values.shape[1], lookback))
    view = np.lib.stride_tricks.sliding_window_view(values, lookback + 1, axis=0)
    return view[..., 1:] - view[..., :1]


def training_panel(
    series: pd.DataFrame,
    prices: pd.DataFrame,
    lookback: int = LOOKBACK,
    horizon: int = 21,
    stride: int = 1,
) -> tuple[np.ndarray, np.ndarray]:
    """Echantillon d'entrainement : fenetres d'entree et rendements a venir, centres en coupe.

    Pour chaque seance ``t`` dont le rendement sur ``horizon`` seances est deja
    connu dans ``prices``, l'entree est la fenetre cumulee qui finit a ``t``
    (:func:`cumulative_windows`) et la cible est le rendement simple de chaque
    titre de ``t`` a ``t + horizon``, moins la moyenne de la coupe.

    Args:
        series: serie lue par le reseau (residus d'ACP, log-prix centres...),
            une colonne par titre.
        prices: prix de cloture, memes seances ; seules les colonnes de
            ``series`` sont lues.
        lookback: longueur des fenetres.
        horizon: seances de detention.
        stride: une seance d'echantillon toutes les ``stride`` seances, en
            partant de la plus recente (toujours gardee). Deux cibles voisines
            partagent ``horizon - 1`` seances sur ``horizon`` : espacer les
            echantillons perd peu d'information et divise d'autant le calcul.

    Returns:
        ``(fenetres, cibles)``, de formes ``(S, N, lookback)`` et ``(S, N)``,
        en ``float32`` ; ``S`` vaut zero si l'historique est trop court. Les
        titres dont une valeur manque sont ecartes.
    """
    if stride < 1:
        raise ValueError("stride doit valoir au moins 1")
    columns = [
        column for column in series.columns
        if column in prices.columns
        and np.isfinite(series[column].to_numpy(dtype=float)).all()
        and np.isfinite(prices[column].to_numpy(dtype=float)).all()
    ]
    values = series[columns].to_numpy(dtype=float)
    closes = prices[columns].to_numpy(dtype=float)
    samples = len(values) - horizon - lookback
    if samples <= 0 or not columns:
        return (
            np.empty((0, len(columns), lookback), dtype=np.float32),
            np.empty((0, len(columns)), dtype=np.float32),
        )
    windows = cumulative_windows(values, lookback)[:samples]
    forward = closes[horizon:] / closes[:-horizon] - 1.0
    targets = forward[lookback:lookback + samples]
    targets = targets - targets.mean(axis=1, keepdims=True)
    kept = np.arange(samples - 1, -1, -stride)[::-1]
    return windows[kept].astype(np.float32), targets[kept].astype(np.float32)


def neutral_l1(raw: torch.Tensor) -> torch.Tensor:
    """Poids neutres en dollars et de norme L1 egale a 1, sur la derniere dimension."""
    centred = raw - raw.mean(dim=-1, keepdim=True)
    return centred / centred.abs().sum(dim=-1, keepdim=True).clamp_min(1e-12)


def sharpe_loss(weights: torch.Tensor, returns: torch.Tensor) -> torch.Tensor:
    """Oppose du Sharpe (par periode, non annualise) du portefeuille ``weights``."""
    portfolio = (weights * returns).sum(dim=-1)
    return -(portfolio.mean() / portfolio.std().clamp_min(1e-8))


class TrainingReport(NamedTuple):
    """Ce que :func:`train_conv_transformer` rend a cote du reseau."""

    samples: int
    """Seances d'entrainement."""

    stocks: int
    """Titres de la coupe."""

    in_sample_sharpe: float
    """Sharpe par periode du portefeuille appris, sur l'echantillon d'entrainement."""


def train_conv_transformer(
    windows: np.ndarray,
    targets: np.ndarray,
    seed: int = 0,
    epochs: int = EPOCHS,
    batch_days: int = BATCH_DAYS,
    learning_rate: float = LEARNING_RATE,
) -> tuple[ConvTransformer, TrainingReport]:
    """Entraine le reseau sur l'objectif de Sharpe du papier (equation 4).

    A chaque pas, un lot de seances est tire sans remise ; le reseau donne un
    poids brut a chaque titre de chaque seance, :func:`neutral_l1` les rend
    neutres en dollars et de norme L1 egale a 1, et la perte est l'oppose du
    Sharpe du portefeuille sur le lot.

    Args:
        windows: fenetres ``(S, N, L)`` de :func:`training_panel`.
        targets: rendements centres ``(S, N)`` de :func:`training_panel`.
        seed: graine de l'initialisation, du dropout et de l'ordre des lots.
        epochs: passes sur l'echantillon.
        batch_days: seances par lot ; un lot d'une seule seance est saute
            (son ecart-type n'existe pas).
        learning_rate: taux d'Adam.

    Returns:
        Le reseau en mode evaluation et son :class:`TrainingReport`.
    """
    samples, stocks, lookback = windows.shape
    if samples < 2 or stocks < 2:
        raise ValueError("il faut au moins deux seances et deux titres")
    torch.manual_seed(seed)
    rng = np.random.default_rng(seed)
    model = ConvTransformer()
    optimizer = torch.optim.Adam(model.parameters(), lr=learning_rate)
    inputs = torch.from_numpy(np.ascontiguousarray(windows, dtype=np.float32))
    outputs = torch.from_numpy(np.ascontiguousarray(targets, dtype=np.float32))

    model.train()
    for _ in range(epochs):
        order = rng.permutation(samples)
        for start in range(0, samples, batch_days):
            batch = order[start:start + batch_days]
            if len(batch) < 2:
                continue
            raw = model(inputs[batch].reshape(-1, lookback)).reshape(len(batch), stocks)
            loss = sharpe_loss(neutral_l1(raw), outputs[batch])
            optimizer.zero_grad()
            loss.backward()
            optimizer.step()

    model.eval()
    with torch.no_grad():
        raw = model(inputs.reshape(-1, lookback)).reshape(samples, stocks)
        sharpe = -float(sharpe_loss(neutral_l1(raw), outputs))
    return model, TrainingReport(samples, stocks, sharpe)


def conv_transformer_weights(
    model: ConvTransformer,
    series: pd.DataFrame,
    lookback: int = LOOKBACK,
) -> pd.Series:
    """Poids cibles de la derniere seance : neutres en dollars, norme L1 egale a 1.

    Args:
        model: reseau entraine (:func:`train_conv_transformer`).
        series: meme nature de serie que celle de l'entrainement, une colonne
            par titre ; les colonnes dont une valeur manque sont ecartees.
        lookback: longueur de la fenetre lue.

    Returns:
        Le poids de chaque titre, du plus grand au plus petit ; une serie vide
        si moins de deux titres ou si l'historique est trop court.
    """
    complete = series.loc[:, np.isfinite(series.to_numpy(dtype=float)).all(axis=0)]
    if complete.shape[1] < 2 or len(complete) <= lookback:
        return pd.Series(dtype=float)
    window = cumulative_windows(complete.to_numpy(dtype=float)[-(lookback + 1):], lookback)[0]
    with torch.no_grad():
        raw = model(torch.from_numpy(window.astype(np.float32)))
        weights = neutral_l1(raw).numpy().astype(float)
    return pd.Series(weights, index=complete.columns).sort_values(ascending=False)


def months_between(earlier, later) -> int:
    """Nombre de mois calendaires entre deux dates (``later`` moins ``earlier``)."""
    return (later.year - earlier.year) * 12 + later.month - earlier.month
