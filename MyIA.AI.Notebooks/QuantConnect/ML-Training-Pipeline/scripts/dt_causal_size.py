"""Evaluation causale du Decision Transformer a deux tetes (action et taille).

Extension a ``sweep_l6_dt_extension.py`` du protocole d'evaluation causal du
L4 (``validate_xrp_dt.dt_causal_positions``, #21187), pour le modele a deux
tetes ``model(states, actions, sizes, rtg, attention_mask)``, qui rend
``(action_logits, size_logits)`` (#36421).

Le chemin de test du balayage L6 construisait les trajectoires du fold de
test par ``build_trajectories_with_size`` et nourrissait le modele avec leur
RTG realise -- ``rtg[t] = rewards[t] + rtg[t + 1]``, la somme des recompenses
futures : chaque prediction lisait les rendements qu'elle devait piloter, le
defaut que #21187 a retire du L4. Les predictions etaient de plus alignees sur
``test_prices[window + j]`` alors que la fenetre j avait vu la ligne
``window + j + C - 1``.

``dt_causal_decisions`` reprend la logique de ``dt_causal_positions`` : une
decision par ligne, dont aucune entree ne depend d'une donnee posterieure a
la ligne k-2, et un RTG d'entree fixe par le calendrier d'entrainement. Un
resultat evalue par ce chemin declare son protocole -- ``eval_protocol =
CAUSAL_EVAL_PROTOCOL`` et ``rtg_mode = "fixed-schedule"`` -- comme les
appelants du L4 (les deux dans ``validate_xrp_dt``).

Semantique du modele entraine (``build_trajectories_with_size``,
``create_sequence_batches_with_size``) : la trajectoire j porte l'etat
``features[t-W:t]`` (lignes <= t-1), l'action et la taille du professeur a la
ligne t = W+j. Dans une fenetre de C pas, le logit de la derniere position
predit l'action et la taille de la trajectoire suivante, soit celles de la
ligne W+i+C, qui pilotent le rendement de cette ligne a la suivante.

Usage, sur le fold de test d'un walk-forward ::

    rtg_step = train_rtg_per_step(train_trajs)   # validate_xrp_dt
    actions, sizes, first_k = dt_causal_decisions(
        model, test_prices, test_features_norm, window, context_length,
        rtg_step, batch_size=64, device=device)
    dt_rets = simulate_dual_head_portfolio(       # sweep_l6_dt_extension
        test_prices, actions, sizes, commission_bps=commission_bps)

``actions`` et ``sizes`` ont la longueur du fold de test et sont nuls avant
``first_k = window + context_length`` : sans decision du modele, la position
reste a plat. La decision de la ligne k portant le rendement de la ligne k a
la ligne k+1, la serie du modele a comparer au buy-and-hold commence a
``first_k``.
"""

from __future__ import annotations

import sys
from pathlib import Path

import numpy as np
import torch

SCRIPT_DIR = Path(__file__).resolve().parent
if str(SCRIPT_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPT_DIR))

from validate_xrp_dt import teacher_actions  # noqa: E402

# Seuils de conviction du professeur de taille (build_trajectories_with_size).
SIZE_STRONG_THR = 0.03
SIZE_WEAK_THR = 0.01


def teacher_sizes(prices: np.ndarray, window: int) -> np.ndarray:
    """Classes de taille du professeur du balayage, ligne par ligne.

    0 = quart de poids, 1 = moitie, 2 = plein poids, selon la force du meme
    momentum que ``validate_xrp_dt.teacher_actions`` : ``abs(past_return)``
    superieur a ``SIZE_STRONG_THR``, a ``SIZE_WEAK_THR``, sinon. Regle de
    ``build_trajectories_with_size`` ; la ligne i ne lit que les prix <= i-1,
    et la valeur est nulle avant ``window``.
    """
    n = len(prices)
    sizes = np.zeros(n, dtype=np.int64)
    if window < 1 or n <= window:
        return sizes
    reference = prices[0:n - window]
    magnitude = np.abs((prices[window - 1:n - 1] - reference) / (reference + 1e-8))
    sizes[window:] = (magnitude > SIZE_WEAK_THR).astype(np.int64) + (
        magnitude > SIZE_STRONG_THR
    ).astype(np.int64)
    return sizes


@torch.no_grad()
def dt_causal_decisions(
    model,
    prices: np.ndarray,
    features_norm: np.ndarray,
    window: int,
    context_length: int,
    rtg_per_step: float,
    batch_size: int,
    device: str,
    rtg_rows: np.ndarray | None = None,
) -> tuple[np.ndarray, np.ndarray, int]:
    """Decisions (action, taille) non anticipatives, une par ligne du test.

    Rend ``(actions, sizes, first_k)`` : ``actions`` et ``sizes`` ont la
    longueur ``len(prices)`` et sont indexes par ligne, nuls avant
    ``first_k = window + context_length``, premiere ligne decidee par le
    modele. La decision de la ligne k -- argmax des deux tetes sur la derniere
    position de la fenetre de trajectoires ``k-W-C .. k-W-1`` -- pilote le
    rendement de la ligne k a la ligne k+1. Ses entrees : etats sur les
    lignes <= k-2, actions et tailles du professeur sur les lignes <= k-1
    (calculees sur les prix <= k-2), RTG du calendrier fixe. Aucune ne depend
    d'une donnee posterieure a la ligne k-2.

    ``rtg_rows`` (longueur ``len(prices)``, indexe par ligne) remplace le
    calendrier ``rtg_per_step * (n - ligne)``, alors ignore. La causalite ne
    tient que si ``rtg_rows[t]`` ne depend d'aucune donnee posterieure a la
    ligne k-2 : le calendrier fixe la preserve, le RTG realise du fold de test
    la rompt -- c'est la condition de fuite du temoin negatif des tests.
    """
    model.eval()
    n = len(prices)
    C = context_length
    first_k = window + C
    actions = np.zeros(n, dtype=np.int64)
    sizes = np.zeros(n, dtype=np.int64)
    n_windows = n - 1 - first_k
    if n_windows <= 0:
        return actions, sizes, first_k

    rows = np.arange(window, n)  # ligne de chaque trajectoire j = rows[j]
    feats = np.asarray(features_norm, dtype=np.float32)
    states_all = np.stack([feats[t - window:t].reshape(-1) for t in rows])
    actions_all = teacher_actions(prices, window)[rows]
    sizes_all = teacher_sizes(prices, window)[rows]
    if rtg_rows is None:
        rtg_all = (rtg_per_step * (n - rows)).astype(np.float32)
    else:
        rtg_rows = np.asarray(rtg_rows, dtype=np.float32).reshape(-1)
        if len(rtg_rows) != n:
            raise ValueError(f"rtg_rows: {len(rtg_rows)} lignes, {n} attendues")
        rtg_all = rtg_rows[rows]

    offsets = np.arange(C)
    for start in range(0, n_windows, batch_size):
        idx = np.arange(start, min(start + batch_size, n_windows))
        traj = idx[:, None] + offsets[None, :]  # [B, C]
        states = torch.as_tensor(states_all[traj], device=device)
        teacher_actions_in = torch.as_tensor(actions_all[traj], device=device)
        teacher_sizes_in = torch.as_tensor(sizes_all[traj], device=device)
        rtg = torch.as_tensor(rtg_all[traj][..., None], device=device)
        mask = torch.ones(traj.shape, dtype=torch.float32, device=device)
        action_logits, size_logits = model(
            states, teacher_actions_in, teacher_sizes_in, rtg, attention_mask=mask
        )
        k = first_k + idx
        actions[k] = action_logits[:, -1, :].argmax(dim=-1).cpu().numpy()
        sizes[k] = size_logits[:, -1, :].argmax(dim=-1).cpu().numpy()
    return actions, sizes, first_k
