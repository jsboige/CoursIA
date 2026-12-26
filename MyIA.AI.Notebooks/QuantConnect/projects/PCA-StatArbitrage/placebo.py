"""Témoin de recherche à rotation cible constante, hors pipeline LEAN."""

import numpy as np
import pandas as pd


def permute_weight_labels(weights: pd.DataFrame, *, seed: int) -> pd.DataFrame:
    """Réattribue les trajectoires de poids à d'autres titres de l'univers.

    Les lignes sont des dates ordonnées, les colonnes des titres présents sur
    toute la période. Un poids nul est autorisé, une donnée manquante ne l'est
    pas. La permutation est fixe dans le temps et ne laisse aucun titre à sa
    place. Elle préserve l'exposition brute, l'exposition nette et la norme L1
    de chaque changement de poids cible. Elle ne préserve pas le bêta, les
    expositions sectorielles ni les frais d'exécution. Comparer les rendements
    en gardant les étiquettes des rendements inchangées.
    """
    if len(weights) < 2 or weights.shape[1] < 2:
        raise ValueError("Il faut au moins deux dates et deux titres.")
    if not weights.index.is_unique or not weights.index.is_monotonic_increasing:
        raise ValueError("Les dates doivent être uniques et croissantes.")
    if not weights.columns.is_unique:
        raise ValueError("Les titres doivent être uniques.")
    if any(dtype.kind not in "iuf" for dtype in weights.dtypes):
        raise ValueError("Les poids doivent être numériques, hors complexes.")
    if not np.isfinite(weights.to_numpy(dtype=float, na_value=np.nan)).all():
        raise ValueError("Les poids doivent être finis sur tout l'univers.")

    # Sattolo : un seul cycle, donc aucun actif ne garde sa propre trajectoire.
    rng = np.random.default_rng(seed)
    positions = np.arange(weights.shape[1])
    for i in range(len(positions) - 1, 0, -1):
        j = rng.integers(i)
        positions[i], positions[j] = positions[j], positions[i]
    result = weights.iloc[:, positions].copy()
    result.columns = weights.columns
    return result
