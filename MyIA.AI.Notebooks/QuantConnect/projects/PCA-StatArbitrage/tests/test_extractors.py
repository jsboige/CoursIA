"""Tests des extracteurs de signal de ``PCA-StatArbitrage/residuals.py`` (issue #31791, tranche 2).

- ``zscore_signal`` reproduit a l'identique le calcul en ligne de l'ancien
  ``_get_weights`` : le chemin par defaut de l'algorithme ne change aucun ordre.
- ``fourier_signal`` lit l'ecart a une tendance basse frequence : nul sur une
  tendance pure, du signe d'un choc final, insensible au niveau.
- ``centered_log_prices`` et ``permute_rows`` preparent le contraste
  « rendements bruts » et le temoin permute.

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

from residuals import (  # noqa: E402
    centered_log_prices,
    fourier_signal,
    pca_residuals,
    permute_rows,
    zscore_signal,
)


def _panier(seed: int, n_jours: int = 60, n_titres: int = 25) -> pd.DataFrame:
    rng = np.random.default_rng(seed)
    facteur = rng.normal(0, 0.01, size=(n_jours, 1))
    idio = rng.normal(0, 0.015, size=(n_jours, n_titres))
    rendements = facteur * rng.uniform(0.5, 1.5, size=(1, n_titres)) + idio
    prix = 50 * np.exp(np.cumsum(rendements, axis=0))
    dates = pd.bdate_range("2020-01-01", periods=n_jours)
    return pd.DataFrame(prix, index=dates, columns=[f"T{i:02d}" for i in range(n_titres)])


@pytest.mark.parametrize("seed", [0, 1, 7, 42, 99])
def test_zscore_signal_identique_au_calcul_en_ligne(seed):
    resids = pca_residuals(_panier(seed), 3).residuals
    attendu = ((resids - resids.mean()) / resids.std()).iloc[-1]
    pd.testing.assert_series_equal(zscore_signal(resids), attendu)


def test_fourier_nul_sur_une_tendance_lisse():
    t = np.arange(30, dtype=float)
    lisse = pd.DataFrame({"A": np.cos(np.pi * t / 29), "B": 0.5 * np.cos(np.pi * t / 29) + 2})
    bruit = np.random.default_rng(3).normal(0, 1e-3, size=(30, 2))
    score = fourier_signal(lisse + bruit, window=30, keep=3)
    assert score.abs().max() < 3.5  # aucun ecart structurel : seul le bruit reste


def test_fourier_signe_du_choc_final():
    rng = np.random.default_rng(5)
    base = rng.normal(0, 0.1, size=(30, 2)).cumsum(axis=0)
    df = pd.DataFrame(base, columns=["bas", "haut"])
    df.iloc[-1, 0] -= 2.0
    df.iloc[-1, 1] += 2.0
    score = fourier_signal(df, window=30, keep=3)
    assert score["bas"] < -1.5
    assert score["haut"] > 1.5


def test_fourier_invariant_au_niveau_et_a_l_echelle():
    resids = pca_residuals(_panier(11), 3).residuals
    s1 = fourier_signal(resids)
    s2 = fourier_signal(resids * 4.0 + 10.0)
    pd.testing.assert_series_equal(s1, s2, check_exact=False, rtol=1e-9)


def test_fourier_ne_lit_que_la_fenetre():
    resids = pca_residuals(_panier(12), 3).residuals
    altere = resids.copy()
    altere.iloc[:30] = 0.0  # tout ce qui precede les 30 dernieres seances
    pd.testing.assert_series_equal(fourier_signal(resids), fourier_signal(altere))


def test_fourier_refuse_keep_nul():
    with pytest.raises(ValueError):
        fourier_signal(pd.DataFrame({"A": np.arange(30.0)}), keep=0)


def test_centered_log_prices():
    prix = _panier(13)
    prix.iloc[5, 2] = np.nan
    brut = centered_log_prices(prix)
    assert prix.columns[2] not in brut.columns
    np.testing.assert_allclose(brut.mean().to_numpy(), 0.0, atol=1e-12)
    np.testing.assert_allclose(
        brut.iloc[-1].to_numpy(),
        (np.log(prix.drop(columns=prix.columns[2])) - np.log(prix.drop(columns=prix.columns[2])).mean()).iloc[-1].to_numpy(),
    )
    assert centered_log_prices(prix, lookback=20).shape[0] == 20


def test_permute_rows_conserve_les_coupes_et_detruit_l_ordre():
    resids = pca_residuals(_panier(14), 3).residuals
    melange = permute_rows(resids, np.random.default_rng(0))
    assert list(melange.index) == list(resids.index)
    lignes_avant = {tuple(r) for r in resids.round(12).to_numpy()}
    lignes_apres = {tuple(r) for r in melange.round(12).to_numpy()}
    assert lignes_avant == lignes_apres  # memes seances, ordre change
    assert not melange.equals(resids)
    # meme graine, meme melange : le temoin est reproductible
    pd.testing.assert_frame_equal(melange, permute_rows(resids, np.random.default_rng(0)))
