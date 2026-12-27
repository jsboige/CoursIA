"""Tests hermetiques de l'organe `correlation_states`.

Le module teste est le companion script
`MyIA.AI.Notebooks/QuantConnect/research/correlation_states.py`, utilise par le
carnet `QCResearch-27-Correlation-States-Python.ipynb` (etat de marche lu dans
la structure de correlation, Münnix et al. 2012).

Les tests ne touchent pas le reseau : tout part de series synthetiques ou de
matrices construites a la main.
"""

from __future__ import annotations

import sys
from pathlib import Path

import numpy as np
import pandas as pd
import pytest

RECHERCHE_DIR = (
    Path(__file__).resolve().parents[2]
    / "MyIA.AI.Notebooks"
    / "QuantConnect"
    / "research"
)
if str(RECHERCHE_DIR) not in sys.path:
    sys.path.insert(0, str(RECHERCHE_DIR))

from correlation_states import (  # noqa: E402
    backtest_monthly,
    correlation_states,
    dm_test,
    distance_similarity,
    erc_weights,
    inverse_vol_weights,
    local_normalisation,
    matrices_correlation,
    monthly_rebalance_dates,
    performance_metrics,
    state_statistics,
    temporal_persistence,
    triangle_unique,
)


def _rendements(n: int = 400, k: int = 4, graine: int = 0) -> pd.DataFrame:
    """Series de rendements synthetiques correlees."""
    rng = np.random.default_rng(graine)
    facteur = rng.normal(0.0, 0.01, size=(n, 1))
    bruit = rng.normal(0.0, 0.008, size=(n, k))
    valeurs = facteur + bruit
    index = pd.bdate_range("2016-01-04", periods=n)
    return pd.DataFrame(valeurs, index=index, columns=[f"A{i}" for i in range(k)])


# --- normalisation locale ----------------------------------------------------


def test_local_normalisation_centre_echelle_glissante():
    rendements = _rendements(120)
    z = local_normalisation(rendements, n=13)
    # Les premieres valeurs sont NaN (fenetre glissante incomplete)
    assert z.iloc[:12].isna().all().all()
    assert not z.iloc[13:].isna().any().any()
    # Chaque valeur est centree et reduite par sa propre fenetre glissante
    for position in (20, 60, 100):
        fenetre = rendements.iloc[position - 12: position + 1]
        attendu = (
            rendements.iloc[position] - fenetre.mean()
        ) / fenetre.std(ddof=1)
        for colonne in rendements.columns:
            assert z[colonne].iloc[position] == pytest.approx(attendu[colonne], rel=1e-9)


def test_local_normalisation_ne_laisse_pas_de_inf():
    rendements = _rendements(80)
    z = local_normalisation(rendements, n=13)
    valeurs = z.to_numpy()
    finis = valeurs[np.isfinite(valeurs)]
    assert finis.size > 0
    assert np.isfinite(finis).all()
    assert not np.isinf(valeurs).any()


# --- matrices de correlation -------------------------------------------------


def test_matrices_correlation_shape_et_index():
    rendements = _rendements(200, k=4)
    z = local_normalisation(rendements, n=13)
    matrices, indexes = matrices_correlation(z, window=42, step=21)
    assert matrices.shape == (len(indexes), 4, 4)
    assert len(indexes) == len(matrices)
    for debut, fin in indexes:
        assert fin - debut + 1 == 42
    # La correlation d'une serie avec elle-meme vaut 1
    assert np.allclose(np.diagonal(matrices, axis1=1, axis2=2), 1.0)


def test_matrices_correlation_refuse_fenetre_vide():
    rendements = _rendements(30, k=3)
    z = local_normalisation(rendements, n=13)
    with pytest.raises(ValueError):
        matrices_correlation(z, window=42, step=21)


def test_triangle_unique_enleve_diagonale_et_doublons():
    matrice = np.array([[1.0, 0.5, -0.2], [0.5, 1.0, 0.3], [-0.2, 0.3, 1.0]])
    features = triangle_unique(matrice[None, :, :])
    assert features.shape == (1, 3)
    assert np.allclose(features[0], [0.5, -0.2, 0.3])


# --- distance de similarite --------------------------------------------------


def test_distance_similarity_proprietes():
    a = np.array([[1.0, 0.8, 0.1], [0.8, 1.0, 0.2], [0.1, 0.2, 1.0]])
    b = np.array([[1.0, 0.1, 0.7], [0.1, 1.0, 0.3], [0.7, 0.3, 1.0]])
    matrices = np.stack([a, b, a])
    distance = distance_similarity(matrices)
    assert distance.shape == (3, 3)
    assert np.allclose(np.diag(distance), 0.0)
    assert np.allclose(distance, distance.T)
    # Deux matrices identiques ont une distance nulle ; la troisieme s'en eloigne
    assert distance[0, 2] == pytest.approx(0.0, abs=1e-12)
    assert distance[0, 1] > 0.5


# --- etiquetage des etats ----------------------------------------------------


def test_correlation_states_deterministe_graine_fixe():
    rendements = _rendements(400, k=4)
    premier = correlation_states(rendements, k=3, seeds=(0, 1))
    second = correlation_states(rendements, k=3, seeds=(0, 1))
    assert np.array_equal(premier.labels, second.labels)
    assert premier.seed == second.seed
    assert len(premier.labels) == len(premier.indexes)
    assert set(np.unique(premier.labels)) <= {0, 1, 2}


def test_correlation_states_tableau_silhouette_multi_graines():
    rendements = _rendements(400, k=4)
    etats = correlation_states(rendements, k=3, seeds=(0, 1, 2, 3))
    tableau = etats.silhouette_by_k
    assert set(tableau["graine"]) == {0, 1, 2, 3}
    assert tableau["k"].nunique() >= 2
    assert (tableau["silhouette"] <= 1.0).all()
    ligne = tableau.loc[
        (tableau["k"] == etats.k) & (tableau["graine"] == etats.seed), "silhouette"
    ]
    assert etats.silhouette == pytest.approx(float(ligne.iloc[0]))


# --- statistiques d'etat -----------------------------------------------------


def test_state_statistics_compte_les_fenetres_de_crise():
    rendements = _rendements(300, k=3)
    spy = rendements["A0"]
    indexes = [(i, i + 41) for i in range(0, 200, 21)]
    labels = np.zeros(len(indexes), dtype=int)
    resume = state_statistics(labels, spy, indexes, seuil_crise=-0.05)
    assert int(resume["n_fenetres"].sum()) == len(indexes)
    assert int(resume["n_crise"].sum()) <= len(indexes)


def test_temporal_persistence_sature_pour_des_blocs_longs():
    # Deux epochs de 25 fenetres : une seule transition sur 49 paires
    labels = np.array([0] * 25 + [1] * 25)
    resultat = temporal_persistence(labels, n_perm=200, seed=1)
    assert resultat["observe"] == pytest.approx(48 / 49)
    assert resultat["z"] > 3.0


def test_temporal_persistence_etats_identiques_mesure_nulle():
    # Un seul etat : toute permutation donne la meme serie, la reference est nulle
    labels = np.zeros(20, dtype=int)
    resultat = temporal_persistence(labels, n_perm=50, seed=1)
    assert resultat["observe"] == pytest.approx(1.0)
    assert resultat["permutation_moyenne"] == pytest.approx(1.0)


def test_temporal_persistence_etats_alternes_valeur_aleatoire():
    labels = np.array([0, 1] * 25)
    resultat = temporal_persistence(labels, n_perm=200, seed=1)
    assert resultat["observe"] == pytest.approx(0.0)


# --- allocation --------------------------------------------------------------


def test_erc_weights_somme_et_contributions_egales():
    rng = np.random.default_rng(3)
    facts = rng.normal(0.0, 0.01, size=(200, 3))
    covariance = np.cov(facts.T)
    poids = erc_weights(covariance)
    assert poids.sum() == pytest.approx(1.0)
    assert (poids > 0).all()
    contribution = poids * (covariance @ poids)
    # Equal Risk Contribution : chaque actif porte la meme part du risque
    assert np.allclose(contribution / contribution.sum(), np.full(3, 1 / 3), atol=1e-6)


def test_erc_weights_diagonale_donne_inverse_volatilite():
    # Covariance diagonale : les correlations sont nulles, donc chaque actif
    # porte w_i^2 sigma_i ; l'egalite des contributions impose w_i ~ 1/volatilite.
    covariance = np.diag([0.04, 0.09, 0.16])
    poids = erc_weights(covariance)
    attendu = np.array([1 / 0.2, 1 / 0.3, 1 / 0.4])
    attendu = attendu / attendu.sum()
    assert np.allclose(poids, attendu, atol=1e-8)


def test_erc_weights_refuse_variances_nulles():
    poids = erc_weights(np.zeros((3, 3)))
    assert np.allclose(poids, np.full(3, 1 / 3))


def test_inverse_vol_weights_somme_et_ordre_inverse():
    rng = np.random.default_rng(11)
    rendements = pd.DataFrame({
        "A": rng.normal(0.0, 0.01, 100),
        "B": rng.normal(0.0, 0.03, 100),
    })
    poids = inverse_vol_weights(rendements)
    assert poids.sum() == pytest.approx(1.0)
    assert poids[0] > poids[1]
    assert poids[0] == pytest.approx(0.75, abs=0.05)


# --- test de Diebold-Mariano -------------------------------------------------


def test_dm_test_series_identiques_ne_signale_rien():
    pertes = np.linspace(1.0, 2.0, 60)
    resultat = dm_test(pertes, pertes.copy())
    assert resultat["moyenne_diff"] == pytest.approx(0.0)
    assert resultat["p_value"] == pytest.approx(1.0, abs=1e-9)


def test_dm_test_ecart_constante_est_significatif():
    rng = np.random.default_rng(7)
    pertes = rng.normal(1.0, 0.05, size=200)
    resultat = dm_test(pertes, pertes - 0.5)
    assert resultat["moyenne_diff"] == pytest.approx(0.5, abs=0.02)
    assert resultat["p_value"] < 0.01


def test_dm_test_refuse_series_trop_courte():
    with pytest.raises(ValueError):
        dm_test(np.array([1.0]), np.array([2.0]))


# --- backtest ----------------------------------------------------------------


def test_backtest_charge_le_cout_sur_le_premier_jour_de_periode():
    rendements = pd.DataFrame(
        {"A": 0.001, "B": 0.002}, index=pd.bdate_range("2020-01-01", periods=6)
    )
    dates = [rendements.index[1], rendements.index[3], rendements.index[5]]
    poids = [
        np.array([0.0, 1.0]),
        np.array([1.0, 0.0]),
        np.array([1.0, 0.0]),
    ]
    resultat = backtest_monthly(rendements, dates, {"essai": poids}, cost_bps=10.0)
    serie = resultat["rendements"]["essai"]
    # Cout de 10 pb par unite de tour de portefeuille (ici 2 unites de tour)
    assert resultat["couts"]["essai"] == pytest.approx(0.002, rel=1e-9)
    # La premiere periode porte le rendement brut, sans cout
    assert serie.iloc[2] == pytest.approx(0.002, rel=1e-9)
    # Le cout du rebalancement s impute sur le premier jour de la periode suivante
    assert serie.iloc[4] == pytest.approx(0.001 - 0.002, rel=1e-9)


def test_backtest_absence_de_cout_a_la_premiere_affectation():
    rendements = pd.DataFrame(
        {"A": 0.001}, index=pd.bdate_range("2020-01-01", periods=4)
    )
    dates = [rendements.index[0], rendements.index[2]]
    resultat = backtest_monthly(
        rendements, dates, {"essai": [np.array([1.0]), np.array([1.0])]}, cost_bps=50.0
    )
    assert resultat["couts"]["essai"] == pytest.approx(0.0)


def test_backtest_attribue_la_seance_de_rebalancement():
    """La seance de rebalancement porte les poids decides a la date precedente."""
    rendements = pd.DataFrame(
        {"A": 0.001, "B": 0.002}, index=pd.bdate_range("2020-01-01", periods=7)
    )
    dates = [rendements.index[1], rendements.index[3], rendements.index[5]]
    poids = [np.array([0.0, 1.0]), np.array([1.0, 0.0]), np.array([0.0, 1.0])]
    serie = backtest_monthly(rendements, dates, {"essai": poids}, cost_bps=0.0)[
        "rendements"
    ]["essai"]
    # Rien avant la premiere decision, puis aucune seance oubliee.
    attendu = [0.0, 0.0, 0.002, 0.002, 0.001, 0.001, 0.002]
    assert serie.tolist() == pytest.approx(attendu)


def test_performance_metrics_serie_constante():
    serie = pd.Series([0.001] * 100)
    metriques = performance_metrics(serie)
    assert metriques["vol"] == pytest.approx(0.0)
    assert metriques["sharpe"] == pytest.approx(0.0)
    assert metriques["maxdd"] == pytest.approx(0.0)
    assert metriques["cumul"] == pytest.approx(1.001 ** 100 - 1.0, rel=1e-9)


def test_performance_metrics_pire_baisse_negative():
    serie = pd.Series([0.10, -0.50, 0.0])
    metriques = performance_metrics(serie)
    assert metriques["maxdd"] < 0.0
    assert metriques["cumul"] < 0.0


def test_monthly_rebalance_dates_un_par_mois():
    rendements = _rendements(90, k=2)
    dates = monthly_rebalance_dates(rendements)
    assert len(dates) == len(pd.unique(rendements.index.to_period("M")))
    periods = [pd.Timestamp(d).to_period("M") for d in dates]
    assert periods == sorted(periods)
    assert len(set(periods)) == len(periods)
