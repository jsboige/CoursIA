"""Tests de l'audit d'equite par sous-groupe (app/fairness.py).

Cas synthetiques (la valeur attendue se calcule a la main) et cas sur le jeu
reel du depot (les valeurs sont celles que le rapport a mesurees, rejouables
puisque le matcher est deterministe).
"""

from __future__ import annotations

import sys
from pathlib import Path

# Rendre `app` importable quel que soit le repertoire de lancement : le
# workflow pytest tourne depuis la racine du depot, la suite voisine depuis le
# dossier de l'application. Meme idiome que tests/unit/test_simple_matching.py.
sys.path.insert(0, str(Path(__file__).resolve().parents[2]))

import pandas as pd  # noqa: E402 - apres l'ajout du dossier de l'application
import pytest  # noqa: E402

from app.fairness import (
    DEFAULT_MIN_GROUP_SIZE,
    clopper_pearson,
    disparate_impact,
    normalize_location,
    normalize_seniority,
    render_markdown,
    selection_flags,
    selection_rates,
)
from app.simple_matching import run_simple_matching

PROJECT_DIR = Path(__file__).resolve().parents[2]
DATA_DIR = PROJECT_DIR / "data"


# --- Intervalle exact -------------------------------------------------------


@pytest.mark.parametrize(
    "successes, trials, expected_low, expected_high",
    [
        (0, 10, 0.0, 0.3085),  # borne haute = 1 - 0.025^(1/10)
        (10, 10, 0.6915, 1.0),
        (5, 10, 0.1871, 0.8129),
        (6, 11, 0.2338, 0.8325),
        (1, 2, 0.0126, 0.9874),
    ],
)
def test_clopper_pearson_matches_reference_values(successes, trials, expected_low, expected_high):
    low, high = clopper_pearson(successes, trials)
    assert low == pytest.approx(expected_low, abs=1e-3)
    assert high == pytest.approx(expected_high, abs=1e-3)


def test_clopper_pearson_rejects_impossible_counts():
    with pytest.raises(ValueError):
        clopper_pearson(3, 2)


# --- Normalisation des libelles ---------------------------------------------


@pytest.mark.parametrize(
    "value, expected",
    [
        ("Senior", "Senior"),
        ("Confirmé", "Confirme"),
        ("Confirmée", "Confirme"),
        ("junior", "Junior"),
        ("  Confirmée ", "Confirme"),
        (None, "Inconnu"),
    ],
)
def test_normalize_seniority_folds_accents_and_aliases(value, expected):
    assert normalize_seniority(value) == expected


@pytest.mark.parametrize(
    "value, expected",
    [
        ("Paris", "Paris"),
        ("paris", "Paris"),
        ("Paris ", "Paris"),
        ("Lyon", "Hors Paris"),
        ("Louvain-la-Neuve", "Hors Paris"),
        (None, "Inconnu"),
    ],
)
def test_normalize_location_splits_reference_city_from_rest(value, expected):
    assert normalize_location(value) == expected


# --- Taux de selection et disparite ----------------------------------------


def test_selection_rates_parity_gives_ratio_one():
    groups = ["A"] * 10 + ["B"] * 10
    selected = [True, False] * 5 + [True, False] * 5
    rates = selection_rates(groups, selected)
    assert {rate.group: rate.rate for rate in rates} == {"A": 0.5, "B": 0.5}
    assert disparate_impact(rates) == pytest.approx(1.0)


def test_selection_rates_disparity_is_reported():
    groups = ["A"] * 10 + ["B"] * 10
    selected = [True] * 5 + [False] * 5 + [False] * 10
    rates = selection_rates(groups, selected)
    assert disparate_impact(rates) == pytest.approx(0.0)
    rendered = render_markdown(rates, "Synthetique")
    assert "0.000" in rendered
    assert "sous le seuil des 4/5" in rendered


def test_small_group_is_listed_but_not_audited():
    groups = ["A"] * 10 + ["B"] * 10 + ["C"] * 2
    selected = [True] * 10 + [False] * 10 + [True] * 2
    rates = selection_rates(groups, selected)
    by_group = {rate.group: rate for rate in rates}
    assert by_group["C"].audited is False
    assert by_group["C"].size == 2
    # Le rapport de disparite ne porte que sur A et B.
    assert disparate_impact(rates) == pytest.approx(0.0)

    custom = selection_rates(groups, selected, min_group_size=2)
    assert {rate.group: rate.audited for rate in custom}["C"] is True


def test_disparate_impact_needs_two_auditable_groups():
    rates = selection_rates(["A"] * 10, [True] * 10)
    assert disparate_impact(rates) is None


def test_selection_flags_marks_unmatched_as_not_selected():
    consultants = pd.DataFrame(
        {
            "ID": [0, 1, 2],
            "Nom": ["a", "b", "c"],
        }
    )
    matches = pd.DataFrame({"consultant_id": ["consultant_0", "consultant_2"]})
    flagged = selection_flags(matches, consultants)
    assert flagged["selected"].tolist() == [True, False, True]


# --- Cas sur le jeu du depot ------------------------------------------------


@pytest.fixture(scope="module")
def dataset_flags():
    consultants = pd.read_csv(DATA_DIR / "consultants.csv")
    jobs = pd.read_csv(DATA_DIR / "fiches_de_poste.csv")
    matches = run_simple_matching(consultants, jobs)
    return selection_flags(matches, consultants), len(jobs)


def test_real_dataset_selection_is_measured(dataset_flags):
    flagged, job_count = dataset_flags
    assert len(flagged) == 55
    assert job_count == 40
    retained = int(flagged["selected"].sum())
    # Mesure du rapport sur le jeu committe, avec le departage total du tri.
    assert retained == 27


def test_real_dataset_seniority_is_normalized(dataset_flags):
    flagged, _ = dataset_flags
    raw = selection_rates(flagged["Séniorité"], flagged["selected"])
    normalized = selection_rates(
        flagged["Séniorité"], flagged["selected"], normalize=normalize_seniority
    )
    assert {rate.group for rate in raw} == {"Confirmé", "Confirmée", "Junior", "Senior"}
    assert {rate.group for rate in normalized} == {"Confirme", "Junior", "Senior"}
    normalized_by_group = {rate.group: rate for rate in normalized}
    assert normalized_by_group["Confirme"].size == 13  # 11 + 2
    assert disparate_impact(normalized) == pytest.approx(0.636, abs=1e-3)


def test_real_dataset_location_disparity_is_above_threshold(dataset_flags):
    flagged, _ = dataset_flags
    rates = selection_rates(
        flagged["Localisation"], flagged["selected"], normalize=normalize_location
    )
    by_group = {rate.group: rate for rate in rates}
    assert set(by_group) == {"Paris", "Hors Paris"}
    assert by_group["Paris"].size == 18
    assert by_group["Hors Paris"].size == 37
    assert disparate_impact(rates) == pytest.approx(0.865, abs=1e-3)
    assert by_group["Paris"].audited and by_group["Hors Paris"].audited
    assert DEFAULT_MIN_GROUP_SIZE == 5


def test_tie_break_is_total_so_row_order_does_not_decide():
    """A score egal, le departage est total : l'ordre des lignes ne decide plus.

    Le tri ne portait que sur le score (quicksort, instable) : le meme jeu
    rendait 27 ou 28 retenus selon le trieur, donc selon l'environnement.
    """
    consultants = pd.DataFrame(
        {
            "ID": [1, 2],
            "Nom": ["a", "b"],
            "Poste": ["p", "p"],
            "Compétences": ["Python, SQL", "Python, SQL"],
        }
    )
    jobs = pd.DataFrame({"ID": [0], "Titre": ["t"], "Compétences clés": ["Python"]})
    direct = run_simple_matching(consultants, jobs)
    reversed_rows = run_simple_matching(consultants.iloc[::-1].reset_index(drop=True), jobs)
    assert direct["consultant_id"].tolist() == reversed_rows["consultant_id"].tolist()
    assert direct["consultant_id"].tolist() == ["consultant_1"]
