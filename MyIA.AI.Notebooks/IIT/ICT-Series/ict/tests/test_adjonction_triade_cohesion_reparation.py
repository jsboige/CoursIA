"""Tests du bras Cohesion de la triade de substrats (protocole pre-enregistre)."""

from __future__ import annotations

import json
from pathlib import Path
from typing import Any

import numpy as np
import pytest

from ict.adjonction_saillance_pregnance import CouplingConfig, couple_engagement
from ict.adjonction_triade_cohesion_reparation import (
    ARMS,
    GATE_NAMES,
    CohesionConfig,
    _stimulus_battery,
    derive_debt_reading,
    evaluate_seed,
    gate_field,
    gate_probability,
    run_preregistered_study,
)

RESULTS_PATH = (
    Path(__file__).parents[1] / "results"
    / "adjonction_triade_cohesion_reparation_results.json"
)


@pytest.fixture(scope="module")
def standard_study() -> dict:
    return run_preregistered_study()


def test_coupled_gate_uses_both_channels() -> None:
    config = CohesionConfig()
    low = gate_probability("coupled", 0.1, 0.0, config)
    other = gate_probability("coupled", 0.9, 0.0, config)
    signed = gate_probability("coupled", 0.1, 1.0, config)

    assert other != pytest.approx(low)
    assert signed != pytest.approx(low)


def test_null_gates_ignore_the_absent_channel() -> None:
    config = CohesionConfig()

    assert gate_probability("null_s", 0.4, 0.7, config) == pytest.approx(
        gate_probability("null_s", 0.4, 0.0, config)
    )
    assert gate_probability("null_pi", 0.4, 0.7, config) == pytest.approx(
        gate_probability("null_pi", 0.9, 0.7, config)
    )


def test_local_gates_are_pinned_to_the_reference_organ() -> None:
    """Le bras additif est l'organe ICT-12c dont l'interaction est desactivee."""

    config = CohesionConfig()
    coupling = config.coupling
    salience = np.array([0.3, 0.8])
    pregnance = np.array([0.2, 0.9])

    reference = couple_engagement(
        salience,
        pregnance,
        mode="coupled",
        config=CouplingConfig(
            n_stimuli=coupling.n_stimuli,
            n_epochs=coupling.n_epochs,
            alpha=coupling.alpha,
            kappa=coupling.kappa,
            mu=coupling.mu,
            nu=0.0,
            joint_partial_floor=coupling.joint_partial_floor,
            absent_partial_ceiling=coupling.absent_partial_ceiling,
        ),
    )
    local = np.array(
        [
            gate_probability("additive", float(s), float(p), config)
            for s, p in zip(salience, pregnance)
        ]
    )
    np.testing.assert_allclose(local, reference)

    np.testing.assert_allclose(
        [
            gate_probability("coupled", float(s), float(p), config)
            for s, p in zip(salience, pregnance)
        ],
        couple_engagement(salience, pregnance, mode="coupled", config=coupling),
    )


def test_field_gate_matches_the_scalar_gate() -> None:
    """Le placement de l'action utilise bien la porte scalaire, vectorisee."""

    config = CohesionConfig()
    rng = np.random.default_rng(7)
    s = rng.uniform(0.0, 1.0, size=32)
    pi = rng.uniform(0.0, 1.0, size=32)

    for arm in ("coupled", "additive", "null_s", "null_pi"):
        vector = gate_field(arm, s, pi, config)
        scalar = np.array(
            [
                gate_probability(arm, float(a), float(b), config)
                for a, b in zip(s, pi)
            ]
        )
        np.testing.assert_allclose(vector, scalar)


def test_const_gate_has_no_channel() -> None:
    config = CohesionConfig()
    with pytest.raises(ValueError, match="const"):
        gate_probability("const", 0.1, 0.0, config)
    np.testing.assert_allclose(
        gate_field("const", np.array([0.1, 0.9]), np.array([0.0, 1.0]), config),
        np.array([0.5, 0.5]),
    )


def test_stimulus_battery_is_independent() -> None:
    """Les deux canaux de la signature sont tires independamment (corr ~ 0)."""

    s, pi = _stimulus_battery(4000, np.random.default_rng(3))
    assert abs(float(np.corrcoef(s, pi)[0, 1])) < 0.05
    assert 0.0 <= float(s.min()) and float(s.max()) <= 1.0
    assert 0.0 <= float(pi.min()) and float(pi.max()) <= 1.0


def test_invalid_config_is_rejected() -> None:
    with pytest.raises(ValueError, match="n_grid"):
        CohesionConfig(n_grid=8)
    with pytest.raises(ValueError, match="n_stimuli"):
        CohesionConfig(n_stimuli=4)
    with pytest.raises(ValueError, match="n_trials"):
        CohesionConfig(n_trials=2)
    with pytest.raises(ValueError, match="nucleation"):
        CohesionConfig(n_nucleations=3)
    with pytest.raises(ValueError, match="blessures"):
        CohesionConfig(wounds=(12, 10))


def test_seed_evaluation_is_deterministic() -> None:
    assert evaluate_seed(42) == evaluate_seed(42)


def test_seed_row_exposes_the_sealed_gates() -> None:
    row = evaluate_seed(0)

    assert set(row["gates"]) == set(GATE_NAMES)
    assert set(row["rows"]) == set(ARMS)
    assert row["complexity"]["ratio"] == pytest.approx(2.0)
    assert row["complexity"]["verdict"] == "SUPPORTED"
    assert row["rows"]["coupled"]["partials"]["pi_given_s"] > 0.0


def test_channel_arms_place_their_amorce_on_the_wound_rim() -> None:
    """La porte place l'amorce la ou la forme est a portee : la lèvre de la plaie."""

    row = evaluate_seed(0)
    config = CohesionConfig()
    centre = config.n_grid / 2.0
    wound = config.wounds[-1]

    for arm in ("coupled", "additive"):
        placement = row["rows"][arm]["placement"]
        assert placement is not None
        distance = float(
            np.hypot(placement[0] - centre, placement[1] - centre)
        )
        assert distance < wound
        assert distance >= wound - 3


def test_substrate_alone_does_not_close_the_wound_but_the_channel_does() -> None:
    row = evaluate_seed(0)
    substrate = row["rows"]["substrate"]["recovery"]
    coupled = row["rows"]["coupled"]["recovery"]
    const = row["rows"]["const"]["recovery"]

    assert coupled >= substrate + CohesionConfig().repair_margin
    assert const < substrate + CohesionConfig().repair_margin


def test_debt_reading_branches() -> None:
    assert derive_debt_reading(True, False) == "ABSORBED_BY_THE_CHANNEL"
    assert derive_debt_reading(True, True) == "ABSORBED_BY_CAPACITY_ALONE"
    assert derive_debt_reading(False, True) == "NOT_ABSORBED"
    assert derive_debt_reading(False, False) == "NOT_ABSORBED"


def test_study_keeps_two_verdict_levels(standard_study: dict) -> None:
    assert standard_study["seeds"] == [0, 1, 7, 42, 99, 100, 200, 300, 400]
    assert standard_study["verdicts"]["operational_channel"] == (
        "SUPPORTED_OPERATIONAL_CHANNEL"
    )
    assert standard_study["verdicts"]["cohesion_repair_reading"] == (
        "ABSORBED_BY_THE_CHANNEL"
    )
    assert standard_study["verdicts"]["original_specification_triade"] == (
        "FALSIFIED_SPECIFICATION"
    )
    assert standard_study["verdicts"]["categorical_adjunction"] == "NOT_ESTABLISHED"
    assert standard_study["verdicts"]["triad_signature_substrates"] == 3
    assert standard_study["verdicts"]["triad_status"] == (
        "INCOMPLETE_2_OF_3_ARMS_EXECUTED"
    )
    assert len(standard_study["rows"]) == 9
    assert all(0 <= count <= 9 for count in standard_study["pass_counts"].values())


def _assert_result_equal(actual: Any, expected: Any, path: str = "root") -> None:
    if isinstance(expected, dict):
        assert isinstance(actual, dict), path
        assert set(actual) == set(expected), path
        for key, value in expected.items():
            _assert_result_equal(actual[key], value, f"{path}.{key}")
    elif isinstance(expected, list):
        assert isinstance(actual, list), path
        assert len(actual) == len(expected), path
        for index, value in enumerate(expected):
            _assert_result_equal(actual[index], value, f"{path}[{index}]")
    elif isinstance(expected, bool):
        assert actual is expected, path
    elif isinstance(expected, int):
        assert actual == expected and isinstance(actual, int), path
    elif isinstance(expected, float):
        assert actual == pytest.approx(expected, rel=1e-12, abs=1e-15), path
    else:
        assert actual == expected, path


def test_committed_results_match_fresh_execution(standard_study: dict) -> None:
    expected = json.loads(RESULTS_PATH.read_text(encoding="utf-8"))
    _assert_result_equal(standard_study, expected)
