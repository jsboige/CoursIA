"""Tests du bras Elasticite de la triade de substrats (protocole pre-enregistre)."""

from __future__ import annotations

import json
from pathlib import Path
from typing import Any

import numpy as np
import pytest

from ict.adjonction_saillance_pregnance import CouplingConfig, couple_engagement
from ict.adjonction_triade_elasticite import (
    ARMS,
    GATE_NAMES,
    ElasticityConfig,
    derive_debt_reading,
    evaluate_seed,
    gate_probability,
    run_preregistered_study,
)

RESULTS_PATH = (
    Path(__file__).parents[1] / "results"
    / "adjonction_triade_elasticite_results.json"
)


@pytest.fixture(scope="module")
def standard_study() -> dict:
    return run_preregistered_study()


def test_coupled_gate_uses_both_channels() -> None:
    config = ElasticityConfig()
    low = gate_probability("coupled", 0.2, -0.5, config)
    other = gate_probability("coupled", 0.9, -0.5, config)
    signed = gate_probability("coupled", 0.2, 0.5, config)

    assert other != pytest.approx(low)
    assert signed != pytest.approx(low)


def test_null_gates_ignore_the_absent_channel() -> None:
    config = ElasticityConfig()

    assert gate_probability("null_s", 0.4, 0.7, config) == pytest.approx(
        gate_probability("null_s", 0.4, -0.7, config)
    )
    assert gate_probability("null_pi", 0.4, 0.7, config) == pytest.approx(
        gate_probability("null_pi", 0.9, 0.7, config)
    )


def test_local_gates_are_pinned_to_the_reference_organ() -> None:
    """Le bras additif est l'organe ICT-12c dont l'interaction est desactivee."""

    config = ElasticityConfig()
    coupling = config.coupling
    salience = np.array([0.3, 0.8])
    pregnance = np.array([-0.4, 0.6])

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
        [gate_probability("additive", float(s), float(p), config) for s, p in zip(salience, pregnance)]
    )
    np.testing.assert_allclose(local, reference)

    np.testing.assert_allclose(
        [gate_probability("coupled", float(s), float(p), config) for s, p in zip(salience, pregnance)],
        couple_engagement(salience, pregnance, mode="coupled", config=coupling),
    )


def test_const_gate_has_no_channel() -> None:
    config = ElasticityConfig()
    assert gate_probability("const", 0.1, -0.9, config) == pytest.approx(0.5)
    assert gate_probability("const", 0.9, 0.9, config) == pytest.approx(0.5)


def test_invalid_config_is_rejected() -> None:
    with pytest.raises(ValueError, match="n_states"):
        ElasticityConfig(n_states=2)
    with pytest.raises(ValueError, match="n_trials"):
        ElasticityConfig(n_trials=2)
    with pytest.raises(ValueError, match="regimes"):
        ElasticityConfig(regimes=(0.0, 0.5))


def test_seed_evaluation_is_deterministic() -> None:
    assert evaluate_seed(42) == evaluate_seed(42)


def test_seed_row_exposes_the_sealed_gates() -> None:
    row = evaluate_seed(0)

    assert set(row["gates"]) == set(GATE_NAMES)
    assert set(row["rows"]) == set(ARMS)
    assert row["complexity"]["ratio"] == pytest.approx(2.0)
    assert row["complexity"]["verdict"] == "SUPPORTED"
    assert row["rows"]["coupled"]["partials"]["pi_given_s"] > 0.0
    assert row["rows"]["const"]["partials"]["pi_given_s"] == pytest.approx(
        row["rows"]["const"]["partials"]["pi_given_s"], abs=1.0
    )


def test_substrate_rigidification_is_reproduced_by_the_baseline() -> None:
    """Le substrat se rigidifie sous inhibition totale ; les bras a canal, non."""

    row = evaluate_seed(0)
    baseline = row["rows"]["baseline"]["by_regime"]["0.0"]["action_entropy"]
    coupled = row["rows"]["coupled"]["by_regime"]["0.0"]["action_entropy"]

    assert baseline < 0.30
    assert coupled > 0.90


def test_debt_reading_branches() -> None:
    assert derive_debt_reading(True, False) == "ABSORBED_BY_THE_CHANNEL"
    assert derive_debt_reading(True, True) == "ABSORBED_BY_CAPACITY_ALONE"
    assert derive_debt_reading(False, True) == "NOT_ABSORBED"
    assert derive_debt_reading(False, False) == "NOT_ABSORBED"


def test_study_keeps_two_verdict_levels(standard_study: dict) -> None:
    assert standard_study["seeds"] == [0, 1, 7, 42, 99]
    assert standard_study["verdicts"]["operational_channel"] == (
        "SUPPORTED_OPERATIONAL_CHANNEL"
    )
    assert standard_study["verdicts"]["original_specification_P2"] == (
        "FALSIFIED_SPECIFICATION"
    )
    assert standard_study["verdicts"]["categorical_adjunction"] == "NOT_ESTABLISHED"
    assert standard_study["verdicts"]["triad_signature_substrates"] == 2
    assert standard_study["verdicts"]["triad_status"] == (
        "INCOMPLETE_1_OF_3_ARMS_EXECUTED"
    )
    assert len(standard_study["rows"]) == 5
    assert all(0 <= count <= 5 for count in standard_study["pass_counts"].values())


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
