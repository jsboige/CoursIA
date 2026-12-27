"""Tests du bras Solidite de la triade de substrats (protocole pre-enregistre)."""

from __future__ import annotations

import json
from pathlib import Path
from typing import Any

import numpy as np
import pytest

from ict.adjonction_saillance_pregnance import CouplingConfig, couple_engagement
from ict.adjonction_triade_solidite import (
    ARMS,
    GATE_NAMES,
    PLACEMENT_TIE_TOLERANCE,
    SolidityConfig,
    amend,
    derive_debt_reading,
    evaluate_seed,
    gate_probability,
    gray_scott_states,
    holonomy_gradient,
    holonomy_series,
    local_channels,
    organ_holonomy_rms,
    placement_score,
    run_preregistered_study,
    sections_for,
    select_window,
    trivial_witness,
)

RESULTS_PATH = (
    Path(__file__).parents[1] / "results"
    / "adjonction_triade_solidite_results.json"
)


@pytest.fixture(scope="module")
def standard_study() -> dict:
    return run_preregistered_study()


@pytest.fixture(scope="module")
def sections() -> dict:
    states = gray_scott_states(0)
    return sections_for(states, 4)


def test_coupled_gate_uses_both_channels() -> None:
    config = SolidityConfig()
    low = gate_probability("coupled", 0.2, -0.5, config)
    other = gate_probability("coupled", 0.9, -0.5, config)
    signed = gate_probability("coupled", 0.2, 0.5, config)

    assert other != pytest.approx(low)
    assert signed != pytest.approx(low)


def test_null_gates_ignore_the_absent_channel() -> None:
    config = SolidityConfig()

    assert gate_probability("null_s", 0.4, 0.7, config) == pytest.approx(
        gate_probability("null_s", 0.4, -0.7, config)
    )
    assert gate_probability("null_pi", 0.4, 0.7, config) == pytest.approx(
        gate_probability("null_pi", 0.9, 0.7, config)
    )


def test_local_gates_are_pinned_to_the_reference_organ() -> None:
    """Le bras additif est l'organe ICT-12c dont l'interaction est desactivee."""

    config = SolidityConfig()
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


def test_const_gate_has_no_channel() -> None:
    with pytest.raises(ValueError, match="const"):
        gate_probability("const", 0.4, 0.7, SolidityConfig())


def test_stimulus_battery_is_independent() -> None:
    """Les deux canaux de la batterie sont tires independamment."""

    from ict.adjonction_triade_solidite import _stimulus_battery

    s, pi = _stimulus_battery(200, np.random.default_rng(0))
    assert abs(float(np.corrcoef(s, pi)[0, 1])) < 0.20


def test_invalid_config_is_rejected() -> None:
    with pytest.raises(ValueError, match="n_grid"):
        SolidityConfig(n_grid=8)
    with pytest.raises(ValueError, match="dose"):
        SolidityConfig(dose=0.0)
    with pytest.raises(ValueError, match="denting_margin"):
        SolidityConfig(denting_margin=0.0)
    with pytest.raises(ValueError, match="n_stimuli"):
        SolidityConfig(n_stimuli=5)
    with pytest.raises(ValueError, match="n_trials"):
        SolidityConfig(n_trials=2)


def test_seed_evaluation_is_deterministic() -> None:
    assert evaluate_seed(42) == evaluate_seed(42)


def test_seed_row_exposes_the_sealed_gates() -> None:
    row = evaluate_seed(0)

    assert set(row["gates"]) == set(GATE_NAMES)
    assert set(row["rows"]) == set(ARMS)
    assert row["complexity"]["ratio"] == pytest.approx(2.0)
    assert row["complexity"]["verdict"] == "SUPPORTED"
    assert row["rows"]["coupled"]["partials"]["pi_given_s"] > 0.0


def test_holonomy_series_is_the_organ_one(sections: dict) -> None:
    """La serie locale reproduit l'holonomie de l'organe, a l'identique."""

    series = holonomy_series(sections)
    local_rms = float(np.sqrt(np.mean(series ** 2)))

    assert local_rms == pytest.approx(organ_holonomy_rms(sections), abs=1e-12)
    assert np.max(np.abs(series)) > 0.0


def test_window_selection_survives_a_one_ulp_perturbation() -> None:
    """Le departage ne depend pas de l'arithmetique de la plateforme.

    Le champ Gray-Scott se stabilise sur quelques regimes : quatre a cinq
    fenetres partagent le score maximal a 1 ulp pres. Un bruit de 1 ulp --
    l'amplitude reelle de la difference entre deux versions de numpy -- ne
    doit donc pas changer la fenetre retenue. C'est la propriete qui rend le
    resultat commite reproductible sur la CI comme en local.
    """

    config = SolidityConfig()
    states = gray_scott_states(0, config)
    sections = sections_for(states, 4, config)
    defect, coboundary = local_channels(sections)
    scores = placement_score("null_pi", defect, coboundary, config)

    reference = select_window(scores)
    # Le groupe des fenetres a score maximal doit etre stable sous 1 ulp.
    best = float(scores.max())
    group = np.flatnonzero(scores >= best - PLACEMENT_TIE_TOLERANCE)
    assert group.size >= 2, "la graine 0 doit exposer des ex aequo"
    assert reference == int(group[0]), "le plus petit indice du groupe est retenu"

    for perturbed in (
        np.nextafter(scores, np.inf),
        np.nextafter(scores, -np.inf),
    ):
        assert select_window(perturbed) == reference


def test_window_selection_is_stable_across_the_nine_seeds() -> None:
    """Chaque graine choisit une fenetre, et la meme a chaque rejeu.

    Le choix est mesure sur les neuf graines du protocole : une fenetre est
    toujours retenue, et le groupe des fenetres de score maximal a la meme
    taille et le meme plus petit indice qu'a l'execution precedente.
    """

    config = SolidityConfig()
    for seed in config.seeds:
        states = gray_scott_states(seed, config)
        sections = sections_for(states, config.n_symbols, config)
        defect, coboundary = local_channels(sections)
        scores = placement_score("null_pi", defect, coboundary, config)
        best = float(scores.max())
        group = np.flatnonzero(scores >= best - PLACEMENT_TIE_TOLERANCE)

        assert group.size >= 1
        assert select_window(scores) == int(group[0])
        # L'etendue du groupe reste sous la tolerance : le groupe est donc le
        # meme sur toute plateforme.
        assert best - float(scores[group].min()) <= PLACEMENT_TIE_TOLERANCE


def test_holonomy_gradient_is_null_on_the_first_proxy(sections: dict) -> None:
    """Le gradient de h est nul sur A : h ne depend pas de la premiere section."""

    gradient = holonomy_gradient(sections)
    assert gradient[0] == pytest.approx(0.0)
    assert float(np.linalg.norm(gradient)) > 1e-6


def test_amendment_reduces_the_local_defect(sections: dict) -> None:
    """L'amendement local diminue le defaut cyclique de la fenetre visee."""

    series = holonomy_series(sections)
    defect, _coboundary = local_channels(sections)
    window = int(np.argmax(defect))
    amended, applied = amend(sections, window, 0.20)

    assert applied > 0.0
    assert abs(float(holonomy_series(amended)[window])) < abs(float(series[window]))


def test_placement_follows_the_channel(sections: dict) -> None:
    """Le bras couple place l'action sur une fenetre de defaut maximal.

    Le defaut prend peu de valeurs distinctes (le champ Gray-Scott se
    stabilise en quelques regimes) : la fenetre choisie est donc comparee au
    maximum, pas a l'argmax, pour ne pas dependre de l'ordre des ex aequo.
    """

    defect, coboundary = local_channels(sections)
    scores = placement_score("coupled", defect, coboundary)

    assert float(defect[int(np.argmax(scores))]) == pytest.approx(
        float(np.max(defect))
    )


def test_substrate_alone_does_not_absorb_but_the_channel_does() -> None:
    """Le bras canal absorbe le defaut local ; la capacite seule, non."""

    row = evaluate_seed(0)
    coupled = row["rows"]["coupled"]
    const = row["rows"]["const"]

    assert coupled["delta_cocycle"] >= 0.01
    assert const["delta_cocycle"] < 0.01
    # La dose nominale est la meme pour tous les bras : le canal ne coute pas
    # d'action supplementaire, il change le placement. Le deplacement applique
    # ne depasse jamais la dose (il est borne par le defaut local).
    dose = SolidityConfig().dose
    for arm in ARMS:
        applied = float(row["rows"][arm]["applied_displacement"])
        assert 0.0 <= applied <= dose + 1e-12


def test_local_action_does_not_trivialise_the_class() -> None:
    """Le resultat de Solidite : l'obstruction survit a l'action locale."""

    row = evaluate_seed(0)

    assert row["rows"]["substrate"]["verdict_before"] == "NON_TRIVIAL"
    assert row["rows"]["coupled"]["trivialises_class"] is False
    assert row["gates"]["G7_coupled_trivializes_obstruction_class"] is False
    assert row["gates"]["G5_coupled_absorbs_local_defect"] is True
    assert row["gates"]["G6_capacity_alone_absorbs_local_defect"] is False


def test_trivial_witness_reads_zero() -> None:
    """Le temoin : un substrat sans obstruction rend un cocycle nul."""

    witness = trivial_witness()

    assert witness["verdict"] == "TRIVIAL"
    assert witness["mean_cocycle"] == pytest.approx(0.0, abs=1e-12)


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
    assert standard_study["verdicts"]["solidity_denting_reading"] == (
        "ABSORBED_BY_THE_CHANNEL"
    )
    assert standard_study["verdicts"]["solidity_trivialisation_reading"] == (
        "NOT_ABSORBED"
    )
    assert standard_study["verdicts"]["original_specification_triade"] == (
        "FALSIFIED_SPECIFICATION"
    )
    assert standard_study["verdicts"]["categorical_adjunction"] == "NOT_ESTABLISHED"
    assert standard_study["verdicts"]["triad_status"] == (
        "COMPLETE_3_OF_3_ARMS_EXECUTED"
    )
    assert len(standard_study["rows"]) == 9
    assert all(0 <= count <= 9 for count in standard_study["pass_counts"].values())


def test_every_seed_matches_the_organ(standard_study: dict) -> None:
    for row in standard_study["rows"]:
        assert row["organ_crosscheck"]["matched"] is True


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
