"""Contrats de la répétition générale du protocole LSD dans des mondes connus."""
from collections import Counter
import json

import numpy as np
import pytest

pytest.importorskip("antropy")
pytest.importorskip("fooof")

from ict.lsd_pharmacomeg import epoch_spectra, split_epochs  # noqa: E402
from ict.lsd_pharmacomeg_repetition import (  # noqa: E402
    FLOORS, RATE, RESULTS, SEEDS, SENSORS, SUBJECTS, WORLDS, Subject, branch_v1, branch_v2,
    synthetic_session)

SUBJECT = Subject(exponent=1.2, alpha=0.8, alpha_hz=10.0, floor_factor=1.0)


def spectrum(effect: tuple[float, float, float], floor_hz: float) -> tuple[np.ndarray, np.ndarray]:
    signal = synthetic_session(SUBJECT, np.array(effect), floor_hz, np.random.default_rng(4), 60)
    assert signal.shape == (SENSORS, 60 * RATE)
    freqs, power = epoch_spectra(split_epochs(signal, RATE), RATE)
    return freqs, np.log10(power.mean(axis=(0, 1)))


def band(freqs: np.ndarray, power: np.ndarray, low: float, high: float) -> float:
    return float(power[(freqs >= low) & (freqs <= high)].mean())


def test_each_effect_moves_its_own_part_of_the_spectrum() -> None:
    freqs, base = spectrum((0, 0, 0), 0.0)
    _, lower = spectrum((0, -0.25, 0), 0.0)
    _, flatter = spectrum((-0.15, 0, 0), 0.0)
    _, steadier = spectrum((0, 0, -0.2), 0.0)
    assert band(freqs, lower - base, 9.5, 10.5) == pytest.approx(-0.25, abs=0.08)
    assert band(freqs, lower - base, 60, 400) == pytest.approx(0.0, abs=0.03)
    assert band(freqs, flatter - base, 95, 105) == pytest.approx(0.15, abs=0.05)
    assert band(freqs, steadier - base, 60, 400) == pytest.approx(0.0, abs=0.05)


def test_the_floor_flattens_high_frequencies() -> None:
    freqs, bare = spectrum((0, 0, 0), 0.0)
    _, floored = spectrum((0, 0, 0), 60.0)
    assert band(freqs, bare, 300, 310) < band(freqs, bare, 150, 160) - 0.2
    assert band(freqs, floored, 300, 310) > band(freqs, floored, 150, 160) - 0.15


@pytest.mark.parametrize("p1, p2, branch", (
    ("DISPARAÎT", "EXCÈS", "PUISSANCE"), ("SURVIT", "COHÉRENT", "APÉRIODIQUE"),
    ("SURVIT", "EXCÈS", "DYNAMIQUE PROPRE"), ("SURVIT", "DÉFICIT", "NON CONCLUSIF"),
    ("INDÉTERMINÉ", "COHÉRENT", "NON CONCLUSIF")))
def test_sealed_branches(p1: str, p2: str, branch: str) -> None:
    assert branch_v1({"verdict": p1}, {"verdict": p2}) == branch


@pytest.mark.parametrize("p1, p7, branch", (
    ("SURVIT", "PICS", "PUISSANCE"), ("SURVIT", "FOND", "APÉRIODIQUE"),
    ("SURVIT", "NON SPECTRALE", "DYNAMIQUE PROPRE"),
    ("DISPARAÎT", "NON SPECTRALE", "NON CONCLUSIF"),
    ("SURVIT", "MIXTE", "MIXTE"), ("SURVIT", "NON CONCLUSIF", "NON CONCLUSIF")))
def test_amended_branches(p1: str, p7: str, branch: str) -> None:
    assert branch_v2({"verdict": p1}, {"verdict": p7}) == branch


def test_published_rehearsal_matches_its_own_verdicts() -> None:
    table = json.loads(RESULTS.read_text(encoding="utf-8"))
    assert table["reglages"]["sujets"] == SUBJECTS == 15
    assert list(table["repetitions"]) == list(FLOORS)
    for floor, worlds in table["repetitions"].items():
        assert list(worlds) == list(WORLDS)
        for world, runs in worlds.items():
            assert len(runs) == len(SEEDS)
            for run in runs:
                assert run["branche_v1"] == branch_v1(run["P1"], run["P2"])
                assert run["branche_v2"] == branch_v2(run["P1"], run["P7"])
            for version in ("branche_v1", "branche_v2"):
                assert table["decompte"][floor][world][version] == dict(
                    Counter(run[version] for run in runs))
