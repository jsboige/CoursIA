"""Contrats de la chaîne de mesure LSD scellée, sur des signaux synthétiques."""
from itertools import product
import json

import numpy as np
import pytest

antropy = pytest.importorskip("antropy")  # antropy apporte numba.

from ict.lsd_pharmacomeg import (  # noqa: E402
    BRIDGE_EXPONENTS, BRIDGE_REALISATIONS, KMAX, RESULTS, HiguchiBridge, SessionMeasures,
    SpectralFit, aperiodic_route, epoch_spectra, filter_signal, fit_spectrum, higuchi_by_epoch,
    lempel_ziv, power_law_noise, power_route, repair_line_noise, sign_flip_p, split_epochs)

RATE = 1200.0


def test_lempel_ziv_equals_antropy_on_every_short_binary_series() -> None:
    for size in range(2, 11):
        for bits in product((0, 1), repeat=size):
            if len(set(bits)) == 1:
                continue  # Une suite constante est tout entière sous sa moyenne.
            x = np.array(bits)
            assert lempel_ziv(x) == pytest.approx(
                antropy.lziv_complexity(x, normalize=True), rel=1e-12), bits


@pytest.mark.parametrize("exponent", (0.0, 1.0, 2.5))
def test_lempel_ziv_equals_antropy_on_long_noise(exponent: float) -> None:
    x = power_law_noise(exponent, 6000, RATE, np.random.default_rng(7))
    assert lempel_ziv(x) == pytest.approx(
        antropy.lziv_complexity(x > x.mean(), normalize=True), rel=1e-12)


def test_lempel_ziv_rejects_a_table_or_a_single_point() -> None:
    for bad in (np.ones((2, 3)), np.ones(1)):
        with pytest.raises(ValueError):
            lempel_ziv(bad)


def test_epochs_keep_sensor_order_and_drop_the_tail() -> None:
    signal = np.arange(2 * 25, dtype=float).reshape(2, 25)
    epochs = split_epochs(signal, 5.0)  # Époques de 10 points ; 5 points restent.
    assert epochs.shape == (2, 2, 10)
    np.testing.assert_array_equal(epochs[1, 0], signal[0, 10:20])
    np.testing.assert_array_equal(epochs[0, 1], signal[1, :10])
    with pytest.raises(ValueError):
        split_epochs(signal[:, :9], 5.0)


def test_higuchi_is_the_antropy_value_of_each_epoch() -> None:
    epochs = np.random.default_rng(3).standard_normal((2, 3, 400))
    values = higuchi_by_epoch(epochs)
    assert values.shape == (2, 3)
    assert values[1, 2] == antropy.higuchi_fd(epochs[1, 2].copy(), kmax=KMAX)


def test_noise_follows_the_requested_power_law() -> None:
    x = power_law_noise(2.0, 240_000, RATE, np.random.default_rng(1))
    freqs, power = epoch_spectra(split_epochs(x[None], RATE), RATE)
    kept = (freqs >= 2) & (freqs <= 200)
    slope = np.polyfit(np.log10(freqs[kept]), np.log10(power.mean(axis=0)[0, kept]), 1)[0]
    assert slope == pytest.approx(-2.0, abs=0.05)


def test_line_repair_restores_a_straight_spectrum_and_nothing_else() -> None:
    freqs = np.arange(0, 241) * 0.5
    clean = np.stack([10 ** (-0.02 * freqs), 10 ** (1 - 0.01 * freqs)])
    noisy = clean.copy()
    touched = np.zeros(freqs.size, dtype=bool)
    for line in (50.0, 100.0):
        touched |= np.abs(freqs - line) < 1.5
    noisy[:, touched] *= 1e3
    np.testing.assert_allclose(repair_line_noise(freqs, noisy), clean, rtol=1e-9)
    noisy[:, ~touched] *= 2
    np.testing.assert_allclose(repair_line_noise(freqs, noisy)[:, ~touched],
                               2 * clean[:, ~touched], rtol=1e-12)


def test_bridge_interpolates_without_extrapolating() -> None:
    bridge = HiguchiBridge(np.array([1.0, 2.0, 3.0]), np.array([1.5, 1.3, 1.0]))
    assert bridge(2.0) == pytest.approx(1.3)
    grid = bridge(np.linspace(1, 3, 50))
    assert np.all(np.diff(grid) < 0)
    assert np.isnan(bridge(np.array([0.9, 3.1]))).all()
    with pytest.raises(ValueError):
        HiguchiBridge(np.array([1.0, 2.0]), np.array([1.3, 1.3]))


def test_published_calibration_covers_the_sealed_grid() -> None:
    table = json.loads(RESULTS.read_text(encoding="utf-8"))
    np.testing.assert_allclose(table["pont"]["exposant"], np.arange(50, 301, 5) / 100)
    assert len(BRIDGE_EXPONENTS) == 51
    assert table["reglages"]["realisations"] == BRIDGE_REALISATIONS == 20
    bridge = HiguchiBridge.from_json(RESULTS)  # Refuse un pont non décroissant.
    low, high = np.array(table["pont"]["hfd_min"]), np.array(table["pont"]["hfd_max"])
    assert np.all((low <= bridge.values) & (bridge.values <= high))


def test_filter_removes_mains_and_out_of_band_oscillations() -> None:
    pytest.importorskip("mne")
    time = np.arange(int(20 * RATE)) / RATE
    kept = np.sin(2 * np.pi * 20 * time)
    removed = sum(np.sin(2 * np.pi * f * time) for f in (50, 100, 200))
    filtered = filter_signal((kept + removed)[None], RATE)[0]
    middle = slice(int(5 * RATE), int(15 * RATE))
    assert np.abs(filtered - kept)[middle].max() < 0.02


@pytest.mark.filterwarnings("ignore::DeprecationWarning")
def test_spectral_fit_separates_background_and_peak() -> None:
    pytest.importorskip("fooof")
    freqs = np.arange(1, 241) * 0.5
    background = 2.0 - 1.5 * np.log10(freqs)
    peak = 0.8 * np.exp(-((freqs - 10.0) ** 2) / (2 * 1.5 ** 2))
    fit = fit_spectrum(freqs, 10 ** (background + peak))
    assert fit.exponent == pytest.approx(1.5, abs=0.03)
    assert fit.offset == pytest.approx(2.0, abs=0.05)
    assert fit.peak_frequency["alpha"] == pytest.approx(10.0, abs=0.1)
    assert fit.peak_power["alpha"] == pytest.approx(0.8, abs=0.03)
    assert np.isnan(fit.peak_frequency["beta"])
    assert abs(fit.peak_power["beta"]) < 0.05


def test_sign_flip_enumerates_every_configuration() -> None:
    d = np.array([0.3, -0.1, 0.8, 0.2])
    sums = [np.dot(signs, d) for signs in product((1, -1), repeat=4)]
    assert sign_flip_p(d) == np.mean([x >= d.sum() - 1e-12 for x in sums])
    assert sign_flip_p(np.ones(15)) == 2.0 ** -15
    assert sign_flip_p(np.zeros(5)) == 1.0
    for bad in (np.array([1.0, np.nan]), np.ones((2, 2)), np.ones(21)):
        with pytest.raises(ValueError):
            sign_flip_p(bad)


def session(rng: np.random.Generator, *, alpha: float = 0.8, exponent: float = 1.5,
            shift: float = 0.0, spread: float = 0.2, epochs: int = 200) -> SessionMeasures:
    """Session où HFD baisse de 0,1 par unité de puissance alpha, plus ``shift``."""
    power = alpha + spread * rng.standard_normal(epochs)
    offset = 1.0 + 0.1 * rng.standard_normal(epochs)
    hfd = 1.5 + shift - 0.1 * power + 0.004 * rng.standard_normal(epochs)
    empty = {"alpha": float("nan"), "beta": float("nan")}
    return SessionMeasures(hfd, power, offset, SpectralFit(exponent, 1.0, 0.99, empty, empty))


def test_power_route_removes_a_rise_carried_by_alpha_alone() -> None:
    rng = np.random.default_rng(11)
    pairs = [(session(rng, alpha=0.6), session(rng)) for _ in range(15)]
    result = power_route(pairs)
    assert (result["verdict"], result["bras"]) == ("DISPARAÎT", "regression")
    assert abs(result["S"]) < 0.1


def test_power_route_keeps_a_rise_that_alpha_does_not_carry() -> None:
    rng = np.random.default_rng(12)
    pairs = [(session(rng, shift=0.02), session(rng)) for _ in range(15)]
    result = power_route(pairs)
    assert result["verdict"] == "SURVIT"
    assert result["S"] == pytest.approx(1.0, abs=0.1)
    assert result["p"] == 2.0 ** -15


def test_power_route_switches_to_matching_then_abstains_without_overlap() -> None:
    rng = np.random.default_rng(13)
    apart = [(session(rng, alpha=0.2, spread=0.02), session(rng, spread=0.02))
             for _ in range(15)]
    result = power_route(apart)
    assert result["vif_median"] > 10
    assert (result["verdict"], result["bras"]) == ("NON CONCLUSIF", "appariement")


@pytest.mark.parametrize("gain, verdict", ((1.0, "COHÉRENT"), (2.0, "EXCÈS"), (0.3, "DÉFICIT")))
def test_aperiodic_route_reads_the_ratio_to_the_bridge(gain: float, verdict: str) -> None:
    bridge = HiguchiBridge(np.array([1.0, 2.0]), np.array([1.5, 1.3]))
    empty = {"alpha": float("nan"), "beta": float("nan")}

    def flat(exponent: float, hfd: float) -> SessionMeasures:
        return SessionMeasures(np.full(9, hfd), np.zeros(9), np.zeros(9),
                               SpectralFit(exponent, 0.0, 1.0, empty, empty))

    before, after = float(bridge(1.6)), float(bridge(1.4))
    pairs = [(flat(1.4, before + gain * (after - before)), flat(1.6, before))] * 15
    result = aperiodic_route(pairs, bridge)
    assert result["verdict"] == verdict
    assert result["R"] == pytest.approx(gain)
    still = [(flat(1.6, before + 0.1), flat(1.6, before))] * 15
    with np.errstate(divide="ignore"):
        assert aperiodic_route(still, bridge)["verdict"] == "NON CONCLUSIF"
    shifted = [(flat(1.4, after + 0.3), flat(1.6, before + 0.3))] * 15
    assert aperiodic_route(shifted, bridge)["verdict"] == "NON CONCLUSIF_PONT"
