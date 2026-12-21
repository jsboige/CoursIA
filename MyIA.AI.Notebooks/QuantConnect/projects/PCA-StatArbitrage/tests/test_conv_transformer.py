"""Invariants de l'extracteur transformer convolutionnel (tranche 3a de #31791)."""

import sys
from datetime import date
from pathlib import Path

import numpy as np
import pandas as pd
import pytest

torch = pytest.importorskip("torch")

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from conv_transformer import (  # noqa: E402
    ConvTransformer,
    conv_transformer_weights,
    cumulative_windows,
    months_between,
    neutral_l1,
    train_conv_transformer,
    training_panel,
)


def test_fenetres_cumulees_partent_de_la_veille() -> None:
    values = np.arange(40, dtype=float).reshape(20, 2) ** 2
    windows = cumulative_windows(values, lookback=5)
    assert windows.shape == (15, 2, 5)
    np.testing.assert_allclose(windows[0, 1], values[1:6, 1] - values[0, 1])
    np.testing.assert_allclose(windows[-1, 0], values[15:20, 0] - values[14, 0])


def test_fenetres_vides_si_historique_trop_court() -> None:
    assert cumulative_windows(np.zeros((5, 3)), lookback=5).shape == (0, 3, 5)


def test_echantillon_aligne_sans_anticipation() -> None:
    rng = np.random.default_rng(0)
    index = pd.date_range("2020-01-01", periods=80, freq="B")
    prices = pd.DataFrame(
        np.exp(rng.normal(0, 0.01, (80, 3)).cumsum(axis=0)) * 100,
        index=index, columns=list("ABC"),
    )
    series = np.log(prices) - np.log(prices).mean()
    windows, targets = training_panel(series, prices, lookback=10, horizon=5)
    assert windows.shape == (65, 3, 10)
    assert targets.shape == (65, 3)
    # La fenetre k finit a la seance k + 10 ; sa cible part de cette seance.
    k = 7
    end = k + 10
    expected = prices.iloc[end + 5] / prices.iloc[end] - 1.0
    np.testing.assert_allclose(targets[k], expected - expected.mean(), rtol=1e-5)
    np.testing.assert_allclose(
        windows[k, 2],
        series["C"].iloc[end - 9:end + 1] - series["C"].iloc[end - 10],
        rtol=1e-5,
    )
    # La derniere cible lit la derniere seance, jamais au-dela.
    last = len(windows) - 1 + 10
    assert last + 5 == len(prices) - 1


def test_pas_garde_la_seance_la_plus_recente() -> None:
    rng = np.random.default_rng(1)
    index = pd.date_range("2020-01-01", periods=80, freq="B")
    prices = pd.DataFrame(
        np.exp(rng.normal(0, 0.01, (80, 3)).cumsum(axis=0)) * 100,
        index=index, columns=list("ABC"),
    )
    full_windows, full_targets = training_panel(prices, prices, lookback=10, horizon=5)
    windows, targets = training_panel(prices, prices, lookback=10, horizon=5, stride=4)
    kept = np.arange(64, -1, -4)[::-1]
    assert len(windows) == len(kept) == 17
    np.testing.assert_array_equal(windows, full_windows[kept])
    np.testing.assert_array_equal(targets[-1], full_targets[-1])
    with pytest.raises(ValueError):
        training_panel(prices, prices, stride=0)


def test_echantillon_ecarte_les_titres_incomplets() -> None:
    index = pd.date_range("2020-01-01", periods=60, freq="B")
    prices = pd.DataFrame(100.0, index=index, columns=list("ABC"))
    prices.iloc[3, 1] = np.nan
    windows, targets = training_panel(prices, prices, lookback=10, horizon=5)
    assert windows.shape[1] == targets.shape[1] == 2


@pytest.mark.parametrize("seed", range(3))
def test_poids_neutres_et_norme_l1(seed: int) -> None:
    raw = torch.from_numpy(np.random.default_rng(seed).normal(size=(4, 9)))
    weights = neutral_l1(raw)
    np.testing.assert_allclose(weights.sum(dim=-1).numpy(), 0.0, atol=1e-12)
    np.testing.assert_allclose(weights.abs().sum(dim=-1).numpy(), 1.0)


def test_convolution_causale() -> None:
    torch.manual_seed(0)
    model = ConvTransformer().eval()
    x = torch.randn(3, 30)
    changed = x.clone()
    changed[:, 20:] += 5.0
    pad = (model.filter_size - 1, 0)

    def features(inputs: torch.Tensor) -> torch.Tensor:
        # Hors normalisation d'instance, qui lit toute la fenetre par
        # construction (equation A.2) : la convolution seule est causale.
        out = model.conv0(torch.nn.functional.pad(inputs.unsqueeze(1), pad))
        return model.conv1(torch.nn.functional.pad(torch.relu(out), pad))

    np.testing.assert_allclose(
        features(x)[..., :20].detach().numpy(),
        features(changed)[..., :20].detach().numpy(),
    )
    assert model(x).shape == (3,)


def _panel_rappel(seed: int, samples: int, stocks: int) -> tuple[np.ndarray, np.ndarray]:
    """Panel synthetique : le rendement a venir s'oppose au chemin recent."""
    rng = np.random.default_rng(seed)
    windows = rng.normal(0, 0.01, (samples, stocks, 30)).cumsum(axis=2)
    targets = -0.5 * windows[:, :, -1] + rng.normal(0, 0.002, (samples, stocks))
    targets -= targets.mean(axis=1, keepdims=True)
    return windows.astype(np.float32), targets.astype(np.float32)


def test_apprend_un_rappel_plante_hors_echantillon() -> None:
    windows, targets = _panel_rappel(0, samples=120, stocks=20)
    model, report = train_conv_transformer(windows, targets, seed=0, epochs=15, batch_days=40)
    assert report.samples == 120 and report.stocks == 20
    assert report.in_sample_sharpe > 0.5
    test_windows, test_targets = _panel_rappel(1, samples=60, stocks=20)
    with torch.no_grad():
        raw = model(torch.from_numpy(test_windows).reshape(-1, 30)).reshape(60, 20)
        weights = neutral_l1(raw).numpy()
    portfolio = (weights * test_targets).sum(axis=1)
    assert portfolio.mean() / portfolio.std() > 0.5


def test_meme_graine_memes_poids() -> None:
    windows, targets = _panel_rappel(2, samples=30, stocks=6)
    index = pd.date_range("2020-01-01", periods=40, freq="B")
    series = pd.DataFrame(
        np.random.default_rng(3).normal(size=(40, 6)).cumsum(axis=0),
        index=index, columns=list("ABCDEF"),
    )
    first, _ = train_conv_transformer(windows, targets, seed=4, epochs=3, batch_days=10)
    second, _ = train_conv_transformer(windows, targets, seed=4, epochs=3, batch_days=10)
    pd.testing.assert_series_equal(
        conv_transformer_weights(first, series), conv_transformer_weights(second, series)
    )


def test_poids_de_decision() -> None:
    windows, targets = _panel_rappel(5, samples=30, stocks=6)
    model, _ = train_conv_transformer(windows, targets, seed=0, epochs=2, batch_days=10)
    index = pd.date_range("2020-01-01", periods=40, freq="B")
    series = pd.DataFrame(
        np.random.default_rng(6).normal(size=(40, 6)).cumsum(axis=0),
        index=index, columns=list("ABCDEF"),
    )
    series.iloc[5, 0] = np.nan
    weights = conv_transformer_weights(model, series)
    assert set(weights.index) == set("BCDEF")
    assert weights.is_monotonic_decreasing
    assert weights.sum() == pytest.approx(0.0, abs=1e-6)
    assert weights.abs().sum() == pytest.approx(1.0, abs=1e-6)
    assert conv_transformer_weights(model, series.iloc[:20]).empty


def test_entrainement_refuse_un_echantillon_degenere() -> None:
    with pytest.raises(ValueError):
        train_conv_transformer(np.zeros((1, 5, 30)), np.zeros((1, 5)))


def test_mois_entre_deux_dates() -> None:
    assert months_between(date(2015, 7, 1), date(2016, 1, 4)) == 6
    assert months_between(date(2015, 12, 1), date(2016, 1, 1)) == 1
    assert months_between(date(2016, 1, 1), date(2016, 1, 31)) == 0
