#region imports
from AlgorithmImports import *

import numpy as np

from residuals import (
    ALLOCATIONS,
    DEFAULT_END,
    DEFAULT_START,
    allocate_weights,
    backtest_window,
    basket_betas,
    centered_log_prices,
    fourier_signal,
    pca_residuals,
    permute_rows,
    zscore_signal,
)
# endregion


class PCAStatArbitrageAlgorithm(QCAlgorithm):
    """
    PCA Statistical Arbitrage Mean Reversion.

    This strategy uses principal component analysis and linear regression
    to perform statistical arbitrage. Mean-reversion models exploit pricing
    inefficiencies between groups of correlated securities.

    Reference: Hands-On AI Trading with Python, QuantConnect, and AWS
    Chapter 06 - Applied Machine Learning, Example 13

    How it works:
    1. Select top stocks by dollar volume from a universe
    2. Calculate principal components from log prices
    3. Fit OLS regression for each stock using PCA factors
    4. Compute z-scores of residuals (deviation from model)
    5. Enter mean-reversion trades on stocks with extreme z-scores

    Parameters:
    - num_components: Number of PCA components (default: 3)
    - lookback_days: Historical window for PCA fitting (default: 60)
    - z_score_threshold: Minimum z-score to trade (default: 1.5)
    - universe_size: Number of stocks in universe (default: 100)

    Signal-extraction variants (issue #31791, tranche 2). The defaults
    reproduce the original algorithm exactly:
    - extractor: "zscore" (default, original) or "fourier"
    - signal_input: "residuals" (default) or "raw" (centred log prices,
      no factor removed: the raw-returns contrast of the reference paper)
    - permute_seed: -1 (default, off); a seed >= 0 shuffles the time order
      of the series before extraction (negative control)
    - fourier_window, fourier_keep: window and kept frequencies of the
      Fourier extractor (default 30 and 3)

    Allocation variants (issue #31791, tranche 2b). The default reproduces
    the original long-only allocation exactly:
    - allocation: "long" (default, original), "long_short" (dollar-neutral,
      gross exposure 1) or "beta_neutral" (long_short with the short leg
      rescaled so that the beta to the equal-weighted basket nets to zero)

    Backtest window (issue #31791, tranche 2c). The default reproduces the
    original 2015-2024 window exactly:
    - start_date, end_date: "YYYY-MM-DD" (default "2015-01-01", "2024-01-01")
    """

    def initialize(self):
        start, end = backtest_window(
            self.get_parameter("start_date", DEFAULT_START),
            self.get_parameter("end_date", DEFAULT_END),
        )
        self.set_start_date(*start)
        self.set_end_date(*end)
        self.set_cash(1_000_000)
        self.set_brokerage_model(BrokerageName.INTERACTIVE_BROKERS_BROKERAGE, AccountType.MARGIN)
        self.settings.minimum_order_margin_portfolio_percentage = 0

        self._num_components = self.get_parameter("num_components", 3)
        self._lookback = self.get_parameter("lookback_days", 60)
        self._z_score_threshold = self.get_parameter("z_score_threshold", 1.5)
        self._universe_size = self.get_parameter("universe_size", 100)
        self._extractor = self.get_parameter("extractor", "zscore")
        self._signal_input = self.get_parameter("signal_input", "residuals")
        self._fourier_window = self.get_parameter("fourier_window", 30)
        self._fourier_keep = self.get_parameter("fourier_keep", 3)
        self._allocation = self.get_parameter("allocation", "long")
        permute_seed = self.get_parameter("permute_seed", -1)
        self._permute_rng = (
            np.random.default_rng(permute_seed) if permute_seed >= 0 else None
        )
        if self._extractor not in ("zscore", "fourier"):
            raise ValueError(f"unknown extractor: {self._extractor}")
        if self._signal_input not in ("residuals", "raw"):
            raise ValueError(f"unknown signal_input: {self._signal_input}")
        if self._allocation not in ALLOCATIONS:
            raise ValueError(f"unknown allocation: {self._allocation}")

        schedule_symbol = Symbol.create("SPY", SecurityType.EQUITY, Market.USA)
        date_rule = self.date_rules.month_start(schedule_symbol)
        self.universe_settings.schedule.on(date_rule)
        self.universe_settings.data_normalization_mode = (
            DataNormalizationMode.RAW
        )
        self._universe = self.add_universe(self._select_assets)

        self.schedule.on(
            date_rule,
            self.time_rules.after_market_open(schedule_symbol, 1),
            self._trade
        )

        chart = Chart('Explained Variance Ratio')
        self.add_chart(chart)
        for i in range(self._num_components):
            chart.add_series(
                Series(f"Component {i}", SeriesType.LINE, "")
            )

    def _select_assets(self, fundamental):
        """Select top stocks by dollar volume above $5."""
        return [
            f.symbol
            for f in sorted(
                [f for f in fundamental if f.price > 5],
                key=lambda f: f.dollar_volume
            )[-self._universe_size:]
        ]

    def _trade(self):
        """Execute PCA stat-arb trading logic."""
        tradeable_assets = [
            symbol
            for symbol in self._universe.selected
            if (self.securities[symbol].price and
                symbol in self.current_slice.quote_bars)
        ]

        if len(tradeable_assets) < 10:
            return

        # Get historical close prices, scaled for splits/dividends
        history = self.history(
            tradeable_assets, self._lookback, Resolution.DAILY,
            data_normalization_mode=DataNormalizationMode.SCALED_RAW
        ).close.unstack(level=0)

        if history.empty or history.shape[0] < 20:
            return

        # Compute portfolio weights via PCA stat-arb
        weights = self._get_weights(history)

        if isinstance(weights, dict) and not weights:
            return
        if hasattr(weights, 'empty') and weights.empty:
            return

        # Enter mean-reversion positions (positive = long, negative = short)
        self.set_holdings(
            [
                PortfolioTarget(symbol, weight)
                for symbol, weight in weights.items()
            ],
            True
        )

    def _get_weights(self, history):
        """
        Compute target weights from PCA residuals (positive = long).

        Steps:
        1-3. PCA residuals of the log prices (``residuals.pca_residuals``,
             shared with the research notebook of #31791)
        4. Extract a score per stock (z-score by default, or Fourier
           filter), optionally on raw centred log prices or on a
           time-shuffled series (controls of #31791)
        5. Allocate (``residuals.allocate_weights``): long the stocks with
           extreme negative scores, and in the neutral modes short the
           stocks with extreme positive scores
        """
        result = pca_residuals(history, self._num_components)
        if result is None:
            return {}

        # Plot explained variance
        for i in range(self._num_components):
            self.plot(
                'Explained Variance Ratio', f"Component {i}",
                result.explained_variance_ratio[i]
            )

        if self._signal_input == "residuals":
            series = result.residuals
        else:
            series = centered_log_prices(history)
        if self._permute_rng is not None:
            series = permute_rows(series, self._permute_rng)

        # Extract the signal of the last session (z-score by default)
        if self._extractor == "zscore":
            scores = zscore_signal(series)
        else:
            scores = fourier_signal(
                series, self._fourier_window, self._fourier_keep
            )

        # Long the stocks far below their reference level (mean reversion);
        # the neutral modes also short the stocks far above it
        betas = (
            basket_betas(history) if self._allocation == "beta_neutral"
            else None
        )
        weights = allocate_weights(
            scores, self._z_score_threshold, self._allocation, betas
        )
        self.plot('Selection', 'Selected', len(weights))
        if self._allocation != "long" and not weights.empty:
            self.plot('Selection', 'Short', int((weights < 0).sum()))
        return weights
