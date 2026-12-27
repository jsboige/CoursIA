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

    Conv-transformer extractor (issue #31791, tranche 3a), selected by
    extractor="conv_transformer" (module ``conv_transformer``, PyTorch,
    imported only in this mode). The network of the reference paper reads
    30-session windows of the series and outputs the weights directly, so
    z_score_threshold and allocation are not read in this mode; weights are
    dollar-neutral with gross exposure 1. signal_input and permute_seed keep
    their meaning:
    - ct_seed: seed of the network initialisation and batches (default 0)
    - ct_train_days: sessions of each training window (default 500)
    - ct_retrain_months: months between two trainings (default 6)
    - ct_horizon: holding sessions of the training objective (default 21)
    - ct_stride: one training session every ct_stride sessions (default 5,
      to keep each training within the time limit of a backtest)

    Scheduled training (tranche 3b): the network is trained by LEAN's
    ``self.train`` at 08:00 on each rebalancing date, before the trade of
    09:31. Runs of the tranche 3b grid still stopped at 08:00 on a training
    day on the 10-minute limit per time step, and the cause is not
    established (QC bounds scheduled training by a 120-minute leaky bucket).
    The trade only reads the last trained network.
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
        if self._extractor not in ("zscore", "fourier", "conv_transformer"):
            raise ValueError(f"unknown extractor: {self._extractor}")
        if self._extractor == "conv_transformer":
            # PyTorch is imported only here: the default paths never load it.
            import conv_transformer
            self._ct = conv_transformer
            self._ct_seed = self.get_parameter("ct_seed", 0)
            self._ct_train_days = self.get_parameter("ct_train_days", 500)
            self._ct_retrain_months = self.get_parameter("ct_retrain_months", 6)
            self._ct_horizon = self.get_parameter("ct_horizon", 21)
            self._ct_stride = self.get_parameter("ct_stride", 5)
            self._ct_model = None
            self._ct_trained_at = None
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
        if self._extractor == "conv_transformer":
            # Scheduled training (tranche 3b): same dates as the trade, before
            # the open. Grid runs still stopped at 08:00 on the 10-minute
            # limit per time step; cause not established
            self.train(
                date_rule, self.time_rules.at(8, 0),
                self._train_conv_transformer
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

        # Get historical close prices, scaled for splits/dividends; the
        # conv-transformer reads its whole training window
        sessions = (
            self._ct_train_days if self._extractor == "conv_transformer"
            else self._lookback
        )
        history = self.history(
            tradeable_assets, sessions, Resolution.DAILY,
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

        series = self._signal_series(result, history)

        if self._extractor == "conv_transformer":
            return self._conv_transformer_weights(series)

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

    def _signal_series(self, result, history):
        """
        Series read by the extractor: the PCA residuals by default, or the
        centred log prices (``signal_input=raw``), optionally shuffled in
        time (``permute_seed``, negative control of #31791).
        """
        if self._signal_input == "residuals":
            series = result.residuals
        elif self._extractor == "conv_transformer":
            # Same stocks as the residuals, so that R1 and R2 trade the
            # same cross-section
            series = centered_log_prices(history[result.residuals.columns])
        else:
            series = centered_log_prices(history)
        if self._permute_rng is not None:
            series = permute_rows(series, self._permute_rng)
        return series

    def _train_conv_transformer(self):
        """
        Scheduled training of the conv-transformer (tranche 3b of #31791).

        Called by ``self.train`` at 08:00 on each rebalancing date. The
        network is retrained when none exists yet or when
        ``ct_retrain_months`` months have passed since the last training, on
        the windows of the series of the current selection and the forward
        returns known today (nothing after the previous close is read).
        Before the open no quote is known yet, so the cross-section is the
        whole selection, not the stocks quoted at the trade.
        """
        ct = self._ct
        if (
            self._ct_model is not None
            and ct.months_between(self._ct_trained_at, self.time)
            < self._ct_retrain_months
        ):
            return
        assets = list(self._universe.selected or [])
        if len(assets) < 10:
            return
        history = self.history(
            assets, self._ct_train_days, Resolution.DAILY,
            data_normalization_mode=DataNormalizationMode.SCALED_RAW
        ).close.unstack(level=0)
        if history.empty or history.shape[0] < 20:
            return
        result = pca_residuals(history, self._num_components)
        if result is None:
            return
        series = self._signal_series(result, history)
        windows, targets = ct.training_panel(
            series, history[series.columns], horizon=self._ct_horizon,
            stride=self._ct_stride,
        )
        if windows.shape[0] < 2 or windows.shape[1] < 2:
            return

        import time
        started = time.perf_counter()
        self._ct_model, report = ct.train_conv_transformer(
            windows, targets, seed=self._ct_seed
        )
        self._ct_trained_at = self.time
        self.log(
            f"conv_transformer trained: {report.samples} sessions x "
            f"{report.stocks} stocks, in-sample Sharpe "
            f"{report.in_sample_sharpe:.3f} per {self._ct_horizon} "
            f"sessions, {time.perf_counter() - started:.0f} s"
        )
        self.plot(
            'Conv-transformer', 'In-sample Sharpe', report.in_sample_sharpe
        )

    def _conv_transformer_weights(self, series):
        """
        Weights of the conv-transformer extractor (tranche 3a of #31791):
        the last trained network weights the stocks of the current window.
        No network yet (first date, or training skipped): no trade.
        """
        if self._ct_model is None:
            return {}
        weights = self._ct.conv_transformer_weights(self._ct_model, series)
        self.plot('Selection', 'Selected', len(weights))
        if not weights.empty:
            self.plot('Selection', 'Short', int((weights < 0).sum()))
        return weights
