# region imports
from AlgorithmImports import *
# endregion
import numpy as np
from collections import deque
from datetime import date

from risk_kernel import RiskKernel, check_mode
from har_variance import (annualized_variance, check_variance_mode,
                          daily_variance, fit_har, naive_daily_variance,
                          target_weight)

# Noyau de risque deterministe (#24698), parametre `kernel` : off (defaut, code
# inchange) | cap90 | kernel_nocb | kernel. Le noyau vit dans risk_kernel.py,
# copie identique de projects/RiskKernel/risk_kernel.py.

# Mesure ligue (#26329, protocole #21594) : parametre `mode`.
# `strategy` (defaut) = code inchange (chemin d'origine, ordre pour ordre) ;
# `naivevol` = meme code, prevision HAR remplacee par exp(moyenne des log RV des
# 22 dernieres seances) ; `spy` / `6040` / `ew6` = references detenues,
# reequilibrees le meme lundi. Passe continue 2015-01-01 -> 2026-07-01 :
# chart `shadow` (e0..e4) pour les seances d'avant 2025-01-01 (fenetre F1),
# chart `shadow2` (e0..e4) pour les suivantes (fenetre F2), chaque compteur
# repartant de e0. Le noyau `kernel` ne s'applique qu'au chemin strategie :
# la combinaison mode != 'strategy' x kernel != 'off' est refusee dans
# `initialize` (garde croise, cf #26547 / #26548).
#
# Variance prevue (#34558) : parametre `variance`. `corrected` (defaut) annualise
# par 252 une moyenne arithmetique corrigee du biais logarithmique ; `legacy`
# rejoue le calcul d'origine (cf har_variance.py). Les modes `voltarget` et
# `voltargetnaive` dimensionnent chaque ligne sur la seule variance prevue (HAR
# ou moyenne des 22 dernieres), sans rendement moyen estime.
MODES = ("strategy", "naivevol", "voltarget", "voltargetnaive",
         "spy", "6040", "ew6")
VOLTARGET_MODES = ("voltarget", "voltargetnaive")
NAIVE_MODES = ("naivevol", "voltargetnaive")
F1_END = date(2025, 1, 1)


class HarrvKellyAlgorithm(QCAlgorithm):
    """HAR-RV Kelly 1/4 strategy on a multi-asset portfolio.

    Uses the Heterogeneous Autoregressive (HAR) model of Corsi (2009)
    to forecast 5-day realized variance from daily RV, then applies
    Kelly criterion at 1/4 fraction for position sizing.

    HAR(log RV_{t+5}) = b0 + b_d*log(RV_t) + b_w*mean(log RV_{t-5:t})
                      + b_m*mean(log RV_{t-22:t})

    OLS coefficients refit every 22 days on a rolling 500-day window.
    Direction via 5-day momentum (return sign).

    Assets: SPY, EFA, EEM, TLT, GLD, DBC.

    Optional deterministic risk kernel (#24698), parameter `kernel`:
    `cap90` caps gross exposure at 0.90; `kernel_nocb` adds a stop 2 ATR(14)
    below the order price on each line (a stopped line stays flat until the
    next Monday rebalance); `kernel` adds a circuit breaker (after a session
    at -3 % or worse, liquidate at the next open, re-enter the session after).
    `off` (default) leaves the strategy unchanged.

    Measurement modes (#26329): `mode=naivevol` swaps the HAR forecast for
    the mean of the last 22 daily RV (exp of the mean log under
    `variance=legacy`); `mode=spy|6040|ew6` are held references rebalanced on
    the same Mondays (6040 adds BND to the universe).

    Variance (#34558): `variance=corrected` (default) or `legacy` (original
    scaling and log bias). `mode=voltarget|voltargetnaive` size each line as
    target_vol / forecast_vol / 6, long only, with no estimated mean return.
    """

    def initialize(self):
        self.set_start_date(2015, 1, 1)
        self.set_end_date(2026, 7, 1)
        self.set_cash(100000)

        self.set_brokerage_model(
            BrokerageName.INTERACTIVE_BROKERS_BROKERAGE, AccountType.MARGIN
        )

        # League de reference (#26329) : `mode` selectionne la strategie ou un
        # portefeuille reference mesure sur le meme historique.
        self.mode = self.get_parameter("mode", "strategy")
        if self.mode not in MODES:
            raise ValueError(f"unknown mode {self.mode}")

        self.tickers = ["SPY", "EFA", "EEM", "TLT", "GLD", "DBC"]
        self.symbols = {}
        for ticker in self.tickers:
            equity = self.add_equity(ticker, Resolution.DAILY)
            self.symbols[ticker] = equity.symbol
        if self.mode == "6040":
            # Le 60/40 tient 40 % en obligations agregat (BND, #26548) : 7e
            # actif ajoute seulement pour ce mode de reference ; exclu de la
            # boucle de RV (`on_data`) qui ne suit que `self.tickers`.
            self.symbols["BND"] = self.add_equity("BND", Resolution.DAILY).symbol

        self.set_benchmark(self.symbols["SPY"])

        # HAR parameters
        self.train_window = 500
        self.refit_freq = 22
        self.kelly_fraction = 0.25
        self.forecast_horizon = 5
        self.variance = self.get_parameter("variance", "corrected")
        check_variance_mode(self.variance)
        self.target_vol = float(self.get_parameter("target_vol", "0.10"))

        # Per-asset state
        self.daily_rv = {t: deque(maxlen=self.train_window + 50) for t in self.tickers}
        self.daily_ret = {t: deque(maxlen=50) for t in self.tickers}
        self.har_fit = {t: None for t in self.tickers}
        self.last_fit_day = {t: -100 for t in self.tickers}

        self.day_count = 0

        # Rebalance weekly
        self.schedule.on(
            self.date_rules.every(DayOfWeek.MONDAY),
            self.time_rules.after_market_open(self.symbols["SPY"], 30),
            self.rebalance,
        )

        self.set_warm_up(250, Resolution.DAILY)

        # --- Mesure ligue (#26329) -------------------------------------------
        # `self.mode` est deja lu et valide en tete de `initialize` (#26547).
        self.shadow_bars = 0
        self.shadow2_bars = 0
        # Proprietes publiees avec le verdict (protocole #26329).
        self.n_rebalances = 0          # lundis passes avec au moins un poids
        self.n_renormalized = 0        # reequilibrages renormalises (total > 1)
        self.n_weights = 0             # poids non nuls emis
        self.n_capped = 0              # poids bornes a 0,30 avant renormalisation
        self.first_rebalance = None    # date du premier reequilibrage effectif
        self.n_fills = 0               # ordres remplis (mode strategie)
        self.fill_lag_sum = 0.0        # somme envoye -> remplacement, secondes

        # Calibration de la variance (#34558) : chaque prevision utilisee est
        # comparee a la moyenne des r^2 des `forecast_horizon` seances suivantes.
        self.pending = {t: [] for t in self.tickers}
        self.sum_predicted = 0.0
        self.sum_realized = 0.0
        self.n_scored = 0
        self.n_zero_returns = 0
        self.n_returns = 0
        # En mode `strategy` corrige, le poids `legacy` est recalcule en ombre
        # (sans ordre) pour compter les poids que la correction deplace.
        self.n_compared = 0
        self.n_changed = 0
        self.gross_sum = 0.0

        # --- Noyau de risque deterministe (#24698) ---------------------------
        self.kernel = self.get_parameter("kernel", "off")
        check_mode(self.kernel)
        # Un noyau de risque n'a de sens que sur la strategie. Sur un mode de
        # reference, le coupe-circuit liquiderait le portefeuille de reference et
        # la re-entree lirait des cibles vides : la reference resterait a plat
        # jusqu'au lundi suivant. On refuse la combinaison des que les deux sont
        # actives.
        if self.mode != "strategy" and self.kernel != "off":
            raise ValueError(
                f"mode={self.mode!r} est un portefeuille de reference : le "
                f"noyau de risque (kernel={self.kernel!r}) le liquiderait et "
                "le laisserait a plat. Mettre kernel='off' (ou mode='strategy')."
            )
        # Construit apres `rebalance` : le lundi, le rebalancement passe d'abord.
        self.risk = RiskKernel(self, self.kernel,
                               {t: self.symbols[t] for t in self.tickers},
                               self.symbols["SPY"])

    def on_data(self, data: Slice):
        for ticker, sym in self.symbols.items():
            if ticker == "BND":
                continue
            if not data.ContainsKey(sym):
                continue
            bar = data[sym]
            if bar is None:
                continue
            hist = self.history(sym, 2, Resolution.DAILY)
            if hist is not None and len(hist) >= 2:
                prev = float(hist["close"].iloc[-2])
                curr = float(bar.close)
                if prev > 0:
                    r = np.log(curr / prev)
                    self.daily_rv[ticker].append(r ** 2)
                    self.daily_ret[ticker].append(r)
                    if not self.is_warming_up:
                        self._score(ticker, r ** 2)
        self.day_count += 1
        if not self.is_warming_up and data.bars.contains_key(self.symbols["SPY"]):
            # Trace en ombre (#18923) : une cloture par seance, seance k dans e{k % 5}.
            # Fenetres F1/F2 (#26329) : shadow avant 2025-01-01, shadow2 ensuite.
            if self.time.date() < F1_END:
                self.plot("shadow", f"e{self.shadow_bars % 5}",
                          self.portfolio.total_portfolio_value)
                self.shadow_bars += 1
            else:
                self.plot("shadow2", f"e{self.shadow2_bars % 5}",
                          self.portfolio.total_portfolio_value)
                self.shadow2_bars += 1
            self.risk.on_close()

    def rebalance(self):
        # --- References detenues (#26329) : reequilibrees le meme lundi, ------
        # sans porte d'estimation : detenues des le premier lundi trace.
        if self.mode == "spy":
            weights = {"SPY": 1.0}
        elif self.mode == "6040":
            weights = {"SPY": 0.6, "BND": 0.4}
        elif self.mode == "ew6":
            weights = {t: 1.0 / 6.0 for t in self.tickers}
        else:
            weights = None

        if weights is not None:
            for ticker, w in weights.items():
                self.set_holdings(self.symbols[ticker], w)
            return

        if self.is_warming_up:
            return

        weights = {}
        legacy_weights = {}
        shadow = self.mode == "strategy" and self.variance == "corrected"
        for ticker in self.tickers:
            if len(self.daily_rv[ticker]) < self.train_window:
                continue

            var_ann = self._annual_variance(ticker, self.variance)
            if var_ann is None or var_ann <= 0:
                continue

            rets = list(self.daily_ret[ticker])
            if len(rets) < 5:
                continue

            w = self._line_weight(var_ann, rets)
            if w > 0:
                self.n_weights += 1
            weights[ticker] = w
            self.pending[ticker].append(
                [var_ann / 252, 0.0, 0])  # prevu, somme realisee, seances

            if shadow:
                legacy_var = self._annual_variance(ticker, "legacy")
                legacy_weights[ticker] = self._line_weight(
                    legacy_var, rets, count=False)

        if shadow and weights:
            self._count_changes(weights, legacy_weights)

        total = sum(weights.values())
        if weights:
            self.n_rebalances += 1
            if self.first_rebalance is None:
                self.first_rebalance = self.time.date()
            if total > 1.0:
                self.n_renormalized += 1
        if total > 1.0:
            weights = {t: w / total for t, w in weights.items()}
        if weights:
            self.gross_sum += sum(weights.values())

        weights = self.risk.cap(weights)
        if self.risk.rebalance(weights):
            # Le lundi rouvre les lignes stoppees la semaine precedente.
            return

        for ticker in self.tickers:
            sym = self.symbols[ticker]
            w = weights.get(ticker, 0.0)
            if w > 0.001:
                self.set_holdings(sym, w)
            else:
                self.liquidate(sym)

    def _line_weight(self, var_ann, rets, count=True):
        """Poids d'une ligne avant renormalisation, plafonne a 0,30."""
        if var_ann is None or var_ann <= 1e-8:
            return 0.0
        if self.mode in VOLTARGET_MODES:
            raw = target_weight(var_ann, self.target_vol, len(self.tickers))
            direction = 1.0
        else:
            # Direction via 5-day momentum, Kelly f = mu / sigma^2, fraction 1/4.
            direction = 1.0 if sum(rets[-5:]) > 0 else 0.0
            mu_ann = (np.mean(rets[-20:]) if len(rets) >= 20 else 0.0) * 252
            raw = max(0, mu_ann / var_ann * self.kelly_fraction)
        if count and raw > 0.30 and direction > 0:
            self.n_capped += 1
        return min(raw, 0.30) * direction

    def _annual_variance(self, ticker, variance):
        rv = np.array(self.daily_rv[ticker])[-self.train_window:]
        if self.mode in NAIVE_MODES:
            daily = naive_daily_variance(rv, variance)
        else:
            fit = self._har_fit(ticker, rv)
            if fit is None:
                return None
            daily = daily_variance(rv, fit, self.forecast_horizon, variance)
        return annualized_variance(daily, self.forecast_horizon, variance)

    def _har_fit(self, ticker, rv):
        due = (self.day_count - self.last_fit_day[ticker]) >= self.refit_freq
        if due or self.har_fit[ticker] is None:
            fit = fit_har(rv)
            if fit is not None:
                self.har_fit[ticker] = fit
                self.last_fit_day[ticker] = self.day_count
        return self.har_fit[ticker]

    def _score(self, ticker, realized):
        self.n_returns += 1
        if realized == 0:
            self.n_zero_returns += 1
        open_forecasts = []
        for item in self.pending[ticker]:
            item[1] += realized
            item[2] += 1
            if item[2] < self.forecast_horizon:
                open_forecasts.append(item)
                continue
            self.sum_predicted += item[0]
            self.sum_realized += item[1] / item[2]
            self.n_scored += 1
        self.pending[ticker] = open_forecasts

    def _count_changes(self, weights, legacy_weights):
        def normalized(w):
            total = sum(w.values())
            return {t: v / total for t, v in w.items()} if total > 1.0 else w
        new = normalized(weights)
        old = normalized(legacy_weights)
        for ticker, w in new.items():
            self.n_compared += 1
            if abs(w - old.get(ticker, 0.0)) > 1e-6:
                self.n_changed += 1

    def on_order_event(self, order_event):
        # Propriete #20264 : delai envoye -> remplacement (observation pure,
        # gardee : un attribut absent de l'API n'arrete jamais le run).
        if order_event.status == OrderStatus.FILLED:
            try:
                order = self.transactions.get_order_by_id(order_event.order_id)
                lag = (order_event.utc_time - order.time).total_seconds()
                if lag >= 0:
                    self.n_fills += 1
                    self.fill_lag_sum += lag
            except AttributeError:
                pass
        self.risk.on_order_event(order_event)

    def on_end_of_algorithm(self):
        self.set_runtime_statistic("Mode", self.mode)
        self.set_runtime_statistic("Variance", self.variance)
        if self.n_scored:
            self.set_runtime_statistic(
                "Variance prevue/realisee",
                f"{self.sum_predicted / self.sum_realized:.3f} ({self.n_scored})")
        if self.n_returns:
            self.set_runtime_statistic(
                "Rendements nuls", f"{self.n_zero_returns}/{self.n_returns}")
        if self.n_compared:
            self.set_runtime_statistic(
                "Poids changes vs legacy", f"{self.n_changed}/{self.n_compared}")
        if self.n_rebalances:
            self.set_runtime_statistic(
                "Exposition moyenne", f"{self.gross_sum / self.n_rebalances:.3f}")
        for name, value in self.risk.statistics().items():
            self.set_runtime_statistic(name, value)
        if self.n_rebalances:
            self.set_runtime_statistic(
                "Poids bornes 0,30", f"{self.n_capped}/{self.n_weights}")
            self.set_runtime_statistic(
                "Renormalisations", f"{self.n_renormalized}/{self.n_rebalances}")
            self.set_runtime_statistic(
                "Premier reequilibrage", str(self.first_rebalance))
        if self.n_fills:
            self.set_runtime_statistic(
                "Remplissage moyen (s)", f"{self.fill_lag_sum / self.n_fills:.1f}")
