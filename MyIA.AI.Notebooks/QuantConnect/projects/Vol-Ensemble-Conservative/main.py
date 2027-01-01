# region imports
from AlgorithmImports import *
# endregion
import numpy as np
from collections import deque


class VolEnsembleConservativeAlgorithm(QCAlgorithm):
    """Ensemble GARCH + HAR vol forecast with conservative position sizing.

    Combines GARCH(1,1) and HAR(1,5,22) volatility forecasts as an
    ensemble (max of the two = conservative), then sizes positions
    using inverse-vol targeting at half the normal allocation.

    Adds a trend regime filter:
      - Bull regime (SPY > SMA200): full allocation
      - Bear regime (SPY < SMA200): reduce to 50% allocation

    This is the most conservative of the 3 volatility strategies.
    Assets: SPY, EFA, EEM, TLT, GLD, DBC.

    Mesure de ligue (#26322, gabarit #22828) : le parametre `mode` ajoute
    les references detenues et les diagnostics sans toucher la decision de
    la strategie. Valeurs : strategy (defaut, code actuel), spy, 6040,
    ew6 (univers equipondere, diagnostic), noregime (sans le filtre SMA200,
    diagnostic).

    Prevision (#34669) : le parametre `variance` vaut `corrected` (defaut) ou
    `legacy`, le calcul des mesures publiees avant #34669 : HAR sans correction de
    retransformation et ajustee une seule fois, variance GARCH avancee d'un seul
    pas par semaine. Trois modes disent ce que la prevision decide :
      garch      la strategie sans HAR ;
      flat       0,25 sur chaque titre au-dessus de sa SMA50, sans prevision ni regime ;
      portfolio  poids en inverse de la volatilite prevue, mis a l'echelle pour que
                 la volatilite prevue du PORTEFEUILLE soit de 8 % (matrice de
                 correlation des 500 derniers rendements), exposition plafonnee a 1.
    """

    MODES = ("strategy", "spy", "6040", "ew6", "noregime", "garch", "flat", "portfolio")

    def initialize(self):
        self.mode = (self.get_parameter("mode") or "strategy").lower()
        if self.mode not in self.MODES:
            raise ValueError(f"mode inconnu : {self.mode}")
        self.variance = (self.get_parameter("variance") or "corrected").lower()
        if self.variance not in ("corrected", "legacy"):
            raise ValueError(f"variance inconnue : {self.variance}")

        start_date = self.get_parameter("start_date") or "2018-01-01"
        end_date = self.get_parameter("end_date") or "2025-01-01"
        sy, sm, sd = (int(v) for v in start_date.split("-"))
        ey, em, ed = (int(v) for v in end_date.split("-"))
        self.set_start_date(sy, sm, sd)
        self.set_end_date(ey, em, ed)
        self.set_cash(100000)

        self.set_brokerage_model(
            BrokerageName.INTERACTIVE_BROKERS_BROKERAGE, AccountType.MARGIN
        )

        self.tickers = ["SPY", "EFA", "EEM", "TLT", "GLD", "DBC"]
        self.symbols = {}
        if self.mode == "spy":
            subscribed = ["SPY"]
        elif self.mode == "6040":
            subscribed = ["SPY", "BND"]
        else:
            subscribed = list(self.tickers)
        for ticker in subscribed:
            equity = self.add_equity(ticker, Resolution.DAILY)
            self.symbols[ticker] = equity.symbol

        self.set_benchmark(self.symbols["SPY"])

        # GARCH state
        self.garch_params = {t: (1e-5, 0.10, 0.85) for t in self.tickers}
        self.cond_var = {t: None for t in self.tickers}

        # HAR state
        self.har_coefs = {t: None for t in self.tickers}
        self.har_smear = {t: 1.0 for t in self.tickers}
        self.last_har_fit_day = {t: -100 for t in self.tickers}

        # Shared
        self.train_window = 500
        self.refit_freq = 22
        self.last_fit_day = {t: -100 for t in self.tickers}
        self.returns = {t: deque(maxlen=self.train_window + 50) for t in self.tickers}
        self.daily_rv = {t: deque(maxlen=self.train_window + 50) for t in self.tickers}

        # Conservative sizing: half vol target
        self.vol_target_ann = 0.08

        # Regime filter: SMA200 on SPY
        self.spy_sma_ind = self.SMA(self.symbols["SPY"], 200, Resolution.DAILY)
        # Per-asset momentum SMA50
        self.sma50_ind = {}
        for ticker, sym in self.symbols.items():
            self.sma50_ind[ticker] = self.SMA(sym, 50, Resolution.DAILY)

        self.day_count = 0

        self._regime_filter = self.mode != "noregime"
        self._closes = 0

        # Diagnostic (#34669), sans effet sur les ordres
        self._seen = {t: 0 for t in self.tickers}
        self._pending = []   # (ticker, rendements vus, GARCH, HAR) a comparer aux 5 suivants
        self._calib = []     # (GARCH, HAR, observee)
        self._n_weights = 0
        self._n_capped = 0
        self._gross = []
        self._values = []    # (annee, valeur du portefeuille a l'ouverture)

        # Rebalance weekly
        self.schedule.on(
            self.date_rules.every(DayOfWeek.MONDAY),
            self.time_rules.after_market_open(self.symbols["SPY"], 30),
            self.rebalance,
        )

        # Trace journaliere `shadow` (contrat #18923) : valeur du portefeuille a
        # l'ouverture de chaque seance de SPY, repartie sur e0..e4. Tous les modes
        # la prennent au meme instant.
        self.schedule.on(
            self.date_rules.every_day(self.symbols["SPY"]),
            self.time_rules.after_market_open(self.symbols["SPY"], 0),
            self._trace,
        )

        if self.mode not in ("spy", "6040", "ew6"):
            self.set_warm_up(250, Resolution.DAILY)

    def _trace(self):
        self.plot("shadow", f"e{self._closes % 5}", self.portfolio.total_portfolio_value)
        self._closes += 1
        self._values.append((self.time.year, float(self.portfolio.total_portfolio_value)))

    def _rebalance_reference(self):
        if self.mode == "spy":
            self.set_holdings([PortfolioTarget(self.symbols["SPY"], 1.0)])
        elif self.mode == "6040":
            self.set_holdings([
                PortfolioTarget(self.symbols["SPY"], 0.6),
                PortfolioTarget(self.symbols["BND"], 0.4),
            ])
        else:
            weight = 1.0 / len(self.tickers)
            self.set_holdings([
                PortfolioTarget(self.symbols[ticker], weight)
                for ticker in self.tickers
            ])

    def on_data(self, data: Slice):
        for ticker, sym in self.symbols.items():
            # Mode 6040 : BND est abonne mais hors de self.tickers (univers de
            # la strategie) ; les dictionnaires d'etat ne portent que les
            # tickers de l'univers. En mode strategy/noregime/ew6, abonnes =
            # universe et ce garde ne change rien.
            if ticker not in self.returns:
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
                    self.returns[ticker].append(r)
                    self.daily_rv[ticker].append(r ** 2)
                    self._seen[ticker] += 1
        self._settle_forecasts()
        self.day_count += 1

    def rebalance(self):
        if self.mode in ("spy", "6040", "ew6"):
            self._rebalance_reference()
            return
        if self.is_warming_up:
            return
        if not self.spy_sma_ind.IsReady:
            return

        # Regime filter (desactive en mode noregime)
        spy_price = float(self.securities[self.symbols["SPY"]].price)
        spy_sma_val = float(self.spy_sma_ind.Current.Value)
        if self._regime_filter:
            regime_mult = 1.0 if spy_price > spy_sma_val else 0.5
        else:
            regime_mult = 1.0

        weights = {}
        vols = {}
        for ticker in self.tickers:
            sym = self.symbols[ticker]
            if len(self.returns[ticker]) < self.train_window:
                continue
            if not self.sma50_ind[ticker].IsReady:
                continue

            garch_var = self._garch_forecast(ticker)
            har_var = self._har_forecast(ticker)
            if garch_var is not None and har_var is not None:
                self._pending.append((ticker, self._seen[ticker], garch_var, har_var))
            if self.mode == "garch":
                har_var = None

            var_forecast = None
            if garch_var is not None and har_var is not None:
                var_forecast = max(garch_var, har_var)
            elif garch_var is not None:
                var_forecast = garch_var
            elif har_var is not None:
                var_forecast = har_var

            if var_forecast is None or var_forecast <= 0:
                continue

            vol_ann = np.sqrt(var_forecast * 252)

            # Direction: price > SMA50
            price = float(self.securities[sym].price)
            direction = 1.0 if price > float(self.sma50_ind[ticker].Current.Value) else 0.0

            if self.mode == "flat":
                w = 0.25 * direction
            elif self.mode == "portfolio":
                if direction and vol_ann > 0.01:
                    vols[ticker] = vol_ann
                continue
            elif vol_ann > 0.01:
                w = (self.vol_target_ann / vol_ann) * direction * regime_mult
                w = min(w, 0.25)
            else:
                w = 0.0
            weights[ticker] = w
            if w > 0:
                self._n_weights += 1
                self._n_capped += w >= 0.25 - 1e-12

        if self.mode == "portfolio":
            weights = self._portfolio_weights(vols, self.vol_target_ann * regime_mult)

        total = sum(weights.values())
        self._gross.append(min(total, 1.0))
        if total > 1.0:
            weights = {t: w / total for t, w in weights.items()}

        for ticker in self.tickers:
            sym = self.symbols[ticker]
            w = weights.get(ticker, 0.0)
            if w > 0.001:
                self.set_holdings(sym, w)
            else:
                self.liquidate(sym)

    def _portfolio_weights(self, vols, target):
        """Poids en inverse de la volatilite, a l'echelle d'une volatilite de portefeuille.

        `vols` : volatilite annuelle prevue des titres retenus. Les correlations sont
        celles des rendements de la fenetre d'apprentissage. Exposition plafonnee a 1.
        """
        if not vols:
            return {}
        names = list(vols)
        v = np.array([vols[t] for t in names])
        inv = (1.0 / v) / np.sum(1.0 / v)
        if len(names) > 1:
            corr = np.corrcoef([list(self.returns[t])[-self.train_window:] for t in names])
        else:
            corr = np.ones((1, 1))
        risk = inv * v
        vol = float(np.sqrt(risk @ corr @ risk))
        scale = min(target / vol, 1.0) if vol > 0 else 0.0
        self._n_weights += len(names)
        self._n_capped += len(names) * (scale >= 1.0)
        return {t: float(w * scale) for t, w in zip(names, inv)}

    def _settle_forecasts(self):
        """Range (prevues, observee) des que les cinq rendements suivants sont connus."""
        still = []
        for ticker, seen, garch, har in self._pending:
            age = self._seen[ticker] - seen
            if age < 5:
                still.append((ticker, seen, garch, har))
                continue
            rv = list(self.daily_rv[ticker])
            end = len(rv) - (age - 5)
            self._calib.append((garch, har, float(np.mean(rv[end - 5:end]))))
        self._pending = still

    def on_end_of_algorithm(self):
        if self._calib:
            garch, har, obs = np.array(self._calib).T
            self.log(f"variance={self.variance} mode={self.mode} forecasts={len(obs)} "
                     f"garch/realised={garch.mean() / obs.mean():.3f} "
                     f"har/realised={har.mean() / obs.mean():.3f} "
                     f"har_above_garch={np.mean(har > garch):.4f} weights={self._n_weights} "
                     f"capped={self._n_capped} gross={np.mean(self._gross):.3f}")
        years = np.array([y for y, _ in self._values])
        ret = np.diff(np.log([v for _, v in self._values]))
        vol = {int(y): f"{100 * ret[years[1:] == y].std() * np.sqrt(252):.1f}"
               for y in np.unique(years)}
        self.log(f"annual_vol_pct_by_year={vol}")

    # ---- GARCH(1,1) ----
    def _garch_forecast(self, ticker):
        rets = np.array(self.returns[ticker])[-self.train_window:]
        if len(rets) < self.train_window:
            return None

        should_refit = (self.day_count - self.last_fit_day[ticker]) >= self.refit_freq

        # `corrected` rejoue la variance conditionnelle jour par jour sur la fenetre ;
        # `legacy` ne l'avancait que d'un pas par semaine entre deux estimations, en
        # comptant deux fois le dernier rendement (#21782, corrige dans Vol-GARCH-Target).
        if should_refit or self.cond_var[ticker] is None or self.variance == "corrected":
            if should_refit or self.cond_var[ticker] is None:
                params = self._fit_garch_vt(rets)
                if params is not None:
                    self.garch_params[ticker] = params
                    self.last_fit_day[ticker] = self.day_count
            omega, alpha, beta = self.garch_params[ticker]
            var_s = self._cond_var_series(rets, omega, alpha, beta)
            if var_s is None:
                return None
            self.cond_var[ticker] = float(var_s[-1])
        else:
            omega, alpha, beta = self.garch_params[ticker]
            self.cond_var[ticker] = omega + alpha * float(rets[-1]) ** 2 + beta * self.cond_var[ticker]

        omega, alpha, beta = self.garch_params[ticker]
        return omega + alpha * float(rets[-1]) ** 2 + beta * self.cond_var[ticker]

    def _fit_garch_vt(self, rets):
        sigma2 = float(np.var(rets))
        best_ll = -1e30
        best = None
        for alpha in np.arange(0.05, 0.25, 0.05):
            for beta in np.arange(0.75, 0.95, 0.05):
                if alpha + beta >= 0.999:
                    continue
                omega = sigma2 * (1.0 - alpha - beta)
                if omega <= 0:
                    continue
                ll = self._garch_ll(rets, omega, alpha, beta)
                if ll > best_ll:
                    best_ll = ll
                    best = (omega, alpha, beta)
        return best

    def _garch_ll(self, rets, omega, alpha, beta):
        n = len(rets)
        v = float(np.var(rets[:min(50, n)]))
        ll = 0.0
        for i in range(n):
            # Noter rets[i] avec la variance connue avant lui, puis mettre
            # la variance a jour (meme ordre que _cond_var_series, #34782).
            if v <= 1e-15:
                return -1e30
            ll += -0.5 * (np.log(2 * np.pi) + np.log(v) + rets[i] ** 2 / v)
            v = omega + alpha * rets[i] ** 2 + beta * v
        return ll

    def _cond_var_series(self, rets, omega, alpha, beta):
        n = len(rets)
        var = np.empty(n)
        var[0] = float(np.var(rets[:min(50, n)]))
        for i in range(1, n):
            var[i] = omega + alpha * rets[i - 1] ** 2 + beta * var[i - 1]
            if var[i] < 0:
                return None
        return var

    # ---- HAR(1,5,22) ----
    def _har_forecast(self, ticker):
        rv = np.array(self.daily_rv[ticker])[-self.train_window:]
        if len(rv) < self.train_window:
            return None

        # `legacy` lisait last_fit_day, que _garch_forecast vient de mettre au jour
        # courant : la regression n'etait jamais re-estimee.
        last = self.last_fit_day if self.variance == "legacy" else self.last_har_fit_day
        should_refit = (self.day_count - last[ticker]) >= self.refit_freq
        if should_refit or self.har_coefs[ticker] is None:
            fit = self._fit_har(rv)
            if fit is not None:
                self.har_coefs[ticker], self.har_smear[ticker] = fit
                self.last_har_fit_day[ticker] = self.day_count

        if self.har_coefs[ticker] is None:
            return None

        log_rv = np.log(np.maximum(rv, 1e-12))
        rv_d = log_rv[-1]
        rv_w = float(np.mean(log_rv[-5:])) if len(log_rv) >= 5 else rv_d
        rv_m = float(np.mean(log_rv[-22:])) if len(log_rv) >= 22 else rv_w

        b0, bd, bw, bm = self.har_coefs[ticker]
        # L'exponentielle d'un logarithme prevu sous-estime la moyenne ; le facteur de
        # lissage (moyenne des exponentielles des residus) la retablit.
        smear = 1.0 if self.variance == "legacy" else self.har_smear[ticker]
        return np.exp(b0 + bd * rv_d + bw * rv_w + bm * rv_m) * smear

    def _fit_har(self, rv):
        log_rv = np.log(np.maximum(rv, 1e-12))
        n = len(log_rv)
        if n < 50:
            return None
        y = []
        X = []
        for i in range(22, n - 1):
            y.append(log_rv[i + 1])
            rv_d = log_rv[i]
            rv_w = float(np.mean(log_rv[max(0, i - 4):i + 1]))
            rv_m = float(np.mean(log_rv[max(0, i - 21):i + 1]))
            X.append([1.0, rv_d, rv_w, rv_m])
        if len(y) < 30:
            return None
        try:
            X, y = np.array(X), np.array(y)
            coefs, _, _, _ = np.linalg.lstsq(X, y, rcond=None)
            return tuple(coefs), float(np.mean(np.exp(y - X @ coefs)))
        except Exception:
            return None
