# region imports
from AlgorithmImports import *
from payoff_rules import (AnnualHistory, AnnualRecord, COMBO_ARM, MOMENTUM_LOOKBACK, TWIN_ARMS,
                          momentum_12_1, overlap, select_arm, sleeve_weights, top_n)
# endregion
# Investissement qui paie : actions industrielles américaines moyennes (#32799).
# Protocole pré-inscrit dans l'issue avant tout calcul : quatre bras (pairs, signal, lourd,
# contrôle), deux fenêtres chronologiques, verdict fixé d'avance. Voir README.md.
# Suites pré-inscrites dans #32897 : stress de coûts (`fee_mult`, `slip`) et concentration
# (`exclude`, contributions par titre). Leurs valeurs par défaut laissent l'algorithme inchangé.
# Suites pré-inscrites dans #32901 : jumeaux factoriels de même taille que le signal (`value`,
# `momentum`, `quality`) et bras élargi (`wide`).
# Suite pré-inscrite dans #33344 : bras `combo`, deux poches de même poids (signal et momentum).

REBALANCE_MONTHS = (1, 4, 7, 10)
MIN_CAP, MAX_CAP = 0.5e9, 10e9
MIN_PRICE, MIN_DOLLAR_VOLUME = 5.0, 1e6
WARM_UP = timedelta(days=4 * 365 + 120)
TOP_CONTRIBUTORS = 5


class ScaledFeeModel(FeeModel):
    """Les frais du modèle d'origine, multipliés par un facteur."""

    def __init__(self, base, factor):
        super().__init__()
        self._base = base
        self._factor = factor

    def get_order_fee(self, parameters):
        fee = self._base.get_order_fee(parameters)
        return OrderFee(CashAmount(float(fee.value.amount) * self._factor, fee.value.currency))


class CostStressInitializer(BrokerageModelSecurityInitializer):
    """L'initialisation par défaut, puis des frais multipliés et un glissement constant."""

    def __init__(self, brokerage_model, fee_mult, slip):
        super().__init__(brokerage_model, SecuritySeeder.NULL)
        self._fee_mult = fee_mult
        self._slip = slip

    def initialize(self, security):
        super().initialize(security)
        if self._fee_mult != 1.0:
            security.set_fee_model(ScaledFeeModel(security.fee_model, self._fee_mult))
        if self._slip > 0:
            security.set_slippage_model(ConstantSlippageModel(self._slip))


class InvestmentPayoffAlgorithm(QCAlgorithm):

    def initialize(self):
        # Paramètres : `arm` parmi peers / signal / heavy / control / wide / value / momentum /
        # quality / combo, `start` et `end` (AAAA-MM-JJ).
        self._arm = self.get_parameter('arm', 'signal')
        start = self.get_parameter('start', '2019-01-01')
        end = self.get_parameter('end', '2026-09-18')
        self.set_start_date(datetime.strptime(start, '%Y-%m-%d'))
        self.set_end_date(datetime.strptime(end, '%Y-%m-%d'))
        self.set_cash(1_000_000)
        # Suites de #32897 : `fee_mult` multiplie les frais, `slip` est un glissement par ordre
        # (fraction du prix), `exclude` liste des SID retirés du bras après la classification.
        fee_mult = float(self.get_parameter('fee_mult', '1'))
        slip = float(self.get_parameter('slip', '0'))
        if fee_mult != 1.0 or slip > 0:
            self.set_security_initializer(CostStressInitializer(self.brokerage_model, fee_mult, slip))
        self._exclude = {s.strip() for s in self.get_parameter('exclude', '').split(',') if s.strip()}
        self._flows = {}          # symbole -> somme des flux d'exécution, frais compris
        self._spy = self.add_equity('SPY', Resolution.DAILY).symbol
        self.set_benchmark(self._spy)

        self._histories = {}      # symbole -> AnnualHistory
        self._last_period = {}    # symbole -> date de clôture du dernier exercice lu
        self._selected = []
        self._pending = False
        self._counts = []         # effectif du bras à chaque rééquilibrage
        self._overlaps = []       # jumeaux : part du signal présente dans le jumeau
        self._sleeves = []        # combo : poches signal et momentum du dernier rééquilibrage

        self.universe_settings.resolution = Resolution.DAILY
        self.universe_settings.schedule.on(self.date_rules.month_start(self._spy))
        self.add_universe(self._select)
        # Ordres au deuxième jour de bourse : un titre entré au premier jour n'a pas encore de
        # cours quotidien (prix nul), il serait sauté.
        self.schedule.on(self.date_rules.month_start(self._spy, 1),
                         self.time_rules.after_market_open(self._spy, 30),
                         self._rebalance)
        self.set_warm_up(WARM_UP)

    def _update_history(self, f):
        fs = f.financial_statements
        period_end = fs.period_ending_date.twelve_months
        if period_end is None or period_end.year < 1990:
            return
        if self._last_period.get(f.symbol) == period_end:
            return
        self._last_period[f.symbol] = period_end
        record = AnnualRecord.build(
            period_end,
            revenue=fs.income_statement.total_revenue.twelve_months,
            ocf=fs.cash_flow_statement.operating_cash_flow.twelve_months,
            ic=fs.balance_sheet.invested_capital.twelve_months,
            dwc=fs.cash_flow_statement.change_in_working_capital.twelve_months,
            capex=fs.cash_flow_statement.capital_expenditure.twelve_months,
            debt=fs.balance_sheet.total_debt.twelve_months,
        )
        self._histories.setdefault(f.symbol, AnnualHistory()).add(record)

    def _select(self, fundamentals):
        industrials = [
            f for f in fundamentals
            if f.has_fundamental_data
            and f.asset_classification.morningstar_sector_code == MorningstarSectorCode.INDUSTRIALS
        ]
        for f in industrials:
            self._update_history(f)
        if self.is_warming_up or self.time.month not in REBALANCE_MONTHS:
            return Universe.UNCHANGED

        candidates = {}
        fcf_yields = {}
        for f in industrials:
            if not (MIN_CAP <= f.market_cap <= MAX_CAP and f.price > MIN_PRICE
                    and f.dollar_volume > MIN_DOLLAR_VOLUME):
                continue
            history = self._histories.get(f.symbol)
            years = history.usable(self.time) if history else None
            if years:
                candidates[f.symbol] = years
                fcf_yields[f.symbol] = f.valuation_ratios.fcf_yield

        if self._arm == COMBO_ARM:
            arm = self._select_combo(candidates)
        elif self._arm in TWIN_ARMS:
            arm = self._select_twin(candidates, fcf_yields)
        else:
            arm = select_arm(candidates, self._arm)
        self._selected = [s for s in arm if str(s.id) not in self._exclude]
        self._pending = True
        self._counts.append(len(self._selected))
        self.plot('Selection', 'Pairs', len(candidates))
        self.plot('Selection', 'Bras', len(self._selected))
        self.log(f"{self.time:%Y-%m-%d} pairs={len(candidates)} {self._arm}={len(self._selected)}")
        return self._selected

    def _select_twin(self, candidates, fcf_yields):
        """Jumeau factoriel de la suite 3 : les `n` pairs au plus fort score, `n` étant l'effectif
        du bras `signal` à la même date (avant `exclude`, qui ne vise pas les jumeaux)."""
        signal = select_arm(candidates, 'signal')
        n = len(signal)
        if n == 0:
            return []
        if self._arm == 'value':
            twin = top_n(fcf_yields, n, positive_only=True)
        elif self._arm == 'quality':
            twin = top_n({s: years[0].flow_yield for s, years in candidates.items()}, n)
        else:
            twin = top_n(self._momentum_scores(list(candidates)), n)
        share = overlap(signal, twin)
        if share is not None:
            self._overlaps.append(share)
        return sorted(twin, key=str)

    def _select_combo(self, candidates):
        """Bras `combo` de la suite 5 : la poche du signal et celle du jumeau `momentum`, de même
        effectif `n`. Le portefeuille est leur réunion ; les poids viennent de `sleeve_weights`."""
        signal = select_arm(candidates, 'signal')
        if not signal:
            self._sleeves = []
            return []
        momentum = top_n(self._momentum_scores(list(candidates)), len(signal))
        share = overlap(signal, momentum)
        if share is not None:
            self._overlaps.append(share)
        self._sleeves = [signal, momentum]
        return sorted(set(signal) | set(momentum), key=str)

    def _momentum_scores(self, symbols):
        """Momentum 12-1 de chaque pair, sur les clôtures quotidiennes qui précèdent la sélection."""
        if not symbols:
            return {}
        history = self.history(symbols, MOMENTUM_LOOKBACK + 5, Resolution.DAILY)
        if history.empty or 'close' not in history.columns:
            return {}
        closes = history['close'].unstack(level=0)
        scores = {}
        for symbol in symbols:
            if symbol not in closes.columns:
                continue
            scores[symbol] = momentum_12_1(closes[symbol].dropna().tolist())
        return scores

    def _rebalance(self):
        if self.is_warming_up or not self._pending:
            return
        self._pending = False
        chosen = set(self._selected)
        for holding in self.portfolio.values():
            if holding.invested and holding.symbol not in chosen:
                self.liquidate(holding.symbol)
        tradable = [s for s in self._selected
                    if self.securities.contains_key(s) and self.securities[s].price > 0]
        if not tradable:
            return
        if self._arm == COMBO_ARM:
            # Une poche se réduit à ses titres cotés ; une poche vide laisse sa part à l'autre.
            ok = set(tradable)
            weights = sleeve_weights([[s for s in sleeve if s in ok] for sleeve in self._sleeves])
            self.set_holdings([PortfolioTarget(s, w) for s, w in weights.items()])
            return
        weight = 0.99 / len(tradable)
        self.set_holdings([PortfolioTarget(s, weight) for s in tradable])

    def on_order_event(self, order_event):
        if order_event.status not in (OrderStatus.FILLED, OrderStatus.PARTIALLY_FILLED):
            return
        flow = -float(order_event.fill_quantity) * float(order_event.fill_price)
        flow -= float(order_event.order_fee.value.amount)
        self._flows[order_event.symbol] = self._flows.get(order_event.symbol, 0.0) + flow

    def _final_value(self, symbol):
        if not self.portfolio.contains_key(symbol):
            return 0.0
        holding = self.portfolio[symbol]
        return float(holding.quantity) * float(holding.price)

    def on_end_of_algorithm(self):
        # Contribution d'un titre : flux de ses exécutions, plus la valeur de la position finale.
        contributions = {symbol: flow + self._final_value(symbol)
                         for symbol, flow in self._flows.items()}
        total = sum(contributions.values())
        ranked = sorted(contributions.items(), key=lambda kv: kv[1], reverse=True)
        top = ranked[:TOP_CONTRIBUTORS]
        for rank, (symbol, value) in enumerate(top, start=1):
            self.set_runtime_statistic(f'Top{rank}', f'{symbol.value}|{symbol.id}|{value:.0f}')
        self.set_runtime_statistic('Titres', str(len(contributions)))
        self.set_runtime_statistic('Contribution totale', f'{total:.0f}')
        if total:
            self.set_runtime_statistic('Part du top', f'{sum(v for _, v in top) / total:.3f}')
        # Effectif par rééquilibrage (suite 4a) et recouvrement avec le signal (suites 3 et 5).
        if self._counts:
            self.set_runtime_statistic(
                'Effectif', f'{sum(self._counts) / len(self._counts):.1f} '
                            f'({min(self._counts)}-{max(self._counts)})')
        if self._overlaps:
            self.set_runtime_statistic(
                'Recouvrement', f'{sum(self._overlaps) / len(self._overlaps):.3f}')
        self.log('Contributeurs : ' + ' ; '.join(f'{s.value}|{s.id}|{v:.0f}' for s, v in top))
