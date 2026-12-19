# region imports
from AlgorithmImports import *
from payoff_rules import AnnualHistory, AnnualRecord, select_arm
# endregion
# Investissement qui paie : actions industrielles américaines moyennes (#32799).
# Protocole pré-inscrit dans l'issue avant tout calcul : quatre bras (pairs, signal, lourd,
# contrôle), deux fenêtres chronologiques, verdict fixé d'avance. Voir README.md.

REBALANCE_MONTHS = (1, 4, 7, 10)
MIN_CAP, MAX_CAP = 0.5e9, 10e9
MIN_PRICE, MIN_DOLLAR_VOLUME = 5.0, 1e6
WARM_UP = timedelta(days=4 * 365 + 120)


class InvestmentPayoffAlgorithm(QCAlgorithm):

    def initialize(self):
        # Paramètres : `arm` parmi peers / signal / heavy / control, `start` et `end` (AAAA-MM-JJ).
        self._arm = self.get_parameter('arm', 'signal')
        start = self.get_parameter('start', '2019-01-01')
        end = self.get_parameter('end', '2026-09-18')
        self.set_start_date(datetime.strptime(start, '%Y-%m-%d'))
        self.set_end_date(datetime.strptime(end, '%Y-%m-%d'))
        self.set_cash(1_000_000)
        self._spy = self.add_equity('SPY', Resolution.DAILY).symbol
        self.set_benchmark(self._spy)

        self._histories = {}      # symbole -> AnnualHistory
        self._last_period = {}    # symbole -> date de clôture du dernier exercice lu
        self._selected = []
        self._pending = False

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
        for f in industrials:
            if not (MIN_CAP <= f.market_cap <= MAX_CAP and f.price > MIN_PRICE
                    and f.dollar_volume > MIN_DOLLAR_VOLUME):
                continue
            history = self._histories.get(f.symbol)
            years = history.usable(self.time) if history else None
            if years:
                candidates[f.symbol] = years

        self._selected = select_arm(candidates, self._arm)
        self._pending = True
        self.plot('Selection', 'Pairs', len(candidates))
        self.plot('Selection', 'Bras', len(self._selected))
        self.log(f"{self.time:%Y-%m-%d} pairs={len(candidates)} {self._arm}={len(self._selected)}")
        return self._selected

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
        weight = 0.99 / len(tradable)
        self.set_holdings([PortfolioTarget(s, weight) for s in tradable])
