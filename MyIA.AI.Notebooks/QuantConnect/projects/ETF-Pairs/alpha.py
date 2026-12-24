# region imports
from AlgorithmImports import *
import numpy as np
from datetime import timedelta, datetime
#endregion

class FilteredPairsAlphaModel(PearsonCorrelationPairsTradingAlphaModel):
    """Alpha des paires cointegrees.

    LEAN appelle `update` a chaque tranche : c'est cette methode qui doit
    porter la regle annoncee -- negocier les paires retenues par
    `RebalancePairs` (cointregation p < 0,05 et demi-vie < 30 jours). Sans
    cette redefinition, la methode de la classe mere
    (`PearsonCorrelationPairsTradingAlphaModel.update`) s'execute : elle
    negocie la paire la plus correlee de l'univers, sans test de
    cointegration ni de demi-vie, et `generate_insights` n'est jamais appele.

    Les paires viennent de l'algorithme (choix du lundi), pas de la classe
    mere : la selection de la classe mere est neutralisee.
    """

    def __init__(self, lookback=20, resolution=Resolution.Hour, threshold=1.5, pairs=[], cooldown_days=2):
        super().__init__(lookback, resolution, threshold)
        self.lookback = lookback
        self.resolution = resolution
        self.threshold = threshold
        self.pairs = pairs
        self.cooldown = timedelta(days=cooldown_days)
        self.spread_stats = {pair: {"beta": 1.0, "mean": 0, "std": 1} for pair in pairs}
        self.last_signal_time = {pair: datetime.min for pair in pairs}
        self.pair_halflifes = {}

    def update(self, algorithm, data):
        """Methode appelee par LEAN a chaque tranche : la regle annoncee."""
        if not self.pairs:
            return []
        return self.generate_insights(algorithm, data)

    def on_securities_changed(self, algorithm, changes):
        """Les paires sont choisies par l'algorithme (RebalancePairs, le lundi).

        La classe mere selectionnait ici la paire la plus correlee de
        l'univers ; ce calcul est sans effet sur les paires reellement
        negociees, il est neutralise.
        """
        pass

    def update_pairs(self, new_pairs, pair_halflifes=None):
        self.pairs = new_pairs
        if pair_halflifes is not None:
            self.pair_halflifes = pair_halflifes
        removed_pairs = set(self.spread_stats.keys()) - set(new_pairs)
        for rp in removed_pairs:
            self.spread_stats.pop(rp, None)
            self.last_signal_time.pop(rp, None)
            self.pair_halflifes.pop(rp, None)
        for p in new_pairs:
            if p not in self.spread_stats:
                self.spread_stats[p] = {"beta": 1.0, "mean": 0, "std": 1}
            if p not in self.last_signal_time:
                self.last_signal_time[p] = datetime.min

    def generate_insights(self, algorithm, data):
        insights = []
        log_messages = []
        for etf1, etf2 in self.pairs:
            # Jour de dividende : la tranche porte le dividende mais pas la
            # barre. `symbol in data` est vrai alors, `data[symbol].Close`
            # vaut None et la lecture arrete l'algorithne (#34139) : on
            # exige la barre.
            if not data.bars.contains_key(etf1) or not data.bars.contains_key(etf2):
                log_messages.append(f"Data not available for pair {etf1}-{etf2}.")
                continue
            if (algorithm.Time - self.last_signal_time[(etf1, etf2)]) < self.cooldown:
                continue
            price1 = float(data.bars[etf1].close)
            price2 = float(data.bars[etf2].close)
            if price2 == 0:
                continue
            stats = self.spread_stats[(etf1, etf2)]
            new_beta = 0.9 * stats["beta"] + 0.1 * (price1 / price2)
            stats["beta"] = new_beta
            spread = price1 - stats["beta"] * price2
            old_mean = stats["mean"]
            old_std = stats["std"]
            new_mean = 0.9 * old_mean + 0.1 * spread
            stats["mean"] = new_mean
            new_std = 0.9 * old_std + 0.1 * abs(spread - new_mean)
            stats["std"] = max(new_std, 1e-5)
            z_score = (spread - new_mean) / stats["std"]
            half_life = self.pair_halflifes.get((etf1, etf2), 5)
            insight_duration = timedelta(days=min(2 * half_life, 30))
            if z_score > self.threshold:
                insights.append(Insight.price(etf1, insight_duration, InsightDirection.Down))
                insights.append(Insight.price(etf2, insight_duration, InsightDirection.Up))
                log_messages.append(f"[{algorithm.Time}] SHORT {etf1} / LONG {etf2}, Z-score: {z_score:.2f}, Duration: {insight_duration.days}d")
                self.last_signal_time[(etf1, etf2)] = algorithm.Time
            elif z_score < -self.threshold:
                insights.append(Insight.price(etf1, insight_duration, InsightDirection.Up))
                insights.append(Insight.price(etf2, insight_duration, InsightDirection.Down))
                log_messages.append(f"[{algorithm.Time}] LONG {etf1} / SHORT {etf2}, Z-score: {z_score:.2f}, Duration: {insight_duration.days}d")
                self.last_signal_time[(etf1, etf2)] = algorithm.Time
        if log_messages:
            max_logs = 5
            algorithm.Log("\n".join(log_messages[:max_logs]))
            if len(log_messages) > max_logs:
                algorithm.Log(f"{len(log_messages) - max_logs} additional logs suppressed.")
        return insights
