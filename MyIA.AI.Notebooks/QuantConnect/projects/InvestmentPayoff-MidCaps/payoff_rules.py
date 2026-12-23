"""Règles de l'hypothèse « investissement qui paie » (#32799), sans dépendance à LEAN.

Le module ne lit que des comptes annuels déjà extraits : il se teste hors de QuantConnect
(`tests/test_payoff_rules.py`) et l'algorithme (`main.py`) se contente de l'alimenter.

Conventions de signe Morningstar :

- `capex` (investissements bruts) est négatif dans le tableau de flux ; on en prend la valeur
  absolue ;
- `dwc` (variation du besoin en fonds de roulement) est la ligne du tableau de flux : négative
  quand le besoin augmente et consomme de la trésorerie. Le flux opérationnel l'inclut déjà, donc
  `flux_hors_bfr = ocf - dwc`.
"""

from __future__ import annotations

import math
from dataclasses import dataclass
from datetime import datetime
from typing import Iterable, Optional, Sequence

PAYOFF_YEARS = 4          # A0 (le plus récent) à A3
MAX_GAP_DAYS = 500        # au-delà, un exercice manque : l'historique repart de zéro
PUBLICATION_LAG_DAYS = 90  # un exercice n'est utilisé que 90 jours après sa clôture


def _finite(x: Optional[float]) -> bool:
    return x is not None and isinstance(x, (int, float)) and math.isfinite(x)


def _or_zero(x: Optional[float]) -> float:
    return float(x) if _finite(x) else 0.0


@dataclass(frozen=True)
class AnnualRecord:
    """Un exercice clos. Les champs facultatifs non renseignés valent zéro."""

    period_end: datetime
    revenue: float
    ocf: float
    ic: float
    dwc: float = 0.0
    capex: float = 0.0
    debt: float = 0.0

    @classmethod
    def build(cls, period_end, revenue, ocf, ic, dwc=None, capex=None, debt=None) -> Optional["AnnualRecord"]:
        """Rend None si les ventes, le flux opérationnel ou le capital investi manquent, ou si le
        capital investi n'est pas strictement positif."""
        if not (_finite(revenue) and _finite(ocf) and _finite(ic)) or ic <= 0:
            return None
        return cls(period_end, float(revenue), float(ocf), float(ic),
                   _or_zero(dwc), _or_zero(capex), _or_zero(debt))

    @property
    def flow_yield(self) -> float:
        """Rendement du flux : flux opérationnel hors variation du BFR / capital investi."""
        return (self.ocf - self.dwc) / self.ic

    @property
    def intensity(self) -> float:
        """Intensité d'investissement : investissements bruts / capital investi."""
        return abs(self.capex) / self.ic

    @property
    def leverage(self) -> float:
        """Levier : dette totale / capital investi."""
        return self.debt / self.ic

    @property
    def fcf_yield(self) -> float:
        """Flux libre (flux opérationnel moins investissements) / capital investi."""
        return (self.ocf - abs(self.capex)) / self.ic


class AnnualHistory:
    """Les derniers exercices d'un titre, du plus ancien au plus récent."""

    def __init__(self) -> None:
        self.records: list[AnnualRecord] = []

    def add(self, record: Optional[AnnualRecord]) -> None:
        """Ajoute un exercice plus récent que le dernier connu. Un exercice manquant (écart de
        plus de MAX_GAP_DAYS) ou un exercice inutilisable remet l'historique à zéro."""
        if record is None:
            self.records = []
            return
        if self.records:
            last = self.records[-1].period_end
            if record.period_end <= last:
                return
            if (record.period_end - last).days > MAX_GAP_DAYS:
                self.records = []
        self.records.append(record)
        self.records = self.records[-PAYOFF_YEARS:]

    def usable(self, now: datetime) -> Optional[list[AnnualRecord]]:
        """Les quatre derniers exercices publiés depuis au moins PUBLICATION_LAG_DAYS, du plus
        récent (A0) au plus ancien (A3), ou None s'il en manque."""
        published = [r for r in self.records if (now - r.period_end).days >= PUBLICATION_LAG_DAYS]
        if len(published) < PAYOFF_YEARS:
            return None
        if (now - published[-1].period_end).days > MAX_GAP_DAYS + PUBLICATION_LAG_DAYS:
            return None
        return list(reversed(published[-PAYOFF_YEARS:]))


def investment_phase(years: Sequence[AnnualRecord]) -> float:
    """Moyenne de l'intensité d'investissement sur A3 et A2."""
    return (years[3].intensity + years[2].intensity) / 2.0


def median(values: Iterable[float]) -> float:
    xs = sorted(values)
    if not xs:
        return math.nan
    mid = len(xs) // 2
    return xs[mid] if len(xs) % 2 else (xs[mid - 1] + xs[mid]) / 2.0


def is_payoff(years: Sequence[AnnualRecord]) -> bool:
    """Ventes et rendement du flux en hausse deux ans de suite, sans hausse du levier."""
    a0, a1, a2 = years[0], years[1], years[2]
    sales_up = a0.revenue > a1.revenue > a2.revenue
    flow_up = a0.flow_yield > a1.flow_yield > a2.flow_yield
    no_more_debt = a0.leverage <= a2.leverage
    return sales_up and flow_up and no_more_debt


def is_payoff_wide(years: Sequence[AnnualRecord]) -> bool:
    """Bras élargi de la suite 4 (#32901) : ventes et rendement du flux plus hauts en A0 qu'en A2,
    sans exiger la hausse de A1 ; levier inchangé. Tout titre `is_payoff` l'est aussi."""
    a0, a2 = years[0], years[2]
    return (a0.revenue > a2.revenue
            and a0.flow_yield > a2.flow_yield
            and a0.leverage <= a2.leverage)


def is_capex_cut(years: Sequence[AnnualRecord]) -> bool:
    """Contrôle négatif : le flux libre monte seulement parce que l'investissement baisse."""
    a0, a2 = years[0], years[2]
    return (a0.fcf_yield > a2.fcf_yield
            and a0.intensity < a2.intensity
            and a0.flow_yield <= a2.flow_yield)


ARMS = ("peers", "signal", "heavy", "control", "wide")
# Jumeaux factoriels de la suite 3 (#32901) : `n` pairs classés par un score calculé dans
# `main.py`, `n` étant l'effectif du bras `signal` à la même date. Ils ne passent pas par
# `classify`.
TWIN_ARMS = ("value", "momentum", "quality")
# Bras de la suite 5 (#33344) : deux poches de même poids, le `signal` et le jumeau `momentum`
# de même effectif. Il ne passe pas par `classify`, ses poids viennent de `sleeve_weights`.
COMBO_ARM = "combo"
MOMENTUM_SKIP = 21        # le dernier mois est exclu du momentum
MOMENTUM_LOOKBACK = 252   # douze mois de séances


def classify(years: Sequence[AnnualRecord], phase_median: float) -> set[str]:
    """Les bras auxquels appartient un titre des pairs, pour une médiane d'investissement donnée."""
    arms = {"peers"}
    heavy_investor = math.isfinite(phase_median) and investment_phase(years) > phase_median
    if heavy_investor and is_payoff(years):
        arms.add("signal")
    elif heavy_investor:
        arms.add("heavy")
    if heavy_investor and is_payoff_wide(years):
        arms.add("wide")
    if is_capex_cut(years):
        arms.add("control")
    return arms


def select_arm(candidates: dict, arm: str) -> list:
    """Titres d'un bras. `candidates` associe une clé (le symbole) à ses exercices A0..A3 ; la
    médiane de la phase d'investissement se calcule sur ces mêmes candidats, à la même date."""
    if arm not in ARMS:
        raise ValueError(f"bras inconnu : {arm}")
    phase_median = median(investment_phase(y) for y in candidates.values())
    return sorted((k for k, y in candidates.items() if arm in classify(y, phase_median)), key=str)


def momentum_12_1(closes: Sequence[float]) -> Optional[float]:
    """Rendement de prix sur douze mois hors le dernier mois. `closes` va du plus ancien au plus
    récent, la dernière clôture étant la séance qui précède le rééquilibrage : on divise la
    clôture de MOMENTUM_SKIP séances avant par celle de MOMENTUM_LOOKBACK séances avant. Rend None
    si l'historique est trop court ou si une des deux clôtures n'est pas un prix positif."""
    if len(closes) < MOMENTUM_LOOKBACK:
        return None
    recent, old = closes[-MOMENTUM_SKIP], closes[-MOMENTUM_LOOKBACK]
    if not (_finite(recent) and _finite(old)) or old <= 0 or recent <= 0:
        return None
    return recent / old - 1.0


def top_n(scores: dict, n: int, positive_only: bool = False) -> list:
    """Les `n` clés au plus fort score, triées par score décroissant puis par clé. Un score absent
    ou non fini n'est pas classé ; avec `positive_only`, un score négatif ou nul non plus. Rend
    moins de `n` clés s'il y a moins de scores classables."""
    if n <= 0:
        return []
    ranked = [(k, float(v)) for k, v in scores.items()
              if _finite(v) and (not positive_only or v > 0)]
    ranked.sort(key=lambda kv: (-kv[1], str(kv[0])))
    return [k for k, _ in ranked[:n]]


def overlap(reference: Iterable, other: Iterable) -> Optional[float]:
    """Part des titres de `reference` (le signal) qui figurent aussi dans `other` (un jumeau) ;
    None si `reference` est vide."""
    ref = set(reference)
    if not ref:
        return None
    return len(ref & set(other)) / len(ref)


def sleeve_weights(sleeves: Sequence[Iterable], invested: float = 0.99) -> dict:
    """Bras `combo` de la suite 5 (#33344) : chaque poche non vide reçoit la même part de
    `invested`, répartie à poids égaux entre ses titres ; un titre présent dans plusieurs poches
    cumule ses poids. Une poche vide laisse sa part aux autres. Rend un dictionnaire vide si
    toutes les poches sont vides."""
    filled = [list(dict.fromkeys(sleeve)) for sleeve in sleeves]
    filled = [sleeve for sleeve in filled if sleeve]
    if not filled:
        return {}
    share = invested / len(filled)
    weights: dict = {}
    for sleeve in filled:
        for key in sleeve:
            weights[key] = weights.get(key, 0.0) + share / len(sleeve)
    return weights
