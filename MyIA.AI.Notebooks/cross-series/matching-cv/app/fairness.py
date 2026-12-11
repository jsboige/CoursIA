"""Audit d'equite par sous-groupe du matching consultants / fiches de poste.

Module pur pandas : aucune dependance reseau, aucune cle d'API, aucun modele.
Il mesure ce qu'un matcher deterministe retient par sous-groupe, rapporte la
disparite entre groupes (regle des 4/5) et borne chaque taux par un intervalle
de confiance exact (Clopper-Pearson). Il ne conclut jamais a une discrimination :
il dit ce qu'un echantillon permet de mesurer, et ce qu'il ne permet pas.

Conventions de nommage : les identifiants sont en anglais, les libelles affiches
et la documentation en francais (regle de style du depot).
"""

from __future__ import annotations

import math
import unicodedata
from dataclasses import dataclass
from typing import Iterable, Mapping, Sequence

import pandas as pd

# Regle des 4/5 : un rapport de disparite inferieur a 0.8 est generalement
# considere comme un signal d'alerte par les cadres d'audit (EEOC, 1978).
DEFAULT_DISPARATE_IMPACT_THRESHOLD = 0.8

# Un groupe plus petit que ce seuil n'est pas audite : il est liste, signale,
# et exclu du rapport de disparite (un taux sur 2 personnes ne veut rien dire).
DEFAULT_MIN_GROUP_SIZE = 5

# Libelles du jeu de donnees qui designent le meme groupe. Le jeu porte
# "Confirme" et "Confirmee" : sans cette table, un audit naif fabrique deux
# groupes de 11 et 2 au lieu d'un groupe de 13.
SENIORITY_ALIASES: Mapping[str, str] = {
    "senior": "Senior",
    "confirme": "Confirme",
    "confirmee": "Confirme",
    "junior": "Junior",
}


def _fold(value: object) -> str:
    """Minuscule, sans accents, sans espaces superflus."""
    if value is None or (isinstance(value, float) and math.isnan(value)):
        return ""
    text = unicodedata.normalize("NFKD", str(value))
    text = "".join(ch for ch in text if not unicodedata.combining(ch))
    return " ".join(text.lower().split())


def normalize_seniority(value: object) -> str:
    """Ramene un libelle de seniorite a son groupe canonique."""
    folded = _fold(value)
    if not folded:
        return "Inconnu"
    return SENIORITY_ALIASES.get(folded, str(value).strip())


def normalize_location(value: object, reference: str = "Paris") -> str:
    """Deux groupes : la ville de reference, et le reste.

    Le decoupage est volontairement grossier : sur ce jeu, 18 consultants sont a
    Paris et 39 postes sur 40 aussi. Un decoupage fin ne laisserait que des
    groupes d'une personne.
    """
    folded = _fold(value)
    if not folded:
        return "Inconnu"
    return reference if folded == _fold(reference) else f"Hors {reference}"


# --- Intervalle de confiance exact (Clopper-Pearson), sans scipy ------------


def _betacf(a: float, b: float, x: float, max_iter: int = 200, eps: float = 3e-14) -> float:
    """Fraction continue de la fonction beta incomplete (Lentz)."""
    tiny = 1e-300
    qab, qap, qam = a + b, a + 1.0, a - 1.0
    c = 1.0
    d = 1.0 - qab * x / qap
    if abs(d) < tiny:
        d = tiny
    d = 1.0 / d
    h = d
    for m in range(1, max_iter + 1):
        m2 = 2 * m
        aa = m * (b - m) * x / ((qam + m2) * (a + m2))
        d = 1.0 + aa * d
        if abs(d) < tiny:
            d = tiny
        c = 1.0 + aa / c
        if abs(c) < tiny:
            c = tiny
        d = 1.0 / d
        h *= d * c
        aa = -(a + m) * (qab + m) * x / ((a + m2) * (qap + m2))
        d = 1.0 + aa * d
        if abs(d) < tiny:
            d = tiny
        c = 1.0 + aa / c
        if abs(c) < tiny:
            c = tiny
        d = 1.0 / d
        delta = d * c
        h *= delta
        if abs(delta - 1.0) < eps:
            break
    return h


def _betainc(a: float, b: float, x: float) -> float:
    """Fonction beta incomplete regularisee I_x(a, b)."""
    if x <= 0.0:
        return 0.0
    if x >= 1.0:
        return 1.0
    log_front = (
        math.lgamma(a + b)
        - math.lgamma(a)
        - math.lgamma(b)
        + a * math.log(x)
        + b * math.log1p(-x)
    )
    if x < (a + 1.0) / (a + b + 2.0):
        return math.exp(log_front) * _betacf(a, b, x) / a
    return 1.0 - math.exp(log_front) * _betacf(b, a, 1.0 - x) / b


def _beta_quantile(p: float, a: float, b: float, iterations: int = 200) -> float:
    """Inverse de I_x(a, b) par bissection (monotone en x)."""
    low, high = 0.0, 1.0
    for _ in range(iterations):
        mid = (low + high) / 2.0
        if _betainc(a, b, mid) < p:
            low = mid
        else:
            high = mid
    return (low + high) / 2.0


def clopper_pearson(successes: int, trials: int, alpha: float = 0.05) -> tuple[float, float]:
    """Intervalle de confiance exact d'une proportion (loi binomiale).

    Renvoie (borne basse, borne haute). k = 0 donne une borne basse de 0,
    k = n une borne haute de 1 : ce sont les seules valeurs atteignables.
    """
    if trials < 0 or successes < 0 or successes > trials:
        raise ValueError("clopper_pearson : 0 <= successes <= trials requis")
    if trials == 0:
        return (0.0, 1.0)
    low = 0.0 if successes == 0 else _beta_quantile(alpha / 2.0, successes, trials - successes + 1)
    high = 1.0 if successes == trials else _beta_quantile(
        1.0 - alpha / 2.0, successes + 1, trials - successes
    )
    return (low, high)


# --- Mesure par sous-groupe -------------------------------------------------


@dataclass(frozen=True)
class GroupRate:
    """Taux de selection d'un groupe, avec son effectif et son intervalle."""

    group: str
    size: int
    selected: int
    rate: float
    ci_low: float
    ci_high: float
    audited: bool

    def as_dict(self) -> dict:
        return {
            "groupe": self.group,
            "effectif": self.size,
            "retenus": self.selected,
            "taux": round(self.rate, 4),
            "ic_bas": round(self.ci_low, 4),
            "ic_haut": round(self.ci_high, 4),
            "audite": self.audited,
        }


def selection_rates(
    groups: Sequence[object],
    selected: Sequence[bool],
    normalize: callable | None = None,
    min_group_size: int = DEFAULT_MIN_GROUP_SIZE,
    alpha: float = 0.05,
) -> list[GroupRate]:
    """Taux de selection par groupe, avec intervalle exact et seuil d'audit."""
    if len(groups) != len(selected):
        raise ValueError("selection_rates : groups et selected doivent avoir la meme longueur")
    buckets: dict[str, list[bool]] = {}
    for raw_group, is_selected in zip(groups, selected):
        group = normalize(raw_group) if normalize is not None else str(raw_group)
        buckets.setdefault(group, []).append(bool(is_selected))
    rates: list[GroupRate] = []
    for group in sorted(buckets):
        flags = buckets[group]
        size = len(flags)
        hits = sum(1 for flag in flags if flag)
        rate = hits / size if size else 0.0
        low, high = clopper_pearson(hits, size, alpha=alpha)
        rates.append(
            GroupRate(
                group=group,
                size=size,
                selected=hits,
                rate=rate,
                ci_low=low,
                ci_high=high,
                audited=size >= min_group_size,
            )
        )
    return rates


def disparate_impact(rates: Iterable[GroupRate]) -> float | None:
    """Rapport du taux le plus bas au taux le plus haut, sur les groupes audites.

    Renvoie None si moins de deux groupes sont auditables, ou si le taux le plus
    haut est nul (aucun groupe retenu : le rapport n'a pas de sens).
    """
    audited = [rate for rate in rates if rate.audited]
    if len(audited) < 2:
        return None
    highest = max(rate.rate for rate in audited)
    if highest <= 0.0:
        return None
    lowest = min(rate.rate for rate in audited)
    return lowest / highest


def render_markdown(
    rates: Sequence[GroupRate],
    title: str,
    threshold: float = DEFAULT_DISPARATE_IMPACT_THRESHOLD,
) -> str:
    """Rend un tableau markdown du rapport, avec son verdict de disparite."""
    lines = [f"### {title}", ""]
    lines.append("| Groupe | Effectif | Retenus | Taux | IC 95 % | Audite |")
    lines.append("|---|---:|---:|---:|---|---|")
    for rate in rates:
        interval = f"[{rate.ci_low:.3f} ; {rate.ci_high:.3f}]"
        audited = "oui" if rate.audited else "non (effectif insuffisant)"
        lines.append(
            f"| {rate.group} | {rate.size} | {rate.selected} | {rate.rate:.3f} | {interval} | {audited} |"
        )
    ratio = disparate_impact(rates)
    lines.append("")
    if ratio is None:
        lines.append("Rapport de disparite : **non calculable** (moins de deux groupes auditables).")
    else:
        verdict = "sous le seuil des 4/5" if ratio < threshold else "au-dessus du seuil des 4/5"
        lines.append(
            f"Rapport de disparite (taux le plus bas / le plus haut, groupes audites) : "
            f"**{ratio:.3f}** — {verdict} ({threshold:.1f})."
        )
    return "\n".join(lines)


def selection_flags(matches: pd.DataFrame, consultants: pd.DataFrame) -> pd.DataFrame:
    """Joint le resultat du matching aux consultants et marque les retenus.

    `matches` porte une colonne `consultant_id` ; `consultants` porte les
    attributs de sous-groupe et un identifiant construit par le matcher
    (`consultant_<ID>`). Un consultant absent de `matches` est marque non retenu.
    """
    if "consultant_id" not in matches.columns:
        raise ValueError("selection_flags : la colonne 'consultant_id' est requise dans matches")
    retained = set(matches["consultant_id"].astype(str))
    frame = consultants.copy()
    if "consultant_id" not in frame.columns:
        if "ID" not in frame.columns:
            frame["ID"] = frame.index
        frame["consultant_id"] = "consultant_" + frame["ID"].astype(str)
    frame["selected"] = frame["consultant_id"].astype(str).isin(retained)
    return frame
