"""Relégation trimestrielle des poches de la ligue (#30403, brique 7 de #19821).

Un panier de poches modestes où les plus faibles cèdent leur place à des challengers
fait-il mieux, hors temps et net du coût des remplacements, que détenir toutes les
candidates ou garder les meilleures choisies une fois ? Ce script applique la mesure
pré-inscrite dans #30403 aux séries hebdomadaires déjà tracées de la ligue
(`league_correlation.member_returns`, protocole de #20083).

Règles comparées (codes du corps de #30403) :

- `tout` : toutes les poches du pool, parts égales remises à chaque trimestre ;
- `fixe` : les M meilleures au score à la première décision, gardées ;
- `releg` : les k plus faibles relégables (ancienneté >= T trimestres) cèdent leur place
  aux k meilleures du banc, si le challenger a un score strictement meilleur ;
- `enveloppe` : une poche relégable sort quand son rendement des 26 dernières semaines
  passe sous le 5e centile de ses propres rendements glissants passés ;
- `hasard` : `releg` à nombre d'échanges égal, sortantes et entrantes tirées au hasard.

Le score est le Sharpe des 52 dernières semaines connues à la date de décision. Chaque
décision n'utilise que le passé : la mesure est hors temps par construction.

    python league_relegation.py --traces-root <dossier des traces> --json mesure.json

Le mode `--decide` (#30846) applique la règle `releg` à une seule date — par défaut la
dernière semaine commune des traces — avec la même fonction d'échange que la mesure. Il lit
l'état du panier (poches détenues et ancienneté en trimestres) et écrit l'état suivant, qui
sert d'entrée à la décision du trimestre d'après ; sans état, il fait la sélection initiale.

    python league_relegation.py --traces-root <traces> --decide --json etat.json
    python league_relegation.py --traces-root <traces> --decide --state etat.json \n        --json suivant.json
"""

from __future__ import annotations

import argparse
import datetime as dt
import json
import math
import sys
from collections.abc import Callable
from dataclasses import dataclass, field
from pathlib import Path

import numpy as np

import league_correlation as lc

MIN_WEEKS_POOL = 300
FORMATION = 52
ENVELOPE_WINDOW = 26
ENVELOPE_MIN_REF = 104
ENVELOPE_PCT = 0.05
BLOCK = 8
BOOT_DRAWS = 10_000
RANDOM_DRAWS = 1_000
SEED = 0
FEE = 0.0025
FEES_SENSITIVITY = (0.001, 0.005)
SIZES = (3, 6, 10)
TENURES = (1, 2, 4)
PRIMARY_M = 10
UTILE_P = 0.05
UTILE_RANK = 0.95
TOLERANCE = 0.10
TENURE_TIE = 0.05
RULES = ("tout", "fixe", "releg", "enveloppe", "hasard")


def swaps_for(size: int) -> int:
    """k du corps de #30403 : 1 échange par décision pour M = 3, 2 au-delà."""
    return 1 if size <= 3 else 2


def fridays(start: str, end: str) -> list[str]:
    """Vendredis de `start` à `end` inclus, par pas de 7 jours."""
    d, e = dt.date.fromisoformat(start), dt.date.fromisoformat(end)
    out = []
    while d <= e:
        out.append(d.isoformat())
        d += dt.timedelta(days=7)
    return out


def common_window(returns: dict[str, dict[str, float]],
                  min_weeks: int = MIN_WEEKS_POOL) -> tuple[str, str, list[str]]:
    """Fenêtre commune et pool : du plus tardif des débuts au plus précoce des fins des
    séries d'au moins `min_weeks` semaines ; le pool est l'ensemble de ces séries."""
    long_series = {k: sorted(v) for k, v in returns.items() if len(v) >= min_weeks}
    if not long_series:
        raise ValueError(f"no series with at least {min_weeks} weeks")
    start = max(w[0] for w in long_series.values())
    end = min(w[-1] for w in long_series.values())
    if start >= end:
        raise ValueError(f"empty common window: {start} -> {end}")
    pool = sorted(k for k, w in long_series.items() if w[0] <= start and w[-1] >= end)
    return start, end, pool


@dataclass
class Panel:
    """Rendements hebdomadaires du pool sur une grille de vendredis.

    La grille part du plus ancien début du pool, pour que l'enveloppe lise tout le
    passé de chaque poche ; `window_start` est l'indice du début de la fenêtre commune.
    Avant le début d'une poche : NaN ; semaine sans rendement dans sa vie : 0.
    """

    ids: list[str]
    weeks: list[str]
    returns: np.ndarray
    window_start: int
    missing: dict[str, int] = field(default_factory=dict)


def build_panel(returns: dict[str, dict[str, float]], pool: list[str],
                start: str, end: str) -> Panel:
    first_week = min(min(returns[i]) for i in pool)
    weeks = fridays(first_week, end)
    values = np.full((len(weeks), len(pool)), np.nan)
    missing = {}
    for j, member in enumerate(pool):
        series, first = returns[member], min(returns[member])
        gaps = 0
        for t, week in enumerate(weeks):
            if week < first:
                continue
            if week in series:
                values[t, j] = series[week]
            else:
                values[t, j] = 0.0
                gaps += week >= start
        missing[member] = gaps
    return Panel(list(pool), weeks, values, weeks.index(start), missing)


def quarter_decisions(weeks: list[str], window_start: int,
                      formation: int = FORMATION) -> list[int]:
    """Indices des dernières semaines de trimestre précédées d'au moins `formation`
    semaines de fenêtre. Une décision sur la dernière semaine n'a pas de suite : exclue."""
    out = []
    for t, week in enumerate(weeks[:-1]):
        if t - window_start + 1 < formation:
            continue
        d = dt.date.fromisoformat(week)
        nxt = d + dt.timedelta(days=7)
        if (nxt.year, (nxt.month - 1) // 3) != (d.year, (d.month - 1) // 3):
            out.append(t)
    return out


def sharpe(x) -> float:
    """Sharpe hebdomadaire annualisé (√52, sans taux sans risque) ; 0 pour une série plate."""
    x = np.asarray(x, dtype=float)
    if x.size < 2:
        return 0.0
    sd = x.std(ddof=1)
    return 0.0 if not np.isfinite(sd) or sd == 0 else float(x.mean() / sd * math.sqrt(52))


def _sharpe_rows(a: np.ndarray) -> np.ndarray:
    sd = a.std(axis=1, ddof=1)
    with np.errstate(invalid="ignore", divide="ignore"):
        out = a.mean(axis=1) / sd * math.sqrt(52)
    out[~np.isfinite(out)] = 0.0
    return out


def scores_at(panel: Panel, t: int, formation: int = FORMATION) -> dict[str, float]:
    """Sharpe des `formation` dernières semaines connues à l'indice `t` (inclus)."""
    window = panel.returns[t - formation + 1: t + 1]
    if np.isnan(window).any():
        raise ValueError(f"formation window at {panel.weeks[t]} reaches before a series start")
    return {member: sharpe(window[:, j]) for j, member in enumerate(panel.ids)}


def envelope_breach(column: np.ndarray, t: int, window: int = ENVELOPE_WINDOW,
                    min_ref: int = ENVELOPE_MIN_REF, pct: float = ENVELOPE_PCT) -> bool:
    """La poche sort-elle de son enveloppe à l'indice `t` ?

    Rendement des `window` dernières semaines comparé au centile `pct` de ses rendements
    glissants sur `window` semaines qui se terminent au plus tard `window` semaines avant
    `t` : la référence ne recouvre pas la fenêtre testée et ne lit que le passé. Moins de
    `min_ref` valeurs de référence : la poche n'est pas relégable (False).
    """
    life = np.flatnonzero(np.isfinite(column[: t + 1]))
    if life.size == 0:
        return False
    v = np.nan_to_num(column[life[0]: t + 1])
    n = v.size
    if n - 2 * window + 1 < min_ref:
        return False
    growth = np.concatenate([[1.0], np.cumprod(1.0 + v)])
    reference = growth[window: n - window + 1] / growth[: n - 2 * window + 1] - 1.0
    trailing = growth[n] / growth[n - window] - 1.0
    return bool(trailing < np.quantile(reference, pct))


def releg_swaps(active: list[str], tenure: dict[str, int], scores: dict[str, float],
                k: int, tenure_min: int) -> list[tuple[str, str]]:
    """Échanges `(sortante, entrante)` de la règle `releg` à une décision.

    `tenure` porte l'ancienneté en trimestres des poches de `active`, déjà comptée pour la
    décision courante ; le banc est l'ensemble des poches notées absentes de `tenure`. Les
    `k` plus faibles relégables (ancienneté >= `tenure_min`) cèdent leur place aux `k`
    meilleures du banc, appariées dans l'ordre, tant que l'entrante a un score strictement
    meilleur que la sortante. Égalités de score : ordre de l'identifiant.
    """
    bench = [m for m in scores if m not in tenure]
    relegable = [m for m in active if tenure[m] >= tenure_min]
    best = sorted(bench, key=lambda m: (-scores[m], m))
    worst = sorted(relegable, key=lambda m: (scores[m], m))
    pairs = []
    for a, b in zip(worst[:k], best[:k]):
        if scores[b] <= scores[a]:
            break
        pairs.append((a, b))
    return pairs


@dataclass
class Context:
    panel: Panel
    decisions: list[int]
    scores: dict[int, dict[str, float]]


def make_context(panel: Panel) -> Context:
    decisions = quarter_decisions(panel.weeks, panel.window_start)
    if not decisions:
        raise ValueError("no quarterly decision after the formation period")
    return Context(panel, decisions, {d: scores_at(panel, d) for d in decisions})


@dataclass
class Run:
    net: np.ndarray
    swaps: int
    turnover: float
    cost: float
    swaps_by_decision: list[int]
    events: list[tuple[str, str, str]]
    # Une entrée par décision : (poids dérivés juste avant, poids cibles), dans l'ordre de
    # `panel.ids`. Lu par `league_commission_floor` pour compter les ordres (#30641).
    rebalances: list[tuple[np.ndarray, np.ndarray]] = field(default_factory=list)


def simulate(ctx: Context, rule: str, size: int | None = None, k: int = 2, tenure_min: int = 1,
             fee: float = FEE, rng: np.random.Generator | None = None,
             forced_swaps: list[int] | None = None,
             entry: Callable[[int, list[str], list[str], int], list[str]] | None = None,
             initial: Callable[[int], list[str]] | None = None) -> Run:
    """Rejoue une règle sur la fenêtre d'évaluation et rend ses rendements nets hebdomadaires.

    Entre deux décisions, chaque poche capitalise ses propres rendements. À chaque décision,
    le panier revient à parts égales et paie `fee × Σ|w_cible − w_dérivé|`, imputé à la
    première semaine de la période qui suit.

    `entry` (règle `enveloppe` seulement) remplace le choix des entrantes au score : appelée
    avec `(décision, présentes, banc, n)`, elle rend `n` entrantes distinctes du banc.
    `initial` remplace le panier initial au score : appelée avec `size`, elle rend `size`
    poches distinctes. Sans eux, la règle est celle de #30852 (#31253).
    """
    if rule not in RULES:
        raise ValueError(f"rule must be one of {RULES}, got {rule!r}")
    if entry is not None and rule != "enveloppe":
        raise ValueError("entry is only defined for rule 'enveloppe'")
    if initial is not None and rule == "tout":
        raise ValueError("initial is not defined for rule 'tout'")
    if rule == "hasard" and (rng is None or forced_swaps is None):
        raise ValueError("rule 'hasard' needs rng and forced_swaps")
    panel, decisions = ctx.panel, ctx.decisions
    ids, values = panel.ids, panel.returns
    col = {member: j for j, member in enumerate(ids)}
    first = ctx.scores[decisions[0]]
    if rule == "tout":
        active = list(ids)
    else:
        if size is None or not 0 < size < len(ids):
            raise ValueError(f"size must be in 1..{len(ids) - 1}, got {size}")
        if initial is None:
            active = sorted(ids, key=lambda m: (-first[m], m))[:size]
        else:
            active = list(initial(size))
            if len(set(active)) != size or not set(active) <= set(ids):
                raise ValueError(f"initial must return {size} distinct pool members")
    tenure = {m: 0 for m in active}
    weights = np.zeros(len(ids))
    net, per_decision, events, rebalances = [], [], [], []
    turnover = cost_total = 0.0
    last = len(panel.weeks) - 1
    for q, d in enumerate(decisions):
        outs: list[str] = []
        ins: list[str] = []
        if q > 0 and rule in ("releg", "enveloppe", "hasard"):
            for m in active:
                tenure[m] += 1
            sc = ctx.scores[d]
            bench = [m for m in ids if m not in tenure]
            relegable = [m for m in active if tenure[m] >= tenure_min]
            best = sorted(bench, key=lambda m: (-sc[m], m))
            if rule == "releg":
                pairs = releg_swaps(active, tenure, sc, k, tenure_min)
                outs, ins = [a for a, _ in pairs], [b for _, b in pairs]
            elif rule == "enveloppe":
                breached = [m for m in sorted(relegable)
                            if envelope_breach(values[:, col[m]], d)]
                if entry is None:
                    outs, ins = breached[: len(best)], best[: len(breached)]
                else:
                    outs = breached[: len(bench)]
                    present = [m for m in active if m not in outs]
                    ins = list(entry(d, present, bench, len(outs))) if outs else []
                    if len(set(ins)) != len(outs) or not set(ins) <= set(bench):
                        raise ValueError(f"entry must return {len(outs)} distinct bench members")
            else:
                n = min(forced_swaps[q], len(relegable), len(bench))
                if n:
                    outs = [str(m) for m in rng.choice(sorted(relegable), size=n, replace=False)]
                    ins = [str(m) for m in rng.choice(sorted(bench), size=n, replace=False)]
            for a, b in zip(outs, ins):
                active[active.index(a)] = b
                del tenure[a]
                tenure[b] = 0
                events.append((panel.weeks[d], a, b))
        per_decision.append(len(outs))
        target = np.zeros(len(ids))
        target[[col[m] for m in active]] = 1.0 / len(active)
        delta = float(np.abs(target - weights).sum())
        charge = fee * delta
        turnover += delta / 2.0
        cost_total += charge
        rebalances.append((weights.copy(), target.copy()))
        weights = target
        stop = decisions[q + 1] if q + 1 < len(decisions) else last
        for t in range(d + 1, stop + 1):
            r = np.nan_to_num(values[t])
            gross = float(weights @ r)
            net.append((1.0 - charge) * (1.0 + gross) - 1.0 if t == d + 1 else gross)
            weights = weights * (1.0 + r) / (1.0 + gross)
    return Run(np.asarray(net), sum(per_decision), turnover, cost_total, per_decision, events,
               rebalances)


def metrics(run: Run) -> dict:
    net = run.net
    years = net.size / 52.0
    curve = np.concatenate([[1.0], np.cumprod(1.0 + net)])
    peak = np.maximum.accumulate(curve)
    return {"weeks": int(net.size),
            "cagr": float(curve[-1] ** (1.0 / years) - 1.0),
            "sharpe": sharpe(net),
            "max_drawdown": float((curve / peak - 1.0).min()),
            "swaps_per_year": run.swaps / years,
            "turnover_per_year": run.turnover / years,
            "cost_per_year": run.cost / years}


def bootstrap_sharpe_diff(x, y, block: int = BLOCK, draws: int = BOOT_DRAWS,
                          seed: int = SEED, chunk: int = 500) -> dict:
    """Différence de Sharpe x − y et son bootstrap circulaire par blocs apparié.

    `p_one_sided` est la part des tirages où la différence est <= 0 (H1 : x fait mieux).
    """
    x, y = np.asarray(x, dtype=float), np.asarray(y, dtype=float)
    n = x.size
    if y.size != n:
        raise ValueError(f"series lengths differ: {n} and {y.size}")
    if n < block:
        raise ValueError(f"only {n} weeks for a block of {block}")
    rng = np.random.default_rng(seed)
    n_blocks = math.ceil(n / block)
    offsets = np.arange(block)
    diffs = np.empty(draws)
    for lo in range(0, draws, chunk):
        hi = min(draws, lo + chunk)
        starts = rng.integers(0, n, size=(hi - lo, n_blocks))
        pos = ((starts[:, :, None] + offsets) % n).reshape(hi - lo, -1)[:, :n]
        diffs[lo:hi] = _sharpe_rows(x[pos]) - _sharpe_rows(y[pos])
    return {"observed": sharpe(x) - sharpe(y),
            "ci95": [float(np.quantile(diffs, 0.025)), float(np.quantile(diffs, 0.975))],
            "p_one_sided": float(np.mean(diffs <= 0.0))}


def holm(pvalues: dict) -> dict:
    """p-valeurs ajustées de Holm (pas à pas descendant, monotones)."""
    items = sorted(pvalues.items(), key=lambda kv: kv[1])
    m, running, out = len(items), 0.0, {}
    for j, (key, p) in enumerate(items):
        running = max(running, min(1.0, (m - j) * p))
        out[key] = running
    return out


def harmful(entry: dict) -> bool:
    """Configuration nuisible au sens de #30403 : différence < −0,10 ou borne haute < 0."""
    return entry["diff"] < -TOLERANCE or entry["ci95"][1] < 0.0


def verdict(primary: dict[int, dict]) -> str:
    """Verdict pré-inscrit sur la famille principale (M = 10, `releg` contre `tout`).

    Chaque entrée porte `sharpe`, `diff`, `ci95`, `p_holm`, `rank` et `above_median`.
    Ordre de lecture : UTILE, puis NUISIBLE (la perte mesurée l'emporte si les deux
    lectures se recouvrent), puis SANS COÛT MESURÉ. Un cas que la grille pré-inscrite
    ne couvre pas est rendu HORS GRILLE, sans être forcé dans une case.
    """
    if any(v["p_holm"] < UTILE_P and v["rank"] >= UTILE_RANK for v in primary.values()):
        return "ROTATION UTILE"
    if all(harmful(v) for v in primary.values()):
        return "ROTATION NUISIBLE"
    best = max(primary.values(), key=lambda v: v["sharpe"])
    if best["diff"] >= -TOLERANCE and best["above_median"]:
        return "ROTATION SANS COUT MESURE"
    return "HORS GRILLE"


def retained_tenure(primary: dict[int, dict]) -> int | None:
    """T de plus fort Sharpe parmi les configurations non nuisibles ; à 0,05 près, le plus long."""
    ok = {t: v for t, v in primary.items() if not harmful(v)}
    if not ok:
        return None
    top = max(v["sharpe"] for v in ok.values())
    return max(t for t, v in ok.items() if v["sharpe"] >= top - TENURE_TIE)


def measure(returns: dict[str, dict[str, float]], random_draws: int = RANDOM_DRAWS,
            boot_draws: int = BOOT_DRAWS) -> dict:
    start, end, pool = common_window(returns)
    panel = build_panel(returns, pool, start, end)
    ctx = make_context(panel)
    out = {"window": [start, end], "pool": pool, "missing": panel.missing,
           "decisions": [panel.weeks[d] for d in ctx.decisions],
           "evaluation": [panel.weeks[ctx.decisions[0] + 1], end],
           "fee": FEE, "configs": [], "sensitivity": []}
    tout = simulate(ctx, "tout")
    out["tout"] = metrics(tout)
    primary = {}
    for size in SIZES:
        k = swaps_for(size)
        fixe = simulate(ctx, "fixe", size)
        for tenure_min in TENURES:
            rel = simulate(ctx, "releg", size, k, tenure_min)
            env = simulate(ctx, "enveloppe", size, k, tenure_min)
            randoms = np.array([
                sharpe(simulate(ctx, "hasard", size, k, tenure_min,
                                rng=np.random.default_rng(seed),
                                forced_swaps=rel.swaps_by_decision).net)
                for seed in range(random_draws)])
            boot = bootstrap_sharpe_diff(rel.net, tout.net, draws=boot_draws)
            rel_m = metrics(rel)
            entry = {"size": size, "k": k, "tenure": tenure_min,
                     "fixe": metrics(fixe), "releg": rel_m, "enveloppe": metrics(env),
                     "releg_events": rel.events, "enveloppe_events": env.events,
                     "hasard": {"median": float(np.median(randoms)),
                                "q05": float(np.quantile(randoms, 0.05)),
                                "q95": float(np.quantile(randoms, 0.95)),
                                "rank": float(np.mean(randoms < rel_m["sharpe"]))},
                     "vs_tout": boot,
                     "enveloppe_vs_tout": bootstrap_sharpe_diff(env.net, tout.net,
                                                                draws=boot_draws)}
            out["configs"].append(entry)
            if size == PRIMARY_M:
                primary[tenure_min] = {"sharpe": rel_m["sharpe"], "diff": boot["observed"],
                                       "ci95": boot["ci95"], "p": boot["p_one_sided"],
                                       "rank": entry["hasard"]["rank"],
                                       "above_median": rel_m["sharpe"] > entry["hasard"]["median"]}
    adjusted = holm({t: v["p"] for t, v in primary.items()})
    for t, v in primary.items():
        v["p_holm"] = adjusted[t]
    out["primary"] = primary
    out["verdict"] = verdict(primary)
    out["retained_tenure"] = retained_tenure(primary)
    for fee in FEES_SENSITIVITY:
        row = {"fee": fee, "tout": metrics(simulate(ctx, "tout", fee=fee)),
               "fixe": metrics(simulate(ctx, "fixe", PRIMARY_M, fee=fee))}
        for tenure_min in TENURES:
            row[f"releg_T{tenure_min}"] = metrics(simulate(
                ctx, "releg", PRIMARY_M, swaps_for(PRIMARY_M), tenure_min, fee=fee))
            row[f"enveloppe_T{tenure_min}"] = metrics(simulate(
                ctx, "enveloppe", PRIMARY_M, swaps_for(PRIMARY_M), tenure_min, fee=fee))
        out["sensitivity"].append(row)
    return out


def decide(panel: Panel, state: dict | None = None, t: int | None = None,
           size: int = PRIMARY_M, k: int | None = None, tenure_min: int = 1,
           formation: int = FORMATION) -> dict:
    """Décision `releg` à l'indice `t` du panel (par défaut sa dernière semaine).

    `state` est l'état rendu par la décision précédente : `{"week": ..., "holdings":
    {poche: ancienneté en trimestres}}`. Sans état, sélection initiale : les `size`
    meilleures au score, ancienneté 0, aucun échange — la première décision de `simulate`.
    Avec un état, l'ancienneté de chaque poche détenue augmente d'un trimestre, puis
    `releg_swaps` s'applique ; les entrantes partent à 0. Le résultat est lui-même un état
    valide pour la décision suivante.

    Fail-closed : poche détenue absente du pool, taille du panier différente de `size`,
    ancienneté négative, ou état daté d'une semaine qui n'est pas antérieure à la décision
    (une même décision rejouée compterait deux fois l'ancienneté).
    """
    ids = panel.ids
    if not 0 < size < len(ids):
        raise ValueError(f"size must be in 1..{len(ids) - 1}, got {size}")
    k = swaps_for(size) if k is None else k
    t = len(panel.weeks) - 1 if t is None else t
    week = panel.weeks[t]
    sc = scores_at(panel, t, formation)
    swaps: list[tuple[str, str]] = []
    if state is None:
        active = sorted(ids, key=lambda m: (-sc[m], m))[:size]
        tenure = {m: 0 for m in active}
    else:
        holdings = state.get("holdings")
        if not isinstance(holdings, dict) or not holdings:
            raise ValueError("state must carry a non-empty 'holdings' mapping")
        unknown = sorted(m for m in holdings if m not in sc)
        if unknown:
            raise ValueError(f"held sleeves outside the pool: {unknown}")
        if len(holdings) != size:
            raise ValueError(f"state holds {len(holdings)} sleeves, size is {size}")
        if any(int(v) < 0 for v in holdings.values()):
            raise ValueError("tenure must be a non-negative number of quarters")
        if state.get("week") is not None and str(state["week"]) >= week:
            raise ValueError(f"state week {state['week']} is not before decision week {week}")
        active = sorted(holdings)
        tenure = {m: int(holdings[m]) + 1 for m in active}
        swaps = releg_swaps(active, tenure, sc, k, tenure_min)
        for a, b in swaps:
            active[active.index(a)] = b
            del tenure[a]
            tenure[b] = 0
    return {"week": week, "rule": "releg", "size": size, "k": k, "tenure_min": tenure_min,
            "initial": state is None,
            "swaps": [{"out": a, "out_score": sc[a], "in": b, "in_score": sc[b]}
                      for a, b in swaps],
            "holdings": {m: tenure[m] for m in sorted(tenure)},
            "weights": {m: 1.0 / size for m in sorted(tenure)},
            "scores": dict(sorted(sc.items(), key=lambda kv: (-kv[1], kv[0])))}


def decision_report(res: dict, end: str) -> str:
    held = set(res["holdings"])
    lines = [f"Décision `releg` du {res['week']} (dernière semaine commune des traces : {end}) ; "
             f"M = {res['size']}, k = {res['k']}, T = {res['tenure_min']}.", ""]
    if res["initial"]:
        lines.append("Sélection initiale, sans échange.")
    elif not res["swaps"]:
        lines.append("Aucun échange : aucun challenger ne bat strictement une relégable.")
    for s in res["swaps"]:
        lines.append(f"- sort `{s['out']}` (score {s['out_score']:+.2f}), "
                     f"entre `{s['in']}` (score {s['in_score']:+.2f})")
    lines += ["", "| Poche | Score | Détenue | Ancienneté |", "|---|---:|---|---:|"]
    for m, v in res["scores"].items():
        lines.append(f"| `{m}` | {v:+.2f} | {'oui' if m in held else '-'} | "
                     f"{res['holdings'][m] if m in held else '-'} |")
    return "\n".join(lines) + "\n"


def _fmt(m: dict) -> str:
    return (f"{m['cagr']:.1%} | {m['sharpe']:.2f} | {m['max_drawdown']:.1%} | "
            f"{m['swaps_per_year']:.1f} | {m['cost_per_year']:.2%}")


def report(res: dict) -> str:
    lines = [f"Fenêtre commune : {res['window'][0]} -> {res['window'][1]} ; "
             f"évaluation : {res['evaluation'][0]} -> {res['evaluation'][1]} ; "
             f"{len(res['decisions'])} décisions ; pool de {len(res['pool'])} poches ; "
             f"frais {res['fee']:.2%} par côté.", "",
             "Semaines manquantes dans la fenêtre (rendement nul) : "
             + (", ".join(f"`{k}` {v}" for k, v in res["missing"].items() if v) or "aucune"),
             "", "| Règle | M | T | TCAC | Sharpe | Pire baisse | Échanges/an | Coût/an |",
             "|---|---:|---:|---:|---:|---:|---:|---:|",
             f"| tout | {len(res['pool'])} | - | {_fmt(res['tout'])} |"]
    for c in res["configs"]:
        if c["tenure"] == TENURES[0]:
            lines.append(f"| fixe | {c['size']} | - | {_fmt(c['fixe'])} |")
        lines.append(f"| releg | {c['size']} | {c['tenure']} | {_fmt(c['releg'])} |")
        lines.append(f"| enveloppe | {c['size']} | {c['tenure']} | {_fmt(c['enveloppe'])} |")
    lines += ["", "| M | T | ΔSharpe releg − tout | IC 95 % | p unilatérale | hasard médiane "
              "| hasard [5 % ; 95 %] | rang de releg | ΔSharpe enveloppe − tout |",
              "|---:|---:|---:|---|---:|---:|---|---:|---:|"]
    for c in res["configs"]:
        b, h, e = c["vs_tout"], c["hasard"], c["enveloppe_vs_tout"]
        lines.append(f"| {c['size']} | {c['tenure']} | {b['observed']:+.2f} | "
                     f"[{b['ci95'][0]:+.2f} ; {b['ci95'][1]:+.2f}] | {b['p_one_sided']:.3f} | "
                     f"{h['median']:.2f} | [{h['q05']:.2f} ; {h['q95']:.2f}] | {h['rank']:.0%} | "
                     f"{e['observed']:+.2f} |")
    lines += ["", "Famille principale (M = 10) : "
              + " ; ".join(f"T = {t} : p Holm {v['p_holm']:.3f}, rang {v['rank']:.0%}"
                           for t, v in sorted(res["primary"].items())),
              "", f"**Verdict : {res['verdict']}** ; ancienneté minimale retenue : "
              f"{res['retained_tenure'] if res['retained_tenure'] is not None else 'aucune'}",
              "", "Sensibilité aux frais (M = 10) :", "",
              "| Frais | Règle | TCAC | Sharpe | Pire baisse | Échanges/an | Coût/an |",
              "|---:|---|---:|---:|---:|---:|---:|"]
    for row in res["sensitivity"]:
        for key, m in row.items():
            if key != "fee":
                lines.append(f"| {row['fee']:.2%} | {key} | {_fmt(m)} |")
    return "\n".join(lines) + "\n"


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--traces-root", type=Path, required=True,
                    help="dossier des traces QC (hors dépôt)")
    ap.add_argument("--members", type=Path, default=lc.MEMBERS)
    ap.add_argument("--json", type=Path, help="écrit la mesure complète en JSON")
    ap.add_argument("--random-draws", type=int, default=RANDOM_DRAWS)
    ap.add_argument("--boot-draws", type=int, default=BOOT_DRAWS)
    ap.add_argument("--decide", action="store_true",
                    help="décision releg à une seule date au lieu de la mesure")
    ap.add_argument("--state", type=Path,
                    help="état du panier rendu par la décision précédente")
    ap.add_argument("--week", help="semaine de décision (vendredi ISO) ; défaut : la dernière")
    ap.add_argument("--size", type=int, default=PRIMARY_M)
    ap.add_argument("--tenure", type=int, default=1, help="ancienneté minimale T (trimestres)")
    args = ap.parse_args(argv)
    members = [m for m in lc.load_members(args.members)
               if m["role"] == "candidate" and m.get("kind", "qc") == "qc"]
    returns = {m["id"]: lc.member_returns(args.traces_root, m) for m in members}
    if args.decide:
        start, end, pool = common_window(returns)
        panel = build_panel(returns, pool, start, end)
        try:
            if args.week is not None and args.week not in panel.weeks:
                raise ValueError(f"week {args.week} is not a Friday of the panel")
            t = panel.weeks.index(args.week) if args.week else None
            state = (json.loads(args.state.read_text(encoding="utf-8"))
                     if args.state else None)
            res = decide(panel, state, t, size=args.size, tenure_min=args.tenure)
        except ValueError as exc:
            sys.stderr.write(f"error: {exc}\n")
            return 2
        sys.stdout.write(decision_report(res, end))
        if args.json:
            args.json.write_text(json.dumps(res, indent=1, ensure_ascii=False) + "\n",
                                 encoding="utf-8")
        return 0
    res = measure(returns, random_draws=args.random_draws, boot_draws=args.boot_draws)
    sys.stdout.write(report(res))
    if args.json:
        res["primary"] = {str(k): v for k, v in res["primary"].items()}
        args.json.write_text(json.dumps(res, indent=1, ensure_ascii=False) + "\n",
                             encoding="utf-8")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
