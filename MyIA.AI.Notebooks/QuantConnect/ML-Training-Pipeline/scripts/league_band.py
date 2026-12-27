"""Bande de rebalancement exacte face au minimum par ordre (#30699, brique 8 de #19821).

Suite de #30641 (`league_commission_floor`). Le mode `echanges` de #30641 compte les seuls
ordres d'échange mais garde le chemin de rendement du rebalancement complet : c'est une
borne basse. Ce script exécute la bande elle-même. À chaque décision de
`league_relegation.simulate` (suite des paniers cibles inchangée) :

- une ligne qui sort est vendue, une ligne qui entre est achetée ;
- une ligne tenue avant et après, de poids dérivé `w_i`, n'est pas ajustée si
  `|w_i − 1/M| ≤ β / M` (bande relative β) ; sinon elle revient à 1/M ;
- le reliquat `S = 1 − Σ poids` se répartit à parts égales sur les lignes qui passent déjà
  un ordre (entrées et ajustements hors bande). Sans telle ligne, ou si un poids devenait
  négatif, la décision se rejoue en rebalancement complet, et le cas est compté.

β = 0 redonne exactement le chemin de `simulate` ; β = ∞ n'ajuste jamais une ligne tenue
(version exacte du mode `echanges`). Commission d'une décision : `Σ max(1 / R_c, τ |Δw|)`,
comme dans #30641. Le capital s'exprime en multiples R_c du minimum par ordre ; aucun
montant ni aucun tarif n'est lu ou écrit.

    python league_band.py --traces-root <dossier des traces> --json mesure.json
"""

from __future__ import annotations

import argparse
import json
import math
import sys
from dataclasses import dataclass, field
from pathlib import Path

import numpy as np

import league_commission_floor as cf
import league_correlation as lc
import league_relegation as lr

BETAS = (0.0, 0.05, 0.10, 0.20, 0.30, 0.50, 1.0, math.inf)
SIZES = cf.SIZES
RATIOS = cf.RATIOS
PRIMARY_TAU = cf.PRIMARY_TAU
PRIMARY_M = cf.PRIMARY_M
TOLERANCE = cf.TOLERANCE
CENTRAL_R = 1000.0
NEAR = 0.01
DRIFT_ALERT = 0.05
RANDOM_DRAWS = 200
SEED = 30699
# Témoin rejoué hors pré-inscription quand β retenu le rend dégénéré (voir la PR).
EXTRA_WITNESS_BETAS = (0.5,)
EPS = cf.EPS
BRACKET = cf.BRACKET
BISECT_STEPS = cf.BISECT_STEPS


@dataclass
class Step:
    """Exécution d'une décision : poids après ordres et ce qu'il a fallu passer."""

    weights: np.ndarray
    orders: np.ndarray
    held: int
    skipped: int
    fallback: bool
    max_skipped_drift: float
    max_receiver_gap: float
    capped: int = 0


def execute(drifted: np.ndarray, target: np.ndarray, beta: float | None,
            skip: np.ndarray | None = None, cap: float = math.inf) -> Step:
    """Exécute une décision sous bande relative `beta`, ou avec un masque `skip` imposé
    (témoin aléatoire) : les lignes tenues du masque ne sont pas ajustées.

    `cap` (κ, #31105) : plafond de position en multiples de 1/M. Une ligne tenue dont le
    poids dérivé dépasse κ/M revient à 1/M même si elle est dans la bande ; κ = ∞ (défaut)
    redonne la bande seule. Le plafond ne s'applique pas sous un masque `skip`."""
    w = np.asarray(drifted, dtype=float)
    t = np.asarray(target, dtype=float)
    m = int(np.count_nonzero(t > EPS))
    if m == 0:
        raise ValueError("target holds no line")
    held = (w > EPS) & (t > EPS)
    drift = np.abs(w - t) * m  # écart relatif à 1/M sur les lignes tenues
    capped = np.zeros_like(held)
    if skip is None:
        if beta is None or beta < 0:
            raise ValueError(f"beta must be >= 0, got {beta}")
        if not cap >= 1.0:
            raise ValueError(f"cap must be >= 1, got {cap}")
        keep = held & (drift <= beta)
        capped = keep & (w * m > cap)
        keep = keep & ~capped
    else:
        keep = held & np.asarray(skip, dtype=bool)
    new = t.copy()
    new[keep] = w[keep]
    receivers = (t > EPS) & ~keep
    residual = 1.0 - float(new.sum())
    fallback = False
    if abs(residual) > EPS:
        if receivers.any():
            new[receivers] += residual / int(receivers.sum())
        else:
            fallback = True
    if (new < -EPS).any():
        fallback = True
    if fallback:
        new, keep = t.copy(), np.zeros_like(held)
        receivers = t > EPS
    delta = np.abs(new - w)
    gap = np.abs(new[receivers] - 1.0 / m) * m if receivers.any() else np.zeros(0)
    return Step(new, delta[delta > EPS], int(held.sum()), int(keep.sum()), fallback,
                float(drift[keep].max()) if keep.any() else 0.0,
                float(gap.max()) if gap.size else 0.0,
                0 if fallback else int(capped.sum()))


@dataclass
class BandRun:
    """Chemin brut (sans frais) d'un panier sous bande, et ses ordres par décision."""

    net: np.ndarray
    orders: list[np.ndarray]
    held: list[int]
    skipped: list[int]
    fallbacks: int
    max_skipped_drift: float
    max_receiver_gap: float
    max_weight: float
    capped: list[int] = field(default_factory=list)


def run_band(ctx: lr.Context, base: lr.Run, beta: float | None,
             rng: np.random.Generator | None = None,
             skip_counts: list[int] | None = None, cap: float = math.inf) -> BandRun:
    """Rejoue la suite des cibles de `base` (un passage de `simulate`) sous bande `beta`.

    Avec `rng` et `skip_counts`, témoin négatif : à chaque décision, `skip_counts[q]`
    lignes tenues tirées au hasard ne sont pas ajustées, au lieu des plus petits écarts.
    `cap` : plafond de position κ de `execute` (#31105), ignoré par le témoin.
    """
    if len(base.rebalances) != len(ctx.decisions):
        raise ValueError("base run must carry one rebalance per decision")
    if (rng is None) != (skip_counts is None):
        raise ValueError("random witness needs both rng and skip_counts")
    panel, decisions = ctx.panel, ctx.decisions
    values = panel.returns
    weights = np.zeros(len(panel.ids))
    last = len(panel.weeks) - 1
    net, orders, held, skipped, capped = [], [], [], [], []
    fallbacks = 0
    drift_max = gap_max = weight_max = 0.0
    for q, d in enumerate(decisions):
        target = base.rebalances[q][1]
        if rng is not None:
            eligible = np.flatnonzero((weights > EPS) & (target > EPS))
            mask = np.zeros(len(weights), dtype=bool)
            n = min(skip_counts[q], eligible.size)
            if n:
                mask[rng.choice(eligible, size=n, replace=False)] = True
            step = execute(weights, target, None, skip=mask)
        else:
            step = execute(weights, target, beta, cap=cap)
        orders.append(step.orders)
        held.append(step.held)
        skipped.append(step.skipped)
        capped.append(step.capped)
        fallbacks += int(step.fallback)
        drift_max = max(drift_max, step.max_skipped_drift)
        gap_max = max(gap_max, step.max_receiver_gap)
        weights = step.weights
        stop = decisions[q + 1] if q + 1 < len(decisions) else last
        for t in range(d + 1, stop + 1):
            r = np.nan_to_num(values[t])
            gross = float(weights @ r)
            net.append(gross)
            weights = weights * (1.0 + r) / (1.0 + gross)
            weight_max = max(weight_max, float(weights.max()))
    return BandRun(np.asarray(net), orders, held, skipped, fallbacks, drift_max, gap_max,
                   weight_max, capped)


def net(run: BandRun, ctx: lr.Context, ratio: float, tau: float) -> np.ndarray:
    """Rendements nets : une commission par décision, imputée à la semaine qui suit."""
    cost = np.array([cf.commission(o, ratio, tau) for o in run.orders])
    return cf.net_returns(run, ctx, cost)


def threshold(loss, tolerance: float = TOLERANCE, bracket=BRACKET,
              steps: int = BISECT_STEPS) -> float | None:
    """Plus petit R_c (bissection logarithmique) où `loss(R_c) ≤ tolerance`.

    None si la borne basse tient déjà ; `inf` si même R_c = ∞ ne tient pas (la dérive
    seule coûte plus que la tolérance)."""
    lo, hi = bracket
    if loss(lo) <= tolerance:
        return None
    if loss(math.inf) > tolerance:
        return math.inf
    if loss(hi) > tolerance:
        raise ValueError(f"loss still above {tolerance} at R_c = {hi:g}")
    for _ in range(steps):
        mid = math.sqrt(lo * hi)
        if loss(mid) <= tolerance:
            hi = mid
        else:
            lo = mid
        if hi / lo - 1.0 < 1e-12:
            break
    return hi


def reading(ratio: float, losses: dict[float, float], tolerance: float = TOLERANCE) -> str:
    """Lecture pré-inscrite de #30699 à un R_c, d'après `losses[β] = L(β, R_c)`."""
    tag = f"R_c = {cf._r(ratio)}"
    if losses[0.0] <= tolerance:
        return f"PLANCHER NEGLIGEABLE A {tag}"
    ok = sorted(b for b, x in losses.items() if x <= tolerance)
    if ok:
        return f"BANDE SUFFIT (β = {_b(ok[0])}) A {tag}"
    return f"LIGNES TROP PETITES A {tag}"


def retained_beta(losses: dict[float, float], near: float = NEAR) -> float:
    """Plus petit β dont la perte est à moins de `near` du minimum de la grille."""
    best = min(losses.values())
    return min(b for b, x in losses.items() if x <= best + near)


def witness(ctx: lr.Context, base: lr.Run, band_run: BandRun, ref: float, band_loss: float,
            tau: float, beta: float, draws: int, seed: int) -> dict:
    """Témoin négatif : `draws` passages qui sautent autant d'ajustements que la bande, sur
    des lignes tirées au hasard, perte lue à R_c = `CENTRAL_R`."""
    rng = np.random.default_rng(seed)
    losses = np.array([ref - lr.sharpe(net(run_band(ctx, base, None, rng=rng,
                                                    skip_counts=band_run.skipped),
                                           ctx, CENTRAL_R, tau))
                       for _ in range(draws)])
    return {"beta": beta, "ratio": CENTRAL_R, "draws": draws, "seed": seed,
            "band_loss": band_loss, "median": float(np.median(losses)),
            "q05": float(np.quantile(losses, 0.05)), "q95": float(np.quantile(losses, 0.95)),
            "share_worse": float(np.mean(losses > band_loss)),
            "degenerate": bool(np.ptp(losses) < 1e-12),
            "band_beats_median": bool(band_loss < np.median(losses))}


def base_runs(ctx: lr.Context, sizes=SIZES) -> dict[str, lr.Run]:
    """Mêmes paniers que #30641 : `releg_M` (T = 1, k = `swaps_for(M)`) et `tout`."""
    n = len(ctx.panel.ids)
    out = {f"releg_{m}": lr.simulate(ctx, "releg", size=m, k=lr.swaps_for(m), tenure_min=1,
                                     fee=0.0)
           for m in sizes if 0 < m < n}
    out["tout"] = lr.simulate(ctx, "tout", fee=0.0)
    return out


def measure(returns: dict[str, dict[str, float]], betas=BETAS, ratios=RATIOS,
            tau: float = PRIMARY_TAU, sizes=SIZES, draws: int = RANDOM_DRAWS,
            seed: int = SEED, extra_betas=EXTRA_WITNESS_BETAS) -> dict:
    """Statistiques pré-inscrites 1 à 5 de #30699 sur le pool."""
    start, end, pool = lr.common_window(returns)
    panel = lr.build_panel(returns, pool, start, end)
    ctx = lr.make_context(panel)
    res = {"window": [start, end], "pool": pool, "decisions": len(ctx.decisions),
           "first_decision": panel.weeks[ctx.decisions[0]],
           "eval_weeks": int(len(panel.weeks) - 1 - ctx.decisions[0]),
           "tau": tau, "betas": list(betas), "ratios": list(ratios), "rules": {}}
    runs_by_rule = {}
    for name, base in base_runs(ctx, sizes).items():
        runs = {b: run_band(ctx, base, b) for b in betas}
        runs_by_rule[name] = (base, runs)
        years = runs[0.0].net.size / 52.0
        ref = lr.sharpe(net(runs[0.0], ctx, math.inf, tau))
        gross0 = lr.sharpe(runs[0.0].net)
        entry = {"sharpe_ref": ref, "sharpe_gross": gross0, "bands": {}}
        for b, run in runs.items():
            held = sum(run.held[1:])
            entry["bands"][b] = {
                "drift_cost": gross0 - lr.sharpe(run.net),
                "orders_per_year": sum(o.size for o in run.orders) / years,
                "skipped_share": sum(run.skipped[1:]) / held if held else 0.0,
                "fallbacks": run.fallbacks,
                "max_skipped_drift": run.max_skipped_drift,
                "max_receiver_gap": run.max_receiver_gap,
                "max_weight": run.max_weight,
                "loss": {r: ref - lr.sharpe(net(run, ctx, r, tau)) for r in ratios},
            }
        res["rules"][name] = entry
    key = f"releg_{PRIMARY_M}"
    if key not in res["rules"]:
        return res
    base, runs = runs_by_rule[key]
    e = res["rules"][key]
    ref = e["sharpe_ref"]
    res["thresholds"] = {}
    for b, run in runs.items():
        res["thresholds"][b] = threshold(
            lambda r, run=run: ref - lr.sharpe(net(run, ctx, r, tau)))
    finite = {b: r for b, r in res["thresholds"].items() if r is not None}
    if len(finite) < len(res["thresholds"]):
        res["band_threshold"] = {"r": None, "beta": min(b for b, r in res["thresholds"].items()
                                                         if r is None)}
    else:
        b_best = min(finite, key=lambda b: (finite[b], b))
        res["band_threshold"] = {"r": finite[b_best], "beta": b_best}
    res["readings"] = {r: reading(r, {b: e["bands"][b]["loss"][r] for b in betas})
                       for r in ratios if not math.isinf(r)}
    central = {b: ref - lr.sharpe(net(runs[b], ctx, CENTRAL_R, tau)) for b in betas}
    beta_star = retained_beta(central)
    res["retained"] = {"beta": beta_star, "loss": central[beta_star],
                       "drift_cost": e["bands"][beta_star]["drift_cost"],
                       "alert": e["bands"][beta_star]["drift_cost"] > DRIFT_ALERT}
    # 4. Erreur de l'approximation `echanges` de #30641 : même définition de perte
    # (surcoût du plancher dans le même mode), exacte ici, approchée là-bas.
    inf_run = runs[math.inf]
    s_inf = lr.sharpe(net(inf_run, ctx, math.inf, tau))
    approx = cf.Basket(ctx, base)
    res["approximation"] = {
        r: {"exact_total": e["bands"][math.inf]["loss"][r],
            "exact_floor": s_inf - lr.sharpe(net(inf_run, ctx, r, tau)),
            "approx_floor": approx.loss(r, tau, "echanges")}
        for r in ratios if not math.isinf(r)}
    res["approximation_threshold"] = {
        "exact_floor": threshold(lambda r: s_inf - lr.sharpe(net(inf_run, ctx, r, tau))),
        "approx_floor": cf.threshold(approx, tau, "echanges")}
    # 5. Témoin négatif : mêmes nombres d'ajustements sautés, lignes tirées au hasard.
    res["witness"] = witness(ctx, base, runs[beta_star], ref, central[beta_star], tau,
                             beta_star, draws, seed)
    # Hors pré-inscription (déclaré dans la PR) : le témoin est dégénéré quand β retenu
    # saute toutes les lignes tenues ; il est rejoué à une bande bornée.
    res["witness_extra"] = {}
    for b in extra_betas:
        if b in runs and b != beta_star:
            res["witness_extra"][b] = witness(ctx, base, runs[b], ref, central[b], tau, b,
                                              draws, seed)
    # Hors pré-inscription : décomposition de L en dérive (R_c = ∞) et plancher seul.
    res["floor_thresholds"] = {}
    for b, run in runs.items():
        s_b = lr.sharpe(net(run, ctx, math.inf, tau))
        res["floor_thresholds"][b] = threshold(
            lambda r, run=run, s_b=s_b: s_b - lr.sharpe(net(run, ctx, r, tau)))
    return res


def _b(beta: float) -> str:
    return "∞" if math.isinf(beta) else f"{beta:g}"


def _thr(x: float | None) -> str:
    if x is None:
        return f"< {BRACKET[0]:g}"
    return "jamais" if math.isinf(x) else f"{x:.0f}"


def report(res: dict) -> str:
    tau, betas, ratios = res["tau"], res["betas"], res["ratios"]
    lines = ["### Bande de rebalancement exacte", "",
             f"Fenêtre commune : {res['window'][0]} -> {res['window'][1]} ; "
             f"{res['decisions']} décisions (première {res['first_decision']}) ; "
             f"{res['eval_weeks']} semaines évaluées ; pool de {len(res['pool'])} lignes ; "
             f"taux principal τ = {tau:.2%}.",
             "", "**1. Coût de dérive (Sharpe brut perdu face au rebalancement complet) et "
             "ordres par an**", "",
             "| règle | " + " | ".join(f"β = {_b(b)}" for b in betas) + " |",
             "|---|" + "---:|" * len(betas)]
    for name, e in res["rules"].items():
        cells = [f"{e['bands'][b]['drift_cost']:+.3f} ({e['bands'][b]['orders_per_year']:.1f})"
                 for b in betas]
        lines.append(f"| `{name}` | " + " | ".join(cells) + " |")
    lines += ["", "Part des ajustements sautés, replis en rebalancement complet, dérive "
              "maximale tenue et écart maximal d'une ligne receveuse (relatifs à 1/M), puis "
              "poids maximal atteint par une ligne (hors pré-inscription) :", "",
              "| règle | " + " | ".join(f"β = {_b(b)}" for b in betas) + " |",
              "|---|" + "---|" * len(betas)]
    for name, e in res["rules"].items():
        cells = [f"{e['bands'][b]['skipped_share']:.0%} / {e['bands'][b]['fallbacks']} / "
                 f"{e['bands'][b]['max_skipped_drift']:.3f} / "
                 f"{e['bands'][b]['max_receiver_gap']:.3f} / "
                 f"{e['bands'][b]['max_weight']:.3f}" for b in betas]
        lines.append(f"| `{name}` | " + " | ".join(cells) + " |")
    key = f"releg_{PRIMARY_M}"
    if "readings" not in res:
        return "\n".join(lines) + "\n"
    e = res["rules"][key]
    lines += ["", f"**2. `{key}` : perte nette L(β, R_c) face au rebalancement complet aux "
              f"seuls frais proportionnels** (Sharpe de référence {e['sharpe_ref']:.3f})", "",
              "| R_c | " + " | ".join(f"β = {_b(b)}" for b in betas) + " | lecture |",
              "|---:|" + "---:|" * len(betas) + "---|"]
    for r in ratios:
        row = [f"{e['bands'][b]['loss'][r]:.3f}" for b in betas]
        label = "" if math.isinf(r) else res["readings"][r]
        lines.append(f"| {cf._r(r)} | " + " | ".join(row) + f" | {label} |")
    lines += ["", "**3. Seuil R_c^10 par largeur de bande** (bissection ; `jamais` : la dérive "
              "seule dépasse la tolérance)", "",
              "| β | " + " | ".join(_b(b) for b in betas) + " |",
              "|---|" + "---:|" * len(betas),
              "| R_c^10 | " + " | ".join(_thr(res["thresholds"][b]) for b in betas) + " |",
              "| R_c^10 du plancher seul (hors pré-inscription) | "
              + " | ".join(_thr(res["floor_thresholds"][b]) for b in betas) + " |"]
    bt = res["band_threshold"]
    rt = res["retained"]
    lines += ["", f"**R_c^10(bande) = {_thr(bt['r'])}** (β = {_b(bt['beta'])}). "
              f"β retenu à R_c = {CENTRAL_R:g} : **{_b(rt['beta'])}** (perte {rt['loss']:.3f}, "
              f"coût de dérive {rt['drift_cost']:+.3f}"
              + (", DERIVE COUTEUSE" if rt["alert"] else "") + ")."]
    at = res["approximation_threshold"]
    lines += ["", "**4. Approximation `echanges` de #30641 contre β = ∞ exacte**", "",
              "| R_c | L(β = ∞) totale | surcoût du plancher exact | approché (#30641) | "
              "écart |", "|---:|---:|---:|---:|---:|"]
    for r, a in res["approximation"].items():
        lines.append(f"| {cf._r(r)} | {a['exact_total']:.3f} | {a['exact_floor']:.3f} | "
                     f"{a['approx_floor']:.3f} | {a['exact_floor'] - a['approx_floor']:+.3f} |")
    lines += ["", f"R_c^10 du seul plancher : exact {_thr(at['exact_floor'])}, "
              f"approché {_thr(at['approx_floor'])} ; R_c^10(β = ∞) en perte totale "
              f"{_thr(res['thresholds'][math.inf])}."]
    lines += ["", "**5. Témoin négatif** " + _witness_line(res["witness"])]
    for w in res["witness_extra"].values():
        lines += ["", "Témoin rejoué hors pré-inscription " + _witness_line(w)]
    return "\n".join(lines) + "\n"


def _witness_line(w: dict) -> str:
    text = (f"(β = {_b(w['beta'])}, R_c = {w['ratio']:g}, {w['draws']} tirages, graine "
            f"{w['seed']}) : perte de la bande {w['band_loss']:.3f} ; tirages au hasard médiane "
            f"{w['median']:.3f} [{w['q05']:.3f} ; {w['q95']:.3f}] ; {w['share_worse']:.0%} des "
            "tirages font pire ; la bande "
            + ("bat" if w["band_beats_median"] else "ne bat pas") + " la médiane.")
    if w["degenerate"]:
        text += (" TEMOIN DEGENERE : les tirages sautent tous les mêmes lignes, le test ne "
                 "distingue rien.")
    return text


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--traces-root", type=Path, required=True,
                    help="dossier des traces QC (hors dépôt)")
    ap.add_argument("--members", type=Path, default=lc.MEMBERS)
    ap.add_argument("--json", type=Path, help="écrit la mesure complète en JSON")
    args = ap.parse_args(argv)
    members = [m for m in lc.load_members(args.members)
               if m["role"] == "candidate" and m.get("kind", "qc") == "qc"]
    returns = {m["id"]: lc.member_returns(args.traces_root, m) for m in members}
    res = measure(returns)
    sys.stdout.write(report(res))
    if args.json:
        args.json.write_text(json.dumps(cf._jsonable(res), indent=1, ensure_ascii=False) + "\n",
                             encoding="utf-8")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
