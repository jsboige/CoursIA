"""Plancher de commission par ordre : quand le minimum facturé mord (#30641, brique 7 de #19821).

Troisième dimension du coût du panier, après les frais proportionnels (#30405) et le coût
fixe d'un nœud par poche (#30494). Un courtier facture `max(minimum par ordre, taux ×
montant)` : sur un petit ordre, c'est le minimum qui s'applique. À chaque décision,
`league_relegation.simulate` remet le panier à parts égales, donc passe M + k ordres
(k ventes, k achats, M − k ajustements de dérive) ; les ajustements sont les petits ordres.
Ce script applique la mesure pré-inscrite dans #30641 aux mêmes séries que #30405.

Le capital s'exprime en multiples R_c = C / m du minimum m par ordre ; le taux τ parcourt
une grille générique. Aucun montant ni aucun tarif de courtier n'est lu ou écrit.

Commission d'une décision, en fraction du capital : `c_q = Σ_ordres max(1 / R_c, τ |Δw_i|)`,
imputée à la première semaine qui suit, comme les frais de `simulate`. À R_c = ∞, c'est
exactement `simulate(fee=τ)`. Deux modes de comptage des ordres :

- `complet` : toutes les lignes où `|Δw_i| > 0` (chemin exact de `simulate`) ;
- `echanges` : les lignes qui entrent ou sortent du panier (achat initial compris), borne
  basse de ce que coûterait une bande qui saute les ajustements. Le chemin de rendement
  reste celui du rebalancement complet : approximation déclarée dans #30641.

    python league_commission_floor.py --traces-root <dossier des traces> --json mesure.json
"""

from __future__ import annotations

import argparse
import json
import math
import sys
from pathlib import Path

import numpy as np

import league_correlation as lc
import league_relegation as lr

SIZES = (3, 6, 10, 15, 20)
TAUS = (0.0005, 0.0010, 0.0020)
PRIMARY_TAU = 0.0010
RATIOS = (500, 1000, 2000, 5000, 10000, 20000, 50000, 100000, math.inf)
MODES = ("complet", "echanges")
TOLERANCE = 0.10
PRIMARY_M = 10
# Sous ce seuil, un écart de poids est un résidu d'arrondi, pas un ordre.
EPS = 1e-12
# Bornes de la bissection sur R_c (échelle logarithmique).
BRACKET = (50.0, 1e9)
BISECT_STEPS = 200


def order_sizes(drifted: np.ndarray, target: np.ndarray, mode: str) -> np.ndarray:
    """Tailles `|Δw|` des ordres d'une décision, en fraction du capital, selon le mode."""
    if mode not in MODES:
        raise ValueError(f"mode must be one of {MODES}, got {mode!r}")
    drifted = np.asarray(drifted, dtype=float)
    target = np.asarray(target, dtype=float)
    delta = np.abs(target - drifted)
    if mode == "complet":
        keep = delta > EPS
    else:
        held_before, held_after = drifted > EPS, target > EPS
        keep = (held_before != held_after) & (delta > EPS)
    return delta[keep]


def trim_sizes(drifted: np.ndarray, target: np.ndarray) -> np.ndarray:
    """Tailles des ajustements : lignes tenues avant et après la décision."""
    drifted = np.asarray(drifted, dtype=float)
    target = np.asarray(target, dtype=float)
    delta = np.abs(target - drifted)
    return delta[(drifted > EPS) & (target > EPS) & (delta > EPS)]


def commission(sizes: np.ndarray, ratio: float, tau: float) -> float:
    """`Σ max(1 / R_c, τ |Δw|)` sur les ordres donnés ; R_c = ∞ annule le plancher."""
    if not ratio > 0:
        raise ValueError(f"ratio must be > 0, got {ratio}")
    if tau < 0:
        raise ValueError(f"tau must be >= 0, got {tau}")
    floor = 0.0 if math.isinf(ratio) else 1.0 / ratio
    return float(np.maximum(floor, tau * np.asarray(sizes, dtype=float)).sum())


def charges(run: lr.Run, ratio: float, tau: float, mode: str) -> np.ndarray:
    """Commission de chaque décision d'un passage de `simulate`."""
    if not run.rebalances:
        raise ValueError("run has no rebalance record (league_relegation too old?)")
    return np.array([commission(order_sizes(w, t, mode), ratio, tau)
                     for w, t in run.rebalances])


def net_returns(run: lr.Run, ctx: lr.Context, cost: np.ndarray) -> np.ndarray:
    """Rendements hebdomadaires d'un passage sans frais (`fee=0`), une commission par
    décision imputée à la première semaine qui suit : `(1 − c)(1 + r) − 1`."""
    if len(cost) != len(ctx.decisions):
        raise ValueError(f"need one charge per decision ({len(ctx.decisions)}), got {len(cost)}")
    net = np.array(run.net, dtype=float)
    first = ctx.decisions[0]
    for d, c in zip(ctx.decisions, cost):
        i = d - first
        if i < net.size:
            net[i] = (1.0 - c) * (1.0 + net[i]) - 1.0
    return net


class Basket:
    """Un passage sans frais d'une règle, et ses rendements nets selon (R_c, τ, mode)."""

    def __init__(self, ctx: lr.Context, run: lr.Run):
        self.ctx, self.run = ctx, run
        self.years = run.net.size / 52.0

    def net(self, ratio: float, tau: float, mode: str) -> np.ndarray:
        return net_returns(self.run, self.ctx, charges(self.run, ratio, tau, mode))

    def annual(self, ratio: float, tau: float, mode: str) -> float:
        """Commission annuelle moyenne, en fraction du capital (décision initiale comprise,
        comme `cost_per_year` de `league_relegation.metrics`)."""
        return float(charges(self.run, ratio, tau, mode).sum()) / self.years

    def loss(self, ratio: float, tau: float, mode: str) -> float:
        """Sharpe perdu au seul surcoût du plancher : même mode, R_c = ∞ contre R_c."""
        return (lr.sharpe(self.net(math.inf, tau, mode))
                - lr.sharpe(self.net(ratio, tau, mode)))

    def orders(self, mode: str) -> np.ndarray:
        return np.array([order_sizes(w, t, mode).size for w, t in self.run.rebalances])

    def trims(self) -> np.ndarray:
        parts = [trim_sizes(w, t) for w, t in self.run.rebalances[1:]]
        return np.concatenate(parts) if parts else np.zeros(0)


def threshold(basket: Basket, tau: float, mode: str, tolerance: float = TOLERANCE,
              bracket=BRACKET, steps: int = BISECT_STEPS) -> float | None:
    """Plus petit R_c (continu, bissection logarithmique) où le plancher coûte au plus
    `tolerance` de Sharpe. None si la borne basse tient déjà la tolérance."""
    lo, hi = bracket
    if basket.loss(lo, tau, mode) <= tolerance:
        return None
    if basket.loss(hi, tau, mode) > tolerance:
        raise ValueError(f"loss still above {tolerance} at R_c = {hi:g}")
    for _ in range(steps):
        mid = math.sqrt(lo * hi)
        if basket.loss(mid, tau, mode) <= tolerance:
            hi = mid
        else:
            lo = mid
        if hi / lo - 1.0 < 1e-12:
            break
    return hi


def reading(ratio: float, r_complet: float | None, r_echanges: float | None) -> str:
    """Lecture pré-inscrite de #30641 pour un panier de dix lignes au taux principal."""
    tag = f"R_c = {_r(ratio)}"
    if r_complet is None or ratio >= r_complet:
        return f"PLANCHER NEGLIGEABLE A {tag}"
    if r_echanges is None or ratio >= r_echanges:
        return f"BANDE REQUISE A {tag}"
    return f"LIGNES TROP PETITES A {tag}"


def baskets(ctx: lr.Context, sizes=SIZES) -> dict[str, Basket]:
    """`releg_M` (T = 1, k = `swaps_for(M)`) pour chaque M admissible, puis `tout`."""
    n = len(ctx.panel.ids)
    out = {}
    for m in sizes:
        if 0 < m < n:
            out[f"releg_{m}"] = Basket(ctx, lr.simulate(ctx, "releg", size=m,
                                                        k=lr.swaps_for(m), tenure_min=1,
                                                        fee=0.0))
    out["tout"] = Basket(ctx, lr.simulate(ctx, "tout", fee=0.0))
    return out


def _quantiles(x: np.ndarray) -> dict:
    if x.size == 0:
        return {"n": 0, "median": None, "q05": None, "q95": None}
    return {"n": int(x.size), "median": float(np.median(x)),
            "q05": float(np.quantile(x, 0.05)), "q95": float(np.quantile(x, 0.95))}


def measure(returns: dict[str, dict[str, float]], taus=TAUS, primary_tau: float = PRIMARY_TAU,
            ratios=RATIOS, sizes=SIZES) -> dict:
    """Statistiques pré-inscrites 1 à 4 de #30641 sur le pool."""
    start, end, pool = lr.common_window(returns)
    panel = lr.build_panel(returns, pool, start, end)
    ctx = lr.make_context(panel)
    bask = baskets(ctx, sizes)
    res = {"window": [start, end], "pool": pool, "decisions": len(ctx.decisions),
           "first_decision": panel.weeks[ctx.decisions[0]],
           "eval_weeks": int(len(panel.weeks) - 1 - ctx.decisions[0]),
           "taus": list(taus), "primary_tau": primary_tau, "ratios": list(ratios),
           "rules": {}, "thresholds": {}}
    for name, b in bask.items():
        orders = {mode: b.orders(mode) for mode in MODES}
        prop = b.net(math.inf, primary_tau, "complet")
        entry = {"sharpe_gross": lr.sharpe(b.run.net),
                 "sharpe_prop": lr.sharpe(prop),
                 "vol_prop": float(np.std(prop, ddof=1) * math.sqrt(52)),
                 "orders_initial": int(orders["complet"][0]),
                 "orders_mean": {mode: float(orders[mode][1:].mean())
                                 if orders[mode].size > 1 else 0.0 for mode in MODES},
                 "orders_per_year": {mode: float(orders[mode].sum()) / b.years
                                     for mode in MODES},
                 "trims": _quantiles(b.trims()),
                 "annual": {}, "surcharge": {}, "loss": {}}
        for mode in MODES:
            base = b.annual(math.inf, primary_tau, mode)
            for ratio in ratios:
                a = b.annual(ratio, primary_tau, mode)
                entry["annual"][(mode, ratio)] = a
                entry["surcharge"][(mode, ratio)] = a - base
                entry["loss"][(mode, ratio)] = b.loss(ratio, primary_tau, mode)
        res["rules"][name] = entry
    key = f"releg_{PRIMARY_M}"
    if key in bask:
        b = bask[key]
        for tau in taus:
            for mode in MODES:
                r = threshold(b, tau, mode)
                res["thresholds"][(tau, mode)] = {
                    "r": r, "loss_at_r": b.loss(r, tau, mode) if r is not None else None}
        rule = res["rules"][key]
        res["grid_first"] = {mode: next((ratio for ratio in ratios
                                         if rule["loss"][(mode, ratio)] <= TOLERANCE + 1e-12),
                                        None) for mode in MODES}
        rc = res["thresholds"][(primary_tau, "complet")]["r"]
        re = res["thresholds"][(primary_tau, "echanges")]["r"]
        res["readings"] = {ratio: reading(ratio, rc, re) for ratio in ratios
                           if not math.isinf(ratio)}
    return res


def _r(ratio: float) -> str:
    return "∞" if math.isinf(ratio) else f"{ratio:g}"


def _thr(x: float | None) -> str:
    return f"< {BRACKET[0]:g}" if x is None else f"{x:.0f}"


def _pct(x: float, sign: bool = False) -> str:
    """Pourcentage à 3 chiffres significatifs : les petits surcoûts gardent leur ordre de
    grandeur au lieu de s'écraser sur deux décimales."""
    v = 100.0 * x
    plus = "+" if sign else ""
    if v == 0.0:
        return f"{plus}0%"
    if abs(v) < 0.001:  # sous le millième de point, .3g passerait en notation scientifique
        return f"{plus}< 0.001%" if v > 0 else "> -0.001%"
    return f"{v:+.3g}%" if sign else f"{v:.3g}%"


def report(res: dict) -> str:
    tau = res["primary_tau"]
    ratios = res["ratios"]
    lines = ["### Plancher de commission par ordre", "",
             f"Fenêtre commune : {res['window'][0]} -> {res['window'][1]} ; "
             f"{res['decisions']} décisions (première {res['first_decision']}) ; "
             f"{res['eval_weeks']} semaines évaluées ; pool de {len(res['pool'])} lignes ; "
             f"taux principal τ = {tau:.2%}.",
             "", "**1. Ordres par décision (`complet`) et taille des ajustements**", "",
             "| règle | ordres initiaux | ordres / décision `complet` | `echanges` | "
             "ordres / an `complet` | `echanges` | ajustements : n | médiane |Δw| | "
             "[5 % ; 95 %] |",
             "|---|---:|---:|---:|---:|---:|---:|---:|---|"]
    for name, e in res["rules"].items():
        t = e["trims"]
        tq = (f"{_pct(t['median'])} | [{_pct(t['q05'])} ; {_pct(t['q95'])}]"
              if t["n"] else "- | -")
        lines.append(f"| `{name}` | {e['orders_initial']} | {e['orders_mean']['complet']:.1f} | "
                     f"{e['orders_mean']['echanges']:.1f} | "
                     f"{e['orders_per_year']['complet']:.1f} | "
                     f"{e['orders_per_year']['echanges']:.1f} | {t['n']} | {tq} |")
    for mode in MODES:
        lines += ["", f"**2. Commission annuelle en % du capital, mode `{mode}`, τ = {tau:.2%}** "
                  "(surcoût du plancher entre parenthèses)", "",
                  "| règle | " + " | ".join(f"R_c = {_r(r)}" for r in ratios) + " |",
                  "|---|" + "---:|" * len(ratios)]
        for name, e in res["rules"].items():
            cells = []
            for r in ratios:
                a, s = e["annual"][(mode, r)], e["surcharge"][(mode, r)]
                cells.append(_pct(a) if math.isinf(r) else f"{_pct(a)} ({_pct(s, sign=True)})")
            lines.append(f"| `{name}` | " + " | ".join(cells) + " |")
    key = f"releg_{PRIMARY_M}"
    if "readings" in res:
        e = res["rules"][key]
        lines += ["", f"**3. `{key}` : Sharpe perdu au surcoût du plancher, τ = {tau:.2%}**", "",
                  f"Sharpe sans frais {e['sharpe_gross']:.2f} ; avec frais proportionnels seuls "
                  f"{e['sharpe_prop']:.2f} ; volatilité {e['vol_prop']:.1%}.", "",
                  "| R_c | commission `complet` | perte de Sharpe | commission `echanges` | "
                  "perte de Sharpe | lecture |", "|---:|---:|---:|---:|---:|---|"]
        for r in ratios:
            if math.isinf(r):
                continue
            lines.append(f"| {_r(r)} | {_pct(e['annual'][('complet', r)])} | "
                         f"{e['loss'][('complet', r)]:.3f} | {_pct(e['annual'][('echanges', r)])} | "
                         f"{e['loss'][('echanges', r)]:.3f} | {res['readings'][r]} |")
        th = res["thresholds"]
        gf = res["grid_first"]
        lines += ["", f"**R_c^10(`complet`) = {_thr(th[(tau, 'complet')]['r'])}** ; "
                  f"**R_c^10(`echanges`) = {_thr(th[(tau, 'echanges')]['r'])}** "
                  f"(valeurs continues, bissection) ; premier R_c de la grille qui tient la "
                  f"tolérance : `complet` {_r(gf['complet']) if gf['complet'] else 'aucun'}, "
                  f"`echanges` {_r(gf['echanges']) if gf['echanges'] else 'aucun'}.",
                  "", "**4. Sensibilité au taux : R_c^10 selon τ**", "",
                  "| τ | R_c^10 `complet` | R_c^10 `echanges` |", "|---:|---:|---:|"]
        for t in res["taus"]:
            lines.append(f"| {t:.2%} | {_thr(th[(t, 'complet')]['r'])} | "
                         f"{_thr(th[(t, 'echanges')]['r'])} |")
    return "\n".join(lines) + "\n"


def _jsonable(res: dict) -> dict:
    def one(x):
        return ("inf" if math.isinf(x) else f"{x:g}") if isinstance(x, float) else str(x)

    def key(k):
        return "|".join(one(x) for x in k) if isinstance(k, tuple) else one(k)

    def walk(x):
        if isinstance(x, dict):
            return {key(k): walk(v) for k, v in x.items()}
        if isinstance(x, (list, tuple)):
            return [walk(v) for v in x]
        if isinstance(x, float) and math.isinf(x):
            return "inf"
        return x
    return walk(res)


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
        args.json.write_text(json.dumps(_jsonable(res), indent=1, ensure_ascii=False) + "\n",
                             encoding="utf-8")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
