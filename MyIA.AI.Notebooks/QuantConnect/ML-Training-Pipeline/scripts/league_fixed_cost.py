"""Coût fixe d'un nœud par poche : combien de poches tenir (#30494, brique 7 de #19821).

#30405 a mesuré qu'un panier de dix poches à roulement trimestriel ne coûte pas de Sharpe
mesurable, frais proportionnels compris. Toute poche exécutée en continu paie en plus un
coût fixe annuel d'hébergement (un nœud par algorithme). À capital total donné, ce coût
pèse M fois plus lourd sur un panier de M poches. Ce script applique la mesure
pré-inscrite dans #30494 aux mêmes séries hebdomadaires que #30405.

Le capital total K s'exprime en multiples R = K / F du coût fixe annuel F d'un nœud :
aucun montant ni aucun tarif n'est lu ou écrit.

Règles comparées (codes du corps de #30494) :

- `hasard_M` : M poches tirées au hasard à la première décision puis gardées, parts égales
  remises à chaque trimestre (aucune sélection : la règle isole la diversification) ;
- `releg_M` : la règle `releg` de #30405 (`league_relegation.simulate`), T = 1.

Modes de coût fixe, imputé chaque semaine au rendement net du panier :

- `un-noeud-par-poche` : M / (52 R) ;
- `composite` : 1 / (52 R), un seul algorithme porte toutes les poches.

    python league_fixed_cost.py --traces-root <dossier des traces> --json mesure.json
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

SIZES = (1, 2, 3, 4, 5, 6, 8, 10, 12, 15, 20, 25, 29)
RELEG_SIZES = (3, 6, 10, 15, 20)
RATIOS = (10, 20, 50, 100, 200, 500, 1000, 2000, math.inf)
MODES = ("un-noeud-par-poche", "composite")
DRAWS = 2000
SEED = 0
PLATEAU = 0.90
TOLERANCE = 0.10
PRIMARY_M = 10
# Les 6 candidates crypto du pool (lecture secondaire pré-inscrite, cf. #30405).
CRYPTO = frozenset({"bitcoin-regime-gate", "ema-cross-crypto", "btc-eth-rotation",
                    "crypto-momentum-topn", "crypto-short-reversion", "btc-voltarget"})


def weekly_drag(size: int, ratio: float, mode: str) -> float:
    """Coût fixe hebdomadaire, en fraction du capital, d'un panier de `size` poches."""
    if mode not in MODES:
        raise ValueError(f"mode must be one of {MODES}, got {mode!r}")
    if size < 1:
        raise ValueError(f"size must be >= 1, got {size}")
    if not ratio > 0:
        raise ValueError(f"ratio must be > 0, got {ratio}")
    if math.isinf(ratio):
        return 0.0
    nodes = size if mode == MODES[0] else 1
    return nodes / (52.0 * ratio)


def annual_vol(rows: np.ndarray) -> np.ndarray:
    """Volatilité annualisée (√52) de chaque ligne de rendements hebdomadaires."""
    return np.asarray(rows, dtype=float).std(axis=-1, ddof=1) * math.sqrt(52)


def sharpe_loss(size: int, ratio: float, mode: str, vol: float) -> float:
    """Perte exacte de Sharpe due au coût fixe : il retranche une constante à chaque
    semaine sans changer l'écart-type, donc la perte vaut nœuds / (R σ annualisée)."""
    drag = weekly_drag(size, ratio, mode)
    return 0.0 if drag == 0.0 else drag * 52.0 / vol


def ratio_threshold(size: int, vol: float, tolerance: float = TOLERANCE) -> float:
    """Plus petit R où un panier de `size` poches, un nœud par poche, perd au plus
    `tolerance` de Sharpe : size / (R σ) <= tolerance."""
    if not vol > 0:
        raise ValueError(f"vol must be > 0, got {vol}")
    return size / (tolerance * vol)


def hold_returns(ctx: lr.Context, masks: np.ndarray, fee: float = lr.FEE) -> np.ndarray:
    """Rendements nets hebdomadaires de paniers tenus sans remplacement.

    `masks` (tirages x poches, booléens) désigne les poches de chaque panier. Même schéma
    que `league_relegation.simulate` : parts égales remises à chaque décision, frais
    `fee × Σ|w_cible − w_dérivé|` imputés à la première semaine qui suit, capitalisation
    de chaque poche entre deux décisions. Vectorisé sur les tirages.
    """
    panel, decisions = ctx.panel, ctx.decisions
    masks = np.asarray(masks, dtype=bool)
    if masks.ndim != 2 or masks.shape[1] != len(panel.ids):
        raise ValueError(f"masks must have shape (draws, {len(panel.ids)}), got {masks.shape}")
    counts = masks.sum(axis=1)
    if (counts == 0).any():
        raise ValueError("every basket needs at least one sleeve")
    target = masks / counts[:, None]
    weights = np.zeros_like(target)
    last = len(panel.weeks) - 1
    out = []
    for q, d in enumerate(decisions):
        charge = fee * np.abs(target - weights).sum(axis=1)
        weights = target.copy()
        stop = decisions[q + 1] if q + 1 < len(decisions) else last
        for t in range(d + 1, stop + 1):
            r = np.nan_to_num(panel.returns[t])
            gross = weights @ r
            out.append((1.0 - charge) * (1.0 + gross) - 1.0 if t == d + 1 else gross)
            weights = weights * (1.0 + r) / (1.0 + gross)[:, None]
    return np.stack(out, axis=1)


def random_masks(n: int, size: int, draws: int, rng: np.random.Generator) -> np.ndarray:
    """`draws` paniers de `size` poches tirées sans remise parmi `n` ; un seul panier
    quand `size` >= `n` (le pool entier)."""
    if size >= n:
        return np.ones((1, n), dtype=bool)
    masks = np.zeros((draws, n), dtype=bool)
    for i in range(draws):
        masks[i, rng.choice(n, size=size, replace=False)] = True
    return masks


def sizes_for(n: int, sizes=SIZES) -> list[int]:
    """Grille de M bornée au pool, le pool entier toujours compris."""
    return sorted({s for s in sizes if s < n} | {n})


def plateau_size(curve: dict[int, float], share: float = PLATEAU) -> int:
    """M_90 : plus petit M dont le gain de Sharpe médian sur M = 1 atteint `share` du gain
    du pool entier. Gain nul ou négatif : M = 1."""
    sizes = sorted(curve)
    full = curve[sizes[-1]] - curve[sizes[0]]
    if full <= 0:
        return sizes[0]
    return next(m for m in sizes if curve[m] - curve[sizes[0]] >= share * full)


def _q(x: np.ndarray, p: float) -> float:
    return float(np.quantile(x, p))


def diversification(ctx: lr.Context, sizes: list[int], draws: int, seed: int,
                    fee: float = lr.FEE, ratios=RATIOS) -> dict[int, dict]:
    """`hasard_M` pour chaque M : Sharpe et volatilité par tirage, puis Sharpe médian net
    du coût fixe pour chaque R et chaque mode (calculé sur les rendements nets)."""
    rng = np.random.default_rng(seed)
    n = len(ctx.panel.ids)
    out = {}
    for m in sizes:
        rets = hold_returns(ctx, random_masks(n, m, draws, rng), fee)
        s = lr._sharpe_rows(rets)
        vol = annual_vol(rets)
        net = {}
        for mode in MODES:
            for ratio in ratios:
                net[(mode, ratio)] = float(np.median(
                    lr._sharpe_rows(rets - weekly_drag(m, ratio, mode))))
        out[m] = {"draws": int(rets.shape[0]), "sharpe_median": float(np.median(s)),
                  "sharpe_q05": _q(s, 0.05), "sharpe_q95": _q(s, 0.95),
                  "vol_median": float(np.median(vol)), "net_median": net}
    return out


def relegation(ctx: lr.Context, sizes, fee: float = lr.FEE, ratios=RATIOS) -> dict[int, dict]:
    """`releg_M` (T = 1) pour chaque M : Sharpe brut de coût fixe, volatilité, Sharpe net
    pour chaque R et chaque mode."""
    n = len(ctx.panel.ids)
    out = {}
    for m in sizes:
        if not 0 < m < n:
            continue
        run = lr.simulate(ctx, "releg", size=m, k=lr.swaps_for(m), tenure_min=1, fee=fee)
        net = {(mode, ratio): lr.sharpe(run.net - weekly_drag(m, ratio, mode))
               for mode in MODES for ratio in ratios}
        out[m] = {"sharpe": lr.sharpe(run.net), "vol": float(annual_vol(run.net)),
                  "cagr": lr.metrics(run)["cagr"], "net": net}
    return out


def best_size(table: dict[int, dict], key: str, mode: str, ratio: float) -> tuple[int, float]:
    """M qui maximise le Sharpe net (`key` = 'net_median' ou 'net') pour (mode, R)."""
    m = max(sorted(table), key=lambda s: table[s][key][(mode, ratio)])
    return m, table[m][key][(mode, ratio)]


def reading(ratio: float, threshold: float) -> str:
    """Grille de lecture pré-inscrite pour un panier de dix poches."""
    shown = "inf" if math.isinf(ratio) else f"{ratio:g}"
    if ratio >= threshold:
        return f"UN NOEUD PAR POCHE TENABLE A R = {shown}"
    return f"COMPOSITE REQUIS A R = {shown}"


def measure(returns: dict[str, dict[str, float]], draws: int = DRAWS, seed: int = SEED,
            exclude=frozenset(), fee: float = lr.FEE, ratios=RATIOS,
            sizes=SIZES, releg_sizes=RELEG_SIZES) -> dict:
    """Statistiques pré-inscrites 1 à 4 de #30494 sur le pool (moins `exclude`)."""
    start, end, pool = lr.common_window(returns)
    pool = [p for p in pool if p not in exclude]
    panel = lr.build_panel(returns, pool, start, end)
    ctx = lr.make_context(panel)
    grid = sizes_for(len(pool), sizes)
    div = diversification(ctx, grid, draws, seed, fee, ratios)
    curve = {m: v["sharpe_median"] for m, v in div.items()}
    rel = relegation(ctx, releg_sizes, fee, ratios)
    res = {"window": [start, end], "pool": pool, "decisions": len(ctx.decisions),
           "first_decision": panel.weeks[ctx.decisions[0]],
           "eval_weeks": int(len(panel.weeks) - 1 - ctx.decisions[0]),
           "fee": fee, "draws": draws, "seed": seed, "sizes": grid,
           "diversification": div, "m90": plateau_size(curve), "relegation": rel,
           "best": {}, "composite_gap": {}}
    for ratio in ratios:
        row = {}
        for mode in MODES:
            row[mode] = {"hasard": best_size(div, "net_median", mode, ratio),
                         "releg": best_size(rel, "net", mode, ratio) if rel else None}
        res["best"][ratio] = row
        res["composite_gap"][ratio] = row[MODES[1]]["hasard"][1] - row[MODES[0]]["hasard"][1]
    if PRIMARY_M in rel:
        vol10 = rel[PRIMARY_M]["vol"]
        thr = ratio_threshold(PRIMARY_M, vol10)
        res["r10"] = thr
        res["r10_grid"] = next((r for r in ratios
                                if rel[PRIMARY_M]["sharpe"]
                                - rel[PRIMARY_M]["net"][(MODES[0], r)] <= TOLERANCE + 1e-12),
                               None)
        res["readings"] = {r: reading(r, thr) for r in ratios}
    return res


def _r(ratio: float) -> str:
    return "∞" if math.isinf(ratio) else f"{ratio:g}"


def report(res: dict, title: str = "Pool complet") -> str:
    div, rel = res["diversification"], res["relegation"]
    lines = [f"### {title}", "",
             f"Fenêtre commune : {res['window'][0]} -> {res['window'][1]} ; "
             f"{res['decisions']} décisions (première {res['first_decision']}) ; "
             f"{res['eval_weeks']} semaines évaluées ; pool de {len(res['pool'])} poches ; "
             f"frais {res['fee']:.2%} par côté ; {res['draws']} tirages, graine {res['seed']}.",
             "", "**1. Courbe de diversification (`hasard_M`, sans coût fixe)**", "",
             "| M | tirages | Sharpe médian | [5 % ; 95 %] | volatilité médiane | gain sur M = 1 |",
             "|---:|---:|---:|---|---:|---:|"]
    base = div[min(div)]["sharpe_median"]
    for m in sorted(div):
        v = div[m]
        lines.append(f"| {m} | {v['draws']} | {v['sharpe_median']:.2f} | "
                     f"[{v['sharpe_q05']:.2f} ; {v['sharpe_q95']:.2f}] | "
                     f"{v['vol_median']:.1%} | {v['sharpe_median'] - base:+.2f} |")
    lines += ["", f"**M_90 = {res['m90']}** (plus petit M qui capte 90 % du gain du pool entier).",
              "", "**2. Sharpe médian net de `hasard_M` selon R, un nœud par poche**", "",
              "| M | " + " | ".join(f"R = {_r(r)}" for r in res["best"]) + " |",
              "|---:|" + "---:|" * len(res["best"])]
    for m in sorted(div):
        lines.append(f"| {m} | " + " | ".join(
            f"{div[m]['net_median'][(MODES[0], r)]:.2f}" for r in res["best"]) + " |")
    lines += ["", "| R | M* un nœud par poche | Sharpe | M* composite | Sharpe | "
              "écart composite − un nœud par poche | M* releg (un nœud par poche) | Sharpe |",
              "|---:|---:|---:|---:|---:|---:|---:|---:|"]
    for r, row in res["best"].items():
        a, b, c = row[MODES[0]]["hasard"], row[MODES[1]]["hasard"], row[MODES[0]]["releg"]
        rel_txt = f"{c[0]} | {c[1]:.2f}" if c else "- | -"
        lines.append(f"| {_r(r)} | {a[0]} | {a[1]:.2f} | {b[0]} | {b[1]:.2f} | "
                     f"{res['composite_gap'][r]:+.2f} | {rel_txt} |")
    if rel:
        lines += ["", "**3. `releg_M` (T = 1), Sharpe net selon R, un nœud par poche**", "",
                  "| M | TCAC | volatilité | " + " | ".join(f"R = {_r(r)}" for r in res["best"])
                  + " |", "|---:|---:|---:|" + "---:|" * len(res["best"])]
        for m in sorted(rel):
            v = rel[m]
            lines.append(f"| {m} | {v['cagr']:.1%} | {v['vol']:.1%} | " + " | ".join(
                f"{v['net'][(MODES[0], r)]:.2f}" for r in res["best"]) + " |")
    if "r10" in res:
        lines += ["", f"**R_10 = {res['r10']:.0f}** (valeur continue, 10 / (0,10 × σ_10)) ; "
                  f"premier R de la grille qui tient la tolérance : {_r(res['r10_grid'])}."
                  if res["r10_grid"] is not None else
                  f"**R_10 = {res['r10']:.0f}** ; aucun R fini de la grille ne tient la tolérance.",
                  "", "Lecture pré-inscrite (panier de dix poches) :", ""]
        lines += [f"- {txt}" for txt in res["readings"].values()]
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
    ap.add_argument("--draws", type=int, default=DRAWS)
    ap.add_argument("--seed", type=int, default=SEED)
    args = ap.parse_args(argv)
    members = [m for m in lc.load_members(args.members)
               if m["role"] == "candidate" and m.get("kind", "qc") == "qc"]
    returns = {m["id"]: lc.member_returns(args.traces_root, m) for m in members}
    full = measure(returns, draws=args.draws, seed=args.seed)
    secondary = measure(returns, draws=args.draws, seed=args.seed, exclude=CRYPTO)
    sys.stdout.write(report(full) + "\n"
                     + report(secondary, "Lecture secondaire : sans les 6 poches crypto"))
    if args.json:
        args.json.write_text(json.dumps({"full": _jsonable(full),
                                         "sans_crypto": _jsonable(secondary)},
                                        indent=1, ensure_ascii=False) + "\n",
                             encoding="utf-8")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
