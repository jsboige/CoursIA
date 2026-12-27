"""Plafond de position dans la bande de rebalancement (#31105, brique 9 de #19821).

Suite de #30699 (`league_band`). Sur la fenêtre de #30930, la grille pré-inscrite retenait
β = ∞, qui ne réajuste jamais une ligne tenue : une ligne y montait jusqu'à 88,5 % du
panier. Ce script ajoute un plafond κ (multiples de 1/M) : à chaque décision, une ligne
tenue dans la bande mais au-dessus de κ/M revient à 1/M (`league_band.execute(cap=κ)`).

Statistiques pré-inscrites dans #31105 :

1. table (β, κ) : ordres par an, coût de dérive, perte L à R_c = 1 000, poids maximal,
   part des lignes tenues ramenées par le plafond ;
2. contrôle positif : κ = ∞ redonne `league_band.run_band` à l'identique, et les valeurs
   relevées sur `main` avant la mesure ;
3. H1 : C = (β = ∞, κ = 2) contre S = (β = 0,5, κ = ∞) sur `releg_10`, rendements nets à
   R_c = 1 000, bootstrap apparié par blocs de la différence de Sharpe ;
4. H2 : poids maximal de C ≤ 0,35 ;
5. témoin négatif : autant de lignes réajustées que le plafond en ramène, tirées au hasard.

Le capital s'exprime en multiples R_c du minimum par ordre ; aucun montant ni aucun tarif
n'est lu ou écrit.

    python league_band_cap.py --traces-root <dossier des traces> --json mesure.json
"""

from __future__ import annotations

import argparse
import json
import math
import sys
from pathlib import Path

import numpy as np

import league_band as lb
import league_commission_floor as cf
import league_correlation as lc
import league_relegation as lr

BETAS = (0.2, 0.3, 0.5, 1.0, math.inf)
KAPPAS = (1.5, 2.0, 3.0, math.inf)
SIZES = (10,)
PRIMARY = "releg_10"
CENTRAL_R = lb.CENTRAL_R
CANDIDATE = (math.inf, 2.0)  # C : courir sous plafond
REFERENCE = (0.5, math.inf)  # S : bande symétrique bornée de #30930
MAX_WEIGHT_H2 = 0.35
DRAWS = 200
SEED = 30699
# Relevé sur `main` avant la mesure (fenêtre 2018-05-11 -> 2026-06-26, 28 décisions) :
# (ordres par an, coût de dérive, poids maximal) arrondis comme dans l'issue.
CONTROL = {math.inf: (16.8, -0.131, 0.885), 0.5: (18.8, -0.029, 0.276)}


def h1_reading(ci95: list[float]) -> str:
    """Lecture pré-inscrite de H1 d'après l'IC95 de Sharpe(C) − Sharpe(S)."""
    lo, hi = ci95
    if lo > 0:
        return "COURIR SOUS PLAFOND"
    if hi < 0:
        return "BANDE BORNEE"
    return "INDISTINCT"


def h2_reading(max_weight: float, limit: float = MAX_WEIGHT_H2) -> str:
    """Lecture pré-inscrite de H2 : le plafond retire-t-il la concentration ?"""
    return "PLAFOND TIENT" if max_weight <= limit else "PLAFOND FUIT"


def cell(run: lb.BandRun, ctx: lr.Context, ref: float, gross0: float, tau: float,
         ratios) -> dict:
    """Statistique 1 pour un chemin (β, κ)."""
    years = run.net.size / 52.0
    held = sum(run.held[1:])
    return {
        "orders_per_year": sum(o.size for o in run.orders) / years,
        "drift_cost": gross0 - lr.sharpe(run.net),
        "max_weight": run.max_weight,
        "capped_share": sum(run.capped[1:]) / held if held else 0.0,
        "skipped_share": sum(run.skipped[1:]) / held if held else 0.0,
        "fallbacks": run.fallbacks,
        "loss": {r: ref - lr.sharpe(lb.net(run, ctx, r, tau)) for r in ratios},
    }


def measure(returns: dict[str, dict[str, float]], betas=BETAS, kappas=KAPPAS,
            ratios=lb.RATIOS, tau: float = lb.PRIMARY_TAU, sizes=SIZES,
            draws: int = DRAWS, seed: int = SEED, boot_draws: int = lr.BOOT_DRAWS,
            control: dict | None = None) -> dict:
    """Statistiques pré-inscrites 1 à 5 de #31105."""
    control = CONTROL if control is None else control
    start, end, pool = lr.common_window(returns)
    panel = lr.build_panel(returns, pool, start, end)
    ctx = lr.make_context(panel)
    res = {"window": [start, end], "pool": pool, "decisions": len(ctx.decisions),
           "first_decision": panel.weeks[ctx.decisions[0]],
           "eval_weeks": int(len(panel.weeks) - 1 - ctx.decisions[0]), "tau": tau,
           "betas": list(betas), "kappas": list(kappas), "ratios": list(ratios),
           "central_ratio": CENTRAL_R, "rules": {}}
    paths = {}
    for name, base in lb.base_runs(ctx, sizes).items():
        full = lb.run_band(ctx, base, 0.0)
        ref = lr.sharpe(lb.net(full, ctx, math.inf, tau))
        gross0 = lr.sharpe(full.net)
        entry = {"sharpe_ref": ref, "sharpe_gross": gross0, "cells": {}, "identity": True}
        for b in betas:
            band_only = lb.run_band(ctx, base, b)
            for k in kappas:
                run = lb.run_band(ctx, base, b, cap=k)
                paths[(name, b, k)] = (base, run)
                entry["cells"][(b, k)] = cell(run, ctx, ref, gross0, tau, ratios)
                if math.isinf(k) and not np.array_equal(run.net, band_only.net):
                    entry["identity"] = False
        res["rules"][name] = entry
    if PRIMARY not in res["rules"]:
        return res
    e = res["rules"][PRIMARY]
    # 2. Contrôle positif : valeurs relevées sur `main` avant la mesure.
    checks = {}
    for b, (orders, drift, weight) in control.items():
        c = e["cells"].get((b, math.inf))
        if c is None:
            continue
        got = (round(c["orders_per_year"], 1), round(c["drift_cost"], 3),
               round(c["max_weight"], 3))
        checks[b] = {"expected": [orders, drift, weight], "got": list(got),
                     "ok": got == (orders, drift, weight)}
    res["control"] = {"identity": all(r["identity"] for r in res["rules"].values()),
                      "values": checks,
                      "ok": all(r["identity"] for r in res["rules"].values())
                      and all(v["ok"] for v in checks.values())}
    # 3. H1 : C contre S, rendements nets à R_c = 1 000.
    _, run_c = paths[(PRIMARY, *CANDIDATE)]
    _, run_s = paths[(PRIMARY, *REFERENCE)]
    net_c = lb.net(run_c, ctx, CENTRAL_R, tau)
    net_s = lb.net(run_s, ctx, CENTRAL_R, tau)
    boot = lr.bootstrap_sharpe_diff(net_c, net_s, draws=boot_draws)
    res["h1"] = {**boot, "sharpe_c": lr.sharpe(net_c), "sharpe_s": lr.sharpe(net_s),
                 "reading": h1_reading(boot["ci95"])}
    # 4. H2 : poids maximal de C.
    c_cell = e["cells"][CANDIDATE]
    res["h2"] = {"max_weight": c_cell["max_weight"], "limit": MAX_WEIGHT_H2,
                 "reading": h2_reading(c_cell["max_weight"])}
    # 5. Témoin négatif : mêmes nombres de lignes réajustées, tirées au hasard.
    base_c, _ = paths[(PRIMARY, *CANDIDATE)]
    w = lb.witness(ctx, base_c, run_c, e["sharpe_ref"], c_cell["loss"][CENTRAL_R], tau,
                   CANDIDATE[0], draws, seed)
    w["kappa"] = CANDIDATE[1]
    w["capped_total"] = int(sum(run_c.capped))
    res["witness"] = w
    return res


def _k(kappa: float) -> str:
    return "∞" if math.isinf(kappa) else f"{kappa:g}"


def report(res: dict) -> str:
    betas, kappas = res["betas"], res["kappas"]
    lines = ["### Plafond de position dans la bande de rebalancement", "",
             f"Fenêtre commune : {res['window'][0]} -> {res['window'][1]} ; "
             f"{res['decisions']} décisions (première {res['first_decision']}) ; "
             f"{res['eval_weeks']} semaines évaluées ; pool de {len(res['pool'])} lignes ; "
             f"taux principal τ = {res['tau']:.2%} ; R_c central = {res['central_ratio']:g}."]
    for name, e in res["rules"].items():
        lines += ["", f"**1. `{name}`** (Sharpe de référence {e['sharpe_ref']:.3f}) — "
                  "ordres par an / coût de dérive / L à R_c central / poids maximal / "
                  "part ramenée par le plafond", "",
                  "| β \\ κ | " + " | ".join(f"κ = {_k(k)}" for k in kappas) + " |",
                  "|---|" + "---|" * len(kappas)]
        for b in betas:
            cells = []
            for k in kappas:
                c = e["cells"][(b, k)]
                cells.append(f"{c['orders_per_year']:.1f} / {c['drift_cost']:+.3f} / "
                             f"{c['loss'][res['central_ratio']]:+.3f} / "
                             f"{c['max_weight']:.3f} / {c['capped_share']:.0%}")
            lines.append(f"| β = {lb._b(b)} | " + " | ".join(cells) + " |")
    if "control" not in res:
        return "\n".join(lines) + "\n"
    ctl = res["control"]
    lines += ["", "**2. Contrôle positif** : κ = ∞ "
              + ("redonne" if ctl["identity"] else "NE REDONNE PAS")
              + " `league_band.run_band` à l'identique."]
    for b, v in ctl["values"].items():
        lines.append(f"- β = {lb._b(b)} : attendu {v['expected']}, obtenu {v['got']} — "
                     + ("conforme" if v["ok"] else "ECART"))
    if not ctl["ok"]:
        lines += ["", "CONTROLE EN ECHEC : la lecture s'arrête ici."]
        return "\n".join(lines) + "\n"
    h1 = res["h1"]
    lines += ["", f"**3. H1** : C = (β = ∞, κ = 2) contre S = (β = 0,5, κ = ∞), `{PRIMARY}`, "
              f"R_c = {res['central_ratio']:g}. Sharpe net C {h1['sharpe_c']:.3f}, "
              f"S {h1['sharpe_s']:.3f} ; différence {h1['observed']:+.3f}, IC95 "
              f"[{h1['ci95'][0]:+.3f} ; {h1['ci95'][1]:+.3f}], p unilatéral "
              f"{h1['p_one_sided']:.3f}. Lecture : **{h1['reading']}**."]
    h2 = res["h2"]
    lines += ["", f"**4. H2** : poids maximal de C {h2['max_weight']:.3f} (seuil "
              f"{h2['limit']:.2f}). Lecture : **{h2['reading']}**."]
    w = res["witness"]
    lines += ["", f"**5. Témoin négatif** (κ = {_k(w['kappa'])}, {w['capped_total']} lignes "
              "ramenées au total) " + lb._witness_line(w)]
    return "\n".join(lines) + "\n"


def _jsonable(obj):
    if isinstance(obj, dict):
        return {(",".join(_jsonable_key(x) for x in k) if isinstance(k, tuple)
                 else _jsonable_key(k)): _jsonable(v) for k, v in obj.items()}
    if isinstance(obj, (list, tuple)):
        return [_jsonable(v) for v in obj]
    if isinstance(obj, float) and math.isinf(obj):
        return "inf"
    if isinstance(obj, (np.floating, np.integer, np.bool_)):
        return obj.item()
    return obj


def _jsonable_key(k) -> str:
    if isinstance(k, float) and math.isinf(k):
        return "inf"
    return str(k)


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
    return 0 if res.get("control", {}).get("ok", True) else 3


if __name__ == "__main__":
    raise SystemExit(main())
