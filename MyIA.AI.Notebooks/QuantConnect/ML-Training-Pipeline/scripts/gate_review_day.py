"""Chance du jour de revue de BitcoinRegimeGate-QC (#31049).

La porte réévalue son régime une fois par semaine. Rien dans la règle ne désigne le lundi
plutôt qu'un autre jour : ce script mesure, sur les onze backtests pré-inscrits dans #31049,
la dispersion des résultats entre les cinq jours de revue possibles, l'effet d'une sortie
quotidienne vers SHY, et celui de tranches étalées (le capital coupé en cinq parts égales,
chacune revue un jour différent, sans rééquilibrage entre parts).

Bras attendus sous `--traces-root`, un dossier par bras avec `chart.json` (graphique
`shadow`, séries e0..e4) et, si présent, `backtest_raw.json` (statistiques d'exécution) :

- `w0` .. `w4` : revue hebdomadaire au j-ième jour de bourse de la semaine ;
- `x0` .. `x4` : même revue, plus la sortie quotidienne ;
- `d` : revue chaque jour de bourse.

Sharpe à taux sans risque nul, CAGR et pire baisse viennent de `strategy_metrics` (#19003),
sur les séances communes aux onze bras. Écart-type des cinq jours avec ddof = 1.

    python gate_review_day.py --traces-root <dossier des traces> [--json mesure.json]
"""

from __future__ import annotations

import argparse
import datetime as dt
import json
import statistics
import sys
from itertools import combinations
from pathlib import Path

import numpy as np

from shadow_replay import qc_daily_equity
from strategy_metrics import cagr_of_equity, max_drawdown_of_equity, sharpe

WEEKLY = tuple(f"w{j}" for j in range(5))
EXIT = tuple(f"x{j}" for j in range(5))
DAILY = "d"
ARMS = WEEKLY + EXIT + (DAILY,)
START_VALUE = 100000.0

# Seuils de lecture pré-inscrits (#31049).
H1_CAGR_RANGE = 0.02      # écart max - min du CAGR hebdo, en fraction par an
H2_MAXDD_GAIN = 0.01      # amélioration de la pire baisse du pire jour
H3_MEDIAN_GAP = 0.01      # distance du CAGR des tranches à la médiane


def years_between(first: str, last: str) -> float:
    return (dt.date.fromisoformat(last) - dt.date.fromisoformat(first)).days / 365.25


def curve_metrics(dates: list[str], equity) -> dict:
    """Sharpe, CAGR et pire baisse d'une courbe d'équité de clôture."""
    e = np.asarray(equity, dtype=float)
    if e.size < 3:
        raise ValueError("need at least three closes")
    r = e[1:] / e[:-1] - 1.0
    return {
        "sessions": int(r.size),
        "start": dates[0],
        "end": dates[-1],
        "sharpe": float(sharpe(r)),
        "cagr": cagr_of_equity(e, years_between(dates[0], dates[-1])),
        "max_drawdown": max_drawdown_of_equity(e),
    }


def align(curves: dict[str, tuple[list[str], list[float]]]) -> tuple[list[str], dict[str, np.ndarray]]:
    """Restreint chaque courbe aux séances communes à toutes."""
    common = sorted(set.intersection(*(set(d) for d, _ in curves.values())))
    if len(common) < 3:
        raise ValueError("fewer than three common sessions")
    out = {}
    for arm, (dates, values) in curves.items():
        by_date = dict(zip(dates, values))
        out[arm] = np.array([by_date[d] for d in common], dtype=float)
    return common, out


def tranche(equities: list[np.ndarray]) -> np.ndarray:
    """Parts égales au départ, sans rééquilibrage : moyenne des courbes normalisées."""
    return np.mean([e / e[0] for e in equities], axis=0)


def family_stats(per_arm: dict[str, dict]) -> dict:
    """Écart max - min, écart-type (ddof = 1), médiane et extrêmes de chaque métrique."""
    out = {}
    for key in ("cagr", "sharpe", "max_drawdown"):
        vals = [m[key] for m in per_arm.values()]
        out[key] = {
            "min": min(vals), "max": max(vals), "range": max(vals) - min(vals),
            "stdev": statistics.stdev(vals), "median": statistics.median(vals),
        }
    out["worst_cagr_arm"] = min(per_arm, key=lambda a: per_arm[a]["cagr"])
    # Pire baisse du pire jour : la plus profonde des pires baisses de la famille.
    out["worst_maxdd_arm"] = min(per_arm, key=lambda a: per_arm[a]["max_drawdown"])
    return out


def min_pairwise_corr(equities: dict[str, np.ndarray]) -> tuple[float, tuple[str, str]]:
    rets = {a: e[1:] / e[:-1] - 1.0 for a, e in equities.items()}
    best = None
    for a, b in combinations(sorted(rets), 2):
        c = float(np.corrcoef(rets[a], rets[b])[0, 1])
        if best is None or c < best[0]:
            best = (c, (a, b))
    return best


def read_runtime(arm_dir: Path) -> dict:
    """Bascules, sorties quotidiennes et frais (fraction du capital de départ), si lus."""
    raw_file = arm_dir / "backtest_raw.json"
    if not raw_file.exists():
        return {}
    raw = json.loads(raw_file.read_text(encoding="utf-8"))
    rt = (raw.get("backtest") or raw).get("runtimeStatistics") or {}
    out = {}
    if "Target switches" in rt:
        out["switches"] = int(rt["Target switches"])
    if "Daily exits" in rt:
        out["daily_exits"] = int(rt["Daily exits"])
    if "Fees" in rt:
        out["fees"] = abs(float(rt["Fees"].replace("$", "").replace(",", ""))) / START_VALUE
    return out


def verdicts(weekly: dict, exits: dict, tr_weekly: dict) -> dict:
    """Grille de lecture pré-inscrite de #31049 (descriptive, aucune p-valeur)."""
    h1 = ("CHANCE DU JOUR SENSIBLE" if weekly["cagr"]["range"] >= H1_CAGR_RANGE
          else "CHANCE DU JOUR FAIBLE")
    narrower = exits["cagr"]["range"] < weekly["cagr"]["range"]
    better_dd = exits["max_drawdown"]["min"] - weekly["max_drawdown"]["min"] >= H2_MAXDD_GAIN
    h2 = ("SORTIE QUOTIDIENNE RESSERRE" if narrower and better_dd
          else "PARTIEL" if narrower or better_dd else "SORTIE SANS EFFET")
    h3_ok = (tr_weekly["max_drawdown"] > weekly["max_drawdown"]["min"]
             and abs(tr_weekly["cagr"] - weekly["cagr"]["median"]) < H3_MEDIAN_GAP)
    h3 = "TRANCHES A LA MEDIANE" if h3_ok else "ECART DECRIT"
    return {"H1": h1, "H2": h2, "H2_narrower": narrower, "H2_better_maxdd": better_dd, "H3": h3}


def measure(traces_root: Path) -> dict:
    curves = {}
    for arm in ARMS:
        chart = json.loads((traces_root / arm / "chart.json").read_text(encoding="utf-8"))
        curves[arm] = qc_daily_equity(chart)
    dates, eq = align(curves)
    per_arm = {arm: {**curve_metrics(dates, eq[arm]), **read_runtime(traces_root / arm)}
               for arm in ARMS}
    years = years_between(dates[0], dates[-1])
    for m in per_arm.values():
        if "switches" in m:
            m["switches_per_year"] = m["switches"] / years
    weekly = family_stats({a: per_arm[a] for a in WEEKLY})
    exits = family_stats({a: per_arm[a] for a in EXIT})
    tr_w = curve_metrics(dates, tranche([eq[a] for a in WEEKLY]))
    tr_x = curve_metrics(dates, tranche([eq[a] for a in EXIT]))
    corr, pair = min_pairwise_corr({a: eq[a] for a in WEEKLY})
    return {
        "window": {"start": dates[0], "end": dates[-1], "sessions": len(dates) - 1},
        "arms": per_arm,
        "weekly": weekly,
        "weekly_exit": exits,
        "tranche_weekly": tr_w,
        "tranche_weekly_exit": tr_x,
        "min_corr_weekly": {"value": corr, "pair": list(pair)},
        "verdicts": verdicts(weekly, exits, tr_w),
    }


def _pct(x: float) -> str:
    return f"{100 * x:.2f} %"


def table(res: dict) -> str:
    lines = ["| Bras | Sharpe | CAGR | Pire baisse | Bascules/an | Frais |",
             "|---|---|---|---|---|---|"]
    for arm, m in res["arms"].items():
        spy = f"{m['switches_per_year']:.1f}" if "switches_per_year" in m else "-"
        fees = _pct(m["fees"]) if "fees" in m else "-"
        lines.append(f"| `{arm}` | {m['sharpe']:.3f} | {_pct(m['cagr'])} | "
                     f"{_pct(m['max_drawdown'])} | {spy} | {fees} |")
    for name in ("tranche_weekly", "tranche_weekly_exit"):
        m = res[name]
        lines.append(f"| {name} | {m['sharpe']:.3f} | {_pct(m['cagr'])} | "
                     f"{_pct(m['max_drawdown'])} | - | - |")
    return "\n".join(lines)


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--traces-root", type=Path, required=True)
    ap.add_argument("--json", type=Path)
    args = ap.parse_args(argv)
    res = measure(args.traces_root)
    print(table(res))
    for fam in ("weekly", "weekly_exit"):
        f = res[fam]
        print(f"{fam}: CAGR ecart {_pct(f['cagr']['range'])} (sd {_pct(f['cagr']['stdev'])}), "
              f"Sharpe ecart {f['sharpe']['range']:.3f}, pire baisse ecart "
              f"{_pct(f['max_drawdown']['range'])}, pire jour CAGR {f['worst_cagr_arm']}, "
              f"pire baisse la plus profonde {f['worst_maxdd_arm']}")
    print(f"correlation min hebdo : {res['min_corr_weekly']['value']:.3f} "
          f"{res['min_corr_weekly']['pair']}")
    print("verdicts :", json.dumps(res["verdicts"], ensure_ascii=False))
    if args.json:
        args.json.write_text(json.dumps(res, indent=2, ensure_ascii=False), encoding="utf-8")
    return 0


if __name__ == "__main__":
    sys.exit(main())
