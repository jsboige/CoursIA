"""Variantes « actions seules » des poches R2 de la ligue face au panier figé (#31438).

La mesure de routabilité (#31400, `league_routability.py`) range trois poches en R2
adaptable : elles mêlent actions US et ETF US, et la jambe ETF est fermée à l'achat pour un
particulier de l'Union européenne. Ce module place, pour chacune, la variante où seule la
jambe actions reste face au panier de référence, avec les instruments de #31400 et rien
d'autre :

- séries hebdomadaires de `league_correlation.member_returns`, fenêtre commune et panel de
  `league_relegation` (`common_window`, `build_panel`, `scores_at`, `sharpe`) ;
- panier de référence **figé** : la sortie de `league_relegation.decide` au 2026-06-26
  (`FROZEN_WEEK`, `FROZEN_BASKET`). Le module la recalcule et refuse toute dérive, plutôt
  que de comparer les variantes à un panier qui aurait changé depuis la pré-inscription ;
- corrélations de `league_routability` (`basket_correlation`, `pearson_common`,
  `threshold_position`), même règle de couverture (`MIN_CORR_COVERAGE`).

Pour chaque variante : Sharpe de fenêtre, Sharpe 52 semaines à la dernière semaine, pire
baisse et rendement annualisé de la série composée ; corrélation moyenne et maximale au
panier, le parent exclu, avec la couverture des paires ; corrélation au parent ; écart de
Sharpe de fenêtre variante - parent, descriptif.

**Poids plein contre espèces.** Les backtests des variantes donnent tout le capital à la
jambe actions. La variante « jambe actions à son poids d'origine, reste en espèces » a les
rendements hebdomadaires multipliés par ce poids (`stock_weight`), à la dérive entre deux
rééquilibrages près : même Sharpe, même corrélation. Son rendement annualisé et sa pire
baisse sont calculés sur la série ainsi réduite et rendus sous la clé `deduced`, jamais
présentés comme mesurés.

**Doute de fin de trace.** Une variante peut porter `end_doubt` : la date d'une séance dont
la publication n'a pas été établie. Si cette date tombe après la fin de la fenêtre
commune, aucune semaine mesurée n'en dépend, et la ligne le dit ; si elle tombe dedans, la
recevabilité est retenue (`withheld`).

Lecture pré-inscrite (#31438) : challenger recevable si la corrélation maximale au panier
est au plus 0,7 sur couverture complète des paires. Aucune ligne ne vaut décision d'entrée.

Usage :

    python league_r2_variants.py --traces-root <traces> [--json mesure.json]
"""

from __future__ import annotations

import argparse
import json
import re
import sys
from pathlib import Path

import numpy as np

import league_correlation as lc
import league_relegation as lr
import league_routability as rt

FROZEN_WEEK = "2026-06-26"
FROZEN_BASKET = (
    "adaptive-momentum-775", "adaptiveweights", "capm-alpha-ranking", "dynamicvix",
    "famafrench-allweather", "four-sleeve-774", "longshortharvest", "momentumregime",
    "vol-ensemble-conservative", "voltarget-momentum",
)
VARIANTS = (
    {"id": "four-sleeve-774-stocks", "parent": "four-sleeve-774",
     "trace": "31438-r2-stock-variants/fs774-final", "stock_weight": 0.85,
     "params": "sleeve=123"},
    {"id": "trendweather-pit-stocks", "parent": "trendweather-pit",
     "trace": "31438-r2-stock-variants/trendweather-stocks", "stock_weight": 0.75,
     "params": "universe=pit, trend_alloc=1.0", "end_doubt": "2026-09-25"},
    {"id": "adaptive-momentum-775-stocks", "parent": "adaptive-momentum-775",
     "trace": "20168-adaptive-momentum-775/stock", "stock_weight": 0.55,
     "params": "layout=775, sleeve=stock"},
)
LOG_FILE = "logs.txt"
TBILL = re.compile(r"\btbill=([0-9]*\.?[0-9]+)")
LOG_DATE = re.compile(r"\b(\d{4}-\d{2}-\d{2})\b")


def annual_return(x) -> float:
    """Rendement annualisé de la série composée des rendements hebdomadaires `x`."""
    x = np.asarray(x, dtype=float)
    if x.size == 0:
        return 0.0
    growth = float(np.prod(1.0 + x))
    return growth ** (52.0 / x.size) - 1.0


def tbill_share(path: Path, start: str | None = None, end: str | None = None) -> dict | None:
    """Part moyenne laissée aux bons du Trésor, lue sur les lignes `tbill=` du journal.

    Chaque ligne datée est un rééquilibrage, en vigueur jusqu'au suivant. Avec `start` et
    `end`, seuls comptent les rééquilibrages en vigueur dans la fenêtre : le dernier daté au
    plus tard `start`, puis ceux jusqu'à `end`. Rend `None` si le journal est absent ou ne
    porte aucune ligne retenue : la part n'est alors pas relevée.
    """
    if not path.is_file():
        return None
    entries = []
    for line in path.read_text(encoding="utf-8").splitlines():
        m, d = TBILL.search(line), LOG_DATE.search(line)
        if m and d:
            entries.append((d.group(1), float(m.group(1))))
    entries.sort()
    if end is not None:
        entries = [e for e in entries if e[0] <= end]
    if start is not None:
        before = [e for e in entries if e[0] <= start]
        cut = before[-1][0] if before else start
        entries = [e for e in entries if e[0] >= cut]
    if not entries:
        return None
    values = [v for _, v in entries]
    return {"mean": float(np.mean(values)), "n": len(values),
            "first": entries[0][0], "last": entries[-1][0]}


def check_variants(variants: tuple[dict, ...] | list[dict]) -> None:
    """Identifiants uniques, poids dans ]0, 1], champs obligatoires présents."""
    ids = [v["id"] for v in variants]
    if len(set(ids)) != len(ids):
        raise ValueError("duplicate variant id")
    for v in variants:
        for key in ("id", "parent", "trace", "stock_weight"):
            if key not in v:
                raise ValueError(f"variant {v.get('id')}: missing {key}")
        if not 0 < float(v["stock_weight"]) <= 1:
            raise ValueError(f"variant {v['id']}: stock_weight must be in ]0, 1]")


def measure(returns: dict[str, dict[str, float]], variant_returns: dict[str, dict[str, float]],
            variants: tuple[dict, ...] | list[dict], size: int = lr.PRIMARY_M,
            frozen: tuple[str, tuple[str, ...]] = (FROZEN_WEEK, FROZEN_BASKET),
            tbill: dict[str, dict | None] | None = None) -> dict:
    """Mesure chaque variante face au panier figé et à son parent."""
    check_variants(variants)
    clash = set(variant_returns) & set(returns)
    if clash:
        raise ValueError(f"variant ids collide with league members: {sorted(clash)}")
    start, end, pool = lr.common_window(returns)
    panel = lr.build_panel(returns, pool, start, end)
    basket = tuple(sorted(lr.decide(panel, size=size)["holdings"]))
    week = panel.weeks[-1]
    if (week, basket) != (frozen[0], tuple(sorted(frozen[1]))):
        raise ValueError(f"reference basket drifted: decide at {week} gives {list(basket)}, "
                         f"pre-registered {frozen[0]} {sorted(frozen[1])}")
    vids = [v["id"] for v in variants]
    for v in variants:
        if v["parent"] not in pool:
            raise ValueError(f"variant {v['id']}: parent {v['parent']} is not in the pool")
        series = variant_returns.get(v["id"])
        if not series or min(series) > start or max(series) < end:
            span = f"{min(series)} -> {max(series)}" if series else "empty"
            raise ValueError(f"variant {v['id']}: series ({span}) does not cover the common "
                             f"window {start} -> {end}")
    every = {**returns, **variant_returns}
    ext = lr.build_panel(every, pool + vids, start, end)
    score52 = lr.scores_at(ext, len(ext.weeks) - 1)
    window = ext.returns[ext.window_start:]
    col = {member: window[:, j] for j, member in enumerate(ext.ids)}
    rows = []
    for v in variants:
        vid, parent, w = v["id"], v["parent"], float(v["stock_weight"])
        others = [b for b in basket if b != parent]
        corr = rt.basket_correlation(every, vid, others, start, end)
        rho_parent, n_parent = rt.pearson_common(every[vid], every[parent], start, end)
        sharpe_v, sharpe_p = lr.sharpe(col[vid]), lr.sharpe(col[parent])
        doubt = v.get("end_doubt")
        withheld = doubt is not None and doubt <= end
        proven = (corr["max"] is not None and corr["max"] <= lc.ENTRY_MAX_CORR
                  and corr["coverage"] is not None and corr["coverage"] >= rt.MIN_CORR_COVERAGE)
        rows.append({
            "id": vid, "parent": parent, "params": v.get("params", ""), "trace": v["trace"],
            "parent_in_basket": parent in basket, "missing_weeks": ext.missing[vid],
            "sharpe_window": sharpe_v, "sharpe_52w": score52[vid],
            "max_drawdown": rt.max_drawdown(col[vid]), "annual_return": annual_return(col[vid]),
            "parent_sharpe_window": sharpe_p, "parent_sharpe_52w": score52[parent],
            "parent_max_drawdown": rt.max_drawdown(col[parent]),
            "sharpe_gap": sharpe_v - sharpe_p,
            "corr_parent": rho_parent, "corr_parent_weeks": n_parent,
            "corr_mean": corr["mean"], "corr_max": corr["max"], "corr_argmax": corr["argmax"],
            "corr_n": corr["n"], "corr_total": corr["total"], "corr_coverage": corr["coverage"],
            "corr_unmeasured": corr["unmeasured"],
            "position": rt.threshold_position(corr["max"], n=corr["n"], total=corr["total"]),
            "end_doubt": doubt, "withheld": withheld,
            "receivable": None if withheld else proven,
            "deduced": {"stock_weight": w, "annual_return": annual_return(w * col[vid]),
                        "max_drawdown": rt.max_drawdown(w * col[vid])},
            "tbill_share": (tbill or {}).get(vid),
        })
    return {"window": {"start": start, "end": end, "weeks": int(window.shape[0])},
            "basket_week": week, "basket": list(basket), "size": size,
            "threshold": lc.ENTRY_MAX_CORR, "min_coverage": rt.MIN_CORR_COVERAGE,
            "rows": rows}


def _pct(v: float | None) -> str:
    return "-" if v is None else f"{100 * v:.1f}%"


def _num(v: float | None, fmt: str = "+.2f") -> str:
    return "-" if v is None else format(v, fmt)


def report(res: dict) -> str:
    w = res["window"]
    lines = [
        f"Fenêtre commune {w['start']} -> {w['end']} ({w['weeks']} semaines) ; panier figé "
        f"`decide` au {res['basket_week']} (M = {res['size']}), parent exclu de sa propre "
        f"comparaison.", "",
        "| Variante | Sharpe fenêtre | Sharpe parent | Écart | Sharpe 52 sem. | Pire baisse "
        "| Rendement annualisé | Corr. parent | Corr. moy. panier | Corr. max. panier (poche) "
        "| Paires | Seuil | Recevable |",
        "|---|---:|---:|---:|---:|---:|---:|---:|---:|---|---:|---|---|",
    ]
    for r in res["rows"]:
        if r["withheld"]:
            verdict = f"retenue (doute du {r['end_doubt']})"
        else:
            verdict = "oui" if r["receivable"] else "non"
        lines.append(
            f"| `{r['id']}` | {r['sharpe_window']:.2f} | {r['parent_sharpe_window']:.2f} "
            f"| {r['sharpe_gap']:+.2f} | {r['sharpe_52w']:+.2f} | {_pct(r['max_drawdown'])} "
            f"| {_pct(r['annual_return'])} | {_num(r['corr_parent'])} | {_num(r['corr_mean'])} "
            f"| {_num(r['corr_max'])} (`{r['corr_argmax']}`) | {r['corr_n']}/{r['corr_total']} "
            f"| {r['position']} | {verdict} |")
    lines += ["", "Variante au poids d'origine, reste en espèces (valeurs **déduites** de la "
              "série réduite, non mesurées) :", "",
              "| Variante | Poids actions | Rendement annualisé déduit | Pire baisse déduite "
              "| Part moyenne des bons du Trésor |", "|---|---:|---:|---:|---|"]
    for r in res["rows"]:
        d, tb = r["deduced"], r["tbill_share"]
        share = ("non relevée" if tb is None else
                 f"{100 * tb['mean']:.1f}% ({tb['n']} rééquilibrages, "
                 f"{tb.get('first', '?')} -> {tb.get('last', '?')})")
        lines.append(f"| `{r['id']}` | {d['stock_weight']:.2f} | {_pct(d['annual_return'])} "
                     f"| {_pct(d['max_drawdown'])} | {share} |")
    notes = [r for r in res["rows"] if r["end_doubt"] and not r["withheld"]]
    if notes:
        lines.append("")
        for r in notes:
            lines.append(f"`{r['id']}` : publication de la séance du {r['end_doubt']} non "
                         f"établie ; elle suit la fin de la fenêtre ({w['end']}), aucune "
                         "semaine mesurée n'en dépend.")
    lines += ["", "Lecture : recevable = corrélation maximale au panier au plus "
              f"{res['threshold']:g} sur couverture complète des paires. Aucune ligne ne vaut "
              "décision d'entrée (protocole des challengers, #19821)."]
    return "\n".join(lines) + "\n"


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--traces-root", type=Path, required=True,
                    help="dossier des traces QC (hors dépôt)")
    ap.add_argument("--members", type=Path, default=lc.MEMBERS)
    ap.add_argument("--size", type=int, default=lr.PRIMARY_M)
    ap.add_argument("--json", type=Path, help="écrit la mesure complète en JSON")
    args = ap.parse_args(argv)
    members = [m for m in lc.load_members(args.members)
               if m["role"] == "candidate" and m.get("kind", "qc") == "qc"]
    try:
        returns = {m["id"]: lc.member_returns(args.traces_root, m) for m in members}
        variant_returns = {v["id"]: lc.member_returns(args.traces_root, v) for v in VARIANTS}
        start, end, _ = lr.common_window(returns)
        tbill = {v["id"]: tbill_share(args.traces_root / v["trace"] / LOG_FILE, start, end)
                 for v in VARIANTS}
        res = measure(returns, variant_returns, VARIANTS, size=args.size, tbill=tbill)
    except ValueError as exc:
        sys.stderr.write(f"error: {exc}\n")
        return 2
    sys.stdout.write(report(res))
    if args.json:
        args.json.write_text(json.dumps(res, indent=1, ensure_ascii=False) + "\n",
                             encoding="utf-8")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
