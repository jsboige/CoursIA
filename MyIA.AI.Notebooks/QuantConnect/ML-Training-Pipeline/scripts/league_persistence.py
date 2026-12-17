"""Persistance des scores des poches de la ligue (#31210, suite de #30852, brique de #19821).

#30852 a mesuré la relégation trimestrielle au score (Sharpe des 52 dernières semaines) :
nuisible à M = 10. Ce script pose la question qui la précède : le classement passé des
poches prédit-il leur trimestre suivant, à un horizon quelconque ? Une relégation au score
ne peut aider que si le score persiste ; s'il ne persiste à aucun horizon, un roulement des
poches se justifie par la variété, pas par la sélection.

Mesure pré-inscrite dans #31210, sur les séries hebdomadaires déjà tracées de la ligue
(`league_correlation.member_returns`) et le panneau de `league_relegation` :

- décisions : fins de trimestre précédées d'au moins `max(HORIZONS)` semaines de fenêtre,
  le même jeu pour tous les horizons, et suivies d'un trimestre complet ;
- score passé : Sharpe des h dernières semaines connues, h dans `HORIZONS` ;
- avenir (famille principale) : Sharpe des `FORWARD` semaines qui suivent la décision ;
- statistique : corrélation de rang de Spearman (IC) par décision, puis moyenne ;
- inférence : test t de Student sur la moyenne des IC (Fama-MacBeth, un IC par décision,
  ddl = n − 1), p unilatérale dans chaque sens, Holm sur les horizons, séparément pour
  chaque sens. Amendement de #31210, posé avant toute mesure sur les traces : le bootstrap
  par blocs d'abord inscrit rendait 15 % de verdicts non nuls sur du bruit pur, le test t
  7 % (nominal ≤ 10 %). L'intervalle du bootstrap reste publié, en descriptif.

    python league_persistence.py --traces-root <dossier des traces> --json mesure.json
"""

from __future__ import annotations

import argparse
import json
import math
import sys
from pathlib import Path

import numpy as np
from scipy.stats import rankdata
from scipy.stats import t as student

import league_correlation as lc
import league_relegation as lr

HORIZONS = (13, 26, 52, 104, 156)
FORWARD = 13
FORWARD_LONG = 52
BLOCK = 4
BOOT_DRAWS = 10_000
SEED = 0
ALPHA = 0.05
VERDICTS = ("MIXTE", "PERSISTANCE", "ANTI-PERSISTANCE", "SANS PERSISTANCE MESUREE")


def spearman(x, y) -> float:
    """Corrélation de rang de Spearman (rangs moyens aux égalités) ; 0 si un côté est constant."""
    rx, ry = rankdata(x), rankdata(y)
    if rx.std() == 0 or ry.std() == 0:
        return 0.0
    return float(np.corrcoef(rx, ry)[0, 1])


def trailing_sharpe(panel: lr.Panel, t: int, h: int) -> np.ndarray:
    """Sharpe de chaque poche sur les `h` dernières semaines connues à l'indice `t` (inclus)."""
    if t - h + 1 < 0:
        raise ValueError(f"horizon {h} reaches before the panel start at {panel.weeks[t]}")
    window = panel.returns[t - h + 1: t + 1]
    if np.isnan(window).any():
        raise ValueError(f"horizon {h} at {panel.weeks[t]} reaches before a series start")
    return lr._sharpe_rows(window.T)


def forward_window(panel: lr.Panel, t: int, n: int) -> np.ndarray:
    """Rendements des `n` semaines qui suivent l'indice `t` (lignes = semaines)."""
    window = panel.returns[t + 1: t + n + 1]
    if window.shape[0] < n:
        raise ValueError(f"only {window.shape[0]} weeks after {panel.weeks[t]}, need {n}")
    return np.nan_to_num(window)


def decisions(panel: lr.Panel, horizons=HORIZONS, forward: int = FORWARD) -> list[int]:
    """Fins de trimestre avec `max(horizons)` semaines de fenêtre avant et `forward` après."""
    last = len(panel.weeks) - 1
    return [d for d in lr.quarter_decisions(panel.weeks, panel.window_start, max(horizons))
            if d + forward <= last]


def ic_series(panel: lr.Panel, decs: list[int], h: int, forward: int = FORWARD,
              target: str = "sharpe") -> np.ndarray:
    """IC de Spearman, à chaque décision, entre le score sur `h` semaines et l'avenir.

    `target` : `sharpe` (Sharpe des `forward` semaines suivantes) ou `return` (rendement
    cumulé des mêmes semaines).
    """
    if target not in ("sharpe", "return"):
        raise ValueError(f"target must be 'sharpe' or 'return', got {target!r}")
    out = []
    for d in decs:
        past = trailing_sharpe(panel, d, h)
        fut = forward_window(panel, d, forward)
        future = (lr._sharpe_rows(fut.T) if target == "sharpe"
                  else np.prod(1.0 + fut, axis=0) - 1.0)
        out.append(spearman(past, future))
    return np.asarray(out)


def tercile_spread(panel: lr.Panel, decs: list[int], h: int, forward: int = FORWARD) -> float:
    """Écart annualisé du rendement hebdomadaire moyen des `forward` semaines suivantes,
    tiers supérieur du score moins tiers inférieur, moyenné sur les décisions."""
    spreads = []
    for d in decs:
        past = trailing_sharpe(panel, d, h)
        fut = forward_window(panel, d, forward).mean(axis=0)
        order = np.argsort(past, kind="stable")
        third = len(order) // 3
        if third == 0:
            raise ValueError("fewer than 3 sleeves: no tercile")
        spreads.append(fut[order[-third:]].mean() - fut[order[:third]].mean())
    return float(np.mean(spreads) * 52.0)


def bootstrap_mean(x, block: int = BLOCK, draws: int = BOOT_DRAWS, seed: int = SEED) -> dict:
    """Moyenne d'une suite d'IC et son bootstrap circulaire par blocs.

    `p_pos` : part des tirages où la moyenne est <= 0 (H1 : IC > 0) ; `p_neg` : part des
    tirages où elle est >= 0 (H1 : IC < 0).
    """
    x = np.asarray(x, dtype=float)
    n = x.size
    if n < block:
        raise ValueError(f"only {n} decisions for a block of {block}")
    rng = np.random.default_rng(seed)
    n_blocks = math.ceil(n / block)
    starts = rng.integers(0, n, size=(draws, n_blocks))
    pos = ((starts[:, :, None] + np.arange(block)) % n).reshape(draws, -1)[:, :n]
    means = x[pos].mean(axis=1)
    return {"mean": float(x.mean()), "n": int(n),
            "ci95": [float(np.quantile(means, 0.025)), float(np.quantile(means, 0.975))],
            "p_pos": float(np.mean(means <= 0.0)),
            "p_neg": float(np.mean(means >= 0.0))}


def t_test_mean(x) -> dict:
    """Test t de Student sur la moyenne d'une suite d'IC (ddl = n − 1).

    `p_pos` : H1 « IC moyen > 0 » ; `p_neg` : H1 « IC moyen < 0 ». Une suite constante non
    nulle rend une p de 0 du côté de son signe.
    """
    x = np.asarray(x, dtype=float)
    n = x.size
    if n < 3:
        raise ValueError(f"only {n} decisions for a t test")
    mean, sd = float(x.mean()), float(x.std(ddof=1))
    if sd == 0.0:
        t = math.copysign(math.inf, mean) if mean else 0.0
    else:
        t = mean / (sd / math.sqrt(n))
    return {"mean": mean, "n": int(n), "t": float(t),
            "p_pos": float(student.sf(t, n - 1)), "p_neg": float(student.cdf(t, n - 1))}


def primary_family(panel: lr.Panel, decs: list[int], horizons=HORIZONS) -> dict:
    """Famille principale : IC (avenir `FORWARD` semaines, Sharpe), test t, Holm par sens."""
    fam = {}
    for h in horizons:
        ics = ic_series(panel, decs, h)
        fam[h] = t_test_mean(ics)
        fam[h]["ic_by_decision"] = [float(v) for v in ics]
    adj_pos = lr.holm({h: v["p_pos"] for h, v in fam.items()})
    adj_neg = lr.holm({h: v["p_neg"] for h, v in fam.items()})
    for h, v in fam.items():
        v["p_pos_holm"], v["p_neg_holm"] = adj_pos[h], adj_neg[h]
    return fam


def verdict(primary: dict) -> str:
    """Grille pré-inscrite de #31210 sur la famille principale.

    Chaque entrée porte `mean`, `p_pos_holm` et `p_neg_holm`. Ordre de lecture : MIXTE,
    PERSISTANCE, ANTI-PERSISTANCE, puis SANS PERSISTANCE MESUREE.
    """
    pos = any(v["mean"] > 0 and v["p_pos_holm"] < ALPHA for v in primary.values())
    neg = any(v["mean"] < 0 and v["p_neg_holm"] < ALPHA for v in primary.values())
    if pos and neg:
        return "MIXTE"
    if pos:
        return "PERSISTANCE"
    if neg:
        return "ANTI-PERSISTANCE"
    return "SANS PERSISTANCE MESUREE"


def measure_panel(panel: lr.Panel, horizons=HORIZONS, boot_draws: int = BOOT_DRAWS) -> dict:
    decs = decisions(panel, horizons, FORWARD)
    if len(decs) < BLOCK:
        raise ValueError(f"only {len(decs)} decisions")
    last = len(panel.weeks) - 1
    decs_long = [d for d in decs if d + FORWARD_LONG <= last]
    out = {"decisions": [panel.weeks[d] for d in decs],
           "decisions_long": [panel.weeks[d] for d in decs_long],
           "horizons": list(horizons), "forward": FORWARD, "forward_long": FORWARD_LONG,
           "block": BLOCK, "boot_draws": boot_draws, "primary": {}, "descriptive": {}}
    out["primary"] = primary_family(panel, decs, horizons)
    for h in horizons:
        boot = bootstrap_mean(out["primary"][h]["ic_by_decision"], draws=boot_draws)
        out["primary"][h]["ci95_boot"] = boot["ci95"]
        desc = {"ic_return": t_test_mean(ic_series(panel, decs, h, target="return")),
                "tercile_spread": tercile_spread(panel, decs, h)}
        if len(decs_long) >= 3:
            desc["ic_forward_long"] = t_test_mean(
                ic_series(panel, decs_long, h, forward=FORWARD_LONG))
        out["descriptive"][h] = desc
    out["verdict"] = verdict(out["primary"])
    return out


def measure(returns: dict[str, dict[str, float]], boot_draws: int = BOOT_DRAWS) -> dict:
    start, end, pool = lr.common_window(returns)
    panel = lr.build_panel(returns, pool, start, end)
    out = measure_panel(panel, boot_draws=boot_draws)
    out.update({"window": [start, end], "pool": pool, "missing": panel.missing})
    return out


def report(res: dict) -> str:
    lines = [f"Persistance des scores de la ligue (#31210) — fenêtre {res['window'][0]} -> "
             f"{res['window'][1]}, pool de {len(res['pool'])} poches",
             f"{len(res['decisions'])} décisions ({res['decisions'][0]} -> "
             f"{res['decisions'][-1]}), avenir {res['forward']} semaines ; test t "
             f"(ddl n-1) ; IC95 bootstrap par blocs de {res['block']} décisions, "
             f"{res['boot_draws']} tirages (descriptif)",
             "",
             "Famille principale : IC de Spearman (score passé -> Sharpe du trimestre suivant)",
             f"{'h':>5} {'IC moyen':>9} {'t':>6} {'IC95 boot':>18} {'p+ Holm':>8} "
             f"{'p- Holm':>8}"]
    for h, v in res["primary"].items():
        lo, hi = v["ci95_boot"]
        lines.append(f"{h:>5} {v['mean']:>+9.3f} {v['t']:>+6.2f} [{lo:+.3f} ; {hi:+.3f}]"
                     f" {v['p_pos_holm']:>8.3f} {v['p_neg_holm']:>8.3f}")
    lines += ["", f"Verdict : {res['verdict']}", "",
              "Descriptif (sans verdict)",
              f"{'h':>5} {'IC rdt 13s':>11} {'IC Sharpe 52s':>14} {'tiers sup-inf/an':>17}"]
    for h, d in res["descriptive"].items():
        long_ic = d.get("ic_forward_long")
        long_txt = f"{long_ic['mean']:+.3f}" if long_ic else "n/a"
        lines.append(f"{h:>5} {d['ic_return']['mean']:>+11.3f} {long_txt:>14} "
                     f"{d['tercile_spread']:>+17.2%}")
    lines.append(f"(IC Sharpe 52 s sur {len(res['decisions_long'])} décisions)")
    return "\n".join(lines) + "\n"


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--traces-root", type=Path, required=True,
                    help="dossier des traces QC (hors dépôt)")
    ap.add_argument("--members", type=Path, default=lc.MEMBERS)
    ap.add_argument("--json", type=Path, help="écrit la mesure complète en JSON")
    ap.add_argument("--boot-draws", type=int, default=BOOT_DRAWS)
    args = ap.parse_args(argv)
    members = [m for m in lc.load_members(args.members)
               if m["role"] == "candidate" and m.get("kind", "qc") == "qc"]
    returns = {m["id"]: lc.member_returns(args.traces_root, m) for m in members}
    res = measure(returns, boot_draws=args.boot_draws)
    sys.stdout.write(report(res))
    if args.json:
        res["primary"] = {str(k): v for k, v in res["primary"].items()}
        res["descriptive"] = {str(k): v for k, v in res["descriptive"].items()}
        args.json.write_text(json.dumps(res, indent=1, ensure_ascii=False) + "\n",
                             encoding="utf-8")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
