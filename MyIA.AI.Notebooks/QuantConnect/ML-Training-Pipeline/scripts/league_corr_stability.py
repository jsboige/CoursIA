"""Persistance de la faible corrélation et qualité seule des poches peu corrélées (#31325).

#31253 (PR #31254) a mesuré que choisir les entrantes du panier par faible corrélation
passée ne fait pas mieux que les choisir au score. Ce script mesure, à l'échelle du pool et
sans rejouer de règle de panier, les deux explications que le body de #31254 laissait
ouvertes :

- **P — persistance** : la faible corrélation lue sur les 104 semaines passées tient-elle au
  trimestre suivant ? À chaque décision, les paires du quintile bas de corrélation passée
  sont comparées à toutes les paires, sur le trimestre suivant ;
- **Q — qualité** : les poches peu corrélées au reste du pool sont-elles, seules, plus
  faibles ? À chaque décision, corrélation de Spearman entre la corrélation passée moyenne
  d'une poche et son Sharpe du trimestre suivant.

Protocole, écrit dans #31325 avant la mesure :

- pool, fenêtre commune et décisions trimestrielles de `league_relegation` (#30852) ;
- corrélation passée d'une paire à la décision t : Pearson sur les 104 dernières semaines
  connues à t (t incluse), semaines communes non manquantes, au moins 52 (#31253) ;
- trimestre suivant : semaines t+1 à la décision suivante incluse ; à la dernière décision,
  jusqu'à la fin de la fenêtre ;
- tests par inversion de signe sur les valeurs par décision (10 000 tirages, graine 0),
  p bilatérale, ajustement de Holm sur P et Q ;
- verdicts : P TIENT / PARTIELLE / S'EFFACE, Q PLUS FAIBLES / PLUS FORTES / SANS LIEN.

    python league_corr_stability.py --traces-root <dossier des traces> --json mesure.json
"""

from __future__ import annotations

import argparse
import json
import sys
import warnings
from pathlib import Path

import numpy as np

import league_correlation as lc
import league_relegation as lr

CORR_WINDOW = 104
CORR_MIN = 52
QUINTILE = 0.2
DRAWS = 10_000
SEED = 0
ALPHA = 0.05
RETENTION_MIN = 0.5


def corr_block(block: np.ndarray, min_obs: int) -> tuple[np.ndarray, np.ndarray]:
    """Corrélations de Pearson par paire sur un bloc (semaines × poches), semaines communes
    non manquantes. NaN si moins de `min_obs` semaines ou si une des deux séries est plate.
    Rend aussi le nombre de semaines communes de chaque paire."""
    k = block.shape[1]
    corr = np.full((k, k), np.nan)
    count = np.zeros((k, k), dtype=int)
    present = ~np.isnan(block)
    for i in range(k):
        for j in range(i + 1, k):
            mask = present[:, i] & present[:, j]
            n = int(mask.sum())
            count[i, j] = count[j, i] = n
            if n < max(min_obs, 2):
                continue
            x, y = block[mask, i], block[mask, j]
            if x.std() == 0 or y.std() == 0:
                continue
            corr[i, j] = corr[j, i] = float(np.corrcoef(x, y)[0, 1])
    return corr, count


def past_block(values: np.ndarray, t: int, window: int = CORR_WINDOW) -> np.ndarray:
    """Les `window` dernières semaines connues à l'indice `t` (inclus)."""
    return values[max(0, t - window + 1): t + 1]


def forward_block(values: np.ndarray, t: int, t_next: int) -> np.ndarray:
    """Le trimestre suivant la décision `t` : semaines t+1 à `t_next` incluse."""
    return values[t + 1: t_next + 1]


def ranks(x: np.ndarray) -> np.ndarray:
    """Rangs moyens (égalités au rang moyen), de 1 à n."""
    x = np.asarray(x, dtype=float)
    order = np.argsort(x, kind="stable")
    r = np.empty(x.size)
    r[order] = np.arange(1, x.size + 1)
    for value in np.unique(x):
        tied = x == value
        if tied.sum() > 1:
            r[tied] = r[tied].mean()
    return r


def spearman(x: np.ndarray, y: np.ndarray) -> float:
    """Corrélation de Spearman ; NaN si une des deux séries est constante."""
    rx, ry = ranks(x), ranks(y)
    if rx.std() == 0 or ry.std() == 0:
        return float("nan")
    return float(np.corrcoef(rx, ry)[0, 1])


def sign_flip_p(x, draws: int = DRAWS, seed: int = SEED) -> float:
    """p bilatérale du test par inversion de signe sur la moyenne de `x`."""
    x = np.asarray(x, dtype=float)
    observed = abs(x.mean())
    rng = np.random.default_rng(seed)
    signs = rng.choice((-1.0, 1.0), size=(draws, x.size))
    null = np.abs((signs * x).mean(axis=1))
    return float((1 + np.sum(null >= observed - 1e-12)) / (draws + 1))


def persistence_at(values: np.ndarray, t: int, t_next: int, quintile: float = QUINTILE,
                   window: int = CORR_WINDOW, min_obs: int = CORR_MIN) -> dict:
    """P à une décision : corrélations passées et du trimestre suivant des paires."""
    past, count = corr_block(past_block(values, t, window), min_obs)
    fwd, _ = corr_block(forward_block(values, t, t_next), 2)
    upper = np.triu_indices(values.shape[1], 1)
    cp, cf, n = past[upper], fwd[upper], count[upper]
    ok = np.isfinite(cp) & np.isfinite(cf)
    cp, cf, n = cp[ok], cf[ok], n[ok]
    if cp.size < 5:
        raise ValueError(f"decision {t}: {cp.size} measurable pairs")
    q = max(1, int(round(quintile * cp.size)))
    low = np.argsort(cp, kind="stable")[:q]
    noise = float(np.mean((1 - cp ** 2) ** 2 / (n - 1)))
    spread = float(cp.var())
    return {"pairs": int(cp.size), "low_pairs": q,
            "past_mean": float(cp.mean()), "fwd_mean": float(cf.mean()),
            "gap_past": float(cp[low].mean() - cp.mean()),
            "gap_fwd": float(cf[low].mean() - cf.mean()),
            "reliability": 1.0 - noise / spread if spread > 0 else float("nan"),
            "spearman": spearman(cp, cf)}


def quality_at(panel: lr.Panel, t: int, t_next: int, window: int = CORR_WINDOW,
               min_obs: int = CORR_MIN) -> dict:
    """Q à une décision : corrélation passée moyenne de chaque poche avec les autres, contre
    son Sharpe du trimestre suivant et son score de formation."""
    past, _ = corr_block(past_block(panel.returns, t, window), min_obs)
    with warnings.catch_warnings():  # poche plate sur toute la fenêtre : aucune paire
        warnings.simplefilter("ignore", RuntimeWarning)
        mean_corr = np.nanmean(np.where(np.eye(len(panel.ids), dtype=bool), np.nan, past),
                               axis=1)
    fwd = forward_block(panel.returns, t, t_next)
    fwd_sharpe = np.array([lr.sharpe(fwd[:, j]) for j in range(len(panel.ids))])
    scores = lr.scores_at(panel, t)
    formation = np.array([scores[m] for m in panel.ids])
    ok = np.isfinite(mean_corr)
    return {"sleeves": int(ok.sum()),
            "spearman_fwd": spearman(mean_corr[ok], fwd_sharpe[ok]),
            "spearman_formation": spearman(mean_corr[ok], formation[ok])}


def verdict_p(mean_gap: float, p_adj: float, retention: float) -> str:
    if mean_gap < 0 and p_adj < ALPHA:
        return "TIENT" if retention >= RETENTION_MIN else "PARTIELLE"
    return "S'EFFACE"


def verdict_q(mean: float, p_adj: float) -> str:
    if p_adj < ALPHA and mean > 0:
        return "PLUS FAIBLES"
    if p_adj < ALPHA and mean < 0:
        return "PLUS FORTES"
    return "SANS LIEN"


def measure(returns: dict[str, dict[str, float]], draws: int = DRAWS) -> dict:
    start, end, pool = lr.common_window(returns)
    panel = lr.build_panel(returns, pool, start, end)
    decisions = lr.quarter_decisions(panel.weeks, panel.window_start)
    if len(decisions) < 2:
        raise ValueError(f"{len(decisions)} decisions: nothing to measure")
    ends = decisions[1:] + [len(panel.weeks) - 1]
    rows = []
    for t, t_next in zip(decisions, ends):
        row = {"week": panel.weeks[t], "forward_end": panel.weeks[t_next],
               "forward_weeks": t_next - t}
        row.update(persistence_at(panel.returns, t, t_next))
        row.update(quality_at(panel, t, t_next))
        rows.append(row)
    gaps = np.array([r["gap_fwd"] for r in rows])
    gaps_past = np.array([r["gap_past"] for r in rows])
    q_values = np.array([r["spearman_fwd"] for r in rows])
    if np.isnan(q_values).any():
        raise ValueError("undefined Spearman at a decision")
    p_raw = {"P": sign_flip_p(gaps, draws), "Q": sign_flip_p(q_values, draws)}
    p_adj = lr.holm(p_raw)
    retention = float(gaps.sum() / gaps_past.sum())
    persistence = {"mean_gap_fwd": float(gaps.mean()), "mean_gap_past": float(gaps_past.mean()),
                   "retention": retention,
                   "reliability": float(np.nanmean([r["reliability"] for r in rows])),
                   "spearman": float(np.nanmean([r["spearman"] for r in rows])),
                   "past_mean": float(np.mean([r["past_mean"] for r in rows])),
                   "fwd_mean": float(np.mean([r["fwd_mean"] for r in rows])),
                   "negative_share": float(np.mean(gaps < 0)),
                   "pairs_min": min(r["pairs"] for r in rows),
                   "pairs_max": max(r["pairs"] for r in rows),
                   "p": p_raw["P"], "p_adj": p_adj["P"]}
    persistence["verdict"] = verdict_p(persistence["mean_gap_fwd"], p_adj["P"], retention)
    quality = {"mean_spearman_fwd": float(q_values.mean()),
               "positive_share": float(np.mean(q_values > 0)),
               "sleeves_min": min(r["sleeves"] for r in rows),
               "mean_spearman_formation": float(np.nanmean([r["spearman_formation"]
                                                            for r in rows])),
               "p": p_raw["Q"], "p_adj": p_adj["Q"]}
    quality["verdict"] = verdict_q(quality["mean_spearman_fwd"], p_adj["Q"])
    return {"window": [start, end], "pool": pool, "decisions": len(decisions),
            "first_decision": panel.weeks[decisions[0]], "corr_window": CORR_WINDOW,
            "corr_min": CORR_MIN, "quintile": QUINTILE, "draws": draws,
            "persistence": persistence, "quality": quality, "rows": rows}


def report(res: dict) -> str:
    p, q = res["persistence"], res["quality"]
    lines = [
        f"Pool : {len(res['pool'])} poches, fenêtre {res['window'][0]} -> {res['window'][1]}, "
        f"{res['decisions']} décisions (première le {res['first_decision']})",
        "",
        "P - persistance de la faible corrélation (quintile bas des paires)",
        f"  paires mesurables par décision : {p['pairs_min']} à {p['pairs_max']} "
        f"(une série plate n'a pas de corrélation)",
        f"  corrélation moyenne des paires : passé {p['past_mean']:+.3f}, "
        f"trimestre suivant {p['fwd_mean']:+.3f}",
        f"  écart du quintile bas : passé {p['mean_gap_past']:+.3f}, "
        f"trimestre suivant {p['mean_gap_fwd']:+.3f} "
        f"(négatif à {p['negative_share']:.0%} des décisions)",
        f"  rétention {p['retention']:.2f} (plafond de bruit {p['reliability']:.2f}), "
        f"Spearman passé/suivant {p['spearman']:+.3f}",
        f"  p {p['p']:.4f}, p ajustée {p['p_adj']:.4f} -> {p['verdict']}",
        "",
        "Q - qualité seule des poches peu corrélées",
        f"  poches mesurables par décision : au moins {q['sleeves_min']} "
        f"sur {len(res['pool'])}",
        f"  Spearman corrélation passée moyenne / Sharpe du trimestre suivant : "
        f"{q['mean_spearman_fwd']:+.3f} (positive à {q['positive_share']:.0%} des décisions)",
        f"  même lecture avec le score de formation (52 semaines passées) : "
        f"{q['mean_spearman_formation']:+.3f}",
        f"  p {q['p']:.4f}, p ajustée {q['p_adj']:.4f} -> {q['verdict']}",
    ]
    return "\n".join(lines) + "\n"


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--traces-root", type=Path, required=True,
                    help="dossier des traces QC (hors dépôt)")
    ap.add_argument("--members", type=Path, default=lc.MEMBERS)
    ap.add_argument("--json", type=Path, help="écrit la mesure complète en JSON")
    ap.add_argument("--draws", type=int, default=DRAWS)
    args = ap.parse_args(argv)
    members = [m for m in lc.load_members(args.members)
               if m["role"] == "candidate" and m.get("kind", "qc") == "qc"]
    returns = {m["id"]: lc.member_returns(args.traces_root, m) for m in members}
    res = measure(returns, draws=args.draws)
    sys.stdout.write(report(res))
    if args.json:
        args.json.write_text(json.dumps(res, indent=1, ensure_ascii=False) + "\n",
                             encoding="utf-8")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
