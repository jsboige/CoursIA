"""Roulement de la ligue par variété : sorties à l'enveloppe, entrantes peu corrélées (#31253).

Mesure pré-inscrite sur l'issue #31253, à la suite de #30852 (relégation trimestrielle) et de
#31210 (pas de persistance : le coût de la relégation est surtout un coût de concentration).

La règle `variete` garde tout de la règle `enveloppe` de `league_relegation` (panier initial au
score, cadence trimestrielle, sorties au critère de risque, ancienneté minimale, frais) et ne
change que le choix des entrantes : à une décision où n poches sortent, les n entrantes sont
prises une à une sur le banc, chacune minimisant la corrélation de Pearson moyenne avec les
poches présentes (restantes, plus entrantes déjà choisies). La corrélation se lit sur les
`CORR_WINDOW` dernières semaines connues à la décision (semaine de décision incluse), sur les
semaines où les deux séries existent, avec au moins `CORR_MIN` semaines. Égalité : identifiant.
Une série plate sur la fenêtre a une covariance nulle : sa corrélation est comptée 0.

Variante secondaire `variete_init` : le panier initial est lui aussi construit par variété
(graine : la poche de meilleur score à la première décision).

Famille principale : M = 10, T ∈ {1, 2, 4}, H1 `variete` > `enveloppe` (Sharpe), bootstrap
apparié par blocs de `league_relegation`, Holm sur les trois T, plus un témoin d'entrée où
les entrantes sont tirées au hasard sur le banc avec la même règle de sortie.

Usage :
    python league_variety.py --traces-root "G:/Mon Drive/MyIA/IA/QC-traces" --json out.json
"""

from __future__ import annotations

import argparse
import json
import sys
from collections.abc import Callable
from pathlib import Path

import numpy as np

import league_correlation as lc
import league_relegation as lr

CORR_WINDOW = 104
CORR_MIN = 52
RANDOM_DRAWS = lr.RANDOM_DRAWS
BOOT_DRAWS = lr.BOOT_DRAWS
UTILE_P = lr.UTILE_P
UTILE_RANK = lr.UTILE_RANK
TOLERANCE = lr.TOLERANCE

Entry = Callable[[int, list[str], list[str], int], list[str]]


def corr_matrix(values: np.ndarray, t: int, window: int = CORR_WINDOW,
                min_obs: int = CORR_MIN) -> np.ndarray:
    """Corrélations par paire sur les `window` semaines qui finissent à l'indice `t` (inclus).

    Chaque paire se lit sur les semaines où les deux séries existent. Moins de `min_obs`
    semaines communes : NaN (la paire n'est pas mesurable). Série plate : corrélation 0.
    """
    seg = values[max(0, t - window + 1): t + 1]
    n = seg.shape[1]
    out = np.eye(n)
    finite = np.isfinite(seg)
    for a in range(n):
        for b in range(a + 1, n):
            ok = finite[:, a] & finite[:, b]
            if ok.sum() < min_obs:
                c = np.nan
            else:
                x, y = seg[ok, a], seg[ok, b]
                sx, sy = x.std(), y.std()
                c = 0.0 if sx == 0 or sy == 0 else float(
                    ((x - x.mean()) * (y - y.mean())).mean() / (sx * sy))
            out[a, b] = out[b, a] = c
    return out


def greedy_entrants(corr: np.ndarray, col: dict[str, int], present: list[str],
                    bench: list[str], n: int) -> list[str]:
    """`n` entrantes du banc, une à une, de plus faible corrélation moyenne au panier courant.

    Le panier courant grandit à chaque choix. Panier vide : corrélation moyenne 0 pour tous,
    donc l'ordre des identifiants. Une paire non mesurable lève une erreur (fail-closed).
    """
    basket, chosen = list(present), []
    candidates = sorted(bench)
    for _ in range(n):
        best: tuple[float, str] | None = None
        for m in candidates:
            if m in chosen:
                continue
            cs = corr[col[m], [col[p] for p in basket]] if basket else np.zeros(1)
            if np.isnan(cs).any():
                raise ValueError(f"correlation of {m} with the basket is not measurable")
            score = float(np.mean(cs))
            if best is None or score < best[0]:
                best = (score, m)
        if best is None:
            raise ValueError(f"bench too small for {n} entrants")
        chosen.append(best[1])
        basket.append(best[1])
    return chosen


class Variety:
    """Corrélations par décision (mises en cache) et fabriques des règles d'entrée."""

    def __init__(self, ctx: lr.Context, window: int = CORR_WINDOW, min_obs: int = CORR_MIN):
        self.ctx = ctx
        self.window, self.min_obs = window, min_obs
        self.col = {m: j for j, m in enumerate(ctx.panel.ids)}
        self._cache: dict[int, np.ndarray] = {}

    def corr_at(self, t: int) -> np.ndarray:
        if t not in self._cache:
            self._cache[t] = corr_matrix(self.ctx.panel.returns, t, self.window, self.min_obs)
        return self._cache[t]

    def entry(self) -> Entry:
        def choose(d: int, present: list[str], bench: list[str], n: int) -> list[str]:
            return greedy_entrants(self.corr_at(d), self.col, present, bench, n)
        return choose

    def initial(self) -> Callable[[int], list[str]]:
        d0 = self.ctx.decisions[0]
        scores = self.ctx.scores[d0]
        ids = self.ctx.panel.ids

        def build(size: int) -> list[str]:
            seed = min(ids, key=lambda m: (-scores[m], m))
            rest = [m for m in ids if m != seed]
            return [seed] + greedy_entrants(self.corr_at(d0), self.col, [seed], rest, size - 1)
        return build

    def basket_corr(self, run: lr.Run) -> float:
        """Corrélation moyenne par paire du panier, moyennée sur les décisions."""
        values = []
        for d, (_, target) in zip(self.ctx.decisions, run.rebalances):
            idx = np.flatnonzero(target > 0)
            if idx.size < 2:
                continue
            sub = self.corr_at(d)[np.ix_(idx, idx)]
            values.append(float(sub[~np.eye(idx.size, dtype=bool)].mean()))
        return float(np.mean(values)) if values else float("nan")


def random_entry(rng: np.random.Generator) -> Entry:
    """Témoin d'entrée : entrantes tirées au hasard sur le banc, sans remise."""
    def choose(d: int, present: list[str], bench: list[str], n: int) -> list[str]:
        return [str(m) for m in rng.choice(sorted(bench), size=n, replace=False)]
    return choose


def verdict(primary: dict[int, dict]) -> str:
    """Grille pré-inscrite de #31253, lue dans l'ordre UTILE, NUISIBLE, SANS EFFET, HORS GRILLE."""
    if any(v["p_holm"] < UTILE_P and v["rank"] >= UTILE_RANK for v in primary.values()):
        return "VARIETE UTILE"
    if all(lr.harmful(v) for v in primary.values()):
        return "VARIETE NUISIBLE"
    if all(abs(v["diff"]) <= TOLERANCE for v in primary.values()):
        return "SANS EFFET MESURE"
    return "HORS GRILLE"


def measure(returns: dict[str, dict[str, float]], random_draws: int = RANDOM_DRAWS,
            boot_draws: int = BOOT_DRAWS) -> dict:
    start, end, pool = lr.common_window(returns)
    panel = lr.build_panel(returns, pool, start, end)
    ctx = lr.make_context(panel)
    var = Variety(ctx)
    entry, initial = var.entry(), var.initial()
    out = {"window": [start, end], "pool": pool,
           "decisions": [panel.weeks[d] for d in ctx.decisions],
           "evaluation": [panel.weeks[ctx.decisions[0] + 1], end],
           "fee": lr.FEE, "corr_window": CORR_WINDOW, "corr_min": CORR_MIN,
           "configs": [], "sensitivity": []}
    tout = lr.simulate(ctx, "tout")
    out["tout"] = lr.metrics(tout) | {"basket_corr": var.basket_corr(tout)}
    primary: dict[int, dict] = {}
    for size in lr.SIZES:
        k = lr.swaps_for(size)
        fixe = lr.simulate(ctx, "fixe", size)
        for tenure_min in lr.TENURES:
            env = lr.simulate(ctx, "enveloppe", size, k, tenure_min)
            vrt = lr.simulate(ctx, "enveloppe", size, k, tenure_min, entry=entry)
            vin = lr.simulate(ctx, "enveloppe", size, k, tenure_min, entry=entry,
                              initial=initial)
            randoms = np.array([
                lr.sharpe(lr.simulate(ctx, "enveloppe", size, k, tenure_min,
                                      entry=random_entry(np.random.default_rng(seed))).net)
                for seed in range(random_draws)])
            vrt_m = lr.metrics(vrt)
            boot = lr.bootstrap_sharpe_diff(vrt.net, env.net, draws=boot_draws)
            row = {"size": size, "tenure": tenure_min,
                   "fixe": lr.metrics(fixe) | {"basket_corr": var.basket_corr(fixe)},
                   "enveloppe": lr.metrics(env) | {"basket_corr": var.basket_corr(env)},
                   "variete": vrt_m | {"basket_corr": var.basket_corr(vrt)},
                   "variete_init": lr.metrics(vin) | {"basket_corr": var.basket_corr(vin)},
                   "variete_events": vrt.events, "variete_init_events": vin.events,
                   "hasard_entree": {"median": float(np.median(randoms)),
                                     "q05": float(np.quantile(randoms, 0.05)),
                                     "q95": float(np.quantile(randoms, 0.95)),
                                     "rank": float(np.mean(randoms < vrt_m["sharpe"]))},
                   "variete_vs_enveloppe": boot,
                   "variete_vs_tout": lr.bootstrap_sharpe_diff(vrt.net, tout.net,
                                                               draws=boot_draws),
                   "variete_vs_fixe": lr.bootstrap_sharpe_diff(vrt.net, fixe.net,
                                                               draws=boot_draws),
                   "init_vs_enveloppe": lr.bootstrap_sharpe_diff(vin.net, env.net,
                                                                 draws=boot_draws),
                   "init_vs_tout": lr.bootstrap_sharpe_diff(vin.net, tout.net,
                                                            draws=boot_draws)}
            out["configs"].append(row)
            if size == lr.PRIMARY_M:
                primary[tenure_min] = {"sharpe": vrt_m["sharpe"], "diff": boot["observed"],
                                       "ci95": boot["ci95"], "p": boot["p_one_sided"],
                                       "rank": row["hasard_entree"]["rank"]}
    adjusted = lr.holm({t: v["p"] for t, v in primary.items()})
    for t, v in primary.items():
        v["p_holm"] = adjusted[t]
    out["primary"] = primary
    out["verdict"] = verdict(primary)
    for fee in lr.FEES_SENSITIVITY:
        row = {"fee": fee, "tout": lr.metrics(lr.simulate(ctx, "tout", fee=fee))}
        k = lr.swaps_for(lr.PRIMARY_M)
        for tenure_min in lr.TENURES:
            row[f"enveloppe_T{tenure_min}"] = lr.metrics(lr.simulate(
                ctx, "enveloppe", lr.PRIMARY_M, k, tenure_min, fee=fee))
            row[f"variete_T{tenure_min}"] = lr.metrics(lr.simulate(
                ctx, "enveloppe", lr.PRIMARY_M, k, tenure_min, fee=fee, entry=entry))
            row[f"variete_init_T{tenure_min}"] = lr.metrics(lr.simulate(
                ctx, "enveloppe", lr.PRIMARY_M, k, tenure_min, fee=fee, entry=entry,
                initial=initial))
        out["sensitivity"].append(row)
    return out


def _fmt(m: dict) -> str:
    return (f"Sharpe {m['sharpe']:.2f}  CAGR {m['cagr']:.1%}  MaxDD {m['max_drawdown']:.1%}  "
            f"corr {m['basket_corr']:.2f}  rempl./an {m['swaps_per_year']:.1f}")


def report(res: dict) -> str:
    lines = [f"Ligue, roulement par variété (#31253) : {len(res['pool'])} poches, "
             f"fenêtre {res['window'][0]} -> {res['window'][1]}, "
             f"{len(res['decisions'])} décisions, frais {res['fee']:.2%}",
             f"tout          {_fmt(res['tout'])}"]
    for row in res["configs"]:
        lines.append(f"-- M={row['size']} T={row['tenure']}")
        for key in ("fixe", "enveloppe", "variete", "variete_init"):
            lines.append(f"  {key:<12} {_fmt(row[key])}")
        b, h = row["variete_vs_enveloppe"], row["hasard_entree"]
        lines.append(f"  variete - enveloppe {b['observed']:+.2f} "
                     f"IC95 [{b['ci95'][0]:+.2f}, {b['ci95'][1]:+.2f}] p={b['p_one_sided']:.3f}"
                     f" ; rang témoin d'entrée {h['rank']:.2f} (médiane {h['median']:.2f})")
        for key in ("variete_vs_tout", "init_vs_enveloppe", "init_vs_tout"):
            b = row[key]
            lines.append(f"  {key:<19} {b['observed']:+.2f} "
                         f"IC95 [{b['ci95'][0]:+.2f}, {b['ci95'][1]:+.2f}]")
    lines.append("Famille principale (M = 10) :")
    for t, v in sorted(res["primary"].items()):
        lines.append(f"  T={t} diff {v['diff']:+.2f} p={v['p']:.3f} p_holm={v['p_holm']:.3f} "
                     f"rang {v['rank']:.2f}")
    lines.append(f"Verdict : {res['verdict']}")
    return "\n".join(lines) + "\n"


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--traces-root", type=Path, required=True,
                    help="dossier des traces QC (hors dépôt)")
    ap.add_argument("--members", type=Path, default=lc.MEMBERS)
    ap.add_argument("--json", type=Path, help="écrit la mesure complète en JSON")
    ap.add_argument("--random-draws", type=int, default=RANDOM_DRAWS)
    ap.add_argument("--boot-draws", type=int, default=BOOT_DRAWS)
    args = ap.parse_args(argv)
    members = [m for m in lc.load_members(args.members)
               if m["role"] == "candidate" and m.get("kind", "qc") == "qc"]
    returns = {m["id"]: lc.member_returns(args.traces_root, m) for m in members}
    res = measure(returns, random_draws=args.random_draws, boot_draws=args.boot_draws)
    sys.stdout.write(report(res))
    if args.json:
        res["primary"] = {str(k): v for k, v in res["primary"].items()}
        args.json.write_text(json.dumps(res, indent=1, ensure_ascii=False) + "\n",
                             encoding="utf-8")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
