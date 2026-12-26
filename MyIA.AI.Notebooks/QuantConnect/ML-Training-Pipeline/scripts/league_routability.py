"""Routabilité et classement des poches de la ligue sur un nœud QC « actions » (#31400).

Un nœud QC relié à un courtier ne route que les titres que l'investisseur a le droit
d'acheter. Pour un particulier de l'Union européenne, les ETF cotés aux États-Unis sont
fermés à l'achat (pas de document d'informations clés, règlement PRIIPs) ; les actions
américaines individuelles restent ouvertes. Ce module lit, pour chaque poche candidate de
la ligue, trois faits de source pré-inscrits dans `shadow/league_routability.json`
(instruments, vente à découvert, emprunt, chacun avec sa preuve `fichier:ligne`), en
déduit une classe, puis classe les poches sur la fenêtre commune de la ligue.

Classes (règle pré-inscrite dans #31400) :

- R0 exclue : vente à découvert ou emprunt, hors de la règle du panier ;
- R1 routable : actions US individuelles seules ;
- R2 adaptable : actions US et ETF US, la jambe ETF est à remplacer ;
- R3 autre exécution : ETF, crypto, contrats à terme, change, titres hors US.

Mesures, pour chaque poche : Sharpe de fenêtre (critère de classement), Sharpe 52
semaines à la dernière semaine (le score de la règle `releg`), pire baisse de la série
composée, corrélation moyenne et maximale au panier de référence (sortie de
`league_relegation.decide` à la dernière semaine commune, la poche exclue d'elle-même),
couverture de ces deux chiffres (paires mesurées sur paires au panier), position de la
maximale au seuil d'entrée. Un challenger n'est recevable que si toutes ses paires au
panier sont mesurées (`MIN_CORR_COVERAGE`) : sous le seuil avec des paires manquantes, il
est rendu « non prouvé ». Le module classe et décrit : aucune ligne de son tableau ne vaut
décision d'entrée.

Fail-closed : poche candidate sans entrée au manifeste, entrée sans poche, champ manquant,
valeur hors énumération, preuve absente ou mal formée.

Usage :

    python league_routability.py --traces-root <traces> [--json mesure.json]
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

MANIFEST = Path(__file__).resolve().parents[1] / "shadow" / "league_routability.json"
INSTRUMENTS = ("US_STOCKS", "US_ETF", "MIXED_STOCKS_ETF", "CRYPTO", "FUTURES", "FOREX",
               "UCITS_OR_NON_US", "OTHER")
CLASS_ORDER = ("R1", "R2", "R3", "R0")
CLASS_LABEL = {"R1": "routable", "R2": "adaptable", "R3": "autre exécution", "R0": "exclue"}
FACTS = ("instruments", "short", "borrowing")
EVIDENCE = re.compile(r"^[^\s:][^:]*:\d+(-\d+)?\b")
# Part des paires au panier qui doivent être mesurées pour qu'un challenger soit recevable.
# 1.0 : toutes. Le maximum d'une partie des paires minore le vrai maximum ; une paire
# manquante pourrait dépasser le seuil (réserve de revue du 10/12 sur #31412).
MIN_CORR_COVERAGE = 1.0


def route_class(entry: dict) -> str:
    """Classe d'une entrée validée du manifeste."""
    if entry["short"] or entry["borrowing"]:
        return "R0"
    if entry["instruments"] == "US_STOCKS":
        return "R1"
    if entry["instruments"] == "MIXED_STOCKS_ETF":
        return "R2"
    return "R3"


def validate_entry(entry: dict) -> None:
    """Refuse une entrée incomplète : identifiant, source, trois faits et leurs preuves."""
    ident = entry.get("id")
    if not isinstance(ident, str) or not ident:
        raise ValueError(f"entry without id: {entry!r}")
    if not isinstance(entry.get("source"), str) or not entry["source"]:
        raise ValueError(f"{ident}: missing source path")
    if entry.get("instruments") not in INSTRUMENTS:
        raise ValueError(f"{ident}: instruments must be one of {INSTRUMENTS}, "
                         f"got {entry.get('instruments')!r}")
    for flag in ("short", "borrowing"):
        if not isinstance(entry.get(flag), bool):
            raise ValueError(f"{ident}: {flag} must be a boolean, got {entry.get(flag)!r}")
    for fact in FACTS:
        proofs = entry.get(f"{fact}_evidence")
        if not isinstance(proofs, list) or not proofs:
            raise ValueError(f"{ident}: {fact}_evidence must be a non-empty list")
        bad = [p for p in proofs if not isinstance(p, str) or not EVIDENCE.match(p)]
        if bad:
            raise ValueError(f"{ident}: {fact}_evidence items must start with "
                             f"'file:line', got {bad!r}")


def load_manifest(path: Path = MANIFEST) -> dict[str, dict]:
    entries = json.loads(path.read_text(encoding="utf-8"))["pockets"]
    out: dict[str, dict] = {}
    for entry in entries:
        validate_entry(entry)
        if entry["id"] in out:
            raise ValueError(f"duplicate manifest entry: {entry['id']}")
        out[entry["id"]] = entry
    return out


def check_coverage(manifest: dict[str, dict], ids: list[str]) -> None:
    """Le manifeste et les poches candidates doivent coïncider exactement."""
    missing = sorted(set(ids) - set(manifest))
    extra = sorted(set(manifest) - set(ids))
    if missing:
        raise ValueError(f"pockets without a manifest entry: {missing}")
    if extra:
        raise ValueError(f"manifest entries without a candidate pocket: {extra}")


def max_drawdown(x) -> float:
    """Pire baisse, en fraction positive, de la série composée des rendements `x`."""
    x = np.asarray(x, dtype=float)
    if x.size == 0:
        return 0.0
    equity = np.concatenate(([1.0], np.cumprod(1.0 + x)))
    peak = np.maximum.accumulate(equity)
    return float(np.max(1.0 - equity / peak))


def pearson_common(a: dict[str, float], b: dict[str, float], start: str,
                   end: str) -> tuple[float | None, int]:
    """Pearson sur les semaines présentes dans les deux séries, entre `start` et `end`."""
    weeks = sorted(w for w in a.keys() & b.keys() if start <= w <= end)
    if len(weeks) < 3:
        return None, len(weeks)
    x = np.array([a[w] for w in weeks])
    y = np.array([b[w] for w in weeks])
    if x.std() == 0 or y.std() == 0:
        return None, len(weeks)
    return float(np.corrcoef(x, y)[0, 1]), len(weeks)


def basket_correlation(returns: dict[str, dict[str, float]], member: str,
                       basket: list[str], start: str, end: str) -> dict:
    """Corrélation moyenne et maximale de `member` aux poches du panier, lui exclu.

    Une paire non mesurée (moins de trois semaines communes, série constante) ne compte
    pas dans la moyenne ni dans le maximum : elle est rendue dans `unmeasured`, et la
    couverture `n / total` dit sur quelle part du panier portent les deux chiffres.
    """
    others = [o for o in basket if o != member]
    cells = {}
    for other in others:
        rho, _ = pearson_common(returns[member], returns[other], start, end)
        if rho is not None:
            cells[other] = rho
    total = len(others)
    out = {"n": len(cells), "total": total,
           "coverage": (len(cells) / total) if total else None,
           "unmeasured": sorted(set(others) - set(cells))}
    if not cells:
        return {"mean": None, "max": None, "argmax": None, **out}
    argmax = max(sorted(cells), key=lambda k: cells[k])
    return {"mean": float(np.mean(list(cells.values()))), "max": cells[argmax],
            "argmax": argmax, **out}


def threshold_position(rho: float | None, threshold: float = lc.ENTRY_MAX_CORR,
                       n: int | None = None, total: int | None = None) -> str:
    """Position du maximum au seuil ; « non prouvée » si des paires manquent sous le seuil.

    Au-dessus du seuil, une seule paire mesurée suffit à le prouver. Sous le seuil, le
    maximum d'une partie des paires ne fait que minorer le vrai maximum.
    """
    if rho is None:
        return "non mesurée"
    partial = n is not None and total is not None and n < total
    pairs = f" ({n}/{total} paires)" if partial else ""
    if rho > threshold:
        return f"au-dessus de {threshold:g}{pairs}"
    return f"non prouvée sous {threshold:g}{pairs}" if partial else f"sous {threshold:g}"


def receivable_split(rows: list[dict], threshold: float = lc.ENTRY_MAX_CORR,
                     min_coverage: float = MIN_CORR_COVERAGE) -> tuple[list[str], list[str]]:
    """Challengers R1/R2 hors panier sous le seuil : (prouvés, non prouvés).

    Prouvé : maximum mesuré sous le seuil **et** couverture au moins `min_coverage`.
    Non prouvé : maximum mesuré sous le seuil, couverture insuffisante.
    """
    proven, unproven = [], []
    for r in rows:
        if r["class"] not in ("R1", "R2") or r["in_basket"] or r["corr_max"] is None:
            continue
        if r["corr_max"] > threshold:
            continue
        cov = r["corr_coverage"]
        (proven if cov is not None and cov >= min_coverage else unproven).append(r["id"])
    return proven, unproven


def rank(returns: dict[str, dict[str, float]], manifest: dict[str, dict],
         size: int = lr.PRIMARY_M) -> dict:
    """Classe toutes les poches candidates ; rend lignes, panier et effectifs."""
    check_coverage(manifest, sorted(returns))
    start, end, pool = lr.common_window(returns)
    outside = sorted(set(returns) - set(pool))
    if outside:
        raise ValueError(f"pockets outside the common window pool: {outside}")
    panel = lr.build_panel(returns, pool, start, end)
    basket = sorted(lr.decide(panel, size=size)["holdings"])
    last = len(panel.weeks) - 1
    score52 = lr.scores_at(panel, last)
    window = panel.returns[panel.window_start:]
    rows = []
    for j, member in enumerate(panel.ids):
        col = window[:, j]
        entry = manifest[member]
        corr = basket_correlation(returns, member, basket, start, end)
        rows.append({
            "id": member, "class": route_class(entry), "instruments": entry["instruments"],
            "short": entry["short"], "borrowing": entry["borrowing"],
            "daily_leveraged_product": bool(entry.get("daily_leveraged_product", False)),
            "sharpe_window": lr.sharpe(col), "sharpe_52w": score52[member],
            "max_drawdown": max_drawdown(col),
            "corr_mean": corr["mean"], "corr_max": corr["max"], "corr_argmax": corr["argmax"],
            "corr_n": corr["n"], "corr_total": corr["total"],
            "corr_coverage": corr["coverage"], "corr_unmeasured": corr["unmeasured"],
            "position": threshold_position(corr["max"], n=corr["n"], total=corr["total"]),
            "in_basket": member in basket,
        })
    rows.sort(key=lambda r: (CLASS_ORDER.index(r["class"]), -r["sharpe_window"], r["id"]))
    counts = {c: sum(r["class"] == c for r in rows) for c in CLASS_ORDER}
    receivable, unproven = receivable_split(rows)
    return {"window": {"start": start, "end": end, "weeks": int(window.shape[0])},
            "basket_week": panel.weeks[last], "basket": basket, "size": size,
            "threshold": lc.ENTRY_MAX_CORR, "min_coverage": MIN_CORR_COVERAGE,
            "counts": counts,
            "basket_r1": sum(r["in_basket"] and r["class"] == "R1" for r in rows),
            "receivable": receivable, "unproven": unproven,
            "rows": rows}


def _num(v: float | None, fmt: str) -> str:
    return "-" if v is None else format(v, fmt)


def report(res: dict) -> str:
    w, c = res["window"], res["counts"]
    lines = [
        f"Fenêtre commune {w['start']} -> {w['end']} ({w['weeks']} semaines) ; panier de "
        f"référence `decide` au {res['basket_week']} (M = {res['size']}, sélection initiale).",
        "",
        f"Effectifs : R1 {c['R1']}, R2 {c['R2']}, R3 {c['R3']}, R0 {c['R0']} ; poches du "
        f"panier en R1 : {res['basket_r1']} sur {res['size']}.",
        f"Challengers R1/R2 hors panier sous le seuil {res['threshold']:g}, couverture des "
        f"paires au moins {res['min_coverage']:.0%} : "
        + (", ".join(f"`{m}`" for m in res["receivable"]) or "aucun") + ".",
        "Sous le seuil sur une couverture insuffisante (non prouvés) : "
        + (", ".join(f"`{m}`" for m in res["unproven"]) or "aucun") + ".",
        "",
        "| Classe | Poche | Instruments | Sharpe fenêtre | Sharpe 52 sem. | Pire baisse | "
        "Corr. moy. panier | Corr. max. panier (poche) | Paires mesurées | Seuil | Panier |",
        "|---|---|---|---:|---:|---:|---:|---|---:|---|---|",
    ]
    for r in res["rows"]:
        flags = [f for f, on in (("court", r["short"]), ("emprunt", r["borrowing"]),
                                 ("levier quotidien", r["daily_leveraged_product"])) if on]
        inst = r["instruments"] + (f" ({', '.join(flags)})" if flags else "")
        cmax = ("-" if r["corr_max"] is None
                else f"{r['corr_max']:+.2f} (`{r['corr_argmax']}`)")
        lines.append(
            f"| {r['class']} {CLASS_LABEL[r['class']]} | `{r['id']}` | {inst} | "
            f"{r['sharpe_window']:.2f} | {r['sharpe_52w']:+.2f} | {r['max_drawdown']:.1%} | "
            f"{_num(r['corr_mean'], '+.2f')} | {cmax} | {r['corr_n']}/{r['corr_total']} | "
            f"{r['position']} | {'oui' if r['in_basket'] else '-'} |")
    return "\n".join(lines) + "\n"


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--traces-root", type=Path, required=True,
                    help="dossier des traces QC (hors dépôt)")
    ap.add_argument("--members", type=Path, default=lc.MEMBERS)
    ap.add_argument("--manifest", type=Path, default=MANIFEST)
    ap.add_argument("--size", type=int, default=lr.PRIMARY_M)
    ap.add_argument("--json", type=Path, help="écrit la mesure complète en JSON")
    args = ap.parse_args(argv)
    members = [m for m in lc.load_members(args.members)
               if m["role"] == "candidate" and m.get("kind", "qc") == "qc"]
    try:
        manifest = load_manifest(args.manifest)
        returns = {m["id"]: lc.member_returns(args.traces_root, m) for m in members}
        res = rank(returns, manifest, size=args.size)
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
