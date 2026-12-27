"""Séries des candidates d'ombre locales pour la matrice de corrélation de la ligue (#19821 brique 4).

Deux candidates d'ombre n'ont pas de trace QC : la rotation de momentum sur six poches
UCITS (`etf-rotation-v2`, #34206) et sa variante sous canari (`canary-rotation`, #29376).
Leurs séries se calculent ici, hors QC, par leur point d'entrée d'ombre (`replay` du module
de chaque candidate), sans recopier leur règle, et s'écrivent au format que
`league_correlation.py` lit pour un membre `"kind": "local"`.

Numéraire. Les autres membres de la matrice sont des comptes en USD, et le cœur actions y
est tenu en USD (#20365). Ces deux candidates sont des comptes en EUR : leurs lignes sont
cotées en euros, leur liquidité aussi. Les corréler telles quelles au cœur mesurerait en
partie le change EUR/USD. Par défaut (`--account usd`), la série est donc convertie en USD :
mêmes positions, valorisées en dollars, soit `(1 + r_eur) * fx_t / fx_{t-1} - 1` avec
`fx = EURUSD`, dernière clôture connue à chaque séance (celle du cœur compté en EUR). La
première séance garde son rendement en EUR : le compte ouvre ce jour-là. `--account eur`
garde la lecture d'un investisseur en euros, comme sensibilité.

Les clôtures Yahoo vont dans `--closes-dir`, pour qu'une seconde lecture rejoue les mêmes
cours : leurs empreintes sont reportées dans `provenance.json`.

    python league_local_series.py etf-rotation-v2 --end 2026-12-23 \\
        --out <traces>/34206-etf-rotation-v2/strategy \\
        --closes-dir <traces>/34206-etf-rotation-v2/closes
"""

from __future__ import annotations

import argparse
import contextlib
import json
import sys
from pathlib import Path

import numpy as np
import pandas as pd

import inverse_vol_currency as ivc
import league_core_series as lcs
import shadow_canary_rotation as scr
import shadow_etf_rotation as ser

# Première séance possible de chaque candidate : la rotation demande dix fins de mois
# complètes depuis la plus courte de ses lignes (`MMS.PA`, 2024-02-19), le canari treize.
CANDIDATES = {
    "etf-rotation-v2": {"module": ser, "issue": 34206, "start": "2024-12-02",
                        "params": {"top": ser.TOP, "look": ser.LOOK, "skip": ser.SKIP,
                                   "band": ser.BAND, "fee": ser.FEE}},
    "canary-rotation": {"module": scr, "issue": 29376, "start": "2025-03-03",
                        "params": {"top": scr.TOP, "horizons": list(scr.HORIZONS),
                                   "weights": list(scr.WEIGHTS), "canary": list(scr.CANARY),
                                   "band": scr.BAND, "fee": scr.FEE}},
}
FX_LEAD_DAYS = 10


def fetch_fx(start: str, end: str, folder: Path) -> pd.Series:
    """Clôtures Yahoo d'EURUSD, de quelques jours avant `start` à `end` (exclu)."""
    from panier_loader import ensure_symbol

    first = (pd.Timestamp(start) - pd.Timedelta(days=FX_LEAD_DAYS)).strftime("%Y-%m-%d")
    path = ensure_symbol(ivc.FX, first, end, panier_dir=folder)
    if path is None:
        raise RuntimeError(f"no data for {ivc.FX}")
    return ivc.read_close(Path(path))


def to_account(dates: list[str], net_returns: list[float], fx: pd.Series,
               account: str) -> list[float]:
    """Rendements quotidiens d'un compte en EUR, exprimés dans `account` (`EUR` ou `USD`)."""
    if account == "EUR":
        return list(net_returns)
    if account != "USD":
        raise ValueError(f"account must be EUR or USD, got {account!r}")
    idx = pd.to_datetime(dates)
    fx = fx.sort_index()
    level = fx.reindex(fx.index.union(idx)).ffill().reindex(idx).to_numpy(dtype=float)
    if np.isnan(level).any():
        raise ValueError(f"no {ivc.FX} close at or before {dates[0]}")
    r = np.asarray(net_returns, dtype=float)
    out = r.copy()
    out[1:] = (1.0 + r[1:]) * level[1:] / level[:-1] - 1.0
    return out.tolist()


def candidate_series(candidate: str, start: str, end: str, closes_dir: Path,
                     account: str = "USD") -> dict:
    """Série de la candidate ouverte le `start`, sur `[start, end)`, dans `account`."""
    spec = CANDIDATES[candidate]
    mod = spec["module"]
    with contextlib.redirect_stdout(sys.stderr):
        out = mod.replay(mod.fetch_closes(start, end, closes_dir), start, end)
        fx = fetch_fx(start, end, closes_dir) if account == "USD" else None
    return {**out, "net_returns": to_account(out["dates"], out["net_returns"], fx, account)}


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("candidate", choices=sorted(CANDIDATES))
    ap.add_argument("--out", type=Path, required=True, help="dossier du membre (hors dépôt)")
    ap.add_argument("--closes-dir", type=Path, required=True,
                    help="dossier des clôtures Yahoo, réutilisées si présentes")
    ap.add_argument("--start", help="première séance (défaut : la première possible)")
    ap.add_argument("--end", required=True, help="exclu")
    ap.add_argument("--account", choices=["usd", "eur"], default="usd")
    args = ap.parse_args(argv)

    spec = CANDIDATES[args.candidate]
    start = args.start or spec["start"]
    account = args.account.upper()
    args.closes_dir.mkdir(parents=True, exist_ok=True)
    out = candidate_series(args.candidate, start, args.end, args.closes_dir, account)
    lcs.write_series(out, args.out / lcs.SERIES)
    closes = sorted(args.closes_dir.glob("*.csv"))
    provenance = {
        "issue": spec["issue"], "candidate": args.candidate,
        "entrypoint": f"{spec['module'].__name__}.replay", "params": spec["params"],
        "account": account, "start": start, "end_excluded": args.end,
        "first": out["dates"][0], "last": out["dates"][-1], "sessions": len(out["dates"]),
        "commit": lcs._commit(),
        "closes": {p.name: lcs.sha256(p) for p in closes},
        "series_sha256": lcs.sha256(args.out / lcs.SERIES),
    }
    (args.out / lcs.PROVENANCE).write_text(json.dumps(provenance, indent=1) + "\n",
                                           encoding="utf-8")
    sys.stdout.write(f"{args.candidate}: {len(out['dates'])} sessions {out['dates'][0]} -> "
                     f"{out['dates'][-1]} ({account}) -> {args.out / lcs.SERIES}\n")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
