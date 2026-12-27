"""M20 — monthly-return forecast of the six canary pockets: DLinear vs momentum.

Harness of step 2 of the pre-registration
``docs/M20_CANARY_PREINSCRIPTION.md`` (#30577, issue #29376). Forecast layer
only: no strategy claim (Sharpe, P&L, fees) follows from this measurement.

Frozen design (from the pre-registration):

* universe: the six UCITS pockets of #28992, in order (``POCKETS_M20``);
* data: daily dividend-adjusted closes, calendar = sessions common to the six;
* target: return between the last session of month t-1 and of month t;
* candidate: DLinear ``seq_len=22``, one model per (pocket, fold, seed),
  normalisation and best-epoch selection on the train fold only;
* baselines: momentum 13612W (the frozen signal of #29376) and persistence;
* walk-forward: 5 expanding folds on the month-ends, from the first month-end
  carrying 13 months of common history to the last month-end strictly before
  the run date;
* seeds 0, 1, 7, 42, 99; DM = ``dm_test.py`` (HAC + HLN, mse) on date-joined
  errors with a shared-target check (#18190);
* §C conjunction: MSE edge >= 2 sigma cross-seed AND ``dm_p_median < 0.05``,
  a recentred leg (bias removed) and a signed bias report;
* placebo: DLinear on features lagged 3 months; if it beats a baseline the
  experiment is ``VOIDE_FUITE``;
* cluster verdict: exact one-sided binomial sign test over the six pockets.

Implementation choices the pre-registration leaves open, fixed here before any
measurement (none of them is read from the data):

* DLinear input: the last 22 daily simple returns up to the origin. Training
  origins are every session of the train fold whose 21-session forward return
  (``TRAIN_HORIZON``, one month of sessions) ends on or before the first test
  origin; evaluation origins are the month-ends, with the calendar target.
* best epoch: the epoch with the lowest MSE on the last 20 % of the training
  origins (``VAL_FRACTION``), the rest of the fold purged by ``TRAIN_HORIZON``
  sessions so that no training target overlaps a validation origin.
* momentum as a return forecast: ``score / 48``. The 13612W score is the sum of
  four annualised returns (12 r1, 4 r3, 2 r6, r12); dividing by 4 averages
  them, by 12 brings the average back to one month. No fitted parameter.
* placebo lag: 3 months = 63 sessions (``PLACEBO_LAG``) on the input window.
* per-baseline verdict: ``BEATS`` when the §C conjunction holds, ``NO BEATS``
  when its mirror holds (edge <= -2 sigma and ``dm_p_median < 0.05``),
  ``INCONCLUSIVE`` otherwise; the family state machine (``_aggregate_state``)
  is reported next to it.

Usage (the measurement itself is a later PR, see the pre-registration):
    python m20_canary_forecast.py --as-of 2026-12-06 --out <outside-the-repo>.json
"""

from __future__ import annotations

import argparse
import copy
import json
from pathlib import Path

import numpy as np
import pandas as pd
import torch
import torch.nn as nn
from scipy import stats

from bias_metrics import (
    _aggregate_state,
    _dm_centered_mse,
    _is_beaten,
    _is_beats,
    joined_pair_errors,
)
from dlinear_vol import DLinearVol, _edge_pct, _mse_without_bias
from dm_test import dm_verdict
from shadow_canary_rotation import momentum_13612w

POCKETS_M20 = ("MMS.PA", "EVAE.PA", "EQUA.PA", "EGRO.PA", "PAEEM.PA", "PTPXE.PA")
SEQ_LEN = 22
TRAIN_HORIZON = 21
PLACEBO_LAG = 63
MOMENTUM_SCALE = 48.0
N_FOLDS = 5
SEEDS = (0, 1, 7, 42, 99)
HISTORY_ANCHORS = 13
EPOCHS = 100
LR = 1e-3
BATCH = 32
VAL_FRACTION = 0.2
ALPHA = 0.05
MIN_ORIGINS = 10   # dm_test refuses fewer than 10 paired observations
BASELINES = ("momentum_13612w", "persistence")


def common_closes(closes: dict[str, pd.Series], pockets=POCKETS_M20) -> pd.DataFrame:
    """Closes of ``pockets`` on the sessions common to all of them, in ``pockets`` order."""
    missing = [p for p in pockets if p not in closes]
    if missing:
        raise ValueError(f"missing closes for {missing}")
    frame = pd.concat({p: closes[p].sort_index() for p in pockets}, axis=1, join="inner")
    frame = frame.dropna()
    if (frame <= 0).any().any():
        raise ValueError("non-positive close in the common calendar")
    return frame


def month_end_sessions(index: pd.DatetimeIndex, as_of: pd.Timestamp) -> pd.DatetimeIndex:
    """Last session of each calendar month strictly before the month of ``as_of``."""
    index = pd.DatetimeIndex(index).sort_values()
    current = pd.Timestamp(as_of).to_period("M")
    periods = index.to_period("M")
    keep = periods < current
    last = pd.Series(index[keep], index=periods[keep]).groupby(level=0).max()
    return pd.DatetimeIndex(last.to_numpy())


def fold_blocks(n_origins: int, n_folds: int = N_FOLDS) -> list[np.ndarray]:
    """Contiguous test blocks over the origins, earliest first (expanding train)."""
    if n_origins < n_folds:
        raise ValueError(f"{n_origins} origins cannot fill {n_folds} folds")
    return [b for b in np.array_split(np.arange(n_origins), n_folds)]


def baseline_forecasts(prices: pd.DataFrame, anchors: pd.DatetimeIndex,
                       origins: pd.DatetimeIndex) -> dict[str, pd.DataFrame]:
    """Momentum 13612W (as ``score / 48``) and persistence at each origin."""
    mom, pers = [], []
    for date in origins:
        mom.append(momentum_13612w(prices, anchors, date) / MOMENTUM_SCALE)
        k = anchors.get_loc(date)
        pers.append(prices.loc[anchors[k]] / prices.loc[anchors[k - 1]] - 1.0)
    return {
        "momentum_13612w": pd.DataFrame(mom, index=origins),
        "persistence": pd.DataFrame(pers, index=origins),
    }


def monthly_targets(prices: pd.DataFrame, anchors: pd.DatetimeIndex,
                    origins: pd.DatetimeIndex) -> pd.DataFrame:
    """Return from each origin month-end to the next month-end."""
    rows = []
    for date in origins:
        k = anchors.get_loc(date)
        rows.append(prices.loc[anchors[k + 1]] / prices.loc[anchors[k]] - 1.0)
    return pd.DataFrame(rows, index=origins)


def _window(returns: np.ndarray, t: int, lag: int) -> np.ndarray:
    return returns[t - lag - SEQ_LEN + 1:t - lag + 1]


def training_samples(prices: np.ndarray, cutoff: int, lag: int = 0,
                     horizon: int = TRAIN_HORIZON) -> tuple[np.ndarray, np.ndarray, np.ndarray]:
    """Daily training origins whose forward return ends on or before ``cutoff``.

    Returns ``(x, y, positions)``: ``x`` the 22 daily returns ending ``lag``
    sessions before the origin, ``y`` the ``horizon``-session forward return.
    """
    returns = np.empty_like(prices, dtype=float)
    returns[0] = np.nan
    returns[1:] = prices[1:] / prices[:-1] - 1.0
    pos = np.arange(SEQ_LEN + lag, cutoff - horizon + 1)
    if len(pos) == 0:
        return np.empty((0, SEQ_LEN)), np.empty(0), pos
    x = np.stack([_window(returns, t, lag) for t in pos])
    y = prices[pos + horizon] / prices[pos] - 1.0
    return x, y, pos


def fit_dlinear(x: np.ndarray, y: np.ndarray, pos: np.ndarray, seed: int,
                epochs: int = EPOCHS, lr: float = LR,
                horizon: int = TRAIN_HORIZON) -> dict:
    """DLinear fitted on the fold, best epoch chosen on its purged tail.

    Normalisation statistics come from the training part only; the validation
    tail is the last ``VAL_FRACTION`` of the origins, and the training part
    stops ``horizon`` sessions before it.
    """
    torch.manual_seed(seed)
    np.random.seed(seed)
    n_val = max(1, int(round(VAL_FRACTION * len(pos))))
    val_start = pos[-n_val]
    train = pos + horizon <= val_start
    val = pos >= val_start
    if train.sum() < 10:
        raise ValueError(f"only {int(train.sum())} training origins before the validation tail")
    x_mean, x_std = float(x[train].mean()), max(float(x[train].std()), 1e-12)
    y_mean, y_std = float(y[train].mean()), max(float(y[train].std()), 1e-12)

    def tensors(mask):
        xt = torch.tensor((x[mask] - x_mean) / x_std, dtype=torch.float32)
        yt = torch.tensor((y[mask] - y_mean) / y_std, dtype=torch.float32)
        return xt, yt

    x_tr, y_tr = tensors(train)
    x_va, y_va = tensors(val)
    model = DLinearVol(seq_len=SEQ_LEN, horizon=1)
    optimizer = torch.optim.AdamW(model.parameters(), lr=lr, weight_decay=1e-4)
    loader = torch.utils.data.DataLoader(
        torch.utils.data.TensorDataset(x_tr, y_tr), batch_size=BATCH, shuffle=True,
        generator=torch.Generator().manual_seed(seed),
    )
    best_loss, best_state, best_epoch = float("inf"), copy.deepcopy(model.state_dict()), 0
    for epoch in range(1, epochs + 1):
        model.train()
        for xb, yb in loader:
            loss = nn.functional.mse_loss(model(xb).squeeze(-1), yb)
            optimizer.zero_grad()
            loss.backward()
            nn.utils.clip_grad_norm_(model.parameters(), 1.0)
            optimizer.step()
        model.eval()
        with torch.no_grad():
            val_loss = float(nn.functional.mse_loss(model(x_va).squeeze(-1), y_va))
        if val_loss < best_loss:
            best_loss, best_state, best_epoch = val_loss, copy.deepcopy(model.state_dict()), epoch
    model.load_state_dict(best_state)
    model.eval()
    return {"model": model, "x": (x_mean, x_std), "y": (y_mean, y_std),
            "best_epoch": best_epoch, "n_train": int(train.sum()), "n_val": int(val.sum())}


def forecast_pocket(prices: pd.Series, origins: pd.DatetimeIndex, blocks: list[np.ndarray],
                    seed: int, lag: int = 0, epochs: int = EPOCHS) -> tuple[pd.Series, list[int]]:
    """DLinear forecasts of one pocket at every origin, one model per fold."""
    values = prices.to_numpy(dtype=float)
    returns = np.empty_like(values)
    returns[0] = np.nan
    returns[1:] = values[1:] / values[:-1] - 1.0
    positions = prices.index.get_indexer(origins)
    if (positions < 0).any():
        raise ValueError("an origin is not a session of the common calendar")
    out = pd.Series(np.nan, index=origins, dtype=float)
    best_epochs = []
    for block in blocks:
        x, y, pos = training_samples(values, int(positions[block[0]]), lag=lag)
        fit = fit_dlinear(x, y, pos, seed, epochs=epochs)
        best_epochs.append(fit["best_epoch"])
        (x_mean, x_std), (y_mean, y_std) = fit["x"], fit["y"]
        inputs = np.stack([_window(returns, int(positions[i]), lag) for i in block])
        with torch.no_grad():
            pred = fit["model"](torch.tensor((inputs - x_mean) / x_std, dtype=torch.float32))
        out.iloc[block] = pred.squeeze(-1).numpy() * y_std + y_mean
    return out, best_epochs


def compare(model_fc: pd.Series, baseline_fc: pd.Series, targets: pd.Series) -> dict:
    """One seed against one baseline: MSE edge, DM, recentred DM, signed biases."""
    joined = joined_pair_errors(model_fc, targets, baseline_fc, targets)
    e_model, e_base = joined["a_errors"], joined["b_errors"]
    mse_model, mse_base = float(np.mean(e_model ** 2)), float(np.mean(e_base ** 2))
    dm = dm_verdict(e_model, e_base, horizon=1, loss_fn="mse")
    centred = _dm_centered_mse(e_model, e_base, horizon=1)
    return {
        "n": joined["n_joined"],
        "mse_model": mse_model,
        "mse_baseline": mse_base,
        "edge_pct": _edge_pct(mse_base, mse_model),
        "edge_centred_pct": _edge_pct(_mse_without_bias(e_base), _mse_without_bias(e_model)),
        "dm_pvalue": float(dm["p_value"]),
        "dm_verdict": str(dm["verdict"]),
        "dm_centred_pvalue": float(centred["dm_pvalue"]),
        "dm_centred_verdict": str(centred["dm_verdict"]),
        "bias_model": float(np.mean(e_model)),
        "bias_baseline": float(np.mean(e_base)),
    }


def _conjunction(edges: list[float], p_values: list[float]) -> dict:
    edges_arr = np.asarray(edges, dtype=float)
    n = int(np.isfinite(edges_arr).sum())
    mean = float(np.nanmean(edges_arr)) if n else float("nan")
    std = float(np.nanstd(edges_arr)) if n > 1 else 0.0
    p_median = float(np.nanmedian(p_values)) if len(p_values) else float("nan")
    dm_leg = p_median < ALPHA

    def sigma(m: float) -> bool:
        return n >= 4 and m > 0 and (std < 1e-10 or m >= 2 * std)

    if sigma(mean) and dm_leg:
        verdict = "BEATS"
    elif sigma(-mean) and dm_leg:
        verdict = "NO BEATS"
    else:
        verdict = "INCONCLUSIVE"
    return {"mean_edge_pct": mean, "std_edge_pct": std, "dm_p_median": p_median,
            "sigma_leg": sigma(mean), "dm_leg": dm_leg, "verdict": verdict}


def aggregate_seeds(rows: list[dict]) -> dict:
    """§C conjunction across seeds, raw and recentred legs, plus the family state."""
    raw = _conjunction([r["edge_pct"] for r in rows], [r["dm_pvalue"] for r in rows])
    centred = _conjunction([r["edge_centred_pct"] for r in rows],
                           [r["dm_centred_pvalue"] for r in rows])
    n_beats = sum(_is_beats(r["dm_verdict"]) for r in rows)
    n_beaten = sum(_is_beaten(r["dm_verdict"]) for r in rows)
    return {
        "n_seeds": len(rows),
        **raw,
        "centred": centred,
        "family_state": _aggregate_state(n_beats, n_beaten, len(rows), raw["dm_p_median"]),
        "n_beats": n_beats,
        "n_beaten": n_beaten,
        "bias_model_mean": float(np.mean([r["bias_model"] for r in rows])),
        "bias_baseline": float(np.mean([r["bias_baseline"] for r in rows])),
    }


def cluster_sign_test(mean_edges: list[float], alpha: float = ALPHA) -> dict:
    """Exact one-sided binomial sign test over the pockets (H1: the model wins more often)."""
    edges = [e for e in mean_edges if np.isfinite(e)]
    wins = sum(e > 0 for e in edges)
    n = len(edges)

    def tail(side: str) -> float:
        return float(stats.binomtest(wins, n, 0.5, alternative=side).pvalue) if n else float("nan")

    p_greater, p_less = tail("greater"), tail("less")
    if p_greater < alpha:
        verdict = "BEATS"
    elif p_less < alpha:
        verdict = "NO BEATS"
    else:
        verdict = "INCONCLUSIVE"
    return {"wins": wins, "n": n, "p_greater": p_greater, "p_less": p_less, "verdict": verdict}


def experiment_verdict(placebo: dict[str, dict[str, dict]], cluster: dict[str, dict]) -> str:
    """``VOIDE_FUITE`` as soon as the placebo beats a baseline on one pocket."""
    for per_baseline in placebo.values():
        for agg in per_baseline.values():
            if agg["verdict"] == "BEATS":
                return "VOIDE_FUITE"
    verdicts = {c["verdict"] for c in cluster.values()}
    if verdicts == {"BEATS"}:
        return "BEATS"
    if "NO BEATS" in verdicts:
        return "NO BEATS"
    return "INCONCLUSIVE"


def run_m20(closes: dict[str, pd.Series], as_of: str, seeds=SEEDS, epochs: int = EPOCHS,
            n_folds: int = N_FOLDS, pockets=POCKETS_M20) -> dict:
    """Whole measurement on given closes, without network."""
    prices = common_closes(closes, pockets)
    anchors = month_end_sessions(prices.index, pd.Timestamp(as_of))
    needed = HISTORY_ANCHORS + max(n_folds, MIN_ORIGINS)
    if len(anchors) < needed:
        raise ValueError(f"{len(anchors)} month-ends: fewer than {needed}")
    origins = anchors[HISTORY_ANCHORS - 1:-1]
    blocks = fold_blocks(len(origins), n_folds)
    targets = monthly_targets(prices, anchors, origins)
    baselines = baseline_forecasts(prices, anchors, origins)

    per_pocket, placebo, forecasts = {}, {}, {}
    for pocket in pockets:
        rows = {b: [] for b in BASELINES}
        rows_placebo = {b: [] for b in BASELINES}
        forecasts[pocket] = {}
        for seed in seeds:
            fc, best = forecast_pocket(prices[pocket], origins, blocks, seed, epochs=epochs)
            fc_placebo, _ = forecast_pocket(prices[pocket], origins, blocks, seed,
                                            lag=PLACEBO_LAG, epochs=epochs)
            forecasts[pocket][seed] = {"dlinear": fc, "placebo": fc_placebo, "best_epochs": best}
            for b in BASELINES:
                rows[b].append(compare(fc, baselines[b][pocket], targets[pocket]))
                rows_placebo[b].append(compare(fc_placebo, baselines[b][pocket], targets[pocket]))
        per_pocket[pocket] = {b: aggregate_seeds(rows[b]) for b in BASELINES}
        placebo[pocket] = {b: aggregate_seeds(rows_placebo[b]) for b in BASELINES}

    cluster = {b: cluster_sign_test([per_pocket[p][b]["mean_edge_pct"] for p in pockets])
               for b in BASELINES}
    return {
        "design": {"pockets": list(pockets), "seq_len": SEQ_LEN, "train_horizon": TRAIN_HORIZON,
                   "placebo_lag": PLACEBO_LAG, "momentum_scale": MOMENTUM_SCALE,
                   "n_folds": n_folds, "seeds": list(seeds), "epochs": epochs,
                   "val_fraction": VAL_FRACTION, "alpha": ALPHA, "as_of": str(as_of)},
        "first_origin": str(origins[0].date()),
        "last_origin": str(origins[-1].date()),
        "n_origins": len(origins),
        "fold_sizes": [len(b) for b in blocks],
        "per_pocket": per_pocket,
        "placebo": placebo,
        "cluster": cluster,
        "verdict": experiment_verdict(placebo, cluster),
        "forecasts": forecasts,
        "targets": targets,
        "baselines": baselines,
    }


def fetch_closes_yahoo(pockets=POCKETS_M20, start: str = "2000-01-01") -> dict[str, pd.Series]:
    """Daily dividend-adjusted closes (network; used by the CLI only)."""
    import yfinance as yf

    out = {}
    for ticker in pockets:
        data = yf.download(ticker, start=start, auto_adjust=True, progress=False)
        close = data["Close"]
        if isinstance(close, pd.DataFrame):
            close = close.iloc[:, 0]
        out[ticker] = close.dropna()
    return out


def _json_ready(result: dict) -> dict:
    slim = {k: v for k, v in result.items() if k not in ("forecasts", "targets", "baselines")}
    slim["forecasts"] = {
        p: {str(s): {"dlinear": {str(d.date()): float(v) for d, v in f["dlinear"].items()},
                     "placebo": {str(d.date()): float(v) for d, v in f["placebo"].items()},
                     "best_epochs": f["best_epochs"]}
            for s, f in per_seed.items()}
        for p, per_seed in result["forecasts"].items()
    }
    return slim


def main() -> None:
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--as-of", required=True, help="run date (YYYY-MM-DD)")
    ap.add_argument("--out", type=Path, required=True)
    ap.add_argument("--epochs", type=int, default=EPOCHS)
    args = ap.parse_args()
    result = run_m20(fetch_closes_yahoo(), args.as_of, epochs=args.epochs)
    args.out.write_text(json.dumps(_json_ready(result), indent=2), encoding="utf-8")
    print(f"verdict={result['verdict']} origins={result['n_origins']} "
          f"first={result['first_origin']} last={result['last_origin']}")
    for b, c in result["cluster"].items():
        print(f"  {b}: {c['wins']}/{c['n']} pockets, p={c['p_greater']:.4f} -> {c['verdict']}")


if __name__ == "__main__":
    main()
