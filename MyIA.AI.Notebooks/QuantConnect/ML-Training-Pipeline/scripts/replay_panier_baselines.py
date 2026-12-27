"""Rejeu du panier RF / XGBoost de la section « Stage -1 » du registre (#33800).

Le tableau d'origine comptait BEATS dès que l'écart à la classe majoritaire était
positif : une graine, quatre fenêtres jugées sur cinq (#33563), aucun test. Ce script
rejoue les mêmes 26 actifs sur les mêmes fichiers, en quatre bras :

A. reproduction : fenêtres, graine et critère d'origine ;
B. cinq fenêtres : comme A, avec le découpeur corrigé ;
C. jugement : cinq graines, référence connue au moment de prévoir, Diebold-Mariano + Holm ;
D. placebo : comme B, avec la cible décalée en boucle (rien à prévoir).

Usage :
    python replay_panier_baselines.py                        # les 26 actifs, quatre bras
    python replay_panier_baselines.py --symbols SPY BTC-USD  # essai rapide, rien d'écrit
"""

from __future__ import annotations

import argparse
import csv
import hashlib
import json
import math
import os
import platform
import time
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path

import numpy as np
import pandas as pd

from dm_test import diebold_mariano_test
from features import FeatureEngineer
from hmm_regime_significance import holm
from panier_loader import PANIER_GROUPS
from train_classification import create_classifier
from walk_forward import WalkForwardSplitter

SCRIPTS_DIR = Path(__file__).resolve().parent
DEFAULT_DATA_DIR = SCRIPTS_DIR.parent.parent / "datasets" / "panier"
RESULTS_DIR = SCRIPTS_DIR / "results" / "panier_postfix_replay"

SNAPSHOT = "2015-01-01_2026-05-04"
MODELS = ("rf", "xgb")
SEEDS = (0, 1, 7, 42, 99)
SHIFTS = (0.20, 0.35, 0.50, 0.65, 0.80)
N_SPLITS, GAP = 5, 5
N_ESTIMATORS, MAX_DEPTH, LOOKBACK = 200, 8, 20
FIT_SHARE = 0.85
ALPHA = 0.05
# Quantiles normaux : test bilatéral à 5 %, puissance de 80 %.
POWER_FACTOR = 1.959964 + 0.841621
# Indices sans volume échangé : leurs indicateurs de volume sont vides ou constants.
NO_VOLUME_SYMBOLS = ("VIX",)
VOLUME_INDICATORS = ("volume_ratio", "obv")

Window = tuple[np.ndarray, np.ndarray]


# --------------------------------------------------------------------------- données


def snapshot_path(data_dir: Path, symbol: str) -> Path:
    """Fichier figé du run d'origine (un seul instantané, jamais la concaténation)."""
    stem = "^VIX" if symbol == "VIX" else symbol.replace("-", "_")
    return data_dir / f"{stem}_{SNAPSHOT}.csv"


def load_raw(path: Path) -> pd.DataFrame:
    return pd.read_csv(path, parse_dates=["Date"], index_col="Date")


def indicators_for(symbol: str) -> list[str]:
    names = list(FeatureEngineer.ALL_INDICATORS)
    if symbol in NO_VOLUME_SYMBOLS:
        names = [n for n in names if n not in VOLUME_INDICATORS]
    return names


def build_features(raw: pd.DataFrame, symbol: str) -> pd.DataFrame:
    engineer = FeatureEngineer(lookback=LOOKBACK, indicators=indicators_for(symbol))
    return engineer.transform(raw, add_target=False)


def build_dataset(raw: pd.DataFrame, symbol: str) -> tuple[pd.DataFrame, np.ndarray]:
    """Variables et cible, dans l'ordre exact de `train_classification.main`."""
    features = build_features(raw, symbol)
    features["target"] = (raw["Close"].pct_change().shift(-1) > 0.001).astype(int)
    features = features.dropna()
    return features.drop(columns=["target"]), features["target"].to_numpy()


def causality_gap(raw: pd.DataFrame, symbol: str, cuts: tuple[float, ...] = (0.5, 0.75, 0.95)) -> float:
    """Plus grand écart relatif entre variables calculées sur historique tronqué et complet.

    Zéro (à l'arrondi machine près) : aucune variable ne lit le futur.
    """
    full = build_features(raw, symbol)
    worst = 0.0
    for cut in cuts:
        stop = int(len(raw) * cut)
        part = build_features(raw.iloc[:stop], symbol)
        ref = full.loc[part.index, part.columns]
        if len(part) == 0:
            raise ValueError(f"{symbol}: aucune ligne de variables avant la coupe {cut}")
        diff = (part - ref).abs() / (1.0 + ref.abs())
        worst = max(worst, float(diff.to_numpy().max()))
    return worst


# -------------------------------------------------------------------------- fenêtres


def legacy_windows(n_samples: int, n_splits: int = N_SPLITS, gap: int = GAP) -> list[Window]:
    """Fenêtres du découpeur d'avant #33563 : la dernière dépasse les données et se perd."""
    test_size = max(1, (n_samples // 2) // n_splits)
    step = max(1, (n_samples - test_size) // n_splits)
    windows = []
    for i in range(n_splits):
        train_end = min((i + 1) * step, n_samples - test_size)
        start = train_end + gap
        if start + test_size > n_samples:
            break
        windows.append((np.arange(train_end), np.arange(start, start + test_size)))
    return windows


def current_windows(n_samples: int, n_splits: int = N_SPLITS, gap: int = GAP) -> list[Window]:
    return list(WalkForwardSplitter(n_splits=n_splits, gap=gap).split(np.zeros(n_samples)))


# ---------------------------------------------------------------------------- calcul


def fit_predict(x: np.ndarray, y: np.ndarray, window: Window, model: str, seed: int | None) -> np.ndarray:
    """Prévisions d'une fenêtre : normalisation et apprentissage sur les 85 premiers %."""
    from sklearn.preprocessing import StandardScaler

    train, test = window
    fit = train[: int(len(train) * FIT_SHARE)]
    scaler = StandardScaler().fit(x[fit])
    clf = create_classifier(model, N_ESTIMATORS, MAX_DEPTH)
    clf.set_params(n_jobs=1)
    if seed is not None:
        clf.set_params(random_state=seed)
    clf.fit(scaler.transform(x[fit]), y[fit])
    return np.asarray(clf.predict(scaler.transform(x[test]))).astype(int)


def run_cell(task: tuple[str, str, str]) -> dict:
    """Toutes les prévisions d'un couple (actif, modèle), pour les quatre bras."""
    data_dir, symbol, model = task
    x_frame, y = build_dataset(load_raw(snapshot_path(Path(data_dir), symbol)), symbol)
    x = x_frame.to_numpy()
    old, new = legacy_windows(len(y)), current_windows(len(y))

    def predict(windows: list[Window], target: np.ndarray, seed: int | None) -> list[np.ndarray]:
        return [fit_predict(x, target, w, model, seed) for w in windows]

    placebo = {}
    for share in SHIFTS:
        rolled = np.roll(y, int(len(y) * share))
        placebo[share] = hindsight_score(rolled, new, predict(new, rolled, None))
    return {
        "symbol": symbol,
        "model": model,
        "n_rows": len(y),
        "n_features": x.shape[1],
        "dates": x_frame.index,
        "y": y,
        "windows_old": old,
        "windows_new": new,
        "arm_a": hindsight_score(y, old, predict(old, y, None)),
        "arm_b": hindsight_score(y, new, predict(new, y, None)),
        "preds_c": {seed: predict(new, y, seed) for seed in SEEDS},
        "arm_d": placebo,
    }


# --------------------------------------------------------------------------- critères


def hindsight_score(y: np.ndarray, windows: list[Window], preds: list[np.ndarray]) -> dict:
    """Critère d'origine : exactitude moins classe majoritaire des dates de test.

    Cette référence n'est connue qu'après coup : elle est plus exigeante que ce qu'une
    règle constante pouvait faire à l'avance.
    """
    truth = np.concatenate([y[test] for _, test in windows])
    guess = np.concatenate(preds)
    accuracy = float(np.mean(truth == guess))
    up = float(np.mean(truth == 1))
    majority = max(up, 1.0 - up)
    return {
        "n_windows": len(windows),
        "n_days": int(len(truth)),
        "accuracy": round(accuracy, 4),
        "majority": round(majority, 4),
        "gain": round(round(accuracy, 4) - majority, 4),
    }


def majority_reference(y: np.ndarray, windows: list[Window]) -> list[np.ndarray]:
    """Classe majoritaire de chaque fenêtre d'entraînement, répétée sur la fenêtre de test."""
    return [np.full(len(test), int(np.mean(y[train]) >= 0.5)) for train, test in windows]


def paired_test(loss_model: np.ndarray, loss_ref: np.ndarray) -> dict:
    """Gain moyen (référence moins modèle), p de Diebold-Mariano et écart détectable."""
    res = diebold_mariano_test(loss_model, loss_ref, loss_fn="mae")
    std_error = math.sqrt(res.hac_variance / res.n_observations)
    return {
        "gain": -res.mean_loss_diff,
        "p_value": res.p_value,
        "std_error": std_error,
        "min_detectable": POWER_FACTOR * std_error,
        "n_days": res.n_observations,
        "lag": res.lag_truncation,
    }


def verdict(gain: float, seed_gains: list[float], p_holm: float) -> str:
    if p_holm < ALPHA and gain > 0 and all(g > 0 for g in seed_gains):
        return "BEATS"
    if p_holm < ALPHA and gain < 0 and all(g < 0 for g in seed_gains):
        return "PERD"
    return "INDECIS"


def judge_cell(cell: dict) -> tuple[dict, pd.DataFrame]:
    """Bras C d'une cellule : statistiques avant Holm, et pertes datées pour le groupe."""
    y, windows = cell["y"], cell["windows_new"]
    test = np.concatenate([t for _, t in windows])
    truth = y[test]
    # Le lendemain du dernier jour n'existe pas : sa cible (0) est fictive, on ne la note pas.
    scored = test != len(y) - 1
    window_id = np.concatenate([np.full(len(t), i) for i, (_, t) in enumerate(windows)])[scored]
    loss_ref = (np.concatenate(majority_reference(y, windows)) != truth).astype(float)[scored]
    losses = np.stack([
        (np.concatenate(cell["preds_c"][seed]) != truth).astype(float)[scored] for seed in SEEDS
    ])
    mean_loss = losses.mean(axis=0)
    up = float(np.mean(truth[scored] == 1))
    stats = paired_test(mean_loss, loss_ref)
    stats["accuracy"] = float(1.0 - mean_loss.mean())
    stats["reference_accuracy"] = float(1.0 - loss_ref.mean())
    stats["gain_vs_hindsight"] = stats["accuracy"] - max(up, 1.0 - up)
    stats["seed_gains"] = [float(loss_ref.mean() - row.mean()) for row in losses]
    stats["window_gains"] = [
        float((loss_ref - mean_loss)[window_id == i].mean()) for i in range(len(windows))
    ]
    dated = pd.DataFrame(
        {"model": mean_loss, "reference": loss_ref}, index=pd.DatetimeIndex(cell["dates"][test[scored]])
    )
    return stats, dated


def group_test(dated: list[pd.DataFrame]) -> dict:
    """Pertes moyennes par date sur les actifs notés ce jour-là, puis un seul test."""
    daily = pd.concat(dated).groupby(level=0)
    means = daily.mean().sort_index()
    stats = paired_test(means["model"].to_numpy(), means["reference"].to_numpy())
    stats["days_with_all"] = int((daily.size() == len(dated)).sum())
    return stats


# ---------------------------------------------------------------------------- rapport


def symbol_groups() -> dict[str, str]:
    return {s: g for g, members in PANIER_GROUPS.items() for s in members}


def read_published(path: Path) -> dict[tuple[str, str], tuple[float, float]]:
    """Tableau publié le 06/05/2026 : (actif, modèle) -> (exactitude, écart)."""
    with path.open(encoding="utf-8", newline="") as handle:
        return {
            (row["symbol"], row["model"]): (float(row["accuracy"]), float(row["gain"]))
            for row in csv.DictReader(handle)
        }


def rounded(value):
    if isinstance(value, float):
        return round(value, 5)
    if isinstance(value, dict):
        return {str(k): rounded(v) for k, v in value.items()}
    if isinstance(value, (list, tuple)):
        return [rounded(v) for v in value]
    return value


def assemble(cells: list[dict], published: dict) -> dict:
    groups = symbol_groups()
    judged = {(c["symbol"], c["model"]): judge_cell(c) for c in cells}
    p_holm = holm({f"{s}|{m}": st["p_value"] for (s, m), (st, _) in judged.items()})

    rows = []
    for cell in cells:
        key = (cell["symbol"], cell["model"])
        stats = judged[key][0]
        adjusted = p_holm[f"{key[0]}|{key[1]}"]
        dates = cell["dates"]
        rows.append({
            "symbol": key[0],
            "model": key[1],
            "group": groups[key[0]],
            "n_rows": cell["n_rows"],
            "n_features": cell["n_features"],
            "published": published.get(key),
            "arm_a": cell["arm_a"],
            "arm_b": cell["arm_b"],
            "arm_c": {
                **stats,
                "p_holm": adjusted,
                "verdict": verdict(stats["gain"], stats["seed_gains"], adjusted),
            },
            "arm_d_gains": {str(k): v["gain"] for k, v in cell["arm_d"].items()},
            "test_windows": [
                [str(dates[t[0]].date()), str(dates[t[-1]].date())] for _, t in cell["windows_new"]
            ],
        })

    crypto = {
        m: group_test([judged[(s, m)][1] for s in PANIER_GROUPS["crypto"] if (s, m) in judged])
        for m in MODELS
        if any((s, m) in judged for s in PANIER_GROUPS["crypto"])
    }
    if crypto:
        for m, adjusted in holm({m: t["p_value"] for m, t in crypto.items()}).items():
            crypto[m]["p_holm"] = adjusted
    return {"totals": totals(rows), "crypto_group": crypto, "cells": rows}


def positives(rows: list[dict], arm: str) -> int:
    return sum(r[arm]["gain"] > 0 for r in rows)


def placebo_positives(rows: list[dict]) -> list[int]:
    return [sum(r["arm_d_gains"][str(s)] > 0 for r in rows) for s in SHIFTS]


def totals(rows: list[dict]) -> dict:
    """Comptes par bras ; VIX à part, sa ligne publiée ne vient pas de ce pipeline."""
    known = [r for r in rows if r["symbol"] not in NO_VOLUME_SYMBOLS and r["published"]]
    crypto = [r for r in rows if r["group"] == "crypto"]
    moves = [abs(r["arm_a"]["gain"] - r["published"][1]) for r in known]
    # Même classe majoritaire (à l'arrondi près) : mêmes dates de test que le run publié.
    same_dates = [
        abs(r["arm_a"]["majority"] - (r["published"][0] - r["published"][1])) < 1.6e-4 for r in known
    ]
    verdicts = [r["arm_c"]["verdict"] for r in rows]
    return {
        "n_cells": len(rows),
        "published_positive_without_vix": sum(r["published"][1] > 0 for r in known),
        "arm_a_cells_compared": len(known),
        "arm_a_same_majority": sum(same_dates),
        "arm_a_positive_without_vix": positives(known, "arm_a"),
        "arm_a_same_sign": sum((r["arm_a"]["gain"] > 0) == (r["published"][1] > 0) for r in known),
        "arm_a_mean_abs_move": float(np.mean(moves)) if moves else None,
        "arm_a_max_abs_move": float(np.max(moves)) if moves else None,
        "arm_b_positive": positives(rows, "arm_b"),
        "arm_b_positive_crypto": positives(crypto, "arm_b"),
        "arm_c_verdicts": {v: verdicts.count(v) for v in ("BEATS", "PERD", "INDECIS")},
        "arm_d_positive_per_shift": placebo_positives(rows),
        "arm_d_positive_per_shift_crypto": placebo_positives(crypto),
    }


def versions() -> dict:
    import sklearn
    import xgboost

    return {
        "python": platform.python_version(),
        "numpy": np.__version__,
        "pandas": pd.__version__,
        "scikit-learn": sklearn.__version__,
        "xgboost": xgboost.__version__,
    }


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    parser.add_argument("--data-dir", type=Path, default=DEFAULT_DATA_DIR)
    parser.add_argument("--symbols", nargs="+", help="Essai sur quelques actifs : rien n'est écrit")
    parser.add_argument("--workers", type=int, default=max(1, (os.cpu_count() or 2) // 2))
    args = parser.parse_args()

    symbols = args.symbols or list(symbol_groups())
    fingerprints, causality = {}, {}
    for symbol in symbols:
        path = snapshot_path(args.data_dir, symbol)
        fingerprints[symbol] = hashlib.sha256(path.read_bytes()).hexdigest()
        causality[symbol] = causality_gap(load_raw(path), symbol)
    print(f"Variables sur historique tronqué : écart relatif maximal {max(causality.values()):.2e}")

    # Un fil de calcul par processus : sans cela chacun réserve la mémoire de tous les coeurs.
    for name in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS"):
        os.environ.setdefault(name, "1")
    started = time.time()
    tasks = [(str(args.data_dir), s, m) for s in symbols for m in MODELS]
    cells = []
    with ProcessPoolExecutor(max_workers=args.workers) as pool:
        for cell in pool.map(run_cell, tasks):
            cells.append(cell)
            print(f"[{time.time() - started:6.0f} s] {cell['symbol']:8s} {cell['model']:3s} "
                  f"A {cell['arm_a']['gain']:+.4f}  B {cell['arm_b']['gain']:+.4f}", flush=True)

    report = assemble(cells, read_published(RESULTS_DIR / "published_2026-05-06.csv"))
    print(json.dumps(rounded(report["totals"]), indent=2, ensure_ascii=False))
    print(json.dumps(rounded(report["crypto_group"]), indent=2, ensure_ascii=False))
    if args.symbols:
        print("Essai partiel : aucun fichier écrit.")
        return
    header = {
        "issue": 33800,
        "snapshot": SNAPSHOT,
        "settings": {
            "models": MODELS, "seeds": SEEDS, "n_splits": N_SPLITS, "gap": GAP,
            "n_estimators": N_ESTIMATORS, "max_depth": MAX_DEPTH, "lookback": LOOKBACK,
            "fit_share": FIT_SHARE, "placebo_shifts": SHIFTS,
        },
        "versions": versions(),
        "causality_max_relative_gap": f"{max(causality.values()):.2e}",
        "data_sha256": fingerprints,
    }
    RESULTS_DIR.mkdir(parents=True, exist_ok=True)
    out = RESULTS_DIR / "summary.json"
    out.write_text(json.dumps(rounded({**header, **report}), indent=1, ensure_ascii=False) + "\n",
                   encoding="utf-8", newline="\n")
    print(f"Écrit : {out}")


if __name__ == "__main__":
    main()
