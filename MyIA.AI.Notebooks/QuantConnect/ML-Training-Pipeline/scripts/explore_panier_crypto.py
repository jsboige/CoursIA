"""Que contient le gain du groupe crypto ? Contrôle exploratoire, hors protocole de #33800.

Le rejeu du panier trouve un gain sur le groupe crypto avec la forêt aléatoire. Ce script a été
écrit APRÈS avoir vu ce résultat : ses p-valeurs décrivent, elles ne confirment rien. Il
compare, sur les mêmes jours notés :

- les deux modèles appris (cinq graines) ;
- une règle d'une ligne, sans apprentissage : demain est l'inverse d'aujourd'hui ;
- deux références constantes : la classe majoritaire de l'entraînement, et « jamais de hausse »,
  la meilleure constante sur les dates de test (connue seulement après coup).

Usage :
    python explore_panier_crypto.py --data-dir <dossier des fichiers du panier>
"""

from __future__ import annotations

import argparse
import json
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path

import numpy as np
import pandas as pd

import replay_panier_baselines as replay
from panier_loader import PANIER_GROUPS

RISE = 0.001  # seuil de la cible du panier
PAIRS = (
    ("retournement", "majorite_entrainement"),
    ("rf", "jamais_hausse"),
    ("xgb", "jamais_hausse"),
    ("retournement", "jamais_hausse"),
    ("rf", "retournement"),
    ("xgb", "retournement"),
)


def reversal_rule(raw: pd.DataFrame, dates: pd.DatetimeIndex) -> np.ndarray:
    """Prévoit une hausse demain si, et seulement si, aujourd'hui n'est pas une hausse."""
    rose_today = raw["Close"].pct_change() > RISE
    return (~rose_today).astype(int).reindex(dates).to_numpy()


def seeded_predictions(task: tuple[str, str, str]) -> tuple[str, str, np.ndarray]:
    """Prévisions d'un modèle sur les cinq fenêtres, une ligne par graine."""
    data_dir, symbol, model = task
    x_frame, y = replay.build_dataset(replay.load_raw(replay.snapshot_path(Path(data_dir), symbol)), symbol)
    x, windows = x_frame.to_numpy(), replay.current_windows(len(y))
    rows = [
        np.concatenate([replay.fit_predict(x, y, w, model, seed) for w in windows])
        for seed in replay.SEEDS
    ]
    return symbol, model, np.stack(rows)


def daily_losses(y: np.ndarray, dates: pd.DatetimeIndex, guesses: dict[str, np.ndarray]) -> pd.DataFrame:
    """Une colonne d'erreurs (0 à 1) par méthode, sur les jours de test notés."""
    windows = replay.current_windows(len(y))
    test = np.concatenate([t for _, t in windows])
    scored = test != len(y) - 1  # même exclusion que le bras C : la dernière cible est fictive
    truth = y[test]
    constant = {
        "majorite_entrainement": np.concatenate(replay.majority_reference(y, windows)),
        "jamais_hausse": np.zeros(len(test), dtype=int),
    }
    columns = {
        name: np.mean(np.atleast_2d(guess) != truth, axis=0)[scored]
        for name, guess in {**guesses, **constant}.items()
    }
    return pd.DataFrame(columns, index=dates[test[scored]])


def compare(losses: list[pd.DataFrame], method: str, against: str) -> dict:
    """Même test que le groupe crypto du protocole, sur une paire de méthodes."""
    return replay.group_test([
        frame[[method, against]].set_axis(["model", "reference"], axis=1) for frame in losses
    ])


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    parser.add_argument("--data-dir", type=Path, default=replay.DEFAULT_DATA_DIR)
    parser.add_argument("--workers", type=int, default=4)
    args = parser.parse_args()

    symbols = PANIER_GROUPS["crypto"]
    tasks = [(str(args.data_dir), s, m) for s in symbols for m in replay.MODELS]
    with ProcessPoolExecutor(max_workers=args.workers) as pool:
        learned = {(s, m): preds for s, m, preds in pool.map(seeded_predictions, tasks)}

    losses, per_symbol = [], {}
    for symbol in symbols:
        raw = replay.load_raw(replay.snapshot_path(args.data_dir, symbol))
        x_frame, y = replay.build_dataset(raw, symbol)
        test = np.concatenate([t for _, t in replay.current_windows(len(y))])
        rule = reversal_rule(raw, x_frame.index)[test]
        guesses = {m: learned[(symbol, m)] for m in replay.MODELS} | {"retournement": rule}
        frame = daily_losses(y, x_frame.index, guesses)
        losses.append(frame)
        per_symbol[symbol] = {
            "accuracy": (1.0 - frame.mean()).to_dict(),
            "agreement_with_reversal": {
                m: float(np.mean(learned[(symbol, m)] == rule)) for m in replay.MODELS
            },
            "share_predicted_up": {
                m: float(np.mean(learned[(symbol, m)])) for m in replay.MODELS
            },
        }
    report = {
        "issue": 33800,
        "status": "exploratoire : écrit après lecture du résultat, aucune correction de Holm",
        "per_symbol": per_symbol,
        "group": {f"{a} contre {b}": compare(losses, a, b) for a, b in PAIRS},
    }
    text = json.dumps(replay.rounded(report), indent=1, ensure_ascii=False)
    out = replay.RESULTS_DIR / "crypto_exploration.json"
    out.write_text(text + "\n", encoding="utf-8", newline="\n")
    print(text)


if __name__ == "__main__":
    main()
