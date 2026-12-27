"""Répétition générale du protocole LSD scellé, dans des mondes dont on connaît la cause.

Quinze sujets synthétiques, deux sessions de 7 min chacun, passent par la chaîne
de ``ict.lsd_pharmacomeg``. Selon le monde, la drogue baisse les pics alpha et
bêta, aplatit le fond, rend l'activité rapide plus régulière, ou rien de tout
cela. Le verdict rendu se compare alors à la cause posée. Aucune donnée réelle.

``python -m ict.lsd_pharmacomeg_repetition`` réécrit
``ict/results/lsd_pharmacomeg_repetition.json`` (environ une heure sur 10 cœurs).
"""
from __future__ import annotations

from collections import Counter
from concurrent.futures import ProcessPoolExecutor
from dataclasses import dataclass
from itertools import product
import json
import os
from pathlib import Path

import numpy as np

from ict import lsd_pharmacomeg as lsd

RATE = 1200.0
SECONDS = 420
SUBJECTS = 15
SENSORS = 4
SEEDS = tuple(range(8))
FLOORS = {"plancher à 60 Hz": 60.0, "sans plancher": 0.0}
# Effet de la drogue : sur l'exposant, sur la hauteur des pics (log10), sur l'intermittence.
WORLDS = {
    "rien": (0.0, 0.0, 0.0),
    "puissance": (0.0, -0.25, 0.0),
    "fond": (-0.15, 0.0, 0.0),
    "puissance et fond": (-0.15, -0.25, 0.0),
    "dynamique": (0.0, 0.0, -0.2),
    "les trois": (-0.15, -0.25, -0.2),
}
RESULTS = Path(__file__).with_name("results") / "lsd_pharmacomeg_repetition.json"


@dataclass(frozen=True)
class Subject:
    """Traits d'un sujet synthétique, communs à ses deux sessions."""

    exponent: float
    alpha: float
    alpha_hz: float
    floor_factor: float
    burst: float = 0.4

    @classmethod
    def draw(cls, rng: np.random.Generator) -> Subject:
        g = rng.standard_normal(4)
        return cls(1.2 + 0.15 * g[0], max(0.4, 0.8 + 0.2 * g[1]), 10 + 0.7 * g[2],
                   float(np.exp(0.2 * g[3])))


def _coloured(density: np.ndarray, samples: int, rng: np.random.Generator) -> np.ndarray:
    """Bruit gaussien indépendant par capteur, de densité spectrale donnée."""
    shape = (SENSORS, density.size)
    spectrum = (rng.standard_normal(shape) + 1j * rng.standard_normal(shape)) * np.sqrt(density)
    spectrum[:, 0] = 0
    return np.fft.irfft(spectrum, samples)


def _envelope(freqs: np.ndarray, samples: int, spread: float, seconds: float,
              rng: np.random.Generator) -> np.ndarray:
    """Amplitude log-normale lente, de puissance moyenne 1 : l'intermittence."""
    g = _coloured(1 / (1 + (2 * np.pi * freqs * seconds) ** 2), samples, rng)
    e = np.exp(spread * g / g.std(axis=1, keepdims=True))
    return e / np.sqrt((e ** 2).mean(axis=1, keepdims=True))


def synthetic_session(subject: Subject, effect: np.ndarray, floor_hz: float,
                      rng: np.random.Generator, seconds: float = SECONDS) -> np.ndarray:
    """Une session : fond en loi de puissance, pics alpha et bêta, plancher blanc.

    ``floor_hz`` est la fréquence où le plancher du capteur rejoint le fond ;
    0 le supprime. L'enveloppe du fond ne touche que l'activité au-delà de 40 Hz.
    """
    samples = int(round(seconds * RATE))
    freqs = np.maximum(np.fft.rfftfreq(samples, 1 / RATE), 1 / seconds)
    ground = (freqs / 10) ** -(subject.exponent + effect[0])
    fast = 1 / (1 + (40 / freqs) ** 8)
    signal = _coloured(ground * (1 - fast), samples, rng)
    signal += (_coloured(ground * fast, samples, rng)
               * _envelope(freqs, samples, subject.burst + effect[2], 0.1, rng))
    for centre, width, height, spread in ((subject.alpha_hz, 1.5, subject.alpha + effect[1], 0.4),
                                          (20.0, 3.0, 0.3 + 0.6 * effect[1], 0.3)):
        bump = max(height, 0) * np.exp(-(freqs - centre) ** 2 / (2 * width ** 2))
        signal += (_coloured((10 ** bump - 1) * ground, samples, rng)
                   * _envelope(freqs, samples, spread, 2.0, rng))
    if floor_hz:
        level = (floor_hz * subject.floor_factor / 10) ** -subject.exponent
        signal += _coloured(np.full(freqs.size, level), samples, rng)
    return signal


def _measure(task: tuple[int, int, str, str | None]) -> lsd.SessionMeasures:
    """Mesures d'une session ; ``world`` vaut None pour le placebo, commun à tous."""
    seed, number, floor, world = task
    traits = np.random.default_rng([lsd.BRIDGE_SEED, seed, number])
    subject = Subject.draw(traits)
    response = 1 + 0.3 * traits.standard_normal(3)
    effect = np.zeros(3) if world is None else np.array(WORLDS[world]) * response
    rng = np.random.default_rng([lsd.BRIDGE_SEED, seed, number, int(world is not None)])
    signal = synthetic_session(subject, effect, FLOORS[floor], rng)
    epochs = lsd.split_epochs(lsd.filter_signal(signal, RATE), RATE)
    return lsd.measure_session(epochs, RATE)


def branch_v1(power: dict, aperiodic: dict) -> str:
    """Branche ouverte par P1 et P2 dans le scellé v1, avant que P6 ne confirme."""
    if power["verdict"] == "DISPARAÎT":
        return "PUISSANCE"
    if power["verdict"] == "SURVIT" and aperiodic["verdict"] == "COHÉRENT":
        return "APÉRIODIQUE"
    if power["verdict"] == "SURVIT" and aperiodic["verdict"] == "EXCÈS":
        return "DYNAMIQUE PROPRE"
    return "NON CONCLUSIF"


def branch_v2(power: dict, share: dict) -> str:
    """Branche ouverte par P7 dans l'amendement (§6bis du scellé)."""
    if share["verdict"] == "NON SPECTRALE":
        return "DYNAMIQUE PROPRE" if power["verdict"] == "SURVIT" else "NON CONCLUSIF"
    return {"PICS": "PUISSANCE", "FOND": "APÉRIODIQUE"}.get(share["verdict"], share["verdict"])


def judge(pairs: list[tuple[lsd.SessionMeasures, lsd.SessionMeasures]],
          bridge: lsd.HiguchiBridge) -> dict:
    """Toutes les routes du protocole sur quinze paires (drogue, placebo)."""
    rises = np.array([drug.hfd.mean() - placebo.hfd.mean() for drug, placebo in pairs])
    p1, p2, p7 = lsd.power_route(pairs), lsd.aperiodic_route(pairs, bridge), lsd.share_route(pairs)
    return {"hausse": float(np.median(rises)), "p": lsd.sign_flip_p(rises), "P1": p1, "P2": p2,
            "P7": p7, "branche_v1": branch_v1(p1, p2), "branche_v2": branch_v2(p1, p7)}


def _rounded(value):
    if isinstance(value, dict):
        return {k: _rounded(v) for k, v in value.items()}
    return round(value, 5) if isinstance(value, float) else value


def rehearse(workers: int = 10) -> dict:
    """Rejoue le protocole dans chaque monde, chaque plancher et chaque graine."""
    for name in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS"):
        os.environ[name] = "1"
    bridge = lsd.HiguchiBridge.from_json(lsd.RESULTS)
    runs: dict[str, dict[str, list[dict]]] = {f: {w: [] for w in WORLDS} for f in FLOORS}
    with ProcessPoolExecutor(workers) as pool:
        for seed, floor in product(SEEDS, FLOORS):
            tasks = [(seed, s, floor, w) for w in (None, *WORLDS) for s in range(SUBJECTS)]
            measured = dict(zip(tasks, pool.map(_measure, tasks)))
            for world in WORLDS:
                pairs = [(measured[seed, s, floor, world], measured[seed, s, floor, None])
                         for s in range(SUBJECTS)]
                runs[floor][world].append(_rounded(judge(pairs, bridge)))
            print(f"graine {seed}, {floor} : " + " | ".join(
                f"{w} {runs[floor][w][-1]['branche_v1']} -> {runs[floor][w][-1]['branche_v2']}"
                for w in WORLDS), flush=True)
    return {
        "protocole": "docs/ict/lsd-pharmacomeg-pre-enregistrement.md, §4 et §6bis",
        "reglages": {"sujets": SUBJECTS, "capteurs": SENSORS, "duree_s": SECONDS,
                     "frequence_hz": RATE, "graines": list(SEEDS), "planchers_hz": FLOORS,
                     "mondes": {w: dict(zip(("exposant", "pics", "intermittence"), e))
                                for w, e in WORLDS.items()}},
        "decompte": {f: {w: {v: dict(Counter(r[v] for r in runs[f][w]))
                             for v in ("branche_v1", "branche_v2")} for w in WORLDS} for f in FLOORS},
        "repetitions": runs,
    }


if __name__ == "__main__":
    RESULTS.write_text(json.dumps(rehearse(), ensure_ascii=False, indent=1) + "\n",
                       encoding="utf-8", newline="\n")
    print(RESULTS)
