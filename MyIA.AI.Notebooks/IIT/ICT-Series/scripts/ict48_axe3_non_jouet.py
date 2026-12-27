"""ICT-48 : application exploratoire de la flèche de Markov à des séries réelles.

Les rendements financiers ne sont pas des densités d'automate. Cette expérience
évalue le transport de l'instrument statistique, non celui du mécanisme physique.
"""
from __future__ import annotations

import csv
import hashlib
import json
from datetime import date
from pathlib import Path
import sys

import numpy as np

SERIE = Path(__file__).resolve().parents[1]
RACINE = SERIE.parents[2]
sys.path.insert(0, str(SERIE))
from ict.time_arrow import compare_real_reversed_reversibilized

DOSSIER = "MyIA.AI.Notebooks/QuantConnect/datasets/yfinance/crypto_panier"
SOURCES = tuple(f"{DOSSIER}/{sym}-USD_2018-01-01_2026-05-01.csv" for sym in ("BTC", "ETH"))
GRAINES = (0, 1, 2, 3, 4)
TAILLE = 500


def charger(path: Path) -> tuple[list[str], np.ndarray]:
    """Lit les clôtures ordonnées et refuse les données non positives ou répétées."""
    with path.open(encoding="utf-8", newline="") as fichier:
        lignes = list(csv.DictReader(fichier))
    dates = [date.fromisoformat(row["Date"]).isoformat() for row in lignes]
    cours = np.array([float(row["Close"]) for row in lignes])
    if len(cours) < TAILLE + 1 or any(a >= b for a, b in zip(dates, dates[1:])):
        raise ValueError("Dates non strictement croissantes ou série trop courte")
    if not np.all(np.isfinite(cours)) or np.any(cours <= 0):
        raise ValueError("Clôture non positive ou non finie")
    return dates, cours


def discretiser(valeurs: np.ndarray, niveaux: int = 6) -> list[int]:
    """Même discrétisation par quantiles que la cellule ICT-48."""
    bornes = np.quantile(valeurs, np.linspace(0.0, 1.0, niveaux + 1)[1:-1])
    return np.searchsorted(bornes, valeurs, side="right").astype(int).tolist()


def mesurer(sequence: list[int]) -> dict[str, float]:
    """Utilise l'instrument natif sans modifier son lissage."""
    result = compare_real_reversed_reversibilized(sequence)
    return {key: float(result[key]) for key in (
        "sigma_real", "sigma_reversibilized", "dist_real_vs_reversed",
        "dist_real_vs_reversibilized",
    )}


def comparer(sequence: list[int]) -> dict:
    """Permutations de même longueur et même histogramme que l'original."""
    return {
        "original": mesurer(sequence),
        "permutations": [
            {"graine": seed, **mesurer(np.random.default_rng(seed).permutation(sequence).tolist())}
            for seed in GRAINES
        ],
    }


def experience(racine: Path = RACINE) -> dict:
    """Mesure toutes les fenêtres complètes consécutives, sans sélection."""
    sources = []
    for chemin in SOURCES:
        path = racine / chemin
        dates, cours = charger(path)
        rendements = np.diff(np.log(cours))
        fenetres = []
        for debut in range(0, len(rendements) - TAILLE + 1, TAILLE):
            seq = discretiser(rendements[debut:debut + TAILLE])
            fenetres.append({
                "debut": dates[debut + 1], "fin": dates[debut + TAILLE],
                **comparer(seq),
            })
        sources.append({
            "source": chemin, "sha256": hashlib.sha256(path.read_bytes()).hexdigest(),
            "clotures": len(cours), "fenetres": fenetres,
            "rendements_residuels": len(rendements) % TAILLE,
        })
    return {
        "date_analyse": "2026-12-22", "numpy": np.__version__, "taille_fenetre": TAILLE,
        "limites": "Rendements financiers, non densités d'automate ; sigma est une propriété du modèle de Markov estimé, pas une mesure de dissipation physique. Fenêtres exploratoires, sans test de significativité ni généralisation causale.",
        "sources": sources,
    }


if __name__ == "__main__":
    print(json.dumps(experience(), indent=2, ensure_ascii=False, allow_nan=False))
