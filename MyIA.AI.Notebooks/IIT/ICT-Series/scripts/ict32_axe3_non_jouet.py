"""Comparer l'instrument ICT-32 sur des transitions de marché observées.

La matrice estimée depuis une série temporelle est observationnelle : appliquer
la convention d'intervention uniforme de l'instrument ne démontre ni causalité
ni émergence causale sur le marché. Les permutations conservent le nombre de
hausses et de baisses, mais pas les fréquences des histoires de trois jours.
"""

from __future__ import annotations

import csv
import hashlib
import json
import sys
from datetime import datetime, timezone
from pathlib import Path

import numpy as np

SERIE = Path(__file__).resolve().parents[1]
RACINE = SERIE.parents[2]
sys.path.insert(0, str(SERIE))
from ict.causal_emergence import causal_profile, greedy_apportionment  # noqa: E402
from ict.life import torus_ensemble_tpm  # noqa: E402

SOURCE = "MyIA.AI.Notebooks/Search/Part1-Foundations/data/equity_panel_daily.csv"
GRAINES = (0, 1, 7, 42, 99)
TITRES = ("KO", "XOM", "JPM", "PG", "CAT", "BA", "CVX", "WMT")


def matrice_transitions(bits: np.ndarray) -> tuple[np.ndarray, list[int]]:
    """Estimer P(histoire suivante | histoire) pour huit histoires binaires.

    Une ligne sans observation invalide la mesure plutôt que d'inventer une loi.
    Les égalités de cours sont codées comme non-hausse.
    """
    bits = np.asarray(bits)
    if bits.ndim != 1 or len(bits) < 4 or not np.isin(bits, (0, 1)).all():
        raise ValueError("La séquence doit contenir au moins quatre bits")
    bits = bits.astype(int)
    etats = bits[:-2] * 4 + bits[1:-1] * 2 + bits[2:]
    comptes = np.zeros((8, 8), dtype=int)
    np.add.at(comptes, (etats[:-1], etats[1:]), 1)
    visites = comptes.sum(axis=1)
    if np.any(visites == 0):
        raise ValueError("Au moins une histoire n'a aucune transition observée")
    return comptes / visites[:, None], visites.tolist()


def mesurer(tpm: np.ndarray) -> dict:
    """Utiliser les deux fonctions réellement appelées par le carnet ICT-32."""
    micro = causal_profile(tpm)
    chemin = greedy_apportionment(tpm)
    return {
        "micro_effectiveness": micro["effectiveness"],
        "micro_determinisme": micro["determinism"],
        "micro_degenerescence": micro["degeneracy"],
        "taille_finale": chemin["scales"][-1]["size"],
        "effectiveness_finale": chemin["scales"][-1]["effectiveness"],
        "complexite_emergente": chemin["emergent_complexity"],
    }


def experience(racine: Path = RACINE) -> dict:
    """Comparer chaque titre à cinq permutations de sa séquence de signes."""
    chemin = racine / SOURCE
    contenu = chemin.read_bytes()
    lignes = list(csv.DictReader(contenu.decode("utf-8-sig").splitlines()))
    dates = [ligne["Date"] for ligne in lignes]
    if len(dates) < 5 or dates != sorted(set(dates)):
        raise ValueError("Dates absentes, dupliquées ou non croissantes")
    tpm_tore, _ = torus_ensemble_tpm(2)
    series = []
    for titre in TITRES:
        cours = np.array([float(ligne[titre]) for ligne in lignes])
        if not np.isfinite(cours).all() or np.any(cours <= 0):
            raise ValueError(f"Cours invalides pour {titre}")
        signes = (np.diff(cours) > 0).astype(int)
        matrice, visites = matrice_transitions(signes)
        permutations = []
        for graine in GRAINES:
            melange = np.random.default_rng(graine).permutation(signes)
            temoin, _ = matrice_transitions(melange)
            permutations.append({"graine": graine, **mesurer(temoin)})
        series.append({"titre": titre, "hausses": int(signes.sum()),
                       "observations_par_histoire": visites,
                       "observe": mesurer(matrice), "permutations": permutations})
    return {
        "date_utc": datetime.now(timezone.utc).isoformat(),
        "source": SOURCE,
        "sha256_octets": hashlib.sha256(contenu).hexdigest(),
        "premiere_date": dates[0], "derniere_date": dates[-1],
        "numpy": np.__version__, "tore_2x2": mesurer(tpm_tore),
        "limite": "Transitions observationnelles, non interventions causales ; "
                  "les permutations préservent les signes individuels, pas les histoires.",
        "series": series,
    }


if __name__ == "__main__":
    print(json.dumps(experience(), indent=2, ensure_ascii=False, allow_nan=False))
