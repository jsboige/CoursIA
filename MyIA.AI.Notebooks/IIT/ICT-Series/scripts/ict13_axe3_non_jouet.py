"""Mesure ICT-13 sur des documents réels et leurs permutations appariées.

Exécuter ce fichier avec Python et NumPy. Le JSON décrit une expérience
exploratoire : ni seuil universel, ni test d'hypothèse, ni prédiction hors
échantillon. Le Markdown (titres, exemples et liens compris) n'est pas filtré.
"""

from __future__ import annotations

import hashlib
import json
from pathlib import Path
import re
import sys

import numpy as np

SERIE = Path(__file__).resolve().parents[1]
RACINE = SERIE.parents[2]
sys.path.insert(0, str(SERIE))
from ict.epsilon_machine import causal_state_partition, statistical_complexity

CORPUS = tuple(
    f"docs/reference/{name}.md"
    for name in ("pr-review-context", "pyodide-eligibilite", "scripts-reference")
)
TAILLES = (2_000, 8_000)
TOLERANCES = (0.05, 0.30, 0.50)
GRAINES = (0, 1, 2, 3, 4)
FENETRE = 3


def symboles(texte: str) -> list[int]:
    """Code les suites de lettres en classes de longueur 1–2, 3–4, 5–6, ≥7."""
    return [min((len(mot) - 1) // 2, 3) for mot in re.findall(r"[^\W\d_]+", texte)]


def permutation(sequence: list[int], graine: int) -> list[int]:
    """Change l'ordre sans changer l'effectif de chaque symbole."""
    return np.random.default_rng(graine).permutation(sequence).tolist()


def mesurer(sequence: list[int], tolerance: float) -> dict[str, int | float]:
    """Applique directement l'estimateur utilisé dans le carnet."""
    partition = causal_state_partition(sequence, FENETRE, FENETRE, tolerance)
    return {
        "etats": partition["n_causal_states"],
        "c_mu_bits": float(statistical_complexity(partition, sequence)["C_mu"]),
    }


def comparer(sequence: list[int], taille: int) -> list[dict]:
    """Compare des préfixes à taille fixe, sans accepter de troncature silencieuse."""
    if not 2 * FENETRE <= taille <= len(sequence):
        raise ValueError(f"Taille {taille} incompatible avec {len(sequence)} symboles")
    original = sequence[:taille]
    temoins = {graine: permutation(original, graine) for graine in GRAINES}
    return [
        {
            "taille": taille,
            "tolerance": tol,
            "original": mesurer(original, tol),
            "permutations": [
                {"graine": graine, **mesurer(temoin, tol)}
                for graine, temoin in temoins.items()
            ],
        }
        for tol in TOLERANCES
    ]


def experience(racine: Path = RACINE) -> dict:
    """Empreinte les sources et expose tous les points, sans sélection a posteriori."""
    documents = []
    for chemin in CORPUS:
        texte = (racine / chemin).read_text(encoding="utf-8")
        sequence = symboles(texte)
        documents.append({
            "source": chemin,
            "sha256_texte_utf8": hashlib.sha256(texte.encode("utf-8")).hexdigest(),
            "symboles_disponibles": len(sequence),
            "regimes": [point for n in TAILLES for point in comparer(sequence, n)],
        })
    return {
        "longueur_passe": FENETRE,
        "longueur_futur": FENETRE,
        "numpy": np.__version__,
        "documents": documents,
    }


if __name__ == "__main__":
    print(json.dumps(experience(), indent=2, allow_nan=False))
