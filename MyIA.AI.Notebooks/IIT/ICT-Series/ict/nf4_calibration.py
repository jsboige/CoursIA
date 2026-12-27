"""Contrôle de la quantification NF4 sur les deux axes de calibration (#8236).

Les traces de référence de la série sont lues en ``bf16``. Au-delà de 9 milliards
de paramètres, une carte de 24 Go ne contient plus ces modèles qu'en quatre bits.
Avant de lire une taille en NF4, il faut savoir ce que NF4 change à une taille où
les deux lectures sont possibles. Ce module porte ce contrôle :

* il range les traces NF4 à part, sous ``traces/nf4/``, avec le même format et les
  mêmes noms que leurs références ``bf16``. Les registres
  (:mod:`ict.jlens_scales`, :mod:`ict.sae_scales`) ne parcourent que ``traces/`` :
  une trace quantifiée n'y est donc jamais comptée comme une taille collectée ;
* il refuse de comparer deux traces dont le protocole diffère (modèle, couches,
  sonde, longueur, invites) ;
* il juge l'écart sur les lectures que la série fait vraiment, et non sur un seuil
  choisi après coup.

**Critère, fixé avant la mesure.** Pour chaque métrique J-lens, la lecture NF4 est
admise si les trois lectures du carnet ICT-49 sont conservées :

1. *niveau* : l'écart ``NF4 - bf16`` de la moyenne reste sous la moitié de la
   distance entre cette taille et la taille la plus proche. La quantification ne
   peut alors pas échanger deux tailles dans le tableau ;
2. *ordre* : la corrélation de rang des cinq jeux d'invites vaut au moins 0,9, ce
   qui tolère un seul échange entre voisins ;
3. *profondeur* : le signe de l'écart entre couche profonde et couche
   superficielle est le même.

Pour l'axe SAE, le critère de niveau s'applique à la variance non expliquée, et la
plus proche taille est cherchée dans la même génération et à la même profondeur
relative.

Numpy uniquement : ni torch, ni accès réseau.
"""

from __future__ import annotations

import json
from pathlib import Path

import numpy as np

from .jlens_scales import METRIC_NAMES, scan_jlens_traces
from .sae_traces import assert_bf16_readout

__all__ = [
    "QUANTIZATIONS",
    "RANK_FLOOR",
    "check_readout_quantization",
    "compare_fidelity",
    "compare_jlens",
    "format_jlens_comparison",
    "judge_fidelity",
    "judge_jlens",
    "pair_jlens_traces",
    "trace_directory",
]

QUANTIZATIONS = ("bf16", "nf4")

#: Corrélation de rang minimale entre les deux lectures. Avec cinq jeux d'invites,
#: un échange entre deux voisins donne exactement 0,9.
RANK_FLOOR = 0.9

_JLENS_PROTOCOL = (
    "model", "layers", "lens_sha256", "n_fit", "max_seq_len", "skip_first", "n_eval",
)
_SAE_PROTOCOL = ("model", "sae_repo", "layer", "n_layers", "d_model", "d_sae", "k")


# --------------------------------------------------------------------------- #
# Producteurs : où écrire, et que refuser
# --------------------------------------------------------------------------- #
def trace_directory(base: str | Path, quantization: str) -> Path:
    """Dossier des traces d'une précision : ``base`` en bf16, ``base/nf4`` en NF4."""
    if quantization not in QUANTIZATIONS:
        raise ValueError(f"précision inconnue : {quantization!r}")
    return Path(base) if quantization == "bf16" else Path(base) / quantization


def check_readout_quantization(
    quantization_config: object | None, quantization: str
) -> None:
    """Confronte la précision demandée à celle que le checkpoint impose.

    En ``bf16``, un checkpoint déjà quantifié est refusé
    (:func:`ict.sae_traces.assert_bf16_readout`). En ``nf4``, il l'est aussi : la
    trace mesurerait alors deux quantifications empilées.
    """
    if quantization not in QUANTIZATIONS:
        raise ValueError(f"précision inconnue : {quantization!r}")
    if quantization == "bf16":
        assert_bf16_readout(quantization_config)
    elif quantization_config is not None:
        raise ValueError(
            "le checkpoint porte déjà une quantification : le contrôle NF4 exige "
            "des poids d'origine en pleine précision"
        )


# --------------------------------------------------------------------------- #
# Axe J-lens
# --------------------------------------------------------------------------- #
def _cells(trace: dict) -> np.ndarray:
    """Métriques en tableau [jeux, couches, métriques], jeux triés par nom."""
    sets = sorted({key.rpartition("__")[0] for key in trace["vectors"]})
    return np.array(
        [[trace["vectors"][f"{name}__{layer}"] for layer in trace["layers"]]
         for name in sets]
    )


def _set_names(trace: dict) -> list[str]:
    return sorted({key.rpartition("__")[0] for key in trace["vectors"]})


def _rank_correlation(a: np.ndarray, b: np.ndarray) -> float:
    """Corrélation de rang de Spearman, sans ex æquo attendus (valeurs réelles)."""
    ranks = [np.argsort(np.argsort(values)).astype(float) for values in (a, b)]
    return float(np.corrcoef(*ranks)[0, 1])


def pair_jlens_traces(traces_dir: str | Path) -> list[tuple[dict, dict]]:
    """Associe chaque trace NF4 à sa référence bf16 du même modèle.

    Une trace NF4 sans référence n'entre pas dans le contrôle : c'est une taille
    que seule la lecture quantifiée atteint.
    """
    references = {t["model"]: t for t in scan_jlens_traces(traces_dir)}
    pairs = []
    for trace in scan_jlens_traces(trace_directory(traces_dir, "nf4")):
        if trace["model"] in references:
            pairs.append((references[trace["model"]], trace))
    return pairs


def compare_jlens(reference: dict, quantized: dict) -> dict:
    """Écarts ``NF4 - bf16``, cellule par cellule, pour un même protocole."""
    if reference["quantization"] != "bf16" or quantized["quantization"] != "nf4":
        raise ValueError(
            "la comparaison attend une référence bf16 puis une trace nf4, reçu "
            f"{reference['quantization']!r} et {quantized['quantization']!r}"
        )
    different = [k for k in _JLENS_PROTOCOL if reference[k] != quantized[k]]
    if different:
        raise ValueError(f"protocoles différents : {different}")
    if _set_names(reference) != _set_names(quantized):
        raise ValueError("jeux d'invites différents")
    ref, nf4 = _cells(reference), _cells(quantized)
    return {
        "model": reference["model"],
        "layers": list(reference["layers"]),
        "sets": _set_names(reference),
        "reference": ref,
        "quantized": nf4,
        "delta": nf4 - ref,
    }


def judge_jlens(comparison: dict, other_sizes: list[dict]) -> dict[str, dict]:
    """Applique le critère à chaque métrique (voir l'en-tête du module).

    ``other_sizes`` sont les traces bf16 des autres tailles ; la taille comparée en
    est écartée si elle s'y trouve.
    """
    others = [t for t in other_sizes if t["model"] != comparison["model"]]
    if not others:
        raise ValueError("aucune autre taille : le critère de niveau n'a pas d'échelle")
    levels = np.array([_cells(t).mean(axis=(0, 1)) for t in others])
    ref, nf4 = comparison["reference"], comparison["quantized"]
    verdict = {}
    for m, name in enumerate(METRIC_NAMES):
        level_ref, level_nf4 = ref[..., m].mean(), nf4[..., m].mean()
        nearest = int(np.argmin(np.abs(levels[:, m] - level_ref)))
        margin = abs(levels[nearest, m] - level_ref) / 2
        rho = _rank_correlation(ref[..., m].mean(axis=1), nf4[..., m].mean(axis=1))
        depth_ref = ref[:, -1, m].mean() - ref[:, 0, m].mean()
        depth_nf4 = nf4[:, -1, m].mean() - nf4[:, 0, m].mean()
        checks = {
            "niveau": bool(abs(level_nf4 - level_ref) < margin),
            "ordre": bool(rho >= RANK_FLOOR - 1e-12),
            "profondeur": bool(np.sign(depth_ref) == np.sign(depth_nf4)),
        }
        verdict[name] = {
            "bf16": float(level_ref),
            "nf4": float(level_nf4),
            "ecart": float(level_nf4 - level_ref),
            "marge": float(margin),
            "taille_voisine": others[nearest]["model"],
            "spearman": rho,
            "profondeur_bf16": float(depth_ref),
            "profondeur_nf4": float(depth_nf4),
            **checks,
            "admis": all(checks.values()),
        }
    return verdict


def format_jlens_comparison(verdict: dict[str, dict]) -> str:
    """Tableau texte du verdict, une ligne par métrique."""
    lines = [
        "métrique        bf16       nf4     écart     marge  rang  profondeur  verdict",
        "-" * 78,
    ]
    for name, row in verdict.items():
        depth = "même signe" if row["profondeur"] else "inversé"
        lines.append(
            f"{name:10s} {row['bf16']:9.4f} {row['nf4']:9.4f} {row['ecart']:+9.4f} "
            f"{row['marge']:9.4f} {row['spearman']:5.2f}  {depth:10s}  "
            f"{'admis' if row['admis'] else 'refusé'}"
        )
    return "\n".join(lines)


# --------------------------------------------------------------------------- #
# Axe SAE
# --------------------------------------------------------------------------- #
def _read_fidelity(path: str | Path) -> tuple[dict, dict, np.ndarray]:
    with np.load(Path(path), allow_pickle=False) as data:
        return (
            json.loads(str(data["meta"])),
            json.loads(str(data["report"])),
            np.asarray(data["counts_total"]),
        )


def compare_fidelity(reference: str | Path, quantized: str | Path) -> dict:
    """Compare deux traces ``calib_fidelity`` du même SAE, bf16 puis NF4.

    ``jaccard_actives`` compare les ensembles de features vues au moins une fois.
    ``recouvrement_activations`` compare les comptes : part des activations bf16
    que la lecture NF4 attribue à la même feature. Les comptes sont agrégés sur le
    corpus : cette part majore l'accord token par token.
    """
    meta_ref, report_ref, counts_ref = _read_fidelity(reference)
    meta_nf4, report_nf4, counts_nf4 = _read_fidelity(quantized)
    seen = (meta_ref.get("quantization", "bf16"), meta_nf4.get("quantization", "bf16"))
    if seen != ("bf16", "nf4"):
        raise ValueError(f"la comparaison attend bf16 puis nf4, reçu {seen}")
    different = [k for k in _SAE_PROTOCOL if meta_ref[k] != meta_nf4[k]]
    if report_ref["n_tokens"] != report_nf4["n_tokens"]:
        different.append("n_tokens")
    if different:
        raise ValueError(f"protocoles différents : {different}")
    active_ref, active_nf4 = counts_ref > 0, counts_nf4 > 0
    return {
        "model": meta_ref["model"],
        "layer_frac": report_ref["layer_frac"],
        "fvu_bf16": report_ref["fvu"],
        "fvu_nf4": report_nf4["fvu"],
        "ecart_fvu": report_nf4["fvu"] - report_ref["fvu"],
        "ecart_fvu_par_jeu": {
            name: report_nf4["per_set"][name]["fvu"] - row["fvu"]
            for name, row in report_ref["per_set"].items()
        },
        "mse_bf16": report_ref["reconstruction_mse"],
        "mse_nf4": report_nf4["reconstruction_mse"],
        "actives_bf16": int(active_ref.sum()),
        "actives_nf4": int(active_nf4.sum()),
        "jaccard_actives": float(
            (active_ref & active_nf4).sum() / (active_ref | active_nf4).sum()
        ),
        "recouvrement_activations": float(
            np.minimum(counts_ref, counts_nf4).sum() / counts_ref.sum()
        ),
    }


def judge_fidelity(comparison: dict, other_fvu: dict[str, float]) -> dict:
    """Critère de niveau sur la variance non expliquée.

    ``other_fvu`` : FVU bf16 des autres tailles de la même génération, lue à la
    même profondeur relative.
    """
    if not other_fvu:
        raise ValueError("aucune autre taille : le critère de niveau n'a pas d'échelle")
    neighbour = min(other_fvu, key=lambda m: abs(other_fvu[m] - comparison["fvu_bf16"]))
    margin = abs(other_fvu[neighbour] - comparison["fvu_bf16"]) / 2
    return {
        "ecart": comparison["ecart_fvu"],
        "marge": margin,
        "taille_voisine": neighbour,
        "admis": bool(abs(comparison["ecart_fvu"]) < margin),
    }
