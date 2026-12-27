"""La COUPE DE DECISION du paysage d'instruments de seed (#26364, tranche T7).

`scripts/hashlife/k_trajectory.py` mesure, pour chaque couple (regle, preset)
et chaque instrument (LZ, KSF, blocks), des valeurs brutes : complexite LZ par
fenetre, deltas KSF par contexte, distributions par bloc. Il les convertit
ensuite en rangees PUBLIEES -- une cle de verdict par instrument, des
unites correctes, un resume en une phrase. Ce module porte cette CONVERSION
-- la decision de ce qui est publie -- et rien d'autre.

Ce qui est decide ici
---------------------
* la FORME de la rangee publiee : les cles, leur ORDRE et leur NOM ;
* l'UNITE de chaque valeur : la KSF sort en bits par cellule (le facteur 8
  du port pli 7, #19826), la complexite des blocs sort en LZ76 normalisee
  par bloc et non en entropie de Shannon (le port pli 8, #19836) ;
* la valeur de VERDICT de chaque instrument : `k_last_over_first` pour LZ,
  `ksf_last_bits_per_cell` pour KSF, `blocks_lz76_mean_at_Wmax` et
  `blocks_lz76_std_at_Wmax` pour blocks ;
* le RESUME en une phrase (`summary`) ;
* le REFUS d'un instrument inconnu : la meme ValueError, au mot pres.

Ce qui n'est PAS decide ici
---------------------------
La MESURE : la generation des trajectoires (numpy, `ict.wolfram_step`), la
compression LZ (zlib) et les distributions par bloc restent dans
`k_trajectory.py`, qui appelle ce module pour la conversion. Ce module ne
parle a PERSONNE : ni reseau, ni disque, ni horloge, ni journal -- et il ne
lit aucun fichier. Un test le verifie sur l'ARBRE SYNTAXTIQUE du module.

Un module propose, il ne fait pas autorite : ce module ne rend AUCUN code
de sortie et ne mesure rien. Il rend des RANGEES, a partir de valeurs
brutes qu'il ne produit pas.
"""
from __future__ import annotations

from typing import Any, Mapping, Sequence

#: Les instruments connus du paysage de seeds. Un instrument hors de cette
#: liste est refuse, comme avant l'extraction.
INSTRUMENT_LZ = "lz"
INSTRUMENT_KSF = "ksf"
INSTRUMENT_BLOCKS = "blocks"
INSTRUMENTS: tuple[str, ...] = (INSTRUMENT_LZ, INSTRUMENT_KSF, INSTRUMENT_BLOCKS)


def _base_row(
    rule: int,
    preset: str,
    n_cells: int,
    n_steps: int,
    instrument: str,
) -> dict[str, Any]:
    """La rangee commune a tous les instruments, dans l'ordre de publication."""
    return {
        "rule": rule,
        "preset": preset,
        "n_cells": n_cells,
        "n_steps": n_steps,
        "instrument": instrument,
    }


def unknown_instrument(instrument: str) -> ValueError:
    """Le refus d'un instrument inconnu : message identique a l'ancien bloc.

    Le module DECIDE du refus ; l'organe se contente de le lever.
    """
    return ValueError(f"Instrument inconnu: {instrument}")


def lz_row(
    lz_results: Sequence[Mapping[str, Any]],
    *,
    rule: int,
    preset: str,
    n_cells: int,
    n_steps: int,
) -> dict[str, Any]:
    """La rangee publiee de l'instrument LZ.

    `lz_results` est la liste de dicts produite par `measure_k_trajectory`
    (cles `n`, `W`, `k_trajectory`, `k_over_n`).

    La valeur de verdict est le RAPPORT `k_last / k_first` : la complexite
    au plus grand contexte rapportee a celle au plus petit. Un `k_first` nul
    (fenetre vide) donne 0.0 plutot qu'une division par zero.
    """
    row = _base_row(rule, preset, n_cells, n_steps, INSTRUMENT_LZ)
    row["lz_W"] = {str(r["W"]): r["k_trajectory"] for r in lz_results}
    row["lz_k_over_n"] = {str(r["W"]): r["k_over_n"] for r in lz_results}
    last_w = max(int(r["W"]) for r in lz_results)
    last_r = next(r for r in lz_results if int(r["W"]) == last_w)
    first_r = min(lz_results, key=lambda r: int(r["W"]))
    row["k_last"] = last_r["k_trajectory"]
    row["k_first"] = first_r["k_trajectory"]
    row["k_last_over_first"] = (
        row["k_last"] / row["k_first"] if row["k_first"] > 0 else 0.0
    )
    row["summary"] = (
        f"LZ K_last={row['k_last']} K_first={row['k_first']} "
        f"ratio={row['k_last_over_first']:.3f}"
    )
    return row


def ksf_row(
    ksf_values_per_W: Mapping[int, Sequence[int]],
    *,
    rule: int,
    preset: str,
    n_cells: int,
    n_steps: int,
) -> dict[str, Any]:
    """La rangee publiee de l'instrument KSF.

    `ksf_values_per_W` associe a chaque taille de contexte W la liste des
    deltas `K(W_t | contexte)` mesures sur la trajectoire.

    Port pli 7 (correctif #19826) : la moyenne sort en OCTETS (trace) et
    aussi en BITS PAR CELLULE (unite des seuils, facteur 8 divise par
    n_cells). La valeur de verdict est `ksf_last_bits_per_cell` : la plus
    grande fenetre, la seule unite commensurable.
    """
    row = _base_row(rule, preset, n_cells, n_steps, INSTRUMENT_KSF)
    ksf_W_means = {
        W: (sum(vs) / len(vs) if vs else 0.0)
        for W, vs in ksf_values_per_W.items()
    }
    ksf_W_bits_per_cell = {
        W: mean_bytes * 8.0 / n_cells
        for W, mean_bytes in ksf_W_means.items()
    }
    row["ksf_W"] = {str(W): v for W, v in ksf_W_means.items()}
    row["ksf_W_bits_per_cell"] = {
        str(W): round(v, 4) for W, v in ksf_W_bits_per_cell.items()
    }
    last_w = max(ksf_W_means.keys())
    first_w = min(ksf_W_means.keys())
    row["ksf_last"] = ksf_W_means[last_w]  # octets (trace)
    row["ksf_first"] = ksf_W_means[first_w]  # octets (trace)
    row["ksf_last_minus_first"] = row["ksf_last"] - row["ksf_first"]
    row["ksf_last_bits_per_cell"] = round(ksf_W_bits_per_cell[last_w], 4)
    row["summary"] = (
        f"KSF W={last_w}: {row['ksf_last_bits_per_cell']:.3f} "
        f"bits/cellule ({row['ksf_last']:.3f} octets)"
    )
    return row


def blocks_row(
    block_measurements: Sequence[Mapping[str, Any]],
    *,
    rule: int,
    preset: str,
    n_cells: int,
    n_steps: int,
) -> dict[str, Any]:
    """La rangee publiee de l'instrument blocks.

    `block_measurements` est la liste des MESURES BRUTES par taille de
    bloc ; chacune associe `W` (la taille), `entropy` (la distribution
    d'entropie de Shannon) et `complexity` (la distribution de complexite
    LZ76 normalisee), chacune un dict de la forme `{"mean": ..., "std": ...,
    "n_blocks": ...}`.

    Le module APPLATE ces distributions : il decide du nom et de l'ordre des
    cles publiees (`W`, `entropy_mean`, `entropy_std`, `complexity_mean`,
    `complexity_std`, `n_blocks`). L'organe ne fait que les mesurer.

    Port pli 8 (correctif #19836) : la statistique de verdict est la
    COMPLEXITE LZ76 normalisee par bloc, sensible a l'arrangement -- pas
    l'entropie de Shannon, invariante a l'arrangement et incapable de
    separer une trajectoire periodique d'une trajectoire chaotique. L'entropie
    reste mesuree pour tracabilite, sous ses propres cles.
    """
    row = _base_row(rule, preset, n_cells, n_steps, INSTRUMENT_BLOCKS)
    block_stats: list[dict[str, Any]] = []
    for mesure in block_measurements:
        entropie = mesure["entropy"]
        complexite = mesure["complexity"]
        block_stats.append({
            "W": mesure["W"],
            "entropy_mean": entropie["mean"],
            "entropy_std": entropie["std"],
            "complexity_mean": complexite["mean"],
            "complexity_std": complexite["std"],
            "n_blocks": complexite["n_blocks"],
        })
    row["blocks_W"] = block_stats
    last_w = max(b["W"] for b in block_stats)
    last_b = next(b for b in block_stats if b["W"] == last_w)
    row["blocks_lz76_mean_at_Wmax"] = last_b["complexity_mean"]
    row["blocks_lz76_std_at_Wmax"] = last_b["complexity_std"]
    row["summary"] = (
        f"Blocks LZ76 mean@W{last_w}={last_b['complexity_mean']:.3f} "
        f"std@W{last_w}={last_b['complexity_std']:.3f} "
        f"(n_blocks={last_b['n_blocks']})"
    )
    return row


def landscape_row(
    instrument: str,
    mesures: Any,
    *,
    rule: int,
    preset: str,
    n_cells: int,
    n_steps: int,
) -> dict[str, Any]:
    """La rangee publiee de l'instrument demande, selon sa nature.

    `mesures` porte la MESURE BRUTE de l'instrument : la liste des
    resultats `measure_k_trajectory` pour `lz`, l'association
    contexte -> deltas pour `ksf`, la liste des distributions par bloc pour
    `blocks`. Le module choisit la conversion ; l'organe choisit la mesure.

    Un instrument inconnu est REFUSE : la meme ValueError, au mot pres que
    celle que levait l'ancien bloc de l'organe.
    """
    if instrument == INSTRUMENT_LZ:
        return lz_row(
            mesures, rule=rule, preset=preset, n_cells=n_cells, n_steps=n_steps
        )
    if instrument == INSTRUMENT_KSF:
        return ksf_row(
            mesures, rule=rule, preset=preset, n_cells=n_cells, n_steps=n_steps
        )
    if instrument == INSTRUMENT_BLOCKS:
        return blocks_row(
            mesures, rule=rule, preset=preset, n_cells=n_cells, n_steps=n_steps
        )
    raise unknown_instrument(instrument)
