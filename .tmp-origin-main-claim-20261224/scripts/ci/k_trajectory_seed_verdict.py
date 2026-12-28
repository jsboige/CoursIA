"""La COUPE DE DECISION du verdict de discrimination des seeds (#26364, tranche T7).

`scripts/hashlife/k_trajectory.py` mesure, pour chaque couple (regle, preset)
et chaque instrument (LZ, KSF, blocks), des valeurs brutes, puis les
CONFRONTE : R30 contre R110, cellule par cellule. Ce module porte cette
CONFRONTATION -- la DECISION de ce qui est publie -- et rien d'autre.

Ce qui est decide ici
---------------------
* la valeur de VERDICT de chaque cellule (instrument x preset) :
  `DISCRIMINANT`, `WEAK-DISCRIMINANT`, `NONDISCRIMINANT`, `SATURATED`,
  `INCOMPLETE` ;
* le PLANCHER ABSOLU : un delta absolu sous le plancher est du BRUIT,
  quelle que soit la valeur du ratio normalise (qui explose quand les deux
  valeurs sont proches de zero) ;
* les SEUILS DE RATIO : 0.20 (discrimination franche) et 0.05 (difference
  faible mais reelle) ;
* la GARDE D'ECHELLE : sous 512 cellules, la fenetre packee est sous le
  plancher de cadrage zlib et toute discrimination publiee est un artefact ;
* le VERDICT GLOBAL : l'agregat sur les cellules discriminantes ;
* les MESURES PUBLIEES (valeurs brutes, delta, ratio) : le verdict est
  falsifiable sans relancer la mesure.

Ce qui n'est PAS decide ici
---------------------------
La MESURE : la generation des trajectoires (numpy, `ict.wolfram_step`), la
compression LZ (zlib) et les distributions par bloc restent dans
`k_trajectory.py`, qui appelle ce module pour la confrontation. Ce module ne
parle a PERSONNE : ni reseau, ni disque, ni horloge, ni journal -- et il ne
lit aucun fichier. Un test le verifie sur l'ARBRE SYNTAXTIQUE du module.

Un module propose, il ne fait pas autorite : ce module ne rend AUCUN code
de sortie et ne mesure rien. Il rend un VERDICT, a partir d'un paysage de
mesures qu'il ne produit pas.
"""
from __future__ import annotations

from typing import Any, Mapping, Sequence

#: Le plancher d'echelle du verdict (pli 9). Sous cette echelle, la fenetre
#: packee KSF reste sous le plancher de cadrage zlib et R30 / R110 rendent
#: la meme constante : toute discrimination publiee est un artefact de
#: saturation, pas une mesure (reserve c.6078963240).
MIN_N_CELLS = 512

#: Le plancher absolu du verdict. Un delta absolu inferieur a ce plancher
#: vaut NONDISCRIMINANT, quelle que soit la valeur du ratio normalise :
#: normaliser par `max(abs(v30), abs(v110))` sans plancher absolu fabrique
#: un DISCRIMINANT sur du bruit quand les deux valeurs sont proches de zero.
#: Les unites des trois instruments (ratio LZ, KSF en bits par cellule, ecart
#: LZ76 normalise) sont toutes dans [0, ~1.3] : un seul plancher commun est
#: commensurable. Valeur = le seuil WEAK deja present dans le code avant le
#: correctif du 09/10/2026.
ABS_DELTA_FLOOR = 0.05

#: Le ratio au-dessus duquel la discrimination est franche.
RATIO_DISCRIMINANT = 0.20

#: Le ratio au-dessus duquel la discrimination existe, mais petite.
RATIO_WEAK = 0.05

#: Les instruments connus du paysage de seeds : a chacun sa valeur de
#: verdict, son unite.
INSTRUMENT_LZ = "lz"
INSTRUMENT_KSF = "ksf"
INSTRUMENT_BLOCKS = "blocks"
INSTRUMENTS: tuple[str, ...] = (INSTRUMENT_LZ, INSTRUMENT_KSF, INSTRUMENT_BLOCKS)

#: Les verdicts d'une cellule (instrument x preset).
VERDICT_DISCRIMINANT = "DISCRIMINANT"
VERDICT_WEAK_DISCRIMINANT = "WEAK-DISCRIMINANT"
VERDICT_NONDISCRIMINANT = "NONDISCRIMINANT"
VERDICT_SATURATED = "SATURATED"
VERDICT_INCOMPLETE = "INCOMPLETE"

#: Les verdicts globaux (agregat sur toutes les cellules).
GLOBAL_EMPTY = "EMPTY"
GLOBAL_NONDISCRIMINANT_CONFIRME = "NONDISCRIMINANT_CONFIRME"
GLOBAL_DISCRIMINANT_FORT = "DISCRIMINANT_FORT"
GLOBAL_DISCRIMINANT_FAIBLE = "DISCRIMINANT_FAIBLE"

#: Les deux regles confondues par le verdict.
RULE_CONTROLE = 30
RULE_REFERENCE = 110

#: Le plancher du denominateur du ratio : deux valeurs nulles ne doivent pas
#: produire une division par zero.
_DELTA_EPSILON = 1e-9


def _measure_value(row: Mapping[str, Any]) -> float:
    """La valeur de VERDICT d'une rangee mesuree, selon son instrument.

    - LZ : le rapport `k_last_over_first` (sans unite) ;
    - KSF : les bits par cellule au plus grand contexte (port pli 7) ;
    - blocks : l'ecart-type de la complexite LZ76 normalisee par bloc
      (port pli 8).

    Un instrument inconnu ne vaut AUCUNE mesure : la valeur vaut 0.0. Les
    deux mesures d'une cellule inconnue sont alors nulles : la cellule est
    NONDISCRIMINANT, et la mesure brute (0.0) reste publiee -- le verdict
    reste falsifiable.
    """
    instrument = row["instrument"]
    if instrument == INSTRUMENT_LZ:
        return row["k_last_over_first"]
    if instrument == INSTRUMENT_KSF:
        return row["ksf_last_bits_per_cell"]
    if instrument == INSTRUMENT_BLOCKS:
        return row["blocks_lz76_std_at_Wmax"]
    return 0.0


def _saturated_global(n_cells: int) -> str:
    """Le verdict global d'une mesure SATUREE, au mot pres.

    La phrase dit pourquoi la discrimination n'est pas publiable : la
    fenetre packee est sous le plancher de cadrage zlib, R30 et R110 y
    rendent la meme constante.
    """
    return (
        f"WOLFRAM-SEED-SATURATED (n_cells={n_cells} < "
        f"{MIN_N_CELLS} : la fenetre packee est sous le "
        f"plancher de cadrage zlib, R30 et R110 y rendent la meme "
        f"constante -- toute discrimination publiee a cette echelle "
        f"est un artefact)"
    )


def _find_row(
    landscape: Sequence[Mapping[str, Any]],
    instrument: str,
    preset: str,
    rule: int,
) -> Mapping[str, Any] | None:
    """La premiere rangee du paysage pour ce triplet, ou None.

    La PREMIERE qui correspond : un paysage qui porte deux fois la meme
    cellule est tranche comme il l'etait dans l'organe, par l'ordre du
    paysage.
    """
    return next(
        (
            row
            for row in landscape
            if row["instrument"] == instrument
            and row["preset"] == preset
            and row["rule"] == rule
        ),
        None,
    )


def verdict(landscape: Sequence[Mapping[str, Any]]) -> dict[str, Any]:
    """Le VERDICT de discrimination R30 vs R110 sur le paysage de seeds.

    `landscape` est le paysage de mesures publie par l'organe (les rangees
    de `k_trajectory_seed_landscape.py`). Le module ne le produit pas : il
    le confronte.

    Renvoie :
    - per_instrument : dict[str, dict[str, verdict]] -- verdict par preset
    - global : verdict agrege sur tous les presets
    - discriminative_presets : nombre de presets ou R30 != R110 significatif
    - total_presets : nombre total de presets testes
    - measurements : valeurs brutes (v30, v110, delta absolu, ratio) par
      cellule -- le verdict est falsifiable sans relancer la mesure.

    Verdict par preset et par instrument :
    - 'DISCRIMINANT' : R30 et R110 nettement differents (ratio > 0.20 ET
      delta absolu >= ABS_DELTA_FLOOR)
    - 'WEAK-DISCRIMINANT' : difference existe mais petite (ratio > 0.05 et
      delta absolu >= plancher)
    - 'NONDISCRIMINANT' : R30 et R110 indistinguables -- y compris quand le
      ratio normalise est eleve mais le delta absolu est sous le plancher
      (deux valeurs proches de zero : le ratio y fabrique du bruit)
    - 'SATURATED' : n_cells < MIN_N_CELLS -- la mesure est un artefact de
      cadrage, aucun verdict publiable n'en sort
    - 'INCOMPLETE' : paire R30/R110 manquante dans le paysage
    """
    if not landscape:
        return {
            "per_instrument": {},
            "global": GLOBAL_EMPTY,
            "discriminative_presets": 0,
            "total_presets": 0,
            "measurements": {},
        }

    presets = sorted({r["preset"] for r in landscape})
    instruments = sorted({r["instrument"] for r in landscape})

    # Garde d'echelle : sous MIN_N_CELLS, la fenetre packee KSF est sous
    # le plancher de cadrage zlib et R30 / R110 rendent la meme constante --
    # toute discrimination y est un artefact (cf. pli 7).
    n_cells_seen = {r.get("n_cells", 0) for r in landscape}
    n_cells = max(n_cells_seen) if n_cells_seen else 0
    if n_cells < MIN_N_CELLS:
        return {
            "per_instrument": {
                instr: {p: VERDICT_SATURATED for p in presets}
                for instr in instruments
            },
            "global": _saturated_global(n_cells),
            "discriminative_presets": 0,
            "total_presets": len(presets) * len(instruments),
            "measurements": {},
        }

    # Par (instrument, preset), comparer R30 et R110.
    per_instrument: dict[str, dict[str, str]] = {}
    measurements: dict[str, dict[str, dict]] = {}
    discriminative_count = 0
    for instrument in instruments:
        per_instrument[instrument] = {}
        measurements[instrument] = {}
        for preset in presets:
            r30 = _find_row(landscape, instrument, preset, RULE_CONTROLE)
            r110 = _find_row(landscape, instrument, preset, RULE_REFERENCE)
            if r30 is None or r110 is None:
                per_instrument[instrument][preset] = VERDICT_INCOMPLETE
                continue
            v30 = _measure_value(r30)
            v110 = _measure_value(r110)
            abs_delta = abs(v30 - v110)
            denom = max(abs(v30), abs(v110), _DELTA_EPSILON)
            ratio = abs_delta / denom
            measurements[instrument][preset] = {
                "v30": round(v30, 4),
                "v110": round(v110, 4),
                "abs_delta": round(abs_delta, 4),
                "ratio": round(ratio, 4),
            }
            if v30 == 0 and v110 == 0:
                per_instrument[instrument][preset] = VERDICT_NONDISCRIMINANT
                continue
            # Plancher absolu AVANT le ratio : un delta absolu sous le
            # plancher est du bruit, quelle que soit la valeur du ratio
            # normalise (qui explose quand les deux valeurs sont proches de
            # zero). Sans ce plancher, la normalisation par le max fabrique
            # un DISCRIMINANT sur du bruit (reserve c.6078963240).
            if abs_delta < ABS_DELTA_FLOOR:
                per_instrument[instrument][preset] = VERDICT_NONDISCRIMINANT
                continue
            if ratio > RATIO_DISCRIMINANT:
                verdict_cell = VERDICT_DISCRIMINANT
            elif ratio > RATIO_WEAK:
                verdict_cell = VERDICT_WEAK_DISCRIMINANT
            else:
                verdict_cell = VERDICT_NONDISCRIMINANT
            per_instrument[instrument][preset] = verdict_cell
            if verdict_cell == VERDICT_DISCRIMINANT:
                discriminative_count += 1

    # Verdict global : un seul preset discriminant sur les 3 instruments ?
    n_total = len(presets) * len(instruments)
    if discriminative_count == 0:
        global_verdict = GLOBAL_NONDISCRIMINANT_CONFIRME
    elif discriminative_count == n_total:
        global_verdict = GLOBAL_DISCRIMINANT_FORT
    else:
        global_verdict = GLOBAL_DISCRIMINANT_FAIBLE

    return {
        "per_instrument": per_instrument,
        "global": global_verdict,
        "discriminative_presets": discriminative_count,
        "total_presets": n_total,
        "measurements": measurements,
    }
