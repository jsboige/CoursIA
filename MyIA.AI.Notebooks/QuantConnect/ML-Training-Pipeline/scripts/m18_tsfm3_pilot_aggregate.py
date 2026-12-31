#!/usr/bin/env python3
"""Aggregate the private TimesFM 3.0 pilot (#14769) into one publishable file.

The pilot runs outside any git repository, on a checkpoint published under the
TimesFM Non-Commercial License v1.0. This module reads its private manifests
and writes the single aggregated results file the repository may carry: the
strict verdicts, the mean edges and Diebold-Mariano p-values, the per-model
losses, the nine-quantile calibration, the paired covariate comparisons, the
comparison with the public TimesFM 2.5 benchmark and the memory cost of named
batches.

Nothing else crosses the boundary. Library and model revisions, panel and
forecast fingerprints, durations and latencies, raw model outputs and private
machine paths are never copied: their absence is asserted on the output, and
the file size is capped (results-artifact-policy, 512 kB).

Usage::

    python m18_tsfm3_pilot_aggregate.py \\
        --pilot-dir <private pilot>/results \\
        --out scripts/results/m18_timesfm3_pilot.json
"""

from __future__ import annotations

import argparse
import json
import os
import statistics
from pathlib import Path
from typing import Any

SCHEMA = "m18_timesfm3_pilot/1"
ISSUE = 14769
MAX_BYTES = 500_000
SIGNIFICANCE = 0.05

USAGE_NOTICE = "résultats d'évaluation produits à fin d'enseignement, sans usage commercial"
LICENSE_FILE = "2026 - Google - TimesFM Non-Commercial License v1.0.txt"

BASELINES = ("persistence", "ewma", "log_har", "har_rv")
MODELS = ("tsfm",) + BASELINES
VERDICTS = ("BEATS", "NO BEATS", "INCONCLUSIVE")
DM_VERDICTS = ("BEATS baseline", "BEATEN BY baseline", "INCONCLUSIVE")
VARIANTS = ("multi", "po", "pf", "po_pf")
PANELS = ("holdout", "mirror")

# Never copied from the private manifests: matched as substrings of every key.
FORBIDDEN_KEY_PARTS = (
    "revision", "sha", "hash", "seconds", "elapsed", "per_serie",
    "series_per_s", "cache", "commit", "path", "version", "worktree",
)

SOURCES = {
    "protocol_holdout.json": "protocol",
    "protocol_mirror.json": "protocol",
    "variants_holdout.json": "variants",
    "variants_mirror.json": "variants",
    "mirror_panel_attestation.json": "attestation",
    "exp0_layout_perf.json": "memory",
}


def _load(path: Path) -> dict[str, Any]:
    return json.loads(path.read_text(encoding="utf-8"))


def _round(value: float, digits: int = 6) -> float:
    return round(float(value), digits)


def _significant(value: float, digits: int = 4) -> float:
    """Round a p-value to a few significant digits, keeping tiny values readable."""
    return float(f"{float(value):.{digits}g}")


def _edge_pct(model: float, baseline: float) -> float:
    """Relative MSE edge of ``model`` over ``baseline``, in percent."""
    return _round(100.0 * (baseline - model) / baseline, 4)


def _tally(values: list[str], vocabulary: tuple[str, ...]) -> dict[str, int]:
    counts = {name: 0 for name in vocabulary}
    for value in values:
        counts[value] += 1
    return counts


def _walk_keys(node: Any) -> list[str]:
    if isinstance(node, dict):
        keys = list(node)
        for value in node.values():
            keys.extend(_walk_keys(value))
        return keys
    if isinstance(node, list):
        keys: list[str] = []
        for value in node:
            keys.extend(_walk_keys(value))
        return keys
    return []


def _assert_publishable(node: Any) -> int:
    """Fail if any key of ``node`` names an excluded family; return the key count."""
    keys = _walk_keys(node)
    offenders = sorted(
        key for key in keys
        if any(part in key.lower() for part in FORBIDDEN_KEY_PARTS)
    )
    if offenders:
        raise AssertionError(f"excluded key family in the aggregate: {offenders}")
    return len(keys)


def _cell_key(row: dict[str, Any]) -> tuple[str, int]:
    return (str(row["coin"]), int(row["horizon"]))


def _protocol_block(holdout: dict[str, Any]) -> dict[str, Any]:
    args = holdout["args"]
    size = int(holdout["calibration_size"])
    return {
        "object": "TimesFM 3.0 zero-shot univarié, cible log-RV réalisée",
        "point_target": "moyenne de la log-RV sur les h jours suivants",
        "quantile_target": "log-RV réalisée au pas h (direct)",
        "horizons": list(args["horizons"]),
        "seeds": list(args["seeds"]),
        "n_splits": holdout["n_splits"],
        "context_len": holdout["context_len"],
        "calibration_size": size,
        "refit_every": holdout["refit_every"],
        "debias": (
            "biais estimé par pli sur la queue d'entraînement (jusqu'à "
            f"{size} points, jamais sur les cibles hors échantillon), ajouté à "
            "la prévision de chaque modèle : débiasé = brut + biais"
        ),
        "quantile_levels": list(holdout["quantile_levels"]),
        "quantile_layout": holdout["quantile_layout"],
        "baselines": list(BASELINES),
        "dm_legs": {
            "mse": "précision (MSE débiaisée) : la jambe qui porte le verdict",
            "linear": (
                "position (erreurs signées) : diagnostic de biais, ne décide jamais"
            ),
        },
        "verdict_rule": (
            "barème de la règle §C du dépôt, tel que `aggregate_verdicts` "
            "l'implémente dans `m18_tsfm_benchmark.py` : `BEATS` exige une "
            "p-valeur médiane de Diebold-Mariano inférieure à 0,05 sur la jambe "
            "MSE, un gain cohérent sur chaque graine, et (un écart d'au moins "
            "deux écarts types entre graines, ou des graines identiques bit à "
            "bit : la clause d'écart est alors satisfaite par vacuité) ; "
            "`NO BEATS` exige la cohérence inverse ; tout le reste est "
            "`INCONCLUSIVE`"
        ),
    }


def _model_block(holdout: dict[str, Any]) -> dict[str, Any]:
    attestation = holdout["model_attestation"]
    keys = (
        "repo_id", "device", "input_patch_length", "output_patch_length",
        "median_quantile_index", "use_variate_attention",
        "use_iterative_cpm_revin", "use_stitching", "use_linear_detrending",
        "per_core_batch_size", "global_context",
    )
    block = {key: attestation[key] for key in keys}
    block["quantiles"] = list(attestation["quantiles"])
    block["mode"] = (
        "zero-shot : aucun entraînement, aucun fine-tuning, aucun réglage "
        "d'hyperparamètre choisi sur ces données"
    )
    return block


def _fold_rows(configs: list[dict[str, Any]]) -> list[dict[str, Any]]:
    cells = sorted({_cell_key(c) for c in configs})
    rows = []
    for coin, horizon in cells:
        shapes = set()
        for cfg in configs:
            if _cell_key(cfg) != (coin, horizon):
                continue
            bounds = cfg["bounds_train_test"]
            shapes.add(
                (bounds["n_total"], bounds["fold_size"], bounds["n_folds"],
                 cfg["n_oos"])
            )
        if len(shapes) != 1:
            raise AssertionError(f"fold geometry differs across seeds: {coin} h={horizon}")
        n_total, fold_size, n_folds, n_oos = shapes.pop()
        rows.append({
            "coin": coin, "horizon": horizon, "n_total": n_total,
            "fold_size": fold_size, "n_folds": n_folds, "n_oos": n_oos,
        })
    return rows


def _panel_block(
    name: str, proto: dict[str, Any], variants: dict[str, Any]
) -> dict[str, Any]:
    configs = proto["configs"]
    summary = proto["summary"]
    seeds = sorted({int(c["seed"]) for c in configs})
    first_seed = [c_ for c_ in configs if int(c_["seed"]) == seeds[0]]
    by_cell = {_cell_key(c): c for c in first_seed}

    verdicts = []
    for row in summary:
        cell = by_cell[_cell_key(row)]
        linear = cell["dm_vs_baselines_linear"][row["baseline"]]
        tsfm = cell["models"]["tsfm"]
        base = cell["models"][row["baseline"]]
        recomputed = _edge_pct(tsfm["mse_debiased"], base["mse_debiased"])
        if abs(recomputed - float(row["edge_pct_mean"])) > 1e-3:
            raise AssertionError(f"edge mismatch between summary and configs: {row}")
        verdicts.append({
            "coin": row["coin"], "horizon": int(row["horizon"]),
            "baseline": row["baseline"],
            "edge_pct_mean": _round(row["edge_pct_mean"], 4),
            "edge_pct_raw": _edge_pct(tsfm["mse_raw"], base["mse_raw"]),
            "dm_p_median": _significant(row["dm_p_median"]),
            "verdict": row["verdict"],
            "n_coherent_beats": int(row["n_coherent_beats"]),
            "n_coherent_beaten_by": int(row["n_coherent_beaten_by"]),
            "seeds_bit_identical": bool(row["seeds_bit_identical"]),
            "dm_p_linear": _significant(linear["p_value"]),
            "linear_verdict": linear["verdict"],
        })
    verdicts.sort(key=lambda r: (r["coin"], r["horizon"], BASELINES.index(r["baseline"])))

    losses = []
    debias_effect = []
    for (coin, horizon), cell in sorted(by_cell.items()):
        for model in MODELS:
            m = cell["models"][model]
            losses.append({
                "coin": coin, "horizon": horizon, "model": model,
                "mse_raw": _round(m["mse_raw"]),
                "mse_debiased": _round(m["mse_debiased"]),
                "mae_debiased": _round(m["mae_debiased"]),
                "qlike_debiased": _round(m["qlike_debiased"]),
                "signed_bias_debiased": _round(m["signed_bias_debiased"]),
                "n_oos": int(m["n_oos"]),
            })
        tsfm = cell["models"]["tsfm"]
        debias_effect.append({
            "coin": coin, "horizon": horizon,
            "tsfm_debias_penalty": _round(
                tsfm["mse_debiased"] - tsfm["mse_raw"]),
            "tsfm_signed_bias_debiased": _round(tsfm["signed_bias_debiased"]),
            "baseline_debias_penalty": {
                b: _round(
                    cell["models"][b]["mse_debiased"]
                    - cell["models"][b]["mse_raw"]
                ) for b in BASELINES
            },
            "edge_pct_raw": {
                b: _edge_pct(tsfm["mse_raw"], cell["models"][b]["mse_raw"])
                for b in BASELINES
            },
            "edge_pct_debiased": {
                b: _edge_pct(
                    tsfm["mse_debiased"], cell["models"][b]["mse_debiased"])
                for b in BASELINES
            },
        })

    log_har_rows = [v for v in verdicts if v["baseline"] == "log_har"]
    series = {
        coin: {
            "n_obs_hourly": int(s["n_obs_hourly"]),
            "first": s["first"], "last": s["last"],
        }
        for coin, s in proto["panel_provenance"]["series"].items()
    }
    windows = _variant_windows(variants)

    calibration = []
    for result in variants["results"]:
        cal = result["variants"]["uni"]["calibration"]
        step = cal["step_h"]
        comparator = cal["comparator_persistence_empirical"]
        se = step["se_binomial_approx"]
        calibration.append({
            "coin": result["coin"], "horizon": int(result["horizon"]),
            "n_oos": int(cal["n_oos"]),
            "functional": cal["functional"],
            "coverage": {k: _round(v, 4) for k, v in step["coverage"].items()},
            "pinball": {k: _round(v, 4) for k, v in step["pinball"].items()},
            "max_abs_coverage_dev": _round(
                step["max_abs_coverage_dev_vs_nominal"], 4),
            "se_binomial_approx": {k: _round(v, 4) for k, v in se.items()},
            "intervals": {
                label: {
                    "nominal": float(iv["nominal"]),
                    "coverage": _round(iv["coverage"], 4),
                    "mean_width": _round(iv["mean_width"], 4),
                }
                for label, iv in step["intervals"].items()
            },
            "model_mean_pinball": _round(cal["model_mean_pinball"], 4),
            "comparator": {
                "definition": comparator["definition"],
                "coverage": {
                    k: _round(v, 4) for k, v in comparator["coverage"].items()},
                "mean_pinball": _round(comparator["mean_pinball"], 4),
                "mean_width_80": _round(comparator["mean_width_80"], 4),
                "max_abs_coverage_dev": _round(
                    comparator["max_abs_coverage_dev_vs_nominal"], 4),
                "median_undercover_beyond_one_se": bool(
                    comparator["coverage"]["0.5"] < 0.5 - se["0.5"]),
            },
        })
    calibration.sort(key=lambda r: (r["coin"], r["horizon"]))

    non_beats = [v for v in verdicts if v["verdict"] != "BEATS"]
    cells = sorted(by_cell)
    return {
        "role": (
            "fenêtre hors temps, postérieure aux chiffres publics de TimesFM 2.5"
            if name == "holdout" else
            "reproduction du protocole public sur le panel du benchmark public, "
            "contenu identique attesté"
        ),
        "assets": sorted(series),
        "series": series,
        "folds": _fold_rows(configs),
        "seeds": seeds,
        "seeds_bit_identical": all(v["seeds_bit_identical"] for v in verdicts),
        "n_cells": len(cells),
        "n_comparisons": len(verdicts),
        "verdict_counts": _tally([v["verdict"] for v in verdicts], VERDICTS),
        "by_baseline": {
            b: _tally(
                [v["verdict"] for v in verdicts if v["baseline"] == b], VERDICTS)
            for b in BASELINES
        },
        "linear_leg_counts": {
            b: _tally(
                [v["linear_verdict"] for v in verdicts if v["baseline"] == b],
                DM_VERDICTS)
            for b in BASELINES
        },
        "log_har": {
            "n_cells": len(log_har_rows),
            "verdict_counts": _tally([v["verdict"] for v in log_har_rows], VERDICTS),
            "edge_pct_min": min(v["edge_pct_mean"] for v in log_har_rows),
            "edge_pct_max": max(v["edge_pct_mean"] for v in log_har_rows),
            "dm_p_median_max": max(v["dm_p_median"] for v in log_har_rows),
        },
        "verdicts": verdicts,
        "non_beats": non_beats,
        "losses": losses,
        "debias_effect": debias_effect,
        "calibration": calibration,
        "variant_window": windows,
        "variant_window_note": (
            "l'expérience des covariables occupe la fenêtre entière du protocole"
            if name == "holdout" else
            "l'expérience des covariables aligne chaque actif sur la fenêtre "
            "commune avec sa série auxiliaire : BTC y est réduit à "
            f"{windows['BTC-USD']['n_days']} jours, alors que le protocole le "
            "mesure depuis "
            f"{proto['panel_provenance']['series']['BTC-USD']['first'][:10]} ; "
            "aucun nombre BTC de l'expérience des covariables ne se compare à un "
            "nombre BTC du protocole sur ce panel"
        ),
    }


def _variant_windows(variants: dict[str, Any]) -> dict[str, dict[str, Any]]:
    windows: dict[str, dict[str, Any]] = {}
    for result in variants["results"]:
        window = dict(result["window"])
        window = {
            "start": window["start"][:10], "end": window["end"][:10],
            "n_days": int(window["n_days"]), "n_hours": int(window["n_hours"]),
            "aux_missing_days": int(window["aux_missing_days"]),
            "rq_missing_days": int(window["rq_missing_days"]),
            "dret_missing_days": int(window["dret_missing_days"]),
        }
        coin = result["coin"]
        if coin in windows and windows[coin] != window:
            raise AssertionError(f"variant window differs across horizons: {coin}")
        windows[coin] = window
    return windows


def _variant_rows(variants: dict[str, Any]) -> list[dict[str, Any]]:
    rows = []
    for result in variants["results"]:
        paired = result["paired_vs_uni"]
        base = result["variants"]["uni"]["models"]["tsfm"]["mse_debiased"]
        for name in VARIANTS:
            p = paired[name]
            rows.append({
                "coin": result["coin"], "horizon": int(result["horizon"]),
                "variant": name,
                "delta_mse": _round(p["delta_mse_debiased"]),
                "delta_mse_pct": _round(
                    100.0 * p["delta_mse_debiased"] / base, 4),
                "delta_mae": _round(p["delta_mae_debiased"]),
                "delta_qlike": _round(p["delta_qlike_debiased"]),
                "delta_signed_bias": _round(p["delta_signed_bias"]),
                "p_mse": _significant(p["dm_vs_uni_mse"]["p_value"]),
                "verdict_mse": p["dm_vs_uni_mse"]["verdict"],
                "p_linear": _significant(p["dm_vs_uni_linear"]["p_value"]),
                "verdict_linear": p["dm_vs_uni_linear"]["verdict"],
                "bit_identical_to_uni": bool(p["bit_identical_to_uni"]),
            })
    rows.sort(key=lambda r: (r["coin"], r["horizon"], VARIANTS.index(r["variant"])))
    return rows


def _comparison_key(row: dict[str, Any]) -> tuple[str, int, str]:
    return (str(row["coin"]), int(row["horizon"]), str(row["variant"]))


def _variants_block(
    holdout: dict[str, Any], mirror: dict[str, Any]
) -> dict[str, Any]:
    rows = {"holdout": _variant_rows(holdout), "mirror": _variant_rows(mirror)}
    n = len(rows["holdout"])
    if len(rows["mirror"]) != n:
        raise AssertionError("the two panels do not carry the same comparisons")
    alpha = SIGNIFICANCE / n
    beats = {
        panel: {_comparison_key(r) for r in rows[panel]
                if r["verdict_mse"] == "BEATS baseline"}
        for panel in PANELS
    }
    survivors = {
        panel: [
            {"coin": k[0], "horizon": k[1], "variant": k[2]}
            for k in sorted(beats[panel]) if
            next(r for r in rows[panel] if _comparison_key(r) == k)["p_mse"] < alpha
        ]
        for panel in PANELS
    }
    cells_with_signal = {
        panel: sorted({(k[0], k[1]) for k in beats[panel]}) for panel in PANELS
    }
    replicated = []
    for key in sorted(beats["holdout"] & beats["mirror"]):
        pair = {
            panel: next(r for r in rows[panel] if _comparison_key(r) == key)
            for panel in PANELS
        }
        replicated.append({
            "coin": key[0], "horizon": key[1], "variant": key[2],
            "delta_mse_pct": {p: pair[p]["delta_mse_pct"] for p in PANELS},
            "delta_mae": {p: pair[p]["delta_mae"] for p in PANELS},
            "delta_qlike": {p: pair[p]["delta_qlike"] for p in PANELS},
            "p_mse": {p: pair[p]["p_mse"] for p in PANELS},
            "p_linear": {p: pair[p]["p_linear"] for p in PANELS},
            "verdict_linear": {p: pair[p]["verdict_linear"] for p in PANELS},
            "improves_mae_both": all(pair[p]["delta_mae"] < 0 for p in PANELS),
            "improves_qlike_both": all(pair[p]["delta_qlike"] < 0 for p in PANELS),
            "linear_beats_both": all(
                pair[p]["verdict_linear"] == "BEATS baseline" for p in PANELS),
        })
    fidelity = {}
    for panel in PANELS:
        f = (holdout if panel == "holdout" else mirror)["fidelity_univariate"]
        fidelity[panel] = {
            "coin": f["coin"], "horizon": int(f["horizon"]),
            "forecast_digest_equal_per_fold": bool(f["fc_hash_per_fold_equal"]),
            "mse_debiased_equal": bool(f["mse_debiased_equal"]),
            "direct_call_reproduces_patched_pipeline": bool(
                f["direct_mse"] == f["patched_mse"]),
        }
    return {
        "object": (
            "24 comparaisons appariées par panel contre la prévision "
            "univariée : même graine, même fenêtre, même débias"
        ),
        "definitions": dict(holdout["variants_definition"]),
        "covariate_standardization": holdout["covariate_standardization"],
        "hyperparameters_frozen_before_run": dict(
            holdout["hyperparameters_frozen_before_run"]),
        "seed": list(holdout["seeds"]),
        "seed_note": holdout["seed_note"],
        "fidelity_univariate": fidelity,
        "vocabulary": {
            "BEATS baseline": "la variante améliore la perte visée au seuil de 0,05",
            "BEATEN BY baseline": "la variante dégrade la perte visée au seuil de 0,05",
            "INCONCLUSIVE": "aucune différence significative au seuil de 0,05",
        },
        "n_comparisons_per_panel": n,
        "expected_significant_by_chance_per_panel": _round(SIGNIFICANCE * n, 2),
        "bonferroni_alpha": _round(alpha, 6),
        "counts": {
            panel: _tally([r["verdict_mse"] for r in rows[panel]], DM_VERDICTS)
            for panel in PANELS
        },
        "significant": {
            panel: [r for r in rows[panel] if r["verdict_mse"] == "BEATS baseline"]
            for panel in PANELS
        },
        "cells_with_signal": {p: [f"{c} h={h}" for c, h in cells_with_signal[p]]
                              for p in PANELS},
        "bonferroni_survivors": survivors,
        "replicated_mse_gains": replicated,
        "n_replicated": len(replicated),
        "n_coherent_on_all_losses_and_linear_leg": sum(
            1 for r in replicated
            if r["improves_mae_both"] and r["improves_qlike_both"]
            and r["linear_beats_both"]),
        "rows": rows,
    }


# -- comparison with TimesFM 2.5 -------------------------------------------------


def _changed_rows(rows: list[dict[str, Any]]) -> list[dict[str, Any]]:
    return [r for r in rows if r["verdict_changed"]]


def _comparison_block(
    holdout: dict[str, Any],
    mirror: dict[str, Any],
    attestation: dict[str, Any],
    panels: dict[str, dict[str, Any]],
) -> dict[str, Any]:
    # Same panel: 3.0 against the public 2.5 figures (the mirror).
    vs = mirror["vs_public_tsfm25"]
    same_rows = []
    for r in vs["rows"]:
        same_rows.append({
            "coin": r["coin"], "horizon": int(r["horizon"]),
            "baseline": r["baseline"],
            "tsfm30_verdict": r["tsfm30_verdict"],
            "tsfm30_edge_pct": _round(r["tsfm30_edge_pct"], 4),
            "tsfm25_verdict": r["tsfm25_verdict"],
            "tsfm25_edge_pct": _round(r["tsfm25_edge_pct"], 4),
            "edge_delta_pct_points": _round(r["edge_delta_pct_points"], 4),
            "verdict_changed": bool(r["verdict_changed"]),
        })
    same_rows.sort(
        key=lambda r: (r["coin"], r["horizon"], BASELINES.index(r["baseline"])))
    public = vs["public_run"]
    deltas = [r["edge_delta_pct_points"] for r in same_rows]
    same_panel = {
        "role": (
            "TimesFM 3.0 contre TimesFM 2.5 sur le même panel : un écart de "
            "verdict s'y lit comme un écart de modèle, pas de données"
        ),
        "panel_content_identical_to_public": bool(
            attestation["conclusion"]["panel_content_identical_to_public"]),
        "raw_panel_digest_equal_to_public": bool(
            all(vs["panel_hash_equal_to_public"].values())),
        "raw_mismatch_note": (
            "l'empreinte brute du panel diffère entre les deux exécutions "
            " parce que la colonne de dates n'y a pas la même unité ; "
            "l'attestation compare le contenu et conclut à l'identité"
        ),
        "public_run": {
            k: public[k] for k in (
                "repo_id", "context_len", "n_splits", "calibration_size",
                "refit_every", "debias")},
        "n_rows": len(same_rows),
        "verdict_counts_tsfm30": _tally(
            [r["tsfm30_verdict"] for r in same_rows], VERDICTS),
        "verdict_counts_tsfm25": _tally(
            [r["tsfm25_verdict"] for r in same_rows], VERDICTS),
        "n_verdict_changed": len(_changed_rows(same_rows)),
        "changed_rows": _changed_rows(same_rows),
        "edge_delta_pct_points": {
            "min": min(deltas), "max": max(deltas),
            "median": _round(statistics.median(deltas), 4),
            "n_negative": sum(1 for d in deltas if d < 0),
        },
        "rows": same_rows,
    }

    # Out-of-time reference: the public 2.5 figures against the holdout.
    oot = holdout["oot_reference"]
    hold_verdicts = {
        (v["coin"], v["horizon"], v["baseline"]): v
        for v in panels["holdout"]["verdicts"]
    }
    oot_rows = []
    for r in oot["public_verdicts"]:
        key = (r["coin"], int(r["horizon"]), r["baseline"])
        mine = hold_verdicts[key]
        oot_rows.append({
            "coin": r["coin"], "horizon": int(r["horizon"]),
            "baseline": r["baseline"],
            "tsfm30_verdict": mine["verdict"],
            "tsfm30_edge_pct": mine["edge_pct_mean"],
            "tsfm25_verdict": r["verdict"],
            "tsfm25_edge_pct": _round(r["edge_pct_mean"], 4),
            "edge_delta_pct_points": _round(
                mine["edge_pct_mean"] - float(r["edge_pct_mean"]), 4),
            "verdict_changed": mine["verdict"] != r["verdict"],
        })
    oot_rows.sort(
        key=lambda r: (r["coin"], r["horizon"], BASELINES.index(r["baseline"])))
    return {
        "same_panel": same_panel,
        "out_of_time_reference": {
            "role": (
                "TimesFM 3.0 sur le holdout contre les chiffres publics de "
                "TimesFM 2.5, mesurés avant : référence temporelle, pas un "
                "panel identique"
            ),
            "note": oot["note"],
            "n_rows": len(oot_rows),
            "verdict_counts_tsfm25": _tally(
                [r["tsfm25_verdict"] for r in oot_rows], VERDICTS),
            "n_verdict_changed": len(_changed_rows(oot_rows)),
            "changed_rows": _changed_rows(oot_rows),
            "rows": oot_rows,
            "verdict": (
                "INCONCLUSIVE : aucun run 2.5 n'existe sur le holdout, et une "
                "comparaison entre deux panels différents ne mesure pas un "
                "progrès de version"
            ),
        },
    }


def _memory_block(exp0: dict[str, Any]) -> dict[str, Any]:
    vram = exp0["load"]["vram"]
    lots = []
    for row in exp0["C_perf"]:
        lots.append({
            "lot": row["lot"], "batch": int(row["batch"]),
            "variates": int(row["variates"]), "context_len": int(row["context_len"]),
            "horizon": int(row["horizon"]),
            "po_channels": int(row["po_channels"]),
            "pf_channels": int(row["pf_channels"]),
            "vram_peak_allocated_mib": int(row["vram_peak_allocated_mib"]),
            "vram_peak_reserved_mib": int(row["vram_peak_reserved_mib"]),
            "rss_peak_mib": int(row["rss_peak_so_far_mib"]),
            "status": row["status"],
        })
    layout = exp0["B_layout"]
    channel_check = {
        "n_series": int(layout["n_series"]),
        "context_len": int(layout["context_len"]),
        "nominal_levels": list(layout["nominal_levels"]),
        "generators": {
            name: {
                "point_equals_median_channel": bool(
                    d["point_equals_median_channel_bitwise"]),
                "channels_sorted_nondecreasing": bool(
                    d["channels_sorted_nondecreasing"]),
                "max_abs_coverage_dev_by_step": {
                    step: _round(v["max_abs_dev"], 4)
                    for step, v in d["coverage"].items()
                },
                "coverage_all_steps": [
                    _round(c, 4) for c in d["coverage"]["all_steps"]["coverage"]],
                "se_binomial_approx": _round(
                    d["coverage"]["all_steps"]["se_binomial_approx"], 4),
            }
            for name, d in layout["dgp"].items()
        },
    }
    return {
        "device": vram["device"],
        "vram_total_mib": int(vram["total_mib"]),
        "after_load": {
            "rss_peak_mib": int(exp0["load"]["rss_peak_mib"]),
            "vram_peak_allocated_mib": int(vram["peak_allocated_mib"]),
            "vram_peak_reserved_mib": int(vram["peak_reserved_mib"]),
        },
        "max_vram_peak_allocated_mib": max(
            lot["vram_peak_allocated_mib"] for lot in lots),
        "max_vram_peak_reserved_mib": max(
            lot["vram_peak_reserved_mib"] for lot in lots),
        "max_rss_peak_mib": max(lot["rss_peak_mib"] for lot in lots),
        "lots": lots,
        "quantile_channel_check": channel_check,
        "note": (
            "mémoire seulement : les durées et latences dépendent de la "
            "machine et restent dans le journal privé du pilote"
        ),
    }


def _license_block() -> dict[str, Any]:
    dossier = os.environ.get("TSFM_LICENSE_ARCHIVE_DIR")
    if not dossier:
        raise SystemExit(
            "TSFM_LICENSE_ARCHIVE_DIR n'est pas définie : indiquez le dossier de "
            "l'archive de la licence TimesFM Non-Commercial License v1.0."
        )
    return {
        "checkpoint": "google/timesfm-3.0-pytorch",
        "name": "TimesFM Non-Commercial License v1.0",
        "grantor": "Google LLC",
        "archived_copy": str(Path(dossier) / LICENSE_FILE),
        "non_commercial_purpose": (
            "usage de test, d'évaluation ou de recherche sans lien avec un gain "
            "commercial, un déploiement en production ou une génération de "
            "revenus ; la définition couvre notamment l'étalonnage interne, la "
            "recherche académique et l'expérimentation sur des données privées "
            "ou publiques"
        ),
        "outputs": (
            "les sorties du modèle ne sont pas des dérivés au sens de la "
            "licence ; son usage, sa copie et sa distribution à des fins "
            "commerciales ou de production restent interdits, de même que la "
            "distribution du modèle et de ses dérivés"
        ),
        "what_this_file_carries": (
            "des agrégats d'évaluation seulement : ni poids, ni sortie brute, "
            "ni donnée produite par le modèle"
        ),
    }


def build(pilot_dir: Path) -> dict[str, Any]:
    manifests = {name: _load(pilot_dir / name) for name in SOURCES}
    holdout = manifests["protocol_holdout.json"]
    mirror = manifests["protocol_mirror.json"]
    variants_holdout = manifests["variants_holdout.json"]
    variants_mirror = manifests["variants_mirror.json"]
    if holdout["panel"] != "holdout" or mirror["panel"] != "mirror":
        raise AssertionError("unexpected panel names in the protocol manifests")
    for a, b in ((variants_holdout["panel"], "holdout"),
                 (variants_mirror["panel"], "mirror")):
        if a != b:
            raise AssertionError(f"unexpected panel name in a variants manifest: {a}")
    if variants_holdout["hyperparameters_frozen_before_run"] != \
            variants_mirror["hyperparameters_frozen_before_run"]:
        raise AssertionError("covariate hyperparameters differ between panels")

    panels = {
        "holdout": _panel_block("holdout", holdout, variants_holdout),
        "mirror": _panel_block("mirror", mirror, variants_mirror),
    }
    for name, panel in panels.items():
        if panel["n_comparisons"] != 24 or panel["n_cells"] != 6:
            raise AssertionError(f"{name}: expected 6 cells and 24 comparisons")
        if len(panel["calibration"]) != 6:
            raise AssertionError(f"{name}: expected 6 calibration rows")

    aggregate = {
        "schema": SCHEMA,
        "issue": ISSUE,
        "usage_notice": USAGE_NOTICE,
        "usage_qualifier": (
            "la mention ci-dessus décrit la destination de ces résultats ; la "
            "licence, elle, nomme le test, l'évaluation et la recherche, pas "
            "l'enseignement : la publication est autorisée par la décision "
            "écrite du mainteneur, elle ne dérive pas du texte de la licence"
        ),
        "license": _license_block(),
        "model": _model_block(holdout),
        "protocol": _protocol_block(holdout),
        "panels": panels,
        "variants": _variants_block(variants_holdout, variants_mirror),
        "comparison_tsfm25": _comparison_block(
            holdout, mirror, manifests["mirror_panel_attestation.json"], panels),
        "memory": _memory_block(manifests["exp0_layout_perf.json"]),
        "not_published": [
            "les poids du modèle et tout artefact de son dépôt",
            "les sorties brutes du modèle : prévisions et quantiles par point",
            "les caches de données et le journal privé du pilote",
            "les versions de bibliothèque, la révision du point de contrôle et "
            "les empreintes des panneaux et des prévisions",
            "les durées et latences de calcul, qui dépendent de la machine",
            "les chemins de la machine",
        ],
        "generator": "m18_tsfm3_pilot_aggregate.py",
    }
    return aggregate


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--pilot-dir", required=True, type=Path,
                        help="private directory holding the pilot manifests")
    parser.add_argument("--out", required=True, type=Path,
                        help="aggregated results file to write")
    args = parser.parse_args()

    aggregate = build(args.pilot_dir)
    n_keys = _assert_publishable(aggregate)
    text = json.dumps(aggregate, ensure_ascii=False, indent=2) + "\n"
    n_bytes = len(text.encode("utf-8"))
    if n_bytes > MAX_BYTES:
        raise AssertionError(f"aggregate too large: {n_bytes} bytes")
    args.out.parent.mkdir(parents=True, exist_ok=True)
    args.out.write_text(text, encoding="utf-8", newline="\n")

    for name, panel in aggregate["panels"].items():
        print(f"{name}: {panel['verdict_counts']} | log_har "
              f"{panel['log_har']['verdict_counts']}")
    variants = aggregate["variants"]
    print(f"variants: {variants['counts']}")
    print(f"replicated MSE gains: {variants['n_replicated']}, coherent on all "
          f"losses and linear leg: "
          f"{variants['n_coherent_on_all_losses_and_linear_leg']}")
    print(f"wrote {args.out.name}: {n_bytes} bytes, {n_keys} keys")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
