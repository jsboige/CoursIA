"""Contrat CPU du registre J-lens et du croisement des deux axes (#8236)."""

from __future__ import annotations

import json
import sys
from pathlib import Path

import numpy as np
import pytest

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))

from ict import sae_scales
from ict.jlens_scales import (
    calibration_axes_report,
    format_axes_report,
    jlens_coverage_report,
    scan_jlens_traces,
)

EXPECTED_JLENS_LAYERS = {
    "Qwen/Qwen3-1.7B-Base": 14,
    "Qwen/Qwen3-8B-Base": 18,
    "Qwen/Qwen3-30B-A3B-Base": 24,
    "Qwen/Qwen3.5-2B-Base": 12,
    "Qwen/Qwen3.5-9B-Base": 16,
    "Qwen/Qwen3.5-27B": 32,
    "Qwen/Qwen3.5-35B-A3B-Base": 20,
}

TRACES_DIR = Path(__file__).resolve().parent.parent / "traces"


def _text(value: str) -> np.ndarray:
    return np.array([ord(char) for char in value], dtype=np.int16)


def _write_jlens_trace(
    directory: Path,
    filename: str,
    model: str,
    layers: list[int],
    *,
    lens_sha256: str | None = None,
    provenance: str | None = None,
    n_fit: int = 458,
    metric_size: int = 3,
) -> Path:
    arrays = {
        "meta_model": _text(model),
        "meta_layers": np.array(layers, dtype=np.int64),
        "meta_n_fit": np.array([n_fit], dtype=np.int64),
        "meta_max_seq_len": np.array([128], dtype=np.int64),
        "meta_skip_first": np.array([16], dtype=np.int64),
        "meta_n_eval": np.array([4, 4, 4, 4, 4], dtype=np.int64),
    }
    if lens_sha256 is not None:
        arrays["meta_lens_sha256"] = _text(lens_sha256)
    if provenance is not None:
        arrays["meta_provenance"] = _text(provenance)
    for layer in layers:
        for set_name in ("dialogue", "math"):
            arrays[f"{set_name}__{layer}"] = np.arange(metric_size, dtype=np.float64)
    path = directory / filename
    np.savez_compressed(path, **arrays)
    return path


def _write_fidelity_trace(directory: Path, filename: str, scale: dict, layer: int) -> Path:
    variant = scale["sae_variants"][0]
    meta = {
        "model": scale["model"],
        "n_layers": scale["n_layers"],
        "layer": layer,
        "d_model": scale["d_model"],
        "d_sae": variant["d_sae"],
        "k": variant["k"],
        "sae_repo": variant["repo"],
    }
    path = directory / filename
    np.savez_compressed(path, meta=np.array(json.dumps(meta)))
    return path


def test_le_registre_des_backbones_est_partage_avec_l_axe_sae():
    """Le registre n'est pas dupliqué : il est importé, donc identique."""
    from ict.jlens_scales import QWEN_SCOPE_SCALES

    assert QWEN_SCOPE_SCALES is sae_scales.QWEN_SCOPE_SCALES
    assert len(QWEN_SCOPE_SCALES) == 7


def test_profondeur_relative_appariee_des_sept_backbones(tmp_path):
    report = jlens_coverage_report(tmp_path, layer_frac=0.5)
    assert {row["model"]: row["target_layer"] for row in report["rows"]} == \
        EXPECTED_JLENS_LAYERS


def test_variante_de_checkpoint_est_distinguee_de_la_sonde_exacte(tmp_path):
    _write_jlens_trace(
        tmp_path,
        "calib_jlens_1-7b.npz",
        "Qwen/Qwen3-1.7B-Base",
        [7, 14],
    )
    _write_jlens_trace(
        tmp_path,
        "calib_jlens_8b.npz",
        "Qwen/Qwen3-8B",
        [9, 18],
    )
    report = jlens_coverage_report(tmp_path)
    exact = next(row for row in report["rows"] if row["model"] == "Qwen/Qwen3-1.7B-Base")
    variant = next(row for row in report["rows"] if row["model"] == "Qwen/Qwen3-8B-Base")
    assert exact["status"] == "collectée"
    assert exact["exact_checkpoint"] is True
    assert variant["status"] == "variante de checkpoint"
    assert variant["collected"] is True
    assert variant["exact_checkpoint"] is False
    assert variant["variant_traces"] == ["calib_jlens_8b.npz"]
    assert report["n_collected"] == 2
    assert report["n_strict"] == 1


def test_trace_hors_registre_est_signalee_sans_etre_comptee(tmp_path):
    _write_jlens_trace(
        tmp_path,
        "calib_jlens_inconnu.npz",
        "Qwen/Qwen3-4B-Base",
        [8, 16],
    )
    report = jlens_coverage_report(tmp_path)
    assert report["unknown_traces"] == ["calib_jlens_inconnu.npz"]
    assert report["n_collected"] == 0


def test_trace_sans_identite_de_modele_est_refusee(tmp_path):
    path = tmp_path / "calib_jlens_sans_modele.npz"
    np.savez_compressed(path, meta_layers=np.array([7, 14], dtype=np.int64))
    with pytest.raises(ValueError, match="meta_model"):
        scan_jlens_traces(tmp_path)


def test_vecteur_de_metriques_de_mauvaise_forme_est_refuse(tmp_path):
    _write_jlens_trace(
        tmp_path,
        "calib_jlens_mauvais.npz",
        "Qwen/Qwen3-1.7B-Base",
        [14],
        metric_size=2,
    )
    with pytest.raises(ValueError, match="métriques"):
        scan_jlens_traces(tmp_path)


def test_sonde_ajustee_localement_ne_porte_ni_empreinte_ni_reference(tmp_path):
    path = _write_jlens_trace(
        tmp_path,
        "calib_jlens_local.npz",
        "Qwen/Qwen3.5-2B-Base",
        [6, 12],
    )
    scanned = scan_jlens_traces(tmp_path)
    assert scanned[0]["provenance_kind"] == "ajustement local"
    assert scanned[0]["lens_sha256"] is None
    assert scanned[0]["provenance"] is None
    assert scanned[0]["n_fit"] == 458
    row = next(
        item for item in jlens_coverage_report(tmp_path)["rows"]
        if item["model"] == "Qwen/Qwen3.5-2B-Base"
    )
    assert row["provenance"] == "ajustement local"
    assert row["other_depths"] == [6]
    assert path.name == "calib_jlens_local.npz"


def test_sonde_publiee_porte_son_empreinte(tmp_path):
    _write_jlens_trace(
        tmp_path,
        "calib_jlens_publiee.npz",
        "Qwen/Qwen3.5-9B-Base",
        [8, 16],
        lens_sha256="a22ae1995d5adee3",
        provenance="neuronpedia/Qwen3-5-9B/lens.pt",
    )
    row = next(
        item for item in jlens_coverage_report(tmp_path)["rows"]
        if item["model"] == "Qwen/Qwen3.5-9B-Base"
    )
    assert row["provenance"] == "publiée"
    assert row["lens_sha256"] == "a22ae1995d5adee3"


def test_le_tete_a_tete_exige_le_meme_checkpoint_sur_les_deux_axes(tmp_path):
    """Une SAE en `-Base` et une J-lens sans `-Base` ne forment pas un tête-à-tête."""
    scale = next(
        item for item in sae_scales.QWEN_SCOPE_SCALES
        if item["model"] == "Qwen/Qwen3-8B-Base"
    )
    _write_fidelity_trace(
        tmp_path,
        "calib_fidelity_8b.npz",
        scale,
        EXPECTED_JLENS_LAYERS[scale["model"]],
    )
    _write_jlens_trace(
        tmp_path,
        "calib_jlens_8b.npz",
        "Qwen/Qwen3-8B",
        [9, 18],
    )
    report = calibration_axes_report(tmp_path)
    row = next(item for item in report["rows"] if item["model"] == scale["model"])
    assert row["sae_collected"] is True
    assert row["jlens_collected"] is True
    assert row["joint_strict"] is False
    assert row["joint"] == "deux axes, checkpoints distincts"
    assert report["counts"]["joint"] == 1
    assert report["counts"]["joint_strict"] == 0


def test_un_axe_seul_est_nomme_pour_le_backbone_sans_sae(tmp_path):
    _write_jlens_trace(
        tmp_path,
        "calib_jlens_27b.npz",
        "Qwen/Qwen3.5-27B",
        [16, 32],
    )
    report = calibration_axes_report(tmp_path)
    row = next(item for item in report["rows"] if item["model"] == "Qwen/Qwen3.5-27B")
    assert row["sae_collected"] is False
    assert row["jlens_collected"] is True
    assert row["joint"] == "axe J-lens seul"
    assert row["joint_strict"] is False


def test_traces_committees_ferment_le_cliquet_des_deux_axes():
    """Le corpus committé donne la matrice mesurée de l'épic."""
    report = calibration_axes_report(TRACES_DIR)
    counts = report["counts"]
    assert counts["sae"] == 4
    assert counts["jlens"] == 5
    assert counts["jlens_strict"] == 4
    assert counts["joint"] == 4
    assert counts["joint_strict"] == 3
    assert not report["jlens_report"]["unknown_traces"]

    rows = {row["model"]: row for row in report["rows"]}
    assert rows["Qwen/Qwen3-8B-Base"]["jlens_status"] == "variante de checkpoint"
    assert rows["Qwen/Qwen3-8B-Base"]["jlens_variant_traces"] == \
        ["calib_jlens_qwen3-8b.npz"]
    assert rows["Qwen/Qwen3.5-27B"]["joint"] == "axe J-lens seul"
    for model in ("Qwen/Qwen3-30B-A3B-Base", "Qwen/Qwen3.5-35B-A3B-Base"):
        assert rows[model]["joint"] == "aucun axe"
        assert rows[model]["sae_status"] == "GPU-gated"
        assert rows[model]["jlens_status"] == "GPU-gated"
    for model in ("Qwen/Qwen3-1.7B-Base", "Qwen/Qwen3.5-2B-Base"):
        assert rows[model]["jlens_provenance"] == "ajustement local"


def test_axe_sae_du_rapport_compose_est_celui_du_registre_existant():
    """Aucun second calcul de l'axe SAE : la source reste unique."""
    combined = calibration_axes_report(TRACES_DIR)
    direct = sae_scales.coverage_report(TRACES_DIR)
    assert combined["counts"]["sae"] == direct["n_collected"]
    assert combined["sae_report"]["rows"] == direct["rows"]


def test_le_format_rend_les_compteurs_des_deux_axes():
    rendered = format_axes_report(calibration_axes_report(TRACES_DIR))
    assert "Axe SAE : 4/7" in rendered
    assert "Axe J-lens : 5/7" in rendered
    assert "Tête-à-tête strict (même checkpoint) : 3/7" in rendered
    assert "ni exécutées ni simulées" in rendered
