"""Contrat CPU du contrôle de quantification NF4 (#8236)."""

from __future__ import annotations

import json
import sys
from pathlib import Path

import numpy as np
import pytest

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))

from ict import sae_scales  # noqa: E402
from ict.jlens_scales import jlens_coverage_report, scan_jlens_traces  # noqa: E402
from ict.nf4_calibration import (  # noqa: E402
    check_readout_quantization,
    compare_fidelity,
    compare_jlens,
    format_jlens_comparison,
    judge_fidelity,
    judge_jlens,
    pair_jlens_traces,
    trace_directory,
)
from scripts.nf4_loading import tensors_by_shard  # noqa: E402

SETS = ("code_python", "dialogue", "math", "narrative_en", "prose_fr")


def _text(value: str) -> np.ndarray:
    return np.array([ord(char) for char in value], dtype=np.int16)


def _write_jlens(base: Path, model: str, *, quantization: str | None = None,
                 shift: float = 0.0, swap: bool = False, level: float = 1.0,
                 layers: tuple[int, int] = (8, 16), n_fit: int = 458) -> Path:
    """Trace synthétique : cinq jeux étagés, couche profonde plus basse."""
    order = list(range(len(SETS)))
    if swap:
        order = order[::-1]
    arrays = {
        "meta_model": _text(model),
        "meta_layers": np.array(layers, dtype=np.int64),
        "meta_n_fit": np.array([n_fit], dtype=np.int64),
        "meta_max_seq_len": np.array([128], dtype=np.int64),
        "meta_skip_first": np.array([16], dtype=np.int64),
        "meta_n_eval": np.full(len(SETS), 4, dtype=np.int64),
        "meta_lens_sha256": _text("0123456789abcdef"),
        "meta_provenance": _text("depot/sonde.pt"),
    }
    for rank, name in zip(order, SETS):
        for depth, layer in enumerate(layers):
            value = level + 0.1 * rank - 0.05 * depth + shift
            arrays[f"{name}__{layer}"] = np.array([value / 10, value, 10 * value])
    if quantization is not None:
        arrays["meta_quantization"] = _text(quantization)
    folder = trace_directory(base, quantization or "bf16")
    folder.mkdir(parents=True, exist_ok=True)
    path = folder / f"calib_jlens_{model.split('/')[-1].lower()}.npz"
    np.savez_compressed(path, **arrays)
    return path


def _write_fidelity(base: Path, *, quantization: str | None, fvu: float,
                    counts: list[int], k: int = 50) -> Path:
    meta = {"model": "Qwen/Qwen3.5-9B-Base", "sae_repo": "depot/sae", "layer": 16,
            "n_layers": 32, "d_model": 4096, "d_sae": len(counts), "k": k}
    if quantization is not None:
        meta["quantization"] = quantization
    report = {"n_tokens": 10, "fvu": fvu, "reconstruction_mse": fvu / 5,
              "layer_frac": 0.5161, "per_set": {name: {"fvu": fvu} for name in SETS}}
    folder = trace_directory(base, quantization or "bf16")
    folder.mkdir(parents=True, exist_ok=True)
    path = folder / "calib_fidelity_qwen3-5-9b-base_layer16of32.npz"
    np.savez_compressed(path, counts_total=np.array(counts, dtype=np.int64),
                        report=np.array(json.dumps(report)),
                        meta=np.array(json.dumps(meta)))
    return path


# --- où écrire, que refuser ------------------------------------------------- #
def test_nf4_traces_live_apart(tmp_path):
    assert trace_directory(tmp_path, "bf16") == tmp_path
    assert trace_directory(tmp_path, "nf4") == tmp_path / "nf4"
    with pytest.raises(ValueError, match="précision inconnue"):
        trace_directory(tmp_path, "int8")


def test_readout_guard_refuses_a_quantized_checkpoint_in_both_modes():
    """Le producteur SAE passait le nom du modèle à la place de l'autorisation.

    Toute chaîne non vide étant vraie, la garde bf16 ne levait jamais.
    """
    check_readout_quantization(None, "bf16")
    check_readout_quantization(None, "nf4")
    with pytest.raises(ValueError, match="bf16"):
        check_readout_quantization({"quant_method": "bitsandbytes"}, "bf16")
    with pytest.raises(ValueError, match="déjà une quantification"):
        check_readout_quantization({"quant_method": "awq"}, "nf4")


def test_registries_do_not_count_an_nf4_trace_as_a_collected_size(tmp_path):
    _write_jlens(tmp_path, "Qwen/Qwen3.5-9B-Base", quantization="nf4")
    _write_fidelity(tmp_path, quantization="nf4", fvu=0.35, counts=[1, 2, 3])
    assert jlens_coverage_report(tmp_path)["n_collected"] == 0
    assert sae_scales.coverage_report(tmp_path)["n_collected"] == 0
    assert scan_jlens_traces(tmp_path / "nf4")[0]["quantization"] == "nf4"


# --- axe J-lens -------------------------------------------------------------- #
def test_pairing_skips_sizes_without_a_bf16_reference(tmp_path):
    _write_jlens(tmp_path, "Qwen/Qwen3.5-9B-Base")
    _write_jlens(tmp_path, "Qwen/Qwen3.5-9B-Base", quantization="nf4", shift=0.01)
    _write_jlens(tmp_path, "Qwen/Qwen3-14B", quantization="nf4")
    pairs = pair_jlens_traces(tmp_path)
    assert [ref["model"] for ref, _ in pairs] == ["Qwen/Qwen3.5-9B-Base"]
    comparison = compare_jlens(*pairs[0])
    assert comparison["delta"].shape == (5, 2, 3)
    np.testing.assert_allclose(comparison["delta"][..., 1], 0.01)


def test_comparison_refuses_another_protocol_or_another_precision(tmp_path):
    _write_jlens(tmp_path, "Qwen/Qwen3.5-9B-Base")
    _write_jlens(tmp_path, "Qwen/Qwen3.5-9B-Base", quantization="nf4", n_fit=100)
    reference, quantized = pair_jlens_traces(tmp_path)[0]
    with pytest.raises(ValueError, match="n_fit"):
        compare_jlens(reference, quantized)
    with pytest.raises(ValueError, match="bf16 puis une trace nf4"):
        compare_jlens(reference, reference)


def _verdict(tmp_path, **nf4):
    _write_jlens(tmp_path, "Qwen/Qwen3.5-9B-Base")
    _write_jlens(tmp_path, "Qwen/Qwen3.5-2B-Base", level=1.4)
    _write_jlens(tmp_path, "Qwen/Qwen3.5-27B", level=3.0)
    _write_jlens(tmp_path, "Qwen/Qwen3.5-9B-Base", quantization="nf4", **nf4)
    comparison = compare_jlens(*pair_jlens_traces(tmp_path)[0])
    return judge_jlens(comparison, scan_jlens_traces(tmp_path))


def test_small_shift_is_admitted_and_the_nearest_size_sets_the_margin(tmp_path):
    verdict = _verdict(tmp_path, shift=0.05)
    row = verdict["rel_l2"]
    assert row["taille_voisine"] == "Qwen/Qwen3.5-2B-Base"
    assert row["marge"] == pytest.approx(0.2)
    assert row["ecart"] == pytest.approx(0.05)
    assert all(r["admis"] for r in verdict.values())
    assert "refusé" not in format_jlens_comparison(verdict)


def test_a_shift_beyond_half_the_gap_between_sizes_is_refused(tmp_path):
    verdict = _verdict(tmp_path, shift=0.25)
    assert not verdict["rel_l2"]["niveau"]
    assert verdict["rel_l2"]["ordre"] and verdict["rel_l2"]["profondeur"]
    assert not verdict["rel_l2"]["admis"]


def test_reordered_prompt_sets_are_refused_even_at_the_same_level(tmp_path):
    verdict = _verdict(tmp_path, swap=True)
    assert verdict["kl"]["niveau"]
    assert verdict["kl"]["spearman"] == pytest.approx(-1.0)
    assert not verdict["kl"]["admis"]


def test_the_level_criterion_needs_another_size(tmp_path):
    _write_jlens(tmp_path, "Qwen/Qwen3.5-9B-Base")
    _write_jlens(tmp_path, "Qwen/Qwen3.5-9B-Base", quantization="nf4")
    comparison = compare_jlens(*pair_jlens_traces(tmp_path)[0])
    with pytest.raises(ValueError, match="aucune autre taille"):
        judge_jlens(comparison, scan_jlens_traces(tmp_path))


# --- axe SAE ------------------------------------------------------------------ #
def test_fidelity_comparison_counts_shared_features(tmp_path):
    ref = _write_fidelity(tmp_path, quantization=None, fvu=0.35, counts=[4, 4, 2, 0])
    nf4 = _write_fidelity(tmp_path, quantization="nf4", fvu=0.37, counts=[4, 2, 0, 4])
    result = compare_fidelity(ref, nf4)
    assert result["jaccard_actives"] == pytest.approx(2 / 4)
    assert result["recouvrement_activations"] == pytest.approx(6 / 10)
    assert result["ecart_fvu"] == pytest.approx(0.02)
    assert judge_fidelity(result, {"2B": 0.28})["admis"]
    assert not judge_fidelity(result, {"2B": 0.28, "27B": 0.36})["admis"]


def test_fidelity_comparison_refuses_another_sae(tmp_path):
    ref = _write_fidelity(tmp_path, quantization=None, fvu=0.35, counts=[1, 1])
    nf4 = _write_fidelity(tmp_path, quantization="nf4", fvu=0.35, counts=[1, 1], k=100)
    with pytest.raises(ValueError, match="'k'"):
        compare_fidelity(ref, nf4)
    with pytest.raises(ValueError, match="bf16 puis nf4"):
        compare_fidelity(nf4, ref)


@pytest.mark.parametrize("script", ["extract_jlens_fidelity", "extract_sae_fidelity"])
def test_producers_use_the_shared_guard_with_the_requested_precision(script):
    source = (Path(__file__).resolve().parent.parent / "scripts" / f"{script}.py").read_text(
        encoding="utf-8")
    call = source.split("check_readout_quantization(\n" if "jlens" in script
                        else "check_readout_quantization(getattr", 1)[1]
    assert "args.quant" in call[:160]


def test_shard_plan_strips_the_language_prefix_and_ignores_vision():
    published = {
        "model.language_model.layers.0.mlp.weight": "a",
        "model.language_model.norm.weight": "b",
        "model.visual.patch.weight": "a",
        "lm_head.weight": "b",
    }
    known = {"model.layers.0.mlp.weight", "model.norm.weight", "lm_head.weight"}
    plan = tensors_by_shard(published, known)
    assert plan == {
        "a": [("model.language_model.layers.0.mlp.weight", "model.layers.0.mlp.weight")],
        "b": [("model.language_model.norm.weight", "model.norm.weight"),
              ("lm_head.weight", "lm_head.weight")],
    }


def test_shard_plan_refuses_a_missing_weight():
    with pytest.raises(RuntimeError, match="model.norm.weight"):
        tensors_by_shard({"lm_head.weight": "a"}, {"lm_head.weight", "model.norm.weight"})
