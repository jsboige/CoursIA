"""Tests for the pre-registered ICT-35h language-model measurement."""
from __future__ import annotations

import math
import os
import sys
from types import SimpleNamespace

import pytest

torch = pytest.importorskip("torch")

sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))

from ict import humor_subjective_compression as HSC  # noqa: E402


class CharacterTokenizer:
    """Tiny deterministic fast-tokenizer stand-in for scoring tests."""

    is_fast = True

    def __call__(
        self,
        text,
        *,
        return_tensors=None,
        return_offsets_mapping=False,
        add_special_tokens=False,
        truncation=False,
    ):
        ids = [1] if add_special_tokens else []
        offsets = [(0, 0)] if add_special_tokens else []
        for index, character in enumerate(text):
            ids.append(ord(character) % 255 + 1)
            offsets.append((index, index + 1))
        if return_tensors:
            return {
                "input_ids": torch.tensor([ids], dtype=torch.long),
                "attention_mask": torch.ones((1, len(ids)), dtype=torch.long),
                "offset_mapping": torch.tensor([offsets], dtype=torch.long),
            }
        result = {"input_ids": ids}
        if return_offsets_mapping:
            result["offset_mapping"] = offsets
        return result


class UniformCausalModel(torch.nn.Module):
    """Return a uniform next-token distribution over a fixed vocabulary."""

    def __init__(self, vocabulary_size=256):
        super().__init__()
        self.anchor = torch.nn.Parameter(torch.zeros(1))
        self.config = SimpleNamespace(max_position_embeddings=10_000)
        self.vocabulary_size = vocabulary_size

    def forward(self, input_ids, attention_mask):
        batch, sequence = input_ids.shape
        logits = torch.zeros((batch, sequence, self.vocabulary_size), device=input_ids.device)
        return SimpleNamespace(logits=logits)


@pytest.fixture(scope="module")
def pairs_with_facts():
    return HSC.load_pairs_with_facts()


def test_annotations_match_the_complete_canonical_pair_set(pairs_with_facts):
    assert len(pairs_with_facts) == 30
    assert {pair["id"] for pair in pairs_with_facts} == set(HSC.FACTS_FR_BY_ID)
    assert all(pair["facts"].strip() for pair in pairs_with_facts)


def test_oct31_annotation_contains_both_pre_registered_readings():
    facts = HSC.FACTS_FR_BY_ID["joke-p02"].lower()
    assert "31 en base huit" in facts
    assert "25 en base dix" in facts
    assert "halloween" in facts and "noël" in facts


def test_continuation_checks_the_declared_setup():
    assert HSC.continuation("Setup : chute.", "Setup :") == "chute."
    with pytest.raises(ValueError, match="does not start"):
        HSC.continuation("Autre préfixe", "Setup :")
    with pytest.raises(ValueError, match="non-empty"):
        HSC.continuation("Setup :", "Setup :")


def test_context_format_has_a_fixed_target_boundary():
    assert HSC.format_context("question ? ") == "Setup: question ?\nFacts:"
    assert HSC.format_context("question ? ", "réponse.") == (
        "Setup: question ?\nContinuation: réponse.\nFacts:"
    )


def test_conditional_scorer_counts_only_target_tokens():
    tokenizer = CharacterTokenizer()
    model = UniformCausalModel(vocabulary_size=256)
    context = HSC.format_context("un contexte quelconque")
    target = "faits"
    score = HSC.score_conditional_nll_bits(model, tokenizer, context, target)
    assert score == pytest.approx(len(target) * math.log2(256), abs=1e-6)


def test_length_neighbor_permutation_is_bijective_and_has_no_fixed_points(pairs_with_facts):
    mapping = HSC.length_neighbor_permutation(pairs_with_facts, CharacterTokenizer())
    ids = {pair["id"] for pair in pairs_with_facts}
    assert set(mapping) == ids
    assert set(mapping.values()) == ids
    assert all(source != destination for source, destination in mapping.items())


def test_sign_flip_test_uses_the_sealed_mean_statistic_and_is_deterministic():
    values = [2.0 + index / 100.0 for index in range(30)]
    first = HSC.paired_sign_flip_test(values, draws=1_000, seed=42)
    second = HSC.paired_sign_flip_test(values, draws=1_000, seed=42)
    assert first == second
    assert first["observed_mean"] == pytest.approx(sum(values) / len(values))
    assert 0.0 < first["p_value"] <= 1.0


def test_bootstrap_median_interval_is_reproducible():
    values = list(range(30))
    first = HSC.bootstrap_median_ci(values, draws=500, seed=7)
    second = HSC.bootstrap_median_ci(values, draws=500, seed=7)
    assert first == second
    assert first["low_95"] <= first["median"] <= first["high_95"]


def test_holm_adjustment_preserves_order_and_controls_family_error():
    assert HSC.holm_adjust([0.01, 0.04]) == pytest.approx([0.02, 0.04])
    assert HSC.holm_adjust([0.04, 0.01]) == pytest.approx([0.04, 0.02])


def test_analysis_requires_positive_control_and_zero_identity_error():
    rows = [
        {
            "gain_bits": {"humour": 2.0 + index / 100.0, "unfun": 0.0, "ctrl_edit": 0.0},
            "base_nll_bits": 10.0,
            "nll_bits": {"humour": 8.0, "unfun": 9.0, "ctrl_edit": 9.0},
            "cross_pair_nll_bits": 9.5,
        }
        for index in range(30)
    ]
    supported = HSC.analyze_rows(
        rows, positive_control_gain_bits=1.0, identity_error_bits=0.0
    )
    assert supported["verdict"] == "SUPPORTED_FOR_THIS_OBSERVER"
    failed = HSC.analyze_rows(
        rows, positive_control_gain_bits=-1.0, identity_error_bits=0.0
    )
    assert failed["verdict"] == "INSTRUMENT_NON_INFORMATIF"
    failed_identity = HSC.analyze_rows(
        rows, positive_control_gain_bits=1.0, identity_error_bits=1e-9
    )
    assert failed_identity["verdict"] == "INSTRUMENT_NON_INFORMATIF"
