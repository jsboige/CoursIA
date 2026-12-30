"""Tests sans GPU de ``extract_jlens_size_axis`` : permutations, dyades, correction du contrôle."""

from __future__ import annotations

import json
import sys
from pathlib import Path

import numpy as np
import pytest

torch = pytest.importorskip("torch")

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))

import extract_jlens_size_axis as axis  # noqa: E402


@pytest.mark.parametrize("dose", [0.05, 0.4, 1.0])
def test_permutation_is_a_bijection_and_inverse_undoes_it(dose):
    perm = axis.permutation(500, seed=43, dose=dose)
    assert torch.equal(perm.sort().values, torch.arange(500))
    assert torch.equal(perm[axis.inverse_permutation(perm)], torch.arange(500))


def test_full_dose_is_the_historical_draw():
    generator = torch.Generator(device="cpu").manual_seed(42)
    assert torch.equal(axis.permutation(300, 42), torch.randperm(300, generator=generator))


def test_partial_dose_moves_exactly_the_requested_share():
    perm = axis.permutation(1000, seed=42, dose=0.15)
    assert int((perm != torch.arange(1000)).sum()) == 150


def test_segment_matrix_matches_the_notebook_loop():
    generator = torch.Generator().manual_seed(1)
    ids = torch.randint(0, 40, (37, 5), generator=generator)
    vals = torch.rand(37, 5, generator=generator)
    got = axis.segment_matrix(ids, vals, 40).numpy()
    expected = np.zeros((3, 40), dtype=np.float32)
    rounded = vals.numpy().astype(np.float16).astype(np.float32)
    for token in range(37):
        for rank in range(5):
            expected[token // axis.SEG_LEN, int(ids[token, rank])] += rounded[token, rank]
    expected /= np.linalg.norm(expected, axis=1, keepdims=True)
    np.testing.assert_allclose(got, expected, atol=1e-6)


def test_dyads_and_shift_on_known_vectors():
    vectors = torch.tensor([[1.0, 0.0], [0.0, 1.0], [-1.0, 0.0]])
    np.testing.assert_allclose(axis.dyads(vectors), [0.5, 1.0, 0.5])
    np.testing.assert_allclose(axis.shift(vectors, vectors), 0.0, atol=1e-7)
    np.testing.assert_allclose(axis.shift(vectors, vectors.flip(0)), [2.0, 0.0, 2.0])


def test_permuting_ids_keeps_dyads_but_destroys_the_shift():
    """Le défaut corrigé : S_b ignore les identifiants, le décalage ne lit qu'eux."""
    generator = torch.Generator().manual_seed(2)
    ids = torch.randint(0, 5000, (64, 20), generator=generator)
    vals = torch.rand(64, 20, generator=generator) + 0.5
    perm = axis.permutation(5000, 42)
    plain = axis.segment_matrix(ids, vals, 5000)
    renamed = axis.segment_matrix(axis.inverse_permutation(perm)[ids], vals, 5000)
    np.testing.assert_allclose(axis.dyads(plain), axis.dyads(renamed), atol=1e-3)
    assert axis.shift(plain, renamed).min() > 0.9


def _write_control(path: Path, ids: np.ndarray, variant: str = "control") -> None:
    meta = {"variant": variant, "d_sae": 400, "seed": 42}
    np.savez_compressed(
        path,
        **{
            "__meta__": np.array(json.dumps(meta)),
            "math__0__topk_ids": ids.astype(np.int32),
            "math__0__topk_vals": np.ones(ids.shape, dtype=np.float16),
        },
    )


def test_remap_recovers_the_identifiers_of_the_original_head(tmp_path):
    true_ids = np.random.default_rng(3).integers(0, 400, (12, 6))
    inverse = axis.inverse_permutation(axis.permutation(400, 42)).numpy()
    source, target = tmp_path / "tied.npz", tmp_path / "fixed.npz"
    _write_control(source, inverse[true_ids])
    meta = axis.remap_tied_control(source, target)
    with np.load(target) as data:
        np.testing.assert_array_equal(data["math__0__topk_ids"], true_ids)
        assert data["math__0__topk_vals"].dtype == np.float16
        assert json.loads(str(data["__meta__"]))["remapped_from"] == "tied.npz"
    assert meta["variant"] == "control"


def test_remap_refuses_a_trained_trace(tmp_path):
    source = tmp_path / "trained.npz"
    _write_control(source, np.zeros((2, 2)), variant="trained")
    with pytest.raises(ValueError, match="contrôle"):
        axis.remap_tied_control(source, tmp_path / "out.npz")


def test_variant_plan_lists_full_controls_before_doses():
    plan = axis.variant_plan((42, 43), (0.05, 0.4), (42,))
    assert plan == [
        ("control_s42", 42, 1.0),
        ("control_s43", 43, 1.0),
        ("dose05_s42", 42, 0.05),
        ("dose40_s42", 42, 0.4),
    ]


def test_replication_texts_are_new_and_balanced():
    from extract_sae_traces import PROMPT_SETS

    assert set(axis.REPLICATION_SETS) == set(PROMPT_SETS)
    for concept, texts in axis.REPLICATION_SETS.items():
        assert len(texts) == len(PROMPT_SETS[concept]) == 4
        assert not set(texts) & set(PROMPT_SETS[concept])
