"""Tests de la mesure de recouvrement J-Lens et des dyades."""
import importlib.util
import json
from pathlib import Path

import numpy as np
import pytest

SCRIPT = Path(__file__).resolve().parents[1] / 'scripts' / 'analyze_jlens_input_overlap.py'
spec = importlib.util.spec_from_file_location('jlens_input_overlap', SCRIPT)
module = importlib.util.module_from_spec(spec)
spec.loader.exec_module(module)


class Tokenizer:
    name_or_path = 'fixture/model'
    unk_token_id = 99

    def convert_tokens_to_ids(self, tokens):
        return [{'a': 1, 'b': 2}.get(x, 99) for x in tokens]

    def convert_ids_to_tokens(self, ids):
        return [{1: 'a', 2: 'b'}.get(x, '?') for x in ids]


def trace(path, tokens=None, first=0):
    tokens = tokens or ['a', 'b', 'a', 'b']
    np.savez(path, __meta__=json.dumps({'model': 'fixture/model', 'd_sae': 5,
                                        'first_position': first}),
             test__0__tokens=np.array(tokens),
             test__0__topk_ids=np.array([[1, 3], [2, 4], [1, 4], [2, 3]]),
             test__0__topk_vals=np.ones((4, 2), dtype=np.float32))


def test_dyads_known_and_masked():
    ids = np.array([[0], [1]])
    vals = np.ones((2, 1))
    np.testing.assert_allclose(module.dyads(ids, vals, 2, segment=1), [.5])
    with pytest.raises(ValueError, match='segment nul'):
        module.dyads(ids, vals * 0, 2, segment=1)


def test_analyze_counts_and_mask(tmp_path):
    path = tmp_path / 'trace.npz'
    # Deux segments après la coupe, avec une taille de segment contrôlée.
    tokens = ['a', 'b'] * 17
    ids = np.tile([[1, 3], [2, 4]], (17, 1))
    np.savez(path, __meta__=json.dumps({'model': 'fixture/model', 'd_sae': 5}),
             test__0__tokens=np.array(tokens), test__0__topk_ids=ids,
             test__0__topk_vals=np.ones_like(ids, dtype=np.float32))
    result = module.analyze(path, Tokenizer())
    assert (result['positions'], result['entries'], result['input_hits'],
            result['same_position_hits'], result['dyads']) == (18, 36, 18, 18, 1)
    assert len(result['sha256']) == 64
    assert result['pooled_before'] == pytest.approx(0)
    assert result['pooled_masked'] == pytest.approx(0, abs=1e-7)
    assert 'non causale' in result['mask']
    assert 'non attestée' in result['tokenizer_provenance']


def test_mask_changes_distance_and_includes_future_tokens(tmp_path):
    path = tmp_path / 'trace.npz'
    tokens = ['a'] * 31 + ['b']
    ids = np.array([[2, 3]] * 16 + [[1, 3]] * 16)
    np.savez(path, __meta__=json.dumps({'model': 'fixture/model', 'd_sae': 5,
                                        'variant': 'control'}),
             test__0__tokens=np.array(tokens), test__0__topk_ids=ids,
             test__0__topk_vals=np.ones_like(ids, dtype=np.float32))
    result = module.analyze(path, Tokenizer(), first=0)
    assert result['variant'] == 'control'
    assert result['input_hits'] == 32
    assert result['pooled_before'] == pytest.approx(0.25)
    assert result['pooled_masked'] == pytest.approx(0, abs=1e-7)


def test_masked_zero_segment_is_rejected(tmp_path):
    path = tmp_path / 'trace.npz'
    ids = np.array([[1]] * 16 + [[3]] * 16)
    np.savez(path, __meta__=json.dumps({'model': 'fixture/model', 'd_sae': 5}),
             test__0__tokens=np.array(['a'] * 32), test__0__topk_ids=ids,
             test__0__topk_vals=np.ones_like(ids, dtype=np.float32))
    with pytest.raises(ValueError, match='segment nul'):
        module.analyze(path, Tokenizer(), first=0)


def test_invalid_provenance_and_unknown_token(tmp_path):
    path = tmp_path / 'trace.npz'
    trace(path, first=16)
    with pytest.raises(ValueError, match='historique'):
        module.analyze(path, Tokenizer(), first=0)
    trace(path, tokens=['a', 'b', 'a', 'unknown'])
    with pytest.raises(ValueError, match='inconnu'):
        module.analyze(path, Tokenizer(), first=0)


def test_rejects_bad_arrays():
    with pytest.raises(ValueError, match='non finis'):
        module.dyads(np.array([[0]]), np.array([[np.inf]]), 2)
    with pytest.raises(ValueError, match='identifiant'):
        module.dyads(np.array([[2]]), np.array([[1.]]), 2)
