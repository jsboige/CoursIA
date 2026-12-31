"""Mesure le recouvrement entrée/top-k et son effet sur les dyades de segments.

Les scores masqués sont mis à zéro : les rangs absents de la trace ne peuvent
pas les remplacer. Ce calcul ne constitue donc pas une nouvelle extraction.
"""
from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path

import numpy as np


def dyads(ids: np.ndarray, vals: np.ndarray, dim: int, segment: int = 16) -> np.ndarray:
    """Dissimilarités (1-cosinus)/2 des segments contigus de la fenêtre."""
    if ids.shape != vals.shape or ids.ndim != 2 or not len(ids):
        raise ValueError("top-k vide ou dimensions incompatibles")
    if dim <= 0 or segment <= 0 or np.any(ids < 0) or np.any(ids >= dim):
        raise ValueError("dimension, segment ou identifiant invalide")
    if not np.isfinite(vals).all():
        raise ValueError("scores non finis")
    matrix = np.zeros(((len(ids) + segment - 1) // segment, dim), np.float32)
    for i, (row_ids, row_vals) in enumerate(zip(ids, vals)):
        np.add.at(matrix[i // segment], row_ids, row_vals.astype(np.float16).astype(np.float32))
    norm = np.linalg.norm(matrix, axis=1, keepdims=True)
    if np.any(norm <= 1e-12):
        raise ValueError("segment nul : dissimilarité cosinus indéfinie")
    matrix /= norm
    distances = (1 - matrix @ matrix.T) / 2
    return distances[np.triu_indices(len(matrix), 1)]


def analyze(path: Path, tokenizer, first: int = 16) -> dict:
    """Compare les scores intacts et masqués avec les ID du prompt entier."""
    if first < 0:
        raise ValueError("première position négative")
    pooled_before, pooled_after, prompts = [], [], []
    with np.load(path, allow_pickle=False) as data:
        meta = json.loads(str(data['__meta__']))
        if meta.get('model') != tokenizer.name_or_path:
            raise ValueError("le tokenizer ne correspond pas au modèle de la trace")
        if meta.get('first_position', 0) != 0:
            raise ValueError("cette analyse exige une trace historique à partir de zéro")
        for key in sorted(k for k in data.files if k.endswith('__tokens')):
            tokens = data[key].tolist()
            input_ids = tokenizer.convert_tokens_to_ids(tokens)
            if any(x is None or x == tokenizer.unk_token_id for x in input_ids):
                raise ValueError(f"token inconnu : {key}")
            if tokenizer.convert_ids_to_tokens(input_ids) != tokens:
                raise ValueError(f"conversion non réversible : {key}")
            prefix = key[:-len('__tokens')]
            ids, vals = data[prefix + '__topk_ids'], data[prefix + '__topk_vals']
            if len(tokens) != len(ids) or len(tokens) <= first:
                raise ValueError(f"positions incompatibles : {key}")
            ids, vals = ids[first:], vals[first:]
            mask = np.isin(ids, input_ids)
            before = dyads(ids, vals, int(meta['d_sae']))
            after = dyads(ids, np.where(mask, 0, vals), int(meta['d_sae']))
            if not before.size:
                raise ValueError(f"moins de deux segments : {key}")
            pooled_before.extend(before.tolist())
            pooled_after.extend(after.tolist())
            prompts.append({'prompt': prefix, 'positions': len(ids), 'entries': ids.size,
                            'input_hits': int(mask.sum()),
                            'same_position_hits': int((ids == np.asarray(input_ids[first:])[:, None]).sum()),
                            'dyads': len(before), 'before': float(before.mean()),
                            'masked': float(after.mean())})
    if not prompts:
        raise ValueError("aucun prompt dans la trace")
    return {'trace': path.name, 'sha256': hashlib.sha256(path.read_bytes()).hexdigest(),
            'model': meta['model'], 'variant': meta.get('variant'),
            'lens_sha256': meta.get('lens_sha256'),
            'tokenizer_provenance': ('nom et conversions vérifiés ; identité historique du vocabulaire '
                                     'non attestée par la trace'),
            'first_position': first, 'segment_length': 16,
            'source_first_position': meta.get('first_position', 'absente : supposée zéro'),
            'mask': ('tokens du prompt entier, y compris futurs : mesure non causale ; '
                     'scores absents non remplacés'),
            'precision': 'scores arrondis en float16 ; distances calculées en float32',
            'positions': sum(p['positions'] for p in prompts),
            'entries': sum(p['entries'] for p in prompts),
            'input_hits': sum(p['input_hits'] for p in prompts),
            'same_position_hits': sum(p['same_position_hits'] for p in prompts),
            'dyads': len(pooled_before), 'pooled_before': float(np.mean(pooled_before)),
            'pooled_masked': float(np.mean(pooled_after)),
            'prompt_mean_before': float(np.mean([p['before'] for p in prompts])),
            'prompt_mean_masked': float(np.mean([p['masked'] for p in prompts])),
            'prompts': prompts}


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('trace', type=Path)
    parser.add_argument('--first-position', type=int, default=16)
    args = parser.parse_args()
    from transformers import AutoTokenizer
    with np.load(args.trace, allow_pickle=False) as data:
        model = json.loads(str(data['__meta__']))['model']
    tokenizer = AutoTokenizer.from_pretrained(model, local_files_only=True, trust_remote_code=False)
    print(json.dumps(analyze(args.trace, tokenizer, args.first_position), ensure_ascii=False, indent=2))


if __name__ == '__main__':
    main()
