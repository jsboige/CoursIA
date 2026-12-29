#!/usr/bin/env python3
"""Stage 3b: per-chunk voice/tempo consistency gate (#17586).

Why this exists
---------------
The delivered chapter ``run-20261202-1820`` (Qwen3-TTS CustomVoice,
``serena``, 113 chunks of <= 220 chars, empty instruction, 120 ms gaps) was
refused by the association: the voice changes timbre from chunk to chunk
(« Les hommes avaient la barbe longue et sale... », chunk 1) and the tempo
drifts ( « puis, au milieu d'eux, quelques culottes rouges... », chunk 4).

The existing gate (``verify_prosody.py``) could not see it: its voice axis
(``spectral_envelope._voice``) runs a global KMeans over 2 s MFCC windows of
the *whole file* and reads the verdict off global silhouette / CH scores --
one divergent chunk out of 113 (~1 %) cannot move those, and there is no
tempo axis at all. It rendered ``voice: CONSISTENT``, ``n_voice_clusters: 1``.
This gate is therefore *per chunk*, against a single reference (chunk 0).

What it measures, per chunk
---------------------------
* voice distance: cosine distance of an ECAPA-TDNN speaker embedding
  (SpeechBrain ``spkrec-ecapa-voxceleb``) to the embedding of chunk 0.
* tempo: syllables per second, syllables counted as vowel nuclei in the
  *source* chunk text, divided by the chunk's spoken duration taken from
  word-level ASR timestamps (faster-whisper, ``word_timestamps=True``).

Chunk boundaries are not stored in the delivery metadata, so they are
reconstructed: the source text is re-split with the same sentence splitter
the renderer used, then the chunk token stream is aligned to the ASR word
stream with a global ``SequenceMatcher`` alignment (a greedy pointer drifts
on elisions such as ``d'une`` -> ``d`` + ``une``).

Thresholds (provisional, calibrated on the negative case, to re-validate on
a positive case before any extract is sent -- see ``#17586`` step 3)
--------------------------------------------------------------------
* ``voice_dist >= 0.20`` : flags 14/113 chunks of the refused chapter,
  including chunk 1 (0.259, 5th highest of 113; median 0.102, MAD 0.021).
* syllables/s outside ``[3.5, 5.5]`` : flags 15/113, including chunk 4
  (3.42, 10th slowest; chapter IQR 4.07-4.70).

Any flagged chunk -> ``REJECT``. A healthy single-reference render should
flag none; the step-3 extract is the positive control that must prove it.
A chunk with *no* measurement at all (both axes ``None``) -- or an empty
input -- renders ``INCOMPLETE``, never ``PASS-TO-EAR``: an unmeasured
chapter is not a consistent one. A single missing axis still abstains for
that axis only (the other axis is still judged); REJECT takes precedence
over INCOMPLETE.

CLI::

    python verify_chunk_consistency.py --wav CHAPTER.wav --text SOURCE.txt [--json OUT]

Heavy dependencies (faster-whisper, speechbrain, torch, soundfile) are
imported lazily inside the measurement functions, so the pure decision
logic (``evaluate``) and its tests run without them. The splitter below is
a mirror of ``prosody_lab/qwen_tts_client._split_sentences`` (same rules,
same defaults); the renderer, not this gate, remains the authority on
chunking.

Env: needs a Python with soundfile + torch + faster-whisper + speechbrain
for the CLI; only stdlib + difflib for ``evaluate``.
"""
from __future__ import annotations

import argparse
import difflib
import json
import re
import unicodedata
from pathlib import Path
from typing import Dict, List, Optional, Sequence

# --- Gate thresholds (provisional; see module docstring) ---------------------
VOICE_DIST_MAX = 0.20        # cosine distance to chunk 0 above this == voice drift
SYL_PER_S_MIN = 3.5          # below this == tempo too slow
SYL_PER_S_MAX = 5.5          # above this == tempo too fast
DEFAULT_MAX_CHARS = 220      # renderer p5 / render_chapter_voixB contract

_VOWEL_NUCLEUS = re.compile(r"[aeiouyàâäéèêëîïôöùûüæœ]+", re.IGNORECASE)


# --- Pure helpers ------------------------------------------------------------
def count_nuclei(text: str) -> int:
    """Syllable proxy: number of vowel-nucleus groups in the source text.

    Same heuristic for every chunk, so chunk-to-chunk comparison is fair
    even though the absolute count is approximate (``ai`` counts as one
    nucleus, ``e`` in ``-e`` as one).
    """
    return len(_VOWEL_NUCLEUS.findall(text))


def split_sentences(text: str, max_chars: int = DEFAULT_MAX_CHARS) -> List[str]:
    """Mirror of ``prosody_lab/qwen_tts_client._split_sentences``.

    Splits on ``. ! ? ;`` keeping the delimiter, then merges adjacent short
    sentences up to ``max_chars``. A single sentence longer than
    ``max_chars`` is kept whole. Punctuation-only fragments attach to the
    running chunk instead of becoming a chunk of their own.
    """
    parts = re.findall(r"[^.!?;]+[.!?;]*", text)
    chunks: List[str] = []
    cur = ""
    for raw in parts:
        p = raw.strip()
        if not p:
            continue
        if not re.search(r"[^\W_]", p):
            if cur:
                cur = f"{cur}{p}"
            continue
        if cur and len(cur) + 1 + len(p) > max_chars:
            chunks.append(cur)
            cur = p
        else:
            cur = f"{cur} {p}".strip() if cur else p
    if cur:
        chunks.append(cur)
    return chunks


def _norm_token(token: str) -> str:
    """Accent-folded, punctuation-stripped token used for alignment."""
    folded = unicodedata.normalize("NFKD", token.lower())
    folded = "".join(c for c in folded if not unicodedata.combining(c))
    return re.sub(r"[^a-z0-9']", "", folded).strip("'")


def align_chunks(chunks: Sequence[str], words: Sequence[Dict]) -> List[Dict]:
    """Bound chunk indices to ASR word timestamps.

    ``words`` is a list of ``{"word": str, "start": float, "end": float}``.
    Returns one dict per chunk with ``start_s``/``end_s``/``dur_s`` (``None``
    when a chunk has no aligned word). Global alignment only: a chunk's
    span is taken from its first and last mapped word.
    """
    src_tokens: List[str] = []
    owner: List[int] = []
    for ci, chunk in enumerate(chunks):
        for tok in re.findall(r"\S+", chunk):
            n = _norm_token(tok)
            if n:
                src_tokens.append(n)
                owner.append(ci)
    tr_tokens = [_norm_token(w["word"]) for w in words]
    matcher = difflib.SequenceMatcher(a=src_tokens, b=tr_tokens, autojunk=False)
    mapping: Dict[int, tuple] = {}
    for tag, i1, i2, j1, j2 in matcher.get_opcodes():
        if tag in ("equal", "replace"):
            for k in range(i2 - i1):
                if j1 + k < j2:
                    mapping[i1 + k] = (words[j1 + k]["start"], words[j1 + k]["end"])
    out: List[Dict] = []
    for ci, chunk in enumerate(chunks):
        idxs = [s for s, o in enumerate(owner) if o == ci]
        bounds = [mapping[i] for i in idxs if i in mapping]
        start = bounds[0][0] if bounds else None
        end = bounds[-1][1] if bounds else None
        out.append({
            "chunk": ci, "text": chunk, "n_words_src": len(idxs),
            "mapped": len(bounds), "start_s": start, "end_s": end,
            "dur_s": round(end - start, 3) if start is not None and end is not None else None,
        })
    return out


# --- Gate decision -----------------------------------------------------------
def evaluate(rows: Sequence[Dict], voice_max: float = VOICE_DIST_MAX,
             syl_min: float = SYL_PER_S_MIN, syl_max: float = SYL_PER_S_MAX) -> Dict:
    """Decide REJECT / INCOMPLETE / PASS-TO-EAR from per-chunk measurement rows.

    Each row needs ``chunk``, ``syl_per_s`` and ``voice_dist_to_0``; a
    missing value abstains for that axis (never silently pass the other
    axis). A row with *both* axes missing is unmeasured. ``REJECT`` iff at
    least one chunk is flagged on either axis; otherwise ``INCOMPLETE``
    iff any chunk is unmeasured (or there are no rows at all) -- an
    unmeasured chapter must never render ``PASS-TO-EAR``; otherwise
    ``PASS-TO-EAR``.
    """
    flagged: List[Dict] = []
    unmeasured: List[int] = []
    for row in rows:
        reasons: List[str] = []
        vd = row.get("voice_dist_to_0")
        if vd is not None and vd >= voice_max:
            reasons.append(f"VOICE-DRIFT dist={vd:.3f} >= {voice_max}")
        syl = row.get("syl_per_s")
        if syl is not None and (syl < syl_min or syl > syl_max):
            reasons.append(f"TEMPO syl/s={syl:.3f} outside [{syl_min}, {syl_max}]")
        if reasons:
            flagged.append({"chunk": row["chunk"], "reasons": reasons})
        elif vd is None and syl is None:
            unmeasured.append(row["chunk"])
    if flagged:
        verdict = "REJECT"
    elif unmeasured or not rows:
        verdict = "INCOMPLETE"
    else:
        verdict = "PASS-TO-EAR"
    return {
        "verdict": verdict,
        "n_chunks": len(rows),
        "n_flagged": len(flagged),
        "flagged": flagged,
        "n_unmeasured": len(unmeasured),
        "unmeasured": unmeasured,
        "thresholds": {"voice_dist_max": voice_max, "syl_per_s_min": syl_min,
                       "syl_per_s_max": syl_max},
    }


# --- Measurement (heavy deps, lazy imports) ----------------------------------
def transcribe_words(wav_path: Path, model_name: str = "large-v3-turbo") -> List[Dict]:
    """Word-level timestamps via faster-whisper (GPU if available)."""
    from faster_whisper import WhisperModel
    model = WhisperModel(model_name, device="cuda", compute_type="float16")
    segments, _info = model.transcribe(
        str(wav_path), language="fr", word_timestamps=True,
        condition_on_previous_text=False, vad_filter=True, beam_size=5,
    )
    words: List[Dict] = []
    for seg in segments:
        for w in seg.words or []:
            words.append({"word": w.word, "start": round(w.start, 3),
                          "end": round(w.end, 3)})
    return words


def measure_rows(wav_path: Path, text: str, max_chars: int = DEFAULT_MAX_CHARS,
                 model_name: str = "large-v3-turbo",
                 ecapa_source: str = "speechbrain/spkrec-ecapa-voxceleb") -> List[Dict]:
    """Full per-chunk measurement: boundaries, syllables/s, voice distance."""
    import numpy as np
    import soundfile as sf
    import torch
    from speechbrain.inference import EncoderClassifier

    chunks = split_sentences(text, max_chars=max_chars)
    words = transcribe_words(wav_path, model_name=model_name)
    aligned = align_chunks(chunks, words)
    y, sr = sf.read(str(wav_path))
    classifier = EncoderClassifier.from_hparams(source=ecapa_source)
    embeddings = []
    for a in aligned:
        if a["start_s"] is None or a["end_s"] is None:
            embeddings.append(None)
            continue
        lo = max(0, int((a["start_s"] + 0.1) * sr))
        hi = min(len(y), int((a["end_s"] - 0.1) * sr))
        emb = classifier.encode_batch(
            torch.from_numpy(np.ascontiguousarray(y[lo:hi].astype(np.float32)))
        ).cpu().numpy().reshape(-1)
        embeddings.append(emb)
    reference = embeddings[0] if embeddings else None
    rows: List[Dict] = []
    for a, emb in zip(aligned, embeddings):
        n_nuc = count_nuclei(a["text"])
        dist = None
        if emb is not None and reference is not None:
            e = emb / np.linalg.norm(emb)
            ref = reference / np.linalg.norm(reference)
            dist = round(float(1.0 - float(np.dot(ref, e))), 4)
        rows.append({
            "chunk": a["chunk"], "start_s": a["start_s"], "end_s": a["end_s"],
            "dur_s": a["dur_s"], "nuclei": n_nuc,
            "syl_per_s": round(n_nuc / a["dur_s"], 3) if a["dur_s"] else None,
            "voice_dist_to_0": dist,
        })
    return rows


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--wav", required=True, type=Path)
    parser.add_argument("--text", required=True, type=Path)
    parser.add_argument("--max-chars", type=int, default=DEFAULT_MAX_CHARS)
    parser.add_argument("--json", type=Path, default=None)
    args = parser.parse_args()
    text = args.text.read_text(encoding="utf-8").strip()
    rows = measure_rows(args.wav, text, max_chars=args.max_chars)
    report = {"wav": str(args.wav), "text": str(args.text), "rows": rows,
              **evaluate(rows)}
    print(json.dumps({k: report[k] for k in
                      ("verdict", "n_chunks", "n_flagged", "flagged",
                       "n_unmeasured", "unmeasured", "thresholds")},
                     ensure_ascii=False, indent=2))
    if args.json:
        args.json.write_text(json.dumps(report, ensure_ascii=False, indent=1),
                             encoding="utf-8")
    return 1 if report["verdict"] == "REJECT" else (2 if report["verdict"] == "INCOMPLETE" else 0)


if __name__ == "__main__":
    raise SystemExit(main())
