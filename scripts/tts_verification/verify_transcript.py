#!/usr/bin/env python3
"""Stage 1: Transcription conformity verification via Whisper API.

Compares TTS-generated audio against original text using:
- Word Error Rate (WER)
- Character Error Rate (CER) via Levenshtein distance
- Semantic flagging for segments above threshold

Batch mode reports two WER aggregates, because they answer different questions
(#17586): ``avg_wer`` is the mean of the per-segment WERs (a three-word segment
weighs as much as a sixty-word one), ``corpus_wer`` is the sum of the word edits
divided by the sum of the reference words (every word weighs the same).

Usage:
    python verify_transcript.py --audio-dir outputs/tts_v4 \
        --metadata outputs/annotated_v4.json \
        --threshold 0.15
    python verify_transcript.py --single outputs/tts_v4/seg_0012_narrateur.mp3 \
        --text "Le devoir commençait..."
    # Whole-text mode, offline (no Whisper call): a full reference text against a
    # stored transcription, e.g. the ``transcription`` field of a run's mesures.json.
    python verify_transcript.py --reference-file texte-lu.txt \
        --hypothesis-file mesures.json --hypothesis-field transcription
"""

import argparse
import json
import os
import re
import sys
import time
from pathlib import Path
from difflib import SequenceMatcher

WHISPER_URL = os.getenv("WHISPER_API_URL", "http://localhost:8190")
WHISPER_KEY = os.getenv("WHISPER_API_KEY", "")


def _normalize_text(text: str) -> str:
    """Normalize text for comparison: lowercase, strip punctuation, collapse whitespace.

    Em-dashes / long dashes are treated as WORD SEPARATORS, not kept as part of a
    token. Keeping ``-`` in the allowed-character set (the previous behavior) fused
    ``Défaite--les Citoyens`` into the single token ``défaite--les`` while Whisper
    transcribes the same span as ``défaite les`` -> every dash-joined span was
    counted as a substitution, inflating the WER on French dialog text and producing
    false failures (observed firsthand on audiobook #1028: raw WER 17.24% on a
    segment whose semantic word match was 32/32 identical).
    """
    text = text.lower().strip()
    # Turn dash runs (em-dash, en-dash, double hyphen, isolated hyphen between letters)
    # into spaces BEFORE stripping punctuation, so they split tokens instead of fusing.
    text = re.sub(r"[—–‒―]|--+", " ", text)
    text = re.sub(r"[^\w\sàâéèêëïîôùûüÿçœæ]", " ", text)
    text = re.sub(r"\s+", " ", text)
    return text.strip()


def _levenshtein_distance(s1: str, s2: str) -> int:
    """Compute Levenshtein edit distance between two strings."""
    if len(s1) < len(s2):
        return _levenshtein_distance(s2, s1)
    if len(s2) == 0:
        return len(s1)
    prev_row = range(len(s2) + 1)
    for i, c1 in enumerate(s1):
        curr_row = [i + 1]
        for j, c2 in enumerate(s2):
            insertions = prev_row[j + 1] + 1
            deletions = curr_row[j] + 1
            substitutions = prev_row[j] + (c1 != c2)
            curr_row.append(min(insertions, deletions, substitutions))
        prev_row = curr_row
    return prev_row[-1]


def word_edit_counts(reference: str, hypothesis: str) -> tuple[int, int]:
    """Return ``(edits, n_ref)``: word edit distance S + D + I, and reference word count.

    Both texts go through ``_normalize_text`` first. The pair is what a corpus-level
    WER sums over segments (#17586: on the same ASR output, the mean of per-segment
    WERs read 0.1549 where the WER of the whole chapter read 0.1077). The dynamic
    programme keeps two rows only, so a whole chapter (a few thousand words on each
    side) fits in memory.
    """
    ref_words = _normalize_text(reference).split()
    hyp_words = _normalize_text(hypothesis).split()
    n, m = len(ref_words), len(hyp_words)
    if n == 0:
        return m, 0

    prev = list(range(m + 1))
    for i in range(1, n + 1):
        curr = [i] + [0] * m
        ref_word = ref_words[i - 1]
        for j in range(1, m + 1):
            if ref_word == hyp_words[j - 1]:
                curr[j] = prev[j - 1]
            else:
                curr[j] = 1 + min(prev[j], curr[j - 1], prev[j - 1])
        prev = curr
    return prev[m], n


def _wer_from_counts(edits: int, n_ref: int) -> float:
    """WER from edit counts; an empty reference gives 0.0 if nothing was heard, else 1.0."""
    if n_ref == 0:
        return 0.0 if edits == 0 else 1.0
    return edits / n_ref


def compute_wer(reference: str, hypothesis: str) -> float:
    """Compute Word Error Rate: (S + D + I) / N."""
    return _wer_from_counts(*word_edit_counts(reference, hypothesis))


def compute_cer(reference: str, hypothesis: str) -> float:
    """Compute Character Error Rate."""
    ref_norm = _normalize_text(reference)
    hyp_norm = _normalize_text(hypothesis)
    if not ref_norm:
        return 0.0 if not hyp_norm else 1.0
    return _levenshtein_distance(ref_norm, hyp_norm) / len(ref_norm)


def compute_similarity(reference: str, hypothesis: str) -> float:
    """Compute SequenceMatcher ratio (0-1, higher = more similar)."""
    return SequenceMatcher(None, _normalize_text(reference), _normalize_text(hypothesis)).ratio()


def transcribe_audio(audio_path: str) -> dict:
    """Transcribe audio file via Whisper API."""
    import urllib.request
    import urllib.error

    url = f"{WHISPER_URL}/v1/audio/transcriptions"
    boundary = "----WebKitFormBoundary7MA4YWxkTrZu0gW"

    with open(audio_path, "rb") as f:
        audio_data = f.read()

    filename = Path(audio_path).name
    body = (
        f"--{boundary}\r\n"
        f'Content-Disposition: form-data; name="file"; filename="{filename}"\r\n'
        f"Content-Type: audio/mpeg\r\n\r\n".encode()
        + audio_data
        + f"\r\n--{boundary}\r\n".encode()
        + b'Content-Disposition: form-data; name="model"\r\n\r\nwhisper-1\r\n'
        + f"--{boundary}\r\n".encode()
        + b'Content-Disposition: form-data; name="language"\r\n\r\nfr\r\n'
        + f"--{boundary}\r\n".encode()
        + b'Content-Disposition: form-data; name="response_format"\r\n\r\nverbose_json\r\n'
        + f"--{boundary}--\r\n".encode()
    )

    req = urllib.request.Request(
        url,
        data=body,
        headers={
            "Content-Type": f"multipart/form-data; boundary={boundary}",
            "Authorization": f"Bearer {WHISPER_KEY}",
        },
        method="POST",
    )

    try:
        with urllib.request.urlopen(req, timeout=120) as resp:
            return json.loads(resp.read().decode())
    except urllib.error.HTTPError as e:
        error_body = e.read().decode() if e.fp else ""
        return {"error": f"HTTP {e.code}: {error_body[:200]}"}
    except Exception as e:
        return {"error": str(e)[:200]}


def verify_single(audio_path: str, reference_text: str) -> dict:
    """Verify a single audio file against reference text."""
    result = transcribe_audio(audio_path)

    if "error" in result:
        return {
            "audio_path": audio_path,
            "transcription": "",
            "error": result["error"],
            "wer": 1.0,
            "cer": 1.0,
            "similarity": 0.0,
            "duration_s": 0.0,
            "conform": False,
        }

    transcript = result.get("text", "")
    duration = result.get("duration", 0.0)

    edits, n_ref = word_edit_counts(reference_text, transcript)
    wer = _wer_from_counts(edits, n_ref)
    cer = compute_cer(reference_text, transcript)
    sim = compute_similarity(reference_text, transcript)

    return {
        "audio_path": audio_path,
        "transcription": transcript[:500],
        "reference": reference_text[:500],
        "word_edits": edits,
        "ref_words": n_ref,
        "wer": round(wer, 4),
        "cer": round(cer, 4),
        "similarity": round(sim, 4),
        "duration_s": round(duration, 2),
        "conform": None,
    }


def verify_batch(
    audio_dir: str,
    metadata_path: str,
    threshold: float = 0.15,
    max_segments: int = 0,
    output_path: str | None = None,
) -> dict:
    """Verify batch of TTS segments against annotated metadata.

    Returns summary with per-segment results and aggregate stats. ``avg_wer`` and
    ``avg_cer`` are means over the verified segments; ``corpus_wer`` is the sum of the
    word edits over the sum of the reference words of the same segments. Segments
    whose transcription failed (``errors``) enter none of the aggregates.
    """
    with open(metadata_path, encoding="utf-8") as f:
        metadata = json.load(f)

    segments = metadata.get("segments", [])
    if max_segments > 0:
        segments = segments[:max_segments]

    results = []
    passed = 0
    failed = 0
    errors = 0
    total_wer = 0.0
    total_cer = 0.0
    total_edits = 0
    total_ref_words = 0

    for i, seg in enumerate(segments):
        seg_idx = seg.get("seg_index", i)
        speaker = seg.get("speaker", "unknown")
        reference = seg.get("text", "")

        if not reference:
            continue

        audio_name = f"seg_{seg_idx:04d}_{speaker}.mp3"
        audio_path = os.path.join(audio_dir, audio_name)

        if not os.path.exists(audio_path):
            results.append({
                "seg_index": seg_idx,
                "speaker": speaker,
                "audio_path": audio_name,
                "error": "audio file not found",
                "wer": 1.0,
                "conform": False,
            })
            errors += 1
            continue

        print(f"  [{i+1}/{len(segments)}] {audio_name}...", end=" ", flush=True)
        t0 = time.time()
        r = verify_single(audio_path, reference)
        elapsed = time.time() - t0

        r["seg_index"] = seg_idx
        r["speaker"] = speaker
        r["conform"] = r["wer"] <= threshold
        results.append(r)

        status = "OK" if r["conform"] else "FLAG"
        if "error" in r and r.get("wer", 1.0) == 1.0 and not r.get("transcription"):
            status = "ERR"
            errors += 1
        else:
            if r["conform"]:
                passed += 1
            else:
                failed += 1
            # Only verified segments feed the aggregates: their count is the divisor.
            total_wer += r.get("wer", 0.0)
            total_cer += r.get("cer", 0.0)
            total_edits += r.get("word_edits", 0)
            total_ref_words += r.get("ref_words", 0)

        print(f"WER={r.get('wer', 0):.2%} CER={r.get('cer', 0):.2%} [{status}] ({elapsed:.1f}s)")

    n_verified = passed + failed
    summary = {
        "total_segments": len(segments),
        "verified": n_verified,
        "passed": passed,
        "failed": failed,
        "errors": errors,
        "threshold": threshold,
        "avg_wer": round(total_wer / n_verified, 4) if n_verified > 0 else 0.0,
        "avg_cer": round(total_cer / n_verified, 4) if n_verified > 0 else 0.0,
        "corpus_wer": round(total_edits / total_ref_words, 4) if total_ref_words > 0 else 0.0,
        "ref_words": total_ref_words,
        "pass_rate": round(passed / n_verified * 100, 1) if n_verified > 0 else 0.0,
        "results": results,
    }

    if output_path:
        with open(output_path, "w", encoding="utf-8") as f:
            json.dump(summary, f, indent=2, ensure_ascii=False)
        print(f"\nResults saved to {output_path}")

    return summary


def verify_text_files(
    reference_path: str,
    hypothesis_path: str,
    hypothesis_field: str | None = None,
) -> dict:
    """Whole-text WER of a reference file against a stored transcription, offline.

    ``hypothesis_field`` reads the hypothesis from that key of a JSON file (for
    instance the ``transcription`` field of a run's ``mesures.json``) instead of
    taking the file as plain text. No Whisper call is made. CER is not computed
    here: character-level Levenshtein is quadratic, and a whole chapter runs to
    tens of thousands of characters.
    """
    reference = Path(reference_path).read_text(encoding="utf-8")
    if hypothesis_field:
        with open(hypothesis_path, encoding="utf-8") as f:
            payload = json.load(f)
        if not isinstance(payload, dict) or hypothesis_field not in payload:
            raise KeyError(f"field {hypothesis_field!r} not found in {hypothesis_path}")
        hypothesis = payload[hypothesis_field]
        if not isinstance(hypothesis, str):
            raise TypeError(f"field {hypothesis_field!r} of {hypothesis_path} is not a string")
    else:
        hypothesis = Path(hypothesis_path).read_text(encoding="utf-8")

    edits, n_ref = word_edit_counts(reference, hypothesis)
    return {
        "reference_file": str(reference_path),
        "hypothesis_file": str(hypothesis_path),
        "hypothesis_field": hypothesis_field,
        "ref_words": n_ref,
        "hyp_words": len(_normalize_text(hypothesis).split()),
        "word_edits": edits,
        "wer": round(_wer_from_counts(edits, n_ref), 4),
    }


def print_report(summary: dict):
    """Print human-readable verification report."""
    print(f"\n{'=' * 60}")
    print(f"TRANSCRIPT CONFORMITY REPORT")
    print(f"{'=' * 60}")
    print(f"Segments verified: {summary['verified']}/{summary['total_segments']}")
    print(f"Threshold: WER <= {summary['threshold']:.0%}")
    print(f"Pass rate: {summary['pass_rate']:.1f}%")
    print(f"Avg WER: {summary['avg_wer']:.2%}")
    print(f"Avg CER: {summary['avg_cer']:.2%}")
    if "corpus_wer" in summary:
        print(
            f"Corpus WER (sum of edits / sum of reference words): {summary['corpus_wer']:.2%}"
            f" over {summary.get('ref_words', 0)} reference words"
        )
    print(f"Passed: {summary['passed']} | Failed: {summary['failed']} | Errors: {summary['errors']}")

    flagged = [r for r in summary["results"] if not r.get("conform", True)]
    if flagged:
        print(f"\n--- FLAGGED SEGMENTS ({len(flagged)}) ---")
        for r in sorted(flagged, key=lambda x: x.get("wer", 0), reverse=True)[:20]:
            print(
                f"  seg_{r.get('seg_index', '?'):04d}_{r.get('speaker', '?')}: "
                f"WER={r.get('wer', 0):.2%} CER={r.get('cer', 0):.2%} "
                f"{'[' + r.get('error', '') + ']' if r.get('error') else ''}"
            )
            if r.get("transcription"):
                print(f"    transcript: {r['transcription'][:80]}")
                print(f"    reference:  {r.get('reference', '')[:80]}")


def main():
    parser = argparse.ArgumentParser(description="Stage 1: Transcript conformity verification")
    parser.add_argument("--audio-dir", help="Directory with TTS audio files (batch mode)")
    parser.add_argument("--metadata", help="Annotated segments JSON (for batch mode)")
    parser.add_argument("--single", help="Single audio file to verify")
    parser.add_argument("--text", help="Reference text (for --single mode)")
    parser.add_argument("--threshold", type=float, default=0.15, help="WER threshold (default: 0.15)")
    parser.add_argument("--max-segments", type=int, default=0, help="Max segments to verify (0=all)")
    parser.add_argument("--output", help="Save results JSON to this path")
    parser.add_argument("--whisper-url", default="", help="Override Whisper API URL")
    parser.add_argument("--whisper-key", default="", help="Override Whisper API key")
    parser.add_argument(
        "--reference-file",
        help="Whole-text mode (offline, no Whisper call): full reference text file",
    )
    parser.add_argument(
        "--hypothesis-file",
        help="Whole-text mode: stored transcription (plain text, or JSON with --hypothesis-field)",
    )
    parser.add_argument(
        "--hypothesis-field",
        help="Whole-text mode: read the hypothesis from this key of a JSON file",
    )
    args = parser.parse_args()

    if args.reference_file or args.hypothesis_file:
        if not (args.reference_file and args.hypothesis_file):
            parser.error("--reference-file and --hypothesis-file go together")
        result = verify_text_files(args.reference_file, args.hypothesis_file, args.hypothesis_field)
        print(json.dumps(result, indent=2, ensure_ascii=False))
        return

    if args.whisper_url:
        global WHISPER_URL
        WHISPER_URL = args.whisper_url
    if args.whisper_key:
        global WHISPER_KEY
        WHISPER_KEY = args.whisper_key

    if not WHISPER_KEY:
        print("Error: WHISPER_API_KEY env var or --whisper-key required")
        sys.exit(1)

    if args.single:
        if not args.text:
            print("Error: --text required with --single")
            sys.exit(1)
        result = verify_single(args.single, args.text)
        print(json.dumps(result, indent=2, ensure_ascii=False))
        return

    if not args.metadata:
        print("Error: --metadata required for batch mode (or use --single)")
        sys.exit(1)
    if not args.audio_dir:
        parser.error("--audio-dir is required in batch mode")

    summary = verify_batch(
        audio_dir=args.audio_dir,
        metadata_path=args.metadata,
        threshold=args.threshold,
        max_segments=args.max_segments,
        output_path=args.output,
    )
    print_report(summary)


if __name__ == "__main__":
    main()
