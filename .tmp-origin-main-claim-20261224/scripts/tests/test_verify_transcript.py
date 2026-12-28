"""Tests for scripts/tts_verification/verify_transcript.py — stage-1 WER/CER gate.

Locks the text normalization and the WER/CER math, which are pure logic (no audio,
no Whisper call) and therefore CI-testable. The network-facing function
``transcribe_audio`` is intentionally NOT exercised: it needs the local whisper-api
service, covered by the manual run on the #1028 review material.

Regression under test (hand-verified on audiobook #1028):
* Long dashes (``--``, ``—``, ``–``) and hyphen-joined compounds must split into
  separate tokens, not fuse. Previously ``-`` was kept in the allowed-character set,
  so ``Défaite--les Citoyens`` became one token ``défaite--les`` while Whisper
  transcribes ``défaite les`` -> the segment was counted as 17.24% WER despite a
  32/32 word match (false failure on French dialog text).
"""

import json
import random
import sys
from pathlib import Path

import pytest

# Same sibling convention as test_verify_prosody.py: insert the tool dir and import
# the module directly.
sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "tts_verification"))

import verify_transcript as vt  # noqa: E402
from verify_transcript import (  # noqa: E402
    _normalize_text,
    compute_cer,
    compute_wer,
    verify_batch,
    verify_text_files,
    word_edit_counts,
)


# --- _normalize_text: dash separation ----------------------------------------


def test_normalize_keeps_french_diacritics():
    assert _normalize_text("Héroïque garçon Noël") == "héroïque garçon noël"


def test_normalize_double_hyphen_splits_tokens():
    # The #1028 regression: "--" must separate, not fuse.
    assert _normalize_text("Défaite--les Citoyens") == "défaite les citoyens"


def test_normalize_em_dash_splits_tokens():
    assert _normalize_text("Mort»—passaient") == "mort passaient"


def test_normalize_en_dash_splits_tokens():
    assert _normalize_text("Mort – passaient") == "mort passaient"


def test_normalize_hyphen_compound_splits_tokens():
    # Whisper transcribes "francs-tireurs" as "francs tireurs"; the reference must
    # split the same way or the compound is counted as a substitution.
    assert _normalize_text("francs-tireurs") == "francs tireurs"


def test_normalize_strips_punctuation():
    assert _normalize_text("«Vengeurs!»...") == "vengeurs"


def test_normalize_collapses_whitespace():
    assert _normalize_text("a   b\t\nc") == "a b c"


# --- WER / CER math ----------------------------------------------------------


def test_wer_identical_is_zero():
    assert compute_wer("le chat dort", "le chat dort") == 0.0


def test_wer_real_substitution_is_nonzero():
    assert compute_wer("le chat dort", "le chien dort") > 0.0


def test_cer_identical_is_zero():
    assert compute_cer("le chat dort", "le chat dort") == 0.0


def test_wer_empty_reference_no_hypothesis_is_zero():
    assert compute_wer("", "") == 0.0


def test_wer_empty_reference_with_hypothesis_is_one():
    assert compute_wer("", "abc") == 1.0


def test_regression_audiobook_narrateur_dash_dialog_zero_wer():
    """#1028 narrateur segment: reference has long-dash dialog markup, Whisper drops
    the dashes. After the normalize fix this must be 0% WER, not ~17%."""
    reference = (
        "Des légions de francs-tireurs aux appellations héroïques: «les Vengeurs "
        "de la Défaite--les Citoyens de la Tombe--les Partageurs de la "
        "Mort»--passaient à leur tour, avec des airs de bandits."
    )
    hypothesis = (
        "des légions de francs-tireurs aux appellations héroïques les vengeurs de "
        "la défaite les citoyens de la tombe les partageurs de la mort passaient à "
        "leur tour avec des airs de bandits"
    )
    assert compute_wer(reference, hypothesis) == 0.0


# --- Corpus-level WER (#17586) -----------------------------------------------
#
# The mean of per-segment WERs weighs a one-word segment as much as a long one; the
# corpus WER (sum of edits / sum of reference words) weighs every word the same. On
# the #17586 run the two read 0.1549 and 0.1077 on the same ASR output. These tests
# pin the counts, the two aggregates, and the offline whole-text mode. None of them
# calls Whisper: ``transcribe_audio`` is monkeypatched where batch mode needs it.


def _reference_word_distance(ref: list[str], hyp: list[str]) -> int:
    """Full-matrix Levenshtein on word lists, kept here as an independent oracle."""
    d = [[0] * (len(hyp) + 1) for _ in range(len(ref) + 1)]
    for i in range(len(ref) + 1):
        d[i][0] = i
    for j in range(len(hyp) + 1):
        d[0][j] = j
    for i in range(1, len(ref) + 1):
        for j in range(1, len(hyp) + 1):
            cost = 0 if ref[i - 1] == hyp[j - 1] else 1
            d[i][j] = min(d[i - 1][j] + 1, d[i][j - 1] + 1, d[i - 1][j - 1] + cost)
    return d[len(ref)][len(hyp)]


def test_word_edit_counts_one_substitution():
    assert word_edit_counts("le chat dort", "le chien dort") == (1, 3)


def test_word_edit_counts_insertion_and_deletion():
    assert word_edit_counts("le chat dort", "le chat dort bien") == (1, 3)
    assert word_edit_counts("le chat dort", "le dort") == (1, 3)


def test_word_edit_counts_empty_reference_counts_hypothesis_words():
    assert word_edit_counts("", "") == (0, 0)
    assert word_edit_counts("", "deux mots") == (2, 0)


def test_word_edit_counts_matches_full_matrix_oracle():
    rng = random.Random(17586)
    vocab = ["le", "la", "chat", "chien", "dort", "court", "vite", "et"]
    for _ in range(200):
        ref = [rng.choice(vocab) for _ in range(rng.randint(0, 12))]
        hyp = [rng.choice(vocab) for _ in range(rng.randint(0, 12))]
        edits, n_ref = word_edit_counts(" ".join(ref), " ".join(hyp))
        assert n_ref == len(ref)
        assert edits == _reference_word_distance(ref, hyp)


def _write_batch(tmp_path: Path, segments: list[tuple[str, str]]) -> tuple[Path, Path]:
    """One fake (empty) audio file per segment, and the metadata JSON listing them."""
    audio_dir = tmp_path / "audio"
    audio_dir.mkdir()
    meta = {"segments": []}
    for idx, (speaker, text) in enumerate(segments):
        (audio_dir / f"seg_{idx:04d}_{speaker}.mp3").write_bytes(b"")
        meta["segments"].append({"seg_index": idx, "speaker": speaker, "text": text})
    metadata_path = tmp_path / "meta.json"
    metadata_path.write_text(json.dumps(meta), encoding="utf-8")
    return audio_dir, metadata_path


def test_batch_reports_corpus_wer_next_to_segment_mean(tmp_path, monkeypatch):
    ten_words = "un deux trois quatre cinq six sept huit neuf dix"
    audio_dir, metadata_path = _write_batch(
        tmp_path, [("narrateur", ten_words), ("narrateur", "oui")]
    )
    heard = {"seg_0000_narrateur.mp3": ten_words, "seg_0001_narrateur.mp3": "non"}
    monkeypatch.setattr(vt, "transcribe_audio", lambda p: {"text": heard[Path(p).name]})

    summary = verify_batch(str(audio_dir), str(metadata_path), threshold=0.15)

    # Segment mean: (0/10 + 1/1) / 2. Corpus: 1 edit over 11 reference words.
    assert summary["avg_wer"] == 0.5
    assert summary["corpus_wer"] == round(1 / 11, 4)
    assert summary["ref_words"] == 11
    assert summary["verified"] == 2
    assert [r["word_edits"] for r in summary["results"]] == [0, 1]


def test_batch_failed_transcription_enters_no_aggregate(tmp_path, monkeypatch):
    audio_dir, metadata_path = _write_batch(
        tmp_path, [("narrateur", "le chat dort"), ("narrateur", "le chien court")]
    )

    def fake_transcribe(path):
        if Path(path).name == "seg_0001_narrateur.mp3":
            return {"error": "HTTP 503: unavailable"}
        return {"text": "le chat dort"}

    monkeypatch.setattr(vt, "transcribe_audio", fake_transcribe)

    summary = verify_batch(str(audio_dir), str(metadata_path))

    # The failed segment is counted in ``errors`` and nowhere else: before #17586 its
    # WER of 1.0 went into the numerator while the divisor left it out (avg_wer 1.0).
    assert summary["errors"] == 1
    assert summary["verified"] == 1
    assert summary["avg_wer"] == 0.0
    assert summary["avg_cer"] == 0.0
    assert summary["corpus_wer"] == 0.0
    assert summary["ref_words"] == 3


def test_text_mode_plain_files(tmp_path):
    ref = tmp_path / "ref.txt"
    hyp = tmp_path / "hyp.txt"
    ref.write_text("Le chat dort, et le chien court.", encoding="utf-8")
    hyp.write_text("le chat dort et le loup court", encoding="utf-8")

    result = verify_text_files(str(ref), str(hyp))

    assert (result["word_edits"], result["ref_words"], result["hyp_words"]) == (1, 7, 7)
    assert result["wer"] == round(1 / 7, 4)
    assert result["hypothesis_field"] is None


def test_text_mode_reads_json_field(tmp_path):
    ref = tmp_path / "ref.txt"
    run = tmp_path / "mesures.json"
    ref.write_text("le chat dort", encoding="utf-8")
    run.write_text(json.dumps({"wer": 0.9, "transcription": "le chat dort"}), encoding="utf-8")

    result = verify_text_files(str(ref), str(run), hypothesis_field="transcription")

    assert result["wer"] == 0.0
    with pytest.raises(KeyError):
        verify_text_files(str(ref), str(run), hypothesis_field="absent")
    with pytest.raises(TypeError):
        verify_text_files(str(ref), str(run), hypothesis_field="wer")


def test_cli_text_mode_needs_no_whisper_key(tmp_path, monkeypatch, capsys):
    ref = tmp_path / "ref.txt"
    hyp = tmp_path / "hyp.txt"
    ref.write_text("le chat dort", encoding="utf-8")
    hyp.write_text("le chien dort", encoding="utf-8")
    monkeypatch.setattr(vt, "WHISPER_KEY", "")
    monkeypatch.setattr(
        sys, "argv", ["verify_transcript.py", "--reference-file", str(ref), "--hypothesis-file", str(hyp)]
    )

    vt.main()

    out = json.loads(capsys.readouterr().out)
    assert (out["word_edits"], out["ref_words"]) == (1, 3)


def test_cli_text_mode_requires_both_files(tmp_path, monkeypatch):
    ref = tmp_path / "ref.txt"
    ref.write_text("le chat dort", encoding="utf-8")
    monkeypatch.setattr(sys, "argv", ["verify_transcript.py", "--reference-file", str(ref)])

    with pytest.raises(SystemExit) as exc:
        vt.main()
    assert exc.value.code == 2
