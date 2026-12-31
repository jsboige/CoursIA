"""Hermetic tests for verify_chunk_consistency (#17586, step 2).

No audio, no GPU, no ASR: pure helpers and the gate decision only. The
negative case is the committed fixture measured on the refused chapter
``run-20261202-1820`` -- the gate must render REJECT and flag chunk 1
(voice) and chunk 4 (tempo).
"""
import json
import sys
from pathlib import Path

import pytest

# Same sibling convention as test_verify_transcript.py: insert the tool dir
# and import the module directly.
sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "tts_verification"))

from verify_chunk_consistency import (
    align_chunks,
    count_nuclei,
    evaluate,
    split_sentences,
)

FIXTURE = (Path(__file__).resolve().parent.parent / "tts_verification" / "fixtures"
           / "chapter-20261202-1820-chunk-measurements.json")


def test_count_nuclei_counts_vowel_groups():
    assert count_nuclei("Les hommes avaient la barbe") == 8
    assert count_nuclei("culottes rouges") == 5
    assert count_nuclei("hmm") == 0


def test_split_sentences_merges_short_and_keeps_long_whole():
    chunks = split_sentences("Un. Deux. Trois.", max_chars=220)
    assert chunks == ["Un. Deux. Trois."]
    long_sentence = "Mot " * 60 + "fin."
    chunks = split_sentences(long_sentence, max_chars=220)
    assert chunks == [long_sentence.strip()]


def test_align_chunks_handles_elision_split():
    # Source "d'une" is one token; ASR emits "d" + "'une" (two words).
    chunks = ["Les hommes avaient la barbe longue.", "Puis, d'une allure molle, il marcha."]
    words = [
        {"word": " Les", "start": 0.0, "end": 0.3},
        {"word": " hommes", "start": 0.3, "end": 0.6},
        {"word": " avaient", "start": 0.6, "end": 0.9},
        {"word": " la", "start": 0.9, "end": 1.1},
        {"word": " barbe", "start": 1.1, "end": 1.4},
        {"word": " longue.", "start": 1.4, "end": 1.8},
        {"word": " Puis,", "start": 2.0, "end": 2.4},
        {"word": " d", "start": 2.4, "end": 2.5},
        {"word": " 'une", "start": 2.5, "end": 2.7},
        {"word": " allure", "start": 2.7, "end": 3.1},
        {"word": " molle,", "start": 3.1, "end": 3.5},
        {"word": " il", "start": 3.5, "end": 3.7},
        {"word": " marcha.", "start": 3.7, "end": 4.2},
    ]
    aligned = align_chunks(chunks, words)
    assert aligned[0]["start_s"] == 0.0 and aligned[0]["end_s"] == 1.8
    assert aligned[1]["start_s"] == 2.0 and aligned[1]["end_s"] == 4.2
    assert aligned[1]["dur_s"] == 2.2


def test_evaluate_flags_voice_and_tempo_axes_separately():
    rows = [
        {"chunk": 0, "syl_per_s": 4.3, "voice_dist_to_0": 0.0},
        {"chunk": 1, "syl_per_s": 4.1, "voice_dist_to_0": 0.259},   # voice only
        {"chunk": 2, "syl_per_s": 3.42, "voice_dist_to_0": 0.05},   # tempo only
    ]
    report = evaluate(rows)
    assert report["verdict"] == "REJECT" and report["n_flagged"] == 2
    by_chunk = {f["chunk"]: f["reasons"] for f in report["flagged"]}
    assert any("VOICE" in r for r in by_chunk[1])
    assert any("TEMPO" in r for r in by_chunk[2])


def test_evaluate_clean_rows_pass_to_ear():
    rows = [{"chunk": i, "syl_per_s": 4.3, "voice_dist_to_0": 0.05} for i in range(5)]
    assert evaluate(rows)["verdict"] == "PASS-TO-EAR"


def test_evaluate_missing_measure_abstains_for_that_axis_only():
    rows = [{"chunk": 0, "syl_per_s": None, "voice_dist_to_0": 0.30}]
    report = evaluate(rows)
    assert report["verdict"] == "REJECT"
    assert all("TEMPO" not in r for r in report["flagged"][0]["reasons"])


def test_evaluate_empty_rows_is_incomplete_not_pass():
    report = evaluate([])
    assert report["verdict"] == "INCOMPLETE"
    assert report["n_chunks"] == 0 and report["n_unmeasured"] == 0


def test_evaluate_all_chunks_unmeasured_is_incomplete():
    # The CHANGES_REQUESTED case: 113 chunks, no measurement at all --
    # must never render PASS-TO-EAR.
    rows = [{"chunk": i, "syl_per_s": None, "voice_dist_to_0": None} for i in range(113)]
    report = evaluate(rows)
    assert report["verdict"] == "INCOMPLETE"
    assert report["n_chunks"] == 113 and report["n_unmeasured"] == 113
    assert report["unmeasured"] == list(range(113)) and report["n_flagged"] == 0


def test_evaluate_one_unmeasured_chunk_among_measured_is_incomplete():
    rows = [
        {"chunk": 0, "syl_per_s": 4.3, "voice_dist_to_0": 0.05},
        {"chunk": 1, "syl_per_s": None, "voice_dist_to_0": None},
        {"chunk": 2, "syl_per_s": 4.1, "voice_dist_to_0": 0.04},
    ]
    report = evaluate(rows)
    assert report["verdict"] == "INCOMPLETE"
    assert report["n_unmeasured"] == 1 and report["unmeasured"] == [1]


def test_evaluate_reject_takes_precedence_over_unmeasured():
    rows = [
        {"chunk": 0, "syl_per_s": 4.3, "voice_dist_to_0": 0.30},
        {"chunk": 1, "syl_per_s": None, "voice_dist_to_0": None},
    ]
    report = evaluate(rows)
    assert report["verdict"] == "REJECT" and report["n_unmeasured"] == 1


def test_negative_case_run_20261202_1820_rejects_and_flags_cited_chunks():
    fixture = json.loads(FIXTURE.read_text(encoding="utf-8"))
    rows = fixture["rows"]
    assert len(rows) == 113
    report = evaluate(rows)
    assert report["verdict"] == "REJECT"
    by_chunk = {f["chunk"]: f["reasons"] for f in report["flagged"]}
    # « Les hommes avaient la barbe longue et sale... » -- voice drift
    assert 1 in by_chunk and any("VOICE" in r for r in by_chunk[1])
    # « puis, au milieu d'eux, quelques culottes rouges... » -- tempo too slow
    assert 4 in by_chunk and any("TEMPO" in r for r in by_chunk[4])


@pytest.mark.parametrize("voice_max,syl_min,syl_max", [(0.30, 3.0, 6.0)])
def test_thresholds_are_overridable(voice_max, syl_min, syl_max):
    rows = [{"chunk": 1, "syl_per_s": 3.42, "voice_dist_to_0": 0.259}]
    assert evaluate(rows, voice_max=voice_max, syl_min=syl_min,
                    syl_max=syl_max)["verdict"] == "PASS-TO-EAR"
