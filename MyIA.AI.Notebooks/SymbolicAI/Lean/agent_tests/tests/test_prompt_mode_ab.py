"""Unit tests for the A/B prompt mode of the autonomous prover (#31453).

The issue asks to MEASURE the tier flip (prescriptive vs descriptive prompt,
Freehand arXiv 2612.02442 Figure 5). The measurement needs the descriptive
prompt to EXIST and be selectable, while the default stays UNCHANGED: the
arbitration (ai-01, 12/12/2026, point 1) requires "sans le drapeau, le
harnais se comporte exactement comme aujourd'hui".

These tests pin the selection function ``autonomous_prover_instructions``:
  1. default (no env, no argument) -> the prescriptive prompt, byte-identical
     to ``AUTONOMOUS_PROVER_INSTRUCTIONS``;
  2. ``PROVER_PROMPT_MODE=descriptive`` -> the descriptive prompt;
  3. unrecognized / empty mode -> the prescriptive prompt (fail-safe);
  4. the two prompts are distinct (the A/B axis has real content to measure).

Loads ``instructions.py`` DIRECTLY by file path (same idiom as
``test_instructions.py``): the module top level is stdlib-only.

Run from ``agent_tests/``:
    python -m pytest tests/test_prompt_mode_ab.py -q

See #31453 (prover tier-bascule), parent #30873 (Freehand synthesis).
"""

from __future__ import annotations

import importlib.util
from pathlib import Path

import pytest

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent  # agent_tests/

_spec = importlib.util.spec_from_file_location(
    "prover_instructions_prompt_mode",
    ROOT / "prover" / "instructions.py",
)
instr = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(instr)


def test_default_is_prescriptive(monkeypatch):
    """No env, no argument: the prescriptive prompt is returned unchanged."""
    monkeypatch.delenv("PROVER_PROMPT_MODE", raising=False)
    out = instr.autonomous_prover_instructions()
    assert out == instr.AUTONOMOUS_PROVER_INSTRUCTIONS


def test_descriptive_mode_returns_descriptive_prompt(monkeypatch):
    """``PROVER_PROMPT_MODE=descriptive`` selects the descriptive prompt."""
    monkeypatch.setenv("PROVER_PROMPT_MODE", "descriptive")
    out = instr.autonomous_prover_instructions()
    assert out == instr.AUTONOMOUS_PROVER_INSTRUCTIONS_DESCRIPTIVE


def test_explicit_argument_overrides_env(monkeypatch):
    """An explicit ``mode`` argument wins over the env var."""
    monkeypatch.setenv("PROVER_PROMPT_MODE", "descriptive")
    out = instr.autonomous_prover_instructions("prescriptive")
    assert out == instr.AUTONOMOUS_PROVER_INSTRUCTIONS


@pytest.mark.parametrize("bad", ["", "unknown", "Prescriptive", "descriptif"])
def test_unrecognized_mode_falls_back_to_prescriptive(monkeypatch, bad):
    """An unrecognized value never selects the descriptive prompt (fail-safe)."""
    monkeypatch.setenv("PROVER_PROMPT_MODE", bad)
    out = instr.autonomous_prover_instructions()
    assert out == instr.AUTONOMOUS_PROVER_INSTRUCTIONS


def test_prompts_are_distinct():
    """The A/B axis has real content: the two prompts are not the same text."""
    assert instr.AUTONOMOUS_PROVER_INSTRUCTIONS_DESCRIPTIVE != \
        instr.AUTONOMOUS_PROVER_INSTRUCTIONS