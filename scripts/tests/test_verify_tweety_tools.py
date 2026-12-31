"""Outils externes locaux vus par verify_all_tweety.check_environment.

Le suffixe ``.exe`` ne vaut que sous Windows : ailleurs,
``download_tweety_tools.py`` installe ``ext_tools/clingo/clingo`` et
``ext_tools/spass/SPASS``, et les ``.exe`` versionnes ne sont pas executables.
"""

from __future__ import annotations

import sys
from pathlib import Path

import pytest

sys.path.insert(0, str(
    Path(__file__).resolve().parents[2]
    / "MyIA.AI.Notebooks" / "SymbolicAI" / "Tweety" / "scripts"))

import verify_all_tweety as v  # noqa: E402


def _environment(tmp_path, monkeypatch, system, suffix):
    tweety = tmp_path / "Tweety"
    tools = [
        tweety / "ext_tools" / "clingo" / f"clingo{suffix}",
        tweety / "ext_tools" / "spass" / f"SPASS{suffix}",
        tmp_path / "ext_tools" / "EProver" / f"eprover{suffix}",
    ]
    for tool in tools:
        tool.parent.mkdir(parents=True)
        tool.write_text("")
    monkeypatch.setattr(v.platform, "system", lambda: system)
    monkeypatch.setattr(v.shutil, "which", lambda name: None)
    monkeypatch.delenv("JAVA_HOME", raising=False)
    env = v.check_environment(tweety)
    return env.clingo_installed, env.spass_installed, env.eprover_installed


@pytest.mark.parametrize("system, suffix", [
    ("Windows", ".exe"), ("Linux", ""), ("Darwin", "")])
def test_local_tools_of_the_system_are_found(tmp_path, monkeypatch, system, suffix):
    assert _environment(tmp_path, monkeypatch, system, suffix) == (True, True, True)


@pytest.mark.parametrize("system, suffix", [
    ("Windows", ""), ("Linux", ".exe"), ("Darwin", ".exe")])
def test_binaries_of_another_system_do_not_count(tmp_path, monkeypatch, system, suffix):
    assert _environment(tmp_path, monkeypatch, system, suffix) == (False, False, False)
