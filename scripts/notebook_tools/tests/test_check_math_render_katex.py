"""Jambe KaTeX de check_math_render.py : la seconde chance NODE_PATH (#35523).

`npm i -g katex` ne met pas le paquet sur le chemin de resolution de
`require` : l'organe sonde la racine globale (`npm root -g`) et retente
avec NODE_PATH avant de declarer la jambe sautee. Sans katex nulle part,
la jambe reste sautee -- jamais verte sur une jambe absente (#14849).
"""
from __future__ import annotations

import os
import sys
from pathlib import Path
from types import SimpleNamespace

import pytest

ROOT = Path(__file__).resolve().parents[3]
TOOLS = ROOT / "scripts" / "notebook_tools"
if str(TOOLS) not in sys.path:
    sys.path.insert(0, str(TOOLS))

import check_math_render as cmr  # noqa: E402


def _proc(rc: int, stdout: str = "", stderr: str = "") -> SimpleNamespace:
    return SimpleNamespace(returncode=rc, stdout=stdout, stderr=stderr)


def _is_npm(argv) -> bool:
    """argv[0] est le chemin resolu de npm (`npm` ou `.../npm.CMD`)."""
    return Path(argv[0]).name.lower().startswith("npm")


class _FakeRun:
    """Enregistre les appels ; repond par la fonction fournie."""

    def __init__(self, handler):
        self.calls: list[dict] = []
        self._handler = handler

    def __call__(self, argv, **kwargs):
        self.calls.append({"argv": list(argv), **kwargs})
        return self._handler(list(argv), **kwargs)


@pytest.fixture
def node_present(monkeypatch):
    monkeypatch.setattr(cmr.shutil, "which", lambda name: f"/usr/bin/{name}")


def test_plain_probe_succeeds_without_node_path(node_present, monkeypatch):
    fake = _FakeRun(lambda argv, **kw: _proc(0))
    monkeypatch.setattr(cmr.subprocess, "run", fake)
    assert cmr.katex_available() is True
    assert len(fake.calls) == 1
    assert fake.calls[0]["env"] is None


def test_global_root_second_chance_lights_the_leg(node_present, monkeypatch):
    def handler(argv, **kw):
        if _is_npm(argv):
            return _proc(0, stdout="/opt/npm-global/lib/node_modules\n")
        if kw.get("env") and kw["env"].get("NODE_PATH"):
            return _proc(0)
        return _proc(1, stderr="MODULE_NOT_FOUND")

    fake = _FakeRun(handler)
    monkeypatch.setattr(cmr.subprocess, "run", fake)
    assert cmr.katex_available() is True
    second = fake.calls[-1]
    assert second["env"]["NODE_PATH"] == "/opt/npm-global/lib/node_modules"


def test_no_katex_anywhere_stays_skipped(node_present, monkeypatch):
    def handler(argv, **kw):
        if _is_npm(argv):
            return _proc(0, stdout="/opt/npm-global/lib/node_modules\n")
        return _proc(1, stderr="MODULE_NOT_FOUND")

    fake = _FakeRun(handler)
    monkeypatch.setattr(cmr.subprocess, "run", fake)
    assert cmr.katex_available() is False


def test_npm_missing_means_no_second_chance(node_present, monkeypatch):
    monkeypatch.setattr(
        cmr.shutil, "which",
        lambda name: None if name == "npm" else f"/usr/bin/{name}",
    )
    fake = _FakeRun(lambda argv, **kw: _proc(1, stderr="MODULE_NOT_FOUND"))
    monkeypatch.setattr(cmr.subprocess, "run", fake)
    assert cmr.katex_available() is False
    assert all(not _is_npm(c["argv"]) for c in fake.calls)


def test_npm_launch_failure_degrades_to_none(node_present, monkeypatch):
    def boom(argv, **kw):
        raise FileNotFoundError(2, "Le fichier specifie est introuvable")

    monkeypatch.setattr(cmr.subprocess, "run", boom)
    assert cmr._npm_global_root() is None


def test_node_missing_short_circuits(monkeypatch):
    monkeypatch.setattr(cmr.shutil, "which", lambda name: None)
    fake = _FakeRun(lambda argv, **kw: _proc(0))
    monkeypatch.setattr(cmr.subprocess, "run", fake)
    assert cmr.katex_available() is False
    assert fake.calls == []


def test_existing_node_path_is_preserved(node_present, monkeypatch):
    monkeypatch.setenv("NODE_PATH", "/preexistant")
    fake = _FakeRun(lambda argv, **kw: _proc(0, stdout="/global/root\n")
                    if _is_npm(argv) else _proc(1))
    monkeypatch.setattr(cmr.subprocess, "run", fake)
    env = cmr._katex_env()
    parts = env["NODE_PATH"].split(os.pathsep)
    assert parts[0] == "/global/root"
    assert parts[-1] == "/preexistant"


def test_katex_failures_carries_node_path_env(node_present, monkeypatch):
    def handler(argv, **kw):
        if _is_npm(argv):
            return _proc(0, stdout="/global/root\n")
        return _proc(0, stdout="[]")

    fake = _FakeRun(handler)
    monkeypatch.setattr(cmr.subprocess, "run", fake)
    assert cmr.katex_failures([{"formula": "x", "display": False, "pos": 0}]) == []
    probe = fake.calls[-1]
    assert probe["env"]["NODE_PATH"].startswith("/global/root")


def test_remede_names_both_gestures(node_present):
    remede = cmr.katex_remede()
    assert "npm i -g katex" in remede
    assert "NODE_PATH=$(npm root -g)" in remede


def test_remede_without_node_still_names_both_gestures(monkeypatch):
    monkeypatch.setattr(cmr.shutil, "which", lambda name: None)
    remede = cmr.katex_remede()
    assert "npm i -g katex" in remede
    assert "NODE_PATH=$(npm root -g)" in remede
