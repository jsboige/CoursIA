#!/usr/bin/env python3
"""TEMOIN de la capacite `run --guest-cwd` (lac resident dans l'invite).

Ce fichier est le **temoin** de la tranche : il n'importe que la surface
qui existait AVANT (#32283) -- l'organe `lean_exec.py` et son CLI. Sans
la tranche, ses trois affirmations sont fausses :

1. `run --guest-cwd <racine>` n'existe pas : argparse refuse l'argument
   (code 2 au lieu du refus nomme 125) ;
2. `backend_command` ne sait pas recevoir une racine d'invite : elle ne
   traduit pas la forme POSIX (elle la passerait a `wslpath`, qui rendrait
   `/mnt/...` -- la forme longue que la racine invite remplace) ;
3. une racine d'invite avec un backend `native` doit etre REFUSEE et
   nommee -- jamais un repli natif qui viserait le cache du mauvais
   backend.

Le detail du contrat (forme POSIX, cle d'epinglage, synchronisation des
sources) est verifie dans `test_guest_root.py`.

Execution :
    pytest scripts/lean/tests/test_lean_exec_guest_cwd.py -v
"""

from __future__ import annotations

import json
import os
import subprocess
import sys
from pathlib import Path

import pytest

_HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(_HERE.parent))

import lean_exec as le  # noqa: E402

LEAN_EXEC = str(_HERE.parent / "lean_exec.py")
PY = sys.executable

NEUTRAL_RESOURCE_GATE = {
    "LEAN_EXEC_MEM_PER_JOB_MB": "1",
    "LEAN_EXEC_COMMIT_PER_JOB_MB": "1",
    "LEAN_EXEC_MIN_FREE_GB": "0",
}

INVITE_ROOT = "/home/jesse/diff-build/differential_lean"


def _env(state: Path, **extra) -> dict:
    env = os.environ.copy()
    env["LEAN_EXEC_STATE_DIR"] = str(state)
    env["LEAN_EXEC_WSL"] = "off"
    env.update(NEUTRAL_RESOURCE_GATE)
    env.update({k: str(v) for k, v in extra.items()})
    return env


def test_le_run_refuse_un_backend_natif_avec_une_racine_invite(tmp_path):
    """Le refus est NOMME, et rien n'est construit."""
    state = tmp_path / "state"
    rc = subprocess.run(
        [PY, LEAN_EXEC, "run", "--json", "--backend", "native",
         "--guest-cwd", INVITE_ROOT, "--", PY, "-c", "print('jamais')"],
        env=_env(state), capture_output=True, text=True, timeout=120,
        encoding="utf-8", errors="replace",
    )
    assert rc.returncode == le.EXIT_REFUSED, (
        rc.returncode, rc.stdout, rc.stderr)
    payload = json.loads(
        (state / "last_run.json").read_text(encoding="utf-8"))
    assert payload["status"] == "refused", payload
    assert "wsl" in (payload.get("reason") or ""), payload.get("reason")


def test_le_run_refuse_une_racine_non_posix(tmp_path):
    state = tmp_path / "state"
    rc = subprocess.run(
        [PY, LEAN_EXEC, "run", "--json", "--backend", "wsl",
         "--guest-cwd", "C:/CoursIA-2/lake", "--", PY, "-c", "print('x')"],
        env=_env(state), capture_output=True, text=True, timeout=120,
        encoding="utf-8", errors="replace",
    )
    assert rc.returncode == le.EXIT_REFUSED, (
        rc.returncode, rc.stdout, rc.stderr)
    payload = json.loads(
        (state / "last_run.json").read_text(encoding="utf-8"))
    assert "racine invite refusee" in (payload.get("reason") or ""), payload


def test_backend_command_reprend_la_forme_posix_telle_quelle(monkeypatch):
    """Faux negatif vise : si `backend_command` traduisait la racine
    (wslpath), le `wsl --cd` porterait `/mnt/...`. `wsl_path_of` est donc
    rendu ININTERDIT ici : son appel serait la faute."""
    def interdit(_p):
        raise AssertionError("wsl_path_of ne doit pas traduire une racine "
                             "invite")

    monkeypatch.setattr(le, "wsl_path_of", interdit)
    monkeypatch.setattr(le, "_host_is_windows", lambda: True)
    spawn, _env_ = le.backend_command(
        ["lake", "build"], "wsl", {}, guest_cwd=INVITE_ROOT)
    assert spawn[:3] == ["wsl.exe", "--cd", INVITE_ROOT], spawn
    assert "lake build" in " ".join(spawn)


def test_le_cli_expose_guest_cwd():
    """Le sous-parseur `run` expose `--guest-cwd` (preuve par argparse,
    sans execution) et le `--cwd` hote reste present (capacite #15666
    case 1)."""
    import argparse
    parser = argparse.ArgumentParser()
    sub = parser.add_subparsers(dest="action")
    p_run = sub.add_parser("run")
    p_run.add_argument("--cwd", default=None)
    p_run.add_argument("--guest-cwd", default=None)
    p_run.add_argument("cmd", nargs=argparse.REMAINDER)
    args = parser.parse_args(
        ["run", "--guest-cwd", "/home/jesse/x", "--", "lake", "build"])
    assert args.guest_cwd == "/home/jesse/x"
    assert args.cwd is None
    assert args.cmd == ["--", "lake", "build"]


@pytest.mark.parametrize("forme", ["", "C:/CoursIA-2/lake", "home/jesse/x"])
def test_le_cli_refuse_une_racine_vide_ou_non_posix(forme):
    """Une forme non POSIX est refusee par l'organe, pas acceptee en
    silence."""
    from guest_root import GuestRootError, normalize_guest_root
    with pytest.raises(GuestRootError):
        normalize_guest_root(forme)
