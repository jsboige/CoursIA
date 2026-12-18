"""Perimetre du fetch de `session_hygiene.py` — issue #29938.

L'organe `scripts/coordination/session_hygiene.py` ne compare qu'`origin/main`
(grep sur le fichier : lignes 298, 330, 343, 347, 462, 557). Son premier
geste etait pourtant `git fetch origin --quiet` : sur un depot qui porte
1 038 branches, la negociation porte sur 1 038 refs alors qu'une seule est
lue. Sur les machines lentes, le geste expire (120 s) et la lane tombe en
`[DEGRADED]` avant la premiere mesure (po-2028:CoursIA-2, 09:23Z).

Trois predicats sont pinnes ici :

1. le fetch de l'organe porte sur `origin main` et rien d'autre ;
2. un fetch rate reste **ROUGE** (doctrine fail-closed preservee : on ne
   gagne du temps qu'en ne telechargeant que ce qui est mesure, pas en
   degradant la mesure) ;
3. `git fetch origin main` met bien a jour `refs/remotes/origin/main` avec
   le **refspec par defaut** d'un clone (`+refs/heads/*`), sans rafraichir
   les autres branches. C'est le point qui serait casse par une erreur
   d'interpretation : si le fetch cible ne mettait pas a jour la ref que
   l'organe compare, toutes les mesures en aval seraient faites contre une
   reference perimee.

Le test 3 est un depot nu local : aucun acces reseau.
"""

from __future__ import annotations

import importlib.util
import os
import subprocess
import sys
from pathlib import Path

# Le runner WSL self-hosted tombe en RLIMIT_NPROC quand pytest-xdist lance
# plusieurs sous-processus git en parallele (meme note que
# test_session_hygiene.py).
os.environ.setdefault("GIT_OPTIONAL_LOCKS", "0")

_HERE = Path(__file__).resolve().parent
_SCRIPT = _HERE.parent / "coordination" / "session_hygiene.py"
_spec = importlib.util.spec_from_file_location("session_hygiene", _SCRIPT)
session_hygiene = importlib.util.module_from_spec(_spec)
sys.modules["session_hygiene"] = session_hygiene
_spec.loader.exec_module(session_hygiene)

GREEN = session_hygiene.GREEN
RED = session_hygiene.RED


# ---------------------------------------------------------------------------
# helpers : git local, sans reseau
# ---------------------------------------------------------------------------


def _git(*args: str, cwd: Path | None = None) -> str:
    env = {
        **os.environ,
        "GIT_OPTIONAL_LOCKS": "0",
        "GIT_PACK_THREADS": "1",
        "GIT_REV_LIST_THREADS": "1",
        "GIT_AUTHOR_NAME": "test",
        "GIT_AUTHOR_EMAIL": "test@example.invalid",
        "GIT_COMMITTER_NAME": "test",
        "GIT_COMMITTER_EMAIL": "test@example.invalid",
    }
    proc = subprocess.run(
        ["git", *args],
        cwd=str(cwd) if cwd else None,
        capture_output=True,
        text=True,
        encoding="utf-8",
        errors="replace",
        check=False,
        timeout=60,
        env=env,
    )
    if proc.returncode != 0:
        raise RuntimeError(
            f"git {' '.join(args)} (cwd={cwd}) -> rc={proc.returncode}\n"
            f"stdout={proc.stdout!r}\nstderr={proc.stderr!r}"
        )
    return proc.stdout.strip()


def _commit(work: Path, message: str) -> str:
    (work / "f.txt").write_text(message, encoding="utf-8")
    _git("add", "f.txt", cwd=work)
    _git("commit", "-m", message, cwd=work)
    return _git("rev-parse", "HEAD", cwd=work)


# ---------------------------------------------------------------------------
# 1. le fetch de l'organe ne porte que sur origin/main
# ---------------------------------------------------------------------------


def test_le_fetch_de_l_organe_ne_porte_que_sur_origin_main(monkeypatch, tmp_path):
    """L'argv du geste doit nommer `main` : sans lui, git ramene toutes les
    branches du depot (1 038 tetes mesurees le 2026-12-02)."""
    captured: list[list[str]] = []

    def fake_run(argv, **kwargs):
        captured.append(list(argv))
        return subprocess.CompletedProcess(argv, 0, "", "")

    monkeypatch.setattr(session_hygiene.subprocess, "run", fake_run)
    checks = session_hygiene.check_fetch(tmp_path)

    assert captured, "check_fetch n'a lance aucun fetch"
    argv = captured[0]
    # L'organe porte `-c core.quotePath=false` (#30957) : le drapeau precede
    # la sous-commande, le reste de l'argv ne change pas.
    assert argv[0] == "git", argv
    assert argv[1:3] == ["-c", "core.quotePath=false"], argv
    assert argv[3] == "fetch", argv
    assert "origin" in argv, argv
    assert "main" in argv, f"le fetch doit nommer la branche comparee : {argv}"
    # un `git fetch origin` nu (sans nom de branche) ramene TOUTES les refs
    assert argv[argv.index("origin") + 1] != "origin", argv
    assert checks and checks[0].level == GREEN, checks


# ---------------------------------------------------------------------------
# 2. fail-closed : un fetch rate reste ROUGE
# ---------------------------------------------------------------------------


def test_un_fetch_rate_reste_rouge(monkeypatch, tmp_path):
    """Le correctif ne doit pas transformer un fetch rate en vert : c'est
    la mesure qui compte, pas la rapidite du geste."""

    def fake_run(argv, **kwargs):
        return subprocess.CompletedProcess(argv, 1, "", "fatal: unable to access remote")

    monkeypatch.setattr(session_hygiene.subprocess, "run", fake_run)
    checks = session_hygiene.check_fetch(tmp_path)

    assert checks, "un fetch rate doit produire un controle"
    assert checks[0].level == RED, checks
    assert "origin/main" in checks[0].detail, checks[0].detail


def test_un_fetch_qui_leve_une_erreur_reste_rouge(monkeypatch, tmp_path):
    """Un `subprocess` qui leve (OSError, delai) reste un echec de mesure."""

    def fake_run(argv, **kwargs):
        raise subprocess.TimeoutExpired(argv, 120)

    monkeypatch.setattr(session_hygiene.subprocess, "run", fake_run)
    checks = session_hygiene.check_fetch(tmp_path)

    assert checks and checks[0].level == RED, checks


# ---------------------------------------------------------------------------
# 3. le fetch cible met bien a jour origin/main (refspec par defaut)
# ---------------------------------------------------------------------------


def test_le_fetch_cible_met_a_jour_origin_main_sans_rafraichir_les_autres(tmp_path):
    """Demonstration hors reseau, sur un depot nu local.

    Le clone est fait avec le refspec PAR DEFAUT (`+refs/heads/*`). Apres
    `git fetch origin main`, `refs/remotes/origin/main` doit suivre le
    nouveau commit, et une branche tierce poussee dans l'origin ne doit
    PAS etre apparue : le geste est borne a ce qui est compare.
    """
    origin = tmp_path / "origin.git"
    work = tmp_path / "work"
    clone = tmp_path / "clone"

    _git("init", "--bare", str(origin))
    work.mkdir()
    _git("init", "-b", "main", ".", cwd=work)
    _git("config", "user.name", "test", cwd=work)
    _git("config", "user.email", "test@example.invalid", cwd=work)
    _commit(work, "premier")
    _git("remote", "add", "origin", str(origin), cwd=work)
    _git("push", "origin", "main", cwd=work)

    _git("clone", str(origin), str(clone))
    # le clone a bien le refspec par defaut (toutes les branches)
    refspec = _git("config", "--get-all", "remote.origin.fetch", cwd=clone)
    assert "refs/heads/*" in refspec, refspec

    # une branche tierce, poussee AVANT le fetch, mais jamais recuperee
    _git("branch", "tierce", cwd=work)
    _git("push", "origin", "tierce", cwd=work)

    # main avance dans l'origin
    nouveau = _commit(work, "deuxieme")
    _git("push", "origin", "main", cwd=work)

    # le geste de l'organe
    _git("fetch", "origin", "main", cwd=clone)

    assert _git("rev-parse", "refs/remotes/origin/main", cwd=clone) == nouveau
    tierce = subprocess.run(
        ["git", "rev-parse", "--verify", "--quiet", "refs/remotes/origin/tierce"],
        cwd=str(clone),
        capture_output=True,
        text=True,
        encoding="utf-8",
        errors="replace",
        check=False,
    )
    assert tierce.returncode != 0, "le fetch cible a aussi rafraichi une autre branche"
