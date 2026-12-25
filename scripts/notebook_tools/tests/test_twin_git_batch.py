#!/usr/bin/env python3
"""Les blobs d'un ref se listent en UN appel git, pas un par fichier.

Contexte mesure (poste Windows, 2026-12-14, depot CoursIA) : `git ls-tree <ref>
-- <chemin>` coutait 2,198 s en mediane (5 runs, min 1,734 / max 2,334),
alors que `git ls-tree -r <ref>` (23 338 entrees) coutait 2,313 s. Le
registre porte 606 paires, donc 1 212 appels par chemin pour les seuls SHA de
blobs (~44 min sur ce poste) ; le run complet `--check --per-pair --base
origin/main` demande ~10 300 spawns git (~6,3 h ici) contre 0,48 min sur le
cron CI (linux). Le remede : lister l'arbre UNE fois par (depot, commit) et
servir les SHA depuis cette table ; le repli par chemin reste pour tout ce que
la table ne porte pas (repertoire, chemin absent, ref invalide).

Ce test est le TEMOIN du remede : il COMPTE les appels `git ls-tree`.
- avant le remede : N appels (un par chemin) -> le test ECHOUE ;
- apres le remede  : 1 appel (la table) -> le test PASSE.

Il verifie aussi que le SHA rendu est IDENTIQUE a celui du `git` nu
(`git rev-parse <commit>:<chemin>`), et que les cas de repli gardent le
comportement d'origine.

Run:
    pytest scripts/notebook_tools/tests/test_twin_git_batch.py
"""
from __future__ import annotations

import importlib.util
import json
import os
import subprocess
import sys
from pathlib import Path

import pytest


def _find_tools_dir() -> Path:
    """Repertoire `scripts/notebook_tools/` (ou son equivalent de test)."""
    env = os.environ.get("TWIN_PARITY_TOOLS")
    if env:
        return Path(env)
    here = Path(__file__).resolve().parent
    for cand in (here.parent, *here.parents):
        if (cand / "check_twin_parity.py").is_file():
            return cand
    raise SystemExit("scripts/notebook_tools/check_twin_parity.py introuvable")


def _load_module():
    """Charge le module sous test (defaut : celui du depot)."""
    tools = _find_tools_dir()
    for extra in (str(tools), str(tools.parent / "ci")):
        if extra not in sys.path:
            sys.path.insert(0, extra)
    override = os.environ.get("TWIN_PARITY_MODULE")
    path = Path(override) if override else tools / "check_twin_parity.py"
    spec = importlib.util.spec_from_file_location("ctp_under_test", path)
    assert spec and spec.loader
    mod = importlib.util.module_from_spec(spec)
    sys.modules["ctp_under_test"] = mod
    spec.loader.exec_module(mod)
    return mod


ctp = _load_module()


# --- helpers -----------------------------------------------------------------


def _git(repo: Path, *args: str) -> str:
    r = subprocess.run(["git", *args], cwd=repo, check=True,
                       capture_output=True, text=True, encoding="utf-8",
                       errors="replace")
    return r.stdout.strip()


def _build_repo(tmp_path: Path, n: int = 12) -> tuple[Path, list[str]]:
    """Un depot avec `n` notebooks committes a HEAD."""
    repo = tmp_path / "repo"
    repo.mkdir()
    _git(repo, "init", "-q")
    _git(repo, "config", "user.email", "t@t")
    _git(repo, "config", "user.name", "t")
    paths = []
    for i in range(n):
        rel = f"py/nb-{i:02d}.ipynb"
        p = repo / rel
        p.parent.mkdir(parents=True, exist_ok=True)
        p.write_text(json.dumps({
            "cells": [{"cell_type": "markdown", "source": [f"# Py {i}\n"],
                       "metadata": {}}],
            "metadata": {"kernelspec": {"name": "python3"}},
            "nbformat": 4, "nbformat_minor": 5,
        }), encoding="utf-8")
        _git(repo, "add", "-A")
        _git(repo, "commit", "-qm", f"notebook {i}")
        paths.append(rel)
    return repo, paths


def _count_ls_tree(monkeypatch) -> list[list[str]]:
    """Capture la liste des appels `git ls-tree` du module sous test."""
    calls: list[list[str]] = []
    real = ctp._run_git

    def wrapper(args, **kwargs):
        if "ls-tree" in args:
            calls.append(list(args))
        return real(args, **kwargs)

    monkeypatch.setattr(ctp, "_run_git", wrapper)
    return calls


# --- 1. Le lot de blobs remplace les N appels par chemin ----------------------


def test_blob_shas_are_served_by_one_tree_listing(tmp_path, monkeypatch):
    """`git ls-tree` est appele AU PLUS 2 fois pour 12 chemins (avant : 12).

    Le SHA rendu doit rester celui du `git` nu : `git rev-parse <commit>:<chemin>`.
    """
    repo, paths = _build_repo(tmp_path, n=12)
    calls = _count_ls_tree(monkeypatch)

    got = [ctp._git_blob_sha(repo, rel, "HEAD") for rel in paths]
    expected = [_git(repo, "rev-parse", f"HEAD:{rel}") for rel in paths]

    assert got == expected, (
        "le SHA rendu par lot doit etre identique au SHA du git nu : "
        f"{got} != {expected}"
    )
    assert len(calls) <= 2, (
        f"les blobs d'un ref doivent etre listes en UN appel git, pas un par "
        f"chemin : {len(calls)} appels `ls-tree` pour {len(paths)} chemins "
        f"(le remede de lot n'est pas actif)"
    )


def test_same_ref_is_listed_once_for_many_paths(tmp_path, monkeypatch):
    """Le cout ne depend pas du nombre de chemins : deux refs -> deux lots."""
    repo, paths = _build_repo(tmp_path, n=12)
    calls = _count_ls_tree(monkeypatch)

    for rel in paths:
        ctp._git_blob_sha(repo, rel, "HEAD")
    first = len(calls)
    for rel in paths:
        ctp._git_blob_sha(repo, rel, "HEAD")
    second = len(calls) - first

    assert second == 0, (
        f"le meme ref ne doit pas etre reliste ({second} appels supplementaires)"
    )
    assert first <= 2, f"{first} appels `ls-tree` pour un seul ref"


# --- 2. Les cas de repli gardent le comportement d'origine -------------------


def test_absent_path_still_returns_none(tmp_path):
    """Un chemin absent du ref reste `None` (ni faux positif, ni exception)."""
    repo, _ = _build_repo(tmp_path, n=2)
    assert ctp._git_blob_sha(repo, "py/absent.ipynb", "HEAD") is None


def test_directory_path_still_returns_the_tree_sha(tmp_path):
    """Un repertoire n'est PAS un blob : le repli par chemin rend le sha de
    l'arbre, comme avant le remede (la table ne porte que des blobs)."""
    repo, _ = _build_repo(tmp_path, n=2)
    got = ctp._git_blob_sha(repo, "py", "HEAD")
    expected = _git(repo, "rev-parse", "HEAD:py")
    assert got == expected, f"{got} != {expected}"


def test_invalid_ref_returns_none(tmp_path):
    """Un ref invalide reste `None` (ni exception, ni sha fantome)."""
    repo, _ = _build_repo(tmp_path, n=2)
    assert ctp._git_blob_sha(repo, "py/nb-00.ipynb", "ref-qui-nexiste-pas") is None


if __name__ == "__main__":
    sys.exit(pytest.main([__file__, "-v"]))
