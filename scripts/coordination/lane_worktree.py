#!/usr/bin/env python3
"""Create a lane-owned Git worktree and record its owner."""
from __future__ import annotations

import argparse
import os
import re
import subprocess
import sys
from pathlib import Path


LANE_PATTERN = re.compile(r"[A-Za-z0-9][A-Za-z0-9._-]*:[A-Za-z0-9][A-Za-z0-9._-]*\Z")


def _repository_root(cwd: Path) -> Path | None:
    result = subprocess.run(
        ["git", "rev-parse", "--show-toplevel"],
        cwd=cwd,
        capture_output=True,
        text=True,
        encoding="utf-8",
        errors="replace",
        check=False,
    )
    if result.returncode != 0:
        return None
    return Path(result.stdout.strip())


def _refuse(message: str) -> int:
    print(f"refus: {message}", file=sys.stderr)
    return 2


def main(argv: list[str] | None = None) -> int:
    # Messages en francais : sur Windows, stdout/stderr defaut en cp1252,
    # illisible pour un lecteur decodant en UTF-8 (9 tests rouges mesurees
    # sur MYIA-PO-2028). Forcer UTF-8 avant toute ecriture.
    for stream in (sys.stdout, sys.stderr):
        try:
            stream.reconfigure(encoding="utf-8")
        except (AttributeError, ValueError):
            pass
    parser = argparse.ArgumentParser(description=__doc__)
    subparsers = parser.add_subparsers(dest="command", required=True)
    add_parser = subparsers.add_parser(
        "add", help="créer un worktree attribué à une lane"
    )
    add_parser.add_argument("path", help="chemin du nouveau worktree")
    add_parser.add_argument("ref", help="commit ou branche à extraire")
    add_parser.add_argument(
        "--lane", required=True, help="identifiant machine:workspace"
    )
    add_parser.add_argument(
        "-b", "--branch", help="créer cette branche dans le worktree"
    )
    args = parser.parse_args(argv)

    if not LANE_PATTERN.fullmatch(args.lane):
        return _refuse("lane malformée; format attendu : machine:workspace")

    caller_cwd = Path.cwd()
    root = _repository_root(caller_cwd)
    if root is None:
        print(
            "erreur: le répertoire courant n'est pas dans un dépôt Git",
            file=sys.stderr,
        )
        return 1

    requested_path = Path(args.path).expanduser()
    if not requested_path.is_absolute():
        requested_path = caller_cwd / requested_path
    if os.path.lexists(requested_path):
        return _refuse(f"le chemin existe déjà : {requested_path}")

    worktree_path = requested_path.resolve(strict=False)
    if os.path.lexists(worktree_path):
        return _refuse(f"le chemin existe déjà : {worktree_path}")

    marker_check = subprocess.run(
        [
            "git",
            "-c",
            "core.quotePath=false",
            "ls-tree",
            "--name-only",
            args.ref,
            "--",
            ".lane-owner",
        ],
        cwd=root,
        capture_output=True,
        text=True,
        encoding="utf-8",
        errors="replace",
        check=False,
    )
    if marker_check.returncode == 0 and marker_check.stdout.strip():
        return _refuse("la référence contient déjà un fichier .lane-owner")

    git_args = ["git", "worktree", "add"]
    if args.branch:
        git_args.extend(["-b", args.branch])
    git_args.extend(["--", str(worktree_path), args.ref])
    result = subprocess.run(
        git_args,
        cwd=root,
        capture_output=True,
        text=True,
        encoding="utf-8",
        errors="replace",
        check=False,
    )
    if result.returncode != 0:
        detail = (result.stderr or result.stdout).strip()
        suffix = f": {detail}" if detail else ""
        print(
            f"erreur: git worktree add a échoué{suffix}",
            file=sys.stderr,
        )
        return 1

    marker = worktree_path / ".lane-owner"
    try:
        with marker.open("x", encoding="utf-8", newline="\n") as stream:
            stream.write(args.lane + "\n")
    except OSError as exc:
        print(
            f"erreur: worktree créé dans {worktree_path}, "
            f"mais .lane-owner n'a pas pu être écrit : {exc}",
            file=sys.stderr,
        )
        return 1

    if result.stdout:
        print(result.stdout, end="" if result.stdout.endswith("\n") else "\n")
    print(f"lane-owner={args.lane}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
