#!/usr/bin/env python3
"""Cliquet advisory du canon strict des noms de notebooks (#31801).

Compare le nombre de notebooks hors canon strict entre deux revisions Git.
La reference est toujours une revision de base fournie par GitHub Actions ;
aucun compteur de baseline n'est stocke ni regenere a la main.
"""
from __future__ import annotations

import argparse
import json
import re
import subprocess
import sys
from pathlib import Path
from typing import Any

ROOT = Path(__file__).resolve().parents[2]
INVENTORY = ROOT / "scripts" / "notebook_tools" / "inventory_notebook_names.py"
INVENTORY_TIMEOUT_SECONDS = 1800
_COMMIT_RE = re.compile(r"(?:[0-9a-f]{40}|[0-9a-f]{64})\Z", re.IGNORECASE)


def commit_sha(value: str) -> str:
    """Accepte seulement un SHA de commit, jamais une expression de revision."""
    if not _COMMIT_RE.fullmatch(value):
        raise argparse.ArgumentTypeError("attendu: SHA de commit Git de 40 ou 64 caracteres")
    return value


def extract_off_canon_count(inventory: Any) -> int:
    """Extrait le compte strict en refusant les schemas incomplets ou ambigus."""
    if not isinstance(inventory, dict):
        raise ValueError("l'inventaire doit etre un objet JSON")
    strict = inventory.get("strict")
    if not isinstance(strict, dict):
        raise ValueError("l'inventaire ne contient pas le resume `strict`")
    count = strict.get("off_canon")
    if isinstance(count, bool) or not isinstance(count, int) or count < 0:
        raise ValueError("`strict.off_canon` doit etre un entier positif ou nul")
    return count


def compare_counts(base_count: int, head_count: int) -> dict[str, int | bool]:
    """Rend le delta et indique si la PR augmente la dette de nommage."""
    for name, count in (("base_count", base_count), ("head_count", head_count)):
        if isinstance(count, bool) or not isinstance(count, int) or count < 0:
            raise ValueError("%s doit etre un entier positif ou nul" % name)
    delta = head_count - base_count
    return {
        "base_off_canon": base_count,
        "head_off_canon": head_count,
        "delta": delta,
        "regression": delta > 0,
    }


def strict_off_canon_count(ref: str) -> int:
    """Mesure une revision avec l'organe strict existant, sans inventaire local."""
    completed = subprocess.run(
        [
            sys.executable,
            str(INVENTORY),
            "--strict",
            "--json",
            "--base",
            ref,
        ],
        cwd=ROOT,
        capture_output=True,
        text=True,
        encoding="utf-8",
        errors="replace",
        timeout=INVENTORY_TIMEOUT_SECONDS,
        check=False,
    )
    if completed.returncode != 0:
        detail = (completed.stderr or completed.stdout).strip()
        raise RuntimeError(
            "inventory strict en echec pour %s (rc=%d): %s"
            % (ref, completed.returncode, detail[:2000])
        )
    try:
        inventory = json.loads(completed.stdout)
    except json.JSONDecodeError as error:
        raise RuntimeError("sortie JSON invalide pour %s: %s" % (ref, error)) from error
    return extract_off_canon_count(inventory)


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Echoue si une PR augmente le nombre de noms hors canon strict."
    )
    parser.add_argument("--base", required=True, type=commit_sha,
                        help="SHA de la revision de base de la PR")
    parser.add_argument("--head", required=True, type=commit_sha,
                        help="SHA de la revision de tete de la PR")
    args = parser.parse_args(argv)

    try:
        base_count = strict_off_canon_count(args.base)
        head_count = (base_count if args.head == args.base
                      else strict_off_canon_count(args.head))
        verdict = compare_counts(base_count, head_count)
    except (OSError, RuntimeError, ValueError, subprocess.TimeoutExpired) as error:
        print("ERREUR: mesure du canon strict impossible: %s" % error, file=sys.stderr)
        return 2

    print(
        "Canon strict hors-canon: base=%d tete=%d delta=%+d"
        % (verdict["base_off_canon"], verdict["head_off_canon"], verdict["delta"])
    )
    if verdict["regression"]:
        print(
            "::error::la PR ajoute %d carnet(s) hors canon strict"
            % verdict["delta"]
        )
        return 1
    print("OK: le compte hors canon strict n'augmente pas.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
