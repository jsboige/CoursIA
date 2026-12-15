#!/usr/bin/env python3
"""Preuve de non-perte de l'amincissement des skills de role (tranche 5e de #29600).

L'amincissement d'un skill de role (`.claude/skills/<skill>/SKILL.md`) deplace son
detail vers `docs/reference/<skill>-detail.md`. Cet organe verifie deux choses :

1. **Aucune ligne perdue** : toute ligne non vide du `SKILL.md` de base (la version
   d'avant l'amincissement, `HEAD` par defaut) se retrouve, mot pour mot, soit
   dans le `SKILL.md` allege, soit dans le document de detail. Une ligne absente
   des deux est une prescription qui a disparu : verdict `PERTE`, exit 1.

2. **Couche decision intacte** : chaque decision listee dans le manifeste
   `slim-29600-decisions.txt` (a cote de ce script) doit etre presente, telle
   quelle, dans le `SKILL.md` allege. Une decision deplacee hors de la tete du
   skill est un signal d'alerte : verdict `DECISION ABSENTE`, exit 1.

Usage :
    python .claude/skills/proactive-coordination/check_slim_preservation.py
    python .claude/skills/proactive-coordination/check_slim_preservation.py --base origin/main
    python .claude/skills/proactive-coordination/check_slim_preservation.py --json
"""

from __future__ import annotations

import argparse
import json
import pathlib
import subprocess
import sys

SKILLS = {
    "proactive-coordination": "docs/reference/proactive-coordination-detail.md",
    "variation-protocol": "docs/reference/variation-protocol-detail.md",
}

MANIFEST_NAME = "slim-29600-decisions.txt"


def norm(line: str) -> str:
    """Normalisation de comparaison : espaces internes reduits, bordures retirees."""
    return " ".join(line.split())


def read_base(worktree: pathlib.Path, base: str, rel: str) -> list[str]:
    proc = subprocess.run(
        ["git", "-C", str(worktree), "show", f"{base}:{rel}"],
        capture_output=True,
        text=True,
        encoding="utf-8",
    )
    if proc.returncode != 0:
        raise SystemExit(f"base introuvable : {base}:{rel}")
    return proc.stdout.splitlines()


def body_lines(lines: list[str]) -> list[str]:
    """Corps du fichier, sans le frontmatter YAML."""
    if lines[:1] == ["---"]:
        for index, line in enumerate(lines[1:], start=1):
            if line == "---":
                return lines[index + 1:]
        return lines
    return lines


def check_skill(worktree: pathlib.Path, base: str, skill: str, detail_rel: str) -> dict:
    skill_rel = f".claude/skills/{skill}/SKILL.md"
    base_lines = body_lines(read_base(worktree, base, skill_rel))
    new_text = (worktree / skill_rel).read_text(encoding="utf-8")
    detail_text = (worktree / detail_rel).read_text(encoding="utf-8")

    new_norm = {norm(line) for line in new_text.splitlines() if line.strip()}
    detail_norm = {norm(line) for line in detail_text.splitlines() if line.strip()}

    lost = [
        line
        for line in base_lines
        if line.strip() and norm(line) not in new_norm and norm(line) not in detail_norm
    ]

    manifest_path = worktree / ".claude" / "skills" / skill / MANIFEST_NAME
    missing_decisions: list[str] = []
    checked_decisions = 0
    if manifest_path.exists():
        for raw in manifest_path.read_text(encoding="utf-8").splitlines():
            decision = raw.strip()
            if not decision or decision.startswith("#"):
                continue
            checked_decisions += 1
            if decision not in new_text:
                missing_decisions.append(decision)

    return {
        "skill": skill,
        "base": base,
        "base_chars": sum(len(line) + 1 for line in read_base(worktree, base, skill_rel)),
        "slim_chars": len(new_text),
        "base_lines": len([line for line in base_lines if line.strip()]),
        "lines_lost": lost,
        "decisions_checked": checked_decisions,
        "decisions_missing": missing_decisions,
    }


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--base", default="HEAD", help="reference de la version d'origine")
    parser.add_argument("--json", action="store_true", help="verdict machine")
    args = parser.parse_args()

    worktree = pathlib.Path(__file__).resolve().parents[3]
    results = [check_skill(worktree, args.base, skill, detail) for skill, detail in SKILLS.items()]

    verdict = "OK" if all(
        not item["lines_lost"] and not item["decisions_missing"] for item in results
    ) else "PERTE"

    if args.json:
        print(json.dumps({"verdict": verdict, "skills": results}, ensure_ascii=False, indent=2))
    else:
        for item in results:
            print(
                f"[{item['skill']}] base {item['base_chars']} car -> slim {item['slim_chars']} car "
                f"(-{100 * (1 - item['slim_chars'] / max(item['base_chars'], 1)):.1f} %) | "
                f"lignes de base non vides : {item['base_lines']} | "
                f"lignes perdues : {len(item['lines_lost'])} | "
                f"decisions verifiees : {item['decisions_checked']} | "
                f"decisions absentes : {len(item['decisions_missing'])}"
            )
            for line in item["lines_lost"]:
                print(f"  PERTE : {line[:160]}")
            for decision in item["decisions_missing"]:
                print(f"  DECISION ABSENTE : {decision[:160]}")
        print(f"VERDICT: {verdict}")

    return 0 if verdict == "OK" else 1


if __name__ == "__main__":
    sys.exit(main())
