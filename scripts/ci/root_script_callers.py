"""Mesurer les références du dépôt vers les scripts à la racine de ``scripts/``.

Issue #25366 T3 : le plafond de la racine est fixé, mais chaque script restant
doit encore avoir un appelant établi. Cet outil recense des indices statiques,
reproductibles et bornés ; une absence de référence ne prouve pas qu'un script
est mort.

L'analyse couvre les fichiers texte suivis par Git. Elle distingue les
références des formes ressemblant à des commandes d'invocation ; les imports
dynamiques, commandes générées, planificateurs externes et fichiers non suivis
ne peuvent pas être établis par cette mesure.
"""
from __future__ import annotations

import argparse
import json
import re
import subprocess
import sys
from collections import Counter
from pathlib import Path
from typing import Any

TEST_PATH_PARTS = {"test", "tests", "testing"}
INVOCATION_HINT = re.compile(
    r"(?:\bpython(?:[0-9.]*)\s+|\bsys\.executable\b|"
    r"\bsubprocess\.(?:run|Popen|call)\b|\bProcessStartInfo\b|"
    r"\bentry\s*:)",
    re.IGNORECASE,
)


def _git(root: Path, *args: str) -> bytes:
    """Renvoyer la sortie de Git ou lever une erreur avec son diagnostic."""
    result = subprocess.run(
        ["git", "-C", str(root), "-c", "core.quotePath=false", *args],
        check=False,
        capture_output=True,
    )
    if result.returncode:
        diagnostic = result.stderr.decode("utf-8", errors="replace").strip()
        raise RuntimeError(f"git {' '.join(args)} failed: {diagnostic}")
    return result.stdout


def _git_grep(root: Path, pattern: str) -> list[str]:
    """Chercher une fois les fichiers suivis ; le code 1 signifie zéro résultat."""
    result = subprocess.run(
        [
            "git", "-C", str(root), "-c", "core.quotePath=false",
            "grep", "-n", "-I", "-E", pattern, "--", ".",
            ":!scripts/ci/root_script_callers.py",
            ":!scripts/ci/root_script_callers.json",
        ],
        check=False,
        capture_output=True,
    )
    if result.returncode not in {0, 1}:
        diagnostic = result.stderr.decode("utf-8", errors="replace").strip()
        raise RuntimeError(f"git grep failed: {diagnostic}")
    return result.stdout.decode("utf-8", errors="replace").splitlines()


def _tracked_paths(root: Path) -> list[str]:
    """Lister les chemins suivis au format POSIX, y compris les ajouts indexés."""
    raw = _git(root, "ls-files", "-z")
    return [path.decode("utf-8", errors="surrogateescape") for path in raw.split(b"\0") if path]


def _root_scripts(paths: list[str]) -> list[str]:
    """Renvoyer les fichiers Python suivis directement sous ``scripts/``."""
    return sorted(
        path for path in paths
        if path.startswith("scripts/")
        and "/" not in path[len("scripts/"):]
        and path.lower().endswith(".py")
    )


def _surface(path: str) -> str:
    """Classer la surface où apparaît une référence, sans prétendre qu'elle s'exécute."""
    parts = set(path.lower().split("/"))
    if parts.intersection(TEST_PATH_PARTS) or Path(path).name.lower().startswith("test_"):
        return "test"
    if path.startswith(".github/workflows/"):
        return "workflow"
    if path == ".pre-commit-config.yaml":
        return "pre-commit"
    suffix = Path(path).suffix.lower()
    if suffix in {".bat", ".cmd", ".ps1", ".sh", ".xml"}:
        return "launcher-or-scheduler"
    if suffix in {".yml", ".yaml", ".toml", ".json"}:
        return "configuration"
    if suffix == ".py":
        return "python-source"
    if suffix == ".md" or path.startswith("docs/"):
        return "documentation"
    return "other-text"


def measure(root: Path, examples_per_script: int = 8) -> dict[str, Any]:
    """Mesurer les références explicites et par nom de base aux scripts racine suivis.

    ``invocation_candidates`` désigne des références de forme exécutable ou de
    configuration. Ce sont des pistes à vérifier, pas une preuve d'atteignabilité
    ni d'utilisation à l'exécution.
    """
    root = root.resolve()
    paths = _tracked_paths(root)
    scripts = _root_scripts(paths)
    entries: dict[str, dict[str, Any]] = {
        path: {
            "path": path,
            "reference_count": 0,
            "invocation_candidate_count": 0,
            "surfaces": Counter(),
            "examples": [],
        }
        for path in scripts
    }
    by_basename: dict[str, list[str]] = {}
    for script in scripts:
        by_basename.setdefault(Path(script).name, []).append(script)
    names_pattern = "|".join(
        re.escape(name) for name in sorted(by_basename, key=len, reverse=True)
    )
    matcher = re.compile(
        r"(?<![A-Za-z0-9_])(?P<name>" + names_pattern + r")(?![A-Za-z0-9_])"
    )
    grep_pattern = r"(^|[^[:alnum:]_])(" + names_pattern + r")([^[:alnum:]_]|$)"
    try:
        matches = _git_grep(root, grep_pattern)
    except RuntimeError as exc:
        raise RuntimeError(f"cannot scan tracked text files: {exc}") from exc

    for result_line in matches:
        relpath, raw_line_number, line = result_line.split(":", 2)
        line_number = int(raw_line_number)
        surface = _surface(relpath)
        names = {match.group("name") for match in matcher.finditer(line)}
        for name in names:
            for script in by_basename[name]:
                row = entries[script]
                explicit = script in line.replace("\\", "/")
                row["reference_count"] += 1
                row["surfaces"][surface] += 1
                invocation_candidate = (
                    surface in {
                        "workflow", "pre-commit", "launcher-or-scheduler",
                        "configuration", "python-source",
                    }
                    and bool(INVOCATION_HINT.search(line))
                    and explicit
                )
                if invocation_candidate:
                    row["invocation_candidate_count"] += 1
                if len(row["examples"]) < examples_per_script:
                    row["examples"].append({
                        "source": relpath,
                        "line": line_number,
                        "match": "explicit-root-path" if explicit else "basename-only",
                        "surface": surface,
                        "invocation_shaped": invocation_candidate,
                    })

    for row in entries.values():
        row["surfaces"] = dict(sorted(row["surfaces"].items()))
        row["examples_truncated"] = row["reference_count"] > len(row["examples"])
        if row["invocation_candidate_count"]:
            row["static_status"] = "invocation-candidate"
        elif row["reference_count"]:
            row["static_status"] = "reference-only"
        else:
            row["static_status"] = "no-static-reference"

    revision_result = subprocess.run(
        ["git", "-C", str(root), "rev-parse", "--verify", "HEAD"],
        check=False,
        capture_output=True,
    )
    revision = (
        revision_result.stdout.decode("utf-8", errors="replace").strip()
        if revision_result.returncode == 0
        else "UNCOMMITTED"
    )
    statuses = Counter(row["static_status"] for row in entries.values())
    return {
        "schema_version": 1,
        "source_revision": revision,
        "tracked_root_python_scripts": len(scripts),
        "limitations": [
            "Une correspondance textuelle statique ne prouve pas qu'une commande s'exécute.",
            "L'absence de correspondance ne prouve pas qu'un script est mort.",
            "Les imports dynamiques, commandes générées, planificateurs externes et fichiers non suivis sont hors couverture.",
            "Les exemples sont plafonnés par script ; les comptes couvrent toute l'analyse.",
        ],
        "summary": dict(sorted(statuses.items())),
        "scripts": list(entries.values()),
    }


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo-root", type=Path, default=Path(__file__).resolve().parents[2])
    parser.add_argument("--examples-per-script", type=int, default=8)
    parser.add_argument("--output", type=Path, help="écrire le JSON dans ce fichier plutôt que sur stdout")
    args = parser.parse_args(argv)
    if args.examples_per_script < 0:
        parser.error("--examples-per-script must be non-negative")
    try:
        result = measure(args.repo_root, args.examples_per_script)
    except (OSError, RuntimeError) as exc:
        print(f"root-script-callers : mesure impossible : {exc}", file=sys.stderr)
        return 2
    rendered = json.dumps(result, ensure_ascii=False, indent=2) + "\n"
    if args.output:
        destination = (
            args.output if args.output.is_absolute()
            else args.repo_root.resolve() / args.output
        )
        destination.parent.mkdir(parents=True, exist_ok=True)
        destination.write_text(rendered, encoding="utf-8")
        print(f"root-script-callers : fichier écrit : {destination}")
    else:
        sys.stdout.write(rendered)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
