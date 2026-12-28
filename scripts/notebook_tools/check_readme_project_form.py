#!/usr/bin/env python3
"""Mesure la forme des README de projet QuantConnect, sans rien modifier.

Usage: python scripts/notebook_tools/check_readme_project_form.py --base-ref
       origin/main [--head-ref <ref>] [--paths <README.md|dossier> ...] [--json]

Decision du mainteneur (issue #3973, 2026-12-18) : les dossiers de projet
QuantConnect -- ceux qui portent la paire `quantbook.ipynb` +
`research.ipynb`, deux roles et non une progression numerotee -- sortent du
perimetre des series par un predicat de chemin etroit et teste
(`readme_project_scope.py`). En face, cet organe leur donne un contrat de
forme propre aux README de projet :

P1 -- marqueurs de section : au moins trois des cinq marqueurs suivants
(description, execution, inventaire, sources, mesures) sont presents, sur
des motifs FR et EN insensibles a la casse ;
P2 -- invariant de couverture : chaque carnet present directement dans le
dossier du README est cite par le README (nom de fichier ou lien relatif).

Modes. `--base-ref` est obligatoire : le code de sortie ne sanctionne que
les ecarts ajoutes depuis cette base (le backlog preexistant reste inerte).
Sans `--paths`, l'organe inspecte tous les README de projet de la reference
de tete -- `--head-ref origin/main` lit l'arbre du commit, l'absence de
`--head-ref` lit le worktree. C'est le mode recensement :
`--base-ref origin/main --head-ref origin/main` compte l'etat courant sans
rien sanctionner (delta vide par construction). `--paths` restreint
l'inspection a un dossier ou a un README ; un chemin hors du perimetre de
projet est ecarte.

L'organe mesure et signale ; il ne repare pas le residu (voir
`docs/reference/contrat-readme-projet.md`).
"""
from __future__ import annotations

import argparse
import json
import re
import subprocess
import sys
from pathlib import Path

_TOOLS_DIR = Path(__file__).resolve().parent
if str(_TOOLS_DIR) not in sys.path:
    sys.path.insert(0, str(_TOOLS_DIR))

from readme_project_scope import PROJECT_ROOTS, is_project_readme  # noqa: E402

ROOT = Path(__file__).resolve().parents[2]
MARKERS = (
    ("description", re.compile(
        r"^#{1,6}\s+(Description|Présentation|Objectifs?|Overview|Vue d'ensemble|Résumé)\b",
        re.I | re.M)),
    ("execution", re.compile(
        r"^#{1,6}\s+(Comment exécuter|How to Run|Exécution|Lancer|Utilisation|Getting Started)\b",
        re.I | re.M)),
    ("inventaire", re.compile(
        r"^#{1,6}\s+(Fichiers|Files|Contenu|Structure|Arborescence)\b",
        re.I | re.M)),
    ("sources", re.compile(
        r"^#{1,6}\s+(Références|References|Sources|Liens)\b",
        re.I | re.M)),
    ("mesures", re.compile(
        r"^#{1,6}\s+(Métriques de backtest|Backtest Metrics|Performance|Résultats|Mesures?)\b",
        re.I | re.M)),
)
MIN_MARKERS = 3


def inspect_text(path: str, text: str, notebooks: tuple[str, ...] | list[str] = ()) -> dict:
    """Applique P1 (marqueurs) et P2 (couverture) a un README de projet."""
    found = [name for name, pattern in MARKERS if pattern.search(text)]
    missing = [name for name, _ in MARKERS if name not in found]
    uncovered = sorted(name for name in notebooks if name not in text)
    return {
        "path": path,
        "conforming": len(found) >= MIN_MARKERS and not uncovered,
        "missing": missing,
        "uncovered": uncovered,
    }


def _gaps(item: dict) -> set[str]:
    """Ecarts d'un resultat, sous forme de jetons comparables entre deux refs."""
    return set(item["missing"]) | set(item["uncovered"])


def _git(*args: str) -> str:
    # `core.quotePath=false` : les chemins non ASCII sortent citables, pas
    # echappes en octal -- contrat du linteur `quote_path_lint.py` (#30957).
    proc = subprocess.run(["git", "-c", "core.quotePath=false", *args], cwd=ROOT, text=True,
                          encoding="utf-8", errors="replace", capture_output=True)
    if proc.returncode:
        raise ValueError(proc.stderr.strip() or f"git {' '.join(args)} a échoué")
    return proc.stdout


def _read_many(ref: str, paths: list[str]) -> dict[str, str | None]:
    """Lit plusieurs fichiers d'un meme commit en un seul `git cat-file --batch`."""
    if not paths:
        return {}
    payload = "".join(f"{ref}:{path}\n" for path in paths).encode("utf-8")
    proc = subprocess.run(["git", "cat-file", "--batch"], cwd=ROOT,
                          input=payload, capture_output=True)
    if proc.returncode:
        raise ValueError(proc.stderr.decode("utf-8", errors="replace").strip()
                         or "git cat-file --batch a échoué")
    data = proc.stdout
    texts: dict[str, str | None] = {}
    pos = 0
    for path in paths:
        newline = data.find(b"\n", pos)
        if newline < 0:
            raise ValueError("sortie git cat-file --batch tronquée")
        header = data[pos:newline].decode("utf-8", errors="replace")
        pos = newline + 1
        if header.endswith(" missing"):
            texts[path] = None
            continue
        try:
            size = int(header.rsplit(" ", 1)[1])
        except (IndexError, ValueError) as exc:
            raise ValueError(f"en-tête git cat-file illisible : {header}") from exc
        texts[path] = data[pos:pos + size].decode("utf-8", errors="replace")
        pos += size + 1
    return texts


def _project_readmes_at(ref: str | None, worktree: bool = False) -> dict[str, dict]:
    """Recense les README de projet d'une reference (ou du worktree)."""
    if worktree:
        result: dict[str, dict] = {}
        for root in PROJECT_ROOTS:
            base = ROOT / root
            if not base.is_dir():
                continue
            for path in sorted(base.rglob("README.md")):
                rel = path.relative_to(ROOT).as_posix()
                if not is_project_readme(rel):
                    continue
                notebooks = sorted(n.name for n in path.parent.glob("*.ipynb"))
                result[rel] = inspect_text(
                    rel, path.read_text(encoding="utf-8", errors="replace"), notebooks)
        return result
    assert ref
    paths = _git("-c", "core.quotepath=false", "ls-tree", "-r", "--name-only", ref,
                 "--", *PROJECT_ROOTS).splitlines()
    notebooks_by_folder: dict[str, set[str]] = {}
    for path in paths:
        if path.endswith(".ipynb"):
            folder, _, name = path.rpartition("/")
            notebooks_by_folder.setdefault(folder, set()).add(name)
    readmes = sorted(path for path in paths if is_project_readme(path))
    texts = _read_many(ref, readmes)
    result = {}
    for path in readmes:
        folder = path.rsplit("/", 1)[0]
        result[path] = inspect_text(
            path, texts.get(path) or "",
            sorted(notebooks_by_folder.get(folder, ())))
    return result


def _delta(base_ref: str, head_ref: str | None, scope: list[str] | None = None) -> list[dict]:
    # Compare violation details for changed project READMEs only; untouched backlog is inert.
    head = _project_readmes_at(head_ref) if head_ref else _project_readmes_at(None, worktree=True)
    base = _project_readmes_at(base_ref)
    diff_args = (base_ref, head_ref) if head_ref else (base_ref,)
    changed = set(_git("diff", "--name-only", *diff_args, "--", *PROJECT_ROOTS).splitlines())
    rename_map: dict[str, str] = {}
    for line in _git("diff", "--find-renames", "--name-status", *diff_args,
                     "--", *PROJECT_ROOTS).splitlines():
        parts = line.split("\t")
        if len(parts) == 3 and parts[0].startswith("R") and parts[1].endswith("/README.md"):
            rename_map[parts[1]] = parts[2]
    if rename_map:
        base = {rename_map.get(path, path): value for path, value in base.items()}
    affected = {p for p in set(base) | set(head)
                if p in changed or p.rsplit("/", 1)[0] in {x.rsplit("/", 1)[0] for x in changed}}
    if scope:
        affected = {path for path in affected if _in_scope(path, scope)}
    findings = []
    for path in sorted(affected):
        if not is_project_readme(path):
            continue
        before, after = base.get(path), head.get(path)
        if not after:
            continue
        if after["conforming"]:
            continue
        prior = _gaps(before) if before else set()
        current = _gaps(after)
        introduced = current - prior
        if introduced:
            finding = dict(after)
            finding["introduced"] = sorted(introduced)
            findings.append(finding)
    return findings


def _in_scope(path: str, scope: list[str]) -> bool:
    for raw in scope:
        p = Path(raw)
        item = (p.relative_to(ROOT).as_posix() if p.is_absolute() else p.as_posix()).rstrip("/")
        if path == item or path.startswith(item + "/"):
            return True
    return False


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--paths", nargs="+", help="README.md / dossiers à inspecter")
    parser.add_argument("--json", action="store_true", help="Sortie JSON")
    parser.add_argument("--base-ref", required=True,
                        help="Référence Git de base pour le mode delta obligatoire")
    parser.add_argument("--head-ref", help="Référence Git de tête (défaut: worktree courant)")
    args = parser.parse_args(argv)
    try:
        if args.paths and args.head_ref:
            results = [item for path, item in _project_readmes_at(args.head_ref).items()
                       if _in_scope(path, args.paths)]
        elif args.paths:
            results = []
            for raw in args.paths:
                p = Path(raw)
                if not p.is_absolute():
                    p = ROOT / p
                if p.is_dir():
                    for readme in sorted(p.rglob("README.md")):
                        rel = readme.relative_to(ROOT).as_posix()
                        if not is_project_readme(rel):
                            continue
                        notebooks = sorted(n.name for n in readme.parent.glob("*.ipynb"))
                        results.append(inspect_text(
                            rel, readme.read_text(encoding="utf-8", errors="replace"), notebooks))
                else:
                    rel = p.relative_to(ROOT).as_posix()
                    if not is_project_readme(rel):
                        continue
                    notebooks = sorted(n.name for n in p.parent.glob("*.ipynb"))
                    results.append(inspect_text(
                        rel, p.read_text(encoding="utf-8", errors="replace"), notebooks))
        else:
            results = list(_project_readmes_at(args.head_ref, worktree=not args.head_ref).values())
        findings = _delta(args.base_ref, args.head_ref, args.paths)
    except (OSError, ValueError, subprocess.SubprocessError) as exc:
        print(f"ERREUR: {exc}", file=sys.stderr)
        return 2
    if args.json:
        print(json.dumps({"results": results, "delta": findings}, ensure_ascii=False, indent=2))
    else:
        for item in sorted(results, key=lambda x: x["path"]):
            print(f"{'OK' if item['conforming'] else 'NON CONFORME'} {item['path']}"
                  + (f" — marqueurs manquants: {', '.join(item['missing'])}" if item["missing"] else "")
                  + (f" — carnets non cités: {', '.join(item['uncovered'])}" if item["uncovered"] else ""))
        print(f"README de projet: {len(results)} ; conformes: {sum(x['conforming'] for x in results)} ; non conformes: {sum(not x['conforming'] for x in results)}")
        print(f"Dégradations dans la PR: {len(findings)}")
    return 1 if findings else 0


if __name__ == "__main__":
    raise SystemExit(main())
