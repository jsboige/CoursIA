#!/usr/bin/env python3
"""Recensement des carnets QuantConnect hors canon CPython 3.13, sur les blobs d'une ref.

Contexte : issue #33164 (residu de #23787). Le criterion de #23787 est double :
`metadata.language_info.version` croise avec la presence d'un predicat QC
(`AlgorithmImports`, `QuantBook`, `import QuantConnect`). Un carnet qui porte ce
predicat n'a pas de noyau local : il lui faut un noyau LEAN Research, donc QC Cloud
(route B) ou le Docker local (route A), chacun avec sa limite de donnees.

Ce que fait l'organe :
- il lit les carnets **sur les blobs d'une ref** (`git archive --format=tar <ref>`),
  pas sur l'arbre de travail : le recensement doit porter sur ce qui est dans le depot,
  pas dans la branche de travail ;
- il rend les trois predicats ecrits (A : kernel generique ; B : langage python ;
  angle mort : B et non A), la part a version declaree, les repartitions de versions
  du perimetre entier et du seul sous-ensemble QC ;
- il ne decide rien et ne modifie rien : c'est un instrument de mesure, sortie 0.

Usage :
    python scripts/notebook_tools/qc_canon_census.py --ref origin/main
    python scripts/notebook_tools/qc_canon_census.py --ref origin/main --json
    python scripts/notebook_tools/qc_canon_census.py --ref origin/main --root MyIA.AI.Notebooks/QuantConnect
"""
from __future__ import annotations

import argparse
import json
import subprocess
import sys
import tarfile
from collections import Counter
from pathlib import PurePosixPath

CANON_VERSION_PREFIX = "3.13"
GENERIC_KERNELS = frozenset({"python3", "python"})
EXCLUDED_DIR_PARTS = frozenset({".git", ".tmp", "_runtime", "node_modules", "__pycache__", ".venv", "venv"})

QC_PREDICATS = (
    "algorithmimports",
    "quantbook",
    "import quantconnect",
)


def _scalar(value):
    if value is None:
        return None
    if isinstance(value, (list, tuple)):
        value = value[0] if value else None
        if value is None:
            return None
    return str(value)


def _is_excluded(path: str) -> bool:
    return any(
        part.startswith("_archive") or part in EXCLUDED_DIR_PARTS
        for part in PurePosixPath(path).parts
    )


def _list_notebooks(ref: str, root: str | None) -> list[str]:
    out = subprocess.run(
        ["git", "-c", "core.quotePath=false", "ls-tree", "-r", "--name-only", ref],
        check=True,
        capture_output=True,
        text=True,
        encoding="utf-8",
    ).stdout.splitlines()
    paths = [
        p for p in out
        if p.endswith(".ipynb") and not _is_excluded(p) and (root is None or p.startswith(root))
    ]
    return sorted(paths)


def _read_blobs(ref: str, paths: list[str]) -> dict[str, str]:
    """Lit les blobs de la ref en un seul passage (`git archive` + tar en flux).

    Un `git show` par carnet coute un processus ; le tar de `git archive`
    donne exactement les memes octets (les blobs de la ref), en un seul processus.
    """
    wanted = set(paths)
    blobs: dict[str, str] = {}
    proc = subprocess.Popen(
        ["git", "archive", "--format=tar", ref],
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
    )
    assert proc.stdout is not None
    with tarfile.open(fileobj=proc.stdout, mode="r|") as archive:
        for member in archive:
            if not member.isfile() or member.name not in wanted:
                continue
            handle = archive.extractfile(member)
            if handle is None:
                continue
            blobs[member.name] = handle.read().decode("utf-8", errors="replace")
    return_code = proc.wait(timeout=300)
    stderr = ""
    if proc.stderr is not None:
        stderr = proc.stderr.read().decode("utf-8", errors="replace").strip()
    if return_code != 0:
        detail = stderr or "aucun diagnostic sur stderr"
        raise RuntimeError(
            f"git archive a echoue pour la ref {ref!r} "
            f"(code {return_code}) : {detail}"
        )
    return blobs


def _sources(doc: dict) -> str:
    return "\n".join(
        "".join(cell.get("source") or [])
        for cell in doc.get("cells") or []
        if cell.get("cell_type") == "code"
    )


def classify(path: str, doc: dict) -> dict:
    meta = doc.get("metadata") or {}
    kernelspec = meta.get("kernelspec")
    kernelspec = kernelspec if isinstance(kernelspec, dict) else {}
    language_info = meta.get("language_info")
    language_info = language_info if isinstance(language_info, dict) else {}

    kernel = _scalar(kernelspec.get("name"))
    language = _scalar(language_info.get("name"))
    version = _scalar(language_info.get("version"))

    version_absente = version is None
    hors_canon = version_absente or not version.startswith(CANON_VERSION_PREFIX)
    in_a = kernel in GENERIC_KERNELS
    in_b = bool(language) and language.startswith("python")

    sources = _sources(doc).lower()
    qc = any(pred in sources for pred in QC_PREDICATS)

    return {
        "path": path,
        "kernel": kernel,
        "language": language,
        "version": version,
        "version_absente": version_absente,
        "hors_canon": hors_canon,
        "a": in_a,
        "b": in_b,
        "angle_mort": in_b and not in_a,
        "qc": qc,
        "execution_count": sum(
            1 for cell in doc.get("cells") or []
            if cell.get("cell_type") == "code" and cell.get("execution_count") is not None
        ),
        "code_cells": sum(
            1 for cell in doc.get("cells") or [] if cell.get("cell_type") == "code"
        ),
    }


def census(ref: str, root: str | None) -> dict:
    paths = _list_notebooks(ref, root)
    blobs = _read_blobs(ref, paths)
    rows: list[dict] = []
    unreadable: list[str] = []
    for path, body in blobs.items():
        try:
            doc = json.loads(body)
        except json.JSONDecodeError:
            unreadable.append(path)
            continue
        rows.append(classify(path, doc))
    for path in paths:
        if path not in blobs:
            unreadable.append(path)

    hors = [r for r in rows if r["hors_canon"]]
    qc_hors = [r for r in hors if r["qc"]]
    versions = Counter(r["version"] or "(absente)" for r in rows)
    versions_qc = Counter(r["version"] or "(absente)" for r in qc_hors)
    kernels = Counter(r["kernel"] or "(absent)" for r in rows)
    sans_execution = sum(
        1 for r in hors if r["execution_count"] == 0 and r["code_cells"] > 0
    )
    return {
        "ref": ref,
        "root": root,
        "carnets": len(rows),
        "hors_canon": len(hors),
        "hors_canon_version_declaree": sum(1 for r in hors if not r["version_absente"]),
        "hors_canon_qc": len(qc_hors),
        "hors_canon_non_qc": len(hors) - len(qc_hors),
        "a": sum(1 for r in hors if r["a"]),
        "b": sum(1 for r in hors if r["b"]),
        "angle_mort": sum(1 for r in hors if r["angle_mort"]),
        "versions": dict(versions.most_common()),
        "versions_qc": dict(versions_qc.most_common()),
        "kernels": dict(kernels.most_common()),
        "sans_execution": sans_execution,
        "qc_sans_execution": sum(
            1 for r in qc_hors if r["execution_count"] == 0 and r["code_cells"] > 0
        ),
        "liste_qc": sorted(r["path"] for r in qc_hors),
        "liste_non_qc": sorted(r["path"] for r in hors if not r["qc"]),
        "inlisible": sorted(unreadable),
    }


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Recensement des carnets hors canon CPython 3.13 sur les blobs d'une ref."
    )
    parser.add_argument("--ref", default="origin/main", help="ref git a lire (defaut : origin/main)")
    parser.add_argument("--root", default=None, help="prefixe de perimetre (defaut : tout le depot)")
    parser.add_argument("--json", action="store_true", help="sortie JSON")
    args = parser.parse_args(argv)

    result = census(args.ref, args.root)
    if args.json:
        json.dump(result, sys.stdout, ensure_ascii=False, indent=1)
        print()
        return 0

    print(f"Census QC -- ref {args.ref} -- perimetre {args.root or '(depot)'}")
    print(f"  carnets lus                     : {result['carnets']}")
    print(f"  hors canon {CANON_VERSION_PREFIX}                 : {result['hors_canon']} "
          f"(dont {result['hors_canon_version_declaree']} a version declaree)")
    print(f"  ... exigeant QC Cloud            : {result['hors_canon_qc']}")
    print(f"  ... n'exigeant pas QC Cloud     : {result['hors_canon_non_qc']}")
    print(f"  predicat A / B / angle mort     : {result['a']} / {result['b']} / {result['angle_mort']}")
    print(f"  hors canon sans execution       : {result['sans_execution']}")
    print(f"  ... dont sous-ensemble QC        : {result['qc_sans_execution']}")
    print("  versions QC :")
    for version, count in result["versions_qc"].items():
        print(f"    {version:16s} {count}")
    print("  versions (perimetre entier) :")
    for version, count in list(result["versions"].items())[:10]:
        print(f"    {version:16s} {count}")
    print("  kernels :")
    for kernel, count in list(result["kernels"].items())[:10]:
        print(f"    {kernel:16s} {count}")
    if result["inlisible"]:
        print(f"  illisibles : {len(result['inlisible'])}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
