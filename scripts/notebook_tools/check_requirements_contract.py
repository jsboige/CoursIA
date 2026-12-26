#!/usr/bin/env python3
"""Garde de coherence entre le contrat de dependances et l'execution commitee.

Chaque carnet Python peut porter un fichier requirements jumeau, nomme
suivant la convention `<Carnet>-requirements.txt`. Ce fichier **enregistre**
l'environnement d'execution ; il ne doit pas **contraindre** l'API
utilisee. Deux incoherences sont donc detectees ici :

  - `execute` : la version **reellement affichee par le carnet commite**
    (temoin de la cellule 1) viole une borne declaree dans le fichier
    requirements jumeau ;
  - `record` : la version **enregistree dans l'en-tete** du fichier
    requirements viole elle-meme une borne declaree dans ce meme fichier.

Cas fondateur (mesure sur `origin/main`, 23141 fichiers) : **1 seul**
carnet incoherent -- `KNOTS-06-Empilements-Cercles-Python`, dont le
contrat portait `numpy>=1.24,<2.0` alors que l'execution enregistree est
numpy 2.5.2. La transition numpy de ce carnet etait accidentelle
(commit `efe2b88af8`, enrichissement #30977 qui a re-execute le carnet
sans relire son contrat).

La lecture est **statique** : aucune execution de carnet n'est lancee.
Les versions observees sont lues dans les sorties **commitees**.

Usage :
    python scripts/notebook_tools/check_requirements_contract.py
    python scripts/notebook_tools/check_requirements_contract.py --json
    python scripts/notebook_tools/check_requirements_contract.py <chemin> [...]
"""

from __future__ import annotations

import argparse
import json
import os
import re
import sys
from dataclasses import dataclass, field
from pathlib import Path
from typing import Iterable, Iterator, Sequence

# Racine des carnets, relatif a la racine du depot.
NOTEBOOKS_DIR = "MyIA.AI.Notebooks"

# Suffixe du fichier requirements jumeau d'un carnet.
REQUIREMENTS_SUFFIX = "-requirements.txt"

# Une pin : nom de paquet suivi d'une ou plusieurs bornes.
PIN_RE = re.compile(
    r"^([A-Za-z][A-Za-z0-9_.-]*)"
    r"\s*((?:[<>=~!]=?|[<>]=?)\s*[0-9][0-9A-Za-z.*+-]*"
    r"(?:\s*,\s*(?:[<>=~!]=?|[<>]=?)\s*[0-9][0-9A-Za-z.*+-]*)*)"
)

# Une borne simple : operateur + version.
BOUND_RE = re.compile(r"(<=|>=|==|!=|<|>|=)\s*([0-9][0-9A-Za-z.*+-]*)")

# Une paire "paquet version" (temoin affiche dans les sorties).
PAIR_RE = re.compile(r"([A-Za-z][A-Za-z0-9_.-]*)\s+(\d+\.\d+(?:\.\d+)?(?:[a-z]+\d*)?)")

# En-tete des versions enregistrees.
RECORDED_HEADER_RE = re.compile(
    r"[Vv]ersions?\s+de\s+l['’]ex[eé]cution[^:]*:\s*(.+)"
)

# Nombre de cellules code inspectees pour la recherche du temoin.
WITNESS_CELL_LIMIT = 6


@dataclass(frozen=True)
class Bound:
    """Une borne d'une pin : operateur et version."""

    operator: str
    version: str

    def render(self) -> str:
        """Rendu lisible de la borne."""
        return f"{self.operator}{self.version}"


@dataclass
class Finding:
    """Une incoherence detectee entre contrat et execution."""

    notebook: str
    requirements: str
    package: str
    version: str
    bounds: list[Bound] = field(default_factory=list)
    source: str = "execute"

    def to_dict(self) -> dict[str, object]:
        """Serialisation JSON de l'ecart."""
        return {
            "notebook": self.notebook,
            "requirements": self.requirements,
            "package": self.package,
            "version": self.version,
            "bounds": [b.render() for b in self.bounds],
            "source": self.source,
        }


def version_tuple(version: str) -> tuple[int, ...] | None:
    """Version en tuple d'entiers, ou None si illisible."""
    core = re.match(r"^(\d+)(?:\.(\d+))?(?:\.(\d+))?", version)
    if not core:
        return None
    return tuple(int(part) if part else 0 for part in core.groups())


def _match_prefix(version: str, bound: str) -> bool:
    """Une version satisfait-elle un motif `1.24.*` ?"""
    if not bound.endswith(".*"):
        return False
    prefix = bound[:-2]
    return version == prefix or version.startswith(prefix + ".")


def _satisfies_one(version: str, bound: Bound) -> bool | None:
    """Une version satisfait-elle UNE borne ? None si la comparaison est impossible."""
    if bound.version.endswith(".*"):
        if bound.operator in ("==", "="):
            return _match_prefix(version, bound.version)
        return None
    vt = version_tuple(version)
    bt = version_tuple(bound.version)
    if vt is None or bt is None:
        return None
    if bound.operator == ">=":
        return vt >= bt
    if bound.operator == ">":
        return vt > bt
    if bound.operator == "<=":
        return vt <= bt
    if bound.operator == "<":
        return vt < bt
    if bound.operator in ("==", "="):
        return vt == bt
    if bound.operator == "!=":
        return vt != bt
    if bound.operator == "~=":
        # `~=X.Y.Z` -> `>=X.Y.Z` et `<X.(Y+1)` ; `~=X.Y` -> `>=X.Y` et `<X.(Y+1)`.
        parts = bt
        if len(parts) >= 2:
            upper = (parts[0], parts[1] + 1)
            return vt >= bt and vt < upper
        return vt >= bt
    return None


def satisfies(version: str, bounds: Sequence[Bound]) -> bool | None:
    """La version satisfait-elle TOUTES les bornes ? None si indecidable."""
    result: bool | None = True
    for bound in bounds:
        ok = _satisfies_one(version, bound)
        if ok is None:
            continue
        result = result and ok
    return result


def parse_pins(text: str) -> dict[str, list[Bound]]:
    """Distribution -> pins par paquet, borne par borne (une pin peut etre composee)."""
    pins: dict[str, list[Bound]] = {}
    for raw in text.splitlines():
        line = raw.split("#", 1)[0].strip()
        if not line or line.startswith("-"):
            continue
        match = PIN_RE.match(line)
        if not match:
            continue
        bounds = [Bound(op, ver) for op, ver in BOUND_RE.findall(match.group(2))]
        if bounds:
            pins.setdefault(match.group(1).lower(), []).extend(bounds)
    return pins


def parse_recorded(text: str) -> dict[str, set[str]]:
    """Versions citees dans l'en-tete du fichier requirements."""
    recorded: dict[str, set[str]] = {}
    header = "\n".join(
        line for line in text.splitlines() if line.strip().startswith("#")
    )
    match = RECORDED_HEADER_RE.search(header)
    if match:
        for package, version in PAIR_RE.findall(match.group(1)):
            recorded.setdefault(package.lower(), set()).add(version)
    return recorded


def observed_versions(notebook: dict) -> dict[str, set[str]]:
    """Versions affichees par les sorties commitees des premieres cellules code."""
    observed: dict[str, set[str]] = {}
    for cell in notebook.get("cells", [])[:WITNESS_CELL_LIMIT]:
        if cell.get("cell_type") != "code":
            continue
        for output in cell.get("outputs", []):
            text = "".join(output.get("text", []))
            if not text:
                data = output.get("data") or {}
                text = "".join(data.get("text/plain", []))
            for package, version in PAIR_RE.findall(text):
                observed.setdefault(package.lower(), set()).add(version)
    return observed


def sibling_requirements(notebook: Path) -> Path | None:
    """Fichier requirements jumeau d'un carnet, s'il existe."""
    candidate = notebook.with_name(notebook.stem + REQUIREMENTS_SUFFIX)
    return candidate if candidate.is_file() else None


def check_notebook(notebook: Path, root: Path) -> list[Finding]:
    """Incoherences d'un carnet, contrat jumeau compris."""
    requirements = sibling_requirements(notebook)
    if requirements is None:
        return []
    try:
        notebook_data = json.loads(notebook.read_text(encoding="utf-8"))
        requirements_text = requirements.read_text(encoding="utf-8")
    except (OSError, ValueError):
        return []

    pins = parse_pins(requirements_text)
    if not pins:
        return []

    findings: list[Finding] = []
    rel_nb = notebook.relative_to(root).as_posix()
    rel_req = requirements.relative_to(root).as_posix()

    def report(package: str, version: str, bounds: list[Bound], source: str) -> None:
        findings.append(
            Finding(
                notebook=rel_nb,
                requirements=rel_req,
                package=package,
                version=version,
                bounds=bounds,
                source=source,
            )
        )

    recorded = parse_recorded(requirements_text)
    for package, bounds in pins.items():
        for version in sorted(recorded.get(package, ())):
            if satisfies(version, bounds) is False:
                report(package, version, bounds, "record")

    observed = observed_versions(notebook_data)
    for package, bounds in pins.items():
        for version in sorted(observed.get(package, ())):
            if satisfies(version, bounds) is False:
                report(package, version, bounds, "execute")

    return findings


def iter_notebooks(root: Path) -> Iterator[Path]:
    """Carnets Python du depot, dans un ordre stable."""
    notebooks_root = root / NOTEBOOKS_DIR
    if not notebooks_root.is_dir():
        return
    for dirpath, _dirnames, filenames in os.walk(notebooks_root):
        for filename in sorted(filenames):
            if filename.endswith(".ipynb"):
                yield Path(dirpath) / filename


def resolve_targets(root: Path, paths: Sequence[str]) -> list[Path]:
    """Carnets a inspecter : chemins explicites, ou tous les carnets du depot.

    Un chemin peut designer un carnet (`.ipynb`) ou un fichier
    requirements jumeau ; dans le second cas, le carnet correspondant est
    deduit (une PR qui change un contrat doit voir le carnet vise).
    """
    if not paths:
        return sorted(iter_notebooks(root))
    targets: set[Path] = set()
    for raw in paths:
        candidate = Path(raw)
        if not candidate.is_absolute():
            candidate = root / candidate
        if not candidate.exists():
            continue
        if candidate.suffix == ".ipynb":
            targets.add(candidate)
            continue
        if candidate.name.endswith(REQUIREMENTS_SUFFIX):
            stem = candidate.name[: -len(REQUIREMENTS_SUFFIX)]
            notebook = candidate.with_name(stem + ".ipynb")
            if notebook.is_file():
                targets.add(notebook)
    return sorted(targets)


def run(root: Path, paths: Sequence[str]) -> dict[str, object]:
    """Verdict complet : ecarts, comptes, cibles inspectees."""
    targets = resolve_targets(root, paths)
    findings: list[Finding] = []
    for notebook in targets:
        findings.extend(check_notebook(notebook, root))
    return {
        "findings": [f.to_dict() for f in findings],
        "notebooks_scanned": len(targets),
        "requirements_scanned": sum(
            1 for nb in targets if sibling_requirements(nb) is not None
        ),
    }


def render_text(report: dict[str, object]) -> str:
    """Rendu lisible du verdict."""
    findings = report.get("findings") or []
    lines: list[str] = []
    if not findings:
        lines.append(
            "Contrat de dependances coherent : "
            f"{report['notebooks_scanned']} carnet(s) inspecte(s), 0 ecart."
        )
        return "\n".join(lines)
    for finding in findings:  # type: ignore[union-attr]
        bounds = ", ".join(finding["bounds"])  # type: ignore[index]
        lines.append(
            f"{finding['notebook']} : {finding['package']} {finding['version']} "  # type: ignore[index]
            f"viole [{bounds}] ({finding['source']})"  # type: ignore[index]
        )
        lines.append(f"    contrat : {finding['requirements']}")  # type: ignore[index]
    lines.append(f"{len(findings)} ecart(s) de coherence contrat / execution.")
    return "\n".join(lines)


def main(argv: Iterable[str] | None = None) -> int:
    """Point d'entree : 0 = coherent, 1 = ecart(s), 2 = usage invalide."""
    parser = argparse.ArgumentParser(
        description=(
            "Detecte les carnets dont le contrat de dependances jumeau "
            "contredit l'execution enregistree."
        )
    )
    parser.add_argument(
        "paths",
        nargs="*",
        help=(
            "Carnets (ou fichiers requirements jumeaux) a inspecter. "
            "Sans argument : tous les carnets du depot."
        ),
    )
    parser.add_argument(
        "--root",
        default=".",
        help="Racine du depot (defaut : repertoire courant).",
    )
    parser.add_argument(
        "--paths-file",
        default=None,
        help=(
            "Fichier listant les chemins a inspecter, un par ligne "
            "(liste de `git diff --name-only`). Ajoute aux arguments "
            "positionnels."
        ),
    )
    parser.add_argument(
        "--json",
        action="store_true",
        help="Sortie JSON (source de verite pour l'integration CI).",
    )
    args = parser.parse_args(list(argv) if argv is not None else None)

    root = Path(args.root).resolve()
    if not root.is_dir():
        print(f"racine introuvable : {root}", file=sys.stderr)
        return 2

    paths = list(args.paths)
    if args.paths_file:
        list_file = Path(args.paths_file)
        if list_file.is_file():
            paths.extend(
                line.strip()
                for line in list_file.read_text(encoding="utf-8").splitlines()
                if line.strip()
            )
    report = run(root, paths)
    if args.json:
        print(json.dumps(report, indent=2, ensure_ascii=False))
    else:
        print(render_text(report))
    return 1 if report["findings"] else 0


if __name__ == "__main__":
    sys.exit(main())
