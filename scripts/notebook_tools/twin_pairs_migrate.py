"""Migration du registre de jumeaux `twin_pairs.d/` de la forme plate vers
la forme miroir de l'arborescence des carnets (#31742, tranche 2).

Mandat du 12/12 sur #28070 : le registre passe de

    twin_pairs.d/<paire>.yaml        + twin_pairs.d/<paire>/NNNN-*.yaml
    twin_pairs.d/<famille>/<paire>.yaml + twin_pairs.d/<famille>/<paire>/NNNN-*.yaml

La migration ne deplace que des chemins : **aucun octet de fiche n'est
modifie** (git mv preserve le blob). Le descripteur et son dossier d'audits
adjacent voyagent ensemble, l'invariant « le dossier d'audits est adjacent a
son descripteur » etant preserve aux deux dispositions.

Regle de destination (deux etages, verifiee sur les 603 fiches) :

1. le champ `family` de la fiche designe un repertoire sous
   `MyIA.AI.Notebooks/`  ->  destination = `family` ;
2. sinon le repertoire parent du carnet (`python:` / `csharp:` / `rust:`,
   prefixe `MyIA.AI.Notebooks/` retire)  ->  destination = ce parent ;
3. sinon la fiche est refusee (aucune destination), signalee sans etre
   deplacee.

Les chemins sont normalises en slashes avant (`\\` -> `/`) : certains carnets
sont declares avec des backslashes Windows, ce qui produirait des destinations
distinctes a tort.

Rejouable : une fiche deja a sa destination est ignoree. `--dry-run` (defaut)
ne deplace rien ; `--apply` execute les `git mv`.
"""
from __future__ import annotations

import argparse
import re
import subprocess
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from twin_pairs_layout import discover_fiches, invalidate_descriptor_cache

REPO_ROOT = Path(__file__).resolve().parent.parent.parent
REGISTRY = REPO_ROOT / "scripts" / "notebook_tools" / "twin_pairs.d"
MYIA = REPO_ROOT / "MyIA.AI.Notebooks"

_FICHE_FIELD = re.compile(r"^\s*(family|python|csharp|rust):\s*(.+?)\s*$")


def _norm(value: str) -> str:
    """Normalise un chemin declare en slashes avant."""
    return value.replace("\\", "/").strip().strip("\"'")


def _read_fiche(path: Path) -> tuple[str | None, list[str]]:
    """Extrait `family` et les chemins de carnets d'une fiche (lecture legere,
    sans dependance YAML : seuls comptent `family` et les cotes de carnet)."""
    family: str | None = None
    notebooks: list[str] = []
    for line in path.read_text(encoding="utf-8").splitlines():
        match = _FICHE_FIELD.match(line)
        if not match:
            continue
        key, value = match.group(1), _norm(match.group(2))
        if key == "family":
            if family is None:
                family = value
        else:
            notebooks.append(value)
    return family, notebooks


def _notebook_parent(notebooks: list[str]) -> str | None:
    """Repertoire parent du premier carnet sous `MyIA.AI.Notebooks/`."""
    prefix = "MyIA.AI.Notebooks/"
    for notebook in notebooks:
        if not notebook.startswith(prefix):
            continue
        relative = notebook[len(prefix):]
        if "/" in relative:
            parent = relative.rsplit("/", 1)[0]
            if parent:
                return parent
    return None


def destination_for(family: str | None, notebooks: list[str]) -> str | None:
    """Destination miroir d'une fiche (regle a deux etages), ou None si refusee.

    Etage 1 : le champ `family` s'il designe un repertoire reel sous
    `MyIA.AI.Notebooks/`. Etage 2 : le repertoire parent du carnet. Etage 3 :
    refusal (aucune destination).
    """
    if family and (MYIA / family).is_dir():
        return family
    parent = _notebook_parent(notebooks)
    if parent:
        return parent
    return None


def _git_mv(source: Path, target: Path) -> None:
    """Deplace un fichier ou un dossier suivi par git (blob preserve)."""
    target.parent.mkdir(parents=True, exist_ok=True)
    result = subprocess.run(
        ["git", "mv", str(source), str(target)],
        cwd=REPO_ROOT,
        capture_output=True,
        text=True,
        encoding="utf-8",
        errors="replace",
    )
    if result.returncode != 0:
        raise RuntimeError(f"git mv {source} -> {target} : {result.stderr.strip()}")


def migrate(apply: bool) -> int:
    """Deplace les fiches plates vers leur destination miroir. Rend le nombre
    de deplacements (ou de simulations en dry-run)."""
    fiches = discover_fiches(REGISTRY)
    moved = 0
    skipped = 0
    refused: list[str] = []
    audit_moved = 0

    for fiche in fiches:
        slug = fiche.stem
        family, notebooks = _read_fiche(fiche)
        destination = destination_for(family, notebooks)
        if destination is None:
            refused.append(slug)
            continue

        target_dir = REGISTRY.joinpath(*destination.split("/"))
        target_fiche = target_dir / f"{slug}.yaml"

        fiche_already = fiche.parent == target_dir
        # Le dossier d'audits adjacent peut encore etre a la forme plate (migration
        # partielle anterieure) : on le rattrape meme si le descripteur est deja place.
        flat_audit = REGISTRY / slug
        target_audit = target_dir / slug
        audit_pending = flat_audit.is_dir() and flat_audit != target_audit

        if fiche_already and not audit_pending:
            skipped += 1
            continue

        if apply:
            if not fiche_already:
                _git_mv(fiche, target_fiche)
            if audit_pending:
                _git_mv(flat_audit, target_audit)
        moved += 1
        if audit_pending:
            audit_moved += 1

    invalidate_descriptor_cache(REGISTRY)

    verb = "deplaces" if apply else "a deplacer (dry-run)"
    print(f"fiches: {len(fiches)}")
    print(f"{verb}: {moved} (dont {audit_moved} dossier(s) d'audits)")
    print(f"deja en place (ignores): {skipped}")
    print(f"refusees (aucune destination): {len(refused)}")
    for slug in refused:
        print(f"  REFUS {slug}")
    return len(refused)


def main() -> int:
    parser = argparse.ArgumentParser(
        description="Migration du registre twin_pairs.d vers la forme miroir (#31742)."
    )
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument(
        "--dry-run",
        action="store_true",
        default=True,
        help="simule la migration sans deplacer (defaut)",
    )
    mode.add_argument(
        "--apply",
        action="store_true",
        help="execute les git mv (descripteur + dossier d'audits)",
    )
    args = parser.parse_args()
    refused = migrate(apply=args.apply)
    return 1 if refused else 0


if __name__ == "__main__":
    raise SystemExit(main())