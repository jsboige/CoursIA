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

Rejouable : une fiche deja a sa destination est ignoree. `--family` borne
chaque passage a une destination miroir exacte ; `--dry-run` (defaut)
ne deplace rien ; `--apply` execute les `git mv` puis met a jour les chemins
cites ailleurs dans le depot (fichiers suivis hors `twin_pairs.d/`), de
`scripts/notebook_tools/twin_pairs.d/<paire>.yaml` vers
`scripts/notebook_tools/twin_pairs.d/<destination>/<paire>.yaml` (idem pour le
prefixe du dossier d'audits). En dry-run, les fichiers a mettre a jour sont
listées seulement.

Emplacement : `scripts/notebook_tools/migration/`, et non la racine de
`scripts/notebook_tools/` -- le cliquet `check_flat_dirs.py` refuse
qu'une PR ajoute un fichier DIRECT dans un repertoire de classe
`structure` (`scripts/notebook_tools` en fait partie) : l'instrument de
migration passe donc dans un sous-repertoire.
"""
from __future__ import annotations

import argparse
import re
import subprocess
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
from jumeaux.twin_pairs_layout import (  # noqa: E402
    discover_fiches,
    invalidate_descriptor_cache,
    placement_destination,
)

REPO_ROOT = Path(__file__).resolve().parent.parent.parent.parent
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


def destination_for(family: str | None, notebooks: list[str]) -> str | None:
    """Destination miroir d'une fiche (regle a deux etages), ou None si refusee.

    La regle est celle de `twin_pairs_layout.placement_destination` (#31742) :
    une seule definition, donc le module de migration et le resolveur
    (`resolve_pair_paths`) ne peuvent pas diverger.
    """
    return placement_destination(family, notebooks, MYIA)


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


def _cited_files(needle: str) -> list[Path]:
    """Fichiers suivis hors `twin_pairs.d/` citant `needle` (git grep, -F)."""
    result = subprocess.run(
        ["git", "grep", "-l", "-F", needle, "--", ".",
         ":!scripts/notebook_tools/twin_pairs.d"],
        cwd=REPO_ROOT, capture_output=True, text=True,
        encoding="utf-8", errors="replace",
    )
    if result.returncode not in (0, 1):
        raise RuntimeError(f"git grep -F {needle!r} : {result.stderr.strip()}")
    return [REPO_ROOT / line for line in result.stdout.splitlines() if line]


def update_cited_paths(moves: list[tuple[str, str, bool]], apply: bool) -> int:
    """Met a jour les chemins cites hors `twin_pairs.d/` pour les fiches
    deplacees. `moves` = (slug, destination, audit_deplace). Rend le nombre
    de fichiers cites. En dry-run, ne lit que les fichiers (aucune ecriture)."""
    registry_rel = "scripts/notebook_tools/twin_pairs.d"
    updated: set[Path] = set()
    for slug, destination, audit_moved in moves:
        # (ancien, nouveau) : prefixe d'audits d'abord (plus long), puis fiche.
        pairs: list[tuple[str, str]] = []
        if audit_moved:
            pairs.append((f"{registry_rel}/{slug}/",
                          f"{registry_rel}/{destination}/{slug}/"))
        pairs.append((f"{registry_rel}/{slug}.yaml",
                      f"{registry_rel}/{destination}/{slug}.yaml"))
        for old, new in pairs:
            for path in _cited_files(old):
                updated.add(path)
                if apply:
                    text = path.read_text(encoding="utf-8")
                    if old in text:
                        path.write_text(text.replace(old, new),
                                        encoding="utf-8", newline="")
                        subprocess.run(["git", "add", str(path)], cwd=REPO_ROOT,
                                       capture_output=True)
    return len(updated)


def migrate(apply: bool, selected_family: str) -> int:
    """Migre une destination miroir exacte ; refuse une sélection sans fiche."""
    fiches = discover_fiches(REGISTRY)
    selected = [
        fiche for fiche in fiches
        if destination_for(*_read_fiche(fiche)) == selected_family
    ]
    if not selected:
        print(f"REFUS : aucune fiche pour la famille {selected_family!r}")
        return 1
    fiches = selected
    moved = 0
    skipped = 0
    refused: list[str] = []
    audit_moved = 0
    moves: list[tuple[str, str, bool]] = []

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
        moves.append((slug, destination, audit_pending))

    invalidate_descriptor_cache(REGISTRY)
    cited = update_cited_paths(moves, apply) if moves else 0

    verb = "deplaces" if apply else "a deplacer (dry-run)"
    print(f"fiches: {len(fiches)}")
    print(f"{verb}: {moved} (dont {audit_moved} dossier(s) d'audits)")
    print(f"deja en place (ignores): {skipped}")
    print(f"refusees (aucune destination): {len(refused)}")
    for slug in refused:
        print(f"  REFUS {slug}")
    if cited:
        print(f"fichiers cites a jour: {cited}" + ("" if apply else " (dry-run)"))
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
    parser.add_argument(
        "--family", required=True,
        help="destination miroir exacte, relative à MyIA.AI.Notebooks",
    )
    args = parser.parse_args()
    refused = migrate(apply=args.apply, selected_family=args.family)
    return 1 if refused else 0


if __name__ == "__main__":
    raise SystemExit(main())