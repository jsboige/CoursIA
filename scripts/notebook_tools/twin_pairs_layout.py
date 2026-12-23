"""Résolution des chemins du registre de jumeaux pendant sa migration.

Deux dispositions cohabitent pendant la migration (#31742) :

* **plate** : `twin_pairs.d/<slug>.yaml` + `twin_pairs.d/<slug>/` (forme
  historique) ;
* **miroir** : `twin_pairs.d/<family>/<slug>.yaml` + `twin_pairs.d/<family>/<slug>/`
  (forme demandée par le mandat du 12/12 sur #28070).

Invariant porté par la migration : le dossier d'audits d'une paire est
**adjacent à son descripteur** (`descripteur.parent / <slug>`). En disposition
miroir, un même répertoire peut être le dossier d'audits d'une paire et le
parent de fiches imbriquées (le descripteur d'une fiche et le slug d'une autre
partageant le même nom) ; le discriminant audit/fiche est donc le **nom du
fichier** (un audit porte un ordinal-date `NNNN-20YY-`, une fiche jamais), pas
l'identité du répertoire parent.
"""
from __future__ import annotations

import re
from dataclasses import dataclass
from pathlib import Path

# Un fichier d'audit porte un ordinal-date (`0001-2026-08-04-...`) ; une
# fiche (descripteur de paire) jamais. Motif vérifié sur les 7 251 audits et
# les 603 fiches du registre (#31742) : c'est le discriminant audit/fiche en
# disposition plate comme en disposition miroir.
AUDIT_NAME_RE = re.compile(r"^\d{1,4}-20\d{2}-")


@dataclass(frozen=True)
class PairPaths:
    """Chemin du descripteur retenu et emplacements d'audits à lire."""

    descriptor: Path
    audit_dirs: tuple[Path, Path]

    def audit_files(self) -> tuple[Path, ...]:
        """Retourne les audits des deux dispositions, triés par nom puis chemin.

        Filtre par motif de nom d'audit : en disposition miroir un dossier
        d'audits peut aussi héberger des fiches imbriquées ; seule la forme
        `NNNN-20YY-` désigne un audit, pas le seul fait de vivre dans un
        dossier adjacent à un descripteur.
        """
        files = {
            path
            for directory in self.audit_dirs
            if directory.is_dir()
            for path in directory.glob("*.yaml")
            if AUDIT_NAME_RE.match(path.name)
        }
        return tuple(sorted(files, key=lambda path: (path.name, path.as_posix())))


def _family_parts(family: str | None, slug: str) -> tuple[str, ...]:
    if not isinstance(family, str) or not family.strip():
        raise ValueError(f"paire {slug!r}: champ 'family' absent ou vide")

    normalized = family.replace("\\", "/")
    parts = tuple(normalized.split("/"))
    if (
        normalized.startswith("/")
        or any(part in {"", ".", ".."} for part in parts)
        or (parts and ":" in parts[0])
    ):
        raise ValueError(f"paire {slug!r}: chemin family invalide: {family!r}")
    return parts


def resolve_pair_paths(registry_dir: Path, slug: str, family: str | None) -> PairPaths:
    """Résout le descripteur plat ou miroir et les deux dossiers d'audits.

    Si les deux descripteurs existent, le registre est ambigu et la résolution
    échoue avec les deux chemins nommés. Une paire sans descripteur existant
    pointe vers son emplacement miroir, cible des nouvelles écritures.
    """
    if (
        not slug
        or slug in {".", ".."}
        or Path(slug).name != slug
        or "/" in slug
        or "\\" in slug
    ):
        raise ValueError(f"slug de paire invalide: {slug!r}")

    root = Path(registry_dir)
    family_parts = _family_parts(family, slug)
    flat_descriptor = root / f"{slug}.yaml"
    mirrored_descriptor = root.joinpath(*family_parts, f"{slug}.yaml")
    flat_exists = flat_descriptor.is_file()
    mirrored_exists = mirrored_descriptor.is_file()

    if flat_exists and mirrored_exists:
        raise ValueError(
            f"paire {slug!r} présente aux deux emplacements: "
            f"{flat_descriptor} et {mirrored_descriptor}"
        )

    descriptor = flat_descriptor if flat_exists else mirrored_descriptor
    flat_audits = root / slug
    mirrored_audits = root.joinpath(*family_parts, slug)
    return PairPaths(descriptor=descriptor, audit_dirs=(flat_audits, mirrored_audits))


def _is_attestation_dir(directory: Path) -> bool:
    """Un dossier est un dossier d'audits ssi un descripteur `<nom>.yaml`
    existe dans son parent (le descripteur et son dossier d'audits partagent
    toujours le meme parent, disposition plate comme disposition miroir)."""
    return (directory.parent / f"{directory.name}.yaml").is_file()


def discover_fiches(registry_dir: Path) -> tuple[Path, ...]:
    """Découverte récursive des fiches du registre, plate ou miroir.

    Rend les chemins des descripteurs de paire (`*.yaml` non `_`-préfixés),
    triés. Les fichiers d'audit sont écartés par leur **nom** (motif
    `NNNN-20YY-`), pas par l'identité de leur répertoire parent : en
    disposition miroir un dossier d'audits peut héberger des fiches imbriquées
    sans que celles-ci cessent d'être des fiches. Les `_`-préfixés
    (`_schema.yaml`) sont de la documentation.
    """
    root = Path(registry_dir)
    fiches: list[Path] = []
    for f in sorted(root.rglob("*.yaml")):
        if f.name.startswith("_"):
            continue
        if AUDIT_NAME_RE.match(f.name):
            continue
        fiches.append(f)
    return tuple(fiches)


def audit_dirs_for(registry_dir: Path, slug: str) -> tuple[Path, ...]:
    """Emplacements d'audits d'une paire, sans doublon : l'adjacent au
    descripteur (couvre les deux dispositions) puis la forme plate (transition :
    une attestation ajoutée à plat pendant que le descripteur est déjà migré).
    Une paire inconnue du registre rend la seule forme plate."""
    root = Path(registry_dir)
    dirs: list[Path] = []
    fiche = descriptor_map(root).get(slug)
    if fiche is not None:
        adjacent = fiche.parent / slug
        if adjacent not in dirs:
            dirs.append(adjacent)
    flat = root / slug
    if flat not in dirs:
        dirs.append(flat)
    return tuple(dirs)


def descriptor_map(registry_dir: Path) -> dict[str, Path]:
    """Table `{slug: chemin du descripteur}` construite en une découverte.

    Mémoïsée par registre : les écritures d'attestations interrogent cette
    table par paire, et une découverte par écriture coûterait un rglob sur
    l'intégralité du registre (mesure : ~7 700 fichiers).
    """
    root = Path(registry_dir)
    cached = _DESCRIPTOR_CACHE.get(root)
    if cached is None:
        cached = {f.stem: f for f in discover_fiches(root)}
        _DESCRIPTOR_CACHE[root] = cached
    return cached


_DESCRIPTOR_CACHE: dict[Path, dict[str, Path]] = {}


def invalidate_descriptor_cache(registry_dir: Path | None = None) -> None:
    """Vide la table mémorisée (la migration déplace les descripteurs)."""
    if registry_dir is None:
        _DESCRIPTOR_CACHE.clear()
    else:
        _DESCRIPTOR_CACHE.pop(Path(registry_dir), None)
