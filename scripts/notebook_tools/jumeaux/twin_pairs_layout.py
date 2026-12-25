"""Résolution des chemins du registre de jumeaux pendant sa migration."""
from __future__ import annotations

from dataclasses import dataclass
from pathlib import Path


@dataclass(frozen=True)
class PairPaths:
    """Chemin du descripteur retenu et emplacements d'audits à lire."""

    descriptor: Path
    audit_dirs: tuple[Path, Path]

    def audit_files(self) -> tuple[Path, ...]:
        """Retourne les audits des deux dispositions, triés par nom puis chemin."""
        files = {
            path
            for directory in self.audit_dirs
            if directory.is_dir()
            for path in directory.glob("*.yaml")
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
