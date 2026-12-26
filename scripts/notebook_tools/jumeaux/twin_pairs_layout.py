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
from collections.abc import Sequence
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


def placement_destination(
    family: str | None,
    notebooks: Sequence[str] | None,
    myia_root: Path | None,
) -> str | None:
    """Destination miroir d'une fiche : la règle de placement à deux étages.

    Étage 1 — le champ `family` s'il désigne un **répertoire réel** sous
    `MyIA.AI.Notebooks/` ; étape 2 — sinon le répertoire parent du carnet ;
    étape 3 — refus (`None`), aucune destination.

    La règle est unique et partagée : la migration (`twin_pairs_migrate.py`)
    et le résolveur (`resolve_pair_paths`) s'appliquent le même calcul, donc
    un emplacement calculé et un emplacement migré ne peuvent pas diverger.
    Les 177 fiches placées au répertoire du carnet (leur `family` n'est pas un
    répertoire réel — `Probas/DecisionTheory-Infer.NET-PyMC` et consorts) sont
    le cas d'étage 2 (#31742).
    """
    if isinstance(family, str) and family.strip():
        normalized = family.replace("\\", "/").strip().strip("\"'")
        if myia_root is not None and (Path(myia_root) / normalized).is_dir():
            return normalized
    for notebook in notebooks or ():
        relative = notebook.replace("\\", "/").strip().strip("\"'")
        prefix = "MyIA.AI.Notebooks/"
        if not relative.startswith(prefix):
            continue
        tail = relative[len(prefix):]
        if "/" in tail:
            parent = tail.rsplit("/", 1)[0]
            if parent:
                return parent
    return None


def _infer_myia_root(root: Path) -> Path | None:
    """Racine `MyIA.AI.Notebooks/` déduite du registre, si elle existe.

    Le registre vit sous `scripts/notebook_tools/twin_pairs.d/` : la racine
    du dépôt est trois niveaux au-dessus. Hors dépôt (registre de test), la
    racine n'existe pas et l'étage 1 de la règle est simplement indisponible.
    """
    if len(root.parents) < 3:
        return None
    candidate = root.parents[2] / "MyIA.AI.Notebooks"
    return candidate if candidate.is_dir() else None


def resolve_pair_paths(
    registry_dir: Path,
    slug: str,
    family: str | None,
    notebooks: Sequence[str] | None = None,
    myia_root: Path | None = None,
) -> PairPaths:
    """Résout le descripteur réel d'une paire et ses dossiers d'audits.

    L'emplacement **sur le disque** fait foi : le descripteur est celui que
    le registre contient pour ce slug, quelle que soit sa disposition (plate,
    miroir de famille, ou répertoire du carnet — 177 fiches, #31742). Le champ
    `family` ne sert plus qu'à la **cible des nouvelles écritures** (paire
    absente du registre), où la règle de placement à deux étages s'applique.

    Si deux descripteurs portent le même slug, le registre est ambigu et la
    résolution échoue avec les deux chemins nommés.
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
    # Un `family` fourni mais invalide reste refuse : il ne doit pas servir
    # a calculer une cible d'ecriture.
    family_parts = (
        _family_parts(family, slug)
        if isinstance(family, str) and family.strip()
        else None
    )

    matches = _descriptors_by_slug(root).get(slug, [])
    if len(matches) > 1:
        raise ValueError(
            f"paire {slug!r} présente à plusieurs emplacements: "
            + ", ".join(str(match) for match in matches)
        )

    if matches:
        descriptor = matches[0]
    else:
        destination = placement_destination(
            family, notebooks, myia_root or _infer_myia_root(root)
        )
        if destination is None:
            raise ValueError(
                f"paire {slug!r}: champ 'family' absent ou vide et aucun côté de "
                "carnet connu : destination indeterminable"
            )
        descriptor = root.joinpath(*destination.split("/"), f"{slug}.yaml")

    candidates = [descriptor.parent / slug, root / slug]
    if family_parts is not None:
        candidates.append(root.joinpath(*family_parts, slug))
    audit_dirs: list[Path] = []
    for candidate in candidates:
        if candidate not in audit_dirs:
            audit_dirs.append(candidate)
    return PairPaths(descriptor=descriptor, audit_dirs=tuple(audit_dirs))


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

    Un slug présent à plusieurs emplacements (forme plate et miroir) est une
    ambiguïté de registre : elle est refusée avec les deux chemins nommés,
    comme dans `resolve_pair_paths`. Choisir le premier venu laisserait
    `check_twin_parity` lire et écrire la fiche miroir sans que le résolveur
    ne le sache — l'ambiguïté doit échouer avant toute écriture.
    """
    by_slug = _descriptors_by_slug(Path(registry_dir))
    for slug, paths in by_slug.items():
        if len(paths) > 1:
            raise ValueError(
                f"paire {slug!r} présente à plusieurs emplacements: "
                + ", ".join(str(path) for path in paths)
            )
    return {slug: paths[0] for slug, paths in by_slug.items()}


def _descriptors_by_slug(registry_dir: Path) -> dict[str, list[Path]]:
    """Table `{slug: [desripteurs]}` — les doublons restent visibles.

    `descriptor_map` et le résolveur voient tous deux les doublons et refusent
    un registre ambigu avec les deux chemins nommés (#31742).
    """
    root = Path(registry_dir)
    cached = _DESCRIPTOR_CACHE.get(root)
    if cached is None:
        cached = {}
        for fiche in discover_fiches(root):
            cached.setdefault(fiche.stem, []).append(fiche)
        _DESCRIPTOR_CACHE[root] = cached
    return cached


_DESCRIPTOR_CACHE: dict[Path, dict[str, list[Path]]] = {}


def invalidate_descriptor_cache(registry_dir: Path | None = None) -> None:
    """Vide la table mémorisée (la migration déplace les descripteurs)."""
    if registry_dir is None:
        _DESCRIPTOR_CACHE.clear()
    else:
        _DESCRIPTOR_CACHE.pop(Path(registry_dir), None)
