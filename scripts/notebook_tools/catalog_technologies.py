#!/usr/bin/env python
"""Technologies du catalogue — consolidation des alias de noyau (#29416).

Le catalogue agregeait ses carnets par **alias de noyau** (68 alias mesures
sur l'arbre du catalogue `cf07c1f5a0b78`, 28/11 : `Python 3`,
`Python 3 (ipykernel)`, `.venv`, `Python 3 (WSL + RVC)`, ...).
Un alias est un **nom d'environnement**, pas une technologie : la meme
technologie portait jusqu'a 55 alias, et l'agregation demandait au lecteur de
connaitre l'inventaire des environnements de la machine.

Ce module resout la **technologie** d'un carnet et sait agreger la page par
technologie. Il n'ecrit **aucune table de familles** : il compose les deux
organes qui possedent deja l'information.

- `dependency_manifest_lecture.KERNEL_FAMILY_BY_LANGUAGE` : famille d'un
  `kernelspec.language` (table publique, mesuree sur l'arbre du depot) ;
- `check_kernel_suffix_canon.kernel_family` : famille d'un **nom** de noyau
  (`python3-wsl`, `coursia-ml-training`, `lean4-wsl`, ...) — l'organe du
  canon de nommage, avec sa table d'environnements Python.

Le module ne possede que l'**echelle de resolution** et les **libelles**.

Echelle (ordre mesure, arbre du catalogue `cf07c1f5a0b78`, 2114 carnets) :

1. `metadata.kernelspec.language` — le signal le plus fiable (2100 carnets) ;
2. `metadata.kernelspec.name` — quand `language` est absent ou porte un nom
   d'environnement non catalogue (2 carnets) ;
3. `metadata.language_info.name` — dernier resort (12 carnets).

Resultat mesure : **68 alias -> 4 technologies** (Python 1391, .NET (C#) 553,
Rust 94, Lean 4 76), 0 alias ambigu (un alias ne se replie jamais sur deux
technologies), 0 carnet non resolu.

Le nom **affiche** (`kernelspec.display_name`) n'est jamais le signal : un
carnet peut porter `Lean 4` comme nom affiche sur un noyau `python3` (famille
`Lean-Python` du canon de nommage).
"""
from __future__ import annotations

import sys
from collections import Counter
from pathlib import Path

_HERE = Path(__file__).resolve().parent
if str(_HERE) not in sys.path:
    sys.path.insert(0, str(_HERE))

if __package__:  # pragma: no cover - chemin d'import en paquet
    from .check_kernel_suffix_canon import kernel_family
    from .dependances.dependency_manifest_lecture import KERNEL_FAMILY_BY_LANGUAGE
else:  # pragma: no cover - chemin d'import direct (outillage)
    from check_kernel_suffix_canon import kernel_family
    from dependances.dependency_manifest_lecture import KERNEL_FAMILY_BY_LANGUAGE

#: Technologies publiees, dans l'ordre de la page.
TECHNOLOGY_ORDER: tuple[str, ...] = ("Python", ".NET (C#)", "Rust", "Lean 4")

#: Etat visible d'un carnet dont aucun signal n'a tranche.
UNKNOWN_TECHNOLOGY = "unknown"

#: Libelle publie -> famille des deux organes ci-dessus.
#:
#: - vocabulaire de l'organe « manifeste des dependances » : `Python`,
#:   `.NET`, `Lean`, `Rust` ;
#: - vocabulaire de l'organe « canon de nommage » : `python`, `csharp`,
#:   `lean`, `rust`.
_FAMILY_TO_TECHNOLOGY = {
    "Python": "Python",
    ".NET": ".NET (C#)",
    "Lean": "Lean 4",
    "Rust": "Rust",
    "python": "Python",
    "csharp": ".NET (C#)",
    "lean": "Lean 4",
    "rust": "Rust",
}

#: Table de famille du langage, indexee en minuscules (la table de l'organe
#: est mixte : `C#` en majuscules, `csharp` en minuscules).
_LANGUAGE_FAMILY = {key.strip().lower(): value for key, value in KERNEL_FAMILY_BY_LANGUAGE.items()}


def _family_by_language(value: object) -> str:
    """Famille d'une valeur de `language`, lue dans la table de l'organe."""
    if not isinstance(value, str):
        return ""
    return _LANGUAGE_FAMILY.get(value.strip().lower(), "")


def _metadata(notebook: dict) -> tuple[dict, dict]:
    """(kernelspec, language_info) d'un carnet, normalises en dicts."""
    meta = notebook.get("metadata") if isinstance(notebook, dict) else None
    meta = meta if isinstance(meta, dict) else {}
    kernelspec = meta.get("kernelspec")
    kernelspec = kernelspec if isinstance(kernelspec, dict) else {}
    language_info = meta.get("language_info")
    language_info = language_info if isinstance(language_info, dict) else {}
    return kernelspec, language_info


def resolve_technology(notebook: dict) -> tuple[str, str]:
    """(technologie, source du signal) d'un carnet.

    La source est lisible dans le rapport de la page : elle dit **quel**
    champ a tranche, ce qui permet de relire un cas a la main.
    """
    kernelspec, language_info = _metadata(notebook)

    family = _family_by_language(kernelspec.get("language"))
    if family:
        return _FAMILY_TO_TECHNOLOGY[family], "kernelspec.language"

    family = kernel_family(kernelspec.get("name")) or ""
    if family in _FAMILY_TO_TECHNOLOGY:
        return _FAMILY_TO_TECHNOLOGY[family], "kernelspec.name"

    family = _family_by_language(language_info.get("name"))
    if family:
        return _FAMILY_TO_TECHNOLOGY[family], "language_info.name"

    return UNKNOWN_TECHNOLOGY, "aucun signal"


def technology_for(notebook: dict) -> str:
    """Technologie d'un carnet (`unknown` quand aucun signal ne tranche)."""
    return resolve_technology(notebook)[0]


def technology_counts(entries: list[dict]) -> Counter:
    """Compte des carnets par technologie, sur les entrees du catalogue.

    Les entrees doivent etre **deja resolues** : leur champ `technology` est
    pose par le generateur (`technology_for`) avant l'appel. Une entree sans
    ce champ est rangee sous `unknown` ; ce repli signale une entree non
    resolue, ce n'est pas une mesure de technologie.
    """
    counts: Counter = Counter()
    for entry in entries:
        counts[entry.get("technology") or UNKNOWN_TECHNOLOGY] += 1
    return counts


def alias_counts(entries: list[dict]) -> dict[str, int]:
    """Nombre d'alias de noyau distincts par technologie (le repli mesure).

    Meme precondition que `technology_counts` : entrees deja resolues,
    champ `technology` pose par `technology_for`.
    """
    aliases: dict[str, set[str]] = {}
    for entry in entries:
        technology = entry.get("technology") or UNKNOWN_TECHNOLOGY
        aliases.setdefault(technology, set()).add(entry.get("kernel") or UNKNOWN_TECHNOLOGY)
    return {technology: len(names) for technology, names in aliases.items()}


def technology_summary_lines(entries: list[dict]) -> list[str]:
    """Section « Technology Summary » de la page du catalogue.

    La page agrege par technologie ; la table qui compte les alias replies
    par technologie est la preuve que la consolidation est un **repli** et
    non un renommage : le noyau brut reste lisible (colonne `Kernel` de la
    page, champ `kernel` du JSON).

    Les entrees doivent etre deja resolues (champ `technology` pose par
    `technology_for` dans le generateur) ; une ligne `unknown` dans la table
    designe des entrees non resolues, pas une technologie mesuree.
    """
    counts = technology_counts(entries)
    aliases = alias_counts(entries)
    ordered = [technology for technology in TECHNOLOGY_ORDER if technology in counts]
    if UNKNOWN_TECHNOLOGY in counts:
        ordered.append(UNKNOWN_TECHNOLOGY)

    lines = ["", "## Technology Summary", ""]
    for technology in ordered:
        lines.append(f"- **{technology}**: {counts[technology]}")
    lines.append(f"- **TOTAL**: {sum(counts.values())}")
    lines.extend([
        "",
        "| Technology | Kernel aliases |",
        "|---|---|",
    ])
    for technology in ordered:
        lines.append(f"| {technology} | {aliases.get(technology, 0)} |")
    return lines
