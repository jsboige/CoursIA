#!/usr/bin/env python3
"""Lecture de l'arbre suivi pour la table carnet -> lake (#24913, defaut D).

Module feuille de `notebook_lake_map.py`. Il tient la geometrie des chemins
suivis, puis ce que l'arbre dit des lakes, des modules `.lean` et des carnets.
Aucune decision d'attache et aucune page ici : elles restent dans
`notebook_lake_map.py`, qui importe ce module. Fonctions pures et lectures de
fichiers suivis ; un fichier absent du suivi ou illisible est une mesure
impossible (`MesureIndisponible`), jamais une ligne sautee.
"""

from __future__ import annotations

import json
import re
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))

from lean_material_map import (  # noqa: E402
    NOT_LEAN_NAMES,
    REPO_ROOT,
    VENDORED_MARKERS,
    MesureIndisponible,
)

NOTEBOOKS_ROOT = "MyIA.AI.Notebooks/"
LAKEFILES = ("lakefile.lean", "lakefile.toml")


# --- geometrie des chemins ---------------------------------------------------


def _dir(path: str) -> str:
    """Le dossier d'un chemin suivi (`.` pour la racine du depot)."""
    return path.rsplit("/", 1)[0] if "/" in path else "."


def _base(path: str) -> str:
    """Le dernier segment d'un chemin suivi."""
    return path.rsplit("/", 1)[-1]


def _join(directory: str, name: str) -> str:
    return name if directory == "." else f"{directory}/{name}"


def _short(path: str) -> str:
    """Chemin ramene a `MyIA.AI.Notebooks/` quand il y vit, tel quel sinon."""
    return path[len(NOTEBOOKS_ROOT):] if path.startswith(NOTEBOOKS_ROOT) else path


def nearest_ancestor(directory: str, roots: list[str]) -> str | None:
    """La racine la plus profonde qui contient `directory` (elle-meme comprise).

    La profondeur decide : un lake range dans un autre lake (`a/b/lakefile.toml`
    sous `a/lakefile.lean`) possede ses propres modules -- le rattacher au lake
    parent effacerait sa theorie sans qu'aucun temoin ne le dise.
    """
    best: str | None = None
    for root in roots:
        # La racine du depot (`.`) contient tout.
        inside = root == "." or directory == root or directory.startswith(root + "/")
        if inside and (best is None or len(root) > len(best)):
            best = root
    return best


def toolchain_label(content: str) -> str:
    """`leanprover/lean4:v4.33.0` -> `v4.33.0` ; un tag nu reste tel quel."""
    text = content.strip()
    return text.rsplit(":", 1)[-1] if ":" in text else text


# --- lecture de l'arbre suivi ------------------------------------------------


def read_tracked(rel: str, tracked: set[str]) -> str:
    """Lit un fichier suivi. Absent du suivi ou illisible = mesure impossible."""
    if rel not in tracked:
        raise MesureIndisponible(f"{rel} n'est pas un fichier suivi")
    try:
        return (REPO_ROOT / rel).read_text(encoding="utf-8")
    except OSError as exc:
        raise MesureIndisponible(f"{rel} illisible : {exc}") from exc


def collect_lakes(
    lakefiles: list[str],
    tracked_toolchains: set[str],
    tracked_manifests: set[str],
    declared: dict[str, dict],
) -> dict[str, dict]:
    """Un enregistrement par lake, indexe par son dossier."""
    lakes: dict[str, dict] = {}
    for lakefile in lakefiles:
        lake = _dir(lakefile)
        entry = lakes.setdefault(
            lake,
            {
                "lake": lake,
                "lakefiles": [],
                "vendored": False,
                "ci": lake in declared,
                "toolchain": "",
                "packages": [],
            },
        )
        entry["lakefiles"].append(_base(lakefile))
        # Vendu, pas a nous : un lakefile sous `reference_docs/` est du code tiers
        # de reference, aucun carnet du depot ne s'y rattache.
        entry["vendored"] = entry["vendored"] or any(m in lakefile for m in VENDORED_MARKERS)
    for lake, entry in lakes.items():
        entry["lakefiles"].sort()
        toolchain = _join(lake, "lean-toolchain")
        if toolchain in tracked_toolchains:
            entry["toolchain"] = toolchain_label(read_tracked(toolchain, tracked_toolchains))
        manifest = _join(lake, "lake-manifest.json")
        if manifest in tracked_manifests:
            try:
                data = json.loads(read_tracked(manifest, tracked_manifests))
            except json.JSONDecodeError as exc:
                raise MesureIndisponible(f"{manifest} illisible : {exc}") from exc
            names = set()
            for package in data.get("packages", []) if isinstance(data, dict) else []:
                if isinstance(package, dict) and package.get("name"):
                    names.add(str(package["name"]).lower())
            entry["packages"] = sorted(names)
    return lakes


def index_modules(lean_files: list[str], lake_dirs: list[str]) -> dict[str, set[str]]:
    """`{module: {lacs proprietaires}}` -- module = chemin relatif a son lac.

    Nomme par des points a la place des `/`, sans l'extension : c'est la forme
    d'une ligne `import`, et la convention de `lean_material_map.py`. Un module
    appartient au lake le plus profond qui le CONTIENT ; les fichiers vendus, le
    `Dockerfile.lean` du runner et les lakefiles eux-memes ne sont pas des modules.
    """
    owners: dict[str, set[str]] = {}
    for path in lean_files:
        name = _base(path)
        if name in LAKEFILES or name.startswith(NOT_LEAN_NAMES):
            continue
        if any(marker in path for marker in VENDORED_MARKERS):
            continue
        lake = nearest_ancestor(_dir(path), lake_dirs)
        if lake is None:
            continue
        relative = path[len(lake) + 1:] if lake != "." else path
        owners.setdefault(relative[:-5].replace("/", "."), set()).add(lake)
    return owners


def load_notebook(rel: str) -> dict:
    """Le JSON d'un carnet suivi ; illisible = mesure impossible, jamais saute."""
    try:
        return json.loads(read_tracked(rel, {rel}))
    except json.JSONDecodeError as exc:
        raise MesureIndisponible(f"{rel} illisible : {exc}") from exc


def kernelspec(nb: dict) -> tuple[str, str]:
    """(nom, langage) declares par le kernelspec.

    `metadata.language_info.name` ne sert qu'a un kernelspec muet sur les deux
    champs : un carnet Python qui rend compte d'une session Lean porte un
    `language_info` Lean sans que son kernel le soit.
    """
    meta = nb.get("metadata") or {}
    spec = meta.get("kernelspec") or {}
    name = str(spec.get("name") or "")
    language = str(spec.get("language") or "")
    if not name and not language:
        language = str((meta.get("language_info") or {}).get("name") or "")
    return name, language


def is_lean_kernel(name: str, language: str) -> bool:
    """Vrai pour un kernel Lean : langage declare `lean*`, ou, langage muet, nom `lean*`."""
    if language:
        return language.lower().startswith("lean")
    return name.lower().startswith("lean")


def cell_sources(nb: dict, cell_type: str) -> str:
    """Les sources des cellules d'un type, concatenees par des sauts de ligne."""
    parts: list[str] = []
    for cell in nb.get("cells", []):
        if not isinstance(cell, dict) or cell.get("cell_type") != cell_type:
            continue
        source = cell.get("source", "")
        if isinstance(source, list):
            source = "".join(str(line) for line in source)
        parts.append(str(source))
    return "\n".join(parts)


def name_regex(lake_names: list[str]) -> re.Pattern[str] | None:
    """Le motif des noms de lakes, mot entier ; None sans aucun nom."""
    if not lake_names:
        return None
    # Le plus long d'abord : `lean_game_defs` doit perdre devant `lean_game_defs_ext`.
    alternation = "|".join(re.escape(n) for n in sorted(lake_names, key=len, reverse=True))
    return re.compile(r"(?<![A-Za-z0-9_])(?:" + alternation + r")(?![A-Za-z0-9_])")


def name_eligible(lake: str, entry: dict) -> bool:
    """Un lake reconnaissable par son nom : non vendu, et `lean` dans son nom.

    Un nom commun (`upstream`, `build-evidence-...`) se lit dans du code sans
    parler du lake : le signal `nom` le laisserait passer pour une attribution.
    Ces lakes restent reconnus par leurs imports.
    """
    return not entry["vendored"] and "lean" in _base(lake).lower()
