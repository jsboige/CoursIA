"""Dérivation de la carte des prérequis — lecture de la taxonomie, calcul des liens.

Module de `generate_prereq_map.py` (#27556). Il lit
`docs/curriculum/taxonomy/*.json` et en dérive ce que la page publie : les
arêtes carnet → carnet, les ponts de notion entre séries, et la mesure de
couverture contre l'inventaire RÉEL du disque. Il n'écrit rien : la page
`docs/curriculum/prerequis.qmd` reste l'affaire du générateur, seul maître de
l'artefact généré.

La séparation suit la frontière « mesurer / écrire » : les fonctions d'ici
sont pures ou ne lisent que le disque, le générateur ne fait que de la mise en
forme. Le bloc a été extrait quand le générateur a franchi le plafond des
800 lignes du cliquet de taille des scripts (#26364) — le voici sous ce
plafond, et le générateur aussi.
"""

from __future__ import annotations

import json
import os
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[2]
TAXONOMY_DIR = REPO_ROOT / "docs" / "curriculum" / "taxonomy"
SCHEMA = "schema.json"


# --------------------------------------------------------------- utilitaires --

def nb_base(repo_path: str) -> str:
    return repo_path.replace("\\", "/").rsplit("/", 1)[-1]


def dec_key(decimal_path: str) -> tuple[int, ...]:
    """Clé de tri NUMÉRIQUE : 1.10 vient après 1.2 (un tri de chaînes l'inverse)."""
    return tuple(int(part) for part in str(decimal_path or "").replace(".", " ").split())


# -------------------------------------------------------------------- donnees --

def load_series() -> tuple[list[dict], dict, dict]:
    """Charge toutes les séries, indexe les concepts par id et par chemin.

    L'index est GLOBAL : une arête inter-séries apparaît dès que la taxonomie en
    porte une, sans changement de ce script.
    """
    series_list: list[dict] = []
    by_id: dict[str, tuple[dict, dict]] = {}
    by_path: dict[str, tuple[dict, dict]] = {}

    for path in sorted(TAXONOMY_DIR.glob("*.json")):
        if path.name == SCHEMA:
            continue
        data = json.loads(path.read_text(encoding="utf-8"))
        concepts = data.get("concepts")
        if not concepts:
            continue
        series = {
            "key": path.stem,
            "name": data.get("series") or path.stem,
            "notebooks": data.get("notebooks") or [],
            "tree": data.get("notebook_tree") or [],
            "concepts": concepts,
            "taught": {},  # concept id -> {repo_path: True}
            "concepts_in_nb": {},  # repo_path -> [label_fr, ...] (ordre du fichier)
            "citations": {},  # concept id -> [{notebook, cell_id}, ...] (ordre du fichier)
        }
        for concept in concepts:
            if concept.get("id"):
                by_id[concept["id"]] = (series, concept)
            if concept.get("path"):
                by_path[concept["path"]] = (series, concept)
            seen_nb: set[str] = set()
            for citation in concept.get("citations") or []:
                nb = citation.get("notebook")
                if not nb:
                    continue
                nb = nb.replace("\\", "/")
                series["taught"].setdefault(concept["id"], {})[nb] = True
                series["citations"].setdefault(concept["id"], []).append(
                    {"notebook": nb, "cell_id": citation.get("cell_id") or ""}
                )
                if nb not in seen_nb:
                    seen_nb.add(nb)
                    labels = series["concepts_in_nb"].setdefault(nb, [])
                    labels.append(concept.get("label_fr") or concept.get("path") or concept["id"])
        series_list.append(series)
    return series_list, by_id, by_path


def derive_edges(
    series_list: list[dict],
    by_id: dict[str, tuple[dict, dict]],
    by_path: dict[str, tuple[dict, dict]],
) -> tuple[dict[tuple[str, str], int], list[dict], int, int]:
    """Dérive les arêtes carnet -> carnet sur toutes les séries.

    Retourne (edges, cross, unresolved, total_refs) où edges est un dict
    (source, cible) -> poids, et cross la liste des arêtes inter-séries.
    """
    edges: dict[tuple[str, str], int] = {}
    cross: list[dict] = []
    unresolved = 0
    total_refs = 0

    for series in series_list:
        for concept in series["concepts"]:
            sources = series["taught"].get(concept["id"])
            if not sources:
                continue
            for ref in concept.get("prerequisites") or []:
                total_refs += 1
                target = by_id.get(ref) or by_path.get(ref)
                if target is None:
                    unresolved += 1
                    continue
                target_series, target_concept = target
                for before in sources:
                    for after in target_series["taught"].get(target_concept["id"], {}):
                        if before == after:
                            continue
                        key = (after, before)
                        edges[key] = edges.get(key, 0) + 1
                        if target_series is not series:
                            cross.append(
                                {
                                    "from": after,
                                    "to": before,
                                    "concept": target_concept.get("label_fr") or target_concept["id"],
                                    "needed_by": concept.get("label_fr") or concept["id"],
                                }
                            )
    return edges, cross, unresolved, total_refs


def derive_notion_bridges(
    series_list: list[dict],
    by_id: dict[str, tuple[dict, dict]],
) -> list[dict]:
    """Dérive les ponts de NOTION entre deux séries.

    `derive_edges` ne lit que les `prerequisites` : un prérequis qui reste dans
    sa série n'y fait aucune arête inter-séries, et une notion enseignée de part
    et d'autre d'une frontière de série y reste invisible. Or la carte doit
    aussi dire « quelles notions relient les séries » (#27556). Deux relations
    de la taxonomie portent cela, et ni l'une ni l'autre n'est un prérequis :

      - « citation » : une notion de la série X est citée dans un carnet que la
        série Y déclare — elle s'enseigne des deux côtés de la frontière ;
      - « alignement » : une notion de X déclare un `matches` (exact / close)
        vers une notion de Y.

    Retourne une liste de dicts à valeurs plates (clés `from_key` / `to_key`,
    noms `from_name` / `to_name`), triée pour que la page soit reproductible.
    Une série s'identifie par sa clé de fichier : deux taxonomies peuvent
    porter le même nom (tweety et semanticweb sont toutes deux « SymbolicAI »).
    """
    declaring: dict[str, list[dict]] = {}
    for series in series_list:
        for nb in series.get("notebooks") or []:
            declaring.setdefault(nb.replace("\\", "/"), []).append(series)

    def base(series: dict, concept: dict, kind: str) -> dict:
        return {
            "kind": kind,
            "notion": concept.get("label_fr") or concept.get("path") or concept["id"],
            "notion_id": concept["id"],
            "from_key": series["key"],
            "from_name": series["name"],
            "to_key": "",
            "to_name": "",
        }

    bridges: list[dict] = []
    for series in series_list:
        for concept in series["concepts"]:
            if not concept.get("id"):
                continue
            citations = (series.get("citations") or {}).get(concept["id"]) or []
            for citation in citations:
                nb = citation["notebook"]
                for host in declaring.get(nb) or []:
                    if host["key"] == series["key"]:
                        continue
                    bridge = base(series, concept, "citation")
                    bridge.update(
                        to_key=host["key"],
                        to_name=host["name"],
                        notebook=nb,
                        cell_id=citation.get("cell_id") or "",
                    )
                    bridges.append(bridge)
            for match in concept.get("matches") or []:
                found = by_id.get(match.get("concept"))
                if found is None:
                    continue
                target_series, target_concept = found
                if target_series["key"] == series["key"]:
                    continue
                bridge = base(series, concept, "alignement")
                bridge.update(
                    to_key=target_series["key"],
                    to_name=target_series["name"],
                    target_notion=target_concept.get("label_fr")
                    or target_concept.get("path")
                    or target_concept["id"],
                    target_id=target_concept["id"],
                    match_kind=match.get("kind") or "",
                )
                bridges.append(bridge)

    bridges.sort(
        key=lambda b: (
            b["kind"],
            b["from_key"],
            b["to_key"],
            b["notion"],
            b.get("notebook") or "",
            b.get("cell_id") or "",
            b.get("target_notion") or "",
        )
    )
    return bridges


def group_citation_bridges(bridges: list[dict]) -> list[dict]:
    """Une ligne par (notion, série du carnet, carnet) : les cellules s'y listent.

    Une notion citée dans deux cellules du même carnet est un seul pont, pas
    deux : la ligne porte les cellules dans l'ordre du fichier, sans doublon.
    """
    rows: list[dict] = []
    index: dict[tuple[str, str, str, str], dict] = {}
    for bridge in bridges:
        if bridge["kind"] != "citation":
            continue
        key = (bridge["notion_id"], bridge["from_key"], bridge["to_key"], bridge["notebook"])
        row = index.get(key)
        if row is None:
            row = dict(bridge)
            row["cells"] = []
            index[key] = row
            rows.append(row)
        if bridge.get("cell_id") and bridge["cell_id"] not in row["cells"]:
            row["cells"].append(bridge["cell_id"])
    return rows


def tree_notebooks(series: dict) -> list[dict]:
    """Carnets de la série, triés par chemin décimal numérique."""
    entries = [
        entry
        for entry in series["tree"]
        if entry.get("level") == "notebook" and entry.get("repository_path")
    ]
    if entries:
        return sorted(entries, key=lambda e: dec_key(e.get("decimal_path")))
    # repli : pas d'arbre -> liste `notebooks`, ordre du fichier
    return [
        {"repository_path": path, "path": nb_base(path), "label_fr": nb_base(path)}
        for path in series["notebooks"]
    ]


def relocated_notebooks(series: dict) -> set[str]:
    """Carnets de l'arbre rangés hors du dossier où vit le reste de leur sous-série.

    Une sous-série est le dossier DÉCLARÉ par l'arbre (dossier du champ `path` de
    ses carnets) ; son dossier réel est celui où la majorité d'entre eux se
    trouve. Un carnet minoritaire dans un autre dossier est « déplacé ». Une
    égalité ne déplace personne : sans majorité, rien ne dit quel dossier est le
    bon, et l'inventaire se mesure alors en largeur, jamais en moins. Sans arbre,
    aucun carnet n'est déplacé.
    """
    entries: list[tuple[str, str, str]] = []
    homes: dict[str, dict[str, int]] = {}
    for entry in tree_notebooks(series):
        repo = entry["repository_path"].replace("\\", "/")
        declared = (entry.get("path") or "").replace("\\", "/")
        declared_dir = declared.rsplit("/", 1)[0] if "/" in declared else ""
        physical = repo.rsplit("/", 1)[0] if "/" in repo else ""
        entries.append((repo, declared_dir, physical))
        if declared_dir:
            counts = homes.setdefault(declared_dir, {})
            counts[physical] = counts.get(physical, 0) + 1
    return {
        repo
        for repo, declared_dir, physical in entries
        if declared_dir and homes[declared_dir][physical] < max(homes[declared_dir].values())
    }


def real_inventory(series: dict, root: Path = REPO_ROOT) -> set[str]:
    """Carnets RÉELS sur le disque, sous le dossier de la série.

    Dénominateur honnête de la couverture : la liste `notebooks` de la taxonomie
    dit ce qu'elle couvre, pas ce qui existe.

    Un carnet déplacé (`relocated_notebooks`) compte pour LUI-MÊME, jamais pour
    son dossier hôte : il n'entre pas dans le calcul du dossier commun. Sinon la
    racine remonte au parent commun des deux dossiers et avale la série voisine
    tout entière — un seul carnet de la série pilote rangé dans le dossier frère
    `Z3-API` suffisait à la faire passer pour quasi vide.
    """
    relocated = relocated_notebooks(series)
    notebooks = [n.replace("\\", "/") for n in series["notebooks"]]
    dirs = sorted({n.rsplit("/", 1)[0] for n in notebooks if "/" in n and n not in relocated})
    if not dirs:
        return set()
    common = dirs[0] if len(dirs) == 1 else os.path.commonpath(dirs)
    home = root / common
    if not home.is_dir():
        return set()
    real = {
        p.relative_to(root).as_posix()
        for p in home.rglob("*.ipynb")
        if ".ipynb_checkpoints" not in p.parts and not p.name.endswith("_output.ipynb")
    }
    real |= {n for n in relocated if (root / n).is_file()}
    return real
