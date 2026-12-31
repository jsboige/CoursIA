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

Depuis #31419, le module porte aussi le RELEVÉ des trous d'introduction et
des ponts manquants du graphe des prérequis, avec son mode DELTA (base contre
tête) et son interface en ligne de commande. L'organe reste ici, dans le
module qui possède déjà la sémantique de la taxonomie : c'est la règle
organ-first qui l'impose, pas un choix de commodité.
"""

from __future__ import annotations

import json
import os
import sys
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
    `Z3-API` (devenu `Z3`) suffisait à la faire passer pour quasi vide.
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


# ------------------------------------------- trous d'introduction, ponts (#31419) --
#
# Le graphe des prérequis porte deux propriétés que la page publiée ne dit
# pas : l'arc est-il RÉELLEMENT orienté (un carnet n'exige-t-il pas une notion
# qu'aucun carnet précédent n'enseigne ?) et les séries sont-elles reliées là
# où elles parlent de la même chose ?
#
# Le relevé est ADVISORY : il constate, il ne corrige pas. Combler un trou
# d'introduction, c'est déplacer un contenu d'un carnet vers un autre — un
# geste pédagogique qui appartient à la série concernée, pas à un garde.

def normalize_label(label: str) -> str:
    """Normalise un libellé de notion : casse et espaces.

    La comparaison de deux notions se fait sur leur nom canonique, pas sur
    leur identifiant : deux taxonomies indépendantes donnent des UUID
    différents à la même notion.
    """
    return " ".join((label or "").strip().lower().split())


def arc_positions(series_list: list[dict]) -> dict[str, tuple[str, tuple[int, ...]]]:
    """Position de chaque carnet dans l'arc narratif : (série, clé décimale).

    La clé est le `decimal_path` de l'arbre de la série, comparé
    NUMÉRIQUEMENT (`dec_key`) : `1.10` vient après `1.2`, ce qu'un tri de
    chaînes inverserait.
    """
    arc: dict[str, tuple[str, tuple[int, ...]]] = {}
    for series in series_list:
        for entry in tree_notebooks(series):
            path = (entry.get("repository_path") or "").replace("\\", "/")
            if path:
                arc[path] = (series["key"], dec_key(entry.get("decimal_path")))
    return arc


def concept_producers(series_list: list[dict]) -> dict[str, set[str]]:
    """Concept id → carnets qui l'enseignent (toutes séries confondues)."""
    producers: dict[str, set[str]] = {}
    for series in series_list:
        for concept_id, notebooks in (series.get("taught") or {}).items():
            bucket = producers.setdefault(concept_id, set())
            for notebook in notebooks:
                bucket.add(notebook.replace("\\", "/"))
    return producers


def series_labels(series_list: list[dict]) -> dict[str, list[tuple[str, str]]]:
    """Notion normalisée → [(série, concept id)] pour les notions partagées."""
    index: dict[str, list[tuple[str, str]]] = {}
    for series in series_list:
        for concept in series["concepts"]:
            label = normalize_label(concept.get("label_fr"))
            if label and concept.get("id"):
                index.setdefault(label, []).append((series["key"], concept["id"]))
    return index


def bridge_coverage(bridges: list[dict]) -> set[tuple[str, str, str]]:
    """Couples (série A, série B, concept id) reliés par un pont.

    Le pont est symétrique : une notion de X citée dans un carnet de Y relie
    les deux séries dans les deux sens.
    """
    coverage: set[tuple[str, str, str]] = set()
    for bridge in bridges:
        source, target = bridge["from_key"], bridge["to_key"]
        notion = bridge["notion_id"]
        coverage.add((source, target, notion))
        coverage.add((target, source, notion))
    return coverage


def introduction_gaps(
    series_list: list[dict],
    by_id: dict,
    by_path: dict,
) -> list[dict]:
    """Relève les trous d'introduction de l'arc narratif.

    Pour chaque concept consommé dans un carnet, on regarde ses prérequis
    déclarés. Un prérequis est un trou quand AUCUN carnet ANTÉRIEUR de la
    même série ne l'enseigne, et que le carnet lui-même ne l'enseigne pas non
    plus (prérequis auto-déclaré : le carnet pose et consomme le concept,
    ce n'est pas un trou d'arc).

    Le rapprochement se fait sur l'arc de la série du consommateur : un trou
    exige un producteur POSTÉRIEUR de cet arc, c'est lui le candidat. Un
    prérequis qu'aucun carnet de l'arc n'enseigne — ni avant, ni après — n'est
    donc pas un trou d'arc : il n'y a rien à y réintroduire. C'est le cas d'un
    prérequis déclaré dans une autre taxonomie et enseigné seulement par elle
    (mesure du 10/12/2026 : 1415 références, 0 inter-séries ; première le
    21/12/2026, tranche SciencesCalcul Physique 1/2 : InfoQuant-03 requiert
    « Règle de Born », enseignée par la série Physique). Cette dépendance
    reste publiée par la carte, section « Arêtes de prérequis inter-séries ».
    """
    arc = arc_positions(series_list)
    producers = concept_producers(series_list)
    gaps: list[dict] = []

    for series in series_list:
        for concept in series["concepts"]:
            concept_id = concept.get("id")
            if not concept_id:
                continue
            consumers = sorted(
                path.replace("\\", "/")
                for path in (series.get("taught") or {}).get(concept_id, {})
            )
            for reference in concept.get("prerequisites") or []:
                target = by_id.get(reference) or by_path.get(reference)
                if target is None:
                    continue
                target_series, target_concept = target
                sources = producers.get(target_concept["id"], set())
                if not sources:
                    continue
                for consumer in consumers:
                    position = arc.get(consumer)
                    if position is None:
                        continue
                    consumer_series, consumer_key = position
                    if consumer_series != series["key"]:
                        continue
                    earlier = [
                        path
                        for path in sources
                        if path in arc
                        and arc[path][0] == consumer_series
                        and arc[path][1] < consumer_key
                    ]
                    if earlier:
                        continue
                    if consumer in sources:
                        continue  # prérequis auto-déclaré : pas un trou d'arc
                    later = sorted(
                        path
                        for path in sources
                        if path in arc
                        and arc[path][0] == consumer_series
                        and arc[path][1] > consumer_key
                    )
                    if not later:
                        # Aucun producteur dans l'arc du consommateur (prérequis
                        # d'une autre série, ou notion que l'arc n'enseigne pas) :
                        # pas de trou d'arc, donc pas de candidat à proposer.
                        continue
                    elsewhere = sorted(
                        path for path in sources if arc.get(path, ("", ()))[0] != consumer_series
                    )
                    gaps.append(
                        {
                            "kind": "gap_introduction",
                            "serie": series["key"],
                            "carnet": consumer,
                            "concept": concept.get("label_fr") or concept_id,
                            "prereq": target_concept.get("label_fr") or target_concept["id"],
                            "prereq_serie": target_series["key"],
                            "producteurs_anterieurs": len(earlier),
                            "producteurs_posterieurs": len(later),
                            "producteurs_autres_series": len(elsewhere),
                            "candidat_introduction": later[0] if later else "",
                        }
                    )
    gaps.sort(
        key=lambda g: (
            g["serie"],
            g["carnet"],
            g["concept"],
            g["prereq"],
        )
    )
    return gaps


def missing_bridges(
    series_list: list[dict],
    bridges: list[dict],
) -> list[dict]:
    """Relève les ponts manquants entre séries.

    Deux séries traitent la même notion sans alignement (`matches`) ni renvoi
    (citation croisée) : le graphe des prérequis ne peut alors pas relier
    les deux arcs, et le lecteur ne voit pas que les deux séries parlent du
    même objet.
    """
    coverage = bridge_coverage(bridges)
    index = series_labels(series_list)
    missing: list[dict] = []

    for label, entries in sorted(index.items()):
        series_keys = {series_key for series_key, _ in entries}
        if len(series_keys) < 2:
            continue
        linked = False
        for left in series_keys:
            for right in series_keys:
                if left >= right:
                    continue
                if any(
                    (left, right, concept_id) in coverage
                    for concept_id in {cid for _, cid in entries}
                ):
                    linked = True
        if linked:
            continue
        missing.append(
            {
                "kind": "pont_manquant",
                "notion": label,
                "series": sorted(series_keys),
                "conceptes": [
                    {"serie": series_key, "id": concept_id}
                    for series_key, concept_id in sorted(entries)
                ],
            }
        )
    return missing


def gap_survey(
    series_list: list[dict] | None = None,
    by_id: dict | None = None,
    by_path: dict | None = None,
    bridges: list[dict] | None = None,
) -> dict:
    """Relevé complet : trous d'introduction et ponts manquants."""
    if series_list is None:
        series_list, by_id, by_path = load_series()
    if bridges is None:
        bridges = derive_notion_bridges(series_list, by_id)
    gaps = introduction_gaps(series_list, by_id, by_path)
    missing = missing_bridges(series_list, bridges)
    return {
        "series": [series["key"] for series in series_list],
        "concepts": sum(len(series["concepts"]) for series in series_list),
        "ponts_existants": len(bridges),
        "trous_introduction": gaps,
        "ponts_manquants": missing,
        "total": len(gaps) + len(missing),
    }


def gap_key(row: dict) -> tuple[str, str, str, str]:
    """Clé stable d'un trou : série, carnet, concept, prérequis."""
    return (row["serie"], row["carnet"], row["concept"], row["prereq"])


def bridge_key(row: dict) -> tuple[str, tuple[str, ...]]:
    """Clé stable d'un pont manquant : notion, tuple des séries."""
    return (row["notion"], tuple(row["series"]))


def gap_delta(base: dict, head: dict) -> dict:
    """Compare deux relevés : ce que la PR INTRODUIT et ce qu'elle COMBLE.

    Le delta borne la dette au périmètre de la PR : un trou déjà présent sur
    la base n'est pas reproché à la PR qui le laisse en place. C'est la
    propriété qui rend le verdict signalable sans être un blocage.
    """
    base_gaps = {gap_key(row) for row in base.get("trous_introduction", [])}
    head_gaps = {gap_key(row) for row in head.get("trous_introduction", [])}
    base_bridges = {bridge_key(row) for row in base.get("ponts_manquants", [])}
    head_bridges = {bridge_key(row) for row in head.get("ponts_manquants", [])}
    return {
        "mode": "delta",
        "introduits": sorted(head_gaps - base_gaps),
        "combles": sorted(base_gaps - head_gaps),
        "ponts_manquants_introduits": sorted(head_bridges - base_bridges),
        "ponts_manquants_combles": sorted(base_bridges - head_bridges),
    }


def _gap_line(row: dict) -> str:
    return (
        f"trou d'introduction : {row['serie']} :: {row['carnet']} "
        f":: concept « {row['concept']} » requiert « {row['prereq']} » "
        f"(série {row['prereq_serie']}) sans producteur antérieur "
        f"({row['producteurs_anterieurs']} antérieur(s), "
        f"{row['producteurs_posterieurs']} postérieur(s), "
        f"{row['producteurs_autres_series']} autre(s) série(s))"
    )


def _bridge_line(row: dict) -> str:
    return (
        f"pont manquant : notion « {row['notion']} » traitée par "
        f"{', '.join(row['series'])} sans alignement ni renvoi"
    )


def render_gap_survey(survey: dict) -> str:
    """Rendu texte du relevé, lisible dans un check advisory."""
    lines = [
        "[curriculum-prereq-gaps] relevé des trous d'introduction et ponts manquants",
        f"séries : {len(survey['series'])} "
        f"({', '.join(survey['series'])})",
        f"concepts : {survey['concepts']} | ponts existants : "
        f"{survey['ponts_existants']}",
        f"trous d'introduction : {len(survey['trous_introduction'])}",
        f"ponts manquants : {len(survey['ponts_manquants'])}",
    ]
    for row in survey["trous_introduction"]:
        lines.append("  " + _gap_line(row))
    for row in survey["ponts_manquants"]:
        lines.append("  " + _bridge_line(row))
    if not survey["total"]:
        lines.append("  (aucun trou d'introduction, aucun pont manquant)")
    return "\n".join(lines) + "\n"


def render_gap_delta(delta: dict) -> str:
    """Rendu texte du delta base/tête."""
    lines = [
        "[curriculum-prereq-gaps] delta base/tête : "
        f"{len(delta['introduits'])} trou(s) introduit(s), "
        f"{len(delta['combles'])} comblé(s), "
        f"{len(delta['ponts_manquants_introduits'])} pont(s) manquant(s) "
        f"introduit(s), "
        f"{len(delta['ponts_manquants_combles'])} pont(s) manquant(s) comblé(s)"
    ]
    for key in delta["introduits"]:
        lines.append("  introduit : " + " :: ".join(key))
    for key in delta["combles"]:
        lines.append("  comble : " + " :: ".join(key))
    return "\n".join(lines) + "\n"


# ------------------------------------------------------------------ interface --

def main(argv: list[str] | None = None) -> int:
    """Interface en ligne de commande du relevé (#31419).

    Deux modes :

    - `--gaps` : le census de l'arbre courant ;
    - `--gaps-delta BASE HEAD` : la comparaison de deux relevés JSON (mode
      delta de la voie rapide : base contre tête de PR).

    En mode `--json`, la sortie standard porte le JSON et RIEN D'AUTRE : la
    voie rapide capture la sortie standard du garde comme charge utile de la
    phase base / phase tête. Un message sur stderr suffirait à le polluer.
    """
    import argparse

    parser = argparse.ArgumentParser(
        description=(
            "Relève les trous d'introduction et les ponts manquants du graphe "
            "des prérequis (#31419) -- advisory, non bloquant."
        )
    )
    parser.add_argument(
        "--gaps",
        action="store_true",
        help="relever les trous d'introduction et les ponts manquants",
    )
    parser.add_argument(
        "--gaps-delta",
        nargs=2,
        metavar=("BASE_JSON", "HEAD_JSON"),
        default=None,
        help="comparer deux relevés JSON (mode delta base/tête)",
    )
    parser.add_argument("--json", action="store_true", help="écrire le relevé en JSON")
    args = parser.parse_args(argv if argv is not None else sys.argv[1:])

    if args.gaps_delta:
        base_path, head_path = args.gaps_delta
        base = json.loads(Path(base_path).read_text(encoding="utf-8"))
        head = json.loads(Path(head_path).read_text(encoding="utf-8"))
        delta = gap_delta(base, head)
        if args.json:
            print(json.dumps(delta, ensure_ascii=False, indent=2))
        else:
            sys.stdout.write(render_gap_delta(delta))
        # Un trou INTRODUIT par la PR est un signal ; un trou hérité de la
        # base ne l'est pas (verdict borné au delta).
        introduced = len(delta["introduits"]) + len(delta["ponts_manquants_introduits"])
        return 1 if introduced else 0

    if not args.gaps:
        parser.print_help()
        return 0

    survey = gap_survey()
    if args.json:
        print(json.dumps(survey, ensure_ascii=False, indent=2))
    else:
        sys.stdout.write(render_gap_survey(survey))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
