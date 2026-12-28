#!/usr/bin/env python3
"""Génère docs/curriculum/prerequis.qmd — carte des prérequis dérivée de la taxonomie.

La carte ne se dessine pas à la main : les arêtes carnet -> carnet sont dérivées
des prérequis conceptuels de docs/curriculum/taxonomy/*.json, et la page entière
est réécrite par ce script (patron COURSE_CATALOG : artefact généré, jamais édité).

Algorithme (dérivation carnet -> carnet) :
    un concept ENSEIGNÉ dans le carnet A (via ses citations) qui PRÉREQUIERT un
    concept enseigné dans le carnet B crée l'arête B --> A (« B précède A »).
    Les références de prérequis se résolvent par id (UUID) puis par chemin.

Les liens inter-séries se publient en deux mesures séparées (`derive_edges` pour
les arêtes de prérequis, `derive_notion_bridges` pour les ponts de notion) : une
notion citée dans un carnet d'une autre série, ou alignée par `matches` avec une
notion d'une autre série, relève de la seconde — un prérequis ne la fait pas
apparaître.

Usage :
    python3 scripts/curriculum/generate_prereq_map.py            # écrit la page
    python3 scripts/curriculum/generate_prereq_map.py --check    # exit 1 si périmée
    python3 scripts/curriculum/generate_prereq_map.py --stdout   # affiche sans écrire

La couverture de chaque série est mesurée contre l'inventaire RÉEL du disque
(*.ipynb sous le dossier de la série), jamais contre la liste auto-déclarée par
la taxonomie : une série qui ne cite qu'une partie de ses carnets est partielle
même si sa liste `notebooks` est courte. Un carnet rangé hors du dossier de sa
série compte pour lui-même, jamais pour son dossier hôte (`real_inventory`).

`--check` compare UNIQUEMENT la partie dérivée de la taxonomie (#27657, DM
coordinateur 2026-11-24) : le bloc « Couverture des séries » est mesuré contre
le DISQUE, donc chaque carnet fusionné hors taxonomie le ferait re-périmer —
la page commise ne peut jamais tenir cette comparaison, et une PR de contenu
serait accusée d'une dérive qu'elle ne cause pas. La fraîcheur de ce bloc
appartient à la régénération périodique (catalog-cron, quarto-pages-deploy :
il est régénéré avant chaque rendu), pas à un prédicat absolu sur les PRs.
Le marqueur COVERAGE_BEGIN / COVERAGE_END borne ce bloc.

Issue : #27556 (carte des prérequis, Pli 4.2 de l'Epic #24993).
"""

from __future__ import annotations

import sys

from prereq_map_derive import (
    REPO_ROOT,
    TAXONOMY_DIR,
    derive_edges,
    derive_notion_bridges,
    group_citation_bridges,
    load_series,
    nb_base,
    real_inventory,
    relocated_notebooks,
    tree_notebooks,
)

OUTPUT = REPO_ROOT / "docs" / "curriculum" / "prerequis.qmd"
PILOT = "z3-linq2z3"

# Bloc de couverture : mesuré contre le disque, donc HORS du prédicat `--check`.
# Les marqueurs restent dans la page commise pour que la comparaison soit stable.
COVERAGE_BEGIN = "<!-- COVERAGE-INVENTAIRE-DISQUE:BEGIN -->"
COVERAGE_END = "<!-- COVERAGE-INVENTAIRE-DISQUE:END -->"

# Le dossier de la page dans l'arbre du site : docs/curriculum/ -> racine = ../../
SITE_ROOT_FROM_PAGE = "../../"


# --------------------------------------------------------------- utilitaires --


def esc_label(text: str) -> str:
    """Étiquette mermaid : le guillemet ferme la chaîne, le dièse ouvre une entité."""
    return str(text).replace('"', "'").replace("#", "♯")


def esc_cell(text: str) -> str:
    """Cellule de tableau markdown : la barre verticale sépare les colonnes."""
    return str(text).replace("|", "\\|")


def site_url(repo_path: str) -> str:
    """Chemin du carnet rendu, depuis docs/curriculum/."""
    repo_path = repo_path.replace("\\", "/")
    if repo_path.endswith(".ipynb"):
        repo_path = repo_path[: -len(".ipynb")] + ".html"
    return SITE_ROOT_FROM_PAGE + repo_path


# -------------------------------------------------------------------- données --


# --------------------------------------------------------------------- sortie --


def mermaid_drawn(edges: dict[tuple[str, str], int], series: dict) -> list[tuple[str, str]]:
    """Arêtes effectivement dessinées : les deux carnets appartiennent à la série.

    Source unique du décompte affiché par la page ET par le résumé de génération :
    les deux chiffres ne peuvent pas diverger.
    """
    paths = {e["repository_path"].replace("\\", "/") for e in tree_notebooks(series)}
    return sorted((src, dst) for src, dst in edges if src in paths and dst in paths)


# Plages de carnets : regroupement ÉDITORIAL du générateur, pas une donnée de la
# taxonomie. Il ne sert qu'à rendre la carte lisible — 26 des 33 arêtes du pilote
# partent des carnets 01 et 02 vers tous les carnets 10 à 20, ce qui impose sinon
# un rang de quatorze nœuds dont les étiquettes deviennent illisibles.
CHAPTERS = (
    ("A", "Carnets 01–04", 4),
    ("B", "Carnets 05–09", 9),
    ("C", "Carnets 10–20", 99),
)


def chapter_of(repo_path: str) -> str:
    """Plage d'un carnet, d'après le numéro qui identifie son rang dans la série.

    Deux formes de nom coexistent : l'ancienne, où le rang préfixe le nom
    (`01_Linq2Z3_Intro.ipynb`), et celle du canon #16231, où le préfixe de
    série précède le rang (`Linq2Z3-01-Intro-CSharp.ipynb`). Le rang est donc
    cherché comme le PREMIER jeton entier du nom, quel que soit le séparateur :
    lire le début du nom ne reconnaît plus qu'un jeton entier (le nom canonique
    commence par le préfixe de série), et les carnets renommés disparaissaient
    alors de la carte -- ils n'étaient ni dans une plage ni dans un nœud.
    Règle valable pour le seul pilote z3-linq2z3 : tout autre pilote doit
    re-vérifier CHAPTERS, car le premier jeton entier d'une série à
    sous-numérotation (Audio-02-01-…) n'est pas le rang dans la sous-série.
    """
    base = nb_base(repo_path)
    if base.endswith(".ipynb"):
        base = base[: -len(".ipynb")]
    number = 0
    for token in base.replace("-", "_").split("_"):
        if token.isdigit():
            number = int(token)
            break
    if not number:
        return ""
    for key, _label, upper in CHAPTERS:
        if number <= upper:
            return key
    return ""


def _chapter_label(key: str) -> str:
    return next((label for k, label, _upper in CHAPTERS if k == key), key)


def flowchart_direction(nodes: list[str], edges: list[tuple[str, str]]) -> str:
    """Orientation qui garde les étiquettes lisibles, mesurée sur la forme du graphe.

    Un rang large est le piège : en TB ses nœuds s'alignent en largeur (onze
    carnets cibles ont donné 3226 px de large, texte rendu à 25 %), alors qu'en LR
    ils s'empilent en hauteur. Une chaîne, elle, devient une ligne interminable en
    LR (1990 px de large mesurés) et se lit très bien en TB.
    """
    level = {node: 0 for node in nodes}
    for _ in range(len(nodes)):
        changed = False
        for before, after in edges:
            if level[after] < level[before] + 1:
                level[after] = level[before] + 1
                changed = True
        if not changed:
            break
    widest = max((sum(1 for value in level.values() if value == rank) for rank in set(level.values())), default=0)
    return "LR" if widest > 3 else "TB"


def overview_source(series: dict, edges: dict[tuple[str, str], int]) -> tuple[str, dict[str, int]]:
    """Vue d'ensemble : un nœud par plage, une arête par flux entre plages.

    Les arêtes internes à une plage ne sont pas dessinées ici (une boucle sur un
    nœud de plage ne dirait rien) ; le décompte part dans la légende.
    """
    drawn = mermaid_drawn(edges, series)
    weights: dict[tuple[str, str], int] = {}
    internal: dict[str, int] = {}
    for before, after in drawn:
        key_before, key_after = chapter_of(before), chapter_of(after)
        if not key_before or not key_after:
            continue
        if key_before == key_after:
            internal[key_before] = internal.get(key_before, 0) + 1
        else:
            weights[(key_before, key_after)] = weights.get((key_before, key_after), 0) + 1

    counts = {
        key: sum(1 for entry in tree_notebooks(series) if chapter_of(entry["repository_path"]) == key)
        for key, _label, _upper in CHAPTERS
    }
    keys = [key for key, _label, _upper in CHAPTERS if counts.get(key)]
    lines = [f"flowchart {flowchart_direction(keys, list(weights))}"]
    for key, label, _upper in CHAPTERS:
        if key not in keys:
            continue
        lines.append(f'  {key}["{esc_label(label)}<br/>{counts[key]} carnets"]')
    for (key_before, key_after), weight in sorted(weights.items()):
        plural = "s" if weight > 1 else ""
        lines.append(f"  {key_before} -->|{weight} arête{plural}| {key_after}")
    return "\n".join(lines), internal


def detail_source(series: dict, edges: dict[tuple[str, str], int], key: str) -> tuple[str, int]:
    """Détail d'une plage : ses carnets, plus les carnets d'autres plages qui les alimentent.

    Les nœuds d'entrée venus d'une autre plage sont arrondis — sans eux la carte
    de la plage C perdrait ses deux sources et paraîtrait sans prérequis.
    """
    entries = [e for e in tree_notebooks(series) if chapter_of(e["repository_path"]) == key]
    if not entries:
        return "", 0
    in_chapter = {e["repository_path"].replace("\\", "/") for e in entries}
    drawn = mermaid_drawn(edges, series)
    feeding = {
        before
        for before, after in drawn
        if after in in_chapter and chapter_of(before) != key and chapter_of(before)
    }

    ordered = [e for e in tree_notebooks(series) if e["repository_path"].replace("\\", "/") in feeding]
    ordered += entries
    node_paths = [e["repository_path"].replace("\\", "/") for e in ordered]
    inside = [(a, b) for a, b in drawn if b in in_chapter and a in set(node_paths)]
    direction = flowchart_direction(node_paths, inside)

    id_of: dict[str, str] = {}
    # La direction se pose AUSSI dans le sous-graphe : mermaid 11 ne la fait pas
    # hériter du diagramme, et un sous-graphe reste en TB même quand le diagramme
    # est déclaré LR.
    lines = [
        f"flowchart {direction}",
        f'  subgraph S["{esc_label(_chapter_label(key))}"]',
        f"    direction {direction}",
    ]
    for entry in ordered:
        repo_path = entry["repository_path"].replace("\\", "/")
        node_id = f"n{len(id_of) + 1:02d}"
        id_of[repo_path] = node_id
        num = (entry.get("path") or repo_path).replace("\\", "/").rsplit("/", 1)[-1]
        label = esc_label(f"{num} — {entry.get('label_fr') or nb_base(repo_path)}")
        shape = ("(", ")") if repo_path in feeding else ("[", "]")
        lines.append(f"    {node_id}{shape[0]}\"{label}\"{shape[1]}")
    lines.append("  end")

    for before, after in inside:
        lines.append(f"  {id_of[before]} --> {id_of[after]}")

    for repo_path, node_id in id_of.items():
        lines.append(f'  click {node_id} href "{site_url(repo_path)}" "Ouvrir le carnet"')

    return "\n".join(lines), len(inside)


def concepts_table(series: dict) -> str:
    rows = ["| Carnet | Notions enseignées (taxonomie) |", "|---|---|"]
    for entry in tree_notebooks(series):
        repo_path = entry["repository_path"].replace("\\", "/")
        labels = series["concepts_in_nb"].get(repo_path)
        notions = esc_cell(" · ".join(labels)) if labels else "—"
        label = esc_cell(entry.get("label_fr") or nb_base(repo_path))
        rows.append(f"| [{label}]({site_url(repo_path)}) | {notions} |")
    return "\n".join(rows)


def coverage_table(series_list: list[dict], pilot: dict | None) -> tuple[str, list[str]]:
    rows = ["| Série | Notions citées | Carnets cités / réels | Couverture |", "|---|---|---|---|"]
    notes: list[str] = []
    # Deux séries peuvent partager un nom d'affichage (tweety et semanticweb
    # s'appellent toutes deux « SymbolicAI ») : la clé de fichier départage.
    name_counts: dict[str, int] = {}
    for series in series_list:
        name_counts[series["name"]] = name_counts.get(series["name"], 0) + 1
    for series in sorted(series_list, key=lambda s: s["key"]):
        cited = {nb for nbs in series["taught"].values() for nb in nbs}
        taught = sum(1 for nbs in series["taught"].values() if nbs)
        real_set = real_inventory(series)
        cited_real = cited & real_set

        display = series["name"]
        if name_counts.get(display, 0) > 1:
            display = f"{display} (`{series['key']}`)"
        name = esc_cell(display + (" *(pilote)*" if series is pilot else ""))
        if not real_set:
            mark = "non mesurée"
            notes.append(f"`{series['key']}` : aucun carnet réel trouvé sous le dossier de la série")
        else:
            relocated = sorted(relocated_notebooks(series))
            if relocated:
                hosts = sorted({nb.rsplit("/", 1)[0] for nb in relocated})
                notes.append(
                    f"`{series['key']}` : {len(relocated)} carnet(s) cité(s) rangé(s) hors du dossier "
                    f"de la série ({', '.join(f'`{h}`' for h in hosts)}), compté(s) à part — "
                    "le dossier hôte n'entre pas dans l'inventaire"
                )
        if not real_set:
            mark = "non mesurée"
        elif len(cited_real) == len(real_set):
            mark = "complète"
        else:
            mark = f"{100 * len(cited_real) // len(real_set)} %"
        rows.append(
            f"| {name} | {taught} / {len(series['concepts'])} | "
            f"{len(cited_real)} / {len(real_set)} | {mark} |"
        )
    return "\n".join(rows), notes


def series_display(series_list: list[dict]) -> dict[str, str]:
    """Nom affiché de chaque série, départagé par sa clé quand le nom est partagé."""
    counts: dict[str, int] = {}
    for series in series_list:
        counts[series["name"]] = counts.get(series["name"], 0) + 1
    return {
        series["key"]: series["name"]
        + (f" (`{series['key']}`)" if counts[series["name"]] > 1 else "")
        for series in series_list
    }


def series_of_paths(series_list: list[dict]) -> dict[str, str]:
    """Chemin de carnet -> clé de la série qui le déclare.

    Une arête inter-séries est dérivée sur des chemins de carnets ; la carte, elle,
    se dessine par série. Le premier déclarant gagne, l'ordre de `series_list`
    étant stable, pour que deux séries qui citent le même carnet ne fassent pas
    osciller la page.
    """
    mapping: dict[str, str] = {}
    for series in series_list:
        for entry in tree_notebooks(series):
            path = entry["repository_path"].replace("\\", "/")
            mapping.setdefault(path, series["key"])
    return mapping


def _short(text: str, limit: int = 34) -> str:
    """Raccourcit une étiquette à un mot près : un libellé de notion peut faire 60 c.

    Mesuré au rendu (2026-12-03) : deux libellés longs sur des arêtes voisines se
    chevauchent, et la ligne du graphe devient illisible bien avant de déborder.
    Les tables sous la carte portent le libellé entier — la carte n'a besoin que
    d'identifier la notion.
    """
    text = str(text)
    if len(text) <= limit:
        return text
    cut = text[:limit].rsplit(" ", 1)[0].rstrip(",;:")
    return f"{cut}…"


def _edge_label(notions: list[str], plural: str) -> str:
    """Étiquette d'arête, QUOTÉE : une parenthèse non quotée casse le parse mermaid.

    Mesuré le 2026-12-03 contre le moteur (mermaid 10.9.1) : `A ---|Ordonnancement
    d'atelier (Job-Shop)| B` lève « Parse error » — la parenthèse ouvrante y est lue
    comme une forme de nœud — alors que la même étiquette entre guillemets passe.
    Les étiquettes de nœuds sont déjà quotées ; celle de l'arête l'est ici.
    """
    if len(notions) == 1:
        return esc_label(_short(notions[0]))
    return esc_label(f"{len(notions)} {plural}")


def inter_series_source(
    series_list: list[dict],
    cross: list[dict],
    bridges: list[dict],
    display: dict[str, str],
) -> str:
    """Carte des liens inter-séries : flèche pointillée = prérequis, trait plein = notion.

    Deux relations distinctes, deux styles : `cross` porte les prérequis dont la
    notion appartient à une autre série (`derive_edges`), `bridges` les notions
    citées ou alignées de part et d'autre (`derive_notion_bridges`). Aucune n'est
    déduite de l'autre — c'est la leçon du 28/11, où la carte publiait un zéro de
    prérequis comme si c'était un zéro de liens.

    Le prérequis garde sa flèche : il se lit « A exige une notion de B ». Les ponts
    de notion se dessinent **sans direction** : deux séries qui se citent
    mutuellement ne sont pas deux flèches opposées, c'est une notion partagée. Le
    sens déclaré (qui cite qui, qui aligne quoi) reste dans les tables en dessous.

    Rend la chaîne vide quand il n'y a rien à dessiner : une section sans arête
    ne porte pas de diagramme vide, qui se lirait comme un rendu cassé.
    """
    by_path = series_of_paths(series_list)
    needs: dict[tuple[str, str], list[str]] = {}
    shared: dict[tuple[str, str], list[str]] = {}
    for edge in cross:
        source = by_path.get(str(edge["from"]).replace("\\", "/"))
        target = by_path.get(str(edge["to"]).replace("\\", "/"))
        if not source or not target or source == target:
            continue
        needs.setdefault((source, target), []).append(edge["concept"])
    for bridge in bridges:
        source, target = bridge.get("from_key") or "", bridge.get("to_key") or ""
        if not source or not target or source == target:
            continue
        shared.setdefault(tuple(sorted((source, target))), []).append(bridge["notion"])

    if not needs and not shared:
        return ""

    ordered = sorted(set(needs) | set(shared))
    keys: list[str] = []
    for source, target in ordered:
        for key in (source, target):
            if key not in keys:
                keys.append(key)
    direction = flowchart_direction(keys, list(ordered))

    node_id: dict[str, str] = {key: f"s{index}" for index, key in enumerate(keys)}
    lines = [f"flowchart {direction}"]
    for key in keys:
        lines.append(f'    {node_id[key]}["{esc_label(display.get(key, key))}"]')
    for (source, target), notions in sorted(needs.items()):
        label = _edge_label(notions, "prérequis")
        lines.append(f'    {node_id[source]} -.->|"{label}"| {node_id[target]}')
    for (source, target), notions in sorted(shared.items()):
        label = _edge_label(notions, "notions")
        lines.append(f'    {node_id[source]} ---|"{label}"| {node_id[target]}')
    return "\n".join(lines)


def inter_series_section(
    series_list: list[dict],
    cross: list[dict],
    bridges: list[dict],
    unresolved: int,
    total_refs: int,
) -> str:
    """Section « Liens inter-séries » : arêtes de prérequis et ponts de notion.

    Les deux frontières se mesurent séparément : une arête de prérequis ne dit
    pas qu'une notion est partagée, et un pont de notion ne dit pas qu'un carnet
    en exige un autre. La section publie les deux, chacune avec son compte.
    """
    display = series_display(series_list)
    parts = [
        "## Liens inter-séries\n",
        "Deux relations franchissent une frontière de série, et la carte publie les\n"
        "deux, mesurées à la génération : un **prérequis** dont la notion appartient à\n"
        "une autre série (une arête), ou une **notion** enseignée ou alignée de part et\n"
        "d'autre (un pont de notion). Le compte suit la taxonomie, pas un dessin.\n",
    ]

    graph = inter_series_source(series_list, cross, bridges, display)
    if graph:
        parts.append(
            "### Carte des liens inter-séries\n"
            "\n"
            "Une flèche pointillée est un prérequis dont la notion appartient à une autre\n"
            "série ; un trait plein relie deux séries qui partagent une notion citée ou\n"
            "alignée. Les deux se mesurent à la génération, sur la taxonomie seule.\n"
            "\n"
            "```{mermaid}\n" + graph + "\n```\n"
        )

    parts.append("### Arêtes de prérequis inter-séries\n")
    if cross:
        rows = ["| Depuis (prérequis) | Vers | Notion requise | Pour |", "|---|---|---|---|"]
        for edge in cross:
            rows.append(
                f"| [{nb_base(edge['from'])}]({site_url(edge['from'])}) "
                f"| [{nb_base(edge['to'])}]({site_url(edge['to'])}) "
                f"| {esc_cell(edge['concept'])} "
                f"| {esc_cell(edge['needed_by'])} |"
            )
        parts.append(
            f"{len(cross)} arête(s) inter-séries mesurée(s) à la génération :\n\n"
            + "\n".join(rows)
            + "\n"
        )
    else:
        parts.append(
            f"Aucune : sur {total_refs} référence(s) de prérequis lue(s), "
            f"{unresolved} non résolue(s), aucune ne résout dans une autre série —\n"
            "les prérequis référencés restent tous dans leur série d'origine.\n"
        )

    parts.append("### Notions qui relient les séries\n")
    citations = group_citation_bridges(bridges)
    alignements = [bridge for bridge in bridges if bridge["kind"] == "alignement"]
    if not citations and not alignements:
        parts.append(
            "Aucune : aucune notion d'une série n'est citée dans un carnet d'une autre\n"
            "série, et aucun alignement entre séries n'est déclaré dans la taxonomie.\n"
        )
        return "\n".join(parts).rstrip("\n") + "\n"

    if citations:
        rows = [
            "| Notion | Série de la notion | Série du carnet | Carnet | Cellules |",
            "|---|---|---|---|---|",
        ]
        for row in citations:
            cells = ", ".join(f"`{cell}`" for cell in row["cells"]) or "—"
            rows.append(
                f"| {esc_cell(row['notion'])} "
                f"| {esc_cell(display.get(row['from_key'], row['from_name']))} "
                f"| {esc_cell(display.get(row['to_key'], row['to_name']))} "
                f"| [{nb_base(row['notebook'])}]({site_url(row['notebook'])}) "
                f"| {cells} |"
            )
        parts.append(
            f"{len(citations)} pont(s) de notion mesuré(s) à la génération : une notion\n"
            "citée dans un carnet d'une autre série.\n\n"
            + "\n".join(rows)
            + "\n"
        )
    if alignements:
        rows = [
            "| Notion | Série | Notion alignée | Série | Alignement |",
            "|---|---|---|---|---|",
        ]
        for bridge in alignements:
            rows.append(
                f"| {esc_cell(bridge['notion'])} "
                f"| {esc_cell(display.get(bridge['from_key'], bridge['from_name']))} "
                f"| {esc_cell(bridge['target_notion'])} "
                f"| {esc_cell(display.get(bridge['to_key'], bridge['to_name']))} "
                f"| {esc_cell(bridge.get('match_kind') or '—')} |"
            )
        parts.append(
            f"{len(alignements)} alignement(s) déclaré(s) entre séries :\n\n"
            + "\n".join(rows)
            + "\n"
        )
    return "\n".join(parts).rstrip("\n") + "\n"


def render_page(
    series_list: list[dict],
    edges: dict[tuple[str, str], int],
    cross: list[dict],
    bridges: list[dict],
    unresolved: int,
    total_refs: int,
) -> str:
    pilot = next((s for s in series_list if s["key"] == PILOT), None)
    if pilot is None:
        raise SystemExit(f"série pilote '{PILOT}' absente de {TAXONOMY_DIR}")

    drawn = mermaid_drawn(edges, pilot)
    node_count = len(tree_notebooks(pilot))
    overview, internal = overview_source(pilot, edges)
    details = [(key, label, detail_source(pilot, edges, key)) for key, label, _upper in CHAPTERS]
    coverage, notes = coverage_table(series_list, pilot)

    parts: list[str] = []
    parts.append(
        "---\n"
        'title: "Carte des prérequis"\n'
        'description: "Dépendances entre carnets dérivées de la taxonomie conceptuelle — '
        'régénérées avant chaque rendu de déploiement."\n'
        # Le projet rend les cellules avec echo:true (les carnets affichent leur
        # code) ; ici le « code » est le source mermaid de la carte, du bruit de
        # 100 lignes au-dessus du diagramme. `#| echo: false` DANS le bloc n'est
        # pas reconnu par ce build (la ligne part chez mermaid -> syntax error),
        # l'option se pose donc au niveau du document.
        "format:\n"
        "  html:\n"
        "    echo: false\n"
        "---\n"
    )
    parts.append(
        "<!-- FICHIER GÉNÉRÉ — ne pas éditer à la main.\n"
        "     Source     : docs/curriculum/taxonomy/*.json\n"
        "     Générateur : scripts/curriculum/generate_prereq_map.py\n"
        "     La CI de déploiement le rejoue avant chaque rendu du site. -->\n"
    )
    parts.append(
        "Cette page ne se dessine jamais à la main : la carte, les tables et les comptes\n"
        "sont **générés** depuis la taxonomie conceptuelle du dépôt\n"
        "(`docs/curriculum/taxonomy/`, issue #24993), par\n"
        "[`scripts/curriculum/generate_prereq_map.py`]"
        "(https://github.com/jsboige/CoursIA/blob/main/scripts/curriculum/generate_prereq_map.py).\n"
        "Une mise à jour de la taxonomie (nouveau carnet, nouvelle notion, nouveau\n"
        "prérequis) se propage au prochain rendu du site, sans retouche de cette page.\n"
    )
    parts.append(
        "## Comment lire la carte\n"
        "\n"
        "- Chaque **nœud** est un carnet de la série ; chaque **flèche** `A -> B` se lit\n"
        "  « le carnet A enseigne une notion prérequise par le carnet B » : suivez les\n"
        "  flèches pour savoir quoi ouvrir avant.\n"
        "- L'arête est **dérivée, pas déclarée** : elle existe parce qu'une notion citée\n"
        "  dans B référence comme prérequis une notion citée dans A. Les références non\n"
        "  résolues sont comptées sous la carte plutôt que silencieusement ignorées.\n"
        f"- La série pilote est **{pilot['name']}**. La table « Couverture des séries »,\n"
        "  plus bas, mesure chaque série — la pilote comprise — contre l'inventaire\n"
        "  réel du disque.\n"
    )
    parts.append(f"## Carte — {pilot['name']} (série pilote)\n")
    parts.append(
        "La carte est scindée en une vue d'ensemble puis un détail par plage de carnets :\n"
        "les carnets 01 et 02 sont les prérequis de presque tout le catalogue, et un\n"
        "diagramme unique de vingt nœuds rendrait chaque étiquette illisible. Les plages\n"
        "sont un regroupement de lecture du générateur, pas une donnée de la taxonomie.\n"
    )

    parts.append("### Vue d'ensemble\n")
    parts.append("```{mermaid}\n" + overview + "\n```\n")
    inside_parts = " · ".join(
        f"**{_chapter_label(key)}** {count} arête(s)" for key, count in sorted(internal.items())
    )
    parts.append(
        "Le nombre porté par une flèche compte les arêtes carnet→carnet entre deux\n"
        f"plages ; les arêtes internes restent dans les détails ({inside_parts or 'aucune'}).\n"
    )

    for key, label, (source, count) in details:
        if not source:
            continue
        parts.append(f"### Détail — {label}\n")
        parts.append("```{mermaid}\n" + source + "\n```\n")

    parts.append(
        f"Mesuré à la génération : **{len(drawn)} arêtes** carnet→carnet sur "
        f"**{node_count} carnets**, {unresolved} référence(s) de prérequis non "
        f"résolue(s) sur {total_refs}. Chaque flèche se lit « le carnet source est un "
        "prérequis du carnet cible » ; le nombre d'arêtes suit la taxonomie, pas un dessin.\n"
        "Dans les détails, un nœud **arrondi** est un carnet d'une autre plage, rappelé\n"
        "comme entrée : sans lui la plage paraîtrait sans prérequis.\n"
    )
    parts.append("## Notions par carnet\n")
    parts.append(concepts_table(pilot) + "\n")
    parts.append(
        "## Couverture des séries\n"
        "\n"
        "La carte ci-dessus se dessine pour la série pilote ; cette table mesure, pour\n"
        "chaque série, la part des carnets **réellement présents sur le disque** que la\n"
        "taxonomie cite. Le dénominateur est l'inventaire mesuré (`*.ipynb` sous le\n"
        "dossier de la série), jamais la liste que la taxonomie déclare : une série qui\n"
        "ne cite qu'une partie de ses carnets reste partielle même si sa liste est courte.\n"
        "\n"
        "Ce bloc suit l'inventaire du disque : il est régénéré avant chaque rendu du\n"
        "site, et la garde de fraîcheur de la PR compare le reste de la page.\n"
        + COVERAGE_BEGIN + "\n\n" + coverage + "\n"
    )
    if notes:
        parts.append("\nNotes de mesure : " + " ; ".join(notes) + ".\n")
    parts.append(COVERAGE_END + "\n")
    parts.append(inter_series_section(series_list, cross, bridges, unresolved, total_refs))

    return "\n".join(parts).rstrip("\n") + "\n"


def strip_disk_measured(page: str) -> str:
    """Retire de la page le bloc mesuré contre le disque (cf. COVERAGE_BEGIN).

    C'est l'objet de la comparaison `--check` : tout le reste de la page dérive
    de la taxonomie et du générateur seuls, donc une page commise qui en diffère
    est périmée. Le bloc de couverture, lui, dépend des carnets présents sur le
    disque : le comparer condamnerait toute PR ajoutant un carnet hors taxonomie.
    """
    begin = page.find(COVERAGE_BEGIN)
    end = page.find(COVERAGE_END)
    if begin == -1 or end == -1 or end < begin:
        # Page sans bloc délimité (antérieure aux marqueurs) : tout comparer.
        return page
    return page[:begin] + page[end + len(COVERAGE_END) :]


# ----------------------------------------------------------------------- main --


def main(argv: list[str]) -> int:
    series_list, by_id, by_path = load_series()
    edges, cross, unresolved, total_refs = derive_edges(series_list, by_id, by_path)
    bridges = derive_notion_bridges(series_list, by_id)
    page = render_page(series_list, edges, cross, bridges, unresolved, total_refs)

    if "--stdout" in argv:
        sys.stdout.write(page)
        return 0

    if "--check" in argv:
        current = OUTPUT.read_text(encoding="utf-8") if OUTPUT.exists() else ""
        if strip_disk_measured(current) != strip_disk_measured(page):
            print(
                f"PÉRIMÉ : {OUTPUT.relative_to(REPO_ROOT)} — relancer sans --check "
                "(le bloc de couverture, mesuré contre le disque, est hors comparaison)",
                file=sys.stderr,
            )
            return 1
        stale_block = current != page
        verdict = "À JOUR" if not stale_block else "À JOUR (bloc de couverture seul périmé)"
        print(f"{verdict} : {OUTPUT.relative_to(REPO_ROOT)}")
        return 0

    OUTPUT.parent.mkdir(parents=True, exist_ok=True)
    previous = OUTPUT.read_text(encoding="utf-8") if OUTPUT.exists() else None
    if previous == page:
        print(f"INCHANGÉ : {OUTPUT.relative_to(REPO_ROOT)}")
    else:
        OUTPUT.write_text(page, encoding="utf-8", newline="\n")
        print(f"ÉCRIT : {OUTPUT.relative_to(REPO_ROOT)}")

    pilot = next(s for s in series_list if s["key"] == PILOT)
    drawn = sum(1 for _src, _dst in mermaid_drawn(edges, pilot))
    nodes = len(tree_notebooks(pilot))
    print(
        f"mesure : {drawn} arêtes dessinées sur {nodes} carnets (pilote {PILOT}), "
        f"{len(edges)} arêtes toutes séries, "
        f"{unresolved} référence(s) non résolue(s) / {total_refs}, "
        f"{len(cross)} arête(s) de prérequis inter-séries, "
        f"{len(bridges)} pont(s) de notion inter-séries, {len(series_list)} séries"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main(sys.argv[1:]))