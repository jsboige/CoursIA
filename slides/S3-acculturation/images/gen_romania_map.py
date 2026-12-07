"""Genere ``romania_map_ours.png`` : la carte routiere simplifiee de la Roumanie.

Redessinee pour le deck ``S3-acculturation`` (tranche T2 de l'EPIC #28828) a
partir de la seule donnee factuelle du chapitre 3 d'AIMA (Russell & Norvig,
*Artificial Intelligence: A Modern Approach*) : les villes et les distances
routieres, identiques dans les 3e et 4e editions. Le dessin de la figure
d'origine n'est pas repris : positions schematiques aux coordonnees reelles,
traces produits par matplotlib.

Le plus court chemin Arad -> Bucharest est calcule par Dijkstra (networkx) sur
ce graphe pondere, pas dessine a la main : la figure est une sortie de ce
script, reproductible par le lecteur. La vignette remplace ``img_016.png``
dans la diapositive « Agent explorateur ».

Usage : ``python slides/S3-acculturation/images/gen_romania_map.py``
"""
from __future__ import annotations

import math
import pathlib

import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt
import networkx as nx

# Villes : longitude, latitude (coordonnees geographiques reelles).
VILLES = {
    "Arad": (21.32, 46.17),
    "Bucharest": (26.10, 44.43),
    "Craiova": (23.82, 44.33),
    "Drobeta": (22.66, 44.63),
    "Eforie": (28.63, 44.06),
    "Fagaras": (24.97, 45.85),
    "Giurgiu": (25.97, 43.90),
    "Hirsova": (27.95, 44.68),
    "Iasi": (27.59, 47.16),
    "Lugoj": (21.90, 45.69),
    "Mehadia": (22.37, 44.90),
    "Neamt": (26.38, 46.98),
    "Oradea": (21.93, 47.07),
    "Pitesti": (24.87, 44.86),
    "Rimnicu Vilcea": (24.37, 45.10),
    "Sibiu": (24.15, 45.80),
    "Timisoara": (21.23, 45.75),
    "Urziceni": (26.65, 44.72),
    "Vaslui": (27.73, 46.64),
    "Zerind": (21.52, 46.62),
}

# Routes : distance en kilometres (table de la figure du chapitre 3 d'AIMA).
ROUTES = [
    ("Arad", "Zerind", 75),
    ("Arad", "Sibiu", 140),
    ("Arad", "Timisoara", 118),
    ("Zerind", "Oradea", 71),
    ("Oradea", "Sibiu", 151),
    ("Timisoara", "Lugoj", 111),
    ("Lugoj", "Mehadia", 70),
    ("Mehadia", "Drobeta", 75),
    ("Drobeta", "Craiova", 120),
    ("Sibiu", "Fagaras", 99),
    ("Sibiu", "Rimnicu Vilcea", 80),
    ("Fagaras", "Bucharest", 211),
    ("Rimnicu Vilcea", "Pitesti", 97),
    ("Rimnicu Vilcea", "Craiova", 146),
    ("Pitesti", "Craiova", 138),
    ("Pitesti", "Bucharest", 101),
    ("Bucharest", "Giurgiu", 90),
    ("Bucharest", "Urziceni", 85),
    ("Urziceni", "Hirsova", 98),
    ("Hirsova", "Eforie", 86),
    ("Urziceni", "Vaslui", 142),
    ("Vaslui", "Iasi", 92),
    ("Iasi", "Neamt", 87),
]

DEPART, ARRIVEE = "Arad", "Bucharest"

# Etiquettes : decalage en points depuis le centre du disque (dx, dy).
ETIQUETTES = {
    "Arad": (-16, 2),
    "Bucharest": (16, -20),
    "Craiova": (-2, -15),
    "Drobeta": (-16, -8),
    "Eforie": (0, -14),
    "Fagaras": (8, 10),
    "Giurgiu": (0, -14),
    "Hirsova": (8, 6),
    "Iasi": (8, 2),
    "Lugoj": (0, 10),
    "Mehadia": (-18, -10),
    "Neamt": (-8, 6),
    "Oradea": (-8, 6),
    "Pitesti": (-2, -13),
    "Rimnicu Vilcea": (-34, 1),
    "Sibiu": (0, 12),
    "Timisoara": (-20, 0),
    "Urziceni": (20, 6),
    "Vaslui": (10, -6),
    "Zerind": (-8, 8),
}

# Distances : decalage en points, et fraction de l'arete pour l'ancre
# (0.5 = milieu ; la fraction se compte depuis le premier sommet nomme ici).
DECALAGES = {
    ("Arad", "Zerind"): (-9, 0),
    ("Arad", "Sibiu"): (-2, 7),
    ("Arad", "Timisoara"): (-10, 0),
    ("Zerind", "Oradea"): (9, 0),
    ("Oradea", "Sibiu"): (-10, -3),
    ("Timisoara", "Lugoj"): (8, -6),
    ("Lugoj", "Mehadia"): (8, 0),
    ("Mehadia", "Drobeta"): (9, 0),
    ("Drobeta", "Craiova"): (0, 7, 0.72),
    ("Sibiu", "Fagaras"): (2, 10),
    ("Sibiu", "Rimnicu Vilcea"): (9, 2),
    ("Fagaras", "Bucharest"): (9, 0),
    ("Rimnicu Vilcea", "Pitesti"): (2, 9),
    ("Rimnicu Vilcea", "Craiova"): (-9, 1),
    ("Pitesti", "Craiova"): (0, -9),
    ("Pitesti", "Bucharest"): (0, 9),
    ("Bucharest", "Giurgiu"): (-9, 0),
    ("Bucharest", "Urziceni"): (9, 1),
    ("Urziceni", "Hirsova"): (0, -8),
    ("Hirsova", "Eforie"): (8, -2),
    ("Urziceni", "Vaslui"): (-9, 0),
    ("Vaslui", "Iasi"): (9, 0),
    ("Iasi", "Neamt"): (0, 7),
}

BLEU = "#2563EB"
BLEU_FONCE = "#1E40AF"
GRIS = "#9CA3AF"
GRIS_FONCE = "#4B5563"
VERT = "#16A34A"
ROUGE = "#DC2626"
TEXTE = "#111827"
COS_LAT = math.cos(math.radians(45.5))


def construire_graphe() -> nx.Graph:
    g = nx.Graph()
    for ville, (lon, lat) in VILLES.items():
        g.add_node(ville, x=lon * COS_LAT, y=lat)
    for a, b, km in ROUTES:
        g.add_edge(a, b, weight=km)
    return g


def etiquette_distance(ax, g: nx.Graph, a: str, b: str, sur_chemin: bool) -> None:
    """Ecrit la distance d'une arete a mi-route (ou a la fraction declaree)."""
    x1, y1 = g.nodes[a]["x"], g.nodes[a]["y"]
    x2, y2 = g.nodes[b]["x"], g.nodes[b]["y"]
    spec = DECALAGES.get((a, b)) or DECALAGES.get((b, a)) or (0, 6 if sur_chemin else 4)
    dx, dy = spec[0], spec[1]
    t = spec[2] if len(spec) == 3 and (a, b) in DECALAGES else 0.5
    ax.annotate(
        str(g.edges[a, b]["weight"]), (x1 + t * (x2 - x1), y1 + t * (y2 - y1)),
        textcoords="offset points", xytext=(dx, dy), ha="center", va="center",
        fontsize=6.5 if sur_chemin else 5.9,
        color=BLEU_FONCE if sur_chemin else GRIS_FONCE,
        fontweight="bold" if sur_chemin else "normal",
        zorder=4 if sur_chemin else 2,
        bbox=dict(boxstyle="square,pad=0.05", fc="white", ec="none", alpha=0.85),
    )


def verifier_etiquettes(fig, ax, g: nx.Graph) -> int:
    """Rend le nombre de defauts de compose parmi les etiquettes.

    Controle geometrique du compose : deux textes superposes, ou une etiquette
    qui recouvre un sommet, sont illisibles quelle que soit la taille
    d'affichage. Rend 0 quand aucune etiquette n'est en default.
    """
    fig.canvas.draw()
    rendu = fig.canvas.get_renderer()
    boites = [
        (art.get_text(), art.get_window_extent(rendu).expanded(1.06, 1.12))
        for art in ax.texts
    ]
    defauts = 0
    for i, (ti, bi) in enumerate(boites):
        for tj, bj in boites[i + 1:]:
            if bi.overlaps(bj):
                defauts += 1
                print(f"chevauchement d'etiquettes : « {ti} » / « {tj} »")
    sommets = [
        (ville, ax.transData.transform((g.nodes[ville]["x"], g.nodes[ville]["y"])))
        for ville in g.nodes
    ]
    for ti, bi in boites:
        for ville, (px, py) in sommets:
            if bi.contains(px, py):
                defauts += 1
                print(f"etiquette « {ti} » recouvre le sommet « {ville} »")
    return defauts


def main() -> None:
    g = construire_graphe()
    chemin = nx.dijkstra_path(g, DEPART, ARRIVEE, weight="weight")
    total = nx.dijkstra_path_length(g, DEPART, ARRIVEE, weight="weight")
    aretes_chemin = {frozenset((a, b)) for a, b in zip(chemin, chemin[1:])}
    print(
        f"{len(g.nodes)} villes, {g.number_of_edges()} routes ; "
        f"chemin le plus court {DEPART} -> {ARRIVEE} : "
        f"{' / '.join(chemin)} = {total} km"
    )

    fig, ax = plt.subplots(figsize=(4.3, 2.75), dpi=300)
    ax.set_aspect("equal")
    ax.axis("off")

    # Routes hors chemin : gris clair.
    for a, b, _km in ROUTES:
        if frozenset((a, b)) in aretes_chemin:
            continue
        ax.plot(
            [g.nodes[a]["x"], g.nodes[b]["x"]],
            [g.nodes[a]["y"], g.nodes[b]["y"]],
            color=GRIS, lw=0.9, zorder=1,
        )
        etiquette_distance(ax, g, a, b, sur_chemin=False)

    # Routes du chemin le plus court : bleu epais, distances en gras.
    for a, b in zip(chemin, chemin[1:]):
        ax.plot(
            [g.nodes[a]["x"], g.nodes[b]["x"]],
            [g.nodes[a]["y"], g.nodes[b]["y"]],
            color=BLEU, lw=2.2, solid_capstyle="round", zorder=3,
        )
        etiquette_distance(ax, g, a, b, sur_chemin=True)

    # Villes : disque plein sur le chemin, disque clair ailleurs.
    for ville, (x, y) in ((v, (g.nodes[v]["x"], g.nodes[v]["y"])) for v in g.nodes):
        sur_chemin = ville in chemin
        ax.scatter(
            [x], [y], s=30 if sur_chemin else 16,
            facecolors=BLEU if sur_chemin else "white",
            edgecolors=BLEU_FONCE if sur_chemin else GRIS_FONCE,
            linewidths=0.9, zorder=5,
        )

    # Depart et arrivee : anneau de couleur.
    for ville, couleur in ((DEPART, VERT), (ARRIVEE, ROUGE)):
        ax.scatter(
            [g.nodes[ville]["x"]], [g.nodes[ville]["y"]], s=110,
            facecolors="none", edgecolors=couleur, linewidths=1.3, zorder=6,
        )

    for ville in g.nodes:
        dx, dy = ETIQUETTES[ville]
        sur_chemin = ville in chemin
        ax.annotate(
            ville, (g.nodes[ville]["x"], g.nodes[ville]["y"]),
            textcoords="offset points", xytext=(dx, dy), ha="center", va="center",
            fontsize=7.0, zorder=7,
            color=BLEU_FONCE if sur_chemin else TEXTE,
            fontweight="bold" if sur_chemin else "normal",
        )

    fig.tight_layout(pad=0.1)
    defauts = verifier_etiquettes(fig, ax, g)
    out = pathlib.Path(__file__).with_name("romania_map_ours.png")
    fig.savefig(out, bbox_inches="tight", pad_inches=0.02, facecolor="white")
    plt.close(fig)
    print(f"ecrit {out} ({out.stat().st_size} octets)")
    if defauts:
        raise SystemExit(f"{defauts} defaut(s) de compose parmi les etiquettes")


if __name__ == "__main__":
    main()
