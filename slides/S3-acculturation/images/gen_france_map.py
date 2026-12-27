"""Genere ``france_map_ours.png`` : la carte routiere simplifiee de la France.

Redessinee pour le deck ``S3-acculturation`` (issue #30640, dans la suite de la
tranche Roumanie #28828) comme exemple canonique de probleme d'itineraire. Elle
reprend l'architecture de ``gen_romania_map.py`` : meme graphe pondere, meme
chemin calcule par Dijkstra plutot que dessine a la main, meme controle de
compose des etiquettes. Le territoire change, et avec lui ce que la carte donne
a voir : une trappe gloutonne (Paris -> Clermont-Ferrand -> Montpellier) que
Dijkstra evite par Dijon et Lyon, et une alternative alpine Lyon - Grenoble -
Gap - Aix.

Donnees, publiques et datables :

  - positions : noeuds ``place=city|town`` d'OpenStreetMap, extraits le
    2026-12-05 par l'API Overpass (les identifiants de noeud sont portes en
    commentaire a cote de chaque ville) ;
  - distances routieres : table du routeur OSRM de demonstration
    (``router.project-osrm.org``), lue le 2026-12-05 sur le reseau
    OpenStreetMap, (c) OpenStreetMap contributors, ODbL 1.0.

La table des routes est embarquee ici, comme les distances d'AIMA le sont dans
le script Roumanie : la figure reste reproductible sans reseau.

Usage : ``python slides/S3-acculturation/images/gen_france_map.py``
"""
from __future__ import annotations

import heapq
import math
import pathlib

import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt
import networkx as nx

# Villes : longitude, latitude (noeuds OSM retenus le 2026-12-05).
VILLES = {
    "Paris": (2.348391, 48.853495),  # osm node/17807753 place=city
    "Rouen": (1.093966, 49.440459),  # osm node/26686587 place=city
    "Lille": (3.063528, 50.636565),  # osm node/26686577 place=city
    "Reims": (4.031926, 49.257789),  # osm node/26686477 place=city
    "Strasbourg": (7.750713, 48.584614),  # osm node/26686563 place=city
    "Dijon": (5.041470, 47.321581),  # osm node/26686504 place=city
    "Lyon": (4.832011, 45.757814),  # osm node/20626319 place=city
    "Grenoble": (5.735782, 45.187560),  # osm node/26686589 place=city
    "Gap": (6.082064, 44.561203),  # osm node/26691823 place=town
    "Clermont-Ferrand": (3.081943, 45.777455),  # osm node/26686473 place=city
    "Limoges": (1.264485, 45.835424),  # osm node/26686524 place=city
    "Nantes": (-1.554136, 47.218637),  # osm node/26686548 place=city
    "Bordeaux": (-0.580036, 44.841225),  # osm node/1691675873 place=city
    "Toulouse": (1.444243, 43.604464),  # osm node/26686518 place=city
    "Montpellier": (3.876860, 43.611474),  # osm node/65442261 place=city
    "Nîmes": (4.360069, 43.837425),  # osm node/26686585 place=city
    "Avignon": (4.805901, 43.949249),  # osm node/1836027948 place=city
    "Aix-en-Provence": (5.447474, 43.529842),  # osm node/26686595 place=city
    "Marseille": (5.377789, 43.296399),  # osm node/26761400 place=city
    "Nice": (7.268391, 43.700936),  # osm node/1701090139 place=city
}

# Routes : distance routiere en kilometres (table OSRM du 2026-12-05).
ROUTES = [
    ("Paris", "Lille", 221.8),
    ("Lille", "Reims", 200.0),
    ("Reims", "Paris", 144.3),
    ("Reims", "Strasbourg", 348.0),
    ("Strasbourg", "Dijon", 333.4),
    ("Dijon", "Paris", 313.7),
    ("Paris", "Clermont-Ferrand", 422.7),
    ("Clermont-Ferrand", "Lyon", 166.1),
    ("Dijon", "Lyon", 193.2),
    ("Lyon", "Avignon", 227.4),
    ("Avignon", "Marseille", 103.8),
    ("Marseille", "Aix-en-Provence", 30.8),
    ("Aix-en-Provence", "Gap", 151.5),
    ("Gap", "Grenoble", 103.0),
    ("Grenoble", "Lyon", 106.7),
    ("Paris", "Rouen", 131.9),
    ("Aix-en-Provence", "Nice", 177.1),
    ("Paris", "Limoges", 389.6),
    ("Limoges", "Bordeaux", 222.9),
    ("Bordeaux", "Nantes", 347.1),
    ("Nantes", "Paris", 380.2),
    ("Clermont-Ferrand", "Montpellier", 334.4),
    ("Montpellier", "Nîmes", 56.0),
    ("Nîmes", "Avignon", 44.3),
    ("Limoges", "Toulouse", 291.0),
    ("Toulouse", "Montpellier", 242.6),
]

DEPART, ARRIVEE = "Paris", "Marseille"

# Noms affiches : la carte est une vignette, et « Aix-en-Provence » (15 signes)
# ne tient pas a cote de son noeud dans le sud, ou six villes se serrent en
# 200 px. Le nom court est l'usage cartographique courant ; le nom complet
# reste dans la legende de la diapositive.
NOMS_AFFICHES = {"Aix-en-Provence": "Aix"}

# Etiquettes : decalage en points depuis le centre du disque (dx, dy).
ETIQUETTES = {
    "Paris": (-3.5, 10.8),
    "Rouen": (0.4, 8.5),
    "Lille": (-0.9, 8.7),
    "Reims": (0.5, 8.7),
    "Strasbourg": (3.9, 13.5),
    "Dijon": (0.4, 8.6),
    "Lyon": (14.9, -3.6),
    "Grenoble": (8.9, -14.6),
    "Gap": (9.8, -8.4),
    "Clermont-Ferrand": (-2.5, -14.0),
    "Limoges": (-21.4, -1.3),
    "Nantes": (-2.0, 10.4),
    "Bordeaux": (-1.9, -11.0),
    "Toulouse": (-0.7, -9.2),
    "Montpellier": (-10.8, -20.6),
    "Nîmes": (-15.9, -14.1),
    "Avignon": (22.7, -3.9),
    "Aix-en-Provence": (9.5, -6.4),
    "Marseille": (-1.3, -10.4),
    "Nice": (9.8, -9.0),
}

# Distances : decalage en points, et fraction de l'arete pour l'ancre
# (0.5 = milieu ; la fraction se compte depuis le premier sommet nomme ici).
DECALAGES = {
    ("Paris", "Lille"): (-2.9, 0.8),
    ("Lille", "Reims"): (-2.7, -1.3),
    ("Reims", "Paris"): (-1.0, 2.8),
    ("Reims", "Strasbourg"): (-0.8, -2.9),
    ("Strasbourg", "Dijon"): (-1.7, 2.5),
    ("Dijon", "Paris"): (-1.9, -2.3),
    ("Paris", "Clermont-Ferrand"): (-3.0, -0.5),
    ("Clermont-Ferrand", "Lyon"): (-0.0, -3.0),
    ("Dijon", "Lyon"): (-3.0, 0.3),
    ("Lyon", "Avignon"): (-3.0, 0.0),
    ("Avignon", "Marseille"): (-2.6, -1.5),
    ("Marseille", "Aix-en-Provence"): (-7.3, -5.6),
    ("Aix-en-Provence", "Gap"): (-2.8, 1.2),
    ("Gap", "Grenoble"): (-5.3, 5.5),
    ("Grenoble", "Lyon"): (-2.0, -2.2),
    ("Paris", "Rouen"): (-7.5, 1.5),
    ("Aix-en-Provence", "Nice"): (0.4, -3.0),
    ("Paris", "Limoges"): (-2.9, 0.7),
    ("Limoges", "Bordeaux"): (-1.8, 2.4),
    ("Bordeaux", "Nantes"): (-2.9, -0.8),
    ("Nantes", "Paris"): (-1.6, 2.6),
    ("Clermont-Ferrand", "Montpellier"): (-2.9, -0.7),
    ("Montpellier", "Nîmes"): (-1.7, 2.5),
    ("Nîmes", "Avignon"): (-1.0, 2.8),
    ("Limoges", "Toulouse"): (-3.0, -0.2),
    ("Toulouse", "Montpellier"): (-0.0, 3.0),
}

BLEU = "#2563EB"
BLEU_FONCE = "#1E40AF"
GRIS = "#9CA3AF"
GRIS_FONCE = "#4B5563"
VERT = "#16A34A"
ROUGE = "#DC2626"
TEXTE = "#111827"
COS_LAT = math.cos(math.radians(46.5))

# Corps de police (points) : villes, distances du chemin, distances hors chemin.
FS_VILLE, FS_CHEMIN, FS_HORS = 8.2, 7.2, 6.6

# Cadre de la figure : la France metropolitaine est plus haute que large, et la
# vignette de la diapositive lui laisse une colonne etroite -- le rapport des
# limites suit celui de la figure pour ne pas laisser de bandes vides.
TAILLE_FIGURE = (3.55, 4.03)
LIMITES_X = (-1.29, 5.56)
LIMITES_Y = (43.08, 50.86)


def preparer_figure():
    """Rend (figure, axes) au cadre de la vignette, sans rien dessiner."""
    fig, ax = plt.subplots(figsize=TAILLE_FIGURE, dpi=300)
    ax.set_aspect("equal")
    ax.axis("off")
    ax.set_xlim(*LIMITES_X)
    ax.set_ylim(*LIMITES_Y)
    # La mise en page est figee AVANT tout trace : appliquee apres les etiquettes,
    # elle comprimerait les positions sans reduire les glyphes et fabriquerait des
    # chevauchements que le placement avait evites. Le cadrage final se fait au
    # savefig (bbox_inches="tight").
    fig.tight_layout(pad=0.1)
    return fig, ax


def construire_graphe() -> nx.Graph:
    g = nx.Graph()
    for ville, (lon, lat) in VILLES.items():
        g.add_node(ville, x=lon * COS_LAT, y=lat)
    for a, b, km in ROUTES:
        g.add_edge(a, b, weight=km)
    return g


def distance_a_volee_d_oiseau(pos_a, pos_b) -> float:
    """Distance orthodromique en km entre deux (lat, lon)."""
    lat_a, lon_a = map(math.radians, pos_a)
    lat_b, lon_b = map(math.radians, pos_b)
    h = (
        math.sin((lat_b - lat_a) / 2) ** 2
        + math.cos(lat_a) * math.cos(lat_b) * math.sin((lon_b - lon_a) / 2) ** 2
    )
    return 2 * 6371.0 * math.asin(math.sqrt(h))


def heuristique(g: nx.Graph) -> dict[str, float]:
    """Distance a vol d'oiseau jusqu'a l'arrivee, arrondie au kilometre."""
    lat_but, lon_but = VILLES[ARRIVEE][1], VILLES[ARRIVEE][0]
    return {
        ville: round(distance_a_volee_d_oiseau((lat, lon), (lat_but, lon_but)))
        for ville, (lon, lat) in VILLES.items()
    }


def verifier_heuristique(g: nx.Graph) -> list[str]:
    """Rend les aretes qui rendraient l'heuristique non admissible ou non consistante.

    h(n) <= c(n, n') + h(n') : la distance a vol d'oiseau ne peut pas depasser
    une route plus la distance a vol d'oiseau du voisin. Une route plus courte
    que la ligne droite, ou un triangle qui ne se referme pas, signalerait une
    donnee fausse -- c'est le temoin negatif de la table.
    """
    h = heuristique(g)
    defauts = []
    for a, b in g.edges:
        c = g.edges[a, b]["weight"]
        if h[a] > c + h[b] + 1e-6:
            defauts.append(f"h({a})={h[a]} > {c} + h({b})={h[b] + c}")
        if h[b] > c + h[a] + 1e-6:
            defauts.append(f"h({b})={h[b]} > {c} + h({a})={h[b] + c}")
    return defauts


def recherche_gloutonne(g: nx.Graph, h: dict[str, float]) -> tuple[list[str], float]:
    """Meilleur d'abord sur la seule heuristique : rend le chemin et son cout.

    Choisit a chaque etape le voisin non visite le plus proche du but a vol
    d'oiseau. C'est la trappe que la carte met en scene : depuis Paris, il
    designe Clermont-Ferrand.
    """
    ville = DEPART
    chemin, total = [ville], 0.0
    while ville != ARRIVEE:
        suivant = min(
            (v for v in g.neighbors(ville) if v not in chemin),
            key=lambda v: (h[v], v),
        )
        total += g.edges[ville, suivant]["weight"]
        chemin.append(suivant)
        ville = suivant
    return chemin, total


def compter_extractions_a_etoile(g: nx.Graph, h: dict[str, float]) -> list[str]:
    """Rejoue A* (f = g + h) et rend l'ordre des sommets extraits."""
    frontiere = [(h[DEPART], 0.0, DEPART)]
    meilleur = {DEPART: 0.0}
    extraits = []
    while frontiere:
        _, cout, ville = heapq.heappop(frontiere)
        if ville in extraits:
            continue
        extraits.append(ville)
        if ville == ARRIVEE:
            break
        for voisin in g.neighbors(ville):
            suivant = cout + g.edges[ville, voisin]["weight"]
            if suivant < meilleur.get(voisin, math.inf):
                meilleur[voisin] = suivant
                heapq.heappush(frontiere, (suivant + h[voisin], suivant, voisin))
    return extraits


def etiquette_distance(ax, g: nx.Graph, a: str, b: str, sur_chemin: bool) -> None:
    """Ecrit la distance d'une arete a mi-route (ou a la fraction declaree)."""
    x1, y1 = g.nodes[a]["x"], g.nodes[a]["y"]
    x2, y2 = g.nodes[b]["x"], g.nodes[b]["y"]
    spec = DECALAGES.get((a, b)) or DECALAGES.get((b, a)) or (0, 6 if sur_chemin else 4)
    dx, dy = spec[0], spec[1]
    t = spec[2] if len(spec) == 3 and (a, b) in DECALAGES else 0.5
    ax.annotate(
        f"{g.edges[a, b]['weight']:.0f}", (x1 + t * (x2 - x1), y1 + t * (y2 - y1)),
        textcoords="offset points", xytext=(dx, dy), ha="center", va="center",
        fontsize=FS_CHEMIN if sur_chemin else FS_HORS,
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
    h = heuristique(g)
    chemin = nx.dijkstra_path(g, DEPART, ARRIVEE, weight="weight")
    total = nx.dijkstra_path_length(g, DEPART, ARRIVEE, weight="weight")
    aretes_chemin = {frozenset((a, b)) for a, b in zip(chemin, chemin[1:])}
    glouton, cout_glouton = recherche_gloutonne(g, h)
    extraits = compter_extractions_a_etoile(g, h)
    print(
        f"{len(g.nodes)} villes, {g.number_of_edges()} routes ; "
        f"chemin le plus court {DEPART} -> {ARRIVEE} : "
        f"{' / '.join(chemin)} = {total:.0f} km"
    )
    print(
        f"recherche gloutonne (h seule) : {' / '.join(glouton)} = "
        f"{cout_glouton:.0f} km (+{cout_glouton - total:.0f} km, "
        f"+{100 * (cout_glouton - total) / total:.0f} %)"
    )
    print(f"A* : {len(extraits)} sommets extraits ({' / '.join(extraits)})")
    defauts_h = verifier_heuristique(g)
    if defauts_h:
        raise SystemExit("heuristique non admissible : " + " ; ".join(defauts_h))

    fig, ax = preparer_figure()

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
    for ville in g.nodes:
        x, y = g.nodes[ville]["x"], g.nodes[ville]["y"]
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
        dx, dy = ETIQUETTES.get(ville, (0, -12))
        sur_chemin = ville in chemin
        ax.annotate(
            NOMS_AFFICHES.get(ville, ville), (g.nodes[ville]["x"], g.nodes[ville]["y"]),
            textcoords="offset points", xytext=(dx, dy), ha="center", va="center",
            fontsize=FS_VILLE, zorder=7,
            color=BLEU_FONCE if sur_chemin else TEXTE,
            fontweight="bold" if sur_chemin else "normal",
        )

    defauts = verifier_etiquettes(fig, ax, g)
    out = pathlib.Path(__file__).with_name("france_map_ours.png")
    fig.savefig(out, bbox_inches="tight", pad_inches=0.02, facecolor="white")
    plt.close(fig)
    print(f"ecrit {out} ({out.stat().st_size} octets)")
    if defauts:
        raise SystemExit(f"{defauts} defaut(s) de compose parmi les etiquettes")


if __name__ == "__main__":
    main()
