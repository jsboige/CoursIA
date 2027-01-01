"""
Search & Constraint Programming - Utilitaires partages

Module fournissant des fonctions de visualisation et d'aide
pour les notebooks de la serie Search.
"""

import warnings

import matplotlib.pyplot as plt
import matplotlib.patches as mpatches
import numpy as np
from collections import deque
from typing import Any, Callable, Optional


# =============================================================================
# Representation canonique du graphe de contraintes (#30890)
# =============================================================================

class ConstraintGraph:
    """Representation canonique d'un graphe de contraintes.

    Source unique du graphe : la liste d'adjacences (neighbors) dont derivent
    le tableau des degres, la figure matplotlib et les vues ASCII. Les trois
    jumeaux (Python, C#, Rust) doivent produire le meme tableau de degres,
    verifiable par le registre de conformite Rust.

    Attributes:
        variables: liste des noms de variables (noeuds).
        domains: dict variable -> liste de valeurs possibles.
        neighbors: dict variable -> liste de variables voisines (adjacences).
        constraint_func: fonction (var1, val1, var2, val2) -> bool.

    Example:
        >>> graph = ConstraintGraph(
        ...     variables=['WA', 'NT', 'SA'],
        ...     domains={'WA': ['R', 'V'], 'NT': ['R', 'V'], 'SA': ['R', 'V']},
        ...     neighbors={'WA': ['NT', 'SA'], 'NT': ['WA', 'SA'], 'SA': ['WA', 'NT']},
        ...     constraint_func=lambda v1, val1, v2, val2: val1 != val2
        ... )
        >>> graph.degrees()
        {'WA': 2, 'NT': 2, 'SA': 2}
    """

    def __init__(self, variables: list, domains: dict, neighbors: dict, constraint_func: Callable):
        self.variables = variables
        self.domains = {v: list(d) for v, d in domains.items()}
        self.neighbors = {v: list(n) for v, n in neighbors.items()}
        self.constraint_func = constraint_func

    def degrees(self) -> dict:
        """Calcule le degre de chaque variable (nombre de voisins).

        Returns:
            dict variable -> degre (nombre de voisins).
        """
        return {v: len(self.neighbors.get(v, [])) for v in self.variables}

    def degree_table(self) -> str:
        """Genere un tableau texte des degres, trie par degre decroissant.

        Returns:
            Chaine de caracteres representant le tableau des degres.
        """
        degs = self.degrees()
        sorted_vars = sorted(degs.items(), key=lambda x: (-x[1], x[0]))
        lines = ["Variable | Degre | Voisins"]
        lines.append("|----------|-------|---------|")
        for var, deg in sorted_vars:
            neighbors = ", ".join(self.neighbors.get(var, []))
            lines.append(f"| {var:8} | {deg:5} | {neighbors}")
        return "\n".join(lines)

    def constraints_list(self) -> list:
        """Extrait la liste des paires (var1, var2) de contraintes.

        Chaque paire est unique (pas de doublons) et triee alphabetiquement.

        Returns:
            Liste de tuples (var1, var2) ou var1 < var2 alphabetiquement.
        """
        constraints = []
        seen = set()
        for var in self.variables:
            for neighbor in self.neighbors.get(var, []):
                pair = tuple(sorted([var, neighbor]))
                if pair not in seen:
                    seen.add(pair)
                    constraints.append(pair)
        return constraints

    def ascii_view(self) -> str:
        """Genere une vue ASCII du graphe (adjacences).

        Returns:
            Chaine de caracteres representant le graphe en ASCII.
        """
        lines = []
        for var in self.variables:
            neighbors = self.neighbors.get(var, [])
            if neighbors:
                lines.append(f"{var} -> {neighbors}")
            else:
                lines.append(f"{var} -> []")
        return "\n".join(lines)

    def __repr__(self) -> str:
        return f"ConstraintGraph(variables={self.variables}, neighbors={self.neighbors})"


# =============================================================================
# Visualisation d'arbres de recherche
# =============================================================================

class SearchTreeNode:
    """Noeud dans un arbre de recherche pour visualisation."""

    def __init__(self, state: Any, parent: Optional['SearchTreeNode'] = None,
                 action: Any = None, cost: float = 0, depth: int = 0):
        self.state = state
        self.parent = parent
        self.action = action
        self.cost = cost
        self.depth = depth
        self.children: list['SearchTreeNode'] = []
        self.expanded = False
        self.is_solution = False

    def add_child(self, state: Any, action: Any = None, cost: float = 0) -> 'SearchTreeNode':
        child = SearchTreeNode(state, parent=self, action=action,
                               cost=self.cost + cost, depth=self.depth + 1)
        self.children.append(child)
        return child


def draw_search_tree(root: SearchTreeNode, max_depth: int = 5,
                     title: str = "Arbre de recherche",
                     highlight_path: bool = True,
                     figsize: tuple = (14, 8)):
    """Dessine un arbre de recherche avec matplotlib.

    Raises:
        TypeError: si ``root`` n'est pas un ``SearchTreeNode``.
        ValueError: si ``max_depth`` n'est pas strictement positif.
            (Avec ``max_depth <= 0``, la position verticale devient
            nulle et la legende / les aretes degenerent -- on refuse
            plutot que de rendre un graphe deroutant.)
    """
    if not isinstance(root, SearchTreeNode):
        raise TypeError(
            f"root must be a SearchTreeNode instance, got "
            f"{type(root).__name__} (None or other type)"
        )
    if not isinstance(max_depth, int) or max_depth <= 0:
        raise ValueError(
            f"max_depth must be a strictly positive integer, got {max_depth!r}"
        )

    fig, ax = plt.subplots(1, 1, figsize=figsize)
    ax.set_title(title, fontsize=14, fontweight='bold')
    ax.axis('off')

    # Calculer les positions des noeuds
    positions = {}
    _assign_positions(root, positions, 0, 0, 1.0, max_depth)

    if not positions:
        ax.text(0.5, 0.5, "Arbre vide", ha='center', va='center', fontsize=12)
        plt.tight_layout()
        return fig

    # Dessiner les aretes
    for node, (x, y) in positions.items():
        for child in node.children:
            if child in positions:
                cx, cy = positions[child]
                ax.plot([x, cx], [y, cy], 'k-', linewidth=0.8, alpha=0.5)

    # Dessiner les noeuds
    for node, (x, y) in positions.items():
        color = '#90EE90' if node.is_solution else ('#ADD8E6' if node.expanded else '#FFFFFF')
        circle = plt.Circle((x, y), 0.03, color=color, ec='black', linewidth=1.5, zorder=5)
        ax.add_patch(circle)
        label = str(node.state) if len(str(node.state)) < 8 else str(node.state)[:6] + ".."
        ax.text(x, y, label, ha='center', va='center', fontsize=7, zorder=6)

    # Chemin solution
    if highlight_path:
        solution = _find_solution_path(root)
        if solution:
            for i in range(len(solution) - 1):
                if solution[i] in positions and solution[i + 1] in positions:
                    x1, y1 = positions[solution[i]]
                    x2, y2 = positions[solution[i + 1]]
                    ax.plot([x1, x2], [y1, y2], 'r-', linewidth=3, alpha=0.7, zorder=4)

    # Legende
    legend_elements = [
        mpatches.Patch(facecolor='#ADD8E6', edgecolor='black', label='Explore'),
        mpatches.Patch(facecolor='#FFFFFF', edgecolor='black', label='Non explore'),
        mpatches.Patch(facecolor='#90EE90', edgecolor='black', label='Solution'),
    ]
    ax.legend(handles=legend_elements, loc='upper right', fontsize=9)

    ax.set_xlim(-0.1, 1.1)
    ax.set_ylim(-0.1, 1.1)
    plt.tight_layout()
    return fig


def _assign_positions(node, positions, depth, left, right, max_depth):
    """Assigne des positions (x, y) aux noeuds de l'arbre."""
    if depth > max_depth:
        return
    x = (left + right) / 2
    y = 1.0 - depth * (0.9 / max(max_depth, 1))
    positions[node] = (x, y)
    n = len(node.children)
    if n == 0:
        return
    width = (right - left) / n
    for i, child in enumerate(node.children):
        _assign_positions(child, positions, depth + 1,
                          left + i * width, left + (i + 1) * width, max_depth)


def _find_solution_path(node):
    """Trouve le chemin vers le noeud solution."""
    if node.is_solution:
        return [node]
    for child in node.children:
        path = _find_solution_path(child)
        if path:
            return [node] + path
    return None


# =============================================================================
# Visualisation de graphes CSP
# =============================================================================

# Positions geographiques canoniques de la carte d'Australie (exemple AIMA de
# coloration de carte). Nord en haut (y > 0), ouest a gauche (x < 0) : sans ces
# positions, ``nx.spring_layout`` produit un layout force-directed qui ne suit
# aucune geographie et peut afficher la carte a l'envers (#30636).
# Source unique : les carnets de la serie Search importent ce dict plutot que
# d'en recopier une copie locale.
AUSTRALIA_POS = {
    "WA": (-1.5, 0.5),   # ouest, mi-latitude
    "NT": (0.0, 1.5),    # nord (Territoire du Nord)
    "SA": (0.0, 0.0),    # centre (hub de contraintes, degre 5)
    "Q": (1.0, 1.5),     # nord-est (Queensland)
    "NSW": (1.0, -0.5),  # est, mi-sud (New South Wales)
    "V": (0.5, -1.3),    # sud-est, sous NSW (Victoria)
    "T": (1.0, -2.3),    # ile isolee au sud (Tasmanie, degre 0)
}


# Graphe de coloration des 13 regions metropolitaines francaises : l'exemple
# de remplacement de la carte d'Australie d'AIMA (tranche #30636, option (c)
# du 23/12).
#
# Source des frontieres : ADMIN-EXPRESS COG CARTO, couche `region`, Institut
# national de l'information geographique et forestiere (IGN), licence ouverte
# `lov2` (Licence Ouverte 2.0). La table d'adjacence ci-dessous est celle
# portee par la section 6 de CSP-03-Advanced (cellule 49), mesuree sur les
# contours de la couche ; elle est reprise ici comme source unique partagee
# par les carnets de la serie.
#
# Nord en haut (y > 0), ouest a gauche (x < 0), comme pour AUSTRALIA_POS : sans
# ces positions, ``nx.spring_layout`` produirait un layout force-directed qui
# ne suit aucune geographie (#30636).
FRANCE_REGIONS_ADJACENCY = {
    "HDF": ["NOR", "IDF", "GES"],
    "NOR": ["HDF", "IDF", "CVL", "PDL", "BRE"],
    "IDF": ["HDF", "GES", "BFC", "CVL", "NOR"],
    "GES": ["HDF", "IDF", "BFC"],
    "BRE": ["NOR", "PDL"],
    "PDL": ["BRE", "NOR", "CVL", "NAQ"],
    "CVL": ["NOR", "IDF", "BFC", "ARA", "NAQ", "PDL"],
    "BFC": ["IDF", "GES", "ARA", "CVL"],
    "NAQ": ["PDL", "CVL", "ARA", "OCC"],
    "ARA": ["BFC", "CVL", "NAQ", "OCC", "PACA"],
    "OCC": ["NAQ", "ARA", "PACA"],
    "PACA": ["ARA", "OCC"],
    "COR": [],
}

FRANCE_REGIONS_POS = {
    "HDF": (0.2, 2.1),    # nord (Hauts-de-France)
    "NOR": (-1.1, 1.7),   # nord-ouest (Normandie)
    "BRE": (-2.0, 1.1),   # extreme-ouest (Bretagne)
    "GES": (1.3, 1.9),    # nord-est (Grand Est)
    "IDF": (0.3, 1.2),    # centre-nord (Ile-de-France)
    "CVL": (0.0, 0.6),    # centre (hub de contraintes, degre 6)
    "PDL": (-1.2, 0.4),   # ouest (Pays de la Loire)
    "BFC": (1.1, 0.8),    # est (Bourgogne-Franche-Comte)
    "ARA": (1.2, 0.0),    # centre-est (Auvergne-Rhone-Alpes)
    "NAQ": (-0.7, -0.7),  # sud-ouest (Nouvelle-Aquitaine)
    "OCC": (0.7, -1.1),   # sud (Occitanie)
    "PACA": (1.6, -0.6),  # sud-est (Provence-Alpes-Cote d'Azur)
    "COR": (2.4, -1.7),   # ile isolee au sud-est (Corse, degre 0)
}

FRANCE_REGION_NAMES = {
    "HDF": "Hauts-de-France",
    "NOR": "Normandie",
    "BRE": "Bretagne",
    "GES": "Grand Est",
    "IDF": "Ile-de-France",
    "CVL": "Centre-Val de Loire",
    "PDL": "Pays de la Loire",
    "BFC": "Bourgogne-Franche-Comte",
    "ARA": "Auvergne-Rhone-Alpes",
    "NAQ": "Nouvelle-Aquitaine",
    "OCC": "Occitanie",
    "PACA": "Provence-Alpes-Cote d'Azur",
    "COR": "Corse",
}


def draw_csp_graph(variables: list, domains: dict, constraints: list,
                   assignment: dict = None,
                   title: str = "Graphe de contraintes",
                   figsize: tuple = (10, 8),
                   pos: dict = None):
    """Dessine le graphe de contraintes d'un CSP.

    Args:
        variables: liste des noms de variables (noeuds).
        domains: dict variable -> liste de valeurs (affiche sous chaque noeud).
            Peut etre ``None`` ou un dict vide (les noeuds n'affichent alors
            pas de domaine).
        constraints: liste de paires (var1, var2) representant les aretes.
        assignment: dict optionnel variable -> valeur (met les noeuds assignes en vert).
        title: titre du graphe.
        figsize: taille de la figure matplotlib.
        pos: dictionnaire optionnel {variable: (x, y)} de positions fixes.
             Si None (defaut), utilise nx.spring_layout (force-directed, non
             geographique). Passer un dict explicite pour une carte geographique :
             ``AUSTRALIA_POS`` ci-dessus est la source unique partagee par les
             carnets de la serie (positions AIMA-compatible, nord en haut, pour
             que NT/WA/SA/Q/NSW/V/T apparaissent a l'endroit ; #30636).
             Le dict recu n'est jamais modifie.

    Raises:
        TypeError: si ``variables`` n'est pas iterable (None / str / bytes),
            si ``constraints`` n'est pas iterable (None), ou si ``pos`` n'est
            ni ``None`` ni un ``dict``.

    Warns:
        UserWarning: si ``pos`` ne couvre pas toutes les ``variables``. Les
            variables manquantes sont alors placees par ``nx.spring_layout``,
            donc la figure melange deux referentiels (geographique + ressort
            force-directed) et n'est plus une carte ; l'avertissement le dit
            plutot que de le laisser passer.
    """
    # ``variables`` doit etre iterable (list/tuple/set), pas None ni str/bytes.
    if variables is None or isinstance(variables, (str, bytes)):
        raise TypeError(
            f"variables must be an iterable of variable names, got "
            f"{type(variables).__name__}"
        )
    if constraints is None:
        raise TypeError(
            f"constraints must be an iterable of pairs (var1, var2), got "
            f"{type(constraints).__name__}"
        )
    if pos is not None and not isinstance(pos, dict):
        raise TypeError(
            f"pos must be None or a dict {{variable: (x, y)}}, got "
            f"{type(pos).__name__}"
        )

    try:
        import networkx as nx
    except ImportError:
        print("NetworkX requis: pip install networkx")
        return None

    G = nx.Graph()
    G.add_nodes_from(variables)

    for c in constraints:
        if len(c) == 2:
            G.add_edge(c[0], c[1])

    fig, ax = plt.subplots(1, 1, figsize=figsize)
    if pos is None:
        pos = nx.spring_layout(G, seed=42)
    else:
        # Ne jamais ecrire dans le dict de l'appelant : ``AUSTRALIA_POS`` est la
        # source unique du module, et un noyau Jupyter conserve son etat d'une
        # cellule a l'autre -- une mutation le polluerait pour toute la suite.
        pos = dict(pos)
        # Verifier que toutes les variables sont couvertes. Un repli silencieux
        # melangerait deux referentiels (positions geographiques connues +
        # ressort force-directed) et produirait une figure qui ressemble a une
        # carte sans en etre une : c'est la famille du defaut corrige en
        # #30636, on la signale donc bruyamment.
        missing = [v for v in variables if v not in pos]
        if missing:
            warnings.warn(
                f"positions canoniques incompletes : {missing} -- repli "
                f"force-directed pour ces variables, la figure n'est plus une "
                f"carte geographique",
                stacklevel=2,
            )
            fallback = nx.spring_layout(G, seed=42)
            for v in missing:
                pos[v] = fallback[v]

    # Couleurs selon l'etat d'assignation
    colors = []
    for v in G.nodes():
        if assignment and v in assignment:
            colors.append('#90EE90')  # Assigne
        elif domains and v in domains and len(domains[v]) == 1:
            colors.append('#FFD700')  # Domaine reduit a 1
        else:
            colors.append('#ADD8E6')  # Non assigne

    nx.draw(G, pos, ax=ax, with_labels=True, node_color=colors,
            node_size=800, font_size=10, font_weight='bold',
            edge_color='gray', width=1.5)

    # Afficher les domaines
    for v in G.nodes():
        if domains and v in domains:
            x, y = pos[v]
            domain_str = str(domains[v]) if len(str(domains[v])) < 20 else f"|D|={len(domains[v])}"
            ax.text(x, y - 0.12, domain_str, ha='center', fontsize=7,
                    bbox=dict(boxstyle='round,pad=0.2', facecolor='wheat', alpha=0.5))

    ax.set_title(title, fontsize=14, fontweight='bold')
    plt.tight_layout()
    return fig


# =============================================================================
# Visualisation de paysages de fitness
# =============================================================================

def draw_fitness_landscape(func: Callable, x_range: tuple = (-5, 5),
                           points: list = None,
                           title: str = "Paysage de fitness",
                           figsize: tuple = (12, 5)):
    """Dessine un paysage de fitness 1D avec optionnellement le parcours d'un algorithme."""
    x = np.linspace(x_range[0], x_range[1], 500)
    y = np.array([func(xi) for xi in x])

    fig, ax = plt.subplots(1, 1, figsize=figsize)
    ax.plot(x, y, 'b-', linewidth=2, label='f(x)')

    if points:
        px = [p[0] for p in points]
        py = [p[1] for p in points]
        ax.plot(px, py, 'ro-', markersize=6, linewidth=1, alpha=0.7, label='Parcours')
        ax.plot(px[0], py[0], 'gs', markersize=12, label='Depart', zorder=5)
        ax.plot(px[-1], py[-1], 'r*', markersize=15, label='Arrivee', zorder=5)

    ax.set_xlabel('x', fontsize=12)
    ax.set_ylabel('f(x)', fontsize=12)
    ax.set_title(title, fontsize=14, fontweight='bold')
    ax.legend(fontsize=10)
    ax.grid(True, alpha=0.3)
    plt.tight_layout()
    return fig


# =============================================================================
# Benchmarking et comparaisons
# =============================================================================

def benchmark_table(results: list[dict], title: str = "Comparaison des algorithmes"):
    """Affiche un tableau de benchmark formate.

    results: liste de dicts avec cles 'algorithm', 'time_ms', 'nodes_expanded',
             'solution_found', 'optimal', etc.
    """
    print(f"\n{'=' * 70}")
    print(f"  {title}")
    print(f"{'=' * 70}")
    print(f"{'Algorithme':<25} {'Temps (ms)':<12} {'Noeuds':<10} {'Solution':<10} {'Optimal':<8}")
    print(f"{'-' * 70}")
    for r in results:
        algo = r.get('algorithm', '?')
        time_ms = r.get('time_ms', '?')
        nodes = r.get('nodes_expanded', '?')
        found = 'Oui' if r.get('solution_found', False) else 'Non'
        optimal = 'Oui' if r.get('optimal', False) else 'Non'
        print(f"{algo:<25} {str(time_ms):<12} {str(nodes):<10} {found:<10} {optimal:<8}")
    print(f"{'=' * 70}\n")


def _as_metric_value(v):
    """Coerce a metric value for plotting into a float.

    Numeric values are returned as float. Non-numeric values (None for a
    timed-out run that never measured the metric, '?' or 'N/A' for an
    unknown) cannot be a bar height and are returned as NaN: matplotlib
    renders a gap and the annotation reads 'nan'. This mirrors the
    defensiveness of ``benchmark_table``, which renders the same values as
    text -- without it, ``plot_benchmark`` crashes (TypeError on the
    matplotlib bar / ValueError on the f-string annotation).
    """
    if isinstance(v, bool):
        return float('nan')
    return float(v) if isinstance(v, (int, float)) else float('nan')


def plot_benchmark(results: list[dict], metric: str = 'time_ms',
                   title: str = "Comparaison des performances",
                   figsize: tuple = (10, 6)):
    """Graphique en barres pour comparer les performances."""
    algos = [r.get('algorithm', '?') for r in results]
    values = [_as_metric_value(r.get(metric, 0)) for r in results]

    fig, ax = plt.subplots(1, 1, figsize=figsize)
    bars = ax.bar(range(len(algos)), values, color='steelblue', edgecolor='black')

    ax.set_xticks(range(len(algos)))
    ax.set_xticklabels(algos, rotation=45, ha='right', fontsize=10)
    ax.set_ylabel(metric.replace('_', ' ').title(), fontsize=12)
    ax.set_title(title, fontsize=14, fontweight='bold')
    ax.grid(axis='y', alpha=0.3)

    for bar, val in zip(bars, values):
        ax.text(bar.get_x() + bar.get_width() / 2, bar.get_height(),
                f'{val:.1f}', ha='center', va='bottom', fontsize=9)

    plt.tight_layout()
    return fig


# =============================================================================
# Navigation pedagogique
# =============================================================================

def navigation_header(notebook_num: int, notebook_name: str,
                      series: str = "Foundations",
                      prev_name: str = None, next_name: str = None):
    """Genere le header de navigation Markdown."""
    prev_link = f"[<< {prev_name}]({series.split('/')[0]}-{notebook_num - 1}-{prev_name}.ipynb)" if prev_name else ""
    next_link = f"[{next_name} >>]({series.split('/')[0]}-{notebook_num + 1}-{next_name}.ipynb)" if next_name else ""
    index_link = f"[Index](../README.md)"

    return f"**Navigation** : {prev_link} | {index_link} | {next_link}"
