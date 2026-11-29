"""Genere ``img_bfs_arbre.png`` : l'expansion BFS depuis Arad (frontiere en file FIFO).

Figure tiree de l'implémentation ``breadth_first_search`` du carnet
``Search-02-Uninformed.ipynb`` : noeuds developpes en trait plein (bleu),
frontiere (noeuds generes, non encore developpes) en tirets verts.

Elle remplace ``img_011.png`` dont l'origine n'est pas etablie (census
#28877 : 58/58 images du deck, médias embarqués PPTX sans auteur ni licence).
Generee par la tranche T3 de l'EPIC #28828 (#28906).

Usage : ``python slides/02-resolution-problemes/images/gen_img_bfs_arbre.py``
"""
from __future__ import annotations

import pathlib

import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt

# (x = niveau d'exploration, y = position verticale, role)
# "dev" = noeud developpe (trait plein) ; "front" = frontiere (tirets).
NOEUDS = {
    "Arad": (0.0, 0.0, "dev"),
    "Sibiu": (1.0, 1.3, "dev"),
    "Timisoara": (1.0, 0.0, "dev"),
    "Zerind": (1.0, -1.3, "dev"),
    "Fagaras": (2.0, 1.9, "front"),
    "Oradea": (2.0, 0.9, "front"),
    "Rimnicu V.": (2.0, -0.1, "front"),
    "Lugoj": (2.0, -1.1, "front"),
    "Mehdia": (2.0, -2.1, "front"),
}
LIENS = [
    ("Arad", "Sibiu"),
    ("Arad", "Timisoara"),
    ("Arad", "Zerind"),
    ("Sibiu", "Fagaras"),
    ("Sibiu", "Oradea"),
    ("Zerind", "Rimnicu V."),
    ("Zerind", "Lugoj"),
    ("Zerind", "Mehdia"),
]


def main() -> None:
    fig, ax = plt.subplots(figsize=(11, 1.95), dpi=110)
    ax.set_xlim(-0.4, 2.6)
    ax.set_ylim(-2.7, 2.4)
    ax.axis("off")

    for a, b in LIENS:
        x1, y1, _ = NOEUDS[a]
        x2, y2, _ = NOEUDS[b]
        ax.plot([x1, x2], [y1, y2], color="#9CA3AF", lw=1.2, zorder=1)

    dev = [(x, y) for x, y, r in NOEUDS.values() if r == "dev"]
    front = [(x, y) for x, y, r in NOEUDS.values() if r == "front"]

    # Noeuds developpes : plein bleu (marqueurs circulaires, scatter).
    ax.scatter(
        [p[0] for p in dev], [p[1] for p in dev], s=430,
        facecolors="#2563EB", edgecolors="#1E40AF", linewidths=1.6, zorder=2,
    )
    # Frontiere : blanc, contour tirete vert (file FIFO).
    ax.scatter(
        [p[0] for p in front], [p[1] for p in front], s=430,
        facecolors="white", edgecolors="#16A34A", linewidths=1.8,
        linestyles=(0, (4, 2)), zorder=2,
    )

    for nom, (x, y, _role) in NOEUDS.items():
        ax.annotate(
            nom, (x, y), textcoords="offset points", xytext=(0, 13),
            ha="center", fontsize=8, color="#111827", zorder=3,
        )

    fig.tight_layout(pad=0.2)
    out = pathlib.Path(__file__).with_name("img_bfs_arbre.png")
    fig.savefig(out, bbox_inches="tight", facecolor="white")
    plt.close(fig)
    print(f"ecrit {out} ({out.stat().st_size} octets)")


if __name__ == "__main__":
    main()
