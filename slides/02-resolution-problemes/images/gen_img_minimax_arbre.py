"""Genere un arbre Minimax illustratif avec des valeurs terminales d'exemple."""
from __future__ import annotations

import pathlib

import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt


POSITIONS = {
    "Racine MAX": (0, 0),
    "MIN A": (-1.2, -1),
    "MIN B": (1.2, -1),
    "3": (-1.7, -2),
    "5": (-0.7, -2),
    "2": (0.7, -2),
    "9": (1.7, -2),
}
ARETES = [
    ("Racine MAX", "MIN A"), ("Racine MAX", "MIN B"),
    ("MIN A", "3"), ("MIN A", "5"),
    ("MIN B", "2"), ("MIN B", "9"),
]


def main() -> None:
    fig, ax = plt.subplots(figsize=(6.8, 3.2), dpi=150)
    ax.axis("off")
    ax.set_xlim(-2.2, 2.2)
    ax.set_ylim(-2.35, 0.55)
    for parent, child in ARETES:
        x1, y1 = POSITIONS[parent]
        x2, y2 = POSITIONS[child]
        ax.plot([x1, x2], [y1, y2], color="#94a3b8", lw=1.8, zorder=1)
    for label, (x, y) in POSITIONS.items():
        terminal = label in {"3", "5", "2", "9"}
        color = "#dcfce7" if terminal else ("#dbeafe" if label == "Racine MAX" else "#ede9fe")
        ax.scatter([x], [y], s=1200 if terminal else 1650, c=color,
                   edgecolors="#2563eb" if label == "Racine MAX" else "#7c3aed",
                   linewidths=1.7, zorder=2)
        text = label if not terminal else f"utilite {label}"
        ax.text(x, y, text, ha="center", va="center", fontsize=9,
                color="#0f172a", weight="bold" if not terminal else "normal", zorder=3)
    ax.text(0, 0.42, "Exemple : MAX choisit max( min(3, 5), min(2, 9) ) = 3",
            ha="center", va="center", fontsize=10, color="#334155")
    fig.tight_layout(pad=0.15)
    out = pathlib.Path(__file__).with_name("img_minimax_arbre.png")
    fig.savefig(out, bbox_inches="tight", facecolor="white")
    plt.close(fig)
    print(f"ecrit {out} ({out.stat().st_size} octets)")


if __name__ == "__main__":
    main()
