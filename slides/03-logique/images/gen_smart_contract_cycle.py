"""Genere ``img_045.png`` : le cycle de vie d'un smart contract.

Tranche T4 de l'EPIC #28828 (deck ``03-logique``). Le fichier ``img_045.png``
qu'ecrase etait une **photographie d'illustration** (banc d'essai, logo
Bitcoin) trouvee par une recherche d'images sur le web et reprise telle quelle
dans le PPTX source du cours : sa description PPTX dit exactement cela
(« Resultat de recherche d'images pour "smart contract" »), et aucune source
n'est etablie -- ni dans le depot, ni dans les metadonnees du PPTX.

L'ecraser par un schema de notre production, c'est appliquer le second
mouvement de l'issue #28907 : la figure du deck devient reproductible depuis
le depot, au lieu d'etre une image copiee dont l'origine reste inconnue. Le
nom du fichier est **conserve** : le deck garde sa numerotation d'origine, et
seule la provenance de la figure change (declaration dans
``slides/_tools/image_provenance_declarations.tsv``).

Le schema est **descriptif** : les quatre etapes sont ecrites ici, la figure
les represente. Le code, lui, est dans les carnets de la serie
``MyIA.AI.Notebooks/SymbolicAI/SmartContracts`` (SC-13 a SC-17), cites par la
diapositive.

Usage : ``python slides/03-logique/images/gen_smart_contract_cycle.py``
"""
from __future__ import annotations

import pathlib

import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.patches import FancyBboxPatch

# --- Les etapes, decrites une fois ---------------------------------------------

ETAPES: list[tuple[str, str]] = [
    ("Code source", "contrat écrit en Solidity"),
    ("Compilation", "bytecode déployable"),
    ("Déploiement", "adresse unique sur la chaîne"),
    ("Exécution", "appels, événements, paiement"),
]

PROPRIETES: list[str] = ["code immuable", "exécution déterministe", "état public"]

# --- Rendu --------------------------------------------------------------------

ENCRE = "#1f2328"
GRIS = "#5b6570"
FOND = "#f2f4f7"
BORD = "#9aa4b0"
FLCHE = "#7b2d26"

fig, ax = plt.subplots(figsize=(7.2, 8.6), dpi=200)
ax.set_xlim(0, 100)
ax.set_ylim(0, 100)
ax.axis("off")

Largeur, Hauteur = 74.0, 15.0
x0 = (100 - Largeur) / 2
y = 84.0

for i, (titre, detail) in enumerate(ETAPES):
    boite = FancyBboxPatch(
        (x0, y - Hauteur),
        Largeur,
        Hauteur,
        boxstyle="round,pad=0.6,rounding_size=2.2",
        linewidth=1.6,
        edgecolor=BORD,
        facecolor=FOND if i % 2 == 0 else "#ffffff",
    )
    ax.add_patch(boite)
    ax.text(
        50,
        y - Hauteur / 2 + 3.4,
        titre,
        ha="center",
        va="center",
        fontsize=15,
        color=ENCRE,
        fontweight="bold",
    )
    ax.text(
        50,
        y - Hauteur / 2 - 3.4,
        detail,
        ha="center",
        va="center",
        fontsize=11,
        color=GRIS,
    )
    if i < len(ETAPES) - 1:
        ax.annotate(
            "",
            xy=(50, y - Hauteur - 5.4),
            xytext=(50, y - Hauteur - 1.4),
            arrowprops=dict(arrowstyle="-|>", color=FLCHE, lw=1.8, mutation_scale=18),
        )
    y -= Hauteur + 6.8

ax.plot(
    [x0 + 2, x0 + Largeur - 2],
    [y + 3.4, y + 3.4],
    color=BORD,
    linewidth=1.2,
)
ax.text(
    50,
    y + 0.4,
    "  |  ".join(PROPRIETES),
    ha="center",
    va="center",
    fontsize=10.5,
    color=GRIS,
)

sortie = pathlib.Path(__file__).resolve().parent / "img_045.png"
fig.savefig(sortie, bbox_inches="tight", facecolor="white")
plt.close(fig)
print(f"ecrit : {sortie}")
