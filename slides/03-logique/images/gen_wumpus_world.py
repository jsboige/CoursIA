"""Genere ``wumpus_world_ours.png`` : la grille du monde du Wumpus, percepts calcules.

Tranche T4 de l'EPIC #28828 (deck ``03-logique``). La figure qu'elle remplace,
``img_003.png``, est la figure du monde du Wumpus de Russell & Norvig
(*Artificial Intelligence: A Modern Approach*, chapitre 7) : recopiee telle
quelle, avec ses legendes transcrites a la main.

Ici le monde est **decrit** (positions des puits, du wumpus, de l'or, case de
depart) et les percepts sont une **consequence** de cette description : une
case percoit ``Odeur`` si elle touche le wumpus, ``Brise`` si elle touche un
puits, ``Lueur`` si elle porte l'or. Changer une position dans ``MONDE`` et
relancer le script change les legendes de la figure -- ce qu'une figure
recopiee ne permet jamais.

Aucun carnet vivant du depot n'implemente ce monde : la seule occurrence de
« wumpus » sous ``MyIA.AI.Notebooks`` est une chanson d'un carnet GenAI Audio.
Le script est donc l'implementation, et c'est lui que la diapositive nomme.

Usage : ``python slides/03-logique/images/gen_wumpus_world.py``
"""
from __future__ import annotations

import pathlib
from typing import Iterable

import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.patches import Rectangle

# --- Le monde, decrit une fois -------------------------------------------------

COTE = 4
PUITS: frozenset[tuple[int, int]] = frozenset({(3, 1), (3, 3), (4, 4)})
WUMPUS: frozenset[tuple[int, int]] = frozenset({(1, 3)})
OR: frozenset[tuple[int, int]] = frozenset({(2, 3)})
DEPART = (1, 1)

# --- Rendu --------------------------------------------------------------------

ENCRE = "#1f2328"
GRIS = "#5b6570"
PUITS_FOND = "#20242a"
WUMPUS_FOND = "#7b2d26"
OR_FOND = "#f2c94c"
DEPART_FOND = "#e8f1fb"
BORDURE = "#9aa4af"

TAILLE_CELLULE_PT = 62  # cote d'une case, en points
MARGE = 0.42            # marge autour de la grille, en unites de case


def voisines(cellule: tuple[int, int]) -> Iterable[tuple[int, int]]:
    """Les quatre voisines orthogonales de ``cellule``, bornees au plateau."""
    x, y = cellule
    for dx, dy in ((1, 0), (-1, 0), (0, 1), (0, -1)):
        nx, ny = x + dx, y + dy
        if 1 <= nx <= COTE and 1 <= ny <= COTE:
            yield nx, ny


def percepts(cellule: tuple[int, int]) -> list[str]:
    """Les percepts percus dans ``cellule``, derives du monde decrit ci-dessus.

    L'ordre est fixe pour que la figure soit stable d'une execution a l'autre :
    ``Odeur``, ``Brise``, ``Lueur``.
    """
    vus = set(voisines(cellule))
    trouves: list[str] = []
    if vus & WUMPUS:
        trouves.append("Odeur")
    if vus & PUITS:
        trouves.append("Brise")
    if cellule in OR:
        trouves.append("Lueur")
    return trouves


def decrire_monde() -> list[str]:
    """Verifie le monde decrit et rend la table case -> percepts, en texte."""
    lignes = ["Monde du Wumpus -- %d x %d" % (COTE, COTE)]
    lignes.append("puits : %s" % sorted(PUITS))
    lignes.append("wumpus : %s" % sorted(WUMPUS))
    lignes.append("or : %s" % sorted(OR))
    lignes.append("depart : %s" % (DEPART,))
    lignes.append("")
    for y in range(COTE, 0, -1):
        for x in range(1, COTE + 1):
            contenu = []
            if (x, y) in PUITS:
                contenu.append("PUITS")
            if (x, y) in WUMPUS:
                contenu.append("WUMPUS")
            if (x, y) in OR:
                contenu.append("OR")
            vus = percepts((x, y))
            lignes.append(
                "  case (%d,%d) %-22s percepts: %s"
                % (x, y, ",".join(contenu) or "-", ", ".join(vus) or "aucun")
            )
    return lignes


def verifier_monde() -> None:
    """Les invariants du modele de perception, verifies avant de dessiner.

    Trois proprietes que la figure doit respecter pour etre lisible : le wumpus
    et les puits ne se percoivent pas eux-memes, la case de depart ne porte
    aucun percept (sinon le monde est mal place et le lecteur ne peut pas
    demarrer), et une case sans voisine dangereuse n'enonce rien.
    """
    for c in PUITS | WUMPUS:
        assert not (set(voisines(c)) & (PUITS | WUMPUS)), (
            "danger en %s colle a un autre danger : la figure perd son sens" % (c,)
        )
    assert not percepts(DEPART), "la case de depart ne doit porter aucun percept"
    assert not (PUITS & WUMPUS) and not (PUITS & OR) and not (WUMPUS & OR), (
        "une case ne peut pas cumuler deux contenus"
    )
    # Chaque danger est percu par au moins une case : sinon il est invisible.
    for c in PUITS | WUMPUS:
        assert any(c in voisines(v) for v in ((x, y) for x in range(1, COTE + 1)
                                              for y in range(1, COTE + 1))), (
            "danger en %s qu'aucune case ne percoit" % (c,)
        )


def dessiner() -> tuple[plt.Figure, plt.Axes]:
    """Rend la grille : contenu des cases, puis percepts calcules en en-tete."""
    fig, ax = plt.subplots(figsize=(4.3, 4.3))
    ax.set_xlim(1 - MARGE, COTE + MARGE)
    ax.set_ylim(1 - MARGE, COTE + MARGE)
    ax.set_aspect("equal")
    # Les numeros de colonne et de ligne servent a designer une case dans le
    # texte de la diapositive : ils restent, seuls les cadres disparaissent
    # (les cases sont dessinees par les rectangles).
    for cote in ax.spines.values():
        cote.set_visible(False)

    for x in range(1, COTE + 1):
        for y in range(1, COTE + 1):
            cellule = (x, y)
            if cellule in PUITS:
                fond, bord = PUITS_FOND, PUITS_FOND
            elif cellule in WUMPUS:
                fond, bord = WUMPUS_FOND, WUMPUS_FOND
            elif cellule in OR:
                fond, bord = OR_FOND, BORDURE
            elif cellule == DEPART:
                fond, bord = DEPART_FOND, BORDURE
            else:
                fond, bord = "white", BORDURE
            ax.add_patch(
                Rectangle((x - 0.5, y - 0.5), 1, 1, facecolor=fond,
                          edgecolor=bord, linewidth=1.1, zorder=1)
            )

            # Percepts calcules d'abord : leur nombre decide de la place laissee
            # au contenu de la case (une case a trois percepts empile trois
            # lignes, et le libelle descend d'autant -- mesure du 08/12 : sans
            # cela « Lueur » chevauchait « OR » en (2,3)).
            vus = percepts(cellule)
            haut = {0: 0.0, 1: 0.22, 2: 0.28, 3: 0.34}[len(vus)]
            bas = {0: -0.02, 1: -0.14, 2: -0.22, 3: -0.30}[len(vus)]

            if cellule in PUITS:
                ax.text(x, y + bas, "PUITS", ha="center", va="center", fontsize=8.5,
                        color="white", fontweight="bold", zorder=3)
            elif cellule in WUMPUS:
                ax.text(x, y + bas, "WUMPUS", ha="center", va="center", fontsize=8.5,
                        color="white", fontweight="bold", zorder=3)
            elif cellule in OR:
                ax.text(x, y + bas, "OR", ha="center", va="center", fontsize=9.5,
                        color=ENCRE, fontweight="bold", zorder=3)
            elif cellule == DEPART:
                ax.text(x, y + bas, "DÉPART", ha="center", va="center", fontsize=7.8,
                        color="#24557f", fontweight="bold", zorder=3)

            for i, nom in enumerate(vus):
                ax.text(x, y + haut - 0.135 * i, nom, ha="center", va="center",
                        fontsize=6.6, color=GRIS, style="italic", zorder=4)

    ax.set_xticks(range(1, COTE + 1))
    ax.set_yticks(range(1, COTE + 1))
    for etiquette in ax.get_xticklabels() + ax.get_yticklabels():
        etiquette.set_fontsize(7.5)
        etiquette.set_color(GRIS)
    ax.tick_params(length=0, labelbottom=True, labelleft=True)
    return fig, ax


def verifier_composition(fig: plt.Figure, ax: plt.Axes) -> list[str]:
    """Refuse une figure dont un texte sort de sa case ou en chevauche un autre.

    Le controle se fait sur les boites rendues (pixels), pas sur les
    coordonnees de donnees : c'est la seule facon d'attraper un libelle qui
    deborde d'une case pourtant bien placee au centre. Le chevauchement est
    mesure aussi, en paires : la premiere version de ce script ne controlait
    que la taille et laissait « Lueur » passer par-dessus « OR » en (2,3).
    """
    fig.canvas.draw()
    rendu = fig.canvas.get_renderer()
    defauts: list[str] = []
    inv = ax.transData.inverted()
    boites = []
    for texte in ax.texts:
        boite = texte.get_window_extent(renderer=rendu)
        (x0, y0), (x1, y1) = inv.transform([[boite.x0, boite.y0],
                                            [boite.x1, boite.y1]])
        if (x1 - x0) > 0.98 or (y1 - y0) > 0.62:
            defauts.append(
                "« %s » occupe %.2f x %.2f case(s)" % (texte.get_text(), x1 - x0, y1 - y0)
            )
        boites.append((texte.get_text(), boite))

    for i in range(len(boites)):
        for j in range(i + 1, len(boites)):
            (nom_a, a), (nom_b, b) = boites[i], boites[j]
            dx = min(a.x1, b.x1) - max(a.x0, b.x0)
            dy = min(a.y1, b.y1) - max(a.y0, b.y0)
            if dx > 1.0 and dy > 1.0:
                defauts.append(
                    "« %s » chevauche « %s » sur %.0f x %.0f px" % (nom_a, nom_b, dx, dy)
                )
    return defauts


def main() -> None:
    verifier_monde()
    for ligne in decrire_monde():
        print(ligne)
    fig, ax = dessiner()
    defauts = verifier_composition(fig, ax)
    out = pathlib.Path(__file__).with_name("wumpus_world_ours.png")
    fig.savefig(out, bbox_inches="tight", pad_inches=0.04, facecolor="white", dpi=170)
    plt.close(fig)
    print("ecrit %s (%d octets)" % (out, out.stat().st_size))
    if defauts:
        raise SystemExit("%d defaut(s) de composition : %s" % (len(defauts), "; ".join(defauts)))


if __name__ == "__main__":
    main()
