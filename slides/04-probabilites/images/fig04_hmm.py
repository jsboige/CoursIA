"""Base commune des trois etats de l'animation HMM de la diapositive 66.

Les trois images (`img_054`, `img_055`, `img_056` sur `slides.md:1403-1405`)
partagent la meme geometrie : une chaine d'etats caches X_1..X_4 au-dessus de
leurs observations E_1..E_4, les etats lies par des fleches pleines, la
continuation en pointilles apres X_4. Seul l'accent change d'une image a
l'autre : l'anneau rouge sur X_3 et la position des points d'interrogation.

Le SVG garde la meme largeur, la meme hauteur et le meme `viewBox` pour les
trois, pour que la diapositive ne bouge pas d'un clic a l'autre (les trois
images sont empilees dans la meme grille, `style.css`, `.f2-fusion`).

Geometrie reprise de l'original (media herite du PPTX, agrandi x2) : les
etats sont des ellipses blanches a contour fonce, les observations des
ellipses grises a texte blanc, les points d'interrogation sont violets. La
seconde observation porte E_2 : l'original la labelle E_1 (defaut corrige).
"""

from __future__ import annotations

from fig04_commun import (ACCENT_LIGHT, PURPLE, TEXT, ecrire_svg, indice, n,
                           ouvrir_svg, texte)

LARGEUR, HAUTEUR = 620.0, 284.0
HAUT_CY = 78.0
BAS_CY = 208.0
POSITIONS = (70.0, 200.0, 330.0, 460.0)
RX_ETAT, RY_ETAT = 46.0, 34.0
RX_OBS, RY_OBS = 48.0, 32.0
GRIS_OBS = "#707F8A"
TETE = 9.0
POLICE = 34.0
POLICE_INTERROG = 36.0

# Point d'interrogation : au-dessus d'un etat cache, centre sur lui ;
# sous une observation, sous sa moitie droite.
AU_DESSUS = (0.0, -44.0)
EN_DESSOUS = (26.0, 68.0)

ACCENTS = {
    "passe_futur": {
        "anneau": True,
        "points": [("etat", 1, AU_DESSUS), ("etat", 3, AU_DESSUS)],
        "titre": "HMM : l’état présent sépare les états passés des états futurs",
        "desc": "Anneau rouge sur X_3 ; points d’interrogation au-dessus de X_2 "
                "et de X_4 ; observations E_1 à E_4 sous leur état.",
    },
    "observation": {
        "anneau": True,
        "points": [("etat", 1, AU_DESSUS), ("observation", 2, EN_DESSOUS)],
        "titre": "HMM : l’observation courante ne dépend que de l’état courant",
        "desc": "Anneau rouge sur X_3 ; points d’interrogation au-dessus de X_2 "
                "et sous E_3 ; observations E_1 à E_4 sous leur état.",
    },
    "quiz": {
        "anneau": False,
        "points": [("observation", 1, EN_DESSOUS), ("observation", 2, EN_DESSOUS)],
        "titre": "HMM : les observations communiquent à travers la chaîne des états cachés",
        "desc": "Sans anneau ; points d’interrogation sous E_2 et sous E_3 ; "
                "observations E_1 à E_4 sous leur état.",
    },
}


def fleche(x1: float, y1: float, x2: float, y2: float, pointille: bool = False) -> str:
    """Fleche droite, tete pleine, eventuellement en pointilles."""
    trait = ' stroke-dasharray="18 12"' if pointille else ""
    return (
        f'<line x1="{n(x1)}" y1="{n(y1)}" x2="{n(x2)}" y2="{n(y2)}" '
        f'stroke="{TEXT}" stroke-width="3"{trait} marker-end="url(#tete)"/>'
    )


def ellipse_etat(x: float, index: int) -> list[str]:
    """Ellipse d'etat cache X_index, sur la ligne du haut."""
    return [
        f'<ellipse cx="{n(x)}" cy="{n(HAUT_CY)}" rx="{n(RX_ETAT)}" ry="{n(RY_ETAT)}" '
        f'fill="#ffffff" stroke="{TEXT}" stroke-width="3"/>',
        indice(x, HAUT_CY + 12, "X", index, POLICE, TEXT),
    ]


def ellipse_observation(x: float, index: int) -> list[str]:
    """Ellipse d'observation E_index, grise, sous son etat cache."""
    return [
        f'<ellipse cx="{n(x)}" cy="{n(BAS_CY)}" rx="{n(RX_OBS)}" ry="{n(RY_OBS)}" '
        f'fill="{GRIS_OBS}" stroke="{TEXT}" stroke-width="3"/>',
        indice(x, BAS_CY + 12, "E", index, POLICE, "#ffffff"),
    ]


def anneau(x: float) -> str:
    """Anneau rouge sur l'etat cache X_3 (l'etat present)."""
    return (
        f'<ellipse cx="{n(x)}" cy="{n(HAUT_CY)}" rx="{n(RX_ETAT + 10)}" '
        f'ry="{n(RY_ETAT + 10)}" fill="none" stroke="{ACCENT_LIGHT}" stroke-width="5"/>'
    )


def interrogation(x: float, y: float, decalage: tuple[float, float]) -> str:
    """Point d'interrogation violet, a `decalage` du centre vise."""
    dx, dy = decalage
    return texte(x + dx, y + dy, "?", POLICE_INTERROG, PURPLE, anchor="middle", halo=False)


def render(accent: str) -> str:
    """Compose l'image d'accent `accent` (cle de `ACCENTS`)."""
    spec = ACCENTS[accent]
    p = ouvrir_svg(1240, 568, LARGEUR, HAUTEUR, spec["titre"], spec["desc"])
    add = p.append
    add(
        '<defs><marker id="tete" viewBox="0 0 10 10" refX="10" refY="5" '
        f'markerWidth="{n(TETE)}" markerHeight="{n(TETE)}" markerUnits="userSpaceOnUse" '
        f'orient="auto"><path d="M0,1 L10,5 L0,9 z" fill="{TEXT}"/></marker></defs>'
    )

    # --- anneau d'abord, puis fleches, puis ellipses : les pointes restent visibles
    # sur l'anneau, et les ellipses donnent aux traits un depart net sur leur bord
    if spec["anneau"]:
        add(anneau(POSITIONS[2]))
    for premier, second in zip(POSITIONS, POSITIONS[1:]):
        add(fleche(premier + RX_ETAT, HAUT_CY, second - RX_ETAT, HAUT_CY))
    for x in POSITIONS:
        add(fleche(x, HAUT_CY, x, BAS_CY - RY_OBS))
    add(fleche(POSITIONS[-1] + RX_ETAT, HAUT_CY, LARGEUR - 20, HAUT_CY, pointille=True))
    for index, x in enumerate(POSITIONS, start=1):
        p.extend(ellipse_etat(x, index))
    for index, x in enumerate(POSITIONS, start=1):
        p.extend(ellipse_observation(x, index))

    # --- points d'interrogation propres a l'image
    for ligne, rang, decalage in spec["points"]:
        y = HAUT_CY if ligne == "etat" else BAS_CY
        add(interrogation(POSITIONS[rang], y, decalage))

    add("</svg>")
    return "\n".join(p)


def ecrire(nom: str, accent: str) -> int:
    """Ecrit `fig_<nom>.svg` pour l'accent demande."""
    return ecrire_svg(nom, lambda: render(accent))
