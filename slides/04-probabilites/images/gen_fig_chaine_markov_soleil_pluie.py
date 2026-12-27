"""Genere `fig_chaine_markov_soleil_pluie.svg` : le diagramme d'etats soleil / pluie.

Remplace `images/img_036.png` sur la diapositive 52 (« Exemple : chaine de
Markov »), media herite du PPTX. Defauts releves sur l'original (agrandi x4) :

- la fleche du haut, pluie -> soleil, portait 0,1 ; elle porte **0,3** ;
- la boucle pluie -> pluie n'avait aucune etiquette ; elle porte **0,7** ;
- la bulle anglaise « This is a conditional distribution » est reprise en
  francais.

Les quatre valeurs sont celles de la diapositive (`slides.md:1105`, reprises
`slides.md:1209` et `slides.md:1247-1248`) : soleil -> soleil 0,9 ;
soleil -> pluie 0,1 ; pluie -> soleil 0,3 ; pluie -> pluie 0,7. Le sens de
chaque fleche est celui de l'original : fleche du haut vers le soleil, fleche
du bas vers la pluie, boucle de pluie a gauche, boucle de soleil en haut a
droite, bulle au coin bas droit. Fond transparent.

Les tailles de police sont dimensionnees pour la plus large des polices de la
pile (`DejaVu Sans`, ou DejaVu Sans gras si le gras est demande) : aucune
etiquette ne touche une autre ni le cadre, quelle que soit la police
effectivement resolue.

Usage :
    python gen_fig_chaine_markov_soleil_pluie.py            # ecrit le SVG
    python gen_fig_chaine_markov_soleil_pluie.py --check    # n'ecrit rien, signale les ecarts
    python gen_fig_chaine_markov_soleil_pluie.py --preview apercu.png

Sortie deterministe : aucun appel a `random`, aucun horodatage.
"""

from __future__ import annotations

import math

from fig04_commun import ACCENT, RAIN, SUN, TEXT, ecrire_svg, n, ouvrir_svg, texte

NOM = "chaine_markov_soleil_pluie"
LARGEUR, HAUTEUR = 500.0, 250.0
RAYON = 40.0
PLUIE = (86.0, 112.0)
SOLEIL = (248.0, 112.0)
POLICE = 26.0        # probabilites : ~19 px projetes sur la diapositive
POLICE_ETAT = 22.0   # noms d'etats
POLICE_BULLE = 20.0  # rappel, en plus petit
TETE = 10.0          # longueur de la pointe de fleche, en unites du dessin


def point(centre: tuple[float, float], rayon: float, degres: float) -> tuple[float, float]:
    """Point du cercle de `centre` a l'angle `degres` (0 a droite, 90 en bas)."""
    return (centre[0] + rayon * math.cos(math.radians(degres)),
            centre[1] + rayon * math.sin(math.radians(degres)))


def boucle(centre: tuple[float, float], depart: float, arrivee: float) -> str:
    """Arc de cercle qui quitte le noeud a `depart` et y revient a `arrivee`.

    Rayon 0,6 fois la corde : l'arc fait environ 250 degres et s'ecarte du
    noeud sans jamais en traverser l'interieur. Grand arc, drapeau de
    balayage 1 : parmi les deux arcs de ce rayon, c'est celui dont le centre
    est le plus eloigne du noeud (l'autre collerait a son contour).
    """
    ax, ay = point(centre, RAYON, depart)
    bx, by = point(centre, RAYON, arrivee)
    corde = math.hypot(bx - ax, by - ay)
    return (
        f'<path d="M{n(ax)},{n(ay)} A{n(0.6 * corde)},{n(0.6 * corde)} 0 1 1 {n(bx)},{n(by)}" '
        f'fill="none" stroke="{TEXT}" stroke-width="2.2" marker-end="url(#tete)"/>'
    )


def fleche(x1: float, y1: float, x2: float, y2: float) -> str:
    return (
        f'<line x1="{n(x1)}" y1="{n(y1)}" x2="{n(x2)}" y2="{n(y2)}" '
        f'stroke="{TEXT}" stroke-width="2.2" marker-end="url(#tete)"/>'
    )


def noeud(centre: tuple[float, float], fond: str, mot: str) -> list[str]:
    cx, cy = centre
    return [
        f'<circle cx="{n(cx)}" cy="{n(cy)}" r="{n(RAYON)}" fill="{fond}" '
        f'stroke="{TEXT}" stroke-width="2.4"/>',
        texte(cx, cy + 8, mot, POLICE_ETAT, TEXT, anchor="middle", weight="600", halo=False),
    ]


def render() -> str:
    p = ouvrir_svg(
        1000, 500, LARGEUR, HAUTEUR,
        "Chaine de Markov a deux etats : soleil et pluie",
        "Deux etats, pluie a gauche et soleil a droite. Soleil vers soleil 0,9 ; "
        "soleil vers pluie 0,1 ; pluie vers soleil 0,3 ; pluie vers pluie 0,7.",
    )
    add = p.append
    add(
        '<defs><marker id="tete" viewBox="0 0 10 10" refX="10" refY="5" '
        f'markerWidth="{n(TETE)}" markerHeight="{n(TETE)}" markerUnits="userSpaceOnUse" '
        f'orient="auto"><path d="M0,1 L10,5 L0,9 z" fill="{TEXT}"/></marker></defs>'
    )

    # --- boucles de retour : pluie par le bas et la gauche, soleil par le haut et la droite
    add(boucle(PLUIE, 100, 190))
    add(boucle(SOLEIL, 280, 10))

    # --- fleche du haut, pluie -> soleil : 0,3 ; fleche du bas, soleil -> pluie : 0,1
    milieu = (PLUIE[0] + SOLEIL[0]) / 2
    add(fleche(PLUIE[0] + RAYON, PLUIE[1] - 7, SOLEIL[0] - RAYON, SOLEIL[1] - 7))
    add(fleche(SOLEIL[0] - RAYON, SOLEIL[1] + 7, PLUIE[0] + RAYON, PLUIE[1] + 7))
    add(texte(milieu, PLUIE[1] - 18, "0,3", POLICE, TEXT, anchor="middle"))
    add(texte(milieu, PLUIE[1] + 37, "0,1", POLICE, TEXT, anchor="middle"))

    # --- noeuds, poses apres les traits pour que les pointes tombent sur leur bord
    p.extend(noeud(PLUIE, RAIN, "pluie"))
    p.extend(noeud(SOLEIL, SUN, "soleil"))

    # --- etiquettes des boucles : a l'exterieur de chaque boucle, sur aucun trait
    add(texte(PLUIE[0] - 38, PLUIE[1] + 96, "0,7", POLICE, TEXT, anchor="middle"))
    add(texte(SOLEIL[0] + 88, SOLEIL[1] - 58, "0,9", POLICE, TEXT, anchor="middle"))

    # --- bulle de rappel : « This is a conditional distribution », en francais
    # Boitier mesure : « conditionnelle » a 20 px tient dans 162 px (DejaVu Sans
    # gras, la plus large des polices de la pile) pour un boitier de 180 px.
    add(
        f'<path d="M312,172 L292,140 L312,190 L312,242 L492,242 L492,160 L312,160 Z" '
        f'fill="#ffffff" stroke="{ACCENT}" stroke-width="1.4"/>'
    )
    add(texte(402, 195, "distribution", POLICE_BULLE, ACCENT, anchor="middle", halo=False))
    add(texte(402, 221, "conditionnelle", POLICE_BULLE, ACCENT, anchor="middle", halo=False))

    add("</svg>")
    return "\n".join(p)


if __name__ == "__main__":
    raise SystemExit(ecrire_svg(NOM, render))
