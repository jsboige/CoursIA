"""Genere `fig_politique_optimale_grille_43.svg` : politique optimale de la grille 4 x 3.

Remplace `images/img_097.png` sur la diapositive 102 (« Horizons et
preferences », `slides.md:2136`). Defaut de l'original : la legende
« -0.0221 < R(s) << 0 » superpose deux signes (un fragment de glyphe et le
signe <), illisible. Elle est redessinee en clair, et la politique qu'elle
annonce est calculee ici, pas recopiee.

Modele (diapositive 101, `slides.md:2103`) : grille 4 colonnes x 3 lignes,
etats terminaux +1 en (4,3) et -1 en (4,2), mur en (2,2), R(s) = r sur les
etats non terminaux, facteur 1, action voulue reussie avec 0,8 et deviation
a angle droit avec 0,1 de chaque cote ; un pas bloque par le mur ou le bord
laisse sur place.

La politique est obtenue par iteration de la valeur (facteur 1) puis politique
gloutonne, a r = -0,01 (interieur de l'intervalle annonce). La borne
inferieure ou la politique change est retrouvee par dichotomie : -0,0221453,
soit -0,0221 a quatre decimales, comme sur la diapositive (`slides.md:2133`).
La borne superieure, 0, est celle de la diapositive : a r >= 0 la chaine
n'est plus forcement absorbante et l'iteration depuis zero ne converge plus
toujours, elle n'est pas verifiee ici.

Usage :
    python gen_fig_politique_optimale_grille_43.py            # ecrit le SVG
    python gen_fig_politique_optimale_grille_43.py --check    # n'ecrit rien, signale les ecarts
    python gen_fig_politique_optimale_grille_43.py --preview apercu.png

Sortie deterministe : aucun appel a `random`, aucun horodatage.
"""

from __future__ import annotations

from fig04_commun import FONT, TEXT, ecrire_svg, n, ouvrir_svg
from fig04_grille import (changement, dessiner_cadre, dessiner_politique, dessiner_terminaux,
                          lignes_en_mots, nombre_fr, politique)

NOM = "politique_optimale_grille_43"
R_DESSIN = -0.01

ORIGINE = (20.0, 12.0)
LARGEUR, HAUTEUR = 280.0, 252.0
POLICE_LEGENDE = 22.0


def borne_inferieure() -> float:
    """Borne ou la politique change, sur l'action en (4,1).

    En dessous, l'agent de (4,1) fuit vers la gauche ; au-dessus, il descend
    et reste sur place tant qu'il ne derive pas, pour ne jamais risquer le -1.
    """
    return changement(-0.025, -0.001, (4, 1))


def render() -> str:
    pi = politique(R_DESSIN)
    borne = borne_inferieure()
    # La politique ne change pas dans l'intervalle annonce, ni a ses deux bouts.
    for essai in (-0.02214, -0.02, -0.01, -0.005, -0.001, -0.00001):
        if politique(essai) != pi:
            raise RuntimeError(f"la politique change a r={essai}")
    # La borne, arrondie a quatre decimales, est celle de la diapositive.
    if round(borne, 4) != -0.0221:
        raise RuntimeError(f"borne inattendue : {borne}")

    p = ouvrir_svg(
        560, 504, LARGEUR, HAUTEUR,
        "Politique optimale sur la grille 4 par 3 pour -0,0221 < R(s) < 0",
        "Grille de 4 colonnes et 3 lignes, politique optimale. " + lignes_en_mots(pi)
        + "Legende : -0,0221 < R(s) < 0.",
    )
    add = p.append
    dessiner_cadre(add, ORIGINE)
    dessiner_politique(add, pi, ORIGINE)
    dessiner_terminaux(add, ORIGINE)

    # --- legende : la plage de recompense pour laquelle cette politique est optimale
    add(f'<text x="{n(LARGEUR / 2)}" y="228" font-family="{FONT}" '
        f'font-size="{n(POLICE_LEGENDE)}" fill="{TEXT}" text-anchor="middle">'
        f'<tspan>{nombre_fr(borne)} &lt; </tspan>'
        f'<tspan font-style="italic">R</tspan><tspan>(s) &lt; 0</tspan></text>')
    add("</svg>")
    return "\n".join(p)


if __name__ == "__main__":
    raise SystemExit(ecrire_svg(NOM, render))
