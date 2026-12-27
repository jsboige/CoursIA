"""Genere `fig_politiques_grille_43_cout.svg` : deux politiques optimales, deux couts.

Remplace `images/img_095.png` sur la diapositive 101 (« Prise de decision
complexe »). Deux defauts de l'original :

- sa legende annonce -0,4278 < R(s) < -0,0850, mais la borne basse est
  -0,4526 (-0,452624) : c'est la que l'action en (4,1) change, et rien ne change
  a -0,4278 ;
- la diapositive pose R(s) = -0,04, une valeur hors de cet intervalle, et ne
  montrait pas la politique optimale du modele qu'elle enonce.

La figure montre donc les deux grilles cote a cote : a gauche R(s) = -0,04, a
droite l'intervalle de l'original, avec les memes neuf fleches que lui. Les cases
ou les deux politiques different sont en couleur ; elles sont calculees, pas
choisies a la main.

Usage :
    python gen_fig_politiques_grille_43_cout.py            # ecrit le SVG
    python gen_fig_politiques_grille_43_cout.py --check    # n'ecrit rien, signale les ecarts
    python gen_fig_politiques_grille_43_cout.py --preview apercu.png

Sortie deterministe : aucun appel a `random`, aucun horodatage.
"""

from __future__ import annotations

from fig04_commun import ACCENT_LIGHT, FONT, TEXT, ecrire_svg, n, ouvrir_svg
from fig04_grille import (ETATS, changement, dessiner_cadre, dessiner_politique,
                          dessiner_terminaux, lignes_en_mots, nombre_fr, politique)

NOM = "politiques_grille_43_cout"
R_MODELE = -0.04  # la valeur de la diapositive
R_CHER = -0.2     # interieur de l'intervalle de droite

GAUCHE, DROITE = (12.0, 12.0), (292.0, 12.0)
LARGEUR, HAUTEUR = 544.0, 240.0
POLICE_LEGENDE = 21.0


def render() -> str:
    modele, cher = politique(R_MODELE), politique(R_CHER)
    basse = changement(-0.6, -0.2, (4, 1))
    haute = changement(-0.2, -0.05, (2, 1))
    # Dans l'intervalle, la politique est la meme jusqu'aux deux bornes ; dehors, non.
    marge = 1e-4
    for essai in (basse + marge, -0.4278, -0.3, -0.1, haute - marge):
        if politique(essai) != cher:
            raise RuntimeError(f"la politique change dans l'intervalle, a r={essai}")
    for essai in (basse - marge, haute + marge):
        if politique(essai) == cher:
            raise RuntimeError(f"la politique ne change pas a la borne, a r={essai}")
    differentes = {etat: ACCENT_LIGHT for etat in ETATS if modele[etat] != cher[etat]}

    p = ouvrir_svg(
        1088, 480, LARGEUR, HAUTEUR,
        "Deux politiques optimales sur la grille 4 par 3, selon la recompense par pas",
        f"A gauche, R(s) = -0,04 : {lignes_en_mots(modele)}"
        f"A droite, {nombre_fr(basse)} < R(s) < {nombre_fr(haute)} : {lignes_en_mots(cher)}"
        "En couleur, les cases ou les deux politiques different : "
        + ", ".join(f"({x},{y})" for x, y in differentes) + ".",
    )
    add = p.append
    legendes = (
        (GAUCHE, modele, "", f" = {nombre_fr(R_MODELE, 2)}"),
        (DROITE, cher, f"{nombre_fr(basse)} &lt; ", f" &lt; {nombre_fr(haute)}"),
    )
    for origine, pi, avant, apres in legendes:
        dessiner_cadre(add, origine)
        dessiner_politique(add, pi, origine, differentes)
        dessiner_terminaux(add, origine)
        add(f'<text x="{n(origine[0] + 120)}" y="222" font-family="{FONT}" '
            f'font-size="{n(POLICE_LEGENDE)}" fill="{TEXT}" text-anchor="middle">'
            f'<tspan>{avant}</tspan><tspan font-style="italic">R</tspan>'
            f'<tspan>(s){apres}</tspan></text>')
    add("</svg>")
    return "\n".join(p)


if __name__ == "__main__":
    raise SystemExit(ecrire_svg(NOM, render))
