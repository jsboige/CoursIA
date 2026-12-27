"""Genere `fig_grille_43_modele.svg` : la grille 4 x 3 et son modele de transition.

Remplace `images/img_094.png` sur la diapositive 101 (« Prise de decision
complexe »). L'original est un scan : etiquette « START » en anglais, points
decimaux, texte flou. Memes cases, memes gains, memes probabilites.

Usage :
    python gen_fig_grille_43_modele.py            # ecrit le SVG
    python gen_fig_grille_43_modele.py --check    # n'ecrit rien, signale les ecarts
    python gen_fig_grille_43_modele.py --preview apercu.png

Sortie deterministe : aucun appel a `random`, aucun horodatage.
"""

from __future__ import annotations

from fig04_commun import ACCENT, FONT, TEXT, TEXT_LIGHT, ecrire_svg, n, ouvrir_svg
from fig04_grille import (CELLULE, COLONNES, LIGNES, PERPENDICULAIRE, centre, dessiner_cadre,
                          dessiner_terminaux)

NOM = "grille_43_modele"
DEPART = (1, 1)
VOULUE, DEVIEE = 0.8, 0.1

ORIGINE = (34.0, 12.0)
LARGEUR, HAUTEUR = 470.0, 226.0
# Case de droite : l'action « vers le haut » et ses trois issues.
CASE = (342.0, 84.0, 66.0)


def ecrire(add, x: float, y: float, chaine: str, taille: float, couleur: str = TEXT,
           graisse: str = "normal") -> None:
    add(f'<text x="{n(x)}" y="{n(y)}" font-family="{FONT}" font-size="{n(taille)}" '
        f'font-weight="{graisse}" fill="{couleur}" text-anchor="middle">{chaine}</text>')


def fleche(add, x: float, y: float, longueur: float, angle: float, demi: float,
           couleur: str) -> None:
    """Fleche pleine de longueur donnee, qui part de (x, y)."""
    tete = 2.6 * demi + 4
    corps = longueur - tete
    add(f'<path d="M0,{n(-demi)} L{n(corps)},{n(-demi)} L{n(corps)},{n(-tete / 1.5)} '
        f'L{n(longueur)},0 L{n(corps)},{n(tete / 1.5)} L{n(corps)},{n(demi)} L0,{n(demi)} Z" '
        f'fill="{couleur}" transform="translate({n(x)},{n(y)}) rotate({n(angle)})"/>')


def render() -> str:
    # Les trois issues d'une action couvrent tous les cas.
    if abs(VOULUE + DEVIEE * len(PERPENDICULAIRE["^"]) - 1) > 1e-12:
        raise RuntimeError("les probabilites de transition ne somment pas a 1")

    p = ouvrir_svg(
        940, 452, LARGEUR, HAUTEUR,
        "Grille 4 par 3 et modele de transition",
        "A gauche, une grille de 4 colonnes et 3 lignes : depart en (1,1), mur en (2,2), "
        "etats terminaux +1 en (4,3) et -1 en (4,2). A droite, l'action vers le haut : "
        "0,8 vers le haut, 0,1 vers la gauche, 0,1 vers la droite.",
    )
    add = p.append
    dessiner_cadre(add, ORIGINE)
    dessiner_terminaux(add, ORIGINE)
    cx, cy = centre(DEPART, ORIGINE)
    ecrire(add, cx, cy + 5, "Départ", 15, ACCENT, "600")
    for colonne in range(1, COLONNES + 1):
        ecrire(add, ORIGINE[0] + (colonne - 0.5) * CELLULE, ORIGINE[1] + LIGNES * CELLULE + 24,
               str(colonne), 17)
    for ligne in range(1, LIGNES + 1):
        ecrire(add, 16, ORIGINE[1] + (LIGNES - ligne + 0.5) * CELLULE + 6, str(ligne), 17)

    x, y, cote = CASE
    mx, my = x + cote / 2, y + cote / 2
    add(f'<rect x="{n(x)}" y="{n(y)}" width="{n(cote)}" height="{n(cote)}" fill="#ffffff" '
        f'stroke="{TEXT}" stroke-width="3"/>')
    fleche(add, mx, my, 48, 180, 2.6, TEXT_LIGHT)
    fleche(add, mx, my, 48, 0, 2.6, TEXT_LIGHT)
    fleche(add, mx, my + 14, 74, 270, 6.5, ACCENT)
    ecrire(add, mx, y - 34, f"{VOULUE:.1f}".replace(".", ","), 20, ACCENT, "600")
    for cote_x in (mx - 68, mx + 68):
        ecrire(add, cote_x, my + 6, f"{DEVIEE:.1f}".replace(".", ","), 17)
    ecrire(add, mx, y + cote + 26, "action « haut »", 16)
    add("</svg>")
    return "\n".join(p)


if __name__ == "__main__":
    raise SystemExit(ecrire_svg(NOM, render))
