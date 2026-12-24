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

from fig04_commun import FONT, TEXT, TEXT_LIGHT, ecrire_svg, n, ouvrir_svg

NOM = "politique_optimale_grille_43"

# --- modele du MDP (celui de la diapositive 101)
COLONNES, LIGNES = 4, 3
MUR = (2, 2)
PLUS, MOINS = (4, 3), (4, 2)
DEPLACEMENT = {"^": (0, 1), "v": (0, -1), "<": (-1, 0), ">": (1, 0)}
PERPENDICULAIRE = {"^": ("<", ">"), "v": ("<", ">"), "<": ("^", "v"), ">": ("^", "v")}
ACTIONS = "^v<>"
NOM_ACTION = {"^": "vers le haut", "v": "vers le bas", "<": "vers la gauche", ">": "vers la droite"}
ETATS = [
    (x, y) for y in range(LIGNES, 0, -1) for x in range(1, COLONNES + 1)
    if (x, y) not in (MUR, PLUS, MOINS)
]
R_DESSIN = -0.01

# --- dessin
CELLULE = 60.0
ORIGINE = (20.0, 12.0)
LARGEUR, HAUTEUR = 280.0, 252.0
POLICE_LEGENDE = 22.0
POLICE_TERMINAL = 20.0


def pas(etat: tuple[int, int], action: str) -> tuple[int, int]:
    """Case atteinte par un pas `action` ; le mur et le bord renvoient sur place."""
    dx, dy = DEPLACEMENT[action]
    cible = (etat[0] + dx, etat[1] + dy)
    dans_la_grille = 1 <= cible[0] <= COLONNES and 1 <= cible[1] <= LIGNES
    return cible if dans_la_grille and cible != MUR else etat


def q_valeur(etat: tuple[int, int], action: str, r: float, valeurs: dict) -> float:
    """Q(s, a) = r + somme P(s' | s, a) U(s')."""
    moves = [(pas(etat, action), 0.8)]
    moves += [(pas(etat, cote), 0.1) for cote in PERPENDICULAIRE[action]]
    total = r
    for cible, proba in moves:
        if cible == PLUS:
            total += proba
        elif cible == MOINS:
            total -= proba
        else:
            total += proba * valeurs[cible]
    return total


def valeurs_utilite(r: float, tolerance: float = 1e-13, limite: int = 200000) -> dict:
    """Iteration de la valeur (facteur 1) jusqu'a |delta| < tolerance."""
    valeurs = {etat: 0.0 for etat in ETATS}
    for _ in range(limite):
        nouvelles = {etat: max(q_valeur(etat, action, r, valeurs) for action in ACTIONS)
                     for etat in ETATS}
        ecart = max(abs(nouvelles[etat] - valeurs[etat]) for etat in ETATS)
        valeurs = nouvelles
        if ecart < tolerance:
            return valeurs
    raise RuntimeError("l'iteration de la valeur ne converge pas")


def politique(r: float) -> dict:
    """Politique gloutonne pour la recompense `r` sur les etats non terminaux."""
    valeurs = valeurs_utilite(r)
    return {etat: max(ACTIONS, key=lambda action: q_valeur(etat, action, r, valeurs))
            for etat in ETATS}


def borne_inferieure() -> float:
    """Borne ou la politique change : dichotomie sur l'action en (4,1).

    En dessous, l'agent de (4,1) fuit vers la gauche ; au-dessus, il descend
    vers +1, malgre le risque de tomber sur -1.
    """
    bas, haut = -0.05, -0.001
    if politique(bas)[(4, 1)] != "<" or politique(haut)[(4, 1)] != "v":
        raise RuntimeError("la dichotomie n'encadre pas le changement de politique")
    for _ in range(60):
        milieu = (bas + haut) / 2
        if politique(milieu)[(4, 1)] == "<":
            bas = milieu
        else:
            haut = milieu
    return (bas + haut) / 2


def centre(etat: tuple[int, int]) -> tuple[float, float]:
    """Centre de la case `etat` dans le dessin (ligne 1 en bas)."""
    return (ORIGINE[0] + (etat[0] - 0.5) * CELLULE,
            ORIGINE[1] + (LIGNES - etat[1] + 0.5) * CELLULE)


def fleche_etat(cx: float, cy: float, action: str) -> str:
    """Fleche pleine au centre de la case, orientee selon l'action."""
    angle = {"^": 270.0, "v": 90.0, "<": 180.0, ">": 0.0}[action]
    return (
        f'<path d="M-15,-2.6 L5,-2.6 L5,-9 L17,0 L5,9 L5,2.6 L-15,2.6 Z" fill="{TEXT}" '
        f'transform="translate({n(cx)},{n(cy)}) rotate({n(angle)})"/>'
    )


def libelle_texte(etat: tuple[int, int], pi: dict) -> str:
    if etat == MUR:
        return "mur"
    if etat == PLUS:
        return "+1"
    if etat == MOINS:
        return "-1"
    return NOM_ACTION[pi[etat]]


def description(pi: dict) -> str:
    """La politique calculee, en mots, ligne du haut vers la ligne du bas."""
    lignes = []
    for y in range(LIGNES, 0, -1):
        cases = [libelle_texte((x, y), pi) for x in range(1, COLONNES + 1)]
        lignes.append("ligne du haut : " if y == LIGNES else "ligne du bas : " if y == 1
                      else "ligne du milieu : ")
        lignes.append(", ".join(cases) + ". ")
    return (
        "Grille de 4 colonnes et 3 lignes, politique optimale. " + "".join(lignes)
        + "Legende : -0,0221 < R(s) < 0."
    )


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
        description(pi),
    )
    add = p.append
    x0, y0 = ORIGINE
    largeur_grille, hauteur_grille = COLONNES * CELLULE, LIGNES * CELLULE
    add(f'<rect x="{n(x0)}" y="{n(y0)}" width="{n(largeur_grille)}" height="{n(hauteur_grille)}" '
        f'fill="#ffffff" stroke="{TEXT}" stroke-width="4"/>')
    for colonne in range(1, COLONNES):
        x = x0 + colonne * CELLULE
        add(f'<line x1="{n(x)}" y1="{n(y0)}" x2="{n(x)}" y2="{n(y0 + hauteur_grille)}" '
            f'stroke="{TEXT}" stroke-width="3"/>')
    for ligne in range(1, LIGNES):
        y = y0 + ligne * CELLULE
        add(f'<line x1="{n(x0)}" y1="{n(y)}" x2="{n(x0 + largeur_grille)}" y2="{n(y)}" '
            f'stroke="{TEXT}" stroke-width="3"/>')

    # Le mur : case pleine, sans fleche
    mx, my = centre(MUR)
    add(f'<rect x="{n(mx - CELLULE / 2)}" y="{n(my - CELLULE / 2)}" width="{n(CELLULE)}" '
        f'height="{n(CELLULE)}" fill="{TEXT_LIGHT}"/>')
    # Une fleche par etat non terminal
    for etat in ETATS:
        cx, cy = centre(etat)
        add(fleche_etat(cx, cy, pi[etat]))
    # Les terminaux : une boite et leur gain
    for etat, gain_texte in ((PLUS, "+1"), (MOINS, "−1")):
        cx, cy = centre(etat)
        add(f'<rect x="{n(cx - 21)}" y="{n(cy - 14)}" width="42" height="28" rx="2" '
            f'fill="#ffffff" stroke="{TEXT}" stroke-width="3"/>')
        add(f'<text x="{n(cx)}" y="{n(cy + 7)}" font-family="{FONT}" '
            f'font-size="{n(POLICE_TERMINAL)}" font-weight="600" fill="{TEXT}" '
            f'text-anchor="middle">{gain_texte}</text>')

    # --- legende : la plage de recompense pour laquelle cette politique est optimale
    borne_texte = "−" + f"{abs(borne):.4f}".replace(".", ",")
    add(f'<text x="{n(LARGEUR / 2)}" y="228" font-family="{FONT}" '
        f'font-size="{n(POLICE_LEGENDE)}" fill="{TEXT}" text-anchor="middle">'
        f'<tspan>{borne_texte} &lt; </tspan>'
        f'<tspan font-style="italic">R</tspan><tspan>(s) &lt; 0</tspan></text>')
    add("</svg>")
    return "\n".join(p)


if __name__ == "__main__":
    raise SystemExit(ecrire_svg(NOM, render))
