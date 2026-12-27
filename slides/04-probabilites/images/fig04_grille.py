"""Grille 4 x 3 des diapositives 101 et 102 : modele du MDP et dessin communs.

Modele (diapositive 101) : grille 4 colonnes x 3 lignes, etats terminaux +1 en
(4,3) et -1 en (4,2), mur en (2,2), R(s) = r sur les etats non terminaux,
facteur 1, action voulue reussie avec 0,8 et deviation a angle droit avec 0,1 de
chaque cote ; un pas bloque par le mur ou le bord laisse sur place.

La politique se calcule (iteration de la valeur, puis choix glouton) ; elle
n'est jamais recopiee d'une image.
"""

from __future__ import annotations

from fig04_commun import FONT, TEXT, TEXT_LIGHT, n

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

# --- dessin
CELLULE = 60.0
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


def changement(bas: float, haut: float, etat: tuple[int, int]) -> float:
    """Recompense ou l'action optimale en `etat` change, entre `bas` et `haut`.

    Dichotomie : l'action doit differer aux deux bouts, et ne changer qu'une fois.
    """
    en_bas, en_haut = politique(bas)[etat], politique(haut)[etat]
    if en_bas == en_haut:
        raise RuntimeError(f"aucun changement en {etat} entre {bas} et {haut}")
    for _ in range(60):
        milieu = (bas + haut) / 2
        action = politique(milieu)[etat]
        if action == en_bas:
            bas = milieu
        elif action == en_haut:
            haut = milieu
        else:
            raise RuntimeError(f"une troisieme action apparait en {etat} a r={milieu}")
    return (bas + haut) / 2


def nombre_fr(valeur: float, decimales: int = 4) -> str:
    """Nombre a virgule, avec un vrai signe moins : -0,0850."""
    signe = "−" if valeur < 0 else ""
    return signe + f"{abs(valeur):.{decimales}f}".replace(".", ",")


def centre(etat: tuple[int, int], origine: tuple[float, float]) -> tuple[float, float]:
    """Centre de la case `etat` ; `origine` est le coin haut gauche de la grille."""
    return (origine[0] + (etat[0] - 0.5) * CELLULE,
            origine[1] + (LIGNES - etat[1] + 0.5) * CELLULE)


def fleche_etat(cx: float, cy: float, action: str, couleur: str = TEXT) -> str:
    """Fleche pleine au centre de la case, orientee selon l'action."""
    angle = {"^": 270.0, "v": 90.0, "<": 180.0, ">": 0.0}[action]
    return (
        f'<path d="M-15,-2.6 L5,-2.6 L5,-9 L17,0 L5,9 L5,2.6 L-15,2.6 Z" fill="{couleur}" '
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


def lignes_en_mots(pi: dict) -> str:
    """La politique, en mots, de la ligne du haut vers la ligne du bas."""
    lignes = []
    for y in range(LIGNES, 0, -1):
        cases = [libelle_texte((x, y), pi) for x in range(1, COLONNES + 1)]
        lignes.append("ligne du haut : " if y == LIGNES else "ligne du bas : " if y == 1
                      else "ligne du milieu : ")
        lignes.append(", ".join(cases) + ". ")
    return "".join(lignes)


def dessiner_cadre(add, origine: tuple[float, float]) -> None:
    """Cadre, quadrillage et mur."""
    x0, y0 = origine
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
    mx, my = centre(MUR, origine)
    add(f'<rect x="{n(mx - CELLULE / 2)}" y="{n(my - CELLULE / 2)}" width="{n(CELLULE)}" '
        f'height="{n(CELLULE)}" fill="{TEXT_LIGHT}"/>')


def dessiner_terminaux(add, origine: tuple[float, float]) -> None:
    """Les deux etats terminaux : une boite et leur gain."""
    for etat, gain_texte in ((PLUS, "+1"), (MOINS, "−1")):
        cx, cy = centre(etat, origine)
        add(f'<rect x="{n(cx - 21)}" y="{n(cy - 14)}" width="42" height="28" rx="2" '
            f'fill="#ffffff" stroke="{TEXT}" stroke-width="3"/>')
        add(f'<text x="{n(cx)}" y="{n(cy + 7)}" font-family="{FONT}" '
            f'font-size="{n(POLICE_TERMINAL)}" font-weight="600" fill="{TEXT}" '
            f'text-anchor="middle">{gain_texte}</text>')


def dessiner_politique(add, pi: dict, origine: tuple[float, float],
                       accents: dict | None = None) -> None:
    """Une fleche par etat non terminal ; `accents` donne la couleur de certaines."""
    for etat in ETATS:
        cx, cy = centre(etat, origine)
        add(fleche_etat(cx, cy, pi[etat], (accents or {}).get(etat, TEXT)))
