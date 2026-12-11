"""Genere `fig_andor_aspirateur.svg` : l'arbre ET-OU de l'aspirateur glissant.

Remplace `images/img_034.png` sur la diapositive 50 (« Exploration avec actions
non deterministes »), media herite du PPTX dont la provenance et la licence ne
sont pas etablies (census #28877, issue #30396).

La figure reproduit **la structure de l'image qu'elle remplace**, relevee sur
le media d'origine :

- un rectangle d'etat 1 en haut (deux cases A|B, salete dans les deux, aspirateur
  dans A) ;
- deux branches de sortie : « Aspirer » a gauche, « Droite » a droite ;
- sous « Aspirer », un noeud ET mene a l'etat 5 (aspirateur en A, A propre) ;
- depuis l'etat 5, une action « Droite » mene par un noeud ET a l'etat 6
  (aspirateur en B, A propre) **ou** ramene a l'etat 5 ;
- depuis l'etat 1, l'action « Droite » mène par un noeud ET a l'etat 2
  (aspirateur en B, salete dans les deux) **ou** ramene a l'etat 1 ;
- les etats terminaux 6 et 2 portent chacun deux traits sortants : l'arbre se
  poursuit (ils ont encore des actions possibles) — c'est la lecture que fait la
  diapo des « solutions cycliques ».

Les etats sont numerotes comme sur l'original (1, 2, 5, 6) ; aucun libelle
« but » ou « echec » n'est ajoute, l'original n'en portait pas. Le retour en
trait tirete est legende « l'action echoue, l'etat reste ».

L'image est en position absolue sur la diapo (`max-height: 45vh`), donc c'est
sa taille intrinseque qui decide de son emprise. Le media remplace
(`img_034.png`, 345x286) etait affiche agrandi a 507x420, soit 1,47x : le
defaut signale par #30396. On fixe donc les attributs `width`/`height` du SVG
sur **690x570**, le double de la taille d'affichage visee (~690x572 demande),
et le `viewBox` porte le dessin (460x380, soit exactement la moitie). Un SVG
etant rasterise par le navigateur a la taille de rendu, l'affichage devient une
reduction et la figure reste nette a toute echelle.

L'emprise au coin bas-droit reste celle de l'image d'origine : `max-height`
plafonne la hauteur dans les deux cas, donc la figure occupe la meme place.

Usage :
    python gen_fig_andor_aspirateur.py            # ecrit le SVG
    python gen_fig_andor_aspirateur.py --check    # n'ecrit rien, signale les ecarts

Sortie deterministe : aucun appel a `random`, aucun horodatage.
"""

from __future__ import annotations

import argparse
import math
from pathlib import Path

OUT = Path(__file__).with_name("fig_andor_aspirateur.svg")

ANDOR_W, ANDOR_H = 690, 570
ANDOR_VIEW_W, ANDOR_VIEW_H = 460, 380

FONT = "Segoe UI, DejaVu Sans, Helvetica, Arial, sans-serif"

# Un texte pose sur un trait reste lisible grace a un lisere blanc.
HALO = 'paint-order="stroke" stroke="#ffffff" stroke-width="3.2" stroke-linejoin="round"'

# Chaque etat de l'arbre : (numero, position de l'aspirateur, salete de A, salete de B).
# Les quatre etats sont ceux de l'image d'origine ; les saletes et la position de
# l'aspirateur sont celles que l'enonce de la diapo impose.
ETAT_1 = (1, "A", True, True)    # aspirateur en A, salete dans A et dans B
ETAT_2 = (2, "B", True, True)    # aspirateur en B, salete dans A et dans B
ETAT_5 = (5, "A", False, True)   # aspirateur en A, A propre (B encore sale)
ETAT_6 = (6, "B", False, True)   # aspirateur en B, A propre (B encore sale)


def _arrow(x1: float, y1: float, x2: float, y2: float, color: str = "#33415c",
           width: float = 1.4) -> str:
    ang = math.atan2(y2 - y1, x2 - x1)
    head = "".join(
        f'<line x1="{x2:.1f}" y1="{y2:.1f}" x2="{x2 - 8 * math.cos(ang + d):.1f}" '
        f'y2="{y2 - 8 * math.sin(ang + d):.1f}" stroke="{color}" stroke-width="{width}"/>'
        for d in (0.45, -0.45)
    )
    return (
        f'<line x1="{x1:.1f}" y1="{y1:.1f}" x2="{x2:.1f}" y2="{y2:.1f}" '
        f'stroke="{color}" stroke-width="{width}"/>' + head
    )


def render() -> str:
    parts: list[str] = []
    add = parts.append
    add(
        f'<svg xmlns="http://www.w3.org/2000/svg" width="{ANDOR_W}" height="{ANDOR_H}" '
        f'viewBox="0 0 {ANDOR_VIEW_W} {ANDOR_VIEW_H}" role="img" '
        f'aria-label="Arbre ET-OU de l aspirateur glissant : depuis l etat 1, aspirer mene '
        f'a l etat 5 et se deplacer a droite a l etat 2 ; depuis l etat 5, se deplacer a '
        f'droite mene a l etat 6 ; chaque deplacement peut echouer et laisser '
        f'l etat inchange">'
    )
    add(f'<rect width="{ANDOR_VIEW_W}" height="{ANDOR_VIEW_H}" fill="#ffffff"/>')

    BOX_W, BOX_H = 116, 46

    def etat(cx: float, cy: float, numero: int, position: str, sale_a: bool,
             sale_b: bool) -> str:
        """Le rectangle d'etat : deux cases A|B, la salete qui reste, l'aspirateur."""
        x0, y0 = cx - BOX_W / 2, cy - BOX_H / 2
        demi = BOX_W / 2
        s = [
            f'<rect x="{x0:.0f}" y="{y0:.0f}" width="{BOX_W}" height="{BOX_H}" rx="4" '
            f'fill="#fbfcfe" stroke="#33415c" stroke-width="1.4"/>',
            f'<text x="{x0 + 6:.0f}" y="{y0 + 12:.0f}" font-family="{FONT}" font-size="11" '
            f'font-weight="600" fill="#33415c">{numero}</text>',
        ]
        cases_y = y0 + 20
        for nom, dx, sale in (("A", -demi / 2, sale_a), ("B", demi / 2, sale_b)):
            s.append(
                f'<text x="{cx + dx - 12:.0f}" y="{cases_y + 8:.0f}" font-family="{FONT}" '
                f'font-size="9" fill="#7c8aa0">{nom}</text>'
            )
            if sale:
                s.append(
                    f'<path d="M{cx + dx - 7:.0f},{cases_y + 2:.0f} l9,0 l-1.4,5 l-6.2,0 z" '
                    f'fill="#8a6a3f"/>'
                )
            if position == nom:
                s.append(
                    f'<circle cx="{cx + dx - 2:.0f}" cy="{cases_y + 13:.0f}" r="4.2" '
                    f'fill="#3f6d9e"/>'
                )
        s.append(
            f'<line x1="{cx:.0f}" y1="{cases_y - 2:.0f}" x2="{cx:.0f}" '
            f'y2="{cases_y + 16:.0f}" stroke="#c9d2e0" stroke-width="1"/>'
        )
        return "".join(s)

    def noeud(cx: float, cy: float) -> str:
        return (
            f'<circle cx="{cx:.0f}" cy="{cy:.0f}" r="9" fill="#ffffff" stroke="#33415c" '
            f'stroke-width="1.5"/>'
        )

    def label(x: float, y: float, text: str, size: float = 11, fill: str = "#33415c",
              anchor: str = "start", italic: bool = False, weight: str = "normal") -> str:
        extra = ' font-style="italic"' if italic else ""
        return (
            f'<text x="{x:.0f}" y="{y:.0f}" font-family="{FONT}" font-size="{size:g}" '
            f'font-weight="{weight}" fill="{fill}" text-anchor="{anchor}"{extra} {HALO}>'
            f'{text}</text>'
        )

    # --- geometrie -----------------------------------------------------------
    E1_X, E1_Y = 230.0, 34.0     # etat 1, en haut
    ASPIRER_X, ASPIRER_Y = 140.0, 122.0
    DROITE_X, DROITE_Y = 330.0, 122.0
    E5_X, E5_Y = 140.0, 196.0
    E5_DROITE_X, E5_DROITE_Y = 140.0, 258.0
    E6_X, E6_Y = 140.0, 316.0
    E2_X, E2_Y = 330.0, 316.0

    # --- etat initial --------------------------------------------------------
    add(etat(E1_X, E1_Y, *ETAT_1))

    # --- deux choix de l'agent (branches OU) ----------------------------------
    add(_arrow(E1_X - 26, E1_Y + 24, ASPIRER_X + 5, ASPIRER_Y - 10))
    add(_arrow(E1_X + 26, E1_Y + 24, DROITE_X - 5, DROITE_Y - 10))
    add(label(ASPIRER_X - 32, ASPIRER_Y - 26, "Aspirer", 12, italic=True))
    add(label(DROITE_X - 18, DROITE_Y - 26, "Droite", 12, italic=True))

    # --- resultats de l'environnement (noeuds ET) -----------------------------
    add(noeud(ASPIRER_X, ASPIRER_Y))
    add(noeud(DROITE_X, DROITE_Y))
    add(_arrow(ASPIRER_X, ASPIRER_Y + 9, ASPIRER_X, E5_Y - 24))
    add(_arrow(DROITE_X, DROITE_Y + 9, DROITE_X, E2_Y - 24))

    # retour : l'action de deplacement echoue, l'etat ne change pas
    add(
        f'<path d="M{DROITE_X + 8:.0f},{DROITE_Y - 2:.0f} '
        f'Q{E1_X + 118:.0f},{DROITE_Y - 34:.0f} {E1_X + 60:.0f},{E1_Y - 6:.0f}" '
        f'fill="none" stroke="#8a6a3f" stroke-width="1.3" stroke-dasharray="4 3"/>'
    )

    # --- etat 5 : apres avoir aspire ------------------------------------------
    add(etat(E5_X, E5_Y, *ETAT_5))
    add(_arrow(E5_X, E5_Y + 24, E5_DROITE_X + 3, E5_DROITE_Y - 10))
    add(label(E5_X - 16, E5_DROITE_Y - 22, "Droite", 11, italic=True))
    add(noeud(E5_DROITE_X, E5_DROITE_Y))

    # --- etat 6 ou retour sur l'etat 5 ----------------------------------------
    add(_arrow(E5_DROITE_X - 4, E5_DROITE_Y + 9, E6_X, E6_Y - 24))
    add(
        f'<path d="M{E5_DROITE_X - 8:.0f},{E5_DROITE_Y + 2:.0f} '
        f'Q{E5_X - 62:.0f},{E5_DROITE_Y - 26:.0f} {E5_X - BOX_W / 2 + 2:.0f},{E5_Y - 4:.0f}" '
        f'fill="none" stroke="#8a6a3f" stroke-width="1.3" stroke-dasharray="4 3"/>'
    )
    add(etat(E6_X, E6_Y, *ETAT_6))
    add(etat(E2_X, E2_Y, *ETAT_2))

    # --- les etats terminaux ont encore des actions possibles -----------------
    for cx in (E6_X, E2_X):
        add(
            f'<line x1="{cx - 14:.0f}" y1="{E6_Y + 23:.0f}" x2="{cx - 14:.0f}" '
            f'y2="{E6_Y + 36:.0f}" stroke="#8a6a3f" stroke-width="1.1" stroke-dasharray="3 3"/>'
        )
        add(
            f'<line x1="{cx + 14:.0f}" y1="{E6_Y + 23:.0f}" x2="{cx + 14:.0f}" '
            f'y2="{E6_Y + 36:.0f}" stroke="#8a6a3f" stroke-width="1.1" stroke-dasharray="3 3"/>'
        )

    # --- legende --------------------------------------------------------------
    # La legende tient dans la largeur du viewBox (460) : deux colonnes de
    # 10 px, a 12 et a 250 px.
    add(label(12, 366, "noeud OU : l'agent choisit l'action", 10, "#33415c"))
    add(label(12, 376, "noeud ET : l'environnement decide du resultat", 10, "#33415c"))
    add(label(250, 366, "trait tirete : l'action echoue, l'etat reste", 10, "#8a6a3f"))
    add(label(250, 376, "etats 2 et 6 : l'arbre se poursuit", 10, "#8a6a3f"))

    add("</svg>")
    return "\n".join(parts)


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--check", action="store_true", help="n'ecrit rien, signale les ecarts")
    a = ap.parse_args(argv)

    text = render()
    if a.check:
        current = OUT.read_text(encoding="utf-8") if OUT.exists() else ""
        etat = "identique" if current == text else "DIFFERENT"
        print(f"{OUT.name} : {etat}")
        return 0 if current == text else 1
    OUT.write_text(text, encoding="utf-8", newline="\n")
    print(f"ecrit {OUT.name} ({len(text)} octets)")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
