"""Base commune des figures generees du deck 04-probabilites.

Constantes partagees (police, palette du theme, texte avec lisere) et ecriture
deterministe d'un SVG par generateur : `python gen_fig_<nom>.py` ecrit
`fig_<nom>.svg` a cote du script, `--check` n'ecrit rien et sort en 1 si le
fichier differe. Aucune graine, aucun horodatage.

Rendu : `python gen_fig_<nom>.py --preview /chemin/sortie.png` rasterise le SVG
avec Playwright (le SVG est place seul dans une page, sur le fond gris
`--color-bg` du theme, donc les lisere blancs se lisent comme dans le deck).
"""

from __future__ import annotations

import argparse
from pathlib import Path
from xml.sax.saxutils import escape as echapper

# Police et palette du deck : `slides/theme-ia101/styles/index.css:4-12`
# (accent, accent-light, coral, teal, text) ; les deux teintes des noeuds de la
# chaine soleil/pluie sont celles relevees sur le media d'origine `img_036.png`.
FONT = "Segoe UI, DejaVu Sans, Helvetica, Arial, sans-serif"
ACCENT = "#8B1A1A"
ACCENT_LIGHT = "#C0392B"
CORAL = "#FF6B6B"
TEAL = "#6b9696"
TEXT = "#2C3E50"
TEXT_LIGHT = "#7F8C8D"
PURPLE = "#6C1F7A"
SUN = "#F5C400"
RAIN = "#BFDCE2"
FOND = "#F5F5F5"

# Un texte pose sur un trait reste lisible grace a un lisere blanc.
HALO = 'paint-order="stroke" stroke="#ffffff" stroke-width="3.2" stroke-linejoin="round"'


def n(value: float) -> str:
    """Nombre SVG : au plus 2 decimales, point decimal, sans zero final."""
    if abs(value) < 1e-9:
        value = 0.0
    return f"{value:.2f}".rstrip("0").rstrip(".")


def texte(x: float, y: float, chaine: str, size: float, fill: str = TEXT,
          anchor: str = "start", weight: str = "normal", italic: bool = False,
          halo: bool = True) -> str:
    extra = ' font-style="italic"' if italic else ""
    lisere = HALO if halo else ""
    return (
        f'<text x="{n(x)}" y="{n(y)}" font-family="{FONT}" font-size="{n(size)}" '
        f'font-weight="{weight}" fill="{fill}" text-anchor="{anchor}"{extra} {lisere}>'
        f'{chaine}</text>'
    )


def indice(x: float, y: float, lettre: str, numero: int, size: float, fill: str = TEXT,
           anchor: str = "middle") -> str:
    """`X_1` : lettre, puis indice en plus petit, decale vers le bas.

    En ancre `middle`, le groupe est recentre pour que le couple lettre+indice
    reste centre dans son noeud (l'indice decale la masse d'encre vers la droite).
    """
    if anchor != "middle":
        raise ValueError("indice() ne gere que l'ancrage central")
    x = x - size * 0.22
    return (
        texte(x, y, lettre, size, fill, anchor="middle", halo=False)
        + texte(x + size * 0.48, y + size * 0.28, str(numero), size * 0.68, fill,
                anchor="middle", halo=False)
    )


def ouvrir_svg(width: int, height: int, view_w: float, view_h: float, titre: str,
               description: str) -> list[str]:
    """Ouverture commune : `width`/`height` = pixels, `viewBox` = le dessin.

    Titre et description sont echappes : une formule comme « -0,0221 < R(s) < 0 »
    contient un chevron, qui rendrait le XML mal forme (l'image ne s'affiche
    alors pas dans le navigateur).
    """
    return [
        f'<svg xmlns="http://www.w3.org/2000/svg" width="{width}" height="{height}" '
        f'viewBox="0 0 {n(view_w)} {n(view_h)}" role="img" '
        f'aria-labelledby="titre desc">',
        f'<title id="titre">{echapper(titre)}</title>',
        f'<desc id="desc">{echapper(description)}</desc>',
    ]


def ecrire_svg(nom: str, rendu, argv: list[str] | None = None) -> int:
    """Ecrit `fig_<nom>.svg` ; `--check` compare, `--preview` rasterise."""
    ap = argparse.ArgumentParser(description=f"Genere fig_{nom}.svg")
    ap.add_argument("--check", action="store_true", help="n'ecrit rien, signale les ecarts")
    ap.add_argument("--preview", type=Path, default=None, help="rasterise le SVG (PNG)")
    args = ap.parse_args(argv)
    out = Path(__file__).with_name(f"fig_{nom}.svg")
    text = rendu()
    if args.check:
        current = out.read_text(encoding="utf-8") if out.exists() else ""
        print(f"{out.name} : {'identique' if current == text else 'DIFFERENT'}")
        return 0 if current == text else 1
    out.write_text(text, encoding="utf-8", newline="\n")
    print(f"ecrit {out.name} ({len(text)} octets)")
    if args.preview:
        args.preview.parent.mkdir(parents=True, exist_ok=True)
        rasteriser(out, args.preview)
        print(f"ecrit {args.preview}")
    return 0


def rasteriser(svg: Path, png: Path, echelle: float = 2.0) -> None:
    """Rasterise un SVG seul dans la page, sur le fond du deck, avec Playwright.

    Le navigateur recoit un chemin de fichier absolu en URL ; aucun autre asset
    n'est accessible (le SVG n'a pas de reference externe, verifie par le balisage
    genere ici : pas d'attribut href, pas d'image embarquee).
    """
    from playwright.sync_api import sync_playwright

    with sync_playwright() as p:
        browser = p.chromium.launch()
        page = browser.new_page(device_scale_factor=echelle)
        page.set_viewport_size({"width": 1200, "height": 900})
        page.set_content(
            "<!doctype html><html><head><meta charset='utf-8'>"
            f"<style>body {{ margin: 0; padding: 8px; background: {FOND}; }}</style>"
            "</head><body>"
            f"{svg.read_text(encoding='utf-8')}</body></html>"
        )
        page.locator("svg").screenshot(path=str(png))
        browser.close()


if __name__ == "__main__":
    raise SystemExit(
        "Module partage : lancer un generateur concret, "
        "par exemple gen_fig_chaine_markov_soleil_pluie.py"
    )
