#!/usr/bin/env python3
"""Recadre une trame de l'arbre des carnets et y dessine la legende des langages.

La legende ne recopie aucun chiffre : elle compte, dans le journal qui a servi au
rendu, les carnets encore vivants de chaque couleur. Image et legende parlent
donc toujours du meme instant.

Usage :
    python scripts/gource/legender_arbre.py --journal arbre.log \\
        --trame arbre.png --out arbre.jpg
"""

from __future__ import annotations

import argparse
from collections import Counter
from pathlib import Path

from PIL import Image, ImageChops, ImageDraw, ImageFont

from journal_par_noyau import COULEURS

FOND = (0x0E, 0x15, 0x12)
ENCRE = (230, 239, 232)
#: Ecart de teinte sous lequel un pixel est du fond (halo des branches, bruit du codec).
SEUIL = 48


def comptes_du_journal(texte: str) -> Counter:
    """Carnets vivants a la fin du journal, par famille de langage."""
    familles = {couleur: nom for nom, couleur in COULEURS.items()}
    vivants: dict[str, str] = {}
    for ligne in texte.splitlines():
        _, _, action, chemin, couleur = ligne.split("|")
        if action == "D":
            vivants.pop(chemin, None)
        elif couleur in familles:
            vivants[chemin] = familles[couleur]
    return Counter(vivants.values())


def cadre_de_l_arbre(image: Image.Image, marge: int) -> tuple[int, int, int, int]:
    """Rectangle qui contient l'arbre, elargi de `marge` et borne a l'image."""
    ecart = ImageChops.difference(image, Image.new("RGB", image.size, FOND)).convert("L")
    boite = ecart.point(lambda valeur: 255 if valeur > SEUIL else 0).getbbox()
    if boite is None:
        raise ValueError("trame vide : aucun pixel ne se detache du fond")
    gauche, haut, droite, bas = boite
    return (
        max(0, gauche - marge),
        max(0, haut - marge),
        min(image.width, droite + marge),
        min(image.height, bas + marge),
    )


def composer(trame: Image.Image, comptes: Counter, largeur: int) -> Image.Image:
    """Arbre recadre, avec a sa gauche une ligne de legende par langage present."""
    arbre = trame.convert("RGB")
    arbre = arbre.crop(cadre_de_l_arbre(arbre, marge=arbre.height // 40))
    colonne = largeur // 7
    echelle = (largeur - colonne) / arbre.width
    arbre = arbre.resize((largeur - colonne, round(arbre.height * echelle)), Image.Resampling.LANCZOS)

    image = Image.new("RGB", (largeur, arbre.height), FOND)
    image.paste(arbre, (colonne, 0))
    dessin = ImageDraw.Draw(image)
    corps = largeur // 64
    police = ImageFont.load_default(size=corps)
    x, y = corps * 2, corps * 2
    for nom, couleur in COULEURS.items():
        if not comptes[nom]:
            continue
        dessin.ellipse((x, y, x + corps, y + corps), fill=f"#{couleur}")
        dessin.text((x + corps * 1.6, y + corps / 2), f"{nom}  {comptes[nom]}", fill=ENCRE, font=police, anchor="lm")
        y += corps * 2
    return image


def main(argv: list[str] | None = None) -> int:
    analyse = argparse.ArgumentParser(description=(__doc__ or "").splitlines()[0])
    analyse.add_argument("--journal", type=Path, required=True)
    analyse.add_argument("--trame", type=Path, required=True)
    analyse.add_argument("--out", type=Path, required=True)
    analyse.add_argument("--largeur", type=int, default=1600)
    options = analyse.parse_args(argv)

    comptes = comptes_du_journal(options.journal.read_text(encoding="utf-8"))
    with Image.open(options.trame) as trame:
        image = composer(trame, comptes, options.largeur)
    image.save(options.out, quality=86, optimize=True, progressive=True)
    detail = ", ".join(f"{nom} {nombre}" for nom, nombre in comptes.most_common())
    print(f"{options.out} : {image.width}x{image.height}, {options.out.stat().st_size} octets ; {detail}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
