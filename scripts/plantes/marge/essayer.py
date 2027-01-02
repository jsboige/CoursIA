"""Essaie la plante de marge sur une page de serie deja publiee, sans rien changer au site.

    python scripts/plantes/marge/essayer.py MyIA.AI.Notebooks/GameTheory/
    python scripts/plantes/service.py        # puis ouvrir http://127.0.0.1:8899/essai/marge.html
"""
from __future__ import annotations

import pathlib
import sys
import urllib.request
import zlib

ICI = pathlib.Path(__file__).resolve().parent
SITE = "https://jsboige.github.io/CoursIA/"


def planter(page: str, adresse: str) -> str:
    """Ajoute a une page du site sa base d'origine et le script de la plante."""
    graine = zlib.crc32(adresse.encode()) % 1000
    script = ('<script type="module">const { planter } = await import(location.origin + "/marge/plante.js"); '
              f"planter({{ graine: {graine} }});</script></body>")
    if page.count("</body>") != 1 or "<head>" not in page:
        raise ValueError("page inattendue : <head> absent ou </body> multiple")
    return page.replace("<head>", f'<head><base href="{SITE}{adresse}">', 1).replace("</body>", script)


def main() -> None:
    adresse = sys.argv[1] if len(sys.argv) > 1 else "MyIA.AI.Notebooks/GameTheory/"
    with urllib.request.urlopen(SITE + adresse, timeout=60) as reponse:
        page = reponse.read().decode("utf-8")
    sortie = ICI.parent / "essai" / "marge.html"
    sortie.parent.mkdir(exist_ok=True)
    sortie.write_text(planter(page, adresse), encoding="utf-8", newline="\n")
    print("page ecrite ; lancer service.py puis ouvrir /essai/marge.html")


if __name__ == "__main__":
    main()
