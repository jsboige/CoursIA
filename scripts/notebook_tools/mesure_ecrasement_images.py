"""Mesure la part de signal ecrase dans un jeu d'images (pixels au plafond 255).

Ce script ne lance aucun apprentissage : il lit des dossiers d'images et en sort des
nombres. Il sert au carnet Gen3D-15 (OneCurve-GS) a quantifier ce que la surexposition
fait aux photos reelles du jeu LOM avant meme qu'un modele n'intervienne : une fois un
pixel code a 255, sa luminance est perdue, et aucune courbe de correction ne peut la
retrouver.

Usage (a lancer la ou sont les images) -- `--root` est le dossier du jeu LOM,
qui contient un sous-dossier par scene :
    python mesure_ecrasement_images.py --root <dossier LOM> \
        --scenes bike,buu,chair,sofa,shrub --folders low,over_exp,high --out ecrasement.json

Le JSON produit, par scene et par dossier :
    n             : nombre d'images mesurees ;
    part_moyenne  : part moyenne, par image, des pixels dont un canal au moins vaut 255 ;
    part_max      : part la plus forte observee sur une image ;
    blanc_moyen   : part moyenne des pixels entierement blancs (trois canaux a 255) ;
    luma_moyenne  : luminance moyenne des pixels (0 a 255).

Aucune image n'est lue en dehors du dossier indique, et aucune n'est ecrite ni copiee :
seuls des nombres sortent du script.

Bibliotheque standard + numpy + pillow.
"""

from __future__ import annotations

import argparse
import json
from pathlib import Path
from typing import Any

import numpy as np
from PIL import Image

EXTENSIONS = {".jpg", ".jpeg", ".png"}


def mesurer_dossier(dossier: Path) -> dict[str, Any]:
    """Part de signal ecrase et luminance moyenne d'un dossier d'images."""
    fichiers = sorted(p for p in dossier.iterdir() if p.suffix.lower() in EXTENSIONS)
    parts: list[float] = []
    blancs: list[float] = []
    lumas: list[float] = []
    for fichier in fichiers:
        with Image.open(fichier) as image:
            tableau = np.asarray(image.convert("RGB"), dtype=np.uint8)
        parts.append(float((tableau == 255).any(axis=2).mean()))
        blancs.append(float((tableau == 255).all(axis=2).mean()))
        lumas.append(float(tableau.mean()))
    return {
        "n": len(fichiers),
        "part_moyenne": float(np.mean(parts)) if parts else None,
        "part_max": float(np.max(parts)) if parts else None,
        "blanc_moyen": float(np.mean(blancs)) if blancs else None,
        "luma_moyenne": float(np.mean(lumas)) if lumas else None,
    }


def main() -> int:
    analyseur = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    analyseur.add_argument("--root", required=True, help="racine du jeu (un dossier par scene)")
    analyseur.add_argument("--scenes", required=True, help="scenes mesurees, separees par des virgules")
    analyseur.add_argument("--folders", default="low,over_exp,high", help="dossiers d'images mesures")
    analyseur.add_argument("--out", default="", help="fichier JSON a ecrire (vide = sortie standard)")
    arguments = analyseur.parse_args()

    racine = Path(arguments.root)
    dossiers = [d.strip() for d in arguments.folders.split(",") if d.strip()]
    resultat: dict[str, Any] = {}
    for scene in (s.strip() for s in arguments.scenes.split(",") if s.strip()):
        resultat[scene] = {}
        for nom in dossiers:
            chemin = racine / scene / nom
            if chemin.is_dir():
                resultat[scene][nom] = mesurer_dossier(chemin)

    texte = json.dumps(resultat, ensure_ascii=False, indent=1)
    if arguments.out:
        Path(arguments.out).write_text(texte + "\n", encoding="utf-8")
        print(f"mesure ecrite dans {arguments.out} ({len(resultat)} scenes)")
    else:
        print(texte)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
