#!/usr/bin/env python3
"""Mesurer l'equilibre de l'arbre d'un depot tel que le film Gource le montre.

Deux lectures, deterministes l'une et l'autre (aucun modele de vision) :

    python mesurer_equilibre.py trame IMAGE [IMAGE ...] [--tuiles REPERTOIRE]
    python mesurer_equilibre.py poids [REV] [--contre REV] [--top N] [--depot DIR]

Prerequis : Pillow pour `trame` (`pip install pillow`) ; `poids` lit un clone
local qui contient les revisions mesurees (les revisions d'un depot distant ne
sont pas lues). Les images lues sont PNG ou JPEG ; une image tronquee est
signalee par son nom et n'empeche pas de mesurer les suivantes.

`trame` mesure une image extraite du film : part d'encre, boite englobante de
l'encre (bandeau de date compris) et grille de densite 12 x 8, le tout en
pourcentage de l'image. La trame finale d'un film rendu avec `--stop-at-end`
est la seule ou la camera est stabilisee sur l'arbre entier ; en cours de film,
la trame est saturee et ne se lit pas. Avec `--tuiles`, l'image est aussi
decoupee a l'echelle 1 en tuiles de 1920 x 1080, pour que les noms de
repertoires se lisent sans interpolation (en 4K, un nom y mesure environ
30 px de haut).

`poids` compte, a une revision, ce qui pese sur chaque noeud de l'arbre :
fichiers directs par repertoire, nombre de sous-repertoires directs, et total
par entree de premier niveau. Un repertoire auquel se rattachent des centaines
de fichiers est un noeud lourd : il allonge sa branche, et la camera s'eloigne
pour contenir l'arbre entier. Avec `--contre`, la meme mesure a une seconde
revision est comparee ligne a ligne : c'est la lecture d'une semaine a l'autre.
L'arbre d'une trame se mesure au dernier commit anterieur a l'heure de son
bandeau (methode du README), jamais a une revision presumee.

Sortie : 0 si la mesure a ete faite, 1 si une image ou une revision n'a pas pu
etre lue, 2 si l'appel est mal forme.
"""
from __future__ import annotations

import argparse
import subprocess
import sys
from collections import Counter, defaultdict
from collections.abc import Mapping
from pathlib import Path

from PIL import Image

COLONNES = 12
LIGNES = 8
PAS = 4  # echantillonnage de l'encre : un pixel sur 4, en ligne et en colonne
SEUIL = 60  # au-dessus de cette moyenne des trois canaux, c'est de l'encre
TUILE = (1920, 1080)
RACINE = "(racine)"


# --- trame -----------------------------------------------------------------


def matrice_encre(image: Image.Image) -> tuple[list[list[bool]], int, int]:
    """Matrice d'encre de l'image echantillonnee (vraie hors fond noir)."""
    reduite = image.convert("RGB").resize(
        (image.width // PAS, image.height // PAS), Image.BOX
    )
    pixels = reduite.load()
    largeur, hauteur = reduite.size
    encre = [
        [sum(pixels[x, y]) > 3 * SEUIL for x in range(largeur)]
        for y in range(hauteur)
    ]
    return encre, largeur, hauteur


def mesurer_trame(chemin: Path, tuiles: Path | None) -> bool:
    """Imprime les mesures d'une trame ; faux si elle n'a pas pu etre lue."""
    try:
        image = Image.open(chemin)
        # `open` ne lit que l'en-tete : une image tronquee n'echoue qu'au
        # decodage des pixels. Forcer la lecture ici, pour que l'echec porte
        # le nom du fichier et laisse mesurer les images suivantes.
        image.load()
    except (OSError, ValueError) as err:
        print(f"illisible : {chemin} ({err})", file=sys.stderr)
        return False
    encre, largeur, hauteur = matrice_encre(image)
    total = sum(sum(ligne) for ligne in encre)
    print(f"\n== {chemin.name} : {image.width}x{image.height}, "
          f"encre {100.0 * total / (largeur * hauteur):.2f} % de la trame")
    abscisses = [x for y in range(hauteur) for x in range(largeur) if encre[y][x]]
    ordonnees = [y for y in range(hauteur) for x in range(largeur) if encre[y][x]]
    if not abscisses:
        print("   trame vide : rien a mesurer")
        return False
    gauche, droite = min(abscisses) * PAS, (max(abscisses) + 1) * PAS
    haut, bas = min(ordonnees) * PAS, (max(ordonnees) + 1) * PAS
    print(f"   boite d'encre : x {gauche}..{droite}, y {haut}..{bas} -> "
          f"largeur {droite - gauche} px ({100.0 * (droite - gauche) / image.width:.0f} %), "
          f"hauteur {bas - haut} px ({100.0 * (bas - haut) / image.height:.0f} %)")
    print(f"   densite {COLONNES} x {LIGNES}, part d'encre par case en % "
          f"(colonnes et lignes numerotees depuis 0) :")
    for ligne in range(LIGNES):
        cases = []
        for colonne in range(COLONNES):
            xa, xb = colonne * largeur // COLONNES, (colonne + 1) * largeur // COLONNES
            ya, yb = ligne * hauteur // LIGNES, (ligne + 1) * hauteur // LIGNES
            pleines = sum(encre[y][x] for y in range(ya, yb) for x in range(xa, xb))
            cases.append(f"{100.0 * pleines / ((xb - xa) * (yb - ya)):5.1f}")
        print(f"   y{ligne} " + " ".join(cases))
    if tuiles is not None:
        decouper(image, chemin, tuiles)
    return True


def decouper(image: Image.Image, chemin: Path, vers: Path) -> None:
    """Ecrit les tuiles a l'echelle 1 : <nom>_T<colonne><ligne>.png."""
    vers.mkdir(parents=True, exist_ok=True)
    image = image.convert("RGB")
    colonnes = -(-image.width // TUILE[0])
    lignes = -(-image.height // TUILE[1])
    for ligne in range(lignes):
        for colonne in range(colonnes):
            boite = (colonne * TUILE[0], ligne * TUILE[1],
                     min((colonne + 1) * TUILE[0], image.width),
                     min((ligne + 1) * TUILE[1], image.height))
            image.crop(boite).save(vers / f"{chemin.stem}_T{colonne}{ligne}.png")
    print(f"   tuiles {TUILE[0]}x{TUILE[1]} a l'echelle 1 : "
          f"{colonnes * lignes} ecrites sous {vers}")


# --- poids -----------------------------------------------------------------


class Poids:
    """Poids des repertoires d'une revision : fichiers et sous-repertoires."""

    def __init__(self, chemins: list[str]) -> None:
        self.fichiers = len(chemins)
        self.premier: Counter[str] = Counter()
        self.directs: Counter[str] = Counter()
        nb_sous: defaultdict[str, set[str]] = defaultdict(set)
        for chemin in chemins:
            self.premier[chemin.split("/")[0]] += 1
            dossier = chemin.rpartition("/")[0]
            if not dossier:
                continue
            self.directs[dossier] += 1
            parent, _, nom = dossier.rpartition("/")
            nb_sous[parent or RACINE].add(nom)
        self.sous: dict[str, int] = {parent: len(noms) for parent, noms in nb_sous.items()}


def lister(depot: Path, revision: str) -> list[str]:
    """Chemins de tous les fichiers d'une revision."""
    resultat = subprocess.run(
        ["git", "-C", str(depot), "-c", "core.quotepath=false",
         "ls-tree", "-r", "--name-only", "-z", revision],
        capture_output=True, text=True, encoding="utf-8", errors="replace", check=False,
    )
    if resultat.returncode != 0:
        raise OSError(resultat.stderr.strip() or f"git ls-tree {revision} : echec")
    return [chemin for chemin in resultat.stdout.split("\0") if chemin]


def dater(depot: Path, revision: str) -> str:
    """Empreinte courte et date de commit d'une revision, pour l'en-tete."""
    resultat = subprocess.run(
        ["git", "-C", str(depot), "show", "-s", "--format=%h %cI", revision],
        capture_output=True, text=True, encoding="utf-8", errors="replace", check=False,
    )
    if resultat.returncode != 0:
        raise OSError(resultat.stderr.strip() or f"revision {revision} absente")
    return resultat.stdout.strip()


def meilleures(mesure: Mapping[str, int], autre: Mapping[str, int] | None,
               borne: int) -> list[str]:
    """Les entrees les plus lourdes, d'apres le maximum des deux revisions."""
    cles = list(mesure)
    if autre is not None:
        cles += [cle for cle in autre if cle not in mesure]
    cles.sort(key=lambda cle: (-max(mesure.get(cle, 0),
                                    (autre or {}).get(cle, 0)), cle))
    return cles[:borne]


def imprimer(titre: str, lignes: list[tuple[int, int | None, str]]) -> None:
    """Imprime un tableau de poids ; avec une seconde valeur, l'ecart s'ajoute."""
    comparaison = any(deuxieme is not None for _, deuxieme, _ in lignes)
    print(titre + ("  [revision, contre, ecart]" if comparaison else ""))
    for premier, deuxieme, cle in lignes:
        if deuxieme is None:
            print(f"{premier:6d}  {cle}")
        else:
            print(f"{premier:6d} {deuxieme:7d} {deuxieme - premier:+7d}  {cle}")


def section(mesure: Mapping[str, int], autre: Mapping[str, int] | None,
            titre: str, borne: int) -> None:
    """Une liste triee des entrees les plus lourdes, imprimee."""
    lignes = [(mesure.get(cle, 0), autre.get(cle, 0) if autre is not None else None, cle)
              for cle in meilleures(mesure, autre, borne)]
    imprimer(titre, lignes)


def mesurer_poids(depot: Path, revision: str, contre: str | None, borne: int) -> None:
    mesure = Poids(lister(depot, revision))
    autre = Poids(lister(depot, contre)) if contre else None
    entetes = f"   revisions : {dater(depot, revision)}"
    if autre is not None:
        entetes += f" ; {dater(depot, contre)}"
    print(f"\n== poids des repertoires : {mesure.fichiers} fichiers"
          + (f", contre {autre.fichiers}" if autre is not None else ""))
    print(entetes)
    section(mesure.premier, autre.premier if autre is not None else None,
            "-- entrees de premier niveau, fichiers recursifs :", borne)
    section(mesure.directs, autre.directs if autre is not None else None,
            f"-- {borne} repertoires au plus grand nombre de fichiers directs :", borne)
    section(mesure.sous, autre.sous if autre is not None else None,
            f"-- {borne} repertoires au plus grand nombre de sous-repertoires directs :",
            borne)


# --- entree ----------------------------------------------------------------


def main(argv: list[str] | None = None) -> int:
    parseur = argparse.ArgumentParser(
        description="Mesurer l'equilibre de l'arbre d'un depot (film Gource)."
    )
    commandes = parseur.add_subparsers(dest="commande", required=True)
    trame = commandes.add_parser("trame", help="mesurer une image extraite du film")
    trame.add_argument("images", nargs="+", type=Path)
    trame.add_argument("--tuiles", type=Path, default=None,
                       help="repertoire ou ecrire les tuiles 1920x1080 a l'echelle 1")
    poids = commandes.add_parser("poids", help="peser les repertoires d'une revision")
    poids.add_argument("revision", nargs="?", default="HEAD")
    poids.add_argument("--contre", default=None, help="seconde revision a comparer")
    poids.add_argument("--top", type=int, default=25, help="taille des listes (defaut 25)")
    poids.add_argument("--depot", type=Path, default=Path("."), help="clone git a lire")
    arguments = parseur.parse_args(argv)
    try:
        if arguments.commande == "trame":
            reussies = [mesurer_trame(chemin, arguments.tuiles)
                        for chemin in arguments.images]
            return 0 if all(reussies) else 1
        mesurer_poids(arguments.depot, arguments.revision, arguments.contre, arguments.top)
    except OSError as err:
        print(f"mesure impossible : {err}", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
