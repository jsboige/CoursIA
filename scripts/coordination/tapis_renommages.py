#!/usr/bin/env python3
"""Le REGISTRE des renommages dans la preuve de perimetre.

Le diff d'une PR porte les noms de fichiers **au moment de la PR** ; le
perimetre declare (les clauses `paths:` des marqueurs) porte les noms **au
moment du marqueur**. Quand un carnet a ete renomme entre les deux -- ou dans
la meme PR -- les deux noms designent le meme fichier, et la comparaison
directe les declare etrangers : la livraison est alors notee « tranche », et
l'ISSUE RESTE DANS LA ROTATION pour toujours.

**Mesure du 30/12 (issue #34962, verifiee firsthand)** : le carnet
`MyIA.AI.Notebooks/GameTheory/GameTheory-11g-Microstructure-Ordres-Informes-Python.ipynb`
-- nom precedent : `GameTheory-24-Microstructure-Ordres-Informes-Python.ipynb`,
nom cite dans le marqueur de l'ancien temps --
a ete renomme le 26/12
(registre `docs/reference/rename-ledger.d/2026-12-26-fix-34962-rename-11g.tsv`,
ligne portee par cette lane). Le diff de la PR #35010 porte le nom **nouveau** ;
le marqueur `[DELIVERED]` du 26/12 porte le nom **ancien**. La preuve rendue
etait donc fausse (« manque GameTheory-24-Microstructure-... ») alors que le
carnet est sur `main` et que le grain revenait a chaque cycle du tapis.

Ce module applique le registre **PARTI** : un nom se resout vers son nom
courant, transitivement (A -> B -> C). Les deux cotes de la comparaison sont
resolus, dans les DEUX sens : le diff peut porter l'ancien nom comme le
nouveau.

Il ne leve aucune garde : un registre absent ou illisible rend un dict VIDE,
et la comparaison directe reste alors la seule verite (fail-CLOSED intact).

Le lecteur est celui partage par l'organe de claims
(`scripts/notebook_tools/nommage/rename_ledger_io.py`, #30717) : le registre
gele puis le repertoire `rename-ledger.d/`, un fichier par deplacement.
"""
from __future__ import annotations

import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "notebook_tools"))
import check_lane_claim  # noqa: E402
from nommage import rename_ledger_io  # noqa: E402

#: Le cache par racine : le registre est lu une fois par commande.
_CACHE: dict[str, dict[str, str]] = {}


def racine() -> str:
    """La racine du depot : le module vit dans `scripts/coordination/`."""
    return str(Path(__file__).resolve().parents[2])


def charger(root: str | None = None) -> dict[str, str]:
    """La table `ancien -> nouveau` du registre, mise en cache par racine.

    Lecture best-effort : registre absent ou illisible -> dict VIDE (aucune
    resolution, donc le fail-CLOSED de la preuve reste).
    """
    racine_ = str(Path(root).resolve()) if root else racine()
    cache = _CACHE.get(racine_)
    if cache is not None:
        return cache
    mapping: dict[str, str] = {}
    try:
        for row in rename_ledger_io.iter_rows(racine_):
            if row.ancien and row.nouveau and row.ancien != row.nouveau:
                mapping[row.ancien] = row.nouveau
    except (OSError, ValueError):
        mapping = {}
    _CACHE[racine_] = mapping
    return mapping


def resoudre(nom: str, root: str | None = None) -> str:
    """Le nom **courant** d'un chemin : son nom, resolu du registre.

    La resolution est **transitive** (A -> B -> C donne C) et **bornee** :
    une boucle du registre (A -> B -> A) ne fait pas boucler, elle rend le
    nom d'arrivee de la premiere repetition.
    """
    if not nom:
        return nom
    table = charger(root)
    courant = nom
    vus: set[str] = set()
    while courant in table and courant not in vus:
        vus.add(courant)
        suivant = table[courant]
        if suivant == courant:
            break
        courant = suivant
    return courant


def versions(nom: str, root: str | None = None) -> set[str]:
    """Le nom et ses formes voisines : `{nom, resoudre(nom)}`.

    Les deux cotes d'une comparaison (le diff d'une PR, le perimetre
    declare) sont compares sur ce couple : un renommage **dans un sens ou
    dans l'autre** designe le meme fichier.
    """
    if not nom:
        return set()
    resolu = resoudre(nom, root)
    return {nom} if resolu == nom else {nom, resolu}


def etendre(noms: list[str], root: str | None = None) -> list[str]:
    """Les noms, plus leurs formes resolues par le registre (sans doublon)."""
    out: list[str] = []
    for n in noms:
        for v in versions(n, root):
            if v not in out:
                out.append(v)
    return out


def equiv(a: str, b: str, root: str | None = None) -> bool:
    """Deux noms designent-ils le meme fichier, registre compris ?"""
    return a == b or resoudre(a, root) == resoudre(b, root)


def touche(fichiers: list[str], entree: str, root: str | None = None) -> bool:
    """Un des fichiers touche-t-il cette entree de perimetre ?

    Les deux cotes sont resolus : le nom declare peut avoir ete renomme
    depuis le diff, et reciproquement (#34962). Un glob reste un glob : il
    touche par motif, jamais par nom courant.
    """
    for f in fichiers:
        if check_lane_claim._full_path_matches(f, entree):
            return True
    for c in versions(entree, root):
        for f in fichiers:
            if check_lane_claim._full_path_matches(f, c):
                return True
    return False
