"""Parents et ancetres des issues pour le tapis rapide (#22983, T1 de #26364).

Fonctions pures, sans lecture reseau : la declaration du parent
(`Part of #N` du body, formes de titre), le predicat de conteneur propre
et la remonte des ancetres. Extraites de `tapis_rapide.py` pour tenir son
plafond de 480 lignes ; `tapis_rapide` les re-exporte sous leurs adresses
historiques (`parent_de`, `_conteneur_de`, `_ancetres`, ...).
"""
from __future__ import annotations

import re

from coordination import tapis_nature

PROFONDEUR_FAMILLE = 5

_PART_OF_RE = re.compile(r"\bpart\s+of\s*:?\s*#(\d+)\b", re.IGNORECASE)
_TITRE_EPIC_RE = re.compile(r"^\s*\[\s*epic\b[^\]]{0,40}?#(\d+)", re.IGNORECASE)
_TITRE_CROCHET_RE = re.compile(r"^\s*\[#(\d+)\b")
_TITRE_KIND_RE = re.compile(r"^\s*[\w.\- ]+?\s*\([^)]*?,\s*#(\d+)[^)]*\)\s*:")


def parent_de(it: dict) -> int | None:
    """`Part of #N` du body, sinon un titre `[EPIC #N]`, `[Epic ... #N]`, `[#N`
    ou `type(zone,#N):` -- les formes que lit deja l'ancienne voie."""
    titre = it.get("title") or ""
    for m in (_PART_OF_RE.search(it.get("body") or ""), _TITRE_EPIC_RE.match(titre),
              _TITRE_CROCHET_RE.match(titre), _TITRE_KIND_RE.match(titre)):
        if m and int(m.group(1)) != it.get("number"):
            return int(m.group(1))
    return None


def _conteneur_de(titre: str, labels: list[str]) -> bool:
    """Label EPIC/umbrella, ou titre `[EPIC...` qui ne nomme pas de parent
    (un `[EPIC #N] Phase 2` est une tranche).

    La regle est **canonique** dans `tapis_nature` (module sans dependance de
    coordination, donc sans cycle) : cette voie y delègue au lieu de la
    recopier -- une regle dupliquee derive, et Hermes l'a mesure sur le
    pool reel (83 conteneurs a la voie legere, 80 a la voie lourde)."""
    return tapis_nature.est_conteneur_declare(titre, labels)


def _conteneur_propre(it: dict) -> bool:
    """Le conteneur, d'apres le titre et les labels de l'issue."""
    return _conteneur_de(it.get("title") or "", list(it.get("labels") or []))


def _ancetres(n: int, parents: dict[int, int | None]) -> tuple[list[int], int]:
    """Les parents en remontant (5 niveaux au plus) et la racine de famille.
    Une boucle rend la plus petite issue du cycle, la meme pour tous."""
    chaine, vus, cur = [], {n}, parents.get(n)
    while cur is not None and len(chaine) < PROFONDEUR_FAMILLE:
        if cur in vus:
            return chaine, min([n, *chaine])
        chaine.append(cur)
        vus.add(cur)
        cur = parents.get(cur)
    return chaine, (chaine[-1] if chaine else n)
