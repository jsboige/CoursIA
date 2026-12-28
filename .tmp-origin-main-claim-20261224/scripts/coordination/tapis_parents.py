"""Tapis -- la table des parents : quelle fille avance quel parent (#29540, T2).

Le tirage compte la derniere PR effective d'une issue, ou celle d'une de ses
filles (mandat du 19/11) : ``service_effectif.attente`` porte la regle, ce
module lit la donnee. ``gh issue list`` ne rend pas ``parent`` -- la lecture est
GraphQL, paginee -- et son echec est rendu a l'appelant (``None``), qui
l'affiche : une table vide (aucune sous-issue) ne se confond pas avec une
lecture ratee.

Ce module n'importe pas le lecteur : ``tapis_simple`` vit sous plusieurs
identites (``__main__``, ``tapis_simple``, ``coordination.tapis_simple``), et
c'est l'identite que l'appelant tient qu'il faut interroger.

Usage (depuis ``tapis_simple``, qui passe son propre module) ::

    lister_parents(sys.modules[__name__])   # {fille: parent}, ou None
"""
from __future__ import annotations

import subprocess
from types import ModuleType

#: Le module lecteur, tel que l'appelant le tient (``DEPOT``, ``_graphql``).
Base = ModuleType

_Q_PARENTS = """query($o:String!,$r:String!,$a:String,$t:Int!){ repository(owner:$o,name:$r){
 issues(states:OPEN, first:$t, after:$a){
  pageInfo{ hasNextPage endCursor }
  nodes{ number parent{ number } } } } }"""


def lister_parents(base: Base, taille: int = 100, pages_max: int = 20) -> dict[int, int] | None:
    """La table fille -> parent des issues ouvertes, ou ``None`` si illisible.

    Une lecture GraphQL paginee de ``Issue.parent`` (le champ est verifie au
    schema). Le tirage ne remonte pas plus d'un niveau (mandat du 19/11) : la
    table dit qui est la fille de qui, pas la chaine entiere.
    """
    proprio, nom = base.DEPOT.split("/")
    table: dict[int, int] = {}
    curseur: str | None = None
    try:
        for _ in range(pages_max):
            d = base._graphql(_Q_PARENTS, {"o": proprio, "r": nom, "a": curseur, "t": taille})
            page = ((d.get("repository") or {}).get("issues")) or {}
            for nd in page.get("nodes") or []:
                parent = (nd.get("parent") or {}).get("number")
                if parent is not None:
                    table[int(nd["number"])] = int(parent)
            info = page.get("pageInfo") or {}
            if not info.get("hasNextPage"):
                return table
            curseur = info.get("endCursor")
    except (subprocess.SubprocessError, OSError, ValueError, KeyError, TypeError):
        return None
    return None  # pages_max atteint : lecture interrompue, traitee comme une panne
