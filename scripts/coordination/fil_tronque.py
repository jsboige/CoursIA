#!/usr/bin/env python3
"""La TRONCATURE d'un corps de commentaire : la fenetre est complete en
NOMBRE, pas en CONTENU (#30742).

La lecture GROUPEE coupe les corps de commentaires a
`TRONCATURE_COMMENTAIRE` caracteres -- l'economie du tirage. Une issue dont le
fil tient en moins de douze commentaires a donc TOUS ses commentaires lus, et
l'un d'eux peut etre coupe : le marqueur de cloture (`[CLOSURE PREFLIGHT]`, son
verdict) disparait du corps lu, et l'issue livree redevient « servable ».

Le module tient la marque de la troncature, et sa lecture :

- `commentaire()` : le commentaire groupe, marque s'il est coupe ;
- `tronque()` : la fenetre a-t-elle coupe un corps ? ;
- `note()` : ce que la fenetre dit d'elle-meme.

Il ne depend de rien : c'est un format, pas une decision.
"""
from __future__ import annotations

#: La lecture groupee coupe les corps a cette longueur.
TRONCATURE_COMMENTAIRE = 600


def commentaire(c: dict) -> dict:
    """Un commentaire de la lecture groupee, marque s'il a ete coupe."""
    corps = c.get("body") or ""
    return {"created_at": c.get("createdAt") or "",
            "author": (c.get("author") or {}).get("login") or "",
            "body": corps[:TRONCATURE_COMMENTAIRE],
            "tronque": len(corps) > TRONCATURE_COMMENTAIRE}


def tronque(comments) -> bool:
    """Un des commentaires a-t-il ete coupe par la lecture groupee ?"""
    return any(isinstance(c, dict) and c.get("tronque")
               for c in comments or [])


def note(it: dict, lus: int) -> str:
    """Ce que la fenetre dit d'elle-meme : complete, ou coupee."""
    if tronque((it or {}).get("comments")):
        return (f"fenetre = {lus} commentaire(s), un corps coupe par la lecture "
                "groupee : le fil complet a ete relu (le marqueur de cloture "
                "pouvait disparaitre du corps lu)")
    return f"fenetre = fil complet ({lus} commentaire(s))"
