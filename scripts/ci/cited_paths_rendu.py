"""Rendu du verdict de l'organe des chemins cites.

Le verdict doit se lire dans le journal d'une CI : le compte, les familles
d'exclusion, et **la liste des jetons casses** avec leur position --
`source:ligne [surface] cible`. C'est ce rendu que l'etape de workflow
reprend tel quel pour ses annotations `::error::` (#31710).

Ce module est **separe** du scanner (`check_cited_paths.py`) pour une
raison de taille, pas de conception (#26364 : plafond des 800 lignes des
scripts neufs) : le rendu ne decide de rien, il ne fait que decrire le
verdict qu'il recoit -- les types du scanner ne sont donc pas importes, et
le module n'a **aucune dependance**.
"""
from __future__ import annotations

from typing import Any


def formater(resultat: Any, nouveaux: list[Any], attendus: int | None) -> str:
    """Verdict en texte : compte, exclusions, et jetons casses nommes."""
    lignes = [
        f"jetons cites : {resultat.occurrences} occurrences dans "
        f"{resultat.fichiers} fichiers",
    ]
    if resultat.preselection:
        p = resultat.preselection
        lignes.append(f"preselection : {p['noms']} noms retires cherches en une lecture, "
                      f"dont {p['sans_suffixe']} sans extension par git grep ; "
                      f"{p['hors_alphabet']} hors alphabet, non cherches")
    if resultat.excuses:
        detail = ", ".join(f"{nom}={n}" for nom, n in sorted(resultat.excuses.items()))
        lignes.append(f"exclus par famille : {detail}")
    lignes.append(f"jetons non resolus : {len(resultat.non_resolus)}"
                  f" (nouveaux hors baseline : {len(nouveaux)})")
    par_surface = resultat.par_surface()
    if par_surface:
        lignes.append("par surface : " +
                      ", ".join(f"{k}={v}" for k, v in sorted(par_surface.items())))
    for jeton in nouveaux[:50]:
        lignes.append(f"  {jeton.source}:{jeton.line} [{jeton.surface}] {jeton.target}")
    if len(nouveaux) > 50:
        lignes.append(f"  ... et {len(nouveaux) - 50} autres")
    if attendus is not None:
        lignes.append(f"controle positif --expect-broken {attendus} : "
                      f"{'conforme' if len(resultat.non_resolus) == attendus else 'NON conforme'}")
    return "\n".join(lignes)
