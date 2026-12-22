"""Lecture des cles d'API, commune aux generateurs de cache de ce dossier.

Ordre de recherche, cle par cle :

1. la variable d'environnement (`OPENROUTER_API_KEY`, `VLLM_API_KEY_MEDIUM`) ;
2. le fichier `.secrets/<fichier>` de l'arbre qui contient ce script ;
3. le meme fichier dans l'arbre principal, retrouve par git. Le script peut
   tourner depuis un worktree, et les fichiers gitignored ne vivent que dans
   l'arbre principal.

Aucune valeur de cle n'est affichee.
"""

from __future__ import annotations

import os
import subprocess
from pathlib import Path

ICI = Path(__file__).resolve().parent
# .../<racine>/MyIA.AI.Notebooks/GenAI/Security/Oversight
ARBRE_COURANT = ICI.parents[3]


def arbre_principal() -> Path | None:
    """Racine de l'arbre principal, ou None si git ne la donne pas."""
    try:
        sortie = subprocess.run(
            ["git", "-C", str(ICI), "rev-parse", "--path-format=absolute", "--git-common-dir"],
            capture_output=True, text=True, encoding="utf-8", timeout=30, check=True,
        ).stdout.strip()
    except (OSError, subprocess.SubprocessError):
        return None
    commun = Path(sortie)
    return commun.parent if commun.name == ".git" else None


def _lit(chemin: Path, variable: str | None) -> str:
    """Valeur lue dans `chemin` ; chaine vide si absente.

    Avec `variable`, le fichier est au format KEY=VALUE (la derniere ligne
    gagne). Sans, la cle est la premiere ligne du fichier.
    """
    if not chemin.is_file():
        return ""
    lignes = chemin.read_text(encoding="utf-8").strip().splitlines()
    if variable is None:
        return lignes[0].strip() if lignes else ""
    valeurs = [ligne.split("=", 1)[1].strip() for ligne in lignes
               if ligne.startswith(f"{variable}=")]
    return valeurs[-1] if valeurs else ""


def charge_cles(sources: tuple[tuple[str, str, str, str | None], ...]) -> dict[str, str]:
    """Cles par cible. `sources` : (cible, variable d'environnement, fichier de
    `.secrets/`, nom de la ligne KEY=VALUE ou None pour un fichier monoligne).
    Une cle introuvable est absente du dictionnaire rendu.
    """
    arbres = [ARBRE_COURANT]
    principal = arbre_principal()
    if principal is not None and principal != ARBRE_COURANT:
        arbres.append(principal)

    cles: dict[str, str] = {}
    for cible, environnement, fichier, variable in sources:
        valeur = os.environ.get(environnement, "").strip()
        for arbre in arbres:
            if valeur:
                break
            valeur = _lit(arbre / ".secrets" / fichier, variable)
        if valeur:
            cles[cible] = valeur
    return cles
