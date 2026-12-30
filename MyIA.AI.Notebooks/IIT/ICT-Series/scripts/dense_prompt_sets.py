"""Jeu de prompts externe pour la capture dense (ICT-25, #35130).

Ce que ce module fait
---------------------
La capture dense (`scripts/extract_dense_traces.py`) imposait jusqu'ici le
jeu de prompts de reference `extract_sae_traces.PROMPT_SETS` (20 prompts, cinq
familles de code et de prose). Une lecture d'etat sur un corpus propre
(historiques de jeu, par exemple) exigeait de copier le jeu de prompts dans
le script -- ce que la convention du banc interdit explicitement.

Ce module est le **coeur sans torch** de cette capacite : il charge un jeu
de prompts externe et le decrit. Il est separe de l'extracteur pour que le
test de contrat soit **CPU, sans torch** (meme exigence que
`scripts/ict25a_probe_battery.py`).

Deux garanties
--------------
1. **Le contrat de forme est verifie** : objet JSON non vide, chaque valeur
   est une liste non vide de chaines non vides. Toute violation est refusee
   par une `ValueError` qui nomme le set fautif -- jamais de jeu de prompts
   accepte a moitie.
2. **La provenance ne fuit pas de chemin local** : la description rendue
   (`decrire_source`) porte un chemin **relatif au depot** quand le fichier
   y est, sinon le seul nom du fichier, accompagne de l'empreinte SHA-256 du
   fichier. Un chemin absolu de poste (`D:\\...`) n'a rien a faire dans une
   trace publiee.
"""
from __future__ import annotations

import hashlib
import json
from collections.abc import Mapping, Sequence
from pathlib import Path

#: Racine du depot (le module vit dans `<depôt>/MyIA.AI.Notebooks/IIT/
#: ICT-Series/scripts/`).
RACINE_DEPOT = Path(__file__).resolve().parents[4]


def empreinte_fichier(chemin: Path) -> str:
    """SHA-256 du contenu du fichier (32 premiers caracteres hex)."""
    return hashlib.sha256(chemin.read_bytes()).hexdigest()[:32]


def decrire_source(chemin: Path) -> str:
    """Decrit l'origine d'un jeu de prompts **sans chemin de poste**.

    Format : `<chemin relatif au dépôt | nom du fichier> sha256:<empreinte>`.
    Le chemin relatif est relatif a la racine du depot quand le fichier y est ;
    sinon seul le nom du fichier est cite (le fichier est alors hors depot).
    """
    chemin = Path(chemin)
    try:
        relatif = chemin.resolve().relative_to(RACINE_DEPOT.resolve())
        nom = str(relatif).replace("\\", "/")
    except ValueError:
        nom = chemin.name
    return f"{nom} sha256:{empreinte_fichier(chemin)}"


def load_prompt_sets(chemin: Path) -> dict[str, list[str]]:
    """Charge un jeu de prompts externe.

    Contrat : JSON **objet non vide** ; chaque valeur est une **liste non
    vide** de **chaines non vides** ; le nom du set devient le prefixe des
    cles de trace (`<set>__<i>__tokens` / `__resid`), donc il doit etre
    distinct des noms reserves (le prefixe `__` est refuse).

    Leve `ValueError` (message en francais, nommage le set fautif) sur toute
    violation : un jeu de prompts a moitie accepte produirait une trace dont
    on ne sait pas ce qu'elle mesure.
    """
    chemin = Path(chemin)
    try:
        charge = json.loads(chemin.read_text(encoding="utf-8"))
    except OSError as exc:
        raise ValueError(f"jeu de prompts illisible ({chemin.name}) : {exc}") from exc
    except json.JSONDecodeError as exc:
        raise ValueError(f"jeu de prompts illisible ({chemin.name}) : {exc}") from exc

    if not isinstance(charge, dict) or not charge:
        raise ValueError(
            f"{chemin.name} : objet JSON non vide attendu "
            "de la forme {nom_de_set: [prompt, ...]}.")

    sets: dict[str, list[str]] = {}
    for nom, prompts in charge.items():
        if not isinstance(nom, str) or not nom.strip():
            raise ValueError(f"{chemin.name} : nom de set vide ou non textuel.")
        if nom.startswith("__"):
            raise ValueError(
                f"{chemin.name} : nom de set '{nom}' reserve "
                "(prefixe '__' reserve aux metadonnees de trace).")
        if (not isinstance(prompts, Sequence) or isinstance(prompts, str)
                or not prompts
                or not all(isinstance(p, str) and p.strip() for p in prompts)):
            raise ValueError(
                f"{chemin.name} : set '{nom}' -- liste non vide de chaines "
                "non vides attendue.")
        sets[nom] = list(prompts)
    return sets
