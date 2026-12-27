#!/usr/bin/env python3
"""Lecture du log glissant de la garde de variance des runners (#15574).

La lecture se distingue en TROIS etats, et les deux derniers ne se
confondent jamais :

* **LECTURE REUSSIE** : le log est ecrit sur disque, sortie 0 ;
* **LOG ABSENT** (HTTP 404) : premier passage, log vide, sortie 0 ;
* **LECTURE IMPOSSIBLE** (jeton, reseau, 5xx, ...) : sortie 1, message
  bruyant, **aucun** log ecrit.

Le defaut corrige ici : l'etape du workflow faisait
`gh api ... 2>/dev/null | base64 -d > log.json` dans un `if`. Le statut
de retour d'un pipeline est celui de sa **derniere** commande, et
`base64` reussit sur une entree vide : l'echec de `gh` (jeton expire,
reseau coupe, 500) etait donc transforme en « log vide (premier
passage) ». La garde mesurait alors une fenetre VIDE : le critere
« 2 fois sur 24 h » ne voyait plus qu'une occurrence et le runner lent
n'etait jamais signale -- une panne du lecteur se lisait comme une
absence de donnees.

Un log corrompu (JSON illisible) reste **tolere** : l'organe
(`runner_variance_decision.parse_log_document`) le rend vide et repart
de zero, c'est une decision ecrite. Ici il est seulement **signale**
dans la sortie du run, pour qu'une corruption ne passe pas inaperue.
"""

from __future__ import annotations

import argparse
import base64
import json
import re
import subprocess
import sys
from pathlib import Path

HTTP_RE = re.compile(r"HTTP (\d{3})")

# Etats rendus par lire_log().
ETAT_LU = "lu"
ETAT_ABSENT = "absent"
ETAT_IMPOSSIBLE = "impossible"

EXIT_OK = 0
EXIT_LECTURE_IMPOSSIBLE = 1


def classer_echec(stderr: str) -> str:
    """Distingue l'absence du log (404) de tout autre echec de lecture."""
    trouve = HTTP_RE.search(stderr or "")
    if trouve and trouve.group(1) == "404":
        return ETAT_ABSENT
    return ETAT_IMPOSSIBLE


def lire_log(repo: str, path: str, ref: str) -> tuple[str, str]:
    """Rend (etat, contenu) pour le fichier `path` de la branche `ref`.

    etat vaut `lu`, `absent` ou `impossible`. Le contenu est vide pour
    les deux derniers.
    """
    url = f"repos/{repo}/contents/{path}?ref={ref}"
    proc = subprocess.run(
        ["gh", "api", url],
        capture_output=True, text=True, encoding="utf-8", errors="replace",
    )
    if proc.returncode != 0:
        return (classer_echec(proc.stderr), "")
    try:
        payload = json.loads(proc.stdout)
    except json.JSONDecodeError:
        # La reponse de l'API n'est pas du JSON : le LECTEUR est en
        # panne, pas le log.
        return (ETAT_IMPOSSIBLE, "")
    if not isinstance(payload, dict):
        return (ETAT_IMPOSSIBLE, "")
    contenu = payload.get("content")
    if not isinstance(contenu, str):
        return (ETAT_IMPOSSIBLE, "")
    try:
        brut = base64.b64decode(contenu, validate=False)
    except (ValueError, TypeError):
        return (ETAT_IMPOSSIBLE, "")
    return (ETAT_LU, brut.decode("utf-8", errors="replace"))


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--repo", required=True,
                        help="depot, au format proprietaire/nom")
    parser.add_argument("--path", required=True,
                        help="chemin du log dans la branche de donnees")
    parser.add_argument("--ref", required=True,
                        help="branche de donnees qui porte le log")
    parser.add_argument("--out", required=True, type=Path,
                        help="fichier local ou ecrire le log lu")
    args = parser.parse_args(argv)

    etat, contenu = lire_log(args.repo, args.path, args.ref)

    if etat == ETAT_IMPOSSIBLE:
        # AUCUN log n'est ecrit : une mesure sur un log vide ferait
        # CROUIR la garde en silence.
        print("::error::lecture du log glissant IMPOSSIBLE sur "
              f"{args.ref} -- le passage est abandonne plutot que de mesurer "
              "sur un log vide", file=sys.stderr)
        return EXIT_LECTURE_IMPOSSIBLE

    if etat == ETAT_ABSENT:
        args.out.write_text("", encoding="utf-8")
        print(f"pas de log sur {args.ref} -- log vide (premier passage)")
        return EXIT_OK

    args.out.write_text(contenu, encoding="utf-8")
    print(f"log lu sur {args.ref} : {len(contenu.encode('utf-8'))} octets")
    try:
        json.loads(contenu)
    except json.JSONDecodeError:
        print(f"::warning::log lu sur {args.ref} mais ILLISIBLE (JSON invalide) "
              "-- l'organe le rendra vide", file=sys.stderr)
    return EXIT_OK


if __name__ == "__main__":
    sys.exit(main())
