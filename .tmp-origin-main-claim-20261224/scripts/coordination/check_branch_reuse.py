#!/usr/bin/env python3
"""Garde : refuser de réutiliser un nom de branche déjà porté par une PR fusionnée (#31955).

Une PR fusionnée ne supprime pas sa branche : le distant la garde. Quand la
fusion est un squash, la tête de la branche reste hors de l'historique de la
branche par défaut. Une lane qui reprend ce nom pour un grain neuf rejoue
alors le diff déjà fusionné, ou échoue en non-fast-forward.

Pour un nom de branche proposé, le garde répond :

- le nom n'existe pas sur le distant : silence, code 0 ;
- le nom existe, sans PR fusionnée hors de la branche par défaut (cas normal
  d'une branche de travail portée par une PR ouverte) : code 0 ;
- le nom existe et une PR fusionnée le porte avec une tête qui n'est pas un
  ancêtre de ``origin/main`` : refus, code 2, PR et tête citées, parade
  nommée (un nom neuf).

Le refus l'emporte sur la présence d'une PR ouverte : une branche qui porte
déjà une PR fusionnée dont la tête est hors de ``origin/main`` rejouerait son
diff même rouverte par une PR neuve.

L'organe MESURE ; il ne supprime aucune branche, ne pousse rien, ne commente pas.

Entrées :

- existence et tête : ``git ls-remote --heads origin <nom>`` ;
- PRs de la branche : API REST GitHub (PAT dans ``GITHUB_TOKEN``),
  ``/repos/jsboige/CoursIA/pulls?state=all&head=jsboige:<nom>`` ;
- ancestralité : ``git merge-base --is-ancestor <tête> origin/main``.

Usage ::

    python scripts/coordination/check_branch_reuse.py feature/30949-franken-qualification
    python scripts/coordination/check_branch_reuse.py --json <nom>

Sorties : 0 silence ou passage ; 2 refus ; 1 lecture incomplète (aucun
verdict) ; 3 usage.
"""
from __future__ import annotations

import argparse
import json
import os
import subprocess
import sys
import urllib.error
import urllib.parse
import urllib.request
from pathlib import Path
from typing import Callable

from claims_sans_avancee import (
    DEPOT,
    RACINE,
    EstAncetre,
    LectureIncomplete,
    Run,
    _exec,
    run_defaut,
)

API_GITHUB = "https://api.github.com"
BRANCHE_DEFAUT = "origin/main"

CODE_PASSAGE = 0
CODE_LECTURE_INCOMPLETE = 1
CODE_REFUS = 2
CODE_USAGE = 3

#: Pages REST lues au plus : une branche ne porte qu'une poignée de PRs ;
#: au-delà, la lecture s'arrête et le dit plutôt que de boucler.
PAGES_MAX = 10
PAR_PAGE = 100

PARADE_DEFAUT = "choisir un nom neuf pour le grain"


class _Parseur(argparse.ArgumentParser):
    """Usage en code 3 : le code 2 appartient au refus."""

    def error(self, message: str) -> None:  # type: ignore[override]
        self.print_usage(sys.stderr)
        self.exit(CODE_USAGE, f"{self.prog} : erreur : {message}\n")


# --- lecture des deux entrées -------------------------------------------------

def lire_tete_distante(nom: str, racine: Path = RACINE,
                       run: Run = run_defaut) -> str | None:
    """La tête de ``refs/heads/<nom>`` sur le distant, ou None si absente.

    ``ls-remote`` prend un motif qui peut correspondre à un suffixe : la ref
    rendue est comparée exactement, sinon ``foo`` prendrait ``autre/foo``.
    """
    sortie = run(["git", "-C", str(racine), "ls-remote", "--heads",
                  "origin", nom], 120)
    attendue = f"refs/heads/{nom}"
    for ligne in sortie.splitlines():
        morceaux = ligne.split()
        if len(morceaux) >= 2 and morceaux[1] == attendue:
            return morceaux[0]
    return None


def _url_prs(depot: str, nom: str, page: int) -> str:
    proprietaire = depot.split("/", 1)[0]
    head = urllib.parse.quote(f"{proprietaire}:{nom}", safe=":/")
    return (f"{API_GITHUB}/repos/{depot}/pulls?state=all&per_page={PAR_PAGE}"
            f"&head={head}&page={page}")


def lire_prs_branche(nom: str, jeton: str | None = None, depot: str = DEPOT,
                     ouvrir=None) -> list[dict]:
    """Les PRs (tous états) dont la tête est ``<propriétaire>:<nom>``.

    L'API REST est lue avec le PAT de ``GITHUB_TOKEN`` ; sans jeton la lecture
    est incomplète (fail-CLOSED), jamais une liste vide présentée comme propre.
    Le jeton n'apparaît dans aucun message.
    """
    if jeton is None:
        jeton = os.environ.get("GITHUB_TOKEN")
    if not jeton:
        raise LectureIncomplete(
            "jeton GITHUB_TOKEN absent : PRs de la branche illisibles")
    ouvrir = ouvrir or urllib.request.urlopen
    entetes = {
        "Authorization": f"Bearer {jeton}",
        "Accept": "application/vnd.github+json",
        "User-Agent": "coursia-check-branch-reuse",
        "X-GitHub-Api-Version": "2022-11-28",
    }
    prs: list[dict] = []
    for page in range(1, PAGES_MAX + 1):
        requete = urllib.request.Request(_url_prs(depot, nom, page),
                                         headers=entetes)
        try:
            with ouvrir(requete, timeout=30) as reponse:
                brut = json.loads(reponse.read().decode("utf-8"))
        except (urllib.error.HTTPError, urllib.error.URLError, OSError,
                ValueError) as exc:
            raise LectureIncomplete(
                f"PRs de la branche {nom} illisibles : {exc}") from exc
        if not isinstance(brut, list):
            raise LectureIncomplete(
                f"PRs de la branche {nom} : réponse de forme inattendue")
        prs.extend(pr for pr in brut
                   if isinstance(pr, dict)
                   and (pr.get("head") or {}).get("ref") in (None, nom))
        if len(brut) < PAR_PAGE:
            return prs
    raise LectureIncomplete(
        f"PRs de la branche {nom} : plus de {PAGES_MAX} pages, lecture arrêtée")


def est_ancetre(sha: str, racine: Path = RACINE,
                branche_defaut: str = BRANCHE_DEFAUT) -> bool:
    """``git merge-base --is-ancestor`` : 0 ancêtre, 1 non, autre = inconnu."""
    proc = _exec(["git", "-C", str(racine), "merge-base", "--is-ancestor",
                  sha, branche_defaut], 120)
    if proc.returncode == 0:
        return True
    if proc.returncode == 1:
        return False
    detail = (proc.stderr or proc.stdout or "").strip()[:200]
    raise LectureIncomplete(
        f"ancestralité de {sha} inconnaissable (rc={proc.returncode}) : {detail}")


# --- analyse (pure) -----------------------------------------------------------

def _plus_recemment_fusionnee(fusionnees: list[dict]) -> dict:
    return max(fusionnees, key=lambda pr: str(pr.get("merged_at") or ""))


def analyser(nom: str, tete: str | None, prs: list[dict],
             ancetre: EstAncetre) -> dict:
    """Le verdict pur, à partir des entrées déjà lues.

    ``ancetre(sha)`` dit si une tête est un ancêtre de la branche par défaut ;
    il n'est appelé que lorsqu'une PR fusionnée porte la branche.
    """
    verdict = {
        "branche": nom,
        "tete": tete,
        "verdict": "absente",
        "refus": False,
        "prs_ouvertes": [],
        "pr_fusionnee": None,
        "raison": "la branche n'existe pas sur le distant",
    }
    if tete is None:
        return verdict
    verdict["prs_ouvertes"] = sorted(
        int(pr.get("number") or 0) for pr in prs if pr.get("state") == "open")
    fusionnees = [pr for pr in prs if pr.get("merged_at")]
    if not fusionnees:
        verdict.update(
            verdict="libre",
            raison="aucune PR fusionnée ne porte la branche")
        return verdict
    ref = _plus_recemment_fusionnee(fusionnees)
    verdict["pr_fusionnee"] = {
        "numero": int(ref.get("number") or 0),
        "fusionnee_le": ref.get("merged_at"),
        "titre": ref.get("title") or "",
        "tete_pr": (ref.get("head") or {}).get("sha"),
    }
    if ancetre(tete):
        verdict.update(
            verdict="libre",
            raison=(f"tête ancêtre de {BRANCHE_DEFAUT} : "
                    "le travail fusionné y est déjà"))
        return verdict
    numero = verdict["pr_fusionnee"]["numero"]
    verdict.update(
        verdict="refusee",
        refus=True,
        raison=(f"branche portée par la PR fusionnée #{numero} dont la tête "
                f"n'est pas un ancêtre de {BRANCHE_DEFAUT}"),
        parade=PARADE_DEFAUT)
    return verdict


def texte_verdict(verdict: dict) -> str:
    """Le message texte d'un verdict ; vide pour un passage ou une absence."""
    if not verdict["refus"]:
        return ""
    pr = verdict.get("pr_fusionnee") or {}
    lignes = [
        f"REFUS : la branche {verdict['branche']} existe sur le distant "
        "et ne doit pas être réutilisée.",
        f"  tête : {verdict['tete']} (pas un ancêtre de {BRANCHE_DEFAUT})",
        f"  PR fusionnée : #{pr.get('numero')} "
        f"(fusionnée le {pr.get('fusionnee_le')})",
    ]
    if pr.get("titre"):
        lignes.append(f"  titre : {pr['titre']}")
    if verdict.get("prs_ouvertes"):
        lignes.append(
            "  PR ouverte(s) sur la même branche : "
            + ", ".join(f"#{n}" for n in verdict["prs_ouvertes"]))
    lignes.append("  réutiliser ce nom rejouerait le diff déjà fusionné "
                  "(ou un non-fast-forward).")
    lignes.append(f"  parade : {verdict.get('parade') or PARADE_DEFAUT}.")
    return "\n".join(lignes)


# --- exécution ----------------------------------------------------------------

def verifier(nom: str, racine: Path = RACINE,
             lire_tete: Callable[[str], str | None] | None = None,
             lire_prs: Callable[[str], list[dict]] | None = None,
             ancetre: EstAncetre | None = None) -> tuple[int, dict]:
    """Lit les entrées (injectables) et rend ``(code, verdict)``."""
    lire_tete = lire_tete or (lambda n: lire_tete_distante(n, racine))
    lire_prs = lire_prs or lire_prs_branche
    ancetre = ancetre or (lambda sha: est_ancetre(sha, racine))
    tete = lire_tete(nom)
    if tete is None:
        verdict = analyser(nom, None, [], ancetre)
    else:
        verdict = analyser(nom, tete, lire_prs(nom), ancetre)
    code = CODE_REFUS if verdict["refus"] else CODE_PASSAGE
    verdict["code"] = code
    return code, verdict


def main(argv: list[str] | None = None) -> int:
    p = _Parseur(
        prog="check_branch_reuse.py",
        description=("Refuser un nom de branche déjà porté par une PR "
                     "fusionnée dont la tête n'est pas un ancêtre de la "
                     "branche par défaut."))
    p.add_argument("nom", help="nom de branche proposé, tel qu'il sera poussé")
    p.add_argument("--racine", default=str(RACINE))
    p.add_argument("--json", action="store_true", dest="en_json",
                   help="rendre le verdict en JSON (y compris pour un passage)")
    args = p.parse_args(argv)
    nom = (args.nom or "").strip()
    if (not nom or nom.startswith("refs/") or nom.startswith("origin/")
            or " " in nom):
        print("erreur : nom de branche attendu sans préfixe de ref "
              "(ex. feature/1234-sujet)", file=sys.stderr)
        return CODE_USAGE
    try:
        code, verdict = verifier(nom, Path(args.racine))
    except (LectureIncomplete, RuntimeError, OSError,
            subprocess.SubprocessError) as exc:
        print(f"lecture incomplète, aucun verdict : {exc}", file=sys.stderr)
        return CODE_LECTURE_INCOMPLETE
    if args.en_json:
        print(json.dumps(verdict, ensure_ascii=False, indent=1))
    else:
        texte = texte_verdict(verdict)
        if texte:
            print(texte)
    return code


if __name__ == "__main__":
    sys.exit(main())
