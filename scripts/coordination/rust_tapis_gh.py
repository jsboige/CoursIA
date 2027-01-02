#!/usr/bin/env python3
"""Le TRANSPORT GitHub du grand tapis des portages Rust (#32251).

Ce module porte ce qui **parle a GitHub** : les appels `gh`, les lectures
REST paginees, la recherche des issues du chemin, les commentaires d'une
issue, les PRs ouvertes et l'etat des PRs citees par les marqueurs. Il est
impur par nature (reseau, sous-processus) : rien ici ne decide, rien ici ne
rend.

Il existe pour une raison de **plafond de taille** : l'organe
`scripts/coordination/rust_tapis.py` est epingle (cliquet de taille des
scripts, #26364) et ne peut pas grossir. La scission de la tranche T7
avait deja pose le module pur `rust_tapis_analyse.py` ; celle-ci deplace le
transport, qui est la deuxieme moitie impure de l'organe.

Les deux modules **purs** et **impurs** du tapis sont donc :

- `rust_tapis_analyse.py` -- pur : pool, claims, etat de page, signaux,
  tableaux markdown, synthese ;
- `rust_tapis_gh.py` -- impur : tout ce qui parle a GitHub ;
- `rust_tapis.py` -- l'organe : git, cache, orchestration, publication.

Run: aucun (module importe).
"""
from __future__ import annotations

import json
import os
import subprocess
import sys
from pathlib import Path

COORDINATION_DIR = Path(__file__).resolve().parent
if str(COORDINATION_DIR) not in sys.path:
    sys.path.insert(0, str(COORDINATION_DIR))

# Le predicat de titre est **pur** : il vit dans la couche d'analyse.
from rust_tapis_analyse import est_issue_du_chemin  # noqa: E402

#: Depot GitHub (les lectures reseau).
DEPOT_GH = os.environ.get("GH_REPO", "jsboige/CoursIA")


def _gh(args: list[str], timeout: int = 90) -> str:
    """Un appel `gh` en lecture seule, avec le jeton de l'identite epinglee."""
    env = dict(os.environ)
    jeton = env.get("GH_TOKEN")
    if not jeton:
        try:
            jeton = subprocess.run(
                ["gh", "auth", "token", "--user", "jsboige"],
                capture_output=True, text=True, encoding="utf-8", errors="replace",
                check=True, timeout=60,
            ).stdout.strip()
            env["GH_TOKEN"] = jeton
        except Exception:  # noqa: BLE001 -- lecture seulement : on continue
            pass
    proc = subprocess.run(
        args, capture_output=True, text=True, encoding="utf-8", errors="replace",
        timeout=timeout, env=env,
    )
    if proc.returncode != 0:
        raise RuntimeError(f"gh {' '.join(args[:3])} : rc={proc.returncode} {proc.stderr[:400]}")
    return proc.stdout


def _api(path: str, timeout: int = 90) -> list:
    """Une lecture REST paginee (`gh api --paginate --slurp`)."""
    brut = _gh(["gh", "api", "--paginate", "--slurp", path], timeout=timeout)
    donnees = json.loads(brut)
    if isinstance(donnees, list) and donnees and isinstance(donnees[0], list):
        return [item for page in donnees for item in page]
    return donnees if isinstance(donnees, list) else [donnees]


def _issues_du_chemin() -> list[dict]:
    """Les issues ouvertes du chemin Rust (station, lot, spec de page).

    La recherche porte sur le **titre** (`in:title Rust`) : c'est la que le
    chemin Rust nomme ses pages. Mesure du 15/12 : 46 issues ouvertes portent
    `Rust` dans leur titre, contre 233 qui le portent dans le corps.

    L'API de recherche rend le **corps entier** de chaque issue (verifie :
    35 522 caracteres pour #32252, identique a `gh issue view`) : le statut de
    la spec, l'amorce et la lane du specifieur en sortent sans un appel de
    plus par issue.
    """
    brut = _gh([
        "gh", "api", "--paginate", "--slurp",
        f"search/issues?q=repo:{DEPOT_GH}+is:issue+is:open+in:title+Rust&per_page=100",
    ], timeout=120)
    donnees = json.loads(brut)
    enveloppes = donnees if isinstance(donnees, list) else [donnees]
    items: list[dict] = []
    for enveloppe in enveloppes:
        if isinstance(enveloppe, dict) and "items" in enveloppe:
            items.extend(enveloppe["items"])
        elif isinstance(enveloppe, list):
            items.extend(enveloppe)
    resultat: list[dict] = []
    for issue in items:
        titre = issue.get("title") or ""
        if not est_issue_du_chemin(titre):
            continue
        resultat.append({
            "number": issue["number"],
            "title": titre,
            "body": issue.get("body") or "",
            "labels": [lab["name"] for lab in issue.get("labels") or []],
        })
    return resultat


def _commentaires(issue: int) -> list[dict]:
    """Les commentaires d'une issue (lecture paginee)."""
    return _api(f"repos/{DEPOT_GH}/issues/{issue}/comments?per_page=100")


def _prs_ouvertes() -> list[dict]:
    """Les PRs ouvertes (metadonnees)."""
    return _api(f"repos/{DEPOT_GH}/pulls?state=open&per_page=100")


def _etats_pr_par_lots(refs: list[int], taille: int = 50) -> dict[int, str]:
    """L'etat de PRs par lots GraphQL (50 alias par appel).

    Un appel REST par PR coutait ~105 requetes a chaque expiration du cache ;
    l'API GraphQL rend l'etat de 50 PRs dans un seul appel. Le champ `state`
    porte deja la valeur mergee (``MERGED``), pas besoin du booleen `merged`.
    """
    proprietaire, _, depot = DEPOT_GH.partition("/")
    etats: dict[int, str] = {}
    for i in range(0, len(refs), taille):
        lot = refs[i:i + taille]
        alias = " ".join(f"p{n}: pullRequest(number: {n}) {{ state }}" for n in lot)
        requete = (f'query {{ repository(owner: "{proprietaire}", name: "{depot}") '
                   f'{{ {alias} }} }}')
        try:
            data = json.loads(_gh(["gh", "api", "graphql", "-f", f"query={requete}"],
                                 timeout=120))
        except (RuntimeError, OSError, ValueError):
            continue
        noeud = (data.get("data") or {}).get("repository") or {}
        for n in lot:
            entree = noeud.get(f"p{n}")
            if isinstance(entree, dict):
                etats[n] = entree.get("state") or "CLOSED"
    return etats


def _etats_pr(refs: set[int], prs_ouverts: list[dict]) -> dict[int, str]:
    """L'etat des PRs citees par les marqueurs `[DELIVERED]`.

    Les PRs ouvertes sont deja connues (un seul appel) ; les autres sont lues
    par lots GraphQL. Une PR illisible vaut **CLOSED** : une information
    absente ne bloque jamais une lane.
    """
    etats: dict[int, str] = {}
    ouverts = {int(p["number"]) for p in prs_ouverts}
    restants = [ref for ref in sorted(refs) if ref not in ouverts]
    lus = _etats_pr_par_lots(restants)
    for ref in restants:
        etats[ref] = lus.get(ref, "CLOSED")
    for ref in sorted(ouverts.intersection(refs)):
        etats[ref] = "OPEN"
    return etats


def _fichiers_pr(pr: int) -> list[str]:
    """Les fichiers modifies par une PR."""
    brut = _gh([
        "gh", "api", "--paginate", "--slurp",
        f"repos/{DEPOT_GH}/pulls/{pr}/files?per_page=100",
    ], timeout=120)
    donnees = json.loads(brut)
    if isinstance(donnees, list) and donnees and isinstance(donnees[0], list):
        donnees = [item for page in donnees for item in page]
    return [f.get("filename") for f in donnees if f.get("filename")]
