#!/usr/bin/env python3
"""PR invisibles au jeton qui lit : refs/pull/*/head contre l'API des PR.

Constat fondateur (ai-01, 2026-12-22) : les PR ouvertes sous le compte
``myia-po-2026`` repondaient ``404`` a tous les autres comptes -- y compris le
jeton d'application du siege qui les avait creees. Elles existaient sur GitHub
(leur ref ``refs/pull/N/head`` etait servie par ``git``), mais aucun lecteur ne
les voyait : ni ``gh pr list``, ni ``gh pr view``, ni les checks, ni une revue.
Le travail etait donc produit sans jamais etre visible.

L'organe compare deux surfaces que chacun peut lire.

1. ``git ls-remote origin 'refs/pull/*/head'`` : une ref par PR connue de GitHub.
   Ces refs sont servies meme quand l'API de la PR rend 404 au jeton courant.
2. ``GET /repos/{depot}/pulls?state=all`` : la liste des PR telle que le JETON
   courant la voit. Une PR presente en ref et absente de cette liste est
   **invisible a ce jeton**.

La branche d'une PR invisible ne se lit PAS dans l'API (404) : elle se retrouve
dans le clone. Deux faits mesures le 2026-12-22 sur les 34 PR invisibles du
depot (31 tetes presentes localement, aucune dans ``origin/main``) :

- la branche d'origine pointe encore sur la tete de la PR invisible :
  ``git for-each-ref --points-at <sha> refs/remotes/origin/`` la rend ;
- la remplacante est une **copie** de cette branche, ouverte sous un autre
  compte (``repub/<N>...``, ``<branche>-app-<date>``), qui a souvent recu des
  commits apres la copie : sa tete n'est donc PAS celle de la PR invisible.
  Elle se trouve par ascendance : ``git for-each-ref --contains <sha>`` donne
  les branches qui portent encore le travail, et les PR visibles de ces
  branches sont les candidates.

Une candidate n'est retenue comme **remplacante** que si elle est **ouverte ou
fusionnee** : une PR fermee non fusionnee ne porte plus le travail (mesure :
#32685 n'etait couverte que par #32773, une sonde d'existence de la CI fermee
sans fusion ; #32567 par #32906, fermee non fusionnee). Les sondes
``chore(probe): CI existence probe`` sont nommees mais jamais retenues, meme
ouvertes : elles ne livrent rien. Une PR visible est encore **nommee** quand
elle est rejetee, pour que l'arbitrage lise la preuve.

Une PR invisible dont la tete est deja ancetre de ``origin/main`` est livree :
elle n'a rien a rouvrir. Une tete absente du clone est un angle mort declare
(``tete_presente: false``), pas une absence de remplacante prouvee : l'organe
le dit et ne pretend pas avoir mesure l'ascendance.

Sorties
    0 : aucune PR invisible, ou chacune a une remplacante ou est deja livree ;
    1 : au moins une PR invisible SANS remplacante (a rouvrir) ;
    2 : lecture incomplete (git ou API en echec) -- jamais une liste vide
        presentee comme propre.

L'organe MESURE : il ne ferme rien, ne rouvre rien, ne commente pas, ne pousse
pas. La reouverture et l'arbitrage appartiennent au coordinateur.

Usage (le jeton du siege, jamais un ``gh`` nu) ::

    python scripts/ci/gh_seat_config.py run -- python scripts/coordination/check_hidden_prs.py
    python scripts/coordination/check_hidden_prs.py --json
    python scripts/coordination/check_hidden_prs.py --fetch        # git fetch --prune avant la mesure

Tests : ``scripts/tests/test_check_hidden_prs.py`` (entrees factices injectees,
aucun acces reseau).
"""
from __future__ import annotations

import argparse
import json
import re
import subprocess
import sys
from pathlib import Path
from typing import Callable

RACINE = Path(__file__).resolve().parents[2]
DEPOT = "jsboige/CoursIA"
API_GITHUB = "https://api.github.com"

CODE_PROPRE = 0
CODE_SANS_REMPLACANTE = 1
CODE_LECTURE_INCOMPLETE = 2

PAR_PAGE = 100
PAGES_DEFAUT = 500
TIMEOUT_S = 120

#: Prefixe local d'une branche distante suivie.
PREFIXE_REMOTE = "refs/remotes/"

#: Une sonde d'existence de la CI ne livre rien : elle n'est pas une remplacante.
SONDE_CI_RE = re.compile(r"^chore\(probe\)", re.IGNORECASE)

Run = Callable[..., subprocess.CompletedProcess]
Fetch = Callable[[str], object]


class LectureIncomplete(RuntimeError):
    """Une surface n'a pas ete lue : jamais un vide propre."""


class ObjetAbsent(RuntimeError):
    """La tete n'est pas dans le clone : un angle mort, pas une panne."""


def exec_defaut(argv: list[str], timeout: int = TIMEOUT_S,
                cwd: Path | None = None) -> subprocess.CompletedProcess:
    return subprocess.run(argv, capture_output=True, text=True, encoding="utf-8",
                          timeout=timeout, cwd=str(cwd or RACINE))


def _git(run: Run, args: list[str], cwd: Path | None = None) -> list[str]:
    """Une lecture git qui reussit : les lignes de sortie, sans les vides."""
    proc = run(["git"] + args, cwd=cwd)
    if proc.returncode != 0:
        raise LectureIncomplete(
            f"git {' '.join(args[:2])} a echoue (rc={proc.returncode}) : "
            f"{(proc.stderr or proc.stdout or '').strip()[:300]}")
    return [l.strip() for l in (proc.stdout or "").splitlines() if l.strip()]


def lire_refs_pull(run: Run = exec_defaut, remote: str = "origin") -> dict[int, str]:
    """Les refs ``refs/pull/N/head`` du distant : ``{numero: sha}``.

    Le motif est borne aux ``head`` : les refs ``refs/pull/N/merge`` (fantomes
    de fusion) ne denotent pas une PR a rouvrir.
    """
    lignes = _git(run, ["ls-remote", remote, "refs/pull/*/head"])
    refs: dict[int, str] = {}
    for ligne in lignes:
        sha, sep, ref = ligne.partition("\t")
        if not sep:
            continue
        ref = ref.strip()
        if not ref.startswith("refs/pull/") or not ref.endswith("/head"):
            continue
        numero = ref[len("refs/pull/"):-len("/head")]
        if numero.isdigit():
            refs[int(numero)] = sha.strip()
    return refs


def _lire_pages(url_base: str, pages_max: int, fetch: Fetch) -> list[dict]:
    """Paginer ``per_page=100`` jusqu'a une page courte ; lever si tronque.

    Une page pleine a la limite signifie que la liste est PARTIELLE : l'organe
    refuse de conclure (une PR invisible peut tenir dans les pages non lues).
    """
    items: list[dict] = []
    for page in range(1, pages_max + 1):
        sep = "&" if "?" in url_base else "?"
        url = f"{url_base}{sep}per_page={PAR_PAGE}&page={page}"
        brut = fetch(url)
        if not isinstance(brut, list):
            raise LectureIncomplete(f"reponse inattendue sur {url}")
        items.extend(brut)
        if len(brut) < PAR_PAGE:
            return items
    raise LectureIncomplete(
        f"plus de {pages_max} pages de {PAR_PAGE} : relever --limit-pages, "
        "une liste partielle n'est pas une mesure")


def lire_prs_visibles(depot: str = DEPOT, pages_max: int = PAGES_DEFAUT,
                      fetch: Fetch | None = None) -> dict[int, dict]:
    """Les PR vues par le jeton courant, tous etats, indexees par numero.

    ``state`` de l'API vaut ``open`` ou ``closed`` : une PR fusionnee est
    ``closed`` avec ``merged_at`` non nul. Le titre sert a reconnaitre les
    sondes de CI ; ``head.ref`` et ``head.sha`` a l'ascendance.
    """
    if fetch is None:
        fetch = _fetch_gh
    items = _lire_pages(f"{API_GITHUB}/repos/{depot}/pulls?state=all", pages_max, fetch)
    visibles: dict[int, dict] = {}
    for p in items:
        numero = p.get("number")
        if not isinstance(numero, int):
            raise LectureIncomplete("une entree de pulls sans numero entier")
        tete = p.get("head") or {}
        visibles[numero] = {
            "number": numero,
            "branche": tete.get("ref"),
            "sha": tete.get("sha"),
            "state": p.get("state"),
            "merged_at": p.get("merged_at"),
            "titre": p.get("title"),
            "auteur": (p.get("user") or {}).get("login"),
        }
    return visibles


def _fetch_gh(url: str) -> object:
    """Lecture via ``gh api`` : le jeton courant est celui du siege."""
    chemin = url[len(API_GITHUB) + 1:] if url.startswith(API_GITHUB + "/") else url
    proc = exec_defaut(["gh", "api", chemin], TIMEOUT_S)
    if proc.returncode != 0:
        raise LectureIncomplete(
            f"gh api a echoue (rc={proc.returncode}) sur {chemin} : "
            f"{(proc.stderr or '').strip()[:300]}")
    try:
        return json.loads(proc.stdout)
    except json.JSONDecodeError as exc:
        raise LectureIncomplete(f"reponse JSON illisible sur {chemin} : {exc}") from exc


def _nom_court(ref: str, remote: str) -> str:
    """``refs/remotes/origin/a/b`` -> ``a/b`` ; ``origin/a/b`` -> ``a/b``."""
    nom = ref
    if nom.startswith(PREFIXE_REMOTE):
        nom = nom[len(PREFIXE_REMOTE):]
    prefixe = f"{remote}/"
    if nom.startswith(prefixe):
        nom = nom[len(prefixe):]
    return nom


def tete_presente(sha: str, run: Run = exec_defaut, cwd: Path | None = None) -> bool:
    """Le commit est-il dans le clone ? ``cat-file -e`` : 0 oui, 128 non."""
    proc = run(["git", "cat-file", "-e", f"{sha}^{{commit}}"], cwd=cwd)
    if proc.returncode == 0:
        return True
    if proc.returncode == 128:
        return False
    raise LectureIncomplete(
        f"git cat-file a echoue (rc={proc.returncode}) sur {sha[:12]} : "
        f"{(proc.stderr or '').strip()[:200]}")


def branches_pointant(sha: str, run: Run = exec_defaut, remote: str = "origin",
                      cwd: Path | None = None) -> list[str]:
    """Branches distantes dont la tete EST ``sha`` : la branche d'origine."""
    return [_nom_court(l, remote) for l in _git(
        run, ["for-each-ref", f"--points-at={sha}", "--format=%(refname:short)",
              f"{PREFIXE_REMOTE}{remote}/"], cwd=cwd)]


def _branches_contenant(sha: str, run: Run, remote: str,
                        cwd: Path | None) -> list[str]:
    proc = run(["git", "for-each-ref", f"--contains={sha}", "--format=%(refname:short)",
                f"{PREFIXE_REMOTE}{remote}/"], cwd=cwd)
    if proc.returncode == 129:
        # tete absente du clone : git ne peut pas mesurer l'ascendance.
        raise ObjetAbsent(sha)
    if proc.returncode != 0:
        raise LectureIncomplete(
            f"git for-each-ref --contains a echoue (rc={proc.returncode}) : "
            f"{(proc.stderr or '').strip()[:200]}")
    return [_nom_court(l, remote) for l in (proc.stdout or "").splitlines() if l.strip()]


def est_ancetre(sha: str, ref: str = "origin/main", run: Run = exec_defaut,
                cwd: Path | None = None) -> bool:
    """``merge-base --is-ancestor`` : 0 ancetre, 1 non, 128 objet absent."""
    proc = run(["git", "merge-base", "--is-ancestor", sha, ref], cwd=cwd)
    if proc.returncode in (0, 1):
        return proc.returncode == 0
    if proc.returncode == 128:
        # Objet absent : la tete, ou la base. Les distinguer, sinon une base
        # manquante serait lue comme « tete absente » (angle mort faux).
        base_presente = run(["git", "cat-file", "-e", f"{ref}^{{commit}}"], cwd=cwd)
        if base_presente.returncode != 0:
            raise LectureIncomplete(
                f"la reference de base {ref} est absente du clone : "
                "git fetch avant de mesurer")
        raise ObjetAbsent(sha)
    raise LectureIncomplete(
        f"git merge-base a echoue (rc={proc.returncode}) : "
        f"{(proc.stderr or '').strip()[:200]}")


def _vivante(pr: dict) -> bool:
    """Ouverte ou fusionnee : seule une PR vivante porte encore le travail."""
    return pr.get("state") == "open" or bool(pr.get("merged_at"))


def _sonde(pr: dict) -> bool:
    return bool(SONDE_CI_RE.match(pr.get("titre") or ""))


def analyser(refs: dict[int, str], visibles: dict[int, dict],
             run: Run = exec_defaut, remote: str = "origin",
             base: str = "origin/main", cwd: Path | None = None) -> dict:
    """Comparer les deux surfaces et classer chaque PR invisible.

    Pour chaque numero present en ref et absent de l'API : la branche d'origine
    (``--points-at``), les branches qui contiennent la tete (``--contains``),
    puis les PR visibles portees par ces branches. Retenues comme remplacantes
    celles qui sont ouvertes ou fusionnees et qui ne sont pas des sondes de CI ;
    les autres sont nommees dans ``candidates_rejetees`` avec leur motif.
    """
    par_branche: dict[str, list[dict]] = {}
    for pr in visibles.values():
        if pr.get("branche"):
            par_branche.setdefault(pr["branche"], []).append(pr)

    invisibles: list[dict] = []
    for numero in sorted(set(refs) - set(visibles)):
        sha = refs[numero]
        entree: dict = {
            "number": numero,
            "sha": sha,
            "branches": [],
            "branches_contenant": [],
            "tete_presente": None,
            "dans_main": None,
            "remplacantes": [],
            "candidates_rejetees": [],
            "livree": False,
            "sans_remplacante": False,
            "note": None,
        }
        try:
            entree["tete_presente"] = tete_presente(sha, run=run, cwd=cwd)
            entree["branches"] = branches_pointant(sha, run=run, remote=remote, cwd=cwd)
            if not entree["tete_presente"]:
                entree["note"] = (
                    "tete absente du clone : ascendance non mesuree "
                    "(lancer avec --fetch pour peupler les objets)")
            else:
                entree["dans_main"] = est_ancetre(sha, ref=base, run=run, cwd=cwd)
                entree["livree"] = bool(entree["dans_main"])
                entree["branches_contenant"] = _branches_contenant(
                    sha, run, remote, cwd=cwd)
        except ObjetAbsent:
            entree["tete_presente"] = False
            entree["note"] = "tete absente du clone : ascendance non mesuree"

        vues: set[int] = set()
        for branche in list(dict.fromkeys(entree["branches"] + entree["branches_contenant"])):
            for pr in par_branche.get(branche, []):
                if pr["number"] == numero or pr["number"] in vues:
                    continue
                vues.add(pr["number"])
                preuve = ("meme tete" if pr.get("sha") == sha
                          else f"branche {branche} contient la tete")
                resume = {"number": pr["number"], "branche": pr.get("branche"),
                          "state": pr.get("state"), "merged_at": pr.get("merged_at"),
                          "titre": pr.get("titre"), "preuve": preuve}
                if _sonde(pr):
                    resume["motif"] = "sonde de CI : ne livre rien"
                    entree["candidates_rejetees"].append(resume)
                elif not _vivante(pr):
                    resume["motif"] = "fermee sans fusion : ne porte plus le travail"
                    entree["candidates_rejetees"].append(resume)
                else:
                    entree["remplacantes"].append(resume)

        entree["sans_remplacante"] = not entree["livree"] and not entree["remplacantes"]
        invisibles.append(entree)

    sans = [i["number"] for i in invisibles if i["sans_remplacante"]]
    return {
        "refs_pull": len(refs),
        "prs_visibles": len(visibles),
        "invisibles": invisibles,
        "nb_invisibles": len(invisibles),
        "nb_livrees": sum(1 for i in invisibles if i["livree"]),
        "nb_avec_remplacante": sum(1 for i in invisibles if i["remplacantes"]),
        "sans_remplacante": sans,
        "verdict": "SANS_REMPLACANTE" if sans else "PROPRE",
    }


def _ligne(entree: dict) -> str:
    branches = ", ".join(entree["branches"]) or "(branche inconnue)"
    marque = ""
    if entree["livree"]:
        marque = " LIVREE (tete dans main)"
    elif entree["sans_remplacante"]:
        marque = " SANS REMPLACANTE"
    return (f"  PR #{entree['number']} tete {entree['sha'][:12]} "
            f"branche {branches}{marque}")


def rendre_texte(rapport: dict) -> str:
    lignes = [
        f"refs/pull/*/head : {rapport['refs_pull']} ; PR visibles : "
        f"{rapport['prs_visibles']} ; invisibles : {rapport['nb_invisibles']} "
        f"(livrees {rapport['nb_livrees']}, avec remplacante "
        f"{rapport['nb_avec_remplacante']}, sans remplacante "
        f"{len(rapport['sans_remplacante'])})"]
    for entree in rapport["invisibles"]:
        lignes.append(_ligne(entree))
        if entree.get("note"):
            lignes.append(f"    note : {entree['note']}")
        for r in entree["remplacantes"]:
            lignes.append(f"    remplacante : PR #{r['number']} ({r.get('branche')}) "
                          f"etat {r.get('state')} merged_at {r.get('merged_at')} "
                          f"-- {r['preuve']}")
        for r in entree["candidates_rejetees"]:
            lignes.append(f"    rejetee : PR #{r['number']} ({r.get('branche')}) "
                          f"-- {r['motif']}")
    lignes.append(f"VERDICT : {rapport['verdict']}")
    return "\n".join(lignes)


def main(argv: list[str] | None = None, run: Run = exec_defaut,
         fetch: Fetch | None = None, cwd: Path | None = None) -> int:
    p = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    p.add_argument("--json", action="store_true", help="rendre le rapport JSON")
    p.add_argument("--depot", default=DEPOT)
    p.add_argument("--remote", default="origin")
    p.add_argument("--base", default="origin/main",
                   help="reference qui prouve qu'une tete est deja livree")
    p.add_argument("--limit-pages", type=int, default=PAGES_DEFAUT)
    p.add_argument("--fetch", action="store_true",
                   help="git fetch --prune <remote> avant la mesure (objets recents)")
    args = p.parse_args(argv)
    try:
        if args.fetch:
            _git(run, ["fetch", "--prune", args.remote,
                       "+refs/heads/*:refs/remotes/origin/*"], cwd=cwd)
        refs = lire_refs_pull(run=run, remote=args.remote)
        visibles = lire_prs_visibles(depot=args.depot, pages_max=args.limit_pages,
                                     fetch=fetch)
        rapport = analyser(refs, visibles, run=run, remote=args.remote,
                           base=args.base, cwd=cwd)
    except LectureIncomplete as exc:
        print(f"LECTURE INCOMPLETE : {exc}", file=sys.stderr)
        return CODE_LECTURE_INCOMPLETE
    if args.json:
        print(json.dumps(rapport, ensure_ascii=False, indent=2))
    else:
        print(rendre_texte(rapport))
    return CODE_SANS_REMPLACANTE if rapport["sans_remplacante"] else CODE_PROPRE


if __name__ == "__main__":
    sys.exit(main())
