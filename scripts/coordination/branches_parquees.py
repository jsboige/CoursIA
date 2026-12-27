#!/usr/bin/env python3
"""Travail parque en branche distante, sans PR : section ``branches``.

Scinde de ``claims_sans_avancee.py`` pour tenir le plafond des scripts neufs
(800 lignes, ``scripts/tests/test_script_size_ratchet.py``). Meme mandat du
mainteneur (2026-11-30), meme contrat : voir la docstring de
``claims_sans_avancee``, qui reste le point d'entree
(``claims_sans_avancee.py branches|tout``).

Cet organe MESURE, il n'envoie rien.
"""
from __future__ import annotations

import argparse
import json
import os
import subprocess
import sys
from datetime import datetime
from pathlib import Path

from claims_sans_avancee import (
    BRANCHES_EXCLUES,
    DEPOT,
    PREFIXES_PRESERVATION,
    RACINE,
    _ISSUE_LIBRE,
    _ISSUE_TITRE,
    EstAncetre,
    FichiersDifferents,
    LaneDuTip,
    LectureIncomplete,
    Run,
    _exec,
    _parse_iso,
    iso,
    maintenant_utc,
    run_defaut,
)


# --- section branches --------------------------------------------------------

def lire_refs_git(racine: Path = RACINE,
                  run: Run = run_defaut) -> list[dict]:
    """Les refs ``origin/*`` avec pointe, date de commit et sujet."""
    fmt = ("%(refname:short)\t%(objectname)\t"
           "%(committerdate:iso-strict)\t%(subject)")
    sortie = run(["git", "-C", str(racine), "for-each-ref",
                  "refs/remotes/origin", f"--format={fmt}"], 120)
    refs: list[dict] = []
    for ligne in sortie.splitlines():
        if not ligne.strip():
            continue
        morceaux = ligne.split("\t")
        if len(morceaux) < 4:
            continue
        refs.append({
            "name": morceaux[0],
            "sha": morceaux[1],
            "date": morceaux[2],
            "subject": morceaux[3],
        })
    return refs


def lire_pr_heads(fichier: Path | None = None, run: Run = run_defaut,
                  depot: str = DEPOT) -> set[str]:
    """Les tetes de PR connues, tous etats confondus.

    Un TSV precalcule (``headRefName<TAB>state``) evite l'appel de plusieurs
    minutes ; a defaut, un seul ``gh pr list`` en bloc.
    """
    if fichier is not None:
        tete: set[str] = set()
        with fichier.open(encoding="utf-8") as flux:
            for ligne in flux:
                nom = ligne.split("\t", 1)[0].strip()
                if nom:
                    tete.add(nom)
        return tete
    sortie = run(["gh", "pr", "list", "-R", depot, "--state", "all",
                  "--limit", "40000", "--json", "headRefName,state"], 900)
    try:
        brut = json.loads(sortie)
    except json.JSONDecodeError as exc:
        raise LectureIncomplete(f"liste des PRs illisible : {exc}") from exc
    return {x["headRefName"] for x in brut if x.get("headRefName")}


def deviner_issue(branche: str, sujet: str = "") -> int | None:
    """Le numero d'issue que le nom de branche ou le sujet laisse lire."""
    texte = f"{branche} {sujet}"
    m = _ISSUE_TITRE.search(texte)
    if m:
        return int(m.group(1))
    m = _ISSUE_LIBRE.search(texte)
    if m:
        return int(m.group(1))
    return None


def _est_ancetre_defaut(racine: Path):
    def est_ancetre(sha: str) -> bool:
        proc = _exec(["git", "-C", str(racine), "merge-base", "--is-ancestor",
                      sha, "origin/main"], 120)
        return proc.returncode == 0
    return est_ancetre


def _fichiers_defaut(racine: Path):
    def fichiers(branche: str) -> int | None:
        try:
            sortie = run_defaut(
                ["git", "-C", str(racine), "diff", "--numstat",
                 f"origin/main...origin/{branche}"], 300)
        except (RuntimeError, OSError, subprocess.SubprocessError):
            return None
        return sum(1 for ln in sortie.splitlines() if ln.strip())
    return fichiers


def _lane_defaut(racine: Path):
    def lane(sha: str) -> str | None:
        try:
            sortie = run_defaut(
                ["git", "-C", str(racine), "log", "-1",
                 "--format=%(trailers:key=Lane,valueonly)", sha], 120)
        except (RuntimeError, OSError, subprocess.SubprocessError):
            return None
        valeur = sortie.strip().splitlines()
        return valeur[0].strip() if valeur and valeur[0].strip() else None
    return lane


def analyser_branches(refs: list[dict], pr_heads: set[str], maintenant: datetime,
                      jours: int, est_ancetre: EstAncetre,
                      fichiers_differents: FichiersDifferents,
                      lane_du_tip: LaneDuTip) -> dict:
    """Separe le travail parque des refs de preservation et deja portees.

    Pure : les trois predicats couteux (ancetre, diff, trailer) sont injectes.
    """
    compteurs = {"backup": 0, "preserve": 0, "avec_pr": 0,
                 "deja_dans_main": 0, "trop_ancienne": 0}
    parquees: list[dict] = []
    for ref in refs:
        nom = ref.get("name") or ""
        if nom in BRANCHES_EXCLUES or not nom.startswith("origin/"):
            continue
        branche = nom[len("origin/"):]
        if branche in pr_heads:
            compteurs["avec_pr"] += 1
            continue
        if branche.startswith(PREFIXES_PRESERVATION[0]):
            compteurs["backup"] += 1
            continue
        if branche.startswith(PREFIXES_PRESERVATION[1]):
            compteurs["preserve"] += 1
            continue
        date = _parse_iso(ref.get("date"))
        if date is None:
            continue
        age_jours = (maintenant - date).total_seconds() / 86400.0
        if age_jours > jours:
            compteurs["trop_ancienne"] += 1
            continue
        sha = ref.get("sha") or ""
        if est_ancetre(sha):
            compteurs["deja_dans_main"] += 1
            continue
        sujet = ref.get("subject") or ""
        parquees.append({
            "branche": branche,
            "sha": sha,
            "date": ref.get("date"),
            "age_jours": round(age_jours, 1),
            "sujet": sujet,
            "lane": lane_du_tip(sha) or "(inconnue)",
            "issue": deviner_issue(branche, sujet),
            "fichiers": fichiers_differents(branche),
        })
    parquees.sort(key=lambda e: e["date"] or "", reverse=True)
    par_lane: dict[str, int] = {}
    for entree in parquees:
        par_lane[entree["lane"]] = par_lane.get(entree["lane"], 0) + 1
    return {
        "mode": "branches",
        "maintenant": iso(maintenant),
        "jours": jours,
        "refs_total": len(refs),
        "prs_connues": len(pr_heads),
        "parquees": len(parquees),
        "par_lane": par_lane,
        "exclues": compteurs,
        "branches": parquees,
    }


def texte_branches(resultat: dict) -> str:
    exclues = resultat["exclues"]
    lignes = [
        "Branches distantes parquees sans PR -- fenetre "
        f"{resultat['jours']} j",
        f"instant {resultat['maintenant']} - {resultat['refs_total']} ref(s) - "
        f"{resultat['prs_connues']} PR(s) connue(s)",
        f"{resultat['parquees']} branche(s) parquee(s) sur "
        f"{len(resultat['par_lane'])} lane(s)",
        "exclues : "
        f"backup {exclues['backup']}, preserve {exclues['preserve']}, "
        f"deja une PR {exclues['avec_pr']}, deja dans main {exclues['deja_dans_main']}, "
        f"plus vieilles que {resultat['jours']} j {exclues['trop_ancienne']}",
    ]
    if not resultat["branches"]:
        lignes.append("")
        lignes.append("Aucune branche parquee dans la fenetre.")
        return "\n".join(lignes)
    par_lane: dict[str, list[dict]] = {}
    for entree in resultat["branches"]:
        par_lane.setdefault(entree["lane"], []).append(entree)
    for lane in sorted(par_lane):
        lignes.append("")
        lignes.append(f"{lane} ({len(par_lane[lane])})")
        for e in par_lane[lane]:
            issue = f"#{e['issue']}" if e["issue"] else "issue ?"
            fichiers = "" if e["fichiers"] is None else f"  {e['fichiers']} fichier(s)"
            lignes.append(
                f"  {e['branche']}  {(e['date'] or '')[:10]}  {issue}{fichiers}")
            lignes.append(f"      {e['sujet'][:110]}")
    return "\n".join(lignes)


def _resoudre_pr_heads(args: argparse.Namespace) -> Path | None:
    """Le TSV precalcule s'il existe, sinon None (appel gh en bloc).

    Un worktree n'a pas de ``.tmp/`` propre : le depot principal, lu par
    ``git rev-parse --git-common-dir``, est consulte en second. Lecture seule,
    aucun fichier n'est ecrit.
    """
    if args.pr_heads_file:
        return Path(args.pr_heads_file)
    env = os.environ.get("CLAIMS_PR_HEADS_TSV")
    if env:
        return Path(env)
    relatif = Path(".tmp") / "c0201" / "all_pr_heads.tsv"
    candidats = [Path(args.racine) / relatif]
    try:
        commun = run_defaut(
            ["git", "-C", str(args.racine), "rev-parse", "--git-common-dir"], 60)
        candidats.append(Path(commun.strip()).parent / relatif)
    except (RuntimeError, OSError, subprocess.SubprocessError):
        pass
    for candidat in candidats:
        if candidat.is_file() and candidat.stat().st_size > 0:
            return candidat
    return None


def _commande_branches(args: argparse.Namespace) -> int:
    racine = Path(args.racine)
    maintenant = maintenant_utc()
    try:
        if not args.no_fetch:
            try:
                run_defaut(["git", "-C", str(racine), "fetch", "origin",
                            "--prune"], 180)
            except (RuntimeError, OSError, subprocess.SubprocessError) as exc:
                print(f"fetch impossible (refs locales utilisees) : {exc}",
                      file=sys.stderr)
        refs = lire_refs_git(racine)
        pr_heads = lire_pr_heads(_resoudre_pr_heads(args))
    except (RuntimeError, OSError, subprocess.SubprocessError,
            LectureIncomplete) as exc:
        print(f"lecture git/gh impossible : {exc}", file=sys.stderr)
        return 1
    resultat = analyser_branches(
        refs, pr_heads, maintenant, args.jours,
        _est_ancetre_defaut(racine), _fichiers_defaut(racine),
        _lane_defaut(racine))
    if args.json:
        print(json.dumps(resultat, ensure_ascii=False, indent=1))
    else:
        print(texte_branches(resultat))
    return 0
