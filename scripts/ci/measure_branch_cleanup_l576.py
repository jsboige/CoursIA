#!/usr/bin/env python3
"""Lecture L576 des lignes de classe C et E du manifeste de branches (#14238).

Le GO c0208 d'ai-01 (issue #14238) demande, avant toute suppression d'une
branche de classe C ou E, une **lecture L576** : passer les quatre ancres de
``docs/reference/orphan-branch-scan-l576.md`` -- identite de CONTENU comprise,
parce qu'un squash ne laisse pas d'ancetre -- et donner a chaque ligne un jeton
**mesure**, avec sa preuve, verse au manifeste par PR.

L'organe canonique ``build_branch_cleanup_manifest.py`` classe les branches (A
a P) mais ne lit pas le contenu : il inventorie, il ne tranche pas. C'est cette
lecture-ci. Elle est en **lecture seule** sur le depot et le remote : elle ne
supprime rien, ne pousse rien ; avec ``--apply`` elle reecrit le manifeste
local, et c'est la PR qui le porte.

Les quatre ancres, mesurees et conservees dans le JSON de sortie :

1. ``git merge-base --is-ancestor <sha> main`` -- la tete est-elle un ancetre
   de ``main`` ?
2. ``repos/<repo>/commits/<sha>/pulls`` -- les PR qui contiennent ce commit
   (faux negatif documente, L576).
3. ``repos/<repo>/pulls?state=all&head=<owner>:<branche>`` -- les PR portant ce
   nom de branche.
4. identite de contenu : (a) le nom de la branche encode-t-il un numero de PR
   (``tmp8549``, ``pr13724``) ; (b) les sujets des commits de la branche
   sont-ils sur ``main`` (un squash preserve le sujet, suivi de `` (#N)``) ;
   (c) les lignes que la branche ajoute sont-elles deja dans le fichier
   correspondant de ``main``.

Les deux mesures de contenu (4b, 4c) sont des **egalites**, jamais des
inclusions : une ligne ajoutee est sur ``main`` quand le fichier en contient une
ligne entiere egale (indentation ignoree) ; un sujet est sur ``main`` quand un
sujet de ``main`` lui est egal, ou le suit du suffixe de squash `` (#N)``.

La mesure de contenu (4c) ne pese que les lignes **significatives** : une ligne
vide ou de moins de ``LONGUEUR_LIGNE`` caracteres (``}``, ``end``) se trouve
dans n'importe quel fichier et ne prouve rien. Une branche qui ne fait que
supprimer se mesure a l'envers : ses suppressions sont « sur main » quand les
lignes ont disparu du fichier de ``main``.

Jetons (grammaire ``<jeton>_<date>_<tranche>`` du README du manifeste) :

===========================  ====================================================
``keep``                     ref de preservation (``backup/``, ``preserve/``),
                             ou PR OUVERTE : on ne touche pas
``delivered``                tete ancetre de ``main``, ou PR fusionnee dans
                             ``main`` portant exactement cette tete
``superseded``               ancres PR mesurees sans PR vivante, contenu deja
                             sur ``main``
``arbitration_pending``      le reste : delta mesure non livre, temoin de gate,
                             PR fermee sans fusion, ancre non mesuree ou en
                             erreur -- fail-CLOSED
``vanished_.._attrition``    branche absente du remote et objet indisponible :
                             non lue, sha conserve comme ancre de restauration
===========================  ====================================================

Usage ::

    python scripts/ci/measure_branch_cleanup_l576.py --repo-dir . --out-json l576.json
    ... --apply --from-json l576.json     # verse les jetons au manifeste local
    ... --from-json l576.json --verdicts-json \
        docs/reference/branch-cleanup-manifest.verdicts.json \
        --bloc lecture_l576_classe_e_2026-12-04 --lane <machine:workspace> \
        --population "<la population lue>"   # verse les preuves chiffrees au JSON
    ... --limit 20                        # un lot borne
    ... --offline                         # ancres 2, 3 et 4a non mesurees

Sortie 0 : lecture faite (un jeton ``arbitration_pending`` n'est pas un echec).
Sortie 1 : lecture incomplete (git, manifeste ou fichier de lecture illisible) --
rien n'est verse. Sortie 2 : usage. Le manifeste n'est reecrit que sur
``--apply``, apres le controle que l'union des cles est inchangee.
"""
from __future__ import annotations

import argparse
import gzip
import json
import re
import subprocess
import sys
from collections.abc import Callable, Sequence
from datetime import datetime, timezone
from pathlib import Path

SEUIL_LIVRE = 0.99       # part du contenu deja sur main qui vaut « deja livre »
SEUIL_SUJET = 0.5        # part exigee quand l'ancre 4b (sujets) est satisfaite
LONGUEUR_LIGNE = 8       # sous cette longueur, une ligne n'est pas une preuve
LONGUEUR_SUJET = 12      # sous cette longueur, un sujet se trouve partout
PREFIXES_PRESERVATION = ("backup/", "preserve/")
MOTIFS_TEMOIN = ("witness/", "positive-control", "negative-control")

#: (code de sortie, sortie standard) d'une commande externe.
Execution = Callable[[list[str]], tuple[int, str]]

# un nom d'echafaudage encode un numero de PR : ``tmp8549``, ``pr13724``. Le
# prefixe ``c<numero>-`` (numero de chassis) n'encode pas une PR : il est sorti
# de l'expression, ou il etait de toute facon inerte (``c\d+-`` consommait les
# chiffres avant le groupe).
_ECHELLE = re.compile(r"^(?:tmp|m|pr)(\d{3,6})(?:-|$)")
_EN_TETE_DIFF = (
    "diff --git", "index ", "new file", "deleted file", "similarity",
    "rename ", "copy ", "Binary files", "old mode", "new mode",
)


# ---------------------------------------------------------------- git, lecture


def _git(depot: Path, *args: str, entree: bytes | None = None) -> bytes:
    r = subprocess.run(["git", "-c", "core.quotePath=false", *args], cwd=depot,
                       input=entree, capture_output=True)
    if r.returncode != 0:
        raise RuntimeError(f"git {' '.join(args[:2])} : "
                           f"{r.stderr.decode('utf-8', 'replace').strip()[:200]}")
    return r.stdout


def objet_local(sha: str, depot: Path) -> bool:
    r = subprocess.run(["git", "cat-file", "-e", f"{sha}^{{commit}}"],
                       cwd=depot, capture_output=True)
    return r.returncode == 0


def est_ancetre(sha: str, main: str, depot: Path) -> bool:
    r = subprocess.run(["git", "merge-base", "--is-ancestor", sha, main],
                       cwd=depot, capture_output=True)
    return r.returncode == 0


def avance(sha: str, main: str, depot: Path) -> tuple[int, int]:
    """(commits d'avance, fichiers changes) de la branche sur ``main``."""
    commits = int(_git(depot, "rev-list", "--count", f"{main}..{sha}")
                  .decode("ascii").strip() or 0)
    fichiers = len([f for f in
                    _git(depot, "diff", "--name-only", f"{main}...{sha}")
                    .decode("utf-8", "replace").splitlines() if f.strip()])
    return commits, fichiers


def sujets_de_la_branche(sha: str, main: str, depot: Path) -> list[str]:
    brut = _git(depot, "log", "--no-merges", "--format=%s", f"{main}..{sha}")
    return [s for s in brut.decode("utf-8", "replace").splitlines() if s.strip()]


_SUFIXE_SQUASH = re.compile(r" \(#\d+\)$")


def sujet_sur_main(sujet: str, sujets_main: Sequence[str]) -> bool:
    """Le sujet est-il sur ``main``, sous une forme qui vaut preuve ?

    Deux formes seulement : le sujet **tel quel**, ou le sujet suivi du suffixe
    de squash `` (#N)`` qu'un merge par squash ajoute. Une simple **inclusion**
    ne vaut pas preuve : ``Fix(ci): typo`` est contenu dans
    ``Fix(ci): typo in X (#12)``, qui peut etre une autre PR.
    """
    for t in sujets_main:
        if t == sujet:
            return True
        if t.startswith(sujet) and _SUFIXE_SQUASH.match(t[len(sujet):]):
            return True
    return False


def sujets_sur_main(sujets: Sequence[str], sujets_main: Sequence[str]
                    ) -> tuple[int, int]:
    """(presents, absents) -- les sujets tenus pour une preuve de contenu.

    Un sujet trop court (``wip``, ``fix``) n'est pas compte : il se trouve
    partout. Un sujet de la branche est present quand ``sujet_sur_main`` le
    reconnait sur ``main``.
    """
    presents = absents = 0
    for s in sujets:
        if len(s.strip()) < LONGUEUR_SUJET:
            continue
        if sujet_sur_main(s, sujets_main):
            presents += 1
        else:
            absents += 1
    return presents, absents


def _diff(sha: str, main: str, depot: Path
          ) -> tuple[dict[str, list[str]], dict[str, list[str]]]:
    """(ajouts par fichier, suppressions par fichier), sans contexte."""
    brut = _git(depot, "diff", "-U0", "--no-color", f"{main}...{sha}")
    ajouts: dict[str, list[str]] = {}
    suppressions: dict[str, list[str]] = {}
    ancien = neuf = None
    for ligne in brut.decode("utf-8", "replace").splitlines():
        if ligne.startswith("--- "):
            ancien = ligne[4:].removeprefix("a/") or None
            if ligne[4:] == "/dev/null":
                ancien = None
        elif ligne.startswith("+++ "):
            neuf = ligne[4:].removeprefix("b/") or None
            if ligne[4:] == "/dev/null":
                neuf = None
        elif ligne[:1] in ("+", "-", "\\") and not ligne.startswith(_EN_TETE_DIFF):
            if ligne.startswith("+") and neuf is not None:
                ajouts.setdefault(neuf, []).append(ligne[1:])
            elif ligne.startswith("-") and ancien is not None:
                suppressions.setdefault(ancien, []).append(ligne[1:])
    return ajouts, suppressions


def significative(ligne: str) -> bool:
    return len(ligne.strip()) >= LONGUEUR_LIGNE


def _part(lignes: Sequence[str], texte: str | None, present: bool
          ) -> tuple[int, int, int]:
    """(trouvees, totales, triviales) d'un lot de lignes contre un contenu.

    ``present`` vrai : on compte les lignes PRESENTES dans ``texte`` (des ajouts
    deja sur ``main``) ; faux : les lignes ABSENTES de ``texte`` (des
    suppressions deja faites sur ``main``). ``texte`` nul = fichier absent.

    La comparaison est une **egalite de ligne entiere**, indentation et blancs
    de fin ignores -- jamais une inclusion : ``    return x`` n'est PAS presente
    parce que ``main`` contient ``        return x + 1``. L'inclusion comptait
    comme « deja livre » des lignes qui n'ont jamais ete livrees, et quatre
    ``superseded`` de la tranche 7 reposaient sur une seule ligne.
    """
    triviales = sum(1 for ligne in lignes if not significative(ligne))
    totales = len(lignes) - triviales
    if not totales:
        return 0, 0, triviales
    if texte is None:
        return (0 if present else totales), totales, triviales
    vues: dict[str, int] = {}
    for ligne in lignes:
        if significative(ligne):
            n = ligne.strip()
            vues[n] = vues.get(n, 0) + 1
    occurrences: dict[str, int] = {}
    for ligne in texte.splitlines():
        n = ligne.strip()
        if len(n) >= LONGUEUR_LIGNE:
            occurrences[n] = occurrences.get(n, 0) + 1
    trouvees = 0
    for n, k in vues.items():
        found = occurrences.get(n, 0)
        trouvees += min(k, found) if present else max(0, k - found)
    return trouvees, totales, triviales


def blobs(depot: Path, rev: str, fichiers: Sequence[str]) -> dict[str, str | None]:
    """Contenu de chaque fichier a ``rev``, par UN seul ``cat-file --batch``."""
    if not fichiers:
        return {}
    entree = "".join(f"{rev}:{f}\n" for f in fichiers).encode("utf-8")
    brut = _git(depot, "cat-file", "--batch", entree=entree)
    sortie: dict[str, str | None] = {}
    pos = 0
    for f in fichiers:
        fin = brut.index(b"\n", pos)
        entete = brut[pos:fin].decode("utf-8", "replace")
        pos = fin + 1
        if entete.endswith("missing"):
            sortie[f] = None
            continue
        taille = int(entete.rsplit(" ", 1)[1])
        sortie[f] = brut[pos:pos + taille].decode("utf-8", "replace")
        pos += taille + 1
    return sortie


def contenu_sur_main(sha: str, main: str, depot: Path) -> dict[str, object]:
    """Mesure de l'ancre 4c : ce que la branche change est-il deja sur ``main``."""
    ajouts, suppressions = _diff(sha, main, depot)
    fichiers = sorted(set(ajouts) | set(suppressions))
    sur_main = blobs(depot, main, fichiers)
    aj_p = aj_t = aj_triv = 0
    for f, lignes in ajouts.items():
        p, t, tr = _part(lignes, sur_main.get(f), present=True)
        aj_p, aj_t, aj_triv = aj_p + p, aj_t + t, aj_triv + tr
    su_a = su_t = su_triv = 0
    for f, lignes in suppressions.items():
        a, t, tr = _part(lignes, sur_main.get(f), present=False)
        su_a, su_t, su_triv = su_a + a, su_t + t, su_triv + tr
    if aj_t:
        mesure, ratio = "ajouts", aj_p / aj_t
    elif su_t:
        mesure, ratio = "suppressions", su_a / su_t
    else:
        mesure, ratio = "aucun changement significatif", None
    return {
        "lignes_presentes": aj_p, "lignes_totales": aj_t,
        "lignes_supprimees_absentes": su_a, "lignes_supprimees": su_t,
        "lignes_triviales": aj_triv + su_triv,
        "mesure": mesure,
        "on_main_ratio": None if ratio is None else round(ratio, 4),
    }


# ----------------------------------------------------------------- ancres PR


def executer(args: list[str]) -> tuple[int, str]:
    """Commande reelle : (code de sortie, sortie standard)."""
    r = subprocess.run(args, capture_output=True, text=True,
                       encoding="utf-8", errors="replace")
    if r.returncode != 0:
        detail = (r.stderr or r.stdout or "").strip().replace("\n", " ")
        return r.returncode, detail[:200] or f"exit {r.returncode}"
    return 0, r.stdout or ""


def _json(run: Execution, args: list[str]) -> tuple[object | None, str | None]:
    code, sortie = run(args)
    if code != 0:
        return None, sortie.strip()[:200] or f"exit {code}"
    try:
        return json.loads(sortie or "[]"), None
    except ValueError:
        return None, "reponse illisible"


def _pr(p: dict, ancre: str) -> dict:
    tete = p.get("head") or {}
    base = p.get("base") or {}
    fusion = p.get("mergeCommit") or {}
    return {
        "ancre": ancre,
        "numero": p.get("number"),
        "state": p.get("state"),
        "merged_at": p.get("merged_at") or p.get("mergedAt"),
        "merge_commit_sha": p.get("merge_commit_sha") or fusion.get("oid"),
        "head_sha": (tete.get("sha") or p.get("headRefOid") or "")[:40] or None,
        "head_ref": tete.get("ref") or p.get("headRefName"),
        "base_ref": base.get("ref") or p.get("baseRefName"),
    }


def prs_du_commit(sha: str, repo: str, run: Execution
                  ) -> tuple[list[dict], str | None]:
    """Ancre 2 -- les PR qui contiennent ce commit (faux negatif possible)."""
    data, erreur = _json(run, ["gh", "api", f"repos/{repo}/commits/{sha}/pulls"])
    if erreur or not isinstance(data, list):
        return [], erreur or "reponse inattendue"
    return [_pr(p, "ancre 2") for p in data if isinstance(p, dict)], None


def prs_de_branche(branche: str, repo: str, run: Execution
                   ) -> tuple[list[dict], str | None]:
    """Ancre 3 -- les PR ayant porte exactement ce nom de branche."""
    proprietaire = repo.split("/")[0]
    data, erreur = _json(run, [
        "gh", "api", "--method", "GET", f"repos/{repo}/pulls",
        "-f", "state=all", "-f", f"head={proprietaire}:{branche}",
        "-f", "per_page=100"])
    if erreur or not isinstance(data, list):
        return [], erreur or "reponse inattendue"
    exactes = [_pr(p, "ancre 3") for p in data
               if isinstance(p, dict) and (p.get("head") or {}).get("ref") == branche]
    return sorted(exactes, key=lambda p: p["numero"] or 0, reverse=True), None


def numero_echafaudage(branche: str) -> int | None:
    """Ancre 4a -- un nom de branche d'echafaudage locale encode un numero de PR."""
    m = _ECHELLE.match(branche)
    return int(m.group(1)) if m else None


def pr_nommee(numero: int, run: Execution) -> tuple[dict | None, str | None]:
    data, erreur = _json(run, [
        "gh", "pr", "view", str(numero), "--json",
        "number,state,mergedAt,mergeCommit,headRefOid,headRefName,baseRefName"])
    if erreur:
        return None, erreur
    return _pr(data, "ancre 4a") if isinstance(data, dict) else None, None


# ---------------------------------------------------------------------- jeton


def est_preservation(branche: str) -> bool:
    return branche.startswith(PREFIXES_PRESERVATION)


def motif_temoin(branche: str) -> str | None:
    return next((m for m in MOTIFS_TEMOIN if m in branche), None)


def _contenu(m: dict) -> str:
    if m.get("on_main_ratio") is None:
        chiffres = ("aucun changement significatif "
                    f"({m.get('lignes_triviales', 0)} ligne(s) triviale(s))")
    elif m["mesure"] == "suppressions":
        chiffres = (f"{m['lignes_supprimees_absentes']}/{m['lignes_supprimees']} "
                    "lignes supprimees absentes de main "
                    f"({m['on_main_ratio']:.3f})")
    else:
        chiffres = (f"{m['lignes_presentes']}/{m['lignes_totales']} lignes ajoutees "
                    f"deja sur main ({m['on_main_ratio']:.3f})")
    return (f"{chiffres}, {m.get('commits_ahead')} commit(s) d'avance, "
            f"{m.get('files_changed')} fichier(s)")


def _pr_txt(p: dict) -> str:
    return f"PR #{p['numero']} ({p['ancre']})"


def _contexte_pr(m: dict, livrant: Sequence[dict] = ()) -> str:
    """Ce que disent les ancres PR, en une proposition.

    ``livrant`` : les PR fusionnees qui livrent exactement cette tete dans
    ``main`` ; elles ne sont pas repechees comme « autre » PR.
    """
    if m.get("erreur_pr"):
        return f"ancre PR en erreur : {m['erreur_pr']}"
    if not m.get("ancres_pr_mesurees"):
        return "ancres PR non mesurees"
    prs = m.get("prs") or []
    fermee = [p for p in prs if p["state"] == "closed" and not p["merged_at"]]
    autre = [p for p in prs if p["merged_at"] and p not in livrant]
    bouts = []
    if fermee:
        bouts.append(f"{_pr_txt(fermee[0])} fermee sans fusion")
    for p in autre[:2]:
        cible = m.get("main_court") or m.get("main")
        if p.get("base_ref") != cible:
            bouts.append(f"{_pr_txt(p)} fusionnee dans {p.get('base_ref')}, pas {cible}")
        elif p.get("merge_commit_sha") and p.get("merge_sur_main") is False:
            bouts.append(f"{_pr_txt(p)} fusionnee dans {cible} mais commit de fusion "
                         f"{p['merge_commit_sha'][:10]} absent de {cible}")
        elif p.get("head_sha") != m["sha"]:
            bouts.append(f"{_pr_txt(p)} fusionnee a une autre tete "
                         f"({(p.get('head_sha') or '?')[:10]})")
    return " ; ".join(bouts) or "aucune PR (ancres 2, 3 et 4a mesurees)"


def jeton(m: dict, date: str, tranche: str) -> tuple[str, str]:
    """(jeton, preuve) d'une ligne mesuree. Fonction pure : ``m`` porte les
    mesures, la decision ne lit rien d'autre."""
    branche = m["branch"]

    def rendre(nom: str, preuve: str) -> tuple[str, str]:
        return f"{nom}_{date}_{tranche}", preuve

    if not m.get("objet_local"):
        if m.get("sur_remote") is False:
            return (f"vanished_{date}_{tranche}_attrition",
                    "absente du remote a la mesure et objet indisponible : non lue ; "
                    "sha conserve comme ancre de restauration")
        return rendre("arbitration_pending", "objet absent localement : lecture non faite")

    contenu = _contenu(m)
    cible = m.get("main_court") or m.get("main")
    prs = list(m.get("prs") or [])
    if m.get("pr_nommee"):
        prs.append(m["pr_nommee"])
    ouverte = [p for p in prs if p.get("state") == "open"]
    # « livree » exige la preuve du CONTENU : le commit de fusion de la PR est
    # ancetre de main. Une PR fusionnee dans une base pilote ne livre pas main
    # (tranche 6, 9 refs restaurees) -- le sha de tete seul ne suffit pas.
    livrant = [p for p in prs if p.get("merged_at")
               and p.get("head_sha") == m["sha"]
               and p.get("base_ref") == cible
               and p.get("merge_sur_main") is True]

    pr_txt = _contexte_pr(m, livrant)
    if est_preservation(branche):
        return rendre(
            "keep",
            f"ref de preservation (prefixe backup/ ou preserve/), pas du travail "
            "parque -- scripts/coordination/claims_sans_avancee.py, "
            f"PREFIXES_PRESERVATION ; lecture quand meme : {contenu} ; {pr_txt}")
    if m.get("a1_ancetre"):
        return rendre("delivered", f"tete ancetre de {m.get('main')} (ancre 1) ; {contenu}")
    if ouverte:
        return rendre("keep", f"{_pr_txt(ouverte[0])} ouverte : travail en cours")
    if livrant:
        return rendre("delivered",
                      f"{_pr_txt(livrant[0])} fusionnee le "
                      f"{livrant[0]['merged_at'][:10]} dans {cible}, "
                      "tete = sha de la ligne, commit de fusion "
                      f"{(livrant[0].get('merge_commit_sha') or '?')[:10]} ancetre de {cible}")
    if motif_temoin(branche):
        return rendre(
            "arbitration_pending",
            f"nom de temoin ou de controle ({motif_temoin(branche)}) : la suppression "
            f"est la decision du proprietaire du gate, pas de la lecture ; {contenu}")
    if m.get("erreur_pr"):
        return rendre("arbitration_pending",
                      f"{contenu} ; lecture incomplete : {m['erreur_pr']}")
    if not m.get("ancres_pr_mesurees"):
        return rendre("arbitration_pending",
                      f"{contenu} ; ancres PR non mesurees : le jeton n'est pas concluant")

    ratio = m.get("on_main_ratio")
    sujets = (m.get("sujets_presents", 0) >= 1 and m.get("sujets_absents", 0) == 0)
    distant = "" if m.get("sur_remote", True) else " ; absente du remote"
    if ratio is not None and ratio >= SEUIL_LIVRE:
        return rendre("superseded",
                      f"contenu deja sur main : {contenu} ; {pr_txt}{distant}")
    if sujets and ratio is not None and ratio >= SEUIL_SUJET:
        return rendre("superseded",
                      f"sujets des {m['sujets_presents']} commit(s) sur main (ancre 4b) "
                      f"et {contenu} ; {pr_txt}{distant}")
    sujet_txt = ""
    if sujets:
        sujet_txt = " ; sujets des commits sur main mais contenu divergent (ancre 4b)"
    return rendre("arbitration_pending",
                  f"delta non livre : {contenu} ; {pr_txt}{sujet_txt}{distant}")


# ------------------------------------------------------- JSON des verdicts

# noms canoniques : un jeton ecrit ``<nom>_<date>_<tranche>``, et ``vanished``
# porte en plus ``_attrition``
NOMS_JETONS = ("keep", "delivered", "superseded", "arbitration_pending", "vanished")


def nom_du_jeton(jeton_ecrit: str) -> str:
    for nom in NOMS_JETONS:
        if jeton_ecrit == nom or jeton_ecrit.startswith(nom + "_"):
            return nom
    return jeton_ecrit


def ligne_verdict(m: dict) -> dict:
    """Une ligne mesuree, au format compact du JSON de verdicts."""
    return {
        "branch": m["branch"],
        "sha": m["sha"],
        "ancetre_de_main": bool(m.get("a1_ancetre")),
        "commits_ahead": m.get("commits_ahead"),
        "files_changed": m.get("files_changed"),
        "added": m.get("lignes_totales"),
        "deleted": m.get("lignes_supprimees"),
        "on_main_ratio": m.get("on_main_ratio"),
        "sujets_presents": m.get("sujets_presents"),
        "sujets_absents": m.get("sujets_absents"),
        "sur_remote": m.get("sur_remote"),
        "prs": [{"numero": p.get("numero"), "state": p.get("state"),
                 "base_ref": p.get("base_ref"),
                 "merge_sur_main": p.get("merge_sur_main")}
                for p in (m.get("prs") or [])],
        "verdict": nom_du_jeton(m["verdict"]),
        "note": m["preuve"],
    }


def bloc_verdicts(document: dict, *, lane: str, population: str) -> dict:
    """Le bloc d'une lecture pour ``branch-cleanup-manifest.verdicts.json``."""
    mesures = document["branches"]
    compte: dict[str, int] = {}
    for m in mesures:
        k = nom_du_jeton(m["verdict"])
        compte[k] = compte.get(k, 0) + 1
    return {
        "_doc": (
            "Preuve chiffree d une lecture L576 du manifeste de branches "
            "(issue #14238), faite par scripts/ci/measure_branch_cleanup_l576.py. "
            "Champs numeriques : added / deleted = lignes significatives ajoutees / "
            "supprimees par la branche contre sa base de merge ; on_main_ratio = part "
            "des ajouts deja sur main, compte LIGNE ENTIERE EGALE (indentation "
            "ignoree), ou, pour une branche qui ne fait que supprimer, part des "
            "suppressions deja faites ; sujets_* = ancre 4b (sujet egal sur main, ou "
            "suivi du suffixe de squash (#N)) ; prs = les PR des ancres 2 et 3, avec "
            "merge_sur_main = preuve que leur commit de fusion est ancetre de main ; "
            "note = la preuve versee au manifeste. Fail-CLOSED : arbitration_pending "
            "documente un delta mesure non livre, il n autorise aucune suppression."),
        "_measured_at": document["_mesure_le"],
        "_measured_against": document["_main"],
        "_lane": lane,
        "_organe": "scripts/ci/measure_branch_cleanup_l576.py",
        "_filtre_note": document["_filtre_note"],
        "_population": population,
        "_seuils": document["_seuils"],
        "compte": compte,
        "branches": [ligne_verdict(m) for m in mesures],
    }


def verser_verdicts(chemin: Path, bloc: str, contenu: dict) -> str:
    """Cree ou remplace la cle ``bloc`` du JSON de verdicts ; renvoie ce qu'il a fait.

    Le reste du fichier reste byte-identique, a une condition verifiee : le
    fichier survit tel quel a un aller-retour ``json`` (indentation 2). Sinon
    l'ecriture est refusee -- reecrire tout un fichier de preuves pour un bloc
    n'est pas un versement.
    """
    document: object = {}
    if chemin.exists():
        brut = chemin.read_text(encoding="utf-8")
        if brut.strip():
            document = json.loads(brut)
        if json.dumps(document, ensure_ascii=False, indent=2) + "\n" != brut:
            raise RuntimeError(
                f"{chemin.name} n est pas au format canonique (indentation 2) : "
                "versement refuse, le reste du fichier serait reecrit")
    if not isinstance(document, dict):
        raise RuntimeError(f"{chemin.name} n est pas un objet JSON : versement refuse")
    action = "remplace" if bloc in document else "cree"
    document[bloc] = contenu
    chemin.write_text(json.dumps(document, ensure_ascii=False, indent=2) + "\n",
                      encoding="utf-8", newline="\n")
    return action


# ------------------------------------------------------------------- mesurer


def mesurer(branche: str, sha: str, *, depot: Path, main: str, main_sha: str,
            date: str, tranche: str, repo: str = "", sujets_main: Sequence[str] = (),
            tetes_distantes: set[str] | None = None, run: Execution | None = None
            ) -> dict:
    """Les quatre ancres d'une ligne, puis son jeton et sa preuve.

    ``run`` nul : les ancres 2, 3 et 4a ne sont pas mesurees, et le jeton ne
    peut alors etre ni ``superseded`` ni ``delivered`` par PR (fail-CLOSED).
    """
    m: dict[str, object] = {
        "branch": branche, "sha": sha, "main": main,
        # le nom de branche que l'API rend pour la base d'une PR : ``main``, pas
        # ``origin/main``
        "main_court": main.rsplit("/", 1)[-1],
        "main_sha": main_sha,
        "sur_remote": None if tetes_distantes is None else branche in tetes_distantes,
        "prs": [], "pr_nommee": None, "erreur_pr": None,
        "ancres_pr_mesurees": False,
    }
    if not objet_local(sha, depot):
        m["objet_local"] = False
        m["verdict"], m["preuve"] = jeton(m, date, tranche)
        return m
    m["objet_local"] = True
    m["a1_ancetre"] = est_ancetre(sha, main, depot)
    m["commits_ahead"], m["files_changed"] = avance(sha, main, depot)
    m.update(contenu_sur_main(sha, main, depot))
    sujets = sujets_de_la_branche(sha, main, depot)
    m["sujets_presents"], m["sujets_absents"] = sujets_sur_main(sujets, sujets_main)

    if run is not None:
        erreurs: list[str] = []
        prs: list[dict] = []
        liste, erreur = prs_du_commit(sha, repo, run)
        prs += liste
        erreurs += [erreur] if erreur else []
        liste, erreur = prs_de_branche(branche, repo, run)
        prs += liste
        erreurs += [erreur] if erreur else []
        numero = numero_echafaudage(branche)
        if numero is not None:
            nommee, erreur = pr_nommee(numero, run)
            m["pr_nommee"] = nommee
            erreurs += [erreur] if erreur else []
        m["prs"] = prs
        # la PR nommee (ancre 4a) recoit la meme preuve de livraison que les
        # autres : sans ce calcul, ``delivered`` ne pouvait jamais venir d'elle
        # et sa preuve se taisait sur le commit de fusion.
        for p in prs + ([m["pr_nommee"]] if m.get("pr_nommee") else []):
            p["merge_sur_main"] = None
            fusion = p.get("merge_commit_sha")
            if p.get("merged_at") and fusion:
                p["merge_sur_main"] = (objet_local(fusion, depot)
                                       and est_ancetre(fusion, main, depot))
        m["erreur_pr"] = " ; ".join(erreurs) or None
        m["ancres_pr_mesurees"] = m["erreur_pr"] is None
    m["verdict"], m["preuve"] = jeton(m, date, tranche)
    return m


# ------------------------------------------------------------------- manifeste


def lire_manifeste(chemin: Path) -> tuple[bytes, list[bytes], bool]:
    """(entete, lignes de donnees, saut de ligne final) du manifeste gzip."""
    with gzip.open(chemin, "rb") as f:
        brut = f.read()
    fin = brut.endswith(b"\n")
    lignes = brut.split(b"\n")
    if fin:
        lignes = lignes[:-1]
    return lignes[0], [x for x in lignes[1:] if x], fin


def ecrire_manifeste(chemin: Path, entete: bytes, lignes: list[bytes],
                     fin: bool = True) -> None:
    """Reecrit le manifeste de facon deterministe (pas de date ni de nom)."""
    brut = b"\n".join([entete, *lignes]) + (b"\n" if fin else b"")
    with open(chemin, "wb") as f:
        with gzip.GzipFile(fileobj=f, mode="wb", mtime=0) as g:
            g.write(brut)


def cles(lignes: list[bytes]) -> list[tuple[bytes, bytes]]:
    return [tuple(x.split(b"\t")[:2]) for x in lignes]


def verser(lignes: list[bytes], jetons: dict[tuple[str, str], tuple[str, str]]
           ) -> tuple[list[bytes], dict[str, int]]:
    """Remplace la NOTE (colonne 6) des lignes mesurees, et rien d'autre.

    Les colonnes 1 a 5 restent byte-identiques -- c'est la regle d'une passe
    sur les notes (README du manifeste) : le sha est l'ancre de restauration.
    """
    sorties: list[bytes] = []
    stats = {"remplacees": 0, "intactes": 0, "sans_ligne": 0}
    vues: set[tuple[str, str]] = set()
    for ligne in lignes:
        colonnes = ligne.split(b"\t")
        cle = None
        if len(colonnes) == 6:
            cle = (colonnes[0].decode("utf-8", "replace"),
                   colonnes[1].decode("ascii", "replace"))
        if cle is not None and cle in jetons:
            nom, preuve = jetons[cle]
            colonnes[5] = f"{nom} -- {preuve}".encode("utf-8")
            sorties.append(b"\t".join(colonnes))
            stats["remplacees"] += 1
            vues.add(cle)
        else:
            sorties.append(ligne)
            stats["intactes"] += 1
    stats["sans_ligne"] = len(set(jetons) - vues)
    return sorties, stats


def _tetes_distantes(depot: Path, fichier: Path | None) -> tuple[set[str], int]:
    if fichier is not None:
        brut = fichier.read_text(encoding="utf-8")
    else:
        brut = _git(depot, "ls-remote", "--heads", "origin").decode("utf-8", "replace")
    noms = {x.split("refs/heads/", 1)[1] for x in brut.splitlines()
            if "refs/heads/" in x}
    return noms, len(brut.splitlines())


def main(argv: list[str] | None = None) -> int:
    p = argparse.ArgumentParser(
        description="Lecture L576 des lignes de classe C/E du manifeste (#14238).")
    p.add_argument("--repo-dir", default=".", help="checkout du depot (defaut : courant)")
    p.add_argument("--manifest",
                   default="docs/reference/branch-cleanup-manifest.tsv.gz")
    p.add_argument("--filtre-note", default="orphan_no_pr",
                   help="lignes lues : leur note contient ce texte (vide = toutes)")
    p.add_argument("--out-json", required=True, help="preuves mesurees a ecrire")
    p.add_argument("--from-json", default=None,
                   help="reutiliser une lecture deja faite (pas d'appel reseau)")
    p.add_argument("--apply", action="store_true",
                   help="verser les jetons au manifeste local")
    p.add_argument("--main", default="origin/main")
    p.add_argument("--repo", default="jsboige/CoursIA")
    p.add_argument("--tranche", default="tranche7")
    p.add_argument("--date", default=None, help="date du jeton (defaut : UTC du jour)")
    p.add_argument("--limit", type=int, default=0, help="borne le lot (0 = tout)")
    p.add_argument("--skip", type=int, default=0,
                   help="saute les N premieres lignes (lots successifs)")
    p.add_argument("--offline", action="store_true",
                   help="pas d'appel reseau : ancres PR non mesurees")
    p.add_argument("--heads-file", default=None,
                   help="sortie de `git ls-remote --heads origin` deja faite")
    p.add_argument("--verdicts-json", default=None,
                   help="JSON des verdicts a mettre a jour (requiert --bloc et --lane)")
    p.add_argument("--bloc", default=None,
                   help="nom du bloc ecrit dans --verdicts-json")
    p.add_argument("--lane", default="", help="lane a inscrire dans le bloc")
    p.add_argument("--population", default="",
                   help="la population lue, en clair, a inscrire dans le bloc")
    args = p.parse_args(argv)
    if args.verdicts_json and not (args.bloc and args.lane):
        p.error("--verdicts-json requiert --bloc et --lane")

    depot = Path(args.repo_dir).resolve()
    date = args.date or datetime.now(timezone.utc).date().isoformat()
    entete, lignes, fin = lire_manifeste(depot / args.manifest)

    def _visee(ligne: bytes) -> bool:
        colonnes = ligne.split(b"\t")
        return len(colonnes) == 6 and (
            not args.filtre_note
            or args.filtre_note.encode("utf-8") in colonnes[5])

    cibles = [ligne for ligne in lignes if _visee(ligne)]
    if args.skip:
        cibles = cibles[args.skip:]
    if args.limit:
        cibles = cibles[:args.limit]

    if args.from_json:
        document = json.loads(Path(args.from_json).read_text(encoding="utf-8"))
        mesures = document["branches"]
    else:
        main_sha = _git(depot, "rev-parse", args.main).decode("ascii").strip()
        sujets_main = _git(depot, "log", "--no-merges", "--format=%s", args.main
                           ).decode("utf-8", "replace").splitlines()
        tetes, n_tetes = _tetes_distantes(depot,
                                          Path(args.heads_file) if args.heads_file else None)
        run = None if args.offline else executer
        mesures = []
        for i, ligne in enumerate(cibles, 1):
            colonnes = ligne.split(b"\t")
            m = mesurer(colonnes[0].decode("utf-8"), colonnes[1].decode("ascii"),
                        depot=depot, main=args.main, main_sha=main_sha, date=date,
                        tranche=args.tranche, repo=args.repo, sujets_main=sujets_main,
                        tetes_distantes=tetes, run=run)
            mesures.append(m)
            print(f"[{i:3d}/{len(cibles)}] {nom_du_jeton(m['verdict']):20s} "
                  f"{m['branch']}", file=sys.stderr)
        compte: dict[str, int] = {}
        for m in mesures:
            k = nom_du_jeton(m["verdict"])
            compte[k] = compte.get(k, 0) + 1
        document = {
            "_doc": ("Lecture L576 (#14238) : quatre ancres mesurees en lecture "
                     "seule. on_main_ratio ne pese que les lignes significatives "
                     "(>= 8 caracteres) ; une branche qui ne supprime rien se lit "
                     "sur ses ajouts, une branche qui ne fait que supprimer sur ses "
                     "suppressions. Jetons de la grammaire du README du manifeste."),
            "_mesure_le": date,
            "_tranche": args.tranche,
            "_main": main_sha,
            "_filtre_note": args.filtre_note,
            "_tetes_distantes": n_tetes,
            "_seuils": {"livre": SEUIL_LIVRE, "avec_sujets": SEUIL_SUJET,
                        "ligne": LONGUEUR_LIGNE, "sujet": LONGUEUR_SUJET},
            "_prefixes_preservation": list(PREFIXES_PRESERVATION),
            "compte": compte,
            "branches": mesures,
        }
    Path(args.out_json).write_text(
        json.dumps(document, ensure_ascii=False, indent=1) + "\n",
        encoding="utf-8", newline="\n")
    print(json.dumps(document["compte"], ensure_ascii=False))

    if args.verdicts_json:
        contenu = bloc_verdicts(document, lane=args.lane, population=args.population)
        action = verser_verdicts(Path(args.verdicts_json), args.bloc, contenu)
        print(json.dumps({"bloc": args.bloc, "action": action,
                          "branches": len(contenu["branches"])}, ensure_ascii=False))

    if not args.apply:
        return 0
    jetons = {(m["branch"], m["sha"]): (m["verdict"], m["preuve"]) for m in mesures}
    sorties, stats = verser(lignes, jetons)
    if cles(sorties) != cles(lignes):
        print("REFUS : l'union des cles change -- manifeste non reecrit", file=sys.stderr)
        return 1
    if any(x.count(b"\t") != 5 for x in sorties):
        print("REFUS : une ligne n'a pas 6 colonnes -- manifeste non reecrit",
              file=sys.stderr)
        return 1
    ecrire_manifeste(depot / args.manifest, entete, sorties, fin)
    print(json.dumps(stats, ensure_ascii=False))
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except (RuntimeError, OSError, ValueError, KeyError) as exc:
        print(f"LECTURE INCOMPLETE : {exc}", file=sys.stderr)
        sys.exit(1)
