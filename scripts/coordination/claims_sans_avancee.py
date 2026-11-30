#!/usr/bin/env python3
"""Claims tenus sans avancee, et travail parque en branche distante.

Mandat du mainteneur (2026-11-30) : « Si une issue est reclamee depuis plus de
2 cycles, sans avancer, un message devrait etre envoye [...] pour demander a la
lane autrice si elle n'a pas parquee sans le vouloir le travail en cours. [...]
on n'a toujours pas beaucoup de visibilite sur tout le travail entame, et
parque en local ou dans une branche en ligne. »

Cet organe MESURE, il n'envoie rien. Il ne commente pas, ne pousse pas, ne
poste pas. Les messages sont rediges par le secretaire ou le coordinateur a
partir de sa sortie.

Deux sections, deux sous-commandes :

``claims``
    Les claims ``[CLAIMED]`` tenus depuis plus de ``--cycles`` cycles
    (``--cycle-heures`` heures par cycle, 2 x 4 h par defaut, la convention de
    ``scripts/diagnostic/check-degraded-escalations.py``) SANS avancee depuis
    le claim. Seule une PR compte comme avancee : une PR creee apres le
    debut du claim et qui cite l'issue (``#N`` dans le titre,
    ``Closes|Fixes|Resolves #N`` ou ``Part of #N`` dans le corps). Un
    marqueur n'est jamais une avancee (mode d'echec B1 de l'analyse du tapis
    du 30/11 : chaque proxy de service a fini par rajeunir la cle). L'age
    court depuis le DEBUT de la chaine de la lane : un ``[CLAIMED-AMEND]`` qui
    ne fait que redire le perimetre ne remet pas le compteur a zero ; seul un
    ``[RELEASED]`` ou un ``[DELIVERED]`` qui ferme la chaine, suivi d'un
    nouveau claim, en ouvre une autre.

    La grammaire des marqueurs n'est pas reecrite : elle est importee de
    ``scripts/coordination/claim_grammar.py`` (``_sort_events`` +
    ``compute_active_claims``), qui est l'egal byte-a-byte de
    ``scripts/check_lane_claim.py`` et le pire par ``test_claim_grammar.py``.

``branches``
    Les branches distantes ``origin/*`` ou du travail est parque sans PR :
    aucune PR ne les a jamais eues pour tete, leur pointe n'est pas un
    ancetre de ``origin/main``, et leur commit de tete date de moins de
    ``--jours`` jours. ``backup/`` et ``preserve/`` sont des refs de
    preservation, pas du travail : comptees a part, jamais listees.

Une lane partage le login ``jsboige`` : une PR ne s'attribue pas par auteur.
L'attribution se lit sur le trailer ``Lane:`` ou le tag ``Grain: ... lane`` du
corps ; a defaut, une PR qui cite l'issue compte comme avancee et la sortie
le dit (``attribution: "issue-niveau"``).

Usage ::

    python scripts/coordination/claims_sans_avancee.py claims [N ...] [--json]
    python scripts/coordination/claims_sans_avancee.py branches [--json]
    python scripts/coordination/claims_sans_avancee.py tout [--json]

Sorties ``claims`` : 0 aucun claim sans avancee ; 3 au moins un ; 1 lecture
incomplete (jamais une liste vide presentee comme propre) ; 2 usage.
Sorties ``branches`` : 0 toujours (section d'avis) ; 1 git/gh en echec.
"""
from __future__ import annotations

import argparse
import json
import os
import re
import subprocess
import sys
from datetime import datetime, timezone
from pathlib import Path
from typing import Callable

RACINE = Path(__file__).resolve().parents[2]
DEPOT = "jsboige/CoursIA"

SEUIL_DEFAUT_CYCLES = 2
SEUIL_DEFAUT_HEURES_CYCLE = 4.0

#: Commentaires lus par issue dans la lecture groupee. La queue du fil porte
#: l'activite recente, qui est exactement ce que « sans avancee » mesure ; une
#: issue dont le fil depasse cette queue est SIGNALEE comme tronquee, jamais
#: presentee comme lue en entier.
QUEUE_DEFAUT = 100

#: Issues par requete GraphQL (alias). Mesure du 30/11 : 20 alias x 100 corps
#: tiennent en ~1 s ; au-dela la requete grossit sans gain.
LOT_ISSUES = 20


#: Branches ``origin/*`` qui ne sont jamais du travail parque.
BRANCHES_EXCLUES = frozenset({"origin", "origin/HEAD", "origin/main"})
PREFIXES_PRESERVATION = ("backup/", "preserve/")

_LANE_TRAILER = re.compile(r"(?im)^\s*Lane\s*:\s*(\S+)")
_LANE_GRAIN = re.compile(r"(?im)^\s*Grain\s*:.*?\blane\s+([^\s,;)\]]+)")
_ISSUE_TITRE = re.compile(r"#(\d{1,7})")
_ISSUE_FERMETURE = re.compile(
    r"(?i)\b(?:closes|fixes|resolves|part\s+of)\s*:?\s*#(\d{1,7})")
_ISSUE_LIBRE = re.compile(r"(?<!\d)(\d{4,5})(?!\d)")

Run = Callable[[list[str], int], str]
EstAncetre = Callable[[str], bool]
FichiersDifferents = Callable[[str], "int | None"]
LaneDuTip = Callable[[str], "str | None"]


class LectureIncomplete(RuntimeError):
    """Une lecture n'a pas rendu tout ce qu'elle devait : jamais un vide propre."""


# --- outils generaux ---------------------------------------------------------

def maintenant_utc() -> datetime:
    return datetime.now(timezone.utc)


def iso(dt: datetime) -> str:
    return dt.astimezone(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")


def _parse_iso(texte: str | None) -> datetime | None:
    """ISO 8601 en datetime UTC conscient du fuseau, ou None."""
    if not texte:
        return None
    try:
        valeur = datetime.fromisoformat(texte.strip().replace("Z", "+00:00"))
    except ValueError:
        return None
    if valeur.tzinfo is None:
        valeur = valeur.replace(tzinfo=timezone.utc)
    return valeur


def _exec(argv: list[str], timeout: int) -> subprocess.CompletedProcess:
    return subprocess.run(argv, capture_output=True, text=True,
                          encoding="utf-8", timeout=timeout)


def run_defaut(argv: list[str], timeout: int = 120) -> str:
    """Execute et rend stdout ; un code non nul leve ``RuntimeError``."""
    proc = _exec(argv, timeout)
    if proc.returncode != 0:
        detail = (proc.stderr or proc.stdout or "").strip()[:400]
        raise RuntimeError(f"{argv[0]} a echoue (rc={proc.returncode}) : {detail}")
    return proc.stdout


# --- import de la grammaire de claim (jamais reecrite) -----------------------

def _charger_grammaire():
    """Importe ``claim_grammar`` depuis le dossier voisin ou le paquet."""
    if str(Path(__file__).resolve().parent) not in sys.path:
        sys.path.insert(0, str(Path(__file__).resolve().parent))
    try:
        import claim_grammar  # noqa: PLC0415
    except ImportError:
        from coordination import claim_grammar  # noqa: PLC0415
    return claim_grammar


# --- section claims : lecture ------------------------------------------------

_REQUETE = ("query($owner:String!,$name:String!)"
            "{repository(owner:$owner,name:$name){%s}}")


def _alias_issue(numero: int, queue: int) -> str:
    return (f"i{numero}: issue(number:{numero}){{number title state createdAt "
            f"comments(last:{queue}){{totalCount nodes{{createdAt "
            f"author{{login}} body url}}}}}}")


def lire_issues_gh(numeros: list[int], queue: int = QUEUE_DEFAUT,
                   run: Run = run_defaut, lot: int = LOT_ISSUES,
                   depot: str = DEPOT) -> dict[int, dict]:
    """Les issues nommees, avec la QUEUE de leur fil (lecture groupee).

    Rend ``{numero: issue}``. Chaque numero demande sort avec une entree : une
    issue absente de la reponse rend la lecture INCOMPLETE (fail-CLOSED) --
    une issue disparue du lot deviendrait un claim invisible, donc un faux
    « propre ».
    """
    if not numeros:
        return {}
    owner, name = depot.split("/")
    issues: dict[int, dict] = {}
    for debut in range(0, len(numeros), lot):
        tranche = numeros[debut:debut + lot]
        alias = " ".join(_alias_issue(n, queue) for n in tranche)
        argv = ["gh", "api", "graphql", "-f", f"query={_REQUETE % alias}",
                "-f", f"owner={owner}", "-f", f"name={name}"]
        sortie = run(argv, 120)
        try:
            brut = json.loads(sortie)
        except json.JSONDecodeError as exc:
            raise LectureIncomplete(f"reponse GraphQL illisible : {exc}") from exc
        if brut.get("errors"):
            raise LectureIncomplete(f"GraphQL errors : {brut['errors']}")
        depot_lu = (brut.get("data") or {}).get("repository") or {}
        manquants = [n for n in tranche if depot_lu.get(f"i{n}") is None]
        if manquants:
            raise LectureIncomplete(f"issues absentes de la reponse : {manquants}")
        for numero in tranche:
            node = depot_lu[f"i{numero}"]
            fil = node.get("comments") or {}
            noeuds = fil.get("nodes") or []
            total = fil.get("totalCount")
            issue = {
                "number": int(node.get("number") or numero),
                "title": node.get("title") or "",
                "state": node.get("state") or "",
                "createdAt": node.get("createdAt") or "",
                "comments": [
                    {
                        "body": c.get("body") or "",
                        "createdAt": c.get("createdAt") or "",
                        "author": {"login": ((c.get("author") or {}).get("login"))},
                        "url": c.get("url") or "",
                    }
                    for c in noeuds
                ],
            }
            if isinstance(total, int) and total > len(noeuds):
                issue["tronque"] = True
            issues[numero] = issue
    return issues


def lire_numeros_ouverts(run: Run = run_defaut, depot: str = DEPOT,
                         limite: int = 5000) -> list[int]:
    """Les numeros des issues ouvertes, en un appel."""
    argv = ["gh", "issue", "list", "-R", depot, "--state", "open",
            "--limit", str(limite), "--json", "number,title,labels,createdAt,updatedAt"]
    sortie = run(argv, 120)
    try:
        brut = json.loads(sortie)
    except json.JSONDecodeError as exc:
        raise LectureIncomplete(f"liste des issues illisible : {exc}") from exc
    if not isinstance(brut, list):
        raise LectureIncomplete("liste des issues : forme inattendue")
    return sorted(int(x["number"]) for x in brut if x.get("number"))


#: References croisees lues par issue (cote issue, pas cote PR). Un claim
#: parque sur une EPIC a souvent des dizaines de PRs qui la citent ; la queue
#: porte les plus recentes, seules utiles a « avancee depuis le claim ».
REFERENCES_DERNIER = 60
LOT_REFERENCES = 15
#: Echelons de repli : un lot trop lourd rend 504 (mesure du 30/11 : 15 issues
#: x 60 references avec leurs corps). On coupe le lot, jamais la lecture.
ECHELONS_REFERENCES = ((LOT_REFERENCES, REFERENCES_DERNIER), (8, 40), (4, 30), (1, 30))
_TRANSITOIRE_RE = re.compile(
    r"\b50[24]\b|Bad Gateway|Gateway Time-?out|timed out|timeout",
    re.IGNORECASE)

_ALIAS_REFERENCES = (
    "i{n}: issue(number:{n}){{timelineItems(last:{k},itemTypes:[CROSS_REFERENCED_EVENT])"
    "{{totalCount nodes{{... on CrossReferencedEvent{{createdAt willCloseTarget source"
    "{{... on PullRequest{{number title body createdAt state}} ... on Issue{{number}}}}"
    "}}}}}}}}")


def _est_transitoire(exc: BaseException) -> bool:
    return bool(_TRANSITOIRE_RE.search(str(exc)))


def lire_references_pr(numeros: list[int], run: Run = run_defaut, depot: str = DEPOT,
                       echelons: tuple = ECHELONS_REFERENCES
                       ) -> tuple[list[dict], list[int]]:
    """Les PRs qui citent chaque issue nommee, lues par la timeline de l'issue.

    Rend ``(prs, issues_tronquees)``. Un scan de TOUTES les PRs du depot coute
    des minutes et des dizaines de Mo de corps ; la timeline croisee rend les
    memes PRs (celles qui mentionnent ``#N``) par lots, et la regle exacte du
    mandat (titre, ``Closes|Fixes|Resolves``/``Part of``) s'applique ensuite
    sur le titre et le corps. Une issue dont la timeline depasse la queue lue
    est rendue dans la liste des tronquees : jamais une lecture partielle
    presentee comme entiere.

    Un 502/504 est TRANSITOIRE ou un lot trop lourd : le lot est coupe a
    l'echelon suivant, jusqu'a l'issue seule (relue une fois). L'echec au
    dernier echelon est une lecture incomplete, pas un « aucune PR ».
    """
    if not numeros:
        return [], []
    owner, name = depot.split("/")
    prs: list[dict] = []
    vus: set[int] = set()
    tronquees: list[int] = []

    def requete(tranche: list[int], dernier: int) -> None:
        alias = " ".join(_ALIAS_REFERENCES.format(n=n, k=dernier) for n in tranche)
        argv = ["gh", "api", "graphql", "-f", f"query={_REQUETE % alias}",
                "-f", f"owner={owner}", "-f", f"name={name}"]
        sortie = run(argv, 180)
        try:
            brut = json.loads(sortie)
        except json.JSONDecodeError as exc:
            raise LectureIncomplete(f"reponse GraphQL illisible : {exc}") from exc
        if brut.get("errors"):
            raise LectureIncomplete(f"GraphQL errors : {brut['errors']}")
        depot_lu = (brut.get("data") or {}).get("repository") or {}
        manquants = [n for n in tranche if depot_lu.get(f"i{n}") is None]
        if manquants:
            raise LectureIncomplete(f"issues absentes de la reponse : {manquants}")
        for numero in tranche:
            timeline = depot_lu[f"i{numero}"].get("timelineItems") or {}
            noeuds = timeline.get("nodes") or []
            total = timeline.get("totalCount")
            if isinstance(total, int) and total > len(noeuds):
                tronquees.append(numero)
            for noeud in noeuds:
                source = (noeud or {}).get("source") or {}
                if "title" not in source:
                    continue  # reference issue -> issue, pas une PR
                cle = source.get("number")
                if cle in vus:
                    continue
                vus.add(cle)
                prs.append({
                    "number": cle,
                    "title": source.get("title") or "",
                    "body": source.get("body") or "",
                    "createdAt": source.get("createdAt") or "",
                    "state": source.get("state") or "",
                    "cite": numero,
                })

    def lot(tranche: list[int], echelon: int = 0) -> None:
        taille, dernier = echelons[echelon]
        for debut in range(0, len(tranche), taille):
            part = tranche[debut:debut + taille]
            try:
                requete(part, dernier)
            except (RuntimeError, OSError, subprocess.SubprocessError) as exc:
                dernier_echelon = echelon + 1 >= len(echelons)
                if not _est_transitoire(exc):
                    raise
                if dernier_echelon:
                    if len(part) > 1:
                        for seul in part:
                            lot([seul], echelon)
                        continue
                    try:
                        requete(part, dernier)  # une issue seule : relue une fois
                        continue
                    except (RuntimeError, OSError, subprocess.SubprocessError) as exc2:
                        raise LectureIncomplete(
                            f"timeline de #{part[0]} illisible : {exc2}") from exc2
                lot(part, echelon + 1)

    lot(list(numeros))
    return prs, sorted(set(tronquees))


# --- section claims : analyse (pure) -----------------------------------------

def issues_citees(pr: dict) -> set[int]:
    """Les numeros d'issue qu'une PR cite (titre large, corps fermant)."""
    vus: set[int] = set()
    for m in _ISSUE_TITRE.finditer(pr.get("title") or ""):
        vus.add(int(m.group(1)))
    for m in _ISSUE_FERMETURE.finditer(pr.get("body") or ""):
        vus.add(int(m.group(1)))
    return vus


def _attribution_pr(corps: str, lane: str) -> str:
    """``lane-trailer`` si la PR nomme la lane, sinon ``issue-niveau``."""
    for m in _LANE_TRAILER.finditer(corps or ""):
        if m.group(1).strip() == lane:
            return "lane-trailer"
    for m in _LANE_GRAIN.finditer(corps or ""):
        if m.group(1).strip() == lane:
            return "lane-trailer"
    return "issue-niveau"


def _index_prs(prs: list[dict]) -> dict[int, list[dict]]:
    """PRs par issue citee. Une PR lue dans la timeline d'une issue (champ
    ``cite``) ne compte que pour cette issue : la mention croisee est un
    signal de la plateforme, la regle du mandat tranche sur titre et corps."""
    index: dict[int, list[dict]] = {}
    for pr in prs:
        citees = issues_citees(pr)
        if pr.get("cite") is not None:
            citees &= {int(pr["cite"])}
        for numero in citees:
            index.setdefault(numero, []).append(pr)
    return index


def _debuts_de_chaine(grammaire, events: list) -> dict[str, str]:
    """Pour chaque lane active en fin de fil, la date du DEBUT de sa chaine.

    La grammaire n'est pas reecrite : le reducteur ``compute_active_claims``
    est rejoue sur chaque prefixe du fil. Une lane qui devient active ouvre
    sa chaine a cet evenement ; tant qu'elle reste active (amend, override en
    sa faveur, re-claim), la date ne bouge pas ; une fermeture la remet a
    zero. Cout : O(n^2) par fil, n <= QUEUE_DEFAUT.
    """
    debuts: dict[str, str] = {}
    actives_avant: set[str] = set()
    for i in range(len(events)):
        actifs, _ = grammaire.compute_active_claims(events[:i + 1],
                                                    pr_states={})
        actives = set(actifs)
        for lane in actives - actives_avant:
            debuts[lane] = events[i].created_at
        for lane in actives_avant - actives:
            debuts.pop(lane, None)
        actives_avant = actives
    return debuts


def _avancee(events: list, lane: str, numero: int, cree: datetime,
             prs_par_issue: dict[int, list[dict]]) -> dict | None:
    """La derniere PR posterieure a ``cree`` qui cite l'issue, ou None.

    Une PR, et rien d'autre : un marqueur de la lane ne vaut jamais avancee
    (``events`` et ``lane`` restent dans la signature pour l'attribution).
    """
    candidates: list[tuple[datetime, dict]] = []
    for pr in prs_par_issue.get(numero, []):
        quand = _parse_iso(pr.get("createdAt"))
        if quand is None or quand <= cree:
            continue
        candidates.append((quand, {
            "type": "pr",
            "pr": pr.get("number"),
            "titre": pr.get("title") or "",
            "quand": pr.get("createdAt"),
            "attribution": _attribution_pr(pr.get("body") or "", lane),
        }))
    if not candidates:
        return None
    candidates.sort(key=lambda couple: couple[0])
    return candidates[-1][1]


def analyser_claims(issues: list[dict], prs: list[dict], maintenant: datetime,
                    seuil_heures: float,
                    references_tronquees: list[int] | None = None) -> dict:
    """Reduit chaque fil a ses claims actifs et separe stale / avec avancee.

    Pure : aucun appel sortant, aucun etat global mute. C'est la fonction que
    les tests exercent sur des fixtures.
    """
    grammaire = _charger_grammaire()
    index = _index_prs(prs)
    sans: list[dict] = []
    avec: list[dict] = []
    tronques: list[int] = []
    for issue in issues:
        numero = int(issue["number"])
        titre = issue.get("title") or ""
        if issue.get("tronque"):
            tronques.append(numero)
        payload = {"number": numero, "title": titre,
                   "comments": issue.get("comments") or []}
        events = grammaire._sort_events(payload)
        # pr_states={} : un [DELIVERED] ferme, il ne se re-ouvre pas. Une PR
        # livree EST une avancee ; la garder active en v2 la ferait passer
        # pour un claim immobile, ce qui inverserait le verdict.
        actifs, _ = grammaire.compute_active_claims(events, pr_states={})
        debuts = _debuts_de_chaine(grammaire, events) if actifs else {}
        for lane in sorted(actifs):
            evenement = actifs[lane]
            debut = debuts.get(lane, evenement.created_at)
            cree = _parse_iso(debut)
            if cree is None:
                continue
            age = (maintenant - cree).total_seconds() / 3600.0
            if age <= seuil_heures:
                continue
            entree = {
                "issue": numero,
                "titre": titre,
                "lane": lane,
                "marqueur": evenement.marker,
                "claim_created_at": evenement.created_at,
                "chaine_depuis": debut,
                "age_heures": round(age, 2),
                "intent": evenement.intent,
                "url": evenement.url,
            }
            avancee = _avancee(events, lane, numero, cree, index)
            if avancee is None:
                entree["derniere_avancee"] = None
                entree["attribution"] = "aucune"
                sans.append(entree)
            else:
                entree["derniere_avancee"] = avancee
                entree["attribution"] = avancee["attribution"]
                avec.append(entree)
    sans.sort(key=lambda e: (-e["age_heures"], e["issue"]))
    avec.sort(key=lambda e: (-e["age_heures"], e["issue"]))
    par_lane: dict[str, dict[str, int]] = {}
    for entree in sans:
        par_lane.setdefault(entree["lane"], {"sans_avancee": 0, "avec_avancee": 0})
        par_lane[entree["lane"]]["sans_avancee"] += 1
    for entree in avec:
        par_lane.setdefault(entree["lane"], {"sans_avancee": 0, "avec_avancee": 0})
        par_lane[entree["lane"]]["avec_avancee"] += 1
    return {
        "mode": "claims",
        "seuil_heures": seuil_heures,
        "maintenant": iso(maintenant),
        "issues_examinees": len(issues),
        "fils_tronques": tronques,
        "references_tronquees": sorted(references_tronquees or []),
        "anciens_total": len(sans) + len(avec),
        "sans_avancee": len(sans),
        "avec_avancee": len(avec),
        "par_lane": par_lane,
        "claims": sans,
        "claims_avec_avancee": avec,
    }


def texte_claims(resultat: dict, cycles: float, heures_cycle: float) -> str:
    lignes = [
        f"Claims tenus sans avancee -- seuil {resultat['seuil_heures']:.1f} h "
        f"({cycles:g} cycle(s) x {heures_cycle:g} h)",
        f"instant {resultat['maintenant']} - "
        f"{resultat['issues_examinees']} issue(s) examinee(s) - "
        f"{len(resultat['fils_tronques'])} fil(s) tronque(s)",
    ]
    if resultat["fils_tronques"]:
        apercu = ", ".join(f"#{n}" for n in resultat["fils_tronques"][:20])
        lignes.append(f"  fils tronques (queue seule lue) : {apercu}")
    if resultat.get("references_tronquees"):
        apercu = ", ".join(f"#{n}" for n in resultat["references_tronquees"][:20])
        lignes.append(f"  timelines croisees tronquees (queue seule lue) : {apercu}")
    lignes.append("")
    if not resultat["claims"]:
        lignes.append("Aucun claim sans avancee.")
    else:
        lignes.append(
            f"{resultat['sans_avancee']} claim(s) SANS avancee sur "
            f"{len(resultat['par_lane'])} lane(s) ; "
            f"{resultat['avec_avancee']} claim(s) ancien(s) AVEC avancee")
    par_lane: dict[str, list[dict]] = {}
    for entree in resultat["claims"]:
        par_lane.setdefault(entree["lane"], []).append(entree)
    for lane in sorted(par_lane):
        lignes.append("")
        lignes.append(f"{lane} ({len(par_lane[lane])})")
        for e in par_lane[lane]:
            lignes.append(
                f"  #{e['issue']}  {e['age_heures']:.1f} h  "
                f"{e['claim_created_at']}  [{e['marqueur']}]")
            if e["titre"]:
                lignes.append(f"      {e['titre'][:110]}")
            if e["url"]:
                lignes.append(f"      {e['url']}")
    if resultat["avec_avancee"]:
        lignes.append("")
        lignes.append("Claims anciens AVEC avancee (pour visibilite) :")
        for lane in sorted(resultat["par_lane"]):
            compte = resultat["par_lane"][lane]["avec_avancee"]
            if compte:
                lignes.append(f"  {lane} : {compte}")
    return "\n".join(lignes)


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


# --- lecture des fixtures ----------------------------------------------------

def charger_fixture_claims(chemin: Path) -> tuple[list[dict], list[dict]]:
    """``--from-json`` : issues (et PRs) d'un fichier, pour les tests."""
    with chemin.open(encoding="utf-8") as flux:
        brut = json.load(flux)
    if isinstance(brut, list):
        return brut, []
    issues = brut.get("issues") or []
    prs = brut.get("pull_requests") or brut.get("prs") or []
    return issues, prs


# --- commandes ---------------------------------------------------------------

def _commande_claims(args: argparse.Namespace) -> int:
    seuil = float(args.cycles) * float(args.cycle_heures)
    maintenant = maintenant_utc()
    tronquees: list[int] = []
    try:
        if args.from_json:
            issues_brutes, prs = charger_fixture_claims(Path(args.from_json))
            issues = issues_brutes
        else:
            numeros = (list(args.numeros) if args.numeros
                       else lire_numeros_ouverts())
            issues = list(lire_issues_gh(numeros, args.queue).values())
            prs = []
    except (RuntimeError, OSError, subprocess.SubprocessError) as exc:
        print(f"lecture incomplete, aucun verdict : {exc}", file=sys.stderr)
        return 1
    if not args.from_json and issues:
        # Deux passes : la premiere isole les claims candidats, la seconde lit
        # les PRs par la timeline de CES issues seulement. Un scan de toutes
        # les PRs du depot couterait des minutes pour un resultat identique.
        prealable = analyser_claims(issues, [], maintenant, seuil)
        numeros_candidats = sorted({e["issue"] for e in prealable["claims"]})
        if numeros_candidats:
            try:
                prs, tronquees = lire_references_pr(numeros_candidats)
            except (RuntimeError, OSError, subprocess.SubprocessError) as exc:
                print(f"lecture incomplete (PRs), aucun verdict : {exc}",
                      file=sys.stderr)
                return 1
    resultat = analyser_claims(issues, prs, maintenant, seuil, tronquees)
    if args.json:
        print(json.dumps(resultat, ensure_ascii=False, indent=1))
    else:
        print(texte_claims(resultat, args.cycles, args.cycle_heures))
    return 3 if resultat["sans_avancee"] else 0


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


def main(argv: list[str] | None = None) -> int:
    p = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    sous = p.add_subparsers(dest="cmd", required=True)

    c = sous.add_parser("claims", help="claims tenus sans avancee")
    c.add_argument("numeros", nargs="*", type=int,
                   help="issues a examiner (defaut : toutes les ouvertes)")
    c.add_argument("--cycles", type=float, default=SEUIL_DEFAUT_CYCLES)
    c.add_argument("--cycle-heures", type=float, default=SEUIL_DEFAUT_HEURES_CYCLE)
    c.add_argument("--queue", type=int, default=QUEUE_DEFAUT,
                   help="commentaires lus par issue (queue du fil)")
    c.add_argument("--from-json", help="fixture : issues (et PRs), hors ligne")
    c.add_argument("--json", action="store_true")

    b = sous.add_parser("branches", help="travail parque sans PR")
    b.add_argument("--jours", type=int, default=30)
    b.add_argument("--pr-heads-file", help="TSV precalcule headRefName<TAB>state")
    b.add_argument("--racine", default=str(RACINE))
    b.add_argument("--no-fetch", action="store_true")
    b.add_argument("--json", action="store_true")

    t = sous.add_parser("tout", help="les deux sections")
    t.add_argument("--json", action="store_true")
    t.add_argument("--cycles", type=float, default=SEUIL_DEFAUT_CYCLES)
    t.add_argument("--cycle-heures", type=float, default=SEUIL_DEFAUT_HEURES_CYCLE)
    t.add_argument("--jours", type=int, default=30)
    t.add_argument("--pr-heads-file")
    t.add_argument("--racine", default=str(RACINE))
    t.add_argument("--no-fetch", action="store_true")

    args = p.parse_args(argv)
    if args.cmd == "claims":
        return _commande_claims(args)
    if args.cmd == "branches":
        return _commande_branches(args)
    code_claims = _commande_claims(argparse.Namespace(
        numeros=[], cycles=args.cycles, cycle_heures=args.cycle_heures,
        queue=QUEUE_DEFAUT, from_json=None, json=args.json))
    code_branches = _commande_branches(argparse.Namespace(
        jours=args.jours, pr_heads_file=args.pr_heads_file,
        racine=args.racine, no_fetch=args.no_fetch, json=args.json))
    if code_claims == 1 or code_branches == 1:
        return 1
    return 3 if code_claims == 3 else 0


if __name__ == "__main__":
    sys.exit(main())
