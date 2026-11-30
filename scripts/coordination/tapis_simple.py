"""Tapis simple : servir d'abord l'issue qui attend une PR depuis le plus longtemps.

Mandat du mainteneur (30/11, verbatim) : « Le tapis sans fin ça doit être la
plus vieille issue qui n'a pas reçu une PR », « l'issue qui n'a pas eu [de PR]
depuis le plus longtemps en commençant par la plus vieille (2 dimensions de
prio) ».

Deux dimensions, et rien d'autre :

1. la date de la derniere PR recue par l'issue (une PR du depot qui la
   reference, ouverte, fusionnee ou fermee), la plus ancienne d'abord ; une
   issue qui n'a jamais recu de PR passe en tete ;
2. a egalite, la date de creation de l'issue, la plus vieille d'abord.

Un claim, un tirage, un dispatch ou un commentaire ne deplacent rien : seule
une PR fait repartir une issue en queue. C'est ce qui empeche une issue
reclamee mais jamais livree de sortir du tapis.

Une decision datee (Project des decisions, ``planifier``) retient l'issue
jusqu'a sa date ; elle ne donne aucune priorite. Deux exclusions seulement,
portees par des labels : ``candidate-delivered`` (l'urne de cloture, rendue a
part) et ``pause``. Les EPIC restent dans l'ordre, marques ``conteneur`` et
rendus dans une liste a part : leur tour venu, le coordinateur leur decoupe une
issue fille.

Deux sources de dates de PR, dont on garde la plus recente :

- les references croisees de l'issue (``timelineItems``), lues pour la seule
  tete de file ;
- le balayage des PR creees depuis ``FENETRE_SCAN_J`` jours, titre et corps :
  GitHub ne cree aucune reference croisee pour un ``#N`` du seul titre (la
  convention ``Type(scope,#N)`` du depot) ni pour un ``#N`` entre backticks
  (mesure du 30/11 : #29240, livree par #29417, sans reference croisee).

Cout reseau : une liste en bloc des issues ouvertes, le balayage des PR
recentes, puis la lecture des references de la seule tete de file, par lots
GraphQL. Une lecture reste valable
tant que l'issue n'a pas bouge (``updatedAt``) et pendant au plus
``FRAICHEUR_H`` heures.

Usage ::

    python scripts/coordination/tapis_simple.py tirer [--n 60] [--conteneurs 10] [--json]

Sorties : 0 tirage rendu ; 1 lecture en bloc impossible ; 2 usage.
"""
from __future__ import annotations

import argparse
import json
import os
import re
import subprocess
import sys
from collections.abc import Callable
from datetime import datetime, timedelta, timezone
from pathlib import Path

DEPOT = "jsboige/CoursIA"
LABELS_URNE = {"candidate-delivered"}
LABELS_PAUSE = {"pause"}
CONTENEUR_RE = re.compile(r"\b(EPIC|Epic|epic|umbrella|Umbrella|Tracker|parapluie)\b")
LOT = 25
PR_LUES = 30
FRAICHEUR_H = 24
FENETRE_SCAN_J = 14
REF_RE = re.compile(r"#(\d{2,6})\b")

LirePRs = Callable[[list[int]], "dict[int, list[str]] | None"]


def maintenant_iso() -> str:
    return datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")


def store_dir() -> Path:
    if os.environ.get("TAPIS_SIMPLE_DIR"):
        return Path(os.environ["TAPIS_SIMPLE_DIR"])
    base = os.environ.get("LOCALAPPDATA") or str(Path.home() / ".local" / "share")
    return Path(base) / "CoursIA" / "tapis_simple"


# --- le cache des PR lues ----------------------------------------------------

def lire_cache(dossier: Path) -> dict[int, dict]:
    chemin = dossier / "prs.json"
    if not chemin.is_file():
        return {}
    try:
        brut = json.loads(chemin.read_text(encoding="utf-8"))
    except (OSError, ValueError):
        return {}
    return {int(k): v for k, v in brut.items()}


def ecrire_cache(dossier: Path, cache: dict[int, dict]) -> None:
    dossier.mkdir(parents=True, exist_ok=True)
    tmp = dossier / "prs.json.tmp"
    tmp.write_text(json.dumps({str(k): v for k, v in sorted(cache.items())},
                              ensure_ascii=False, indent=0), encoding="utf-8")
    tmp.replace(dossier / "prs.json")


# --- l'ordre -----------------------------------------------------------------

def est_conteneur(issue: dict) -> bool:
    labels = {lab.lower() for lab in issue.get("labels_noms", [])}
    return "epic" in labels or bool(CONTENEUR_RE.search(issue.get("title") or ""))


JAMAIS = "2099-12-31"


def plus_jours(iso: str, jours: int) -> str:
    d = datetime.strptime(iso[:10], "%Y-%m-%d") + timedelta(days=int(jours))
    return d.strftime("%Y-%m-%dT00:00:00Z")


def moins_heures(iso: str, heures: int) -> str:
    d = datetime.strptime(iso[:19], "%Y-%m-%dT%H:%M:%S") - timedelta(hours=int(heures))
    return d.strftime("%Y-%m-%dT%H:%M:%SZ")


def echeance(decision: dict | None, derniere_pr: str | None) -> str | None:
    """Date avant laquelle une decision retient l'issue, ou ``None``.

    Une date ``prochain`` vaut tant que l'issue n'a pas recu de PR depuis : une
    PR a la date ou apres consomme la decision. Une ``cadence`` (jours) prend
    alors le relais : l'issue est retenue jusqu'a derniere PR + cadence. Une
    decision ne donne aucune priorite : echue, l'issue reprend sa place.
    """
    if not decision:
        return None
    prochain = decision.get("prochain")
    if prochain:
        p = str(prochain)[:10] + "T00:00:00Z"
        if not derniere_pr or derniere_pr < p:
            return p
    cadence = decision.get("cadence")
    if cadence and derniere_pr:
        return plus_jours(derniere_pr, int(cadence))
    return None


def ordonner(issues: list[dict], cache: dict[int, dict], lire_prs: LirePRs, n: int,
             max_lectures: int = 200, n_conteneurs: int = 10,
             decisions: dict[int, dict] | None = None,
             maintenant: str | None = None,
             recentes: dict[int, str] | None = None) -> tuple[list[dict], list[dict], int, int]:
    """Rend les ``n`` premiers grains, les ``n_conteneurs`` premiers conteneurs, le
    nombre d'issues lues et le nombre d'issues retenues par une decision.

    Cle de tri (mandat du 30/11, deux dimensions) : date de la derniere PR
    recue, la plus ancienne d'abord, une issue sans PR avant toutes les autres ;
    puis date de creation, la plus vieille d'abord. ``recentes`` porte les dates
    du balayage des PR recentes, connues d'avance pour toutes les issues.

    La date connue d'une issue non lue est une borne basse : lire ses PR ne peut
    que la faire reculer. On ne sert donc une issue qu'une fois qu'aucune issue
    non lue ne la precede ; sinon on lit d'abord, par lots, les non lues de tete.
    Le budget de lectures epuise, la suite est servie dans l'ordre connu, avec
    ``fil_lu: False``.
    """
    decisions = decisions or {}
    recentes = recentes or {}
    maintenant = maintenant or maintenant_iso()
    fraiche = moins_heures(maintenant, FRAICHEUR_H)
    par_num = {it["number"]: it for it in issues}

    def lu(num: int) -> bool:
        c = cache.get(num)
        return (bool(c) and "derniere_pr" in c
                and c.get("lu_le", "") >= (par_num[num].get("updatedAt") or "")
                and c.get("lu_a", "") >= fraiche)

    def pr(num: int) -> str | None:
        return derniere_connue(num, cache, recentes)

    def cle(num: int) -> tuple[str, str, int]:
        return (pr(num) or "", par_num[num].get("createdAt") or "", num)

    def retenue(num: int) -> bool:
        e = echeance(decisions.get(num), pr(num))
        return e is not None and e > maintenant

    en_attente = [m for m in par_num if retenue(m)]
    retenues = set(en_attente)
    restants = [m for m in par_num if m not in retenues]
    servis: list[dict] = []
    conteneurs: list[dict] = []
    lectures = 0
    while restants and (len(servis) < n or len(conteneurs) < n_conteneurs):
        restants.sort(key=cle)
        tete = restants[0]
        if lu(tete) or lectures >= max_lectures:
            restants.pop(0)
            if retenue(tete):  # la lecture a revele une PR qui fait courir une cadence
                en_attente.append(tete)
                continue
            it = par_num[tete]
            d = decisions.get(tete) or {}
            derniere = pr(tete)
            entree = {"numero": tete, "titre": it.get("title") or "",
                      "bande": "queue" if derniere else "sans-pr",
                      "cle": derniere or it.get("createdAt") or "",
                      "source_cle": "pr" if derniere else "creation",
                      "derniere_pr": derniere, "derniere_visite": derniere,
                      "creee": it.get("createdAt") or "",
                      "conteneur": est_conteneur(it), "fil_lu": lu(tete),
                      "cadence": d.get("cadence"), "restants": d.get("restants"),
                      "labels": it.get("labels_noms", [])}
            cible, borne = (conteneurs, n_conteneurs) if entree["conteneur"] else (servis, n)
            if len(cible) < borne:
                cible.append(entree)
            continue
        a_lire = [m for m in restants if not lu(m)][:min(LOT, max_lectures - lectures)]
        prs = lire_prs(a_lire)
        if prs is None:  # lecture en panne : la suite est servie, honnetement non lue
            lectures = max_lectures
            continue
        lectures += len(a_lire)
        for m in a_lire:
            dates = [d for d in prs.get(m, []) if d]
            cache[m] = {"lu_le": par_num[m].get("updatedAt") or maintenant,
                        "lu_a": maintenant,
                        "derniere_pr": max(dates) if dates else None}
    return servis, conteneurs, lectures, len(en_attente)


def derniere_connue(num: int, cache: dict[int, dict], recentes: dict[int, str]) -> str | None:
    """La plus recente des deux sources : references croisees lues, balayage recent."""
    dates = [d for d in ((cache.get(num) or {}).get("derniere_pr"), recentes.get(num)) if d]
    return max(dates) if dates else None


def refs_de_prs(prs: list[dict], ouvertes: set[int] | None = None) -> dict[int, str]:
    """Par issue citee (``#N`` du titre ou du corps), la date de la PR la plus recente."""
    out: dict[int, str] = {}
    for pr in prs:
        quand = pr.get("createdAt") or ""
        if not quand:
            continue
        texte = f"{pr.get('title') or ''}\n{pr.get('body') or ''}"
        for m in REF_RE.finditer(texte):
            n = int(m.group(1))
            if n == pr.get("number") or (ouvertes is not None and n not in ouvertes):
                continue
            if quand > out.get(n, ""):
                out[n] = quand
    return out


# --- lectures GitHub ---------------------------------------------------------

def _gh(argv: list[str], timeout: int = 180) -> str:
    return subprocess.run(["gh", *argv], capture_output=True, text=True, encoding="utf-8",
                          timeout=timeout, check=True).stdout


def lister_issues() -> list[dict]:
    brut = _gh(["issue", "list", "-R", DEPOT, "--state", "open", "--limit", "5000",
                "--json", "number,title,labels,createdAt,updatedAt"])
    issues = json.loads(brut)
    for it in issues:
        it["labels_noms"] = [lab.get("name", "") for lab in it.get("labels") or []]
    return issues


def dates_pr(noeuds: list[dict]) -> list[str]:
    """Dates de creation des PR qui referencent l'issue, depuis ses ``timelineItems``."""
    out = []
    for nd in noeuds:
        src = nd.get("source") or nd.get("subject") or {}
        if src.get("__typename") == "PullRequest" and src.get("createdAt"):
            out.append(src["createdAt"])
    return out


def _lire_lot_gh(numeros: list[int]) -> dict[int, list[str]] | None:
    proprio, nom = DEPOT.split("/")
    pr = "... on PullRequest { createdAt }"
    champs = " ".join(
        f"i{n}: issue(number: {n}) {{ timelineItems(last: {PR_LUES}, itemTypes: "
        f"[CROSS_REFERENCED_EVENT, CONNECTED_EVENT]) {{ nodes {{ "
        f"... on CrossReferencedEvent {{ source {{ __typename {pr} }} }} "
        f"... on ConnectedEvent {{ subject {{ __typename {pr} }} }} }} }} }}"
        for n in numeros)
    requete = f'query {{ repository(owner: "{proprio}", name: "{nom}") {{ {champs} }} }}'
    try:
        data = json.loads(_gh(["api", "graphql", "-f", f"query={requete}"]))
    except (subprocess.SubprocessError, OSError, ValueError):
        return None
    repo = (data.get("data") or {}).get("repository") or {}
    return {n: dates_pr(((repo.get(f"i{n}") or {}).get("timelineItems") or {}).get("nodes")
                        or [])
            for n in numeros}


def lire_prs_gh(numeros: list[int], lire_lot=None) -> dict[int, list[str]] | None:
    """Les dates des PR liees a chaque issue ; ``None`` si une issue reste illisible.

    Un lot qui echoue (502 : les vieux EPIC ont des historiques de milliers
    d'evenements, mesure du 30/11) est coupe en deux, jusqu'a l'issue seule.
    """
    lire_lot = lire_lot or _lire_lot_gh
    if not numeros:
        return {}
    lu = lire_lot(numeros)
    if lu is not None:
        return lu
    if len(numeros) == 1:
        return lire_lot(numeros)
    moitie = len(numeros) // 2
    gauche = lire_prs_gh(numeros[:moitie], lire_lot)
    droite = lire_prs_gh(numeros[moitie:], lire_lot) if gauche is not None else None
    return None if gauche is None or droite is None else {**gauche, **droite}


_Q_PRS = """query($o:String!,$r:String!,$a:String){ repository(owner:$o,name:$r){
 pullRequests(first:50, after:$a, orderBy:{field:CREATED_AT, direction:DESC}){
  pageInfo{ hasNextPage endCursor } nodes{ number title body createdAt } } } }"""


def scanner_prs_gh(depuis: str) -> list[dict] | None:
    """Les PR creees depuis ``depuis`` (ISO), les plus recentes d'abord ; ``None`` si illisible."""
    proprio, nom = DEPOT.split("/")
    prs: list[dict] = []
    curseur = None
    try:
        while True:
            d = _graphql(_Q_PRS, {"o": proprio, "r": nom, "a": curseur})
            page = ((d.get("repository") or {}).get("pullRequests")) or {}
            noeuds = page.get("nodes") or []
            prs += [nd for nd in noeuds if (nd.get("createdAt") or "") >= depuis]
            info = page.get("pageInfo") or {}
            if not info.get("hasNextPage") or (noeuds and noeuds[-1].get("createdAt", "") < depuis):
                return prs
            curseur = info.get("endCursor")
    except (subprocess.SubprocessError, OSError, ValueError):
        return None


# --- les decisions explicites (champs d'un GitHub Project) -------------------
#
# Chaque issue peut porter, dans un Project dedie, trois champs :
#   - « Prochain tirage » (date) : l'issue n'est pas servie avant ; a terme elle
#     reprend sa place dans l'ordre, sans priorite ;
#   - « Cadence (j) » (nombre) : apres chaque PR, l'issue est retenue jusqu'a
#     derniere PR + cadence ;
#   - « Grains restants » (nombre) : prevision, informative.
# Sans decision, une issue qui recoit une PR repart en queue. Les champs sont
# poses a l'APPROVE par le coordinateur (ou par le mainteneur dans le tableau).
#
# Garde (consigne mainteneur du 28/11) : une cadence ou une date a moins de
# CADENCE_MIN jours n'est acceptee qu'avec ``--consolidation``. Les cas chauds ne
# passent pas par le tapis : le coordinateur les place a la main dans ses files.

CHAMP_PROCHAIN = "Prochain tirage"
CHAMP_CADENCE = "Cadence (j)"
CHAMP_RESTANTS = "Grains restants"
CADENCE_MIN = 7
VIEILLE_JOURS = 14


def projet_cible() -> tuple[str, int] | None:
    """Le Project des decisions, ``proprietaire/numero`` (env ``TAPIS_PROJET`` ou ``projet.txt``)."""
    v = os.environ.get("TAPIS_PROJET", "")
    if not v:
        f = store_dir() / "projet.txt"
        v = f.read_text(encoding="utf-8").strip() if f.is_file() else ""
    proprio, _, num = v.partition("/")
    try:
        return (proprio, int(num)) if proprio else None
    except ValueError:
        return None


def _graphql(requete: str, variables: dict) -> dict:
    argv = ["api", "graphql", "-f", f"query={requete}"]
    for k, v in variables.items():
        if v is not None:
            argv += ["-F" if isinstance(v, (int, float)) else "-f", f"{k}={v}"]
    data = json.loads(_gh(argv))
    if data.get("errors"):
        raise ValueError(data["errors"][0].get("message", "graphql"))
    return data.get("data") or {}


_Q_ITEMS = """query($o:String!,$n:Int!,$a:String){ user(login:$o){ projectV2(number:$n){
 items(first:100, after:$a){ pageInfo{ hasNextPage endCursor } nodes{
  content{ ... on Issue{ number repository{ nameWithOwner } } }
  fieldValues(first:20){ nodes{
   ... on ProjectV2ItemFieldDateValue{ date field{ ... on ProjectV2FieldCommon{ name } } }
   ... on ProjectV2ItemFieldNumberValue{ number field{ ... on ProjectV2FieldCommon{ name } } }
 } } } } } } }"""


def decisions_des_items(noeuds: list[dict]) -> dict[int, dict]:
    """Les decisions par issue du depot, depuis les noeuds ``items`` du Project."""
    cles = {CHAMP_PROCHAIN: "prochain", CHAMP_CADENCE: "cadence", CHAMP_RESTANTS: "restants"}
    out: dict[int, dict] = {}
    for nd in noeuds:
        c = nd.get("content") or {}
        if (c.get("repository") or {}).get("nameWithOwner") != DEPOT or "number" not in c:
            continue
        d: dict = {}
        for fv in (nd.get("fieldValues") or {}).get("nodes") or []:
            cle = cles.get((fv.get("field") or {}).get("name", ""))
            if cle == "prochain" and fv.get("date"):
                d[cle] = fv["date"]
            elif cle and fv.get("number") is not None:
                d[cle] = int(fv["number"])
        if d:
            out[int(c["number"])] = d
    return out


def lire_decisions_gh(proprio: str, numero: int) -> dict[int, dict] | None:
    noeuds: list[dict] = []
    curseur = None
    try:
        while True:
            d = _graphql(_Q_ITEMS, {"o": proprio, "n": numero, "a": curseur})
            items = (((d.get("user") or {}).get("projectV2") or {}).get("items")) or {}
            noeuds += items.get("nodes") or []
            info = items.get("pageInfo") or {}
            if not info.get("hasNextPage"):
                break
            curseur = info.get("endCursor")
    except (subprocess.SubprocessError, OSError, ValueError):
        return None
    return decisions_des_items(noeuds)


def verifier_decision(prochain: str | None, cadence: int | None, consolidation: bool,
                      aujourd_hui: str) -> str | None:
    """Rend le motif du refus, ou ``None`` : rien sous CADENCE_MIN jours sans ``--consolidation``."""
    if consolidation:
        return None
    if cadence is not None and 0 < cadence < CADENCE_MIN:
        return (f"cadence {cadence} j < {CADENCE_MIN} j : reservee aux issues de "
                "consolidation (--consolidation) ; un cas chaud va dans une file manuelle")
    if prochain and prochain != JAMAIS and prochain < plus_jours(aujourd_hui, CADENCE_MIN)[:10]:
        return (f"prochain tirage {prochain} a moins de {CADENCE_MIN} j : reserve a la "
                "consolidation (--consolidation) ; un cas chaud va dans une file manuelle")
    return None


_M_CLEAR = """mutation($p:ID!,$i:ID!,$f:ID!){ clearProjectV2ItemFieldValue(
 input:{projectId:$p,itemId:$i,fieldId:$f}){ projectV2Item{ id } } }"""
_M_DATE = """mutation($p:ID!,$i:ID!,$f:ID!,$v:Date!){ updateProjectV2ItemFieldValue(
 input:{projectId:$p,itemId:$i,fieldId:$f,value:{date:$v}}){ projectV2Item{ id } } }"""
_M_NOMBRE = """mutation($p:ID!,$i:ID!,$f:ID!,$v:Float!){ updateProjectV2ItemFieldValue(
 input:{projectId:$p,itemId:$i,fieldId:$f,value:{number:$v}}){ projectV2Item{ id } } }"""


def planifier_gh(proprio: str, numero: int, issues: list[int], prochain: str | None,
                 effacer_prochain: bool, cadence: int | None, restants: int | None) -> None:
    meta = _graphql("""query($o:String!,$n:Int!){ user(login:$o){ projectV2(number:$n){ id
      fields(first:50){ nodes{ ... on ProjectV2Field{ id name } } } } } }""",
                    {"o": proprio, "n": numero})
    projet = (meta.get("user") or {}).get("projectV2") or {}
    champs = {f.get("name"): f.get("id")
              for f in (projet.get("fields") or {}).get("nodes") or [] if f}
    manquants = [c for c in (CHAMP_PROCHAIN, CHAMP_CADENCE, CHAMP_RESTANTS) if c not in champs]
    if manquants:
        raise ValueError(f"champs absents du Project : {manquants}")
    pid = projet["id"]
    depot_proprio, depot_nom = DEPOT.split("/")
    for num in issues:
        iid = _graphql("""query($o:String!,$r:String!,$n:Int!){ repository(owner:$o,name:$r){
          issue(number:$n){ id } } }""", {"o": depot_proprio, "r": depot_nom, "n": num})
        contenu = iid["repository"]["issue"]["id"]
        item = _graphql("""mutation($p:ID!,$c:ID!){ addProjectV2ItemById(
          input:{projectId:$p, contentId:$c}){ item{ id } } }""",
                        {"p": pid, "c": contenu})["addProjectV2ItemById"]["item"]["id"]
        base = {"p": pid, "i": item}
        if effacer_prochain:
            _graphql(_M_CLEAR, {**base, "f": champs[CHAMP_PROCHAIN]})
        elif prochain:
            _graphql(_M_DATE, {**base, "f": champs[CHAMP_PROCHAIN], "v": prochain})
        if cadence == 0:
            _graphql(_M_CLEAR, {**base, "f": champs[CHAMP_CADENCE]})
        elif cadence is not None:
            _graphql(_M_NOMBRE, {**base, "f": champs[CHAMP_CADENCE], "v": int(cadence)})
        if restants is not None:
            _graphql(_M_NOMBRE, {**base, "f": champs[CHAMP_RESTANTS], "v": int(restants)})


def creer_projet_gh(proprio: str, titre: str) -> int:
    oid = _graphql("query($o:String!){ user(login:$o){ id } }", {"o": proprio})["user"]["id"]
    p = _graphql("""mutation($o:ID!,$t:String!){ createProjectV2(input:{ownerId:$o,title:$t}){
      projectV2{ id number } } }""", {"o": oid, "t": titre})["createProjectV2"]["projectV2"]
    for nom, genre in ((CHAMP_PROCHAIN, "DATE"), (CHAMP_CADENCE, "NUMBER"),
                       (CHAMP_RESTANTS, "NUMBER")):
        _graphql("mutation($p:ID!,$n:String!){ createProjectV2Field(input:{projectId:$p,"
                 f"dataType:{genre},name:$n}}){{ projectV2Field{{ ... on ProjectV2Field{{ id }} }} }} }}",
                 {"p": p["id"], "n": nom})
    return int(p["number"])


# --- couverture : combien d'issues attendent une PR ? ------------------------

def couverture(issues: list[dict], cache: dict[int, dict], decisions: dict[int, dict],
               maintenant: str, recentes: dict[int, str] | None = None) -> dict:
    """Ce que le mainteneur demande de surveiller : les issues qui attendent une PR.

    Seules les issues dont les PR ont ete lues (une fois, a n'importe quel tirage)
    sont comptees ; les autres sont rendues a part, ``non_lues``.
    """
    recentes = recentes or {}
    limite = plus_jours(maintenant, -VIEILLE_JOURS)
    sans_pr, sans_pr_14j, non_lues, plus_vieille = 0, 0, 0, None
    for it in issues:
        num = it["number"]
        c = cache.get(num)
        if not c or "derniere_pr" not in c:
            non_lues += 1
            continue
        derniere = derniere_connue(num, cache, recentes)
        ref = derniere or it.get("createdAt") or ""
        if derniere is None:
            sans_pr += 1
        if ref < limite:
            sans_pr_14j += 1
        cle = (derniere or "", it.get("createdAt") or "")
        if plus_vieille is None or cle < plus_vieille[1]:
            plus_vieille = (num, cle)
    courtes = sorted(n for n, d in decisions.items()
                     if d.get("cadence") and d["cadence"] < CADENCE_MIN)
    return {"sans_pr": sans_pr, "sans_pr_depuis_14j": sans_pr_14j, "non_lues": non_lues,
            "plus_vieille": ({"numero": plus_vieille[0],
                              "derniere_pr": plus_vieille[1][0] or None,
                              "creee": plus_vieille[1][1]} if plus_vieille else None),
            "decisions": len(decisions), "cadences_sous_7j": courtes}


# --- commandes ---------------------------------------------------------------

def tirer(n: int, issues: list[dict], dossier: Path, lire_prs: LirePRs, max_lectures: int,
          n_conteneurs: int = 10, decisions: dict[int, dict] | None = None,
          etat_decisions: str = "aucune", maintenant: str | None = None,
          scanner=None) -> dict:
    maintenant = maintenant or maintenant_iso()
    decisions = decisions or {}
    ouvertes = {it["number"] for it in issues}
    scan = scanner(plus_jours(maintenant, -FENETRE_SCAN_J)) if scanner else []
    recentes = refs_de_prs(scan, ouvertes) if scan is not None else {}
    etat_scan = (f"{len(scan)} PR depuis {FENETRE_SCAN_J} j" if scan is not None
                 else "ILLISIBLE (references croisees seules)")
    urne = [it for it in issues if LABELS_URNE & set(it["labels_noms"])]
    pause = [it for it in issues if LABELS_PAUSE & set(it["labels_noms"])
             and not LABELS_URNE & set(it["labels_noms"])]
    exclus = {it["number"] for it in urne + pause}
    cache = lire_cache(dossier)
    servables = [it for it in issues if it["number"] not in exclus]
    servis, conteneurs, lectures, attente = ordonner(
        servables, cache, lire_prs, n, max_lectures, n_conteneurs, decisions, maintenant,
        recentes)
    ecrire_cache(dossier, cache)
    urne.sort(key=lambda it: it.get("updatedAt") or "")
    return {"tapis": "simple", "ordre": "derniere PR puis creation", "maintenant": maintenant,
            "ouvertes": len(issues), "urne": len(urne), "pause": len(pause),
            "fils_lus": lectures, "en_attente": attente, "decisions": etat_decisions,
            "scan_prs": etat_scan,
            "couverture": couverture(servables, cache, decisions, maintenant, recentes),
            "grains": servis, "conteneurs": conteneurs,
            "urne_plus_vieilles": [{"numero": it["number"], "titre": it.get("title") or ""}
                                   for it in urne[:20]]}


def texte(r: dict) -> str:
    c = r["couverture"]
    pv = c["plus_vieille"] or {}
    lignes = [(f"Tapis simple, {r['maintenant']} : {r['ouvertes']} issues ouvertes, "
               f"{r['urne']} dans l'urne, {r['pause']} en pause, {r['en_attente']} retenues "
               f"par leur date, {r['fils_lus']} issues lues ; decisions : {r['decisions']} ; "
               f"balayage : {r.get('scan_prs')}."),
              (f"Couverture : {c['sans_pr']} issues sans aucune PR, "
               f"{c['sans_pr_depuis_14j']} sans PR depuis 14 j, {c['non_lues']} non lues, "
               f"plus vieille #{pv.get('numero')} (derniere PR "
               f"{str(pv.get('derniere_pr') or 'aucune')[:10]}, creee "
               f"{str(pv.get('creee'))[:10]}), cadences sous 7 j : "
               f"{c['cadences_sous_7j'] or 'aucune'}."),
              ""]
    for titre, liste in (("Grains (files des workers)", r["grains"]),
                         ("Conteneurs a decouper (coordinateur)", r["conteneurs"])):
        lignes.append(titre + " :")
        for i, g in enumerate(liste, 1):
            lu = "" if g["fil_lu"] else " (non lue)"
            pr = (g.get("derniere_pr") or "aucune PR")[:10]
            lignes.append(f"{i:3d}. #{g['numero']} {pr} creee {g['creee'][:10]}{lu} "
                          f"{g['titre'][:90]}")
        lignes.append("")
    return "\n".join(lignes)


def _date_decision(args: argparse.Namespace) -> tuple[str | None, bool]:
    if args.jamais:
        return JAMAIS, False
    if args.queue:
        return None, True
    if args.le:
        return args.le, False
    if args.dans is not None:
        return plus_jours(maintenant_iso(), args.dans)[:10], False
    return None, False


def main(argv: list[str] | None = None) -> int:
    p = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    sous = p.add_subparsers(dest="cmd", required=True)
    t = sous.add_parser("tirer", help="rendre la tete de file")
    t.add_argument("--n", type=int, default=60)
    t.add_argument("--conteneurs", type=int, default=10, help="EPIC rendus a part")
    t.add_argument("--max-lectures", type=int, default=300)
    t.add_argument("--json", action="store_true")
    pl = sous.add_parser("planifier", help="poser la decision de prochain tirage")
    pl.add_argument("numeros", nargs="+", type=int)
    quand = pl.add_mutually_exclusive_group()
    quand.add_argument("--dans", type=int, help="jours avant le prochain tirage")
    quand.add_argument("--le", help="date AAAA-MM-JJ du prochain tirage")
    quand.add_argument("--jamais", action="store_true", help="retenir l'issue indefiniment")
    quand.add_argument("--queue", action="store_true", help="effacer la date : retour en queue")
    pl.add_argument("--cadence", type=int, help="jours entre deux tirages (0 efface)")
    pl.add_argument("--restants", type=int, help="grains restants prevus")
    pl.add_argument("--consolidation", action="store_true",
                    help="autorise moins de 7 j (issues de consolidation seulement)")
    cp = sous.add_parser("creer-projet", help="creer le Project des decisions et ses champs")
    cp.add_argument("--owner", default=DEPOT.split("/")[0])
    cp.add_argument("--titre", default="CoursIA -- Tapis")
    args = p.parse_args(argv)

    if args.cmd == "creer-projet":
        try:
            num = creer_projet_gh(args.owner, args.titre)
        except (subprocess.SubprocessError, OSError, ValueError, KeyError) as exc:
            print(f"creation impossible (scope `project` requis) : {exc}", file=sys.stderr)
            return 1
        store_dir().mkdir(parents=True, exist_ok=True)
        (store_dir() / "projet.txt").write_text(f"{args.owner}/{num}\n", encoding="utf-8")
        print(f"Project {args.owner}/{num} cree avec ses trois champs.")
        return 0
    if args.cmd == "planifier":
        cible = projet_cible()
        if cible is None:
            print("aucun Project configure : `creer-projet` d'abord (scope `project`)",
                  file=sys.stderr)
            return 1
        prochain, effacer = _date_decision(args)
        motif = verifier_decision(prochain, args.cadence, args.consolidation, maintenant_iso())
        if motif:
            print(f"refuse : {motif}", file=sys.stderr)
            return 2
        try:
            planifier_gh(cible[0], cible[1], args.numeros, prochain, effacer,
                         args.cadence, args.restants)
        except (subprocess.SubprocessError, OSError, ValueError, KeyError) as exc:
            print(f"ecriture impossible : {exc}", file=sys.stderr)
            return 1
        print(f"{len(args.numeros)} decision(s) posee(s) dans {cible[0]}/{cible[1]}.")
        return 0
    try:
        issues = lister_issues()
    except (subprocess.SubprocessError, OSError, ValueError) as exc:
        print(f"lecture en bloc impossible : {exc}", file=sys.stderr)
        return 1
    cible = projet_cible()
    decisions: dict[int, dict] | None = {}
    etat = "aucun Project configure"
    if cible:
        decisions = lire_decisions_gh(*cible)
        etat = (f"{cible[0]}/{cible[1]}" if decisions is not None
                else f"{cible[0]}/{cible[1]} ILLISIBLE (tirage degrade, sans decisions)")
    r = tirer(args.n, issues, store_dir(), lire_prs_gh, args.max_lectures,
              args.conteneurs, decisions or {}, etat, scanner=scanner_prs_gh)
    print(json.dumps(r, ensure_ascii=False, indent=1) if args.json else texte(r))
    return 0


if __name__ == "__main__":
    sys.exit(main())
