"""Tapis simple : servir d'abord l'issue qui attend une PR effective depuis le plus longtemps.

Ordre demande par le mainteneur (30/11, verbatim) : « Les issues servies en
premier sont celles dont la dernière PR effective est la plus ancienne et qui
n'ont pas [...] une date de reprise explicitement plus tardive », puis « à
[poids] égal, les issues les plus anciennes et les issues de consolidation
devraient être servies en premier ».

Une seule cle, la date depuis laquelle l'issue attend :

- la date de fusion de sa derniere PR **effective** -- le canon de
  ``service_effectif.py`` : ``#N`` du titre (convention ``Type(scope,#N)``),
  ``Closes|Fixes|Resolves|Part of #N`` du corps, ou lien de fermeture GitHub
  (``closingIssuesReferences``) ;
- sans PR effective, sa date de creation.

L'attente la plus longue passe en tete. A egalite (meme jour d'attente), une
issue labellisee ``consolidation`` passe d'abord, puis la plus ancienne.

Ce qui ne compte pas : une simple mention ``#N`` dans un corps de PR, une
reference croisee, une PR ouverte ou fermee sans fusion, un claim, un tirage,
un dispatch, un commentaire. Une issue nommee souvent sans avancer reste donc
en tete. Les PR ouvertes qui la visent sont rendues a cote de chaque grain
(``prs_ouvertes``) : servir l'issue peut vouloir dire relire celle-la.

Seule retenue : le tampon d'avancement, la date de reprise explicite. Depuis
#29540 (T2), c'est le **tampon public** ``[TAMPON]``, en commentaire de l'issue
(``tapis_tampon.py``), pose par les trois sieges de coordination ; il prevaut
sur la date du Project des decisions (``planifier``), qui n'est plus l'etat du
tapis. Il ne donne aucune priorite. Deux exclusions, par label :
``candidate-delivered`` (l'urne de cloture, rendue a part) et ``pause``. Les
EPIC sont rendus dans une liste a part, ``conteneurs`` : leur tour venu, le
coordinateur leur decoupe une issue fille.

L'historique des PR fusionnees vit dans ``store_dir()/historique.json`` : une
remontee unique (les PR creees jusqu'a la plus vieille issue ouverte, par pages
de 50, reprise la ou elle s'est arretee), puis, a chaque tirage, les seules PR
modifiees depuis le filigrane.

Usage ::

    python scripts/coordination/tapis_simple.py tirer [--n 60] [--conteneurs 15] [--json]
    python scripts/coordination/tapis_simple.py historique      # remontee seule
    python scripts/coordination/tapis_simple.py planifier <N>... --dans 14            # Project
    python scripts/coordination/tapis_simple.py planifier <N> --tampon --lane <siege> \
        --dans 14 --motif "<phrase>" [--poser]                  # marqueur [TAMPON]
    python scripts/coordination/tapis_simple.py migrer --lane <siege> [N ...] [--poser \
        --vider-projet]                                        # Project -> [TAMPON]

Sorties : 0 tirage rendu ; 1 lecture en bloc impossible ; 2 usage.
"""
from __future__ import annotations

import argparse
import json
import os
import re
import subprocess
import sys
from collections import Counter
from collections.abc import Callable
from datetime import datetime, timedelta, timezone
from pathlib import Path

try:
    import service_effectif
except ImportError:  # importe en paquet : coordination.tapis_simple
    from coordination import service_effectif

try:
    import tapis_tampon
except ImportError:  # importe en paquet : coordination.tapis_simple
    from coordination import tapis_tampon

DEPOT = "jsboige/CoursIA"
LABELS_URNE = {"candidate-delivered"}
LABELS_PAUSE = {"pause"}
LABEL_CONSOLIDATION = "consolidation"
CONTENEUR_RE = re.compile(r"\b(EPIC|Epic|epic|umbrella|Umbrella|Tracker|parapluie)\b")
PAGE = 50
PAGES_REPLI = (20, 5)
MARGE_FILIGRANE_H = 2
RECENTES_J = 7
SAUVER_TOUTES = 20

# lire_page(ordre, curseur, taille) -> (noeuds, pageInfo) ; leve en cas de panne.
LirePage = Callable[[str, "str | None", int], "tuple[list[dict], dict]"]


def maintenant_iso() -> str:
    return datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")


def store_dir() -> Path:
    if os.environ.get("TAPIS_SIMPLE_DIR"):
        return Path(os.environ["TAPIS_SIMPLE_DIR"])
    base = os.environ.get("LOCALAPPDATA") or str(Path.home() / ".local" / "share")
    return Path(base) / "CoursIA" / "tapis_simple"


JAMAIS = "2099-12-31"


def plus_jours(iso: str, jours: int) -> str:
    d = datetime.strptime(iso[:10], "%Y-%m-%d") + timedelta(days=int(jours))
    return d.strftime("%Y-%m-%dT00:00:00Z")


def moins_heures(iso: str, heures: int) -> str:
    d = datetime.strptime(iso[:19], "%Y-%m-%dT%H:%M:%S") - timedelta(hours=int(heures))
    return d.strftime("%Y-%m-%dT%H:%M:%SZ")


def jours_entre(debut: str, fin: str) -> float:
    a = datetime.strptime(debut[:19], "%Y-%m-%dT%H:%M:%S")
    b = datetime.strptime(fin[:19], "%Y-%m-%dT%H:%M:%S")
    return round((b - a).total_seconds() / 86400.0, 1)


# --- ce qui fait d'une PR une PR effective pour une issue ---------------------

def cibles_de_pr(pr: dict) -> set[int]:
    """Les issues qu'une PR vise -- le canon, defini une seule fois dans
    ``service_effectif`` (#29540, T1) : ``#N`` du titre, reference fermante ou
    ``Part of`` du corps, liens de fermeture GitHub. Une simple mention dans le
    corps ne compte pas. Ce nom reste l'entree historique du module."""
    return service_effectif.cibles_de_pr(pr)


# --- l'historique des PR fusionnees ------------------------------------------

def historique_vide() -> dict:
    return {"version": 2, "filigrane": None, "prs_lues": 0, "erreur": None,
            "remontee": {"curseur": None, "jusqu_a": None, "complete": False},
            "par_issue": {}, "recentes": {}}


def lire_historique(dossier: Path) -> dict:
    etat = historique_vide()
    chemin = dossier / "historique.json"
    if not chemin.is_file():
        return etat
    try:
        brut = json.loads(chemin.read_text(encoding="utf-8"))
    except (OSError, ValueError):
        return etat
    if not isinstance(brut, dict) or brut.get("version") != 2:
        return etat
    for cle in ("filigrane", "prs_lues", "erreur"):
        etat[cle] = brut.get(cle, etat[cle])
    etat["remontee"].update(brut.get("remontee") or {})
    etat["par_issue"] = {int(k): v for k, v in (brut.get("par_issue") or {}).items()}
    etat["recentes"] = {int(k): v for k, v in (brut.get("recentes") or {}).items()}
    return etat


def ecrire_historique(dossier: Path, etat: dict) -> None:
    dossier.mkdir(parents=True, exist_ok=True)
    tmp = dossier / "historique.json.tmp"
    sortie = {**etat,
              "par_issue": {str(k): v for k, v in sorted(etat["par_issue"].items())},
              "recentes": {str(k): v for k, v in sorted(etat["recentes"].items())}}
    tmp.write_text(json.dumps(sortie, ensure_ascii=False, indent=0), encoding="utf-8")
    tmp.replace(dossier / "historique.json")


def noter(etat: dict, pr: dict, maintenant: str) -> None:
    """Range une PR lue : pour chaque issue visee, la fusion la plus recente.

    L'ecriture du cache ``par_issue`` est celle du canon (``service_effectif.noter``,
    #29540 T1) ; ce module ne tient plus que la liste des fusions recentes, qui
    sert a la mesure de concentration et n'est pas une avancee."""
    quand = pr.get("mergedAt")
    if not quand:
        return
    cibles = service_effectif.noter(etat["par_issue"], pr)
    if cibles and quand >= plus_jours(maintenant, -RECENTES_J):
        etat["recentes"][int(pr["number"])] = [quand, sorted(cibles)]


def _page(lire_page: LirePage, ordre: str, curseur: str | None) -> tuple[list[dict], dict]:
    """Une page, en repliant sa taille si elle echoue (502 sur les corps longs)."""
    derniere: Exception | None = None
    for taille in (PAGE, *PAGES_REPLI):
        try:
            return lire_page(ordre, curseur, taille)
        except (subprocess.SubprocessError, OSError, ValueError, KeyError) as exc:
            derniere = exc
    raise ValueError(f"page {ordre} illisible : {derniere}")


def mettre_a_jour(etat: dict, lire_page: LirePage, limite_creation: str, maintenant: str,
                  pages_max: int = 1000,
                  sauver: Callable[[dict], None] | None = None) -> int:
    """Met l'historique a jour ; rend le nombre de pages lues. Une panne se note dans
    ``etat['erreur']`` et n'interrompt pas le tirage."""
    pages = 0
    etat["erreur"] = None
    # 1. le recent : les PR modifiees depuis le filigrane. Au premier passage, une
    #    seule page fixe le filigrane ; la remontee couvre le reste.
    seuil = moins_heures(etat["filigrane"], MARGE_FILIGRANE_H) if etat["filigrane"] else None
    nouveau = etat["filigrane"]
    curseur = None
    try:
        while pages < pages_max:
            noeuds, info = _page(lire_page, "UPDATED_AT", curseur)
            pages += 1
            for pr in noeuds:
                noter(etat, pr, maintenant)
                etat["prs_lues"] += 1
                if (pr.get("updatedAt") or "") > (nouveau or ""):
                    nouveau = pr["updatedAt"]
            fin = (seuil is None or not info.get("hasNextPage")
                   or (noeuds and (noeuds[-1].get("updatedAt") or "") < seuil))
            if fin:
                etat["filigrane"] = nouveau
                break
            curseur = info.get("endCursor")
        # 2. la remontee : toutes les PR creees jusqu'a la plus vieille issue ouverte.
        r = etat["remontee"]
        while not r["complete"] and pages < pages_max:
            noeuds, info = _page(lire_page, "CREATED_AT", r["curseur"])
            pages += 1
            for pr in noeuds:
                noter(etat, pr, maintenant)
                etat["prs_lues"] += 1
            if noeuds:
                r["jusqu_a"] = noeuds[-1].get("createdAt") or r["jusqu_a"]
            r["curseur"] = info.get("endCursor") or r["curseur"]
            if not info.get("hasNextPage") or (r["jusqu_a"] or "9") < limite_creation:
                r["complete"] = True
            if sauver and pages % SAUVER_TOUTES == 0:
                sauver(etat)
    except ValueError as exc:
        etat["erreur"] = str(exc)
    garde = plus_jours(maintenant, -RECENTES_J)
    etat["recentes"] = {k: v for k, v in etat["recentes"].items() if v[0] >= garde}
    return pages


def historique_exact(etat: dict, issue: dict) -> bool:
    """Toutes les PR qui peuvent viser l'issue ont-elles ete lues ?"""
    r = etat["remontee"]
    if r["complete"]:
        return True
    return bool(r["jusqu_a"]) and (issue.get("createdAt") or "") >= r["jusqu_a"]


# --- l'ordre -----------------------------------------------------------------

def est_conteneur(issue: dict) -> bool:
    labels = {lab.lower() for lab in issue.get("labels_noms", [])}
    return "epic" in labels or bool(CONTENEUR_RE.search(issue.get("title") or ""))


def est_consolidation(issue: dict) -> bool:
    return LABEL_CONSOLIDATION in {lab.lower() for lab in issue.get("labels_noms", [])}


def attente(issue: dict, par_issue: dict[int, list],
            parents: dict[int, int | None] | None = None) -> tuple[str, int | None]:
    """Depuis quand l'issue attend -- le canon ``service_effectif.attente``
    (#29540, T1) : sa derniere PR effective, ou celle d'une de ses filles
    (mandat du 19/11), sinon sa creation. Le tirage ne passe pas encore la
    table des parents : la propagation dans la CLE est la tranche T2."""
    return service_effectif.attente(issue, par_issue, parents)


def cle_de_tri(issue: dict, par_issue: dict[int, list]) -> tuple[str, int, str, int]:
    """Le jour d'attente, puis la consolidation, puis la creation (mandat du 30/11)."""
    depuis, _ = attente(issue, par_issue)
    return (depuis[:10], 0 if est_consolidation(issue) else 1,
            issue.get("createdAt") or "", issue["number"])


def echeance(decision: dict | None, derniere_pr: str | None) -> str | None:
    """Date avant laquelle le tampon retient l'issue, ou ``None``.

    Une date ``prochain`` vaut tant que l'issue n'a pas recu de PR effective
    depuis : une PR fusionnee a la date ou apres consomme la decision. Une
    ``cadence`` (jours) prend alors le relais : l'issue est retenue jusqu'a
    derniere PR + cadence. Le tampon ne donne aucune priorite : echu, l'issue
    reprend sa place.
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


def ordonner(issues: list[dict], par_issue: dict[int, list], n: int, n_conteneurs: int = 15,
             decisions: dict[int, dict] | None = None, maintenant: str | None = None,
             exact: Callable[[dict], bool] | None = None,
             prs_ouvertes: dict[int, list[int]] | None = None,
             ) -> tuple[list[dict], list[dict], list[int]]:
    """Rend les ``n`` premiers grains, les ``n_conteneurs`` premiers conteneurs et les
    issues retenues par le tampon."""
    decisions = decisions or {}
    maintenant = maintenant or maintenant_iso()
    exact = exact or (lambda it: True)
    prs_ouvertes = prs_ouvertes or {}
    servis: list[dict] = []
    conteneurs: list[dict] = []
    retenues: list[int] = []
    for it in sorted(issues, key=lambda i: cle_de_tri(i, par_issue)):
        num = it["number"]
        depuis, pr = attente(it, par_issue)
        derniere = depuis if pr is not None else None
        e = echeance(decisions.get(num), derniere)
        if e is not None and e > maintenant:
            retenues.append(num)
            continue
        if len(servis) >= n and len(conteneurs) >= n_conteneurs:
            continue
        d = decisions.get(num) or {}
        entree = {"numero": num, "titre": it.get("title") or "",
                  "attente_depuis": depuis, "attente_jours": jours_entre(depuis, maintenant),
                  "source": f"PR #{pr}" if pr is not None else "creation",
                  "derniere_pr_effective": ({"numero": pr, "fusion": depuis}
                                            if pr is not None else None),
                  "derniere_visite": derniere,
                  "creee": it.get("createdAt") or "",
                  "consolidation": est_consolidation(it),
                  "conteneur": est_conteneur(it), "historique_exact": exact(it),
                  "prs_ouvertes": sorted(prs_ouvertes.get(num, [])),
                  "cadence": d.get("cadence"), "restants": d.get("restants"),
                  "labels": it.get("labels_noms", [])}
        cible, borne = (conteneurs, n_conteneurs) if entree["conteneur"] else (servis, n)
        if len(cible) < borne:
            cible.append(entree)
    return servis, conteneurs, retenues


def index_prs_ouvertes(prs: list[dict]) -> dict[int, list[int]]:
    out: dict[int, list[int]] = {}
    for pr in prs:
        for n in cibles_de_pr(pr):
            out.setdefault(n, []).append(int(pr["number"]))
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


_Q_PRS = """query($o:String!,$r:String!,$a:String,$t:Int!){ repository(owner:$o,name:$r){
 pullRequests(states:%s, first:$t, after:$a, orderBy:{field:%s, direction:DESC}){
  pageInfo{ hasNextPage endCursor }
  nodes{ number title body mergedAt updatedAt createdAt
   closingIssuesReferences(first:10){ nodes{ number } } } } } }"""


def lire_page_gh(ordre: str, curseur: str | None, taille: int,
                 etat_pr: str = "MERGED") -> tuple[list[dict], dict]:
    """Une page de PR (``MERGED`` par defaut), triee par ``ordre`` decroissant."""
    if ordre not in ("UPDATED_AT", "CREATED_AT") or etat_pr not in ("MERGED", "OPEN"):
        raise ValueError(f"ordre ou etat inconnu : {ordre} {etat_pr}")
    proprio, nom = DEPOT.split("/")
    d = _graphql(_Q_PRS % (etat_pr, ordre), {"o": proprio, "r": nom, "a": curseur, "t": taille})
    page = ((d.get("repository") or {}).get("pullRequests")) or {}
    return page.get("nodes") or [], page.get("pageInfo") or {}


def lister_prs_ouvertes_gh() -> list[dict] | None:
    """Les PR ouvertes, pour les rendre a cote des grains ; ``None`` si illisible."""
    prs: list[dict] = []
    curseur = None
    try:
        while True:
            noeuds, info = _page(lambda o, c, t: lire_page_gh(o, c, t, "OPEN"),
                                 "CREATED_AT", curseur)
            prs += noeuds
            if not info.get("hasNextPage"):
                return prs
            curseur = info.get("endCursor")
    except ValueError:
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


def _projet_et_champs(proprio: str, numero: int) -> tuple[str, dict]:
    """L'identifiant du Project et, par nom, l'identifiant de ses champs."""
    meta = _graphql("""query($o:String!,$n:Int!){ user(login:$o){ projectV2(number:$n){ id
      fields(first:50){ nodes{ ... on ProjectV2Field{ id name } } } } } }""",
                    {"o": proprio, "n": numero})
    projet = (meta.get("user") or {}).get("projectV2") or {}
    champs = {f.get("name"): f.get("id")
              for f in (projet.get("fields") or {}).get("nodes") or [] if f}
    manquants = [c for c in (CHAMP_PROCHAIN, CHAMP_CADENCE, CHAMP_RESTANTS) if c not in champs]
    if manquants:
        raise ValueError(f"champs absents du Project : {manquants}")
    return projet["id"], champs


def planifier_gh(proprio: str, numero: int, issues: list[int], prochain: str | None,
                 effacer_prochain: bool, cadence: int | None, restants: int | None) -> None:
    pid, champs = _projet_et_champs(proprio, numero)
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


_Q_ITEM = """query($o:String!,$r:String!,$n:Int!){ repository(owner:$o,name:$r){
  issue(number:$n){ projectItems(first:20){ nodes{ id project{ number } } } } } }"""


def effacer_decision_gh(pid: str, champs: dict, numero: int, num: int, decision: dict) -> bool:
    """Efface du Project ``numero`` les champs poses de ``decision`` sur l'issue ``num``.

    Rend Faux si l'issue n'est pas dans ce Project (rien a effacer). N'efface que
    les champs qui portent une valeur : « Grains restants » est une prevision,
    pas une decision du tapis, et reste au Project.
    """
    depot_proprio, depot_nom = DEPOT.split("/")
    d = _graphql(_Q_ITEM, {"o": depot_proprio, "r": depot_nom, "n": num})
    noeuds = (((d.get("repository") or {}).get("issue") or {}).get("projectItems") or {})
    item = next((n["id"] for n in noeuds.get("nodes") or []
                 if n and (n.get("project") or {}).get("number") == numero), None)
    if item is None:
        return False
    for cle, nom in (("prochain", CHAMP_PROCHAIN), ("cadence", CHAMP_CADENCE)):
        if decision.get(cle):
            _graphql(_M_CLEAR, {"p": pid, "i": item, "f": champs[nom]})
    return True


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



# --- couverture : le tapis atteint-il les issues en souffrance ? ---------------

def concentration(etat: dict, maintenant: str, heures: int = 24) -> dict:
    """Les PR effectives fusionnees sur ``heures``, et les issues qui les concentrent."""
    seuil = moins_heures(maintenant, heures)
    compte: Counter = Counter()
    total = 0
    for quand, cibles in etat["recentes"].values():
        if quand >= seuil:
            total += 1
            compte.update(cibles)
    return {"heures": heures, "fusions": total,
            "top": [{"numero": n, "fusions": k, "part": round(k / total, 2)}
                    for n, k in compte.most_common(3)] if total else []}


def couverture(servables: list[dict], etat: dict, retenues: list[int], grains: list[dict],
               decisions: dict[int, dict], maintenant: str) -> dict:
    """Ce que le mainteneur demande de surveiller : les issues qui attendent, et la
    part d'issues recentes en tete (« le servicing d'issues récentes uniquement »)."""
    limite = plus_jours(maintenant, -VIEILLE_JOURS)
    tenues = set(retenues)
    actives = [it for it in servables if it["number"] not in tenues]
    par_issue = etat["par_issue"]
    sans_pr = sum(1 for it in actives if attente(it, par_issue)[1] is None)
    longue = sum(1 for it in actives if attente(it, par_issue)[0] < limite)
    tete = min(actives, key=lambda i: cle_de_tri(i, par_issue)) if actives else None
    courtes = sorted(n for n, d in decisions.items()
                     if d.get("cadence") and d["cadence"] < CADENCE_MIN)
    r = etat["remontee"]
    return {"actives": len(actives), "sans_pr_effective": sans_pr,
            "attente_plus_de_14j": longue, "retenues": len(tenues),
            "plus_longue_attente": ({"numero": tete["number"],
                                     "depuis": attente(tete, par_issue)[0],
                                     "source": ("creation" if attente(tete, par_issue)[1] is None
                                                else f"PR #{attente(tete, par_issue)[1]}")}
                                    if tete else None),
            "grains_crees_depuis_14j": sum(1 for g in grains if g["creee"] >= limite),
            "grains": len(grains),
            "historique": {"complet": bool(r["complete"]), "jusqu_a": r["jusqu_a"],
                           "filigrane": etat["filigrane"], "prs_lues": etat["prs_lues"],
                           "erreur": etat["erreur"],
                           "non_exactes": sum(1 for it in actives
                                              if not historique_exact(etat, it))},
            "monoculture": concentration(etat, maintenant),
            "decisions": len(decisions), "cadences_sous_7j": courtes}


# --- commandes ---------------------------------------------------------------

def tirer(n: int, issues: list[dict], dossier: Path, lire_page: LirePage | None,
          n_conteneurs: int = 15, decisions: dict[int, dict] | None = None,
          etat_decisions: str = "aucune", maintenant: str | None = None,
          prs_ouvertes: list[dict] | None = None, pages_max: int = 1000) -> dict:
    maintenant = maintenant or maintenant_iso()
    decisions = decisions or {}
    etat = lire_historique(dossier)
    limite = min((it.get("createdAt") or maintenant for it in issues), default=maintenant)
    pages = 0
    if lire_page is not None:
        pages = mettre_a_jour(etat, lire_page, limite, maintenant, pages_max,
                              sauver=lambda e: ecrire_historique(dossier, e))
        ecrire_historique(dossier, etat)
    urne = [it for it in issues if LABELS_URNE & set(it["labels_noms"])]
    pause = [it for it in issues if LABELS_PAUSE & set(it["labels_noms"])
             and not LABELS_URNE & set(it["labels_noms"])]
    exclus = {it["number"] for it in urne + pause}
    servables = [it for it in issues if it["number"] not in exclus]
    servis, conteneurs, retenues = ordonner(
        servables, etat["par_issue"], n, n_conteneurs, decisions, maintenant,
        exact=lambda it: historique_exact(etat, it),
        prs_ouvertes=index_prs_ouvertes(prs_ouvertes or []))
    urne.sort(key=lambda it: it.get("updatedAt") or "")
    return {"tapis": "simple",
            "ordre": ("attente depuis la derniere PR effective fusionnee (sinon la creation) ; "
                      "meme jour : consolidation, puis la plus ancienne ; retenue : le tampon"),
            "maintenant": maintenant, "ouvertes": len(issues), "urne": len(urne),
            "pause": len(pause), "en_attente": len(retenues), "decisions": etat_decisions,
            "pages_lues": pages,
            "prs_ouvertes": (f"{len(prs_ouvertes)} lues" if prs_ouvertes is not None
                             else "ILLISIBLES (non rendues a cote des grains)"),
            "couverture": couverture(servables, etat, retenues, servis, decisions, maintenant),
            "grains": servis, "conteneurs": conteneurs,
            "urne_plus_vieilles": [{"numero": it["number"], "titre": it.get("title") or ""}
                                   for it in urne[:20]]}


def texte(r: dict) -> str:
    c = r["couverture"]
    h = c["historique"]
    pl = c["plus_longue_attente"] or {}
    mono = c["monoculture"]
    hist = ("complet" if h["complet"] else
            f"INCOMPLET (remontee jusqu'au {str(h['jusqu_a'] or 'debut')[:10]}, "
            f"{h['non_exactes']} issues a l'attente surestimee)")
    if h["erreur"]:
        hist += f", panne : {h['erreur'][:120]}"
    top = ", ".join(f"#{t['numero']} {t['fusions']} ({round(100 * t['part'])} %)"
                    for t in mono["top"]) or "aucune"
    lignes = [(f"Tapis simple, {r['maintenant']} : {r['ouvertes']} issues ouvertes, "
               f"{r['urne']} dans l'urne, {r['pause']} en pause, {r['en_attente']} retenues "
               f"par le tampon ; decisions : {r['decisions']} ; PR ouvertes : "
               f"{r['prs_ouvertes']}."),
              f"Ordre : {r['ordre']}.",
              (f"Historique : {hist} ; {h['prs_lues']} PR fusionnees lues, filigrane "
               f"{h['filigrane']}, {r['pages_lues']} pages ce tirage."),
              (f"Couverture : {c['sans_pr_effective']} issues sans PR effective, "
               f"{c['attente_plus_de_14j']} attendent depuis plus de 14 j sur {c['actives']} ; "
               f"plus longue attente #{pl.get('numero')} (depuis "
               f"{str(pl.get('depuis'))[:10]}, {pl.get('source')}) ; "
               f"{c['grains_crees_depuis_14j']} grains sur {c['grains']} crees depuis "
               f"moins de 14 j ; cadences sous 7 j : {c['cadences_sous_7j'] or 'aucune'}."),
              (f"Monoculture {mono['heures']} h : {mono['fusions']} PR effectives fusionnees ; "
               f"en tete : {top}."),
              ""]
    # Le journal du tampon public : un tampon ecarte n'est jamais silencieux.
    for j in (r.get("tampons") or {}).get("journal") or ():
        lignes.append(f"Tampon #{j['numero']} -- {j['verdict']} (lane {j['lane'] or '?'}, "
                      f"{j['quand'] or '?'}) : {j['motif']}")
    for titre, liste in (("Grains (files des workers)", r["grains"]),
                         ("Conteneurs a decouper (coordinateur)", r["conteneurs"])):
        lignes.append(titre + " :")
        for i, g in enumerate(liste, 1):
            marques = []
            if g["consolidation"]:
                marques.append("consolidation")
            if not g["historique_exact"]:
                marques.append("historique incomplet")
            if g["prs_ouvertes"]:
                marques.append("PR ouverte " + ", ".join(f"#{p}" for p in g["prs_ouvertes"][:3]))
            m = f" [{' ; '.join(marques)}]" if marques else ""
            lignes.append(f"{i:3d}. #{g['numero']} attend depuis {g['attente_depuis'][:10]} "
                          f"({g['source']}), creee {g['creee'][:10]}{m} {g['titre'][:80]}")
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


def _planifier_tampon(args: argparse.Namespace) -> int:
    """``planifier --tampon`` : la decision devient un marqueur public par issue.

    Sechage par defaut : sans ``--poser``, la ligne est imprimee et le reseau
    n'est pas touche. Aucune decision partielle : les lignes de toutes les issues
    sont ecrites (et relues par le parseur) avant que la premiere soit postee.
    """
    if args.restants is not None:
        print("refuse : --restants est un champ du Project, absent du marqueur [TAMPON]",
              file=sys.stderr)
        return 2
    prochain, effacer = _date_decision(args)
    motif = verifier_decision(prochain, args.cadence, args.consolidation, maintenant_iso())
    if motif:
        print(f"refuse : {motif}", file=sys.stderr)
        return 2
    lignes: dict[int, str] = {}
    for num in args.numeros:
        try:
            lignes[num] = tapis_tampon.forme_tampon(
                args.lane or "", prochain=prochain, cadence=args.cadence,
                attend=args.attend, motif=args.motif, retire=effacer)
        except ValueError as exc:
            print(f"refuse : {exc}", file=sys.stderr)
            return 2
    if not args.poser:
        for num, ligne in lignes.items():
            print(f"#{num} : {ligne}")
        print(f"sechage : {len(lignes)} marqueur(s) a poser ; ajouter --poser pour poster.",
              file=sys.stderr)
        return 0
    for num, ligne in lignes.items():
        try:
            pose = tapis_tampon.poser_tampon(num, ligne)
        except (RuntimeError, subprocess.SubprocessError, OSError, ValueError) as exc:
            print(f"#{num} : tampon NON pose, ou pose et non relu : {exc}", file=sys.stderr)
            return 1
        print(f"#{num} : tampon pose (commentaire {pose['id']}) -- {ligne}")
    print(f"{len(lignes)} tampon(s) pose(s) ; l'index de recherche de GitHub les rend au "
          "tirage suivant, rarement a celui en cours.", file=sys.stderr)
    return 0


def _migrer(args: argparse.Namespace) -> int:
    """``migrer`` : chaque decision du Project devient un marqueur public.

    La lecture vient du Project, l'ecriture passe par ``forme_tampon`` puis
    ``poser_tampon`` : memes gardes que ``planifier --tampon``. Une issue dont le
    fil porte deja un tampon est passee -- le marqueur fait foi sur le Project,
    et un tampon migre laisserait la date ancienne l'emporter sur la decision
    d'un siege. Aucune decision partielle : toutes les lignes sont ecrites (et
    relues par le parseur) avant que la premiere soit postee.
    """
    if args.vider_projet and not args.poser:
        print("refuse : --vider-projet s'emploie avec --poser", file=sys.stderr)
        return 2
    try:
        tapis_tampon.siege(args.lane)
    except ValueError as exc:
        print(f"refuse : {exc}", file=sys.stderr)
        return 2
    cible = projet_cible()
    if args.projet:
        proprio, _, num = args.projet.partition("/")
        try:
            cible = (proprio, int(num)) if proprio else None
        except ValueError:
            cible = None
        if cible is None:
            print(f"refuse : --projet illisible ({args.projet}) : attendu <proprietaire/numero>",
                  file=sys.stderr)
            return 2
    if cible is None:
        print("aucun Project configure : --projet <proprietaire/numero> (ou `creer-projet` "
              "la premiere fois)", file=sys.stderr)
        return 1
    decisions_projet = lire_decisions_gh(*cible)
    if decisions_projet is None:
        print(f"Project {cible[0]}/{cible[1]} illisible (portee `read:project` requise) : "
              "rien n'est migre", file=sys.stderr)
        return 1
    try:
        issues = lister_issues()
    except (subprocess.SubprocessError, OSError, ValueError) as exc:
        print(f"liste des issues ouvertes impossible : {exc}", file=sys.stderr)
        return 1
    ouverts = {it["number"] for it in issues}
    demandes = set(args.numeros)
    visees = {n for n in decisions_projet if not demandes or n in demandes}
    candidats = {n: d for n, d in decisions_projet.items()
                 if n in visees and n in ouverts and (d.get("prochain") or d.get("cadence"))}
    fermees = sum(1 for n in visees if n not in ouverts)
    porteurs: set[int] = set()
    if candidats:
        # Un tampon deja en fil -- lu, ecarte ou retire -- fait foi sur le Project.
        tampons, journal = tapis_tampon.decisions_gh(issues, store_dir() / "tampons.json")
        porteurs = set(tampons) | {j["numero"] for j in journal if j["numero"]}
    aujourdhui = maintenant_iso()
    lignes: dict[int, str] = {}
    passes: list[int] = []
    refus: dict[int, str] = {}
    for num in sorted(candidats):
        if num in porteurs:
            passes.append(num)
            continue
        d = candidats[num]
        motif = verifier_decision(d.get("prochain"), d.get("cadence"), args.consolidation,
                                  aujourdhui)
        if not motif:
            try:
                lignes[num] = tapis_tampon.forme_tampon(
                    args.lane, prochain=d.get("prochain"), cadence=d.get("cadence"),
                    motif=args.motif or tapis_tampon.MOTIF_MIGRATION)
            except ValueError as exc:
                motif = str(exc)
        if motif:
            refus[num] = motif
    for num in sorted(demandes - set(decisions_projet)):
        print(f"#{num} : aucune decision dans le Project -- rien a migrer")
    if refus:
        for num, motif in sorted(refus.items()):
            print(f"#{num} : refuse -- {motif}", file=sys.stderr)
        print(f"refuse : {len(refus)} decision(s) non migree(s) (motifs ci-dessus) ; rien "
              "n'est poste -- "
              + ("une date a moins de 7 j exige --consolidation, sinon limiter aux numeros"
                 if any("moins de" in m for m in refus.values()) else
                 "corriger la cause ci-dessus"), file=sys.stderr)
        return 2
    for num in passes:
        print(f"#{num} : le fil porte deja un tampon -- passe")
    if not lignes:
        print(f"rien a migrer : {len(passes)} issue(s) portent deja un tampon, "
              f"{fermees} fermee(s).", file=sys.stderr)
        return 0
    if not args.poser:
        for num, ligne in lignes.items():
            print(f"#{num} : {ligne}")
        print(f"sechage : {len(lignes)} marqueur(s) a poser, {len(passes)} deja tamponnee(s), "
              f"{fermees} fermee(s) ; ajouter --poser pour poster"
              + (", --vider-projet pour retirer ensuite les dates du Project"
                 if args.vider_projet else "."), file=sys.stderr)
        return 0
    pid_champs: tuple[str, dict] | None = None
    if args.vider_projet:
        try:
            pid_champs = _projet_et_champs(*cible)
        except (subprocess.SubprocessError, OSError, ValueError, KeyError) as exc:
            print(f"Project {cible[0]}/{cible[1]} : champs illisibles ({exc}) ; les marqueurs "
                  "seront poses et le Project restera porte de ses dates", file=sys.stderr)
    poses = non_vides = 0
    for num, ligne in lignes.items():
        try:
            pose = tapis_tampon.poser_tampon(num, ligne)
        except (RuntimeError, subprocess.SubprocessError, OSError, ValueError) as exc:
            print(f"#{num} : tampon NON pose, ou pose et non relu : {exc}", file=sys.stderr)
            print(f"{poses} tampon(s) pose(s) avant l'arret ; la commande se relance : une "
                  "issue deja tamponnee est passee.", file=sys.stderr)
            return 1
        poses += 1
        print(f"#{num} : tampon pose (commentaire {pose['id']}) -- {ligne}")
        if args.vider_projet and pid_champs is not None:
            # Le Project ne se vide qu'apres le marqueur pose ET relu : la date a
            # alors une copie publique, relue mot pour mot.
            try:
                vide = effacer_decision_gh(pid_champs[0], pid_champs[1], cible[1], num,
                                           candidats[num])
            except (subprocess.SubprocessError, OSError, ValueError, KeyError) as exc:
                non_vides += 1
                print(f"#{num} : Project NON vide (portee `project` requise) : {exc}",
                      file=sys.stderr)
            else:
                print(f"#{num} : Project vide (Prochain tirage, Cadence)" if vide else
                      f"#{num} : absente du Project, rien a vider")
    if args.vider_projet and pid_champs is None:
        non_vides += poses
    print(f"{poses} tampon(s) pose(s), {len(passes)} passe(s), {fermees} fermee(s)"
          + (f", {non_vides} au Project NON vide(s)" if non_vides else "")
          + (" ; une issue passee garde sa date au Project (le tampon du fil fait foi)"
             if args.vider_projet and passes else "")
          + " ; l'index de recherche de GitHub les rend au tirage suivant, rarement a celui "
          "en cours.", file=sys.stderr)
    return 1 if non_vides else 0


def main(argv: list[str] | None = None) -> int:
    p = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    sous = p.add_subparsers(dest="cmd", required=True)
    t = sous.add_parser("tirer", help="rendre la tete de file")
    t.add_argument("--n", type=int, default=60)
    t.add_argument("--conteneurs", type=int, default=15, help="EPIC rendus a part")
    t.add_argument("--pages-max", type=int, default=1000,
                   help="pages de 50 PR lues au plus pour tenir l'historique")
    t.add_argument("--json", action="store_true")
    hi = sous.add_parser("historique", help="tenir l'historique des PR fusionnees, sans tirer")
    hi.add_argument("--pages-max", type=int, default=1000)
    pl = sous.add_parser("planifier", help="poser la decision de prochain tirage")
    pl.add_argument("numeros", nargs="+", type=int)
    quand = pl.add_mutually_exclusive_group()
    quand.add_argument("--dans", type=int, help="jours avant le prochain tirage")
    quand.add_argument("--le", help="date AAAA-MM-JJ du prochain tirage")
    quand.add_argument("--jamais", action="store_true", help="retenir l'issue indefiniment")
    quand.add_argument("--queue", action="store_true", help="effacer la date : retour en queue")
    quand.add_argument("--attend", help="avec --tampon : retenir jusqu'a la levee de #N ou Q<id>")
    pl.add_argument("--cadence", type=int, help="jours entre deux tirages (0 efface)")
    pl.add_argument("--restants", type=int, help="grains restants prevus")
    pl.add_argument("--consolidation", action="store_true",
                    help="autorise moins de 7 j (issues de consolidation seulement)")
    pl.add_argument("--tampon", action="store_true",
                    help="poser la decision en marqueur public [TAMPON], pas dans le Project")
    pl.add_argument("--lane", help="avec --tampon : la lane du siege qui pose")
    pl.add_argument("--motif", help="avec --tampon : la raison du decalage, une phrase")
    pl.add_argument("--poser", action="store_true",
                    help="avec --tampon : poster ; sans lui, la ligne est imprimee")
    cp = sous.add_parser("creer-projet", help="creer le Project des decisions et ses champs")
    cp.add_argument("--owner", default=DEPOT.split("/")[0])
    cp.add_argument("--titre", default="CoursIA -- Tapis")
    mi = sous.add_parser("migrer",
                         help="les decisions du Project deviennent des marqueurs [TAMPON]")
    mi.add_argument("numeros", nargs="*", type=int, help="limiter la migration a ces issues")
    mi.add_argument("--lane", help="la lane du siege qui pose les marqueurs")
    mi.add_argument("--projet", help="proprietaire/numero du Project (sinon celui configure)")
    mi.add_argument("--motif", help="la raison du decalage (sinon : date migree du Project)")
    mi.add_argument("--consolidation", action="store_true",
                    help="autorise moins de 7 j (issues de consolidation seulement)")
    mi.add_argument("--poser", action="store_true",
                    help="poster ; sans lui, les lignes sont imprimees")
    mi.add_argument("--vider-projet", action="store_true",
                    help="avec --poser : effacer ensuite la date (et la cadence) du Project, "
                         "une fois le marqueur pose et relu -- seulement quand le tirage de "
                         "main lit les tampons, sinon la retenue disparait")
    args = p.parse_args(argv)

    if args.cmd == "migrer":
        return _migrer(args)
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
        hors_tampon = [nom for nom, pose in (("--lane", args.lane), ("--motif", args.motif),
                                             ("--attend", args.attend), ("--poser", args.poser))
                       if pose]
        if hors_tampon and not args.tampon:
            print(f"refuse : {', '.join(hors_tampon)} s'emploie avec --tampon", file=sys.stderr)
            return 2
        if args.tampon:
            return _planifier_tampon(args)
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
    if args.cmd == "historique":
        dossier = store_dir()
        etat = lire_historique(dossier)
        maintenant = maintenant_iso()
        limite = min((it.get("createdAt") or maintenant for it in issues), default=maintenant)
        pages = mettre_a_jour(etat, lire_page_gh, limite, maintenant, args.pages_max,
                              sauver=lambda e: ecrire_historique(dossier, e))
        ecrire_historique(dossier, etat)
        r = etat["remontee"]
        print(f"{pages} pages lues ; remontee {'complete' if r['complete'] else 'en cours'} "
              f"(jusqu'au {r['jusqu_a']}) ; {etat['prs_lues']} PR lues ; "
              f"{len(etat['par_issue'])} issues visees ; panne : {etat['erreur'] or 'aucune'}.")
        return 0 if not etat["erreur"] else 1
    cible = projet_cible()
    decisions: dict[int, dict] = {}
    etat_dec = "aucun Project configure"
    if cible:
        projet_dec = lire_decisions_gh(*cible)
        decisions = projet_dec or {}
        etat_dec = (f"{cible[0]}/{cible[1]}" if projet_dec is not None
                    else f"{cible[0]}/{cible[1]} ILLISIBLE (tirage degrade, sans decisions)")
    # Le tampon public (#29540, T2) fait foi sur le Project : c'est le seul etat
    # que les trois sieges de coordination peuvent poser ET lire.
    tampons, journal = tapis_tampon.decisions_gh(issues, store_dir() / "tampons.json")
    decisions = {**decisions, **tampons}
    if tampons or journal:
        etat_dec += (f" ; {len(tampons)} tampon(s) [TAMPON], "
                     f"{sum(1 for j in journal if j['verdict'] != 'lu')} ecarte(s)")
    r = tirer(args.n, issues, store_dir(), lire_page_gh, args.conteneurs, decisions,
              etat_dec, prs_ouvertes=lister_prs_ouvertes_gh(), pages_max=args.pages_max)
    r["tampons"] = {"lus": len(tampons), "journal": journal}
    print(json.dumps(r, ensure_ascii=False, indent=1) if args.json else texte(r))
    return 0


if __name__ == "__main__":
    sys.exit(main())
