"""Tapis simple : servir d'abord l'issue qui attend une PR effective depuis le plus longtemps.

Ordre demande par le mainteneur (30/11, verbatim) : « Les issues servies en
premier sont celles dont la dernière PR effective est la plus ancienne et qui
n'ont pas [...] une date de reprise explicitement plus tardive », puis « à
[poids] égal, les issues les plus anciennes et les issues de consolidation
devraient être servies en premier ».

Une seule cle, l'echeance (D.2 de #29540) :

- base : la date de fusion de sa derniere PR **effective** -- le canon de
  ``service_effectif.py`` : ``#N`` du titre (convention ``Type(scope,#N)``),
  ``Closes|Fixes|Resolves|Part of #N`` du corps, ou lien de fermeture GitHub
  (``closingIssuesReferences``) ; sans PR effective, sa date de creation ;
- echeance : base + cadence -- 7 jours, ou celle du tampon -- ou la date de
  reprise du tampon si elle est plus tardive.

L'echeance la plus ancienne passe en tete : sans tampon, c'est l'attente la plus
longue, le decalage etant uniforme. A egalite (meme jour d'echeance), une issue
labellisee ``consolidation`` passe d'abord, puis la plus ancienne.

Tirage conservatif (D.4, point 2) : une echeance pas encore passee est **non
echue**. Elle n'entre dans une liste qu'apres toutes les echues de cette liste,
et seulement s'il reste de la place -- une issue avancee dans sa cadence ne
passe devant aucune issue en souffrance. Le texte du tirage la marque.

Ce qui ne compte pas : une simple mention ``#N`` dans un corps de PR, une
reference croisee, une PR ouverte ou fermee sans fusion, un claim, un tirage,
un dispatch, un commentaire. Une issue nommee souvent sans avancer reste donc
en tete. Les PR ouvertes qui la visent sont rendues a cote de chaque grain
(``prs_ouvertes``) : servir l'issue peut vouloir dire relire celle-la.

Seule retenue : le tampon d'avancement, la date de reprise explicite. Depuis
#29540 (T2), c'est le **tampon public** ``[TAMPON]``, en commentaire de l'issue
(``tapis_tampon.py``), pose par les trois sieges de coordination ; il prevaut
sur la date du Project des decisions (``planifier``), qui n'est plus l'etat du
tapis. Il ne donne aucune priorite : seul ``prochain:`` a venir retient (avec
``attend:``) ; ``cadence:`` deplace l'echeance sans retenir. Deux exclusions, par
label :
``candidate-delivered`` (l'urne de cloture, rendue a part) et ``pause``. Les
EPIC sont rendus dans une liste a part, ``conteneurs`` : leur tour venu, le
coordinateur leur decoupe une issue fille.

La **pose** -- ecrire une decision, dans le Project des decisions ou en marqueur
``[TAMPON]`` -- vit dans ``tapis_pose.py`` : ce module lit et ordonne, l'autre
ecrit. La ligne de commande reste celle-ci, qui delegue.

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

try:
    # La table des parents (lecture GraphQL, #29540 residu 3).
    import tapis_parents
except ImportError:  # importe en paquet : coordination.tapis_simple
    from coordination import tapis_parents

try:
    # La pose (ecriture). Importe ici, comme les autres freres : c'est cette
    # identite que ``main`` emploie, et un test qui remplace une fonction doit
    # viser ``tapis_simple.tapis_pose``, pas une seconde copie du module.
    import tapis_pose
except ImportError:  # importe en paquet : coordination.tapis_simple
    from coordination import tapis_pose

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
    (mandat du 19/11), sinon sa creation. ``parents`` (fille -> parent) vient de
    ``lister_parents`` ; sans elle, seule la PR de l'issue compte."""
    return service_effectif.attente(issue, par_issue, parents)


CADENCE_DEFAUT_J = 7


def echeance_de(issue: dict, par_issue: dict[int, list],
               parents: dict[int, int | None] | None = None,
               decision: dict | None = None) -> str:
    """L'echeance de l'issue, a minuit (D.2 de #29540) :
    ``max(tampon.prochain, base + cadence)``. La base est son attente -- derniere
    PR effective, ou celle d'une fille, sinon creation ; la cadence est celle du
    tampon, sinon ``CADENCE_DEFAUT_J``. Le tampon deplace l'echeance ; il ne
    compte jamais comme avancee."""
    base, _ = attente(issue, par_issue, parents)
    decision = decision or {}
    e = plus_jours(base, int(decision.get("cadence") or CADENCE_DEFAUT_J))
    prochain = decision.get("prochain")
    if prochain:
        e = max(e, str(prochain)[:10] + "T00:00:00Z")
    return e


def cle_de_tri(issue: dict, par_issue: dict[int, list],
               parents: dict[int, int | None] | None = None,
               decisions: dict[int, dict] | None = None) -> tuple[str, int, str, int]:
    """Le jour de l'echeance, puis la consolidation, puis la creation (D.2)."""
    e = echeance_de(issue, par_issue, parents, (decisions or {}).get(issue["number"]))
    return (e[:10], 0 if est_consolidation(issue) else 1,
            issue.get("createdAt") or "", issue["number"])


def echeance(decision: dict | None, derniere_pr: str | None) -> str | None:
    """Date avant laquelle le tampon retient l'issue, ou ``None`` (D.2, ``retenue``).

    Seule la date de reprise retient : ``prochain:`` encore devant la derniere PR
    effective, ou ``attend:``, qui pose la sentinelle. Une date ``prochain`` que
    une PR effective a rattrapee ne retient plus. La ``cadence`` ne retient
    jamais : elle deplace l'echeance (``echeance_de``) -- une issue avancee dans
    sa cadence reste servable, apres toutes les echues (D.4). Le tampon ne donne
    aucune priorite : echue, l'issue reprend sa place.
    """
    if not decision:
        return None
    prochain = decision.get("prochain")
    if prochain:
        p = str(prochain)[:10] + "T00:00:00Z"
        if not derniere_pr or derniere_pr < p:
            return p
    return None


def ordonner(issues: list[dict], par_issue: dict[int, list], n: int, n_conteneurs: int = 15,
             decisions: dict[int, dict] | None = None, maintenant: str | None = None,
             exact: Callable[[dict], bool] | None = None,
             prs_ouvertes: dict[int, list[int]] | None = None,
             parents: dict[int, int | None] | None = None,
             ) -> tuple[list[dict], list[dict], list[int]]:
    """Rend les ``n`` premiers grains, les ``n_conteneurs`` premiers conteneurs et les
    issues retenues par le tampon. ``parents`` propage la derniere PR d'une fille
    vers son parent dans la cle (mandat du 19/11, sans remontee recursive).

    Les listes suivent l'echeance (D.2) : une issue non echue n'y entre donc
    qu'apres toutes les echues de sa liste, et seulement s'il reste de la place
    (D.4, tirage conservatif). Chaque entree porte ``echeance`` et ``echue``."""
    decisions = decisions or {}
    maintenant = maintenant or maintenant_iso()
    exact = exact or (lambda it: True)
    prs_ouvertes = prs_ouvertes or {}
    servis: list[dict] = []
    conteneurs: list[dict] = []
    retenues: list[int] = []
    for it in sorted(issues, key=lambda i: cle_de_tri(i, par_issue, parents, decisions)):
        num = it["number"]
        depuis, pr = attente(it, par_issue, parents)
        derniere = depuis if pr is not None else None
        e = echeance(decisions.get(num), derniere)
        if e is not None and e > maintenant:
            retenues.append(num)
            continue
        if len(servis) >= n and len(conteneurs) >= n_conteneurs:
            continue
        d = decisions.get(num) or {}
        ech = echeance_de(it, par_issue, parents, d)
        entree = {"numero": num, "titre": it.get("title") or "",
                  "attente_depuis": depuis, "attente_jours": jours_entre(depuis, maintenant),
                  "echeance": ech, "echue": ech <= maintenant,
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


def lister_parents(taille: int = 100, pages_max: int = 20) -> dict[int, int] | None:
    """La table fille -> parent des issues ouvertes, ou ``None`` si illisible.

    La lecture vit dans ``tapis_parents`` : elle recoit l'identite du lecteur en
    premier argument, comme la pose -- un import mutuel fabriquerait une seconde
    copie du module.
    """
    return tapis_parents.lister_parents(sys.modules[__name__], taille, pages_max)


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
               decisions: dict[int, dict], maintenant: str,
               parents: dict[int, int | None] | None = None) -> dict:
    """Ce que le mainteneur demande de surveiller : les issues qui attendent, et la
    part d'issues recentes en tete (« le servicing d'issues récentes uniquement »).
    ``parents`` : meme table que ``ordonner``, pour que la couverture voie la PR
    d'une fille comme une avancee de son parent."""
    limite = plus_jours(maintenant, -VIEILLE_JOURS)
    tenues = set(retenues)
    actives = [it for it in servables if it["number"] not in tenues]
    par_issue = etat["par_issue"]
    sans_pr = sum(1 for it in actives if attente(it, par_issue, parents)[1] is None)
    longue = sum(1 for it in actives if attente(it, par_issue, parents)[0] < limite)
    tete = min(actives, key=lambda i: cle_de_tri(i, par_issue, parents)) if actives else None
    courtes = sorted(n for n, d in decisions.items()
                     if d.get("cadence") and d["cadence"] < CADENCE_MIN)
    r = etat["remontee"]
    return {"actives": len(actives), "sans_pr_effective": sans_pr,
            "attente_plus_de_14j": longue, "retenues": len(tenues),
            "plus_longue_attente": ({"numero": tete["number"],
                                     "depuis": attente(tete, par_issue, parents)[0],
                                     "source": ("creation" if attente(tete, par_issue, parents)[1] is None
                                                else f"PR #{attente(tete, par_issue, parents)[1]}")}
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
          prs_ouvertes: list[dict] | None = None, pages_max: int = 1000,
          parents: dict[int, int | None] | None = None,
          etat_parents: str = "non demandee") -> dict:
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
        prs_ouvertes=index_prs_ouvertes(prs_ouvertes or []), parents=parents)
    urne.sort(key=lambda it: it.get("updatedAt") or "")
    non_echues = sum(1 for g in servis + conteneurs if not g["echue"])
    return {"tapis": "simple",
            "ordre": ("echeance croissante -- la date de la derniere PR effective fusionnee "
                      "-- la sienne, ou celle d'une fille quand la table des parents est "
                      "lue -- sinon la creation, plus la cadence (7 jours, ou celle du "
                      "tampon), ou la date de reprise du tampon si elle est plus tardive ; "
                      "meme jour : consolidation, puis la plus ancienne ; non echue : "
                      "servie apres toutes les echues de sa liste ; retenue : prochain a "
                      "venir seulement"),
            "maintenant": maintenant, "ouvertes": len(issues), "urne": len(urne),
            "pause": len(pause), "en_attente": len(retenues), "non_echues": non_echues,
            "decisions": etat_decisions,
            "pages_lues": pages, "parents": etat_parents,
            "prs_ouvertes": (f"{len(prs_ouvertes)} lues" if prs_ouvertes is not None
                             else "ILLISIBLES (non rendues a cote des grains)"),
            "couverture": couverture(servables, etat, retenues, servis, decisions, maintenant,
                                     parents),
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
               f"par le tampon ; non echues servies : {r['non_echues']} ; decisions : "
               f"{r['decisions']} ; PR ouvertes : "
               f"{r['prs_ouvertes']} ; parents : {r['parents']}."),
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
            if not g["echue"]:
                marques.append(f"non echue, echeance {g['echeance'][:10]}")
            if not g["historique_exact"]:
                marques.append("historique incomplet")
            if g["prs_ouvertes"]:
                marques.append("PR ouverte " + ", ".join(f"#{p}" for p in g["prs_ouvertes"][:3]))
            m = f" [{' ; '.join(marques)}]" if marques else ""
            lignes.append(f"{i:3d}. #{g['numero']} attend depuis {g['attente_depuis'][:10]} "
                          f"({g['source']}), creee {g['creee'][:10]}{m} {g['titre'][:80]}")
        lignes.append("")
    return "\n".join(lignes)


def main(argv: list[str] | None = None) -> int:
    p = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    sous = p.add_subparsers(dest="cmd", required=True)
    t = sous.add_parser("tirer", help="rendre la tete de file")
    t.add_argument("--n", type=int, default=60)
    t.add_argument("--conteneurs", type=int, default=15, help="EPIC rendus a part")
    t.add_argument("--pages-max", type=int, default=1000,
                   help="pages de 50 PR lues au plus pour tenir l'historique")
    t.add_argument("--json", action="store_true")
    t.add_argument("--sans-parents", action="store_true",
                   help="ne pas lire la table fille -> parent (mesure du delta, diagnostic)")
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
    # La pose recoit l'identite que l'appelant tient deja : c'est elle que les
    # remplacements visent (tapis_simple.projet_cible, ._graphql, .lire_decisions_gh).
    base = sys.modules[__name__]
    tapis_pose.ajouter_sous_commandes(sous, base)
    args = p.parse_args(argv)

    if args.cmd == "migrer":
        return tapis_pose.migrer(args, base)
    if args.cmd == "creer-projet":
        return tapis_pose.creer_projet(args, base)
    if args.cmd == "planifier":
        hors_tampon = [nom for nom, pose in (("--lane", args.lane), ("--motif", args.motif),
                                             ("--attend", args.attend), ("--poser", args.poser))
                       if pose]
        if hors_tampon and not args.tampon:
            print(f"refuse : {', '.join(hors_tampon)} s'emploie avec --tampon", file=sys.stderr)
            return 2
        if args.tampon:
            return tapis_pose.planifier_tampon(args, base)
        return tapis_pose.planifier_projet(args, base)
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
    parents = None if args.sans_parents else lister_parents()
    if args.sans_parents:
        etat_parents = "non demandee (--sans-parents)"
    elif parents is None:
        etat_parents = "ILLISIBLE -- tirage sans propagation fille -> parent"
        print("avertissement : table des parents illisible (portee `repo` requise) ; le "
              "tirage ne compte pas la PR d'une fille comme une avancee de son parent",
              file=sys.stderr)
    else:
        etat_parents = f"{len(parents)} paire(s)"
    r = tirer(args.n, issues, store_dir(), lire_page_gh, args.conteneurs, decisions,
              etat_dec, prs_ouvertes=lister_prs_ouvertes_gh(), pages_max=args.pages_max,
              parents=parents, etat_parents=etat_parents)
    r["tampons"] = {"lus": len(tampons), "journal": journal}
    print(json.dumps(r, ensure_ascii=False, indent=1) if args.json else texte(r))
    return 0


if __name__ == "__main__":
    sys.exit(main())
