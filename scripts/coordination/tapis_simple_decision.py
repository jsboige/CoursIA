"""La COUCHE DE DECISION du tapis simple (#26364, tranche T7).

``scripts/coordination/tapis_simple.py`` (l'organe) MESURE : il lit l'historique
sur disque, interroge GitHub (``gh``), lit l'horloge, attribue le siege de fusion
et persiste l'alarme. Ce module ne mesure RIEN : il recoit des textes ou des
structures DEJA lues et rend des structures.

Ce que ce module decide
-----------------------
* les DATES du tapis (``plus_jours``, ``moins_heures``, ``jours_entre``) ;
* les PREDICATS d'une issue (``est_conteneur``, ``est_consolidation``) et ses
  CIBLES de PR (``cibles_de_pr``, canon ``service_effectif``) ;
* l'ATTENTE et l'ECHEANCE d'une issue (``attente``, ``echeance_de``, ``echeance``)
  et la CLE de tri (``cle_de_tri``) ;
* le TIRAGE conservatif (``ordonner``) et l'index des PR ouvertes ;
* l'HISTORIQUE (``historique_vide``, ``historique_exact``, ``noter``,
  ``mettre_a_jour``) : ce qui se range, se filtre et se replie ;
* les DECISIONS du Project (``decisions_des_items``) et la garde du tampon
  (``verifier_decision``) ;
* la COUVERTURE (``couverture``) : ce qui attend, ce qui est recent, ce qui reste.

Ce qui reste dans l'organe
--------------------------
Les effets et ce qui les porte : la lecture et l'ecriture de
``historique.json``, les appels ``gh`` et GraphQL, l'horloge
(``maintenant_iso``), l'alarme de monoculture (``tapis_alarme``), le siege de
fusion (``seat_production.pr_seat``), les types d'erreur de lecture des pages et
le tirage complet ``tirer`` (disque, reseau, horloge, persistance de l'alarme).
L'organe fournit ces dependances a ce module :

- ``ordonner`` et ``mettre_a_jour`` ne lisent jamais l'horloge : ``maintenant`` est
  toujours passe ;
- ``noter`` et ``mettre_a_jour`` recoivent ``siege_de``, l'attribution du siege de
  fusion (canon ``seat_production.pr_seat``, jamais devine), appelee seulement
  pour une fusion recente qui vise au moins une issue ;
- ``couverture`` recoit ``concentration``, la mesure d'alarme de ``tapis_alarme``.

Le module est PUR : ni lecture de fichier, ni appel reseau, ni ecriture, ni code
de sortie, ni lecture de l'horloge, ni journalisation, ni ``print``. Il n'importe
jamais l'organe -- la fleche est a sens unique. Son contrat de purete est verifie
sur son ARBRE SYNTAXTIQUE par ``scripts/tests/test_tapis_simple_decision.py``.

Aucune decision n'est dupliquee : l'organe re-exporte les noms de ce module dans
son propre espace de noms ; le comportement observable ne change pas.
"""
from __future__ import annotations

import re
from collections.abc import Callable
from datetime import datetime, timedelta

try:
    import service_effectif
except ImportError:  # importe en paquet : coordination.tapis_simple_decision
    from coordination import service_effectif

try:
    # La ligne de couverture D.7 (#29540, T5), module pur lui aussi.
    import tapis_couverture
except ImportError:  # importe en paquet : coordination.tapis_simple_decision
    from coordination import tapis_couverture

DEPOT = "jsboige/CoursIA"
LABEL_CONSOLIDATION = "consolidation"
CONTENEUR_RE = re.compile(r"\b(EPIC|Epic|epic|umbrella|Umbrella|Tracker|parapluie)\b")
PAGE = 50
PAGES_REPLI = (20, 5)
MARGE_FILIGRANE_H = 2
RECENTES_J = 7
SAUVER_TOUTES = 20
JAMAIS = "2099-12-31"
CADENCE_DEFAUT_J = 7
CHAMP_PROCHAIN = "Prochain tirage"
CHAMP_CADENCE = "Cadence (j)"
CHAMP_RESTANTS = "Grains restants"
CADENCE_MIN = 7
VIEILLE_JOURS = 14

# lire_page(ordre, curseur, taille) -> (noeuds, pageInfo) ; leve en cas de panne.
LirePage = Callable[[str, "str | None", int], "tuple[list[dict], dict]"]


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


def noter(etat: dict, pr: dict, maintenant: str, *,
          siege_de: Callable[[dict], str]) -> None:
    """Range une PR lue : pour chaque issue visee, la fusion la plus recente.

    L'ecriture du cache ``par_issue`` est celle du canon (``service_effectif.noter``,
    #29540 T1) ; ce module ne tient plus que la liste des fusions recentes, qui
    sert a la mesure de concentration et n'est pas une avancee.

    Le siege de la fusion est garde pour l'alarme de monoculture (#29540, T3-b) :
    canon ``seat_production.pr_seat``, jamais devine, fourni par l'organe sous
    forme de ``siege_de(pr)``. Les entrees de l'ancienne forme (2-tuplet) sont
    lues par ``tapis_alarme.mesurer`` (``sieges_inconnus``)."""
    quand = pr.get("mergedAt")
    if not quand:
        return
    cibles = service_effectif.noter(etat["par_issue"], pr)
    if cibles and quand >= plus_jours(maintenant, -RECENTES_J):
        etat["recentes"][int(pr["number"])] = [quand, sorted(cibles), siege_de(pr)]


def _page(lire_page: LirePage, ordre: str, curseur: str | None, *,
          erreurs: tuple[type[BaseException], ...]) -> tuple[list[dict], dict]:
    """Une page, en repliant sa taille si elle echoue (502 sur les corps longs).

    ``erreurs`` est le tuple des exceptions que la lecture peut lever : il est
    fourni par l'organe, car les pannes de ``gh`` (``subprocess.SubprocessError``)
    sont du domaine de la mesure, pas de la decision."""
    derniere: Exception | None = None
    for taille in (PAGE, *PAGES_REPLI):
        try:
            return lire_page(ordre, curseur, taille)
        except erreurs as exc:
            derniere = exc
    raise ValueError(f"page {ordre} illisible : {derniere}")


def mettre_a_jour(etat: dict, lire_page: LirePage, limite_creation: str, maintenant: str,
                  pages_max: int = 1000,
                  sauver: Callable[[dict], None] | None = None, *,
                  siege_de: Callable[[dict], str],
                  erreurs: tuple[type[BaseException], ...] = (ValueError, OSError, KeyError)
                  ) -> int:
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
            noeuds, info = _page(lire_page, "UPDATED_AT", curseur, erreurs=erreurs)
            pages += 1
            for pr in noeuds:
                noter(etat, pr, maintenant, siege_de=siege_de)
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
            noeuds, info = _page(lire_page, "CREATED_AT", r["curseur"], erreurs=erreurs)
            pages += 1
            for pr in noeuds:
                noter(etat, pr, maintenant, siege_de=siege_de)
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
    effective, ou ``attend:``, qui pose la sentinelle -- ``attend:`` n'est pas lu
    ici : ``tapis_tampon.decision`` le traduit en ``prochain: JAMAIS`` tant que sa
    condition est ouverte, et ne pose aucun ``prochain`` quand elle est levee ;
    il arrive donc dans le champ ``prochain``, le seul que cette fonction lise.
    Une date ``prochain`` qu'une PR effective a rattrapee ne retient plus. La
    ``cadence`` ne retient jamais : elle deplace l'echeance (``echeance_de``) --
    une issue avancee dans sa cadence reste servable, apres toutes les echues
    (D.4). Le tampon ne donne aucune priorite : echue, l'issue reprend sa place.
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
    (D.4, tirage conservatif). Chaque entree porte ``echeance`` et ``echue``.

    ``maintenant`` est REQUIS : le module ne lit pas l'horloge ; l'organe lui
    passe l'instant du tirage."""
    if not maintenant:
        raise ValueError("maintenant est requis : le module ne lit pas l'horloge")
    decisions = decisions or {}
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

def couverture(servables: list[dict], etat: dict, retenues: list[int], grains: list[dict],
               decisions: dict[int, dict], maintenant: str,
               parents: dict[int, int | None] | None = None, *,
               concentration: Callable[..., dict]) -> dict:
    """Ce que le mainteneur demande de surveiller : les issues qui attendent, et la
    part d'issues recentes en tete (« le servicing d'issues récentes uniquement »).
    ``parents`` : meme table que ``ordonner``, pour que la couverture voie la PR
    d'une fille comme une avancee de son parent.

    La mesure de monoculture est fournie par l'organe (``concentration``,
    delegation a ``tapis_alarme.mesurer``) : ce module ne connait pas l'alarme."""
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
    mono = concentration(etat, maintenant, parents=parents)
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
            "monoculture": mono,
            "decisions": len(decisions), "cadences_sous_7j": courtes,
            # D.7 (#29540, T5) : les metriques et leurs seuils, sur les actives.
            "d7": tapis_couverture.mesurer(actives, etat, decisions, parents, maintenant,
                                           mono, attente=attente, echeance_de=echeance_de)}
