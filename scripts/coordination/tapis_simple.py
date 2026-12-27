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
ecrit. Le texte du tirage est rendu par ``tapis_simple_texte.py`` (extraction
pour tenir le plafond des lignes), re-exporte ici sous ``texte``. La ligne de
commande reste celle-ci, qui delegue.

Depuis #29540 (T4-b), le tirage rend aussi les **files d'actions par role**
(D.5) : la tete classee par ``tapis_files.classer`` (T4-a, pur), sur des claims
lus **en groupe** au moment du tirage (``lire_claims_gh``) -- une seule lecture
des fils des numeros de la tete, jamais issue par issue. Une lecture echouee
se dit (``claims_lecture``, ``claims_lus``), elle ne laisse jamais croire
« sans claim ». ``--sans-files`` saute ce bloc.

La couche de **decision** -- dates, predicats, echeances, cle de tri, tirage
conservatif, historique, decisions du Project, garde du tampon, couverture --
vit dans ``tapis_simple_decision.py``, un module pur re-exporte ici sous ses
anciens noms. L'organe MESURE (disque, reseau, horloge, siege de fusion, alarme)
et lui passe ce qu'il a lu.

L'historique des PR fusionnees vit dans ``store_dir()/historique.json`` : une
remontee unique (les PR creees jusqu'a la plus vieille issue ouverte, par pages
de 50, reprise la ou elle s'est arretee), puis, a chaque tirage, les seules PR
modifiees depuis le filigrane.

Usage ::

    python scripts/coordination/tapis_simple.py tirer [--n 60] [--conteneurs 15] [--json]
    python scripts/coordination/tapis_simple.py tirer --dashboard-line  # couverture D.7
    python scripts/coordination/tapis_simple.py tirer --sans-files      # sans files d'actions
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
import subprocess
import sys
from collections.abc import Callable
from datetime import datetime, timezone
from pathlib import Path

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

try:
    # La sortie texte du tirage (le rendu de ``tirer``) : extraite pour tenir le
    # plafond des scripts neufs. Le frere n'importe jamais ce module.
    import tapis_simple_texte
except ImportError:  # importe en paquet : coordination.tapis_simple
    from coordination import tapis_simple_texte

try:
    # L'alarme de monoculture (D.4 point 4, #29540 T3-b) : mesure, seuils,
    # persistance. L'attribution des sieges reste le canon de ``seat_production``.
    import tapis_alarme
    import seat_production
except ImportError:  # importe en paquet : coordination.tapis_simple
    from coordination import tapis_alarme
    from coordination import seat_production

try:
    # La couche de DECISION du tapis (pure : ni disque, ni reseau, ni horloge).
    # L'organe la re-exporte sous ses anciens noms et garde les enveloppes qui
    # lui passent l'horloge, le siege de fusion, la mesure d'alarme et les
    # types d'erreur de lecture des pages. La fleche est a sens unique.
    import tapis_simple_decision
    import tapis_couverture
except ImportError:  # importe en paquet : coordination.tapis_simple
    from coordination import tapis_simple_decision
    from coordination import tapis_couverture

try:
    # Les files d'actions par role (D.5, #29540 T4-a : classification pure) et
    # la lecture groupee des claims (T4-b : le tirage les lit lui-meme, en une
    # seule passe sur les numeros de sa tete, jamais issue par issue).
    import tapis_files
    import claims_sans_avancee
except ImportError:  # importe en paquet : coordination.tapis_simple
    from coordination import tapis_files
    from coordination import claims_sans_avancee

# Les labels propres au tirage (urne de cloture, pause) restent dans l'organe :
# ils filtrent les issues lues, ils ne decident pas de l'ordre.
LABELS_URNE = {"candidate-delivered"}
LABELS_PAUSE = {"pause"}

# --- re-exports de la couche de decision (tapis_simple_decision) -------------
# L'organe garde la MESURE (disque, reseau, horloge, siege de fusion, alarme) et
# re-exporte ici la DECISION sous ses anciens noms : appelants et suites sont
# inchanges. Les constantes ont une seule source, le module pur.
DEPOT = tapis_simple_decision.DEPOT
LABEL_CONSOLIDATION = tapis_simple_decision.LABEL_CONSOLIDATION
CONTENEUR_RE = tapis_simple_decision.CONTENEUR_RE
PAGE = tapis_simple_decision.PAGE
PAGES_REPLI = tapis_simple_decision.PAGES_REPLI
MARGE_FILIGRANE_H = tapis_simple_decision.MARGE_FILIGRANE_H
RECENTES_J = tapis_simple_decision.RECENTES_J
SAUVER_TOUTES = tapis_simple_decision.SAUVER_TOUTES
LirePage = tapis_simple_decision.LirePage
JAMAIS = tapis_simple_decision.JAMAIS
CADENCE_DEFAUT_J = tapis_simple_decision.CADENCE_DEFAUT_J
CHAMP_PROCHAIN = tapis_simple_decision.CHAMP_PROCHAIN
CHAMP_CADENCE = tapis_simple_decision.CHAMP_CADENCE
CHAMP_RESTANTS = tapis_simple_decision.CHAMP_RESTANTS
CADENCE_MIN = tapis_simple_decision.CADENCE_MIN
VIEILLE_JOURS = tapis_simple_decision.VIEILLE_JOURS
plus_jours = tapis_simple_decision.plus_jours
moins_heures = tapis_simple_decision.moins_heures
jours_entre = tapis_simple_decision.jours_entre
cibles_de_pr = tapis_simple_decision.cibles_de_pr
historique_vide = tapis_simple_decision.historique_vide
historique_exact = tapis_simple_decision.historique_exact
est_conteneur = tapis_simple_decision.est_conteneur
est_consolidation = tapis_simple_decision.est_consolidation
attente = tapis_simple_decision.attente
echeance_de = tapis_simple_decision.echeance_de
cle_de_tri = tapis_simple_decision.cle_de_tri
echeance = tapis_simple_decision.echeance
index_prs_ouvertes = tapis_simple_decision.index_prs_ouvertes
decisions_des_items = tapis_simple_decision.decisions_des_items
verifier_decision = tapis_simple_decision.verifier_decision


def maintenant_iso() -> str:
    return datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")


def store_dir() -> Path:
    if os.environ.get("TAPIS_SIMPLE_DIR"):
        return Path(os.environ["TAPIS_SIMPLE_DIR"])
    base = os.environ.get("LOCALAPPDATA") or str(Path.home() / ".local" / "share")
    return Path(base) / "CoursIA" / "tapis_simple"


# --- l'historique des PR fusionnees ------------------------------------------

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


# L'enveloppe de ``noter`` : le module decide ce qui se range, l'organe
# attribue le siege de fusion (canon ``seat_production.pr_seat``, jamais devine).
def noter(etat: dict, pr: dict, maintenant: str) -> None:
    """Range une PR lue : pour chaque issue visee, la fusion la plus recente.

    L'ecriture du cache ``par_issue`` est celle du canon (``service_effectif.noter``,
    #29540 T1) ; la decision vit dans ``tapis_simple_decision.noter``."""
    return tapis_simple_decision.noter(etat, pr, maintenant,
                                       siege_de=seat_production.pr_seat)


# Les types d'erreur que la lecture des pages peut lever : ``subprocess`` est du
# domaine de la mesure, pas de la decision -- l'organe les passe au module.
_ERREURS_PAGE = (subprocess.SubprocessError, OSError, ValueError, KeyError)


def _page(lire_page: LirePage, ordre: str, curseur: str | None) -> tuple[list[dict], dict]:
    """Une page, en repliant sa taille si elle echoue (502 sur les corps longs)."""
    return tapis_simple_decision._page(lire_page, ordre, curseur,
                                       erreurs=_ERREURS_PAGE)


def mettre_a_jour(etat: dict, lire_page: LirePage, limite_creation: str, maintenant: str,
                  pages_max: int = 1000,
                  sauver: Callable[[dict], None] | None = None) -> int:
    """Met l'historique a jour ; rend le nombre de pages lues. Une panne se note dans
    ``etat['erreur']`` et n'interrompt pas le tirage."""
    return tapis_simple_decision.mettre_a_jour(
        etat, lire_page, limite_creation, maintenant, pages_max, sauver,
        siege_de=seat_production.pr_seat, erreurs=_ERREURS_PAGE)


# --- l'ordre -----------------------------------------------------------------

# L'enveloppe de ``ordonner`` : l'organe fournit l'horloge quand l'appelant ne
# l'a pas passee (comportement historique) ; le module decide tout le reste.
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
    return tapis_simple_decision.ordonner(
        issues, par_issue, n, n_conteneurs, decisions,
        maintenant or maintenant_iso(), exact, prs_ouvertes, parents)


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
  nodes{ number title body mergedAt updatedAt createdAt headRefName author{login}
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


def lire_claims_gh(numeros: list[int]) -> dict | None:
    """Les claims actifs des numeros de la tete, en une lecture GROUPEE (T4-b).

    Deux passes, celles de ``claims_sans_avancee`` : la premiere isole les
    issues qui portent un claim actif (issues seules), la seconde lit les PRs
    par la timeline de CES issues seulement. Avec le seuil 0, la sortie rend
    **tous** les claims actifs -- c'est l'entree que ``tapis_files.classer``
    attend (T4-a) : un claim recent doit y figurer, sinon son grain retombe
    dans ``worker``. Rend ``None`` si la lecture echoue : l'appelant le dit,
    il ne laisse jamais croire « sans claim ».
    """
    if not numeros:
        return None
    try:
        maintenant = claims_sans_avancee.maintenant_utc()
        issues = list(claims_sans_avancee.lire_issues_gh(sorted(set(numeros))).values())
        prealable = claims_sans_avancee.analyser_claims(issues, [], maintenant, 0.0)
        candidats = sorted({int(e["issue"]) for e in prealable["claims"]})
        prs: list[dict] = []
        if candidats:
            prs, _ = claims_sans_avancee.lire_references_pr(candidats)
        return claims_sans_avancee.analyser_claims(issues, prs, maintenant, 0.0)
    except (RuntimeError, OSError, subprocess.SubprocessError, ValueError) as exc:
        print(f"avertissement : claims illisibles ({exc}) ; les files d'actions "
              "se rendent sans relance ni en_service", file=sys.stderr)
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


# --- couverture : le tapis atteint-il les issues en souffrance ? ---------------

def concentration(etat: dict, maintenant: str, heures: int = 24,
                  parents: dict[int, int | None] | None = None) -> dict:
    """Les PR effectives fusionnees sur ``heures``, et les issues qui les concentrent.

    La mesure et le verdict d'alarme vivent dans ``tapis_alarme`` (#29540, T3-b,
    D.4 point 4) : les producteurs bonus sont retires du denominateur, et les
    seuils top 1, top 10 et famille (parent EPIC) sont verifies.
    """
    return tapis_alarme.mesurer(etat["recentes"], maintenant, heures, parents)


# L'enveloppe de ``couverture`` : l'organe fournit la mesure d'alarme
# (``concentration``, delegation a ``tapis_alarme.mesurer``) ; le module decide
# le reste (actives, attentes, recentes, historique, cadences).
def couverture(servables: list[dict], etat: dict, retenues: list[int], grains: list[dict],
               decisions: dict[int, dict], maintenant: str,
               parents: dict[int, int | None] | None = None) -> dict:
    """Ce que le mainteneur demande de surveiller : les issues qui attendent, et la
    part d'issues recentes en tete (« le servicing d'issues récentes uniquement »).
    ``parents`` : meme table que ``ordonner``, pour que la couverture voie la PR
    d'une fille comme une avancee de son parent."""
    return tapis_simple_decision.couverture(
        servables, etat, retenues, grains, decisions, maintenant, parents,
        concentration=concentration)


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
    # Alarme de monoculture (#29540, T3-b, D.4 point 4) : le tirage exclut
    # l'issue ou la famille fautive du tirage precedent, jusqu'au retour sous le
    # seuil. L'exclusion porte sur le tirage, jamais sur une fusion deja faite ;
    # la mesure est re-faite a chaque tirage et persistee pour le suivant.
    mesure = tapis_alarme.mesurer(etat["recentes"], maintenant, 24, parents)
    inertees = tapis_alarme.charger(dossier)
    exclues = set(inertees["issues"]) | set(tapis_alarme.membres_famille(
        parents, inertees["familles"], [it["number"] for it in servables]))
    candidats = [it for it in servables if it["number"] not in exclues]
    servis, conteneurs, retenues = ordonner(
        candidats, etat["par_issue"], n, n_conteneurs, decisions, maintenant,
        exact=lambda it: historique_exact(etat, it),
        prs_ouvertes=index_prs_ouvertes(prs_ouvertes or []), parents=parents)
    tapis_alarme.sauver(dossier, mesure, maintenant)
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
            "alarme": {"active": mesure["active"], "motifs": mesure["motifs"],
                       "exclues": sorted(exclues), "heures": 24,
                       "top1": mesure["top1"], "top10": mesure["top10"],
                       "famille": mesure["famille"],
                       "bonus_ecartes": mesure["bonus_ecartes"],
                       "sieges_inconnus": mesure["sieges_inconnus"]},
            "couverture": couverture(servables, etat, retenues, servis, decisions, maintenant,
                                     parents),
            "grains": servis, "conteneurs": conteneurs,
            "urne_plus_vieilles": [{"numero": it["number"], "titre": it.get("title") or ""}
                                   for it in urne[:20]]}


# La sortie texte du tirage vit dans tapis_simple_texte (extraction pour tenir
# le plafond de lignes de ce module) ; l'alias garde les appelants intacts
# (main, tests) : ``tapis_simple.texte`` est la fonction du frere.
texte = tapis_simple_texte.texte


def main(argv: list[str] | None = None) -> int:
    p = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    sous = p.add_subparsers(dest="cmd", required=True)
    t = sous.add_parser("tirer", help="rendre la tete de file")
    t.add_argument("--n", type=int, default=60)
    t.add_argument("--conteneurs", type=int, default=15, help="EPIC rendus a part")
    t.add_argument("--pages-max", type=int, default=1000,
                   help="pages de 50 PR lues au plus pour tenir l'historique")
    t.add_argument("--json", action="store_true")
    t.add_argument("--dashboard-line", action="store_true",
                   help="n'imprimer que la ligne de couverture D.7 (#29540, T5)")
    t.add_argument("--sans-parents", action="store_true",
                   help="ne pas lire la table fille -> parent (mesure du delta, diagnostic)")
    t.add_argument("--sans-files", action="store_true",
                   help="ne pas lire les claims ni rendre les files d'actions par role (D.5, T4-b)")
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
    # Les files d'actions par role (D.5, T4-b) : la tete classee, claims lus en
    # groupe au moment du tirage. Une lecture echouee se dit, elle ne se tait
    # pas : le bloc reste rendu (revue, adjoint, worker) avec claims_lus false.
    if not args.sans_files:
        numeros = ([g["numero"] for g in r["grains"]]
                   + [c["numero"] for c in r["conteneurs"]]
                   + [u["numero"] for u in r["urne_plus_vieilles"]])
        if not numeros:
            origine = "tete vide (rien a lire)"
            claims = None
        else:
            claims = lire_claims_gh(numeros)
            origine = "lue" if claims is not None else (
                "ILLISIBLE -- files rendues sans relance ni en_service")
        r["files_actions"] = tapis_files.classer(r, claims)
        r["files_actions"]["claims_lecture"] = origine
    if args.dashboard_line:
        print(tapis_couverture.ligne(r["couverture"]["d7"]))
        return 0
    print(json.dumps(r, ensure_ascii=False, indent=1) if args.json else texte(r))
    return 0


if __name__ == "__main__":
    sys.exit(main())
