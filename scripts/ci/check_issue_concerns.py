#!/usr/bin/env python3
"""Filet des remarques user sans reponse sur les issues (#20183, campagne #20185).

Le depot a un filet pour les remarques du user sur les PRs (B.0,
``scripts/check_unaddressed_nits.py``, exit 1 au merge). Il n'avait rien pour les
remarques du user sur les **issues** : un commentaire « Concern: ... » du
mainteneur pouvait rester sans reponse indefiniment — le merge-gate ne le voit pas
(ce n'est pas une PR), le tapis sert l'issue selon ses propres criteres (le grain,
pas le fil), et la condensation du dashboard emporte le signalement.

La premiere livraison couvrait la classe ``user-concern``, la deuxieme la
classe ``user-remark`` : **tout autre commentaire du mainteneur** (question,
consigne, arbitrage, constat) en attente de reponse. La troisieme a ajoute la
classe ``reviewer-reserve`` : une **reserve de relecteur** (Hermes, NanoClaw,
clusterManager-Myia, lane tierce) posee sur une **issue** avec un marqueur de
verdict, et jamais levee. La quatrieme a ajoute la classe
``external-unanswered`` : un **commentaire d'un auteur hors flotte** (etudiant,
contributeur public) reste sans triage de la flotte. Cette tranche ajoute la
classe ``ask-unanswered`` : une **question ou demande d'arbitrage adressee a
une lane ou au coordinateur** (campagne #20185) portee par un tag ``[ASK...]``
pose en tete de commentaire d'une lane, et restee sans reponse. La reponse
attendue cite la question oubliee (machinerie de citation forte, comme une
remarque). Les ``[ASK USER]`` restent hors de cette classe : ils vivent dans
le registre des questions user (``user-blocker-signaling.md``), les compter
ici dupliquerait l'etat. La sixieme ajoute la classe ``closed-over-remark`` :
une **issue fermee** alors qu'un commentaire des cinq classes ci-dessus
attendait toujours une reponse au moment de la fermeture. Ce n'est pas une
detection de commentaire mais une **VUE contextuelle** sur les cinq
detections — la demander les force — activee sur ``--state closed`` : une
reponse forte arrivee APRES la fermeture reste un evenement de fermeture
(``REPONDU APRES CLOTURE``, preuve citee), la decision de rouvrir ou de
justifier par ecrit appartenant a la phase 2 de la campagne.

Le probleme propre a cette classe est le **login partage** : la flotte ecrit sous
le compte du mainteneur, et l'auteur ne distingue donc plus un post de lane d'une
remarque du user. C'est la FORME du corps qui tranche — sept signatures mesurees
(``lane`` + siege, jeton de siege ``myia-x:y``, tag ``Grain:``, en-tete ``Lane``,
filigrane de cycle ``c.NNN``, tag de tete entre crochets, et la taxonomie
d'emission ``[ACTION]``/``[DIAG]``/``[ASK]`` de #15511 P1, #26791). Mesure canonique du
2026-10-20 (465 issues ouvertes depuis le 2026-09-25, predicats de ce fichier) :
1627 commentaires bruts du compte partage, **1071 ecartes** par les signatures
(deux tiers), 556 candidats — dont 268 en ``MANUAL_REVIEW`` et 52 en
``NON REPONDU`` a l'etat du jour.

Ce qui reste apres les signatures n'est PAS un verdict : l'intention declaree
(``question`` | ``directive`` | ``statement``) est **enregistree, pas
filtrante** — les marqueurs de vocabulaire sont cites par les lanes elles-memes
(« décision user », « le user a tranché »), s'en servir comme filtre ecarterait
de vraies remarques. Le plancher ``MANUAL_REVIEW`` s'applique tel quel : la liste
est complete, quitte a sur-signaler ; l'arbitrage fin revient a la lecture
(phase 1 de la campagne).

Deux pieges mesures, et la raison pour laquelle ce n'est pas un ``grep`` :

* **FP classe 1 — l'accuse de reception d'une lane.** Sous le login partage, une
  lane repond « Concern pris en compte » : un ``^Concern`` naif le compte comme un
  Concern user neuf (#17889, #16757). Le sous-pattern ``^Concern (pris|note|...)``
  se classe ACK et sort du recensement.
* **La reponse n'est pas garantie de citer le mot.** #18601 : la reponse existe et
  ne dit jamais « Concern » — elle cite l'horodatage du Concern. Exiger le mot
  fabriquerait un faux « sans reponse ».

Un geste de lane pose apres le Concern (claim, verification, livraison, dossier de
cloture) n'est **pas** une reponse : il laisse le Concern ouvert et leve le drapeau
aggravant ``gesture-after`` (#19898 : deux gestes entre les deux Concerns).

Deux regles bornent ce qui **referme** un Concern (#20186) :

* **Le compte ne decide pas.** Les lanes ecrivent sous plusieurs logins
  (``jsboige``, les sieges ``myia-*``, le bot reviewer) ; un accuse de reception se
  juge par sa **forme**, sous n'importe lequel. Router sur le seul compte du
  mainteneur laissait les posts des autres comptes tomber dans le seau **sans
  plancher de substance**, ou un « Concern pris » nu refermait le fil.
* **Le mot seul ne referme pas.** Une citation **forte** — l'horodatage du Concern,
  ou un extrait de son texte — referme ; le mot « Concern » seul ne referme que
  porte par un acquittement de lane qui franchit ``ACK_SUBSTANCE_MIN``.

Plancher ``MANUAL_REVIEW``, fail-closed : un Concern dont le traitement n'est pas
prouve reste dans la liste, quitte a sur-signaler. L'arbitrage fin est humain.

Usage::

    python scripts/ci/check_issue_concerns.py                  # issues ouvertes
    python scripts/ci/check_issue_concerns.py --json
    python scripts/ci/check_issue_concerns.py --issues 19898 16757 17889 18601
    python scripts/ci/check_issue_concerns.py --classes user-remark --issues 21092
    python scripts/ci/check_issue_concerns.py --as-of 2026-10-08T23:59:59Z
    python scripts/ci/check_issue_concerns.py --state closed --since 2026-09-01 \
        --classes closed-over-remark

Tranche du 2026-12-12 (#26364, T7) — la **couche d'analyse** sort dans
`scripts/ci/issue_concerns_analyse.py` : le modele des commentaires et des
constats, la classification (forme, signature de lane, citation forte), les
six classes de recensement (`analyse_comments`) et le coeur pur de la
recherche GraphQL. Le module est PUR (ni reseau, ni disque, ni horloge, ni
journal), sa purete est prouvee sur son arbre syntaxique, et il n'importe
JAMAIS l'organe. L'organe garde les EFFETS (les lectures `gh`, le cache
local, la mesure de la recherche, le rendu, le journal, les codes de sortie)
et RELIT chaque symbole depuis le module : une seule definition, deux
consommateurs. Aucun comportement ne change.

Tranche du 2026-11-29 (#29333) — **cout et robustesse** de la passe, mesures :

* **Une lecture en echec devient ``UNKNOWN``, jamais « sans Concern ».** Une
  lecture REST qui echoue (502 mesure sur #29277) remontait l'exception
  jusqu'a ``pool.map`` : la passe entiere tombait, et l'issue non lue
  disparut du recensement **sans laisser de trace** — un « zero Concern » sur
  une fenetre jamais lue. Une issue illisible est desormais **publiee**
  (``unknown``), comptee a part, et la passe continue sur les autres issues.
* **Une ligne ``API-USAGE``** comme celle de B.0 (#17315) : ``rest``,
  ``graphql`` et ``rest_304`` sont publies sur stderr **et** dans la sortie
  JSON — la consommation devient mesurable au lieu d'etre supposee.
* **Un cout borne** : l'etat de chaque issue (etat, ``closed_at``,
  ``updatedAt``, nombre de commentaires) descend **par lots GraphQL**, et les
  fils inchanges sont servis par un **cache local hors depot**
  (``%LOCALAPPDATA%/CoursIA/check_issue_concerns/``). Une issue dont le fil
  n'a pas bouge n'est plus relue : la passe consomme alors GraphQL seul, au
  lieu de deux lectures REST par issue (785 issues x 2, la mesure qui a vide
  le quota REST de la machine).
"""

from __future__ import annotations

import argparse
import concurrent.futures
import json
import os
import subprocess
import sys
import tempfile
import threading
from datetime import datetime, timezone
from pathlib import Path

# #29333 : le funnel d'appel gh (routing ETag puis subprocess, avec bascule
# UNIQUE vers le jeton App de la lane sur rate-limit 403/429) est extrait
# dans `scripts/ci/gh_app_failover.py` -- meme shim que `check_unaddressed_nits.py`.
try:
    import gh_app_failover
except ImportError:  # meme shim que nit_markers (tests hors scripts/)
    try:
        sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "ci"))
        import gh_app_failover
    except ImportError:
        # Le funnel n'est pas disponible sur ce siege : la lecture se fait
        # directement, l'organe reste utilisable (il perd seulement l'ETag et
        # la bascule de quota).
        gh_app_failover = None  # type: ignore[assignment]


# #26364, tranche T7 : la COUCHE D'ANALYSE des commentaires (le modele des
# commentaires et des constats, la classification, les six classes de
# recensement et le coeur pur de la recherche GraphQL) sort dans le module NEUF
# et PUR `scripts/ci/issue_concerns_analyse.py`. L'organe garde les EFFETS
# (les lectures `gh`, le cache local, la mesure de la recherche, le rendu, le
# journal, les codes de sortie) et RELIT chaque symbole depuis le module : une
# seule definition, deux consommateurs (l'organe et ses tests).
try:
    import issue_concerns_analyse
except ImportError:  # chargement par spec_from_file_location (tests)
    sys.path.insert(0, str(Path(__file__).resolve().parent))
    import issue_concerns_analyse

from issue_concerns_analyse import (
    ACK_PATTERN,
    ACK_SUBSTANCE_MIN,
    ACT_DIRECTIVE,
    ACT_QUESTION,
    ACT_STATEMENT,
    BOT_LOGIN,
    CITE_NONE,
    CITE_STRONG,
    CITE_WEAK,
    CLASSES,
    CONCERN_AUTHOR,
    CONCERN_PREFIX,
    DETECTION_SLUGS,
    GESTURE_PATTERN,
    GESTURE_WINDOW,
    GRAPHQL_SEARCH,
    LANE_LOGIN,
    QUOTE_STRONG_MIN,
    SEARCH_CEILING,
    AskFinding,
    ClosureFinding,
    Comment,
    ConcernFinding,
    ExternalFinding,
    Fingerprint,
    IssueReport,
    RemarkFinding,
    ReserveFinding,
    analyse_comments,
    ask_tag,
    census_verdict,
    cite_strength,
    cites,
    cites_concern,
    classify,
    excerpt,
    fingerprint_of,
    fingerprints_from_nodes,
    hhmm_token,
    is_response_candidate,
    lane_signature,
    normalise,
    proves,
    remark_act,
    reserve_marker,
    search_args,
    search_query,
    search_total,
    types_incoherents,
    types_sans_total,
)
from issue_concerns_analyse import _ACT_ORDER  # l'ordre de lecture du rendu

#: Le nom historique de l'organe reste disponible : il pointe sur la fonction
#: unique du module (aucune copie).
_fingerprint_of = fingerprint_of


REPO = "jsboige/CoursIA"


# --------------------------------------------------------------------------- #
# Acces reseau
# --------------------------------------------------------------------------- #

#: Borne d'appel `gh`, alignee sur B.0 (#19643).
GH_CALL_TIMEOUT_S = 90.0

#: Compteur de consommation (#17315, comme B.0) : `rest` = appels REST payes
#: (bucket core), `graphql` = appels GraphQL (bucket partage), `rest_304` =
#: lectures servies gratuitement par un 304 ETag (aucun quota consomme).
API_USAGE: dict[str, int] = {"rest": 0, "graphql": 0, "rest_304": 0}

#: Les lectures sont paralleles : le compteur est incremente sous verrou.
_USAGE_LOCK = threading.Lock()


def _count_api_call(args: list[str]) -> None:
    """Classe un appel `gh` : GraphQL (bucket partage) ou REST (bucket core).

    `api graphql` est GraphQL par construction ; les endpoints REST
    (`api repos/...`) payent le bucket core.
    """
    graphql = bool(
        args
        and (
            (args[0] == "api" and len(args) >= 2 and args[1] == "graphql")
            or (args[0] in ("pr", "issue") and "--json" in args)
        )
    )
    with _USAGE_LOCK:
        API_USAGE["graphql" if graphql else "rest"] += 1


def _count_rest_304() -> None:
    """Une lecture servie par un 304 ETag : aucun quota consomme."""
    with _USAGE_LOCK:
        API_USAGE["rest_304"] += 1


#: Dossier du cache local — HORS depot (discipline #22630 : `%LOCALAPPDATA%`).
#: Un etat partage par machine, jamais versionne.
CACHE_DIR_ENV = "COURSIA_CONCERNS_CACHE_DIR"

#: Plafond de taille d'une entree de cache : une entree trop grosse n'est pas
#: ecrite (elle sera relue sur le reseau), jamais un cache tronque.
CACHE_ENTRY_MAX_BYTES = 512_000


def cache_dir() -> Path | None:
    """Le dossier du cache local, ou None quand il n'y en a pas.

    `COURSIA_CONCERNS_CACHE_DIR` designe un dossier explicite (tests) ;
    sinon `%LOCALAPPDATA%` (repli `APPDATA`) puis `CoursIA/check_issue_concerns`,
    voisin du cache ETag et du cache du tapis rapide.
    """
    explicit = os.environ.get(CACHE_DIR_ENV)
    if explicit:
        return Path(explicit)
    base = os.environ.get("LOCALAPPDATA") or os.environ.get("APPDATA")
    if not base:
        return None
    return Path(base) / "CoursIA" / "check_issue_concerns"


def _cache_path(number: int) -> Path | None:
    dossier = cache_dir()
    return dossier / "issues" / f"{number}.json" if dossier else None


def read_cached_issue(number: int) -> dict | None:
    """L'entree de cache d'une issue, ou None (absent, illisible, deforme).

    Un cache illisible n'est JAMAIS un verdict : il relit le reseau.
    """
    chemin = _cache_path(number)
    if chemin is None:
        return None
    try:
        brut = json.loads(chemin.read_text(encoding="utf-8"))
    except (OSError, ValueError):
        return None
    if not isinstance(brut, dict) or not isinstance(brut.get("comments"), list):
        return None
    return brut


def write_cached_issue(number: int, entree: dict) -> None:
    """Ecrit l'entree de cache de facon atomique (jamais un cache a moitie ecrit).

    Un echec d'ecriture est ignore : le cache ne bloque jamais l'organe.
    """
    chemin = _cache_path(number)
    if chemin is None:
        return
    try:
        brut = json.dumps(entree, ensure_ascii=False)
    except (TypeError, ValueError):
        return
    if len(brut.encode("utf-8")) > CACHE_ENTRY_MAX_BYTES:
        return  # entree trop grosse : pas de cache, jamais une entree tronquee
    try:
        chemin.parent.mkdir(parents=True, exist_ok=True)
        fd, tmp = tempfile.mkstemp(dir=chemin.parent, suffix=".tmp")
        with os.fdopen(fd, "w", encoding="utf-8") as fh:
            fh.write(brut)
        os.replace(tmp, chemin)
    except (OSError, TypeError, ValueError):
        pass


def load_issue(
    number: int,
    fingerprint: Fingerprint | None,
    requested: tuple[str, ...],
    cutoff: datetime | None,
) -> tuple[list[Comment], str, str | None]:
    """Les commentaires, l'etat et l'instant de fermeture d'une issue.

    Le cout est **borne** (#29333) : un fil **inchange** depuis la passe
    precedente est servi par le cache local (0 appel REST) ; seul un fil bouge
    est relu. Sans empreinte GraphQL (mode ``--issues`` explicite, ou reponse
    sans empreinte), la lecture se fait sur le reseau — jamais de reutilisation
    sans preuve.
    """
    cached = read_cached_issue(number)
    if cached is not None and fingerprint is not None and fingerprint.matches(cached):
        comments = [
            Comment(
                id=item["id"],
                author=item["author"],
                created_at=item["created_at"],
                body=item["body"],
            )
            for item in cached["comments"]
        ]
        state = cached.get("state") or "open"
        closed_at = cached.get("closed_at")
    else:
        comments = fetch_comments(number)
        state, closed_at = "open", None
        if fingerprint is not None and fingerprint.state is not None:
            state, closed_at = fingerprint.state, fingerprint.closed_at
        elif "closed-over-remark" in requested:
            meta = fetch_issue_state(number)
            state, closed_at = meta["state"] or "open", meta["closed_at"]
        if fingerprint is not None and fingerprint.updated_at:
            write_cached_issue(
                number,
                {
                    "number": number,
                    "updated_at": fingerprint.updated_at,
                    "total_comments": fingerprint.total_comments,
                    "state": state,
                    "closed_at": closed_at,
                    "comments": [
                        {
                            "id": x.id,
                            "author": x.author,
                            "created_at": x.created_at,
                            "body": x.body,
                        }
                        for x in comments
                    ],
                },
            )

    # ``--as-of`` fige aussi la fermeture : une issue fermee APRES l'instant
    # fige etait encore ouverte a cet instant.
    if closed_at and cutoff is not None:
        try:
            frozen_when = datetime.strptime(
                closed_at, "%Y-%m-%dT%H:%M:%SZ"
            ).replace(tzinfo=timezone.utc)
        except ValueError:
            frozen_when = None
        if frozen_when is not None and frozen_when > cutoff:
            state, closed_at = "open", None
    return comments, state, closed_at


def gh_json(args: list[str]):
    """Un appel `gh` qui rend du JSON ; un echec leve ``RuntimeError``.

    Le routing vit dans ``gh_app_failover.call`` : les lectures REST
    conditionnelles d'abord (ETag persiste partage par machine, #26260 — un
    304 ne consomme **aucun quota**), sinon `gh` en subprocess ; sur
    rate-limit 403/429, bascule UNIQUE vers le jeton App de la lane.

    La consommation est **comptee** (#17315, comme B.0) : `rest` (bucket
    core), `graphql` (bucket partage), `rest_304` (lectures gratuites).
    """
    _count_api_call(args)
    if gh_app_failover is None:  # siege sans funnel : lecture directe
        proc = subprocess.run(
            ["gh", *args], capture_output=True, text=True, encoding="utf-8"
        )
        if proc.returncode != 0:
            raise RuntimeError(
                f"gh {' '.join(args)} -> rc={proc.returncode}: {proc.stderr[:300]}"
            )
        return json.loads(proc.stdout)
    try:
        return gh_app_failover.call(
            args, timeout=GH_CALL_TIMEOUT_S, on_304=_count_rest_304
        )
    except subprocess.CalledProcessError as exc:
        detail = exc.stderr or ""
        if isinstance(detail, bytes):
            detail = detail.decode("utf-8", "replace")
        raise RuntimeError(
            f"gh {' '.join(args)} -> rc={exc.returncode}: {detail[:300]}"
        ) from exc
    except json.JSONDecodeError as exc:
        raise RuntimeError(f"gh {' '.join(args)} -> corps non JSON : {exc}") from exc


def _search_nodes(
    since: str, state: str, kinds: tuple[str, ...]
) -> tuple[list[tuple[int, Fingerprint]], dict[str, int | None], dict[str, int]]:
    """(numero, empreinte) de chaque issue/PR, population par type, noeuds lus par type.

    L'etat de l'issue descend **avec** la liste (#29333) : plus de lecture
    REST par issue pour savoir si elle est fermee.

    L'organe MESURE (il appelle `gh`), le module DECIDE : la forme de la
    requete et la lecture des noeuds sont portees par le module pur
    `scripts/ci/issue_concerns_analyse.py`. L'organe garde la lecture, la
    deduplication entre les pages et le tri des types de noeuds.

    #20185 : la recherche GraphQL ne rend pas plus de **1 000 resultats** par
    type. Le reste de la population disparait **en silence**. La population
    totale (`issueCount`) est donc mesuree et rendue : la troncature devient
    un etat publie, plus un ecart invisible entre la liste et la realite.

    La population est mesuree **par type** : un type dont la reponse ne porte
    pas `issueCount` est note `None` (mesure ABSENTE), jamais `0` (population
    vide). Le verdict de completude se juge sur cette distinction.

    Les noeuds lus sont comptes **par type** (#32446) : une somme unique se
    compense entre types (2 issues lues pour 1 annoncee + 3 PR lues pour 2
    annonces : les deux sommes valent 4), et l'incoherence d'un type
    disparaissait derriere l'egalite des sommes.
    """
    out: list[tuple[int, Fingerprint]] = []
    seen: set[int] = set()
    totals: dict[str, int | None] = {}
    lus_par_type: dict[str, int] = {}
    for kind in kinds:
        query = search_query(REPO, kind, since, state)
        after = None
        vus: set[int] = set()
        while True:
            args = search_args(query, after)
            data = gh_json(args)["data"]["search"]
            total = search_total({"search": data})
            if total is not None:
                known = totals.get(kind)
                totals[kind] = total if known is None else max(known, total)
            elif kind not in totals:
                # Le type est demande mais sa population n'est pas mesuree :
                # il est note quand meme. Une mesure ABSENTE n'est pas une
                # population vide — confondre les deux autorisait un
                # `COMPLET` a tort (faux vert mesure par l'adjoint le
                # 16/12 : 2 issues mesurees + 1 PR sans `issueCount`).
                totals[kind] = None
            for number, fingerprint in fingerprints_from_nodes(data["nodes"]):
                vus.add(number)
                if number not in seen:
                    seen.add(number)
                    out.append((number, fingerprint))
            page = data["pageInfo"]
            if not page["hasNextPage"]:
                break
            after = page["endCursor"]
        lus_par_type[kind] = len(vus)
    return out, totals, lus_par_type


def list_issue_numbers(
    since: str, state: str, kinds: tuple[str, ...] = ("issue", "pr")
) -> list[int]:
    """Numeros des issues ET, par defaut, des PRs (#26791).

    Le filtre ``is:issue`` laissait les PRs hors du filet : un Concern pose par
    le mainteneur **sur une PR** n'etait vu par aucun organe avant le merge
    (B.0) — trois Concerns sont restes ~20 h sans reponse le 2026-11-15. Les
    deux types sont interroges **separement** (la syntaxe ``is:issue OR is:pr``
    n'est pas garantie par l'API de recherche) puis fusionnes sans doublon,
    issues d'abord. ``kinds=("issue",)`` restore l'ancien perimetre.
    """
    pairs, _totals, _lus = _search_nodes(since, state, kinds)
    return [number for number, _ in pairs]


def fetch_comments(number: int) -> list[Comment]:
    out: list[Comment] = []
    page = 1
    while True:
        batch = gh_json(
            ["api", f"repos/{REPO}/issues/{number}/comments?per_page=100&page={page}"]
        )
        out.extend(
            Comment(
                id=item["id"],
                author=item["user"]["login"],
                created_at=item["created_at"],
                body=item.get("body") or "",
            )
            for item in batch
        )
        if len(batch) < 100:
            return out
        page += 1


def fetch_issue_state(number: int) -> dict:
    """Etat ``state`` / ``closed_at`` d'une issue (une requete REST).

    Necessaire a la classe ``closed-over-remark`` : l'evenement de fermeture
    se calcule contre l'instant ``closed_at`` de l'issue, pas contre la date
    du dernier commentaire.
    """
    data = gh_json(["api", f"repos/{REPO}/issues/{number}"])
    return {"state": data.get("state") or "", "closed_at": data.get("closed_at")}


# --------------------------------------------------------------------------- #
# Rendu
# --------------------------------------------------------------------------- #


def excluded_by_signature(reports: list[IssueReport]) -> dict[str, int]:
    """Ecart par signature de lane, agrege sur les rapports (#21621)."""
    totals: dict[str, int] = {}
    for report in reports:
        for name, count in report.excluded.items():
            totals[name] = totals.get(name, 0) + count
    return totals


def render_text(
    reports: list[IssueReport],
    since: str,
    state: str,
    scanned: int,
    unknown: list[IssueReport] | None = None,
) -> str:
    unresolved = [(r, c) for r in reports for c in r.unresolved]
    total = sum(
        len(r.concerns)
        + len(r.remarks)
        + len(r.reserves)
        + len(r.externals)
        + len(r.asks)
        for r in reports
    )
    n_conc = sum(1 for _, c in unresolved if c.slug == "user-concern")
    n_res = sum(1 for _, c in unresolved if c.slug == "reviewer-reserve")
    n_ext = sum(1 for _, c in unresolved if c.slug == "external-unanswered")
    n_ask = sum(1 for _, c in unresolved if c.slug == "ask-unanswered")
    n_clo = sum(1 for _, c in unresolved if c.slug == "closed-over-remark")
    n_rem = len(unresolved) - n_conc - n_res - n_ext - n_ask - n_clo
    excluded = excluded_by_signature(reports)
    by_sig = ", ".join(f"{name} {count}" for name, count in sorted(excluded.items()))
    unknown = unknown or []
    lines = [
        f"=== Remarques user sans reponse (issues {state}, depuis {since}) ===",
        f"{len(unresolved)} non resolu(s) — {n_conc} concern(s), {n_rem} "
        f"remarque(s), {n_res} reserve(s) de relecteur, {n_ext} externe(s), "
        f"{n_ask} ask(s), {n_clo} cloture(s)-dessus — "
        f"sur {total} recense(s), dans "
        f"{len({r.number for r, _ in unresolved})} issue(s) ; "
        f"{scanned} issue(s) lue(s) ; "
        f"{sum(excluded.values())} commentaire(s) ecarte(s) par signature de "
        f"lane ({by_sig or 'aucune'})"
        + (
            f" ; {len(unknown)} issue(s) en lecture INCONNUE — jamais comptees "
            f"comme sans Concern"
            if unknown
            else ""
        )
        + ".",
    ]
    # #29333 : les lectures impossibles sont nommees — une issue non lue ne
    # peut pas disparaitre du rendu.
    for report in unknown:
        lines.append(f"  - #{report.number} : lecture impossible — {report.unknown}")
    if not unresolved:
        if unknown:
            lines.append(
                "Aucun non resolu parmi les issues LISIBLES — la fenetre n'est "
                "pas verifiee en entier (voir les lectures INCONNUE ci-dessus)."
            )
        elif sum(excluded.values()):
            lines.append("Aucun non resolu — les commentaires ecartes sont comptes en tete.")
        else:
            lines.append("Aucun — le fil est propre sur la fenetre.")
        return "\n".join(lines)
    grouped: dict[int, IssueReport] = {}
    for report, _ in unresolved:
        grouped.setdefault(report.number, report)
    ordered = sorted(
        grouped.values(),
        key=lambda r: (not r.gesture_after, min(c.created_at for c in r.unresolved)),
    )
    for report in ordered:
        flag = "  [gesture-after]" if report.gesture_after else ""
        # Les evenements de fermeture SUPPLENT leur detection source : les
        # listes ouvertes ci-dessous ne republient pas le commentaire que la
        # cloture recadre deja.
        closed_ids = {f.comment_id for f in report.closures}
        open_concerns = [
            c
            for c in report.concerns
            if c.status != "REPONDU" and c.comment_id not in closed_ids
        ]
        open_remarks = sorted(
            (
                r
                for r in report.remarks
                if r.status != "REPONDU" and r.comment_id not in closed_ids
            ),
            key=lambda r: (_ACT_ORDER.get(r.act, 9), r.created_at),
        )
        open_reserves = [
            r
            for r in report.reserves
            if r.status != "REPONDU" and r.comment_id not in closed_ids
        ]
        open_externals = [
            e
            for e in report.externals
            if e.status != "REPONDU" and e.comment_id not in closed_ids
        ]
        open_asks = [
            a
            for a in report.asks
            if a.status != "REPONDU" and a.comment_id not in closed_ids
        ]
        clo_suffix = (
            f" + {len(report.closures)} cloture(s)-dessus" if report.closures else ""
        )
        lines.append("")
        lines.append(
            f"#{report.number} — {len(open_concerns)} concern(s), "
            f"{len(open_remarks)} remarque(s), "
            f"{len(open_reserves)} reserve(s), "
            f"{len(open_externals)} externe(s), "
            f"{len(open_asks)} ask(s){clo_suffix}{flag}"
        )
        for finding in (
            open_concerns
            + open_remarks
            + open_reserves
            + open_externals
            + open_asks
            + report.closures
        ):
            proof = f" (piste c{finding.proof})" if finding.proof else ""
            if finding.slug == "user-concern":
                label = ""
            elif finding.slug == "reviewer-reserve":
                label = f"  [reserve {finding.marker}]"
            elif finding.slug == "external-unanswered":
                label = f"  [ext {finding.author}]"
            elif finding.slug == "ask-unanswered":
                label = f"  [{finding.tag}]"
            elif finding.slug == "closed-over-remark":
                label = f"  [fermee {finding.closed_at} sur {finding.source}]"
            else:
                label = f"  [{finding.act}]"
            lines.append(
                f"  - {finding.created_at} c{finding.comment_id}  "
                f"{finding.status}{proof}{label}"
            )
            lines.append(f"      {finding.excerpt}")
    return "\n".join(lines)


def _ensure_utf8_output(stream) -> None:
    # Windows : un flux redirige utilise la page de codes ANSI (cp1252) et un
    # extrait d'emoji y crashe le print (UnicodeEncodeError, mesure 2026-10-30
    # apres lecture de 686 issues). La restitution du coordinateur (#20183)
    # passe par ce rendu a chaque cycle : la ligne [CONCERNS] ne doit pas
    # dependre de la page de codes de la machine qui la produit.
    if hasattr(stream, "reconfigure"):
        stream.reconfigure(encoding="utf-8", errors="replace")


def main(argv: list[str] | None = None) -> int:
    for stream in (sys.stdout, sys.stderr):
        _ensure_utf8_output(stream)
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--since", default="2026-09-25", help="issues mises a jour depuis (AAAA-MM-JJ)")
    parser.add_argument("--state", choices=["open", "closed", "all"], default="open")
    parser.add_argument("--issues", type=int, nargs="*", help="issues explicites (controles)")
    parser.add_argument(
        "--issues-only",
        action="store_true",
        help="restreindre la recherche par defaut aux issues (exclut les PRs, #26791)",
    )
    parser.add_argument("--as-of", help="figer le fil a cet instant (ISO, ex 2026-10-08T23:59:59Z)")
    parser.add_argument("--limit", type=int, default=0, help="ne lire que N issues (0 = toutes)")
    parser.add_argument("--jobs", type=int, default=8, help="lectures de fils en parallele")
    parser.add_argument("--json", action="store_true", help="sortie JSON")
    parser.add_argument(
        "--classes",
        default=",".join(CLASSES),
        help="classes a recenser, separees par des virgules (defaut : toutes les classes livrees)",
    )
    parser.add_argument("--fail-on-open", action="store_true", help="exit 1 si un constat reste ouvert")
    args = parser.parse_args(argv)

    requested = tuple(c.strip() for c in args.classes.split(",") if c.strip())
    unknown = [c for c in requested if c not in CLASSES]
    if unknown:
        print(
            f"classe(s) inconnue(s) : {', '.join(unknown)} — disponibles : "
            f"{', '.join(CLASSES)}",
            file=sys.stderr,
        )
        return 2

    fingerprints: dict[int, Fingerprint] = {}
    populations: dict[str, int | None] = {}
    lus_par_type: dict[str, int] = {}
    if args.issues:
        numbers = list(dict.fromkeys(args.issues))
    else:
        kinds = ("issue",) if args.issues_only else ("issue", "pr")
        try:
            pairs, populations, lus_par_type = _search_nodes(
                args.since, args.state, kinds)
        except Exception as exc:
            # #29333 : une liste illisible n'est PAS un « fil propre » : rien
            # n'est recense, et la passe le dit.
            print(
                f"PASSE INCONNUE : la liste des issues n'a pas pu etre lue "
                f"({type(exc).__name__} : {exc}) -- aucun recensement n'est "
                f"publie, ce n'est pas un « fil propre »",
                file=sys.stderr,
            )
            return 3
        numbers = [number for number, _ in pairs]
        fingerprints = {number: fp for number, fp in pairs}
    lus = len(numbers)
    if args.limit:
        numbers = numbers[: args.limit]

    cutoff = None
    if args.as_of:
        cutoff = datetime.strptime(args.as_of, "%Y-%m-%dT%H:%M:%SZ").replace(
            tzinfo=timezone.utc
        )

    print(f"lecture de {len(numbers)} issue(s)…", file=sys.stderr)

    def work(number: int) -> IssueReport:
        try:
            comments, state, closed_at = load_issue(
                number, fingerprints.get(number), requested, cutoff
            )
        except Exception as exc:
            # #29333 : une lecture en echec ne fait PLUS tomber la passe.
            # L'issue est INCONNUE — elle n'est jamais comptee comme « sans
            # Concern », et les autres issues sont recensees normalement.
            return IssueReport(
                number=number,
                concerns=[],
                unknown=f"{type(exc).__name__} : {exc}",
            )
        if cutoff is not None:
            comments = [c for c in comments if c.when <= cutoff]
        return analyse_comments(
            number, comments, requested, state=state, closed_at=closed_at
        )

    with concurrent.futures.ThreadPoolExecutor(max_workers=max(1, args.jobs)) as pool:
        reports = list(pool.map(work, numbers))

    # Les rapports qui ne portent QUE des ecarts sont conserves (#21621) : les
    # retirer ferait disparaitre du total publie les commentaires qu'on ecarte.
    # Les rapports INCONNUS sont conserves aussi (#29333) : une issue non lue
    # ne peut pas disparaitre du recensement.
    reports = [
        r
        for r in reports
        if r.concerns
        or r.remarks
        or r.reserves
        or r.externals
        or r.asks
        or r.excluded
        or r.unknown
    ]
    unresolved = sum(len(r.unresolved) for r in reports)
    excluded = excluded_by_signature(reports)
    unknown_reports = [r for r in reports if r.unknown]

    if args.json:
        payload = {
            "since": args.since,
            "state": args.state,
            "as_of": args.as_of,
            "classes": list(requested),
            "issues_scanned": len(numbers),
            # #20185 : la population totale de la fenetre est MESUREE et
            # publiee. La recherche GraphQL plafonne a 1 000 resultats par
            # type : sans ce nombre, une liste partielle passerait pour
            # complete (mesure : 5 378 issues correspondaient a la fenetre,
            # 1 000 ont ete lues).
            # `population_par_type` porte `null` pour un type dont la
            # population n'a pas ete mesuree (reponse sans `issueCount`) :
            # `null` n'est pas `0` — une population INCONNUE n'est pas une
            # population vide. `population_totale` est la somme des totaux
            # MESURES : c'est une borne inferieure tant qu'un type n'est pas
            # mesure, et `types_sans_total` nomme ces types.
            "population_totale": sum(
                total for total in populations.values() if total is not None),
            "population_par_type": populations,
            "types_sans_total": types_sans_total(populations),
            # Les noeuds lus sont comptes **par type** : la somme unique se
            # compense entre types (un exces de l'un masque un deficit de
            # l'autre), et le verdict se juge type par type (#32446).
            "population_lue_par_type": lus_par_type,
            # `population_lue` = noeuds rendus par la RECHERCHE, avant le
            # `--limit` ; `issues_scanned` = noeuds analyses apres le
            # `--limit`. `recensement` qualifie la RECHERCHE (population
            # mesuree vs noeuds rendus), pas le nombre de noeuds analyses :
            # un `--limit` qui restreint l'analyse ne rend pas le recensement
            # tronque, et une population NON MESUREE rend `INCONNU` — jamais
            # `COMPLET` par defaut. Le verdict se juge **par type** : un
            # seul type sans total suffit a interdire `COMPLET`.
            "population_lue": lus,
            "recensement": census_verdict(populations, lus_par_type),
            "concerns_total": sum(len(r.concerns) for r in reports),
            "concerns_unresolved": sum(
                1 for r in reports for c in r.concerns if c.status != "REPONDU"
            ),
            "remarks_total": sum(len(r.remarks) for r in reports),
            "remarks_unresolved": sum(
                1 for r in reports for c in r.remarks if c.status != "REPONDU"
            ),
            "reserves_total": sum(len(r.reserves) for r in reports),
            "reserves_unresolved": sum(
                1 for r in reports for c in r.reserves if c.status != "REPONDU"
            ),
            "externals_total": sum(len(r.externals) for r in reports),
            "externals_unresolved": sum(
                1 for r in reports for c in r.externals if c.status != "REPONDU"
            ),
            "asks_total": sum(len(r.asks) for r in reports),
            "asks_unresolved": sum(
                1 for r in reports for a in r.asks if a.status != "REPONDU"
            ),
            "closures_total": sum(len(r.closures) for r in reports),
            "closures_unresolved": sum(
                1
                for r in reports
                for f in r.closures
                if f.status in ClosureFinding.OPEN_STATUSES
            ),
            "unresolved": unresolved,
            "excluded_total": sum(excluded.values()),
            "excluded_by_signature": excluded,
            # #29333 : les lectures impossibles sont publiees A PART — une
            # issue illisible n'est jamais un « sans Concern ».
            "issues_unknown": len(unknown_reports),
            "unknown": [
                {"number": r.number, "reason": r.unknown} for r in unknown_reports
            ],
            # #17315 : la consommation sort avec le verdict, en JSON aussi.
            "api_usage": dict(API_USAGE),
            "issues": [
                r.as_dict()
                for r in sorted(
                    reports,
                    key=lambda r: (not r.gesture_after, r.number),
                )
                # Les rapports a ecarts seuls gardent leur entree : le total
                # publie les compte, l'entree montre par quelle signature.
                if r.unresolved or r.excluded
            ],
        }
        print(json.dumps(payload, ensure_ascii=False, indent=2))
    else:
        print(render_text(reports, args.since, args.state, len(numbers), unknown_reports))

    # #20185 : la troncature de la population est un ETAT PUBLIE, jamais un
    # silence. La recherche GraphQL plafonne a 1 000 resultats par type : une
    # liste lue en dessous de la population mesuree ne porte pas sur toute la
    # fenetre, et la campagne doit le savoir.
    population = sum(total for total in populations.values() if total is not None)
    verdict_population = census_verdict(populations, lus_par_type)
    if verdict_population == "TRONQUE":
        print(
            f"RECENSEMENT TRONQUE : {lus} noeud(s) lu(s) sur une "
            f"population de {population} ({populations}) -- le plateau de la "
            f"recherche GraphQL est {SEARCH_CEILING} noeuds par type ; la "
            f"liste ne porte que sur la fenetre lue, pas sur toute la "
            f"population (relancer par fenetres de dates successives).",
            file=sys.stderr,
        )
    elif verdict_population == "INCONNU":
        # #20185 : une population non mesuree est un etat PUBLIE. Publier
        # « COMPLET » sur une liste explicite (--issues) ou sur une reponse
        # GraphQL sans `issueCount` dirait « tout est lu » sans mesure.
        sans_total = types_sans_total(populations)
        incoherents = types_incoherents(populations, lus_par_type)
        if args.issues:
            raison = (
                "liste d'issues explicite (--issues) : la population de la "
                "fenetre n'est pas mesuree"
            )
        elif incoherents:
            # #32446 : un exces par type est une INCOHERENCE, pas un deficit
            # compense : les types ne se compensent pas.
            raison = (
                f"la lecture a rendu PLUS de noeuds que la population "
                f"mesuree pour le type {', '.join(incoherents)} -- noeuds lus "
                f"{lus_par_type} pour une population {populations} ; les "
                f"exces et les deficits de types differents ne se "
                f"compensent pas"
            )
        elif sans_total:
            raison = (
                f"la recherche GraphQL n'a pas rendu d'issueCount pour le "
                f"type {', '.join(sans_total)} : la population de ce type "
                f"n'est pas mesuree"
            )
        else:
            raison = "la recherche GraphQL n'a pas rendu d'issueCount : la "
            "population de la fenetre n'est pas mesuree"
        print(
            f"RECENSEMENT INCONNU : {raison} -- le verdict de completude "
            f"n'est pas prononce (ni COMPLET ni TRONQUE).",
            file=sys.stderr,
        )

    # #17315 : la consommation sort sur stderr, comme le fait B.0 — un
    # compteur publie n'est lu par personne s'il reste dans le JSON.
    print(
        f"API-USAGE (#17315) : rest={API_USAGE['rest']} "
        f"graphql={API_USAGE['graphql']} "
        f"rest_304={API_USAGE['rest_304']}",
        file=sys.stderr,
    )

    # #29333 : une lecture impossible est un constat NON resolu — le gate
    # `--fail-on-open` ne peut pas rendre verte une passe degradee.
    if args.fail_on_open and (unresolved or unknown_reports):
        return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
