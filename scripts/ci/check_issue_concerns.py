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
import re
import subprocess
import sys
import tempfile
import threading
from dataclasses import dataclass, field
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


REPO = "jsboige/CoursIA"

#: Le mainteneur ecrit sous ce login. Les lanes ecrivent sous le meme compte
#: (login partage) : l'auteur ne suffit donc pas a distinguer une remarque user
#: d'un post de lane — c'est la FORME du corps qui tranche (``lane_signature``,
#: classe ``user-remark``). Pour ``user-concern``, le prefixe reste un signal fort.
CONCERN_AUTHOR = "jsboige"

#: Les comptes sous lesquels une lane de la flotte ecrit : le compte partage du
#: mainteneur, les sieges de worker (``myia-*``), les bots reviewers et les
#: sieges reels mesures. Un post de lane se juge par la meme regle **quel que
#: soit** le compte qui le porte (#20186) : indexer la garde sur le seul
#: ``jsboige`` laissait un accuse de reception nu franchir le plancher de
#: substance des qu'il etait ecrit sous un autre login, alors que la menace
#: nommee par l'organe est precisement le compte partage.
#:
#: Sieges reels (mesure du 2026-11-13, corpus 1000 issues depuis le
#: 2026-09-25) : ``jsboigeEpita`` (siege po-2023 — tous ses commentaires dans
#: la fenetre sont des posts de lane) et ``jsboigeEPF`` (siege po-2025 **et**
#: plume du mainteneur : 4 « Concern: » mesures sur #22844, #23778, #23983 x2,
#: qui echappaient au filet user-concern sans cette extension — et dont les
#: posts de lane auraient inonde la classe ``external-unanswered``). La liste
#: reste FERMEE sur le mesure : un siege neuf (p. ex. ``jsboigeECE``, absent du
#: corpus) s'ajoute par une ligne accompagnee de sa mesure.
LANE_LOGIN = re.compile(
    r"^(?:jsboige|jsboigeEpita|jsboigeEPF|myia-[a-z0-9-]+|clusterManager-Myia)$"
)

#: Les comptes d'integration GitHub (App) : tout login d'app porte le suffixe
#: ``[bot]``. Ils ne sont ni la flotte ni un externe a trier — leur activite
#: (label, stale, resultat de workflow) n'attend pas de reponse de la flotte.
#: Mesure du 2026-11-13 sur le corpus (1000 issues lues depuis le 2026-09-25,
#: tous etats) : le seul bot present est ``github-actions[bot]`` ; la forme
#: par suffixe couvre la famille entiere (dependabot, stale, imgbot...).
BOT_LOGIN = re.compile(r"\[bot\]$")

#: Classe ``external-unanswered`` (#20185) : un commentaire d'un auteur HORS
#: flotte (etudiant, contributeur public — cf. ``public-contribution-triage.md``).
#: La reponse attendue est portee par la flotte seule, « en citant le
#: commentaire oublie » (#20185, phase 2) : la machinerie de citation forte
#: (horodatage, extrait long) s'applique telle quelle. Un second externe ni
#: un bot ne trient a la place de la flotte : seuls les commentaires d'un
#: login de flotte comptent comme candidats de reponse.

#: Forme mesuree du user (#19898, #16757, #17889, #18601).
CONCERN_PREFIX = re.compile(r"^Concern\b", re.IGNORECASE)

#: FP classe 1 : l'accuse de reception d'une lane, poste sous le compte partage.
ACK_PATTERN = re.compile(
    r"^Concern\s+(pris|note|traite|acquitte|ack)", re.IGNORECASE
)

#: Un geste de lane pose apres le Concern — drapeau aggravant ``gesture-after``.
#: Reconnu a son tag de protocole ou a sa signature de lane. Un geste n'est PAS
#: une reponse **en soi** : il ne retire pas le Concern de la liste. Exception :
#: un geste qui **cite fortement** le Concern (son horodatage, un extrait) y
#: repond — voir ``is_response_candidate`` (mesure : #2159).
GESTURE_PATTERN = re.compile(
    r"^\[(?:CLAIMED|CLAIMED-AMEND|VERIFICATION|DELIVERED|RELEASED|INFO|DONE|"
    r"LIVRAISON|COMPLEMENT|ADJOINT PREFLIGHT|CLOSURE PREFLIGHT|OVERRIDE|"
    r"WARN|ERROR|BLOCKED|ASK|REPLY|ACK|PROPOSAL)\]|lane\s+myia-",
    re.IGNORECASE,
)

#: Le tag de geste n'est cherche que dans les premiers caracteres : un tag de
#: protocole situe au-dela d'un long preambule n'est pas vu (donc ni
#: ``gesture-after``, ni exclusion du seau des reponses). La borne est assumee —
#: c'est elle qui empeche un long commentaire de lane de compter comme reponse —
#: et elle est nommee ici pour ne pas etre decouverte par surprise (#20186).
GESTURE_WINDOW = 400

#: Signatures de lane de la classe ``user-remark`` (#20185, classe 2). Sous le
#: login partage, l'auteur ne separe plus un post de lane d'une remarque du
#: mainteneur : c'est la FORME du corps qui tranche. Les formes ci-dessous sont
#: celles que la flotte utilise, mesurees sur le corpus du 2026-10-20 (465 issues
#: ouvertes depuis le 2026-09-25) ; elles sont evaluees dans cet ordre et le nom
#: rendu sert au rapport. Un corps qui en porte une est un post de lane, jamais
#: un candidat — deux tiers des commentaires du compte partage sont ainsi ecartes.
_LANE_SIGNATURES: tuple[tuple[str, re.Pattern[str]], ...] = (
    # Dossier de clôture produit par la session hors flotte : le login GitHub
    # est partagé, mais l'en-tête structuré identifie explicitement sa lane.
    # Ancrer la forme entière en tête évite d'exclure une remarque qui cite
    # simplement un dossier dans sa prose.
    ("astra-closure-preflight", re.compile(
        r"\AHors flotte[^\n]*\n\s*\[CLOSURE PREFLIGHT\]\s*\n"
        r"schema:\s*1\s*\nlane:\s*astra:CoursIA\s*(?:\n|\Z)"
    )),
    ("lane-near-seat", re.compile(r"\blane\b[^\w\n]{0,12}myia-", re.IGNORECASE)),
    ("seat-token", re.compile(r"myia-[a-z0-9-]+:[A-Za-z0-9._-]+")),
    ("grain-tag", re.compile(r"\bGrain\s*:", re.IGNORECASE)),
    ("lane-header", re.compile(r"(?m)^\s*\*{0,2}Lane\s*[:*]")),
    #: Borne haute a quatre chiffres (#21621) : ``\d{3,}`` avalait les ids de
    #: commentaire (``c.6280946388``) et ecartait une remarque du mainteneur qui
    #: les cite. Les numeros de cycle tiennent en 3-4 chiffres (c.278, c.2199) ;
    #: le ``\b`` final interdit deja toute coupure en tete d'un id plus long.
    ("cycle-watermark", re.compile(r"\bc\.\d{3,4}\b")),
)

#: La sixieme signature, evaluee apres neutralisation de la decoration markdown
#: (comme ``classify``) : un tag de protocole entre crochets en tete de corps.
_LANE_HEAD_TAG = re.compile(r"^\[[^\]]{1,80}\]")

#: La septieme signature (#26791) : la taxonomie d'EMISSION d'agent de #15511 P1
#: (`pr-review-discipline.md`, « Commentaires de diagnostic ») — ``[ACTION]``,
#: ``[DIAG]`` et ``[ASK]`` sont ecrits par les lanes en PREMIERE ligne, par
#: contrat. Sans cette signature nommee ils tombent dans ``_LANE_HEAD_TAG``, qui
#: est AMBIGUE et route en ``MANUAL_REVIEW`` : sur les PRs, cette route fabrique
#: le bruit mesure dans #26791 (193 remarques, 164 « non resolues », dont
#: presque toutes des posts d'agent tagues). Le contrat d'emission tranche
#: l'ambiguite : un tag de taxonomie en tete est un post de lane.
#: ``[ASK USER]`` et ``[ASK-USER]`` restent hors du filet ``ask-unanswered``
#: (registre des questions user) — ce sont neanmoins des posts de lane ici.
_AGENT_TAXONOMY_TAG = re.compile(
    r"^\[(?:ACTION|DIAG|ASK)\b[^\]]{0,80}\]", re.IGNORECASE
)

#: Intention declaree d'une remarque — **enregistree, pas filtrante** : la mesure
#: du 2026-10-20 a montre que ces marqueurs de vocabulaire sont cites par les
#: lanes elles-memes (« décision user », « le user a tranché ») ; s'en servir comme
#: filtre ecarterait de vraies remarques. Le champ sert a ORDONNER la lecture.
_ACT_DIRECTIVE_RE = re.compile(
    r"\bD[ée]cision\b|\btranche\b|\bIl faut\b|\bmerci de\b|\bpeux-tu\b|"
    r"\bje pr[ée]f[èe]re\b|\bconsigne\b|\bCorrige\b|\bà corriger\b|\bnote pour\b|"
    r"\bj'attends\b",
    re.IGNORECASE,
)
ACT_QUESTION = "question"
ACT_DIRECTIVE = "directive"
ACT_STATEMENT = "statement"
_ACT_ORDER = {ACT_QUESTION: 0, ACT_DIRECTIVE: 1, ACT_STATEMENT: 2}

#: Classe ``reviewer-reserve`` — marqueurs de verdict STRUCTURELS, en position
#: d'EMISSION (premiere ligne du corps, decoration markdown neutralisee, comme
#: ``classify``). La grammaire reprend le sous-ensemble non ambigu de
#: ``CONCERN_MARKERS`` (B.0, ``scripts/check_unaddressed_nits.py``) : les
#: verdicts formels et les deux glyphes de severite. Sont EXCLUS de ce cote
#: issues les marqueurs de prose (« avant merge », « a changer »...) —
#: vocabulaire PR-contextuel dont la prose de lane sur les issues est saturee —
#: et la sous-chaine nue « CONCERNS », citee en permanence par le vocabulaire
#: de la campagne elle-meme (« la liste [CONCERNS] postee par le
#: coordinateur ») : les garder ouvrirait un mur de faux positifs, non mesure
#: ici. Le #13030 s'applique : un marqueur CITE en milieu de corps (mention,
#: citation de verdict passe) n'est pas une reserve POSEE.
_RESERVE_MARKERS = (
    "COMMENT_WITH_CONCERNS",
    "CHANGES_REQUESTED",
    "REQUEST_CHANGES",
    "NEEDS_CHANGES",
    "SUSPECT_",
    "STRUCTURAL_ONLY",
    "SCOPE FLAG",
    "🟡",
    "🔴",
)
_RESERVE_MARKER_RE = re.compile(
    "|".join(re.escape(m) for m in _RESERVE_MARKERS)
)
_RESERVE_POSED_RE = re.compile(
    "^(?:" + "|".join(re.escape(m) for m in _RESERVE_MARKERS) + ")"
)
#: Groupes de tete neutres pour la position d'emission : la persona du
#: reviewer entre crochets (« [Hermes] COMMENT_WITH_CONCERNS ») et le tag de
#: verdict passe au meme format. Ils ne SONT pas le marqueur — ils le
#: precedent.
_RESERVE_HEAD_BRACKETS = re.compile(r"^\[[^\]]{1,80}\]\s*")

#: Classe ``ask-unanswered`` — le tag d'ASK pose en position d'EMISSION
#: (premiere ligne du corps, decoration markdown neutralisee, comme
#: ``reserve_marker``). Formes mesurees sur le corpus du 2026-11-14 (70 issues
#: les plus recentes portant « [ASK » en corps, sonde emission) :
#: ``[ASK]`` nu (#24357, #25510, #23384, #20386), ``[ASK][VIBE-SUPPLY]``
#: double groupe (#18911, decoration ``**`` comprise), ``[ASK c.138
#: ai-01:CoursIA-2]`` destinataire dans le crochet (#18285). Un ASK cite en
#: milieu de corps (prose de regle, vocabulaire de campagne — mesure : 63 des
#: 70 issues n'ont AUCUN tag en emission) n'est pas une question POSEE
#: (#13030 : mention, pas emission).
_ASK_TAG_RE = re.compile(r"^\[(ASK[^\]]{0,60})\]", re.IGNORECASE)

#: ``[ASK USER]`` / ``[ASK-USER]`` : hors classe — ces questions vivent dans
#: le registre des questions user (``user-blocker-signaling.md`` : registre
#: persistant, represente chaque fin de session, sort sur reponse user
#: verifiee). Les compter ici dupliquerait l'etat entre deux listes qui
#: derivent ; l'ecart reste PUBLIE dans ``excluded`` pour que le total lu ne
#: passe pas pour un recensement exhaustif des ASK.
_ASK_USER_RE = re.compile(r"^[\s_-]*USER\b", re.IGNORECASE)


def reserve_marker(body: str | None) -> str | None:
    """Le marqueur de verdict POSE en tete de premiere ligne, ou ``None``.

    Position d'emission seulement : la decoration de tete (gras, titre,
    citation) est neutralisee comme dans ``classify``, puis la PREMIERE ligne
    seule est lue ; les groupes de persona entre crochets qui ouvrent la
    ligne (« [Hermes] ») sont ecartes, et le reste doit COMMENCER par le
    marqueur. Un verdict cite apres de la prose — la reponse d'une lane qui
    reprend « ta reserve COMMENT_WITH_CONCERNS », ou la narration « Verdict :
    CHANGES_REQUESTED » — n'est pas une reserve POSEE (#13030 : c'est une
    mention).
    """
    stripped = _DECORATION.sub("", body or "")
    first_line = stripped.splitlines()[0] if stripped.splitlines() else ""
    while True:
        reduced = _RESERVE_HEAD_BRACKETS.sub("", first_line, count=1)
        if reduced == first_line:
            break
        first_line = reduced
    match = _RESERVE_POSED_RE.match(first_line)
    return match.group(0) if match else None


def ask_tag(body: str | None) -> str | None:
    """Le tag d'ASK POSE en tete de premiere ligne, ou ``None``.

    Meme contrat de position que ``reserve_marker`` : decoration neutralisee,
    premiere ligne seule, et decoupe iterative des groupes de tete entre
    crochets qui ne SONT pas le tag (« [DISPATCH] [ASK] … »). Rend le texte
    INTERIEUR du tag (``ASK`` nu, ou ``ASK c.138 ai-01:CoursIA-2``) — le
    destinataire ecrit dans le crochet fait partie de la forme mesuree
    (#18285). Un ``[ASK USER]`` est rendu tel quel : l'exclusion (registre
    user) se decide dans ``analyse_comments`` pour nourrir le compte publie
    ``excluded``, pas ici.
    """
    stripped = _DECORATION.sub("", body or "")
    first_line = stripped.splitlines()[0] if stripped.splitlines() else ""
    while True:
        match = _ASK_TAG_RE.match(first_line)
        if match:
            return match.group(1)
        reduced = _RESERVE_HEAD_BRACKETS.sub("", first_line, count=1)
        if reduced == first_line or not reduced:
            return None
        first_line = reduced

_WS = re.compile(r"\s+")
_DECORATION = re.compile(r"^[\s*_#>`]+")
_LINK = re.compile(r"https?://\S+")
_WORD_CONCERN = re.compile(r"\bConcerns?\b", re.IGNORECASE)

#: La recherche descend **l'etat de l'issue avec la liste** (#29333) : l'etat,
#: l'instant de fermeture, l'empreinte du fil et le nombre de commentaires
#: viennent dans le meme aller GraphQL. Une lecture REST par issue pour
#: savoir si elle est fermee disparait de la passe.
GRAPHQL_SEARCH = """
query($q: String!, $after: String) {
  search(query: $q, type: ISSUE, first: 100, after: $after) {
    pageInfo { hasNextPage endCursor }
    nodes {
      ... on Issue { number updatedAt state closedAt comments { totalCount } }
      ... on PullRequest { number updatedAt state closedAt comments { totalCount } }
    }
  }
}
"""


# --------------------------------------------------------------------------- #
# Modele
# --------------------------------------------------------------------------- #


@dataclass(frozen=True)
class Comment:
    id: int
    author: str
    created_at: str
    body: str

    @property
    def when(self) -> datetime:
        return datetime.strptime(self.created_at, "%Y-%m-%dT%H:%M:%SZ").replace(
            tzinfo=timezone.utc
        )


@dataclass(frozen=True)
class Fingerprint:
    """L'etat d'une issue tel que GraphQL le rend, en un aller par lots.

    ``updated_at`` est l'empreinte du fil : GitHub la fait monter a chaque
    evenement du fil (ajout, edition, suppression d'un commentaire). Mesure :
    sur #29333 et #29309, le ``updated_at`` REST est **egal** au
    ``created_at`` du dernier commentaire — un fil dont l'empreinte n'a pas
    bouge est donc **inchange**, et n'a pas besoin d'etre relu. Le
    ``total_comments`` est la contre-mesure : meme si l'empreinte se
    comportait mal, un commentaire ajoute change le compte.

    ``state`` est exprime en **semantique REST** (``open`` / ``closed``) : une
    PR fusionnee est ``MERGED`` en GraphQL et ``closed`` en REST.
    """

    updated_at: str | None = None
    state: str | None = None
    closed_at: str | None = None
    total_comments: int | None = None

    def matches(self, cached: dict) -> bool:
        """Le cache local decrit-il ENCORE ce fil ?

        Sans empreinte GraphQL, jamais : une reutilisation sans preuve
        n'est pas un verdict.
        """
        if not self.updated_at:
            return False
        if cached.get("updated_at") != self.updated_at:
            return False
        if self.total_comments is not None and cached.get("total_comments") != self.total_comments:
            return False
        if self.state is not None and cached.get("state") != self.state:
            return False
        if self.closed_at != cached.get("closed_at"):
            return False
        return True


@dataclass
class ConcernFinding:
    comment_id: int
    created_at: str
    excerpt: str
    status: str
    proof: int | None
    gesture_after: bool

    #: Etiquette de classe — le rendu et les tests scoping lisent ce champ.
    slug = "user-concern"

    def as_dict(self) -> dict:
        return {
            "comment_id": self.comment_id,
            "created_at": self.created_at,
            "excerpt": self.excerpt,
            "status": self.status,
            "proof": self.proof,
            "gesture_after": self.gesture_after,
        }


@dataclass
class RemarkFinding:
    comment_id: int
    created_at: str
    excerpt: str
    status: str
    proof: int | None
    act: str
    gesture_after: bool

    slug = "user-remark"

    def as_dict(self) -> dict:
        return {
            "comment_id": self.comment_id,
            "created_at": self.created_at,
            "excerpt": self.excerpt,
            "status": self.status,
            "proof": self.proof,
            "act": self.act,
            "gesture_after": self.gesture_after,
        }


@dataclass
class ReserveFinding:
    comment_id: int
    created_at: str
    excerpt: str
    status: str
    proof: int | None
    marker: str
    gesture_after: bool

    slug = "reviewer-reserve"

    def as_dict(self) -> dict:
        return {
            "comment_id": self.comment_id,
            "created_at": self.created_at,
            "excerpt": self.excerpt,
            "status": self.status,
            "proof": self.proof,
            "marker": self.marker,
            "gesture_after": self.gesture_after,
        }


@dataclass
class ExternalFinding:
    comment_id: int
    created_at: str
    excerpt: str
    status: str
    proof: int | None
    author: str
    gesture_after: bool

    slug = "external-unanswered"

    def as_dict(self) -> dict:
        return {
            "comment_id": self.comment_id,
            "created_at": self.created_at,
            "excerpt": self.excerpt,
            "status": self.status,
            "proof": self.proof,
            "author": self.author,
            "gesture_after": self.gesture_after,
        }


@dataclass
class AskFinding:
    comment_id: int
    created_at: str
    excerpt: str
    status: str
    proof: int | None
    #: Texte interieur du tag (« ASK » nu, ou « ASK c.138 ai-01:CoursIA-2 »
    #: quand le destinataire vit dans le crochet — forme mesuree #18285).
    tag: str
    gesture_after: bool

    slug = "ask-unanswered"

    def as_dict(self) -> dict:
        return {
            "comment_id": self.comment_id,
            "created_at": self.created_at,
            "excerpt": self.excerpt,
            "status": self.status,
            "proof": self.proof,
            "tag": self.tag,
            "gesture_after": self.gesture_after,
        }


@dataclass
class ClosureFinding:
    #: Classe ``closed-over-remark`` — une VUE sur les cinq detections : le
    #: commentaire est porte par sa classe source (``source``), l'evenement
    #: constate est la FERMETURE de l'issue au-dessus de lui. Le statut du
    #: commentaire sous-jacent est repris tel quel quand il reste ouvert ;
    #: une reponse forte arrivee apres la fermeture devient
    #: ``REPONDU APRES CLOTURE`` (preuve citee) — l'evenement existe, la
    #: decision de rouvrir ou de justifier appartient a la phase 2 (#20185).
    comment_id: int
    created_at: str
    excerpt: str
    status: str
    proof: int | None
    #: Slug de la classe porteuse du commentaire ferme-dessus.
    source: str
    #: Instant de fermeture de l'issue (UTC ISO) — l'evenement constate.
    closed_at: str
    gesture_after: bool

    slug = "closed-over-remark"

    #: Statuts qui laissent l'evenement ouvert : le commentaire n'a jamais
    #: eu de reponse prouvee. ``REPONDU APRES CLOTURE`` ne l'est pas — la
    #: reponse existe, reste a arbitrer la reouverture.
    OPEN_STATUSES = ("NON REPONDU", "MANUAL_REVIEW")

    def as_dict(self) -> dict:
        return {
            "comment_id": self.comment_id,
            "created_at": self.created_at,
            "excerpt": self.excerpt,
            "status": self.status,
            "proof": self.proof,
            "source": self.source,
            "closed_at": self.closed_at,
            "gesture_after": self.gesture_after,
        }


@dataclass
class IssueReport:
    number: int
    concerns: list[ConcernFinding]
    remarks: list[RemarkFinding] = field(default_factory=list)
    reserves: list[ReserveFinding] = field(default_factory=list)
    externals: list[ExternalFinding] = field(default_factory=list)
    asks: list[AskFinding] = field(default_factory=list)
    #: Evenements de fermeture-dessus (classe ``closed-over-remark``) : une
    #: detection de classe 1-5 dont le commentaire attendait une reponse au
    #: moment de la fermeture. Quand la vue est active, l'evenement SUPPLEE
    #: sa detection dans ``unresolved`` (meme commentaire, cadre plus precis).
    closures: list[ClosureFinding] = field(default_factory=list)
    #: Commentaires ecartes par signature de lane, agreges par nom de signature
    #: (#21621). L'ecart est PUBLIE : un total de candidats ne doit jamais
    #: passer pour un recensement exhaustif du fil.
    excluded: dict[str, int] = field(default_factory=dict)
    #: Lecture IMPOSSIBLE (#29333) : le fil de cette issue n'a pas pu etre
    #: lu. Le rapport existe, il ne dit RIEN du fil — il est donc publie a
    #: part et **jamais** compte comme « sans Concern ».
    unknown: str | None = None

    @property
    def unresolved(self) -> list:
        # Les evenements de fermeture suppleent leur detection : le meme
        # commentaire ne compte pas deux fois, et l'entree visible porte le
        # cadre actionnable (la fermeture, pas seulement le silence).
        closed_ids = {f.comment_id for f in self.closures}
        return [c for c in self.concerns if c.status != "REPONDU" and c.comment_id not in closed_ids] + [
            r for r in self.remarks if r.status != "REPONDU" and r.comment_id not in closed_ids
        ] + [r for r in self.reserves if r.status != "REPONDU" and r.comment_id not in closed_ids] + [
            e for e in self.externals if e.status != "REPONDU" and e.comment_id not in closed_ids
        ] + [a for a in self.asks if a.status != "REPONDU" and a.comment_id not in closed_ids] + [
            f for f in self.closures if f.status in ClosureFinding.OPEN_STATUSES
        ]

    @property
    def gesture_after(self) -> bool:
        return (
            any(c.gesture_after for c in self.concerns)
            or any(r.gesture_after for r in self.remarks)
            or any(r.gesture_after for r in self.reserves)
            or any(e.gesture_after for e in self.externals)
            or any(a.gesture_after for a in self.asks)
            or any(f.gesture_after for f in self.closures)
        )

    def as_dict(self) -> dict:
        return {
            "number": self.number,
            "gesture_after": self.gesture_after,
            "concerns": [c.as_dict() for c in self.concerns],
            "remarks": [r.as_dict() for r in self.remarks],
            "reserves": [r.as_dict() for r in self.reserves],
            "externals": [e.as_dict() for e in self.externals],
            "asks": [a.as_dict() for a in self.asks],
            "closures": [f.as_dict() for f in self.closures],
            "excluded_by_signature": dict(self.excluded),
            "unknown": self.unknown,
        }


# --------------------------------------------------------------------------- #
# Classification (pur, sans reseau — c'est ce que les tests exercent)
# --------------------------------------------------------------------------- #


def normalise(body: str) -> str:
    return _WS.sub(" ", (body or "").strip())


def excerpt(body: str, width: int = 200) -> str:
    return normalise(body)[:width]


def classify(comment: Comment) -> str:
    """Classe un commentaire : ``concern`` | ``ack`` | ``gesture`` | ``other``.

    La decoration markdown de tete est neutralisee avant le match : une reponse
    « **Concern pris (ai-01).** » doit se lire comme un ACK, pas comme un Concern.

    Le routage porte sur **l'ensemble** des logins de lane (``LANE_LOGIN``), pas sur
    le seul compte du mainteneur : router sur un login unique faisait tomber les
    posts des autres comptes dans ``other``, le seul seau **sans plancher de
    substance** — un accuse de reception nu y refermait un Concern (#20186).
    """
    stripped = _DECORATION.sub("", comment.body or "")
    if LANE_LOGIN.match(comment.author or "") and CONCERN_PREFIX.match(stripped):
        return "ack" if ACK_PATTERN.match(stripped) else "concern"
    if GESTURE_PATTERN.search((comment.body or "")[:GESTURE_WINDOW]):
        return "gesture"
    return "other"


def lane_signature(body: str | None) -> str:
    """Signature de lane portee par le corps, ou ``""`` (classe ``user-remark``).

    Sous le login partage, l'auteur ne separe pas un post de lane d'une remarque
    du mainteneur : un corps qui porte l'une des signatures mesurees est un post
    de lane, **jamais** un candidat de la classe 2 (#20185). L'ordre d'evaluation
    est celui de ``_LANE_SIGNATURES`` ; le nom rendu sert au rapport et aux tests.
    La decoupe tete-crochets s'applique apres neutralisation de la decoration
    markdown, comme ``classify``.
    """
    text = body or ""
    for name, pattern in _LANE_SIGNATURES:
        if pattern.search(text):
            return name
    decorated = _DECORATION.sub("", text)
    # #26791 : le tag de taxonomie d'emission passe AVANT le tag de tete
    # generique, qui est ambigu et route en MANUAL_REVIEW.
    if _AGENT_TAXONOMY_TAG.match(decorated):
        return "agent-taxonomy-tag"
    if _LANE_HEAD_TAG.match(decorated):
        return "head-tag"
    return ""


def remark_act(body: str) -> str:
    """Intention declaree : ``question`` | ``directive`` | ``statement``.

    **Enregistree, pas filtrante** : la mesure du 2026-10-20 a montre que les
    marqueurs de vocabulaire (« Décision », « tranche »...) sont cites par les
    lanes elles-memes (« décision user », « le user a tranché ») — s'en servir
    comme filtre ecarterait de vraies remarques. Le champ sert a ordonner la
    lecture, l'arbitrage reste humain.
    """
    text = normalise(body)
    if "?" in text:
        return ACT_QUESTION
    if _ACT_DIRECTIVE_RE.search(text):
        return ACT_DIRECTIVE
    return ACT_STATEMENT


def hhmm_token(created_at: str) -> str:
    """``2026-10-07T15:30:59Z`` -> ``15:30Z`` (la forme citee par #18601).

    Rend ``""`` sur toute forme non ``Z`` (milliseconde, offset, ``null``) au lieu
    de lever : un seul commentaire mal forme tuait le run sur les 580 issues pour
    une donnee non essentielle (#20186). Un jeton vide **n'est pas** une citation —
    ``cite_strength`` le teste explicitement avant de s'en servir.
    """
    try:
        dt = datetime.strptime(created_at, "%Y-%m-%dT%H:%M:%SZ")
    except (TypeError, ValueError):
        return ""
    return f"{dt.hour:02d}:{dt.minute:02d}Z"


def _shares_quote(source: str, reply: str, width: int = 40, step: int = 20) -> bool:
    """Une fenetre du texte de ``source`` se retrouve-t-elle dans ``reply`` ?

    Les parametres etaient nommes a l'envers (``body``/``text``) alors que le
    premier recoit toujours le **Concern** et le second la **reponse** : le
    comportement etait correct, la lecture ne l'etait pas (#20186).
    """
    src = normalise(_LINK.sub("", source))
    if len(src) < width:
        return False
    for i in range(0, len(src) - width + 1, step):
        window = src[i : i + width]
        if window.count(" ") > width * 0.5:
            continue
        if window in reply:
            return True
    return False


#: Longueur minimale d'un extrait partage pour qu'une citation **par le texte**
#: soit tenue pour une citation. La fenetre courte (40 caracteres) de
#: ``_shares_quote`` est un **filet**, pas une preuve : mesure sur 624 issues,
#: elle attrapait des coincidences de fenetre dans des posts de lane
#: (« 46`, `37642385421`, `37642397358` » — une suite de numeros de PR partages,
#: pas une citation). Pour un **geste**, dont le texte est formule, la citation
#: par le texte n vaut que si elle est longue ; l'horodatage reste la forme
#: forte par excellence (c'est la convention mesuree : « Reponse au Concern du
#: 2026-10-18T22:26Z »).
QUOTE_STRONG_MIN = 80


def cites_concern(concern: Comment, reply: Comment) -> bool:
    """Le commentaire ``reply`` cite-t-il **ce** Concern sans ambiguite ?

    Deux formes, toutes deux explicites :

    * l'**horodatage** du Concern (convention actuelle des lanes : « Reponse au
      Concern du 2026-10-18T22:26Z »). Cette détection est donc couplée à la
      signature des lanes, qui inclut la date et l'heure à la minute en UTC ;
      le test ``test_lane_signature_contract_requires_utc_minute`` surveille
      explicitement ce contrat ;
    * un **extrait long** de son texte (>= ``QUOTE_STRONG_MIN`` caracteres).

    La fenetre courte de ``_shares_quote`` est exclue ici : c'est ce qui
    separait une citation d'une coincidence, mesure a l'appui (#2159 et les
    624 issues lues).
    """
    token = hhmm_token(concern.created_at)
    if token and token in normalise(reply.body):
        return True
    return _shares_quote(
        concern.body, normalise(reply.body), width=QUOTE_STRONG_MIN, step=20
    )


#: Force d'une citation. Les trois formes mesurees ne se valent pas : l'horodatage
#: du Concern et la citation de son texte s'obtiennent en **lisant** le Concern ;
#: le mot seul s'ecrit sans l'avoir lu. La docstring historique de ``cites``
#: concedait deja que « le mot seul ne suffit pas a distinguer un acquittement ».
CITE_STRONG = "strong"
CITE_WEAK = "weak"
CITE_NONE = "none"


def cite_strength(concern: Comment, reply: Comment) -> str:
    """``strong`` (horodatage ou citation) | ``weak`` (le mot seul) | ``none``."""
    text = normalise(reply.body)
    token = hhmm_token(concern.created_at)
    if token and token in text:
        return CITE_STRONG
    if _shares_quote(concern.body, text):
        return CITE_STRONG
    if _WORD_CONCERN.search(text):
        return CITE_WEAK
    return CITE_NONE


def cites(concern: Comment, reply: Comment) -> bool:
    """La reponse traite-t-elle CE Concern, au sens **faible** ?

    Vrai des qu'une des trois formes est presente, le mot compris : c'est le
    predicat de *reference*. Ce qui **referme** un Concern est ``proves``, qui
    separe les formes fortes de la forme faible.
    """
    return cite_strength(concern, reply) != CITE_NONE


def proves(concern: Comment, reply: Comment, kind: str) -> bool:
    """La reponse REFERME-t-elle le Concern ?

    Une citation **forte** referme. La forme **faible** (le mot seul) ne referme
    que portee par un acquittement de lane qui franchit le plancher de substance —
    doctrine de #17889 (« une lane qui prend le Concern ET pose du fond y repond »),
    et ``is_response_candidate`` a deja ecarte les acquittements nus. Hors de la,
    un commentaire qui ne fait que nommer le mot laisse le Concern en
    ``MANUAL_REVIEW`` : ni prouve traite, ni ignore (#20186).
    """
    strength = cite_strength(concern, reply)
    if strength == CITE_STRONG:
        return True
    if strength == CITE_WEAK:
        return kind == "ack"
    return False


#: Un acquittement de lane ne repond pas s'il ne fait qu'accuser reception. Une
#: lane qui prend le Concern ET pose du fond y repond (#17889 : « Concern pris en
#: compte — oui, les transcripts portent plus que la premiere vague… », 2410
#: caracteres). Seuil de substance, volontairement bas : au-dela du seul accuse.
ACK_SUBSTANCE_MIN = 120


def is_response_candidate(
    kind: str, comment: Comment, concern: Comment | None = None
) -> bool:
    """Un commentaire ``comment`` peut-il refermer ``concern`` ?

    ``concern`` est optionnel par compatibilite (les tests d'isolement
    l'appellent sans) : **sans** lui, un geste n'est jamais candidat — c'est le
    comportement historique, conserve.

    Un geste de lane qui **cite fortement** le Concern (son horodatage, un
    extrait de son texte) est en revanche une reponse : sous le login partage,
    toute reponse de lane porte un tag de protocole (``[INFO]``, ``[REPLY]``...)
    ou la signature ``lane myia-``, donc tout tombe dans ``gesture``. Sans cette
    exception, une reponse qui cite le Concern restait invisible et le Concern
    restait classe NON REPONDU — mesure : #2159, faux NON REPONDU sur la
    reponse c6259310809 au Concern c6255920966.
    """
    if kind == "concern":
        return False
    if kind == "gesture":
        return concern is not None and cites_concern(concern, comment)
    if kind == "ack":
        return len(normalise(comment.body)) >= ACK_SUBSTANCE_MIN
    return True


#: Les cinq detections de commentaires (classes 1-5 de la campagne #20185).
DETECTION_SLUGS = (
    "user-concern",
    "user-remark",
    "reviewer-reserve",
    "external-unanswered",
    "ask-unanswered",
)

#: Classes livrees par l'organe — les cinq detections plus la VUE
#: ``closed-over-remark``, qui doit rester en DERNIER : elle n'est pas une
#: detection mais un evenement de fermeture pose AU-DESSUS des cinq, et sa
#: demande force les cinq detections (``DETECTION_SLUGS``).
#: ``analyse_comments`` accepte un sous-ensemble — les tests s'en servent
#: pour scoper une classe a la fois.
CLASSES = DETECTION_SLUGS + ("closed-over-remark",)


def analyse_comments(
    number: int,
    comments: list[Comment],
    classes: tuple[str, ...] = CLASSES,
    state: str = "open",
    closed_at: str | None = None,
) -> IssueReport:
    # ``closed-over-remark`` n'est pas une detection : la demander FORCE les
    # cinq detections — l'evenement de fermeture est pose au-dessus d'un
    # commentaire porte par sa classe source.
    if "closed-over-remark" in classes:
        detections = DETECTION_SLUGS
    else:
        detections = tuple(classes)
    kinds = [classify(c) for c in comments]
    findings: list[ConcernFinding] = []
    remarks: list[RemarkFinding] = []
    reserves: list[ReserveFinding] = []
    externals: list[ExternalFinding] = []
    asks: list[AskFinding] = []
    excluded: dict[str, int] = {}

    if "user-concern" in detections:
        for i, comment in enumerate(comments):
            if kinds[i] != "concern":
                continue
            later = list(zip(comments[i + 1 :], kinds[i + 1 :]))
            candidates = [
                (other, kind)
                for other, kind in later
                if is_response_candidate(kind, other, comment)
            ]
            proof = None
            for other, kind in candidates:
                if proves(comment, other, kind):
                    proof = other.id
                    break
            if proof is not None:
                status = "REPONDU"
            elif candidates:
                status = "MANUAL_REVIEW"
            else:
                status = "NON REPONDU"
            findings.append(
                ConcernFinding(
                    comment_id=comment.id,
                    created_at=comment.created_at,
                    excerpt=excerpt(comment.body),
                    status=status,
                    proof=proof,
                    # Le geste qui **referme** le Concern n'aggrave rien : le
                    # drapeau vise les gestes poses apres le Concern et qui
                    # n'y repondent pas.
                    gesture_after=any(
                        kind == "gesture" and other.id != proof
                        for other, kind in later
                    ),
                )
            )

    if "reviewer-reserve" in detections:
        for i, comment in enumerate(comments):
            marker = reserve_marker(comment.body)
            if marker is None:
                continue
            later = list(zip(comments[i + 1 :], kinds[i + 1 :]))
            candidates = [
                (other, kind)
                for other, kind in later
                if is_response_candidate(kind, other, comment)
            ]
            # Une reserve se referme comme une remarque : par une citation
            # FORTE (horodatage du commentaire porteur, extrait long de son
            # texte). La convention mesuree des levees — « [OVERRIDE] lane
            # myia-ai-01 ... je leve la reserve d'Hermes du 14:05Z » — porte
            # l'horodatage, donc tombe dans la forme forte. Une levee qui ne
            # cite ni l'heure ni le texte reste en MANUAL_REVIEW : le plancher
            # rend la liste COMPLETE, quitte a sur-signaler.
            proof = None
            for other, kind in candidates:
                if proves(comment, other, kind):
                    proof = other.id
                    break
            if proof is not None:
                status = "REPONDU"
            elif candidates:
                status = "MANUAL_REVIEW"
            else:
                status = "NON REPONDU"
            reserves.append(
                ReserveFinding(
                    comment_id=comment.id,
                    created_at=comment.created_at,
                    excerpt=excerpt(comment.body),
                    status=status,
                    proof=proof,
                    marker=marker,
                    gesture_after=any(
                        kind == "gesture" and other.id != proof
                        for other, kind in later
                    ),
                )
            )

    if "user-remark" in detections:
        for i, comment in enumerate(comments):
            if comment.author != CONCERN_AUTHOR or kinds[i] != "other":
                continue
            signature = lane_signature(comment.body)
            # Le tag de protocole en tete est AMBIGU (#21621) : « [NanoClaw] a
            # raison de… » est une vraie remarque du mainteneur, tandis qu'un
            # « [LIVRAISON] … » est un post de lane. Faute de pouvoir trancher,
            # il est ROUTE vers MANUAL_REVIEW au lieu d'etre ecarte.
            # Un humain peut aussi copier l'en-tête d'un dossier : ne jamais
            # écarter sa remarque sans revue.
            ambiguous = signature in {"head-tag", "astra-closure-preflight"}
            if signature and not ambiguous:
                excluded[signature] = excluded.get(signature, 0) + 1
                continue
            later = list(zip(comments[i + 1 :], kinds[i + 1 :]))
            candidates = [
                (other, kind)
                for other, kind in later
                if is_response_candidate(kind, other, comment)
            ]
            # Une remarque n'est pas un Concern : seule une citation FORTE
            # (horodatage, extrait de texte) la referme. Le mot « Concern » n'est
            # pas une forme de citation d'une remarque — ``proves`` avec
            # ``kind="other"`` n'accepte deja que la force forte.
            proof = None
            for other, _kind in candidates:
                if proves(comment, other, "other"):
                    proof = other.id
                    break
            if proof is not None:
                status = "REPONDU"
            elif candidates or ambiguous:
                status = "MANUAL_REVIEW"
            else:
                status = "NON REPONDU"
            remarks.append(
                RemarkFinding(
                    comment_id=comment.id,
                    created_at=comment.created_at,
                    excerpt=excerpt(comment.body),
                    status=status,
                    proof=proof,
                    act=remark_act(comment.body),
                    gesture_after=any(
                        kind == "gesture" and other.id != proof
                        for other, kind in later
                    ),
                )
            )

    if "external-unanswered" in detections:
        for i, comment in enumerate(comments):
            author = comment.author or ""
            if LANE_LOGIN.match(author) or BOT_LOGIN.search(author):
                continue
            later = list(zip(comments[i + 1 :], kinds[i + 1 :]))
            # Seule la flotte trie un commentaire externe (#20185 : « une
            # seule reponse publique porte le triage », par la flotte) : un
            # second auteur externe ni un bot d'integration ne sont des
            # candidats de reponse. La reponse attendue cite le commentaire
            # oublie — la machinerie forte (horodatage, extrait long) tranche,
            # comme pour une remarque.
            candidates = [
                (other, kind)
                for other, kind in later
                if LANE_LOGIN.match(other.author or "")
                and is_response_candidate(kind, other, comment)
            ]
            proof = None
            for other, kind in candidates:
                if proves(comment, other, kind):
                    proof = other.id
                    break
            if proof is not None:
                status = "REPONDU"
            elif candidates:
                status = "MANUAL_REVIEW"
            else:
                status = "NON REPONDU"
            externals.append(
                ExternalFinding(
                    comment_id=comment.id,
                    created_at=comment.created_at,
                    excerpt=excerpt(comment.body),
                    status=status,
                    proof=proof,
                    author=comment.author,
                    gesture_after=any(
                        kind == "gesture" and other.id != proof
                        for other, kind in later
                        if LANE_LOGIN.match(other.author or "")
                    ),
                )
            )

    if "ask-unanswered" in detections:
        for i, comment in enumerate(comments):
            tag = ask_tag(comment.body)
            if tag is None:
                continue
            author = comment.author or ""
            # La question POSEE vient d'une lane de la flotte : un [ASK] sous
            # un login externe releve de ``external-unanswered`` (ecart publie,
            # pas silence), un bot d'integration n'attend rien.
            if BOT_LOGIN.search(author):
                continue
            if not LANE_LOGIN.match(author):
                excluded["ask-non-lane"] = excluded.get("ask-non-lane", 0) + 1
                continue
            # [ASK USER] : registre des questions user, pas ce filet (cf.
            # ``_ASK_USER_RE``) — l'ecart est publie, jamais muet.
            if _ASK_USER_RE.match(tag[3:]):
                excluded["ask-user-registry"] = (
                    excluded.get("ask-user-registry", 0) + 1
                )
                continue
            later = list(zip(comments[i + 1 :], kinds[i + 1 :]))
            # Un ASK se referme comme une reserve : par une citation FORTE
            # (horodatage du commentaire porteur, extrait long). La convention
            # mesuree des reponses — « [INFO] Reponse au [ASK] du 18:30Z » ou
            # reprise d'extrait — porte la forme forte ; le cas #2159 (geste
            # qui cite fortement = reponse) est deja celui d'``is_response_candidate``.
            candidates = [
                (other, kind)
                for other, kind in later
                if is_response_candidate(kind, other, comment)
            ]
            proof = None
            for other, kind in candidates:
                if proves(comment, other, kind):
                    proof = other.id
                    break
            if proof is not None:
                status = "REPONDU"
            elif candidates:
                status = "MANUAL_REVIEW"
            else:
                status = "NON REPONDU"
            asks.append(
                AskFinding(
                    comment_id=comment.id,
                    created_at=comment.created_at,
                    excerpt=excerpt(comment.body),
                    status=status,
                    proof=proof,
                    tag=tag,
                    gesture_after=any(
                        kind == "gesture" and other.id != proof
                        for other, kind in later
                    ),
                )
            )

    # Classe 6 ``closed-over-remark`` : une VUE sur les detections ci-dessus.
    # Un evenement n'existe que si l'issue est FERMEE ; le commentaire porte
    # le statut calcule par sa classe source, recadre par la fermeture :
    # - repondu AVANT la fermeture -> pas d'evenement (fermeture legitime) ;
    # - repondu APRES la fermeture -> ``REPONDU APRES CLOTURE`` (preuve
    #   citee) : l'evenement est rendu mais n'est PAS non resolu — rouvrir ou
    #   justifier par ecrit appartient a la phase 2 de la campagne ;
    # - sans reponse -> evenement NON REPONDU / MANUAL_REVIEW, non resolu.
    # Fail-closed : issue fermee sans ``closed_at`` exploitable -> tout
    # detection non REPONDU devient un evenement, aucune n'est fabriquee
    # ``APRES CLOTURE`` (l'instant manque, on ne l'invente pas).
    closures: list[ClosureFinding] = []
    if "closed-over-remark" in classes and state == "closed":
        closed_when = None
        if closed_at:
            try:
                closed_when = datetime.strptime(
                    closed_at, "%Y-%m-%dT%H:%M:%SZ"
                ).replace(tzinfo=timezone.utc)
            except ValueError:
                closed_when = None
        by_id = {comment.id: comment for comment in comments}
        carried = [
            ("user-concern", f) for f in findings
        ] + [
            ("user-remark", r) for r in remarks
        ] + [
            ("reviewer-reserve", r) for r in reserves
        ] + [
            ("external-unanswered", e) for e in externals
        ] + [
            ("ask-unanswered", a) for a in asks
        ]
        for source, finding in carried:
            if finding.status == "REPONDU":
                proof_when = (
                    by_id[finding.proof].when
                    if finding.proof is not None and finding.proof in by_id
                    else None
                )
                if (
                    closed_when is not None
                    and proof_when is not None
                    and proof_when > closed_when
                ):
                    closures.append(
                        ClosureFinding(
                            comment_id=finding.comment_id,
                            created_at=finding.created_at,
                            excerpt=finding.excerpt,
                            status="REPONDU APRES CLOTURE",
                            proof=finding.proof,
                            source=source,
                            closed_at=closed_at or "",
                            gesture_after=finding.gesture_after,
                        )
                    )
                continue
            closures.append(
                ClosureFinding(
                    comment_id=finding.comment_id,
                    created_at=finding.created_at,
                    excerpt=finding.excerpt,
                    status=finding.status,
                    proof=finding.proof,
                    source=source,
                    closed_at=closed_at or "",
                    gesture_after=finding.gesture_after,
                )
            )

    return IssueReport(
        number=number,
        concerns=findings,
        remarks=remarks,
        reserves=reserves,
        externals=externals,
        asks=asks,
        closures=closures,
        excluded=excluded,
    )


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


def _fingerprint_of(node: dict) -> Fingerprint:
    """L'empreinte d'un noeud de recherche (etat, fermeture, fil)."""
    raw = str(node.get("state") or "").upper()
    if raw in ("CLOSED", "MERGED"):
        state = "closed"
    elif raw == "OPEN":
        state = "open"
    else:
        state = None
    total = (node.get("comments") or {}).get("totalCount")
    return Fingerprint(
        updated_at=node.get("updatedAt"),
        state=state,
        closed_at=node.get("closedAt"),
        total_comments=total if isinstance(total, int) else None,
    )


def _search_nodes(
    since: str, state: str, kinds: tuple[str, ...]
) -> list[tuple[int, Fingerprint]]:
    """(numero, empreinte) de chaque issue/PR de la fenetre, en un aller par lots.

    L'etat de l'issue descend **avec** la liste (#29333) : plus de lecture
    REST par issue pour savoir si elle est fermee.
    """
    out: list[tuple[int, Fingerprint]] = []
    seen: set[int] = set()
    for kind in kinds:
        query = f"repo:{REPO} is:{kind} updated:>={since}"
        if state == "open":
            query += " is:open"
        elif state == "closed":
            query += " is:closed"
        after = None
        while True:
            args = ["api", "graphql", "-f", f"query={GRAPHQL_SEARCH}", "-f", f"q={query}"]
            if after:
                args += ["-f", f"after={after}"]
            data = gh_json(args)["data"]["search"]
            for node in data["nodes"]:
                # ``search`` rend une union : un type que les fragments ne
                # couvrent pas (Discussion) revient sans ``number``. Les deux
                # types voulus sont couverts ; le reste est ignore, jamais fatal.
                number = node.get("number")
                if number is None:
                    continue
                if number not in seen:
                    seen.add(number)
                    out.append((number, _fingerprint_of(node)))
            page = data["pageInfo"]
            if not page["hasNextPage"]:
                break
            after = page["endCursor"]
    return out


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
    return [number for number, _ in _search_nodes(since, state, kinds)]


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
    if args.issues:
        numbers = list(dict.fromkeys(args.issues))
    else:
        kinds = ("issue",) if args.issues_only else ("issue", "pr")
        try:
            pairs = _search_nodes(args.since, args.state, kinds)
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
