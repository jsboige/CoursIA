#!/usr/bin/env python3
"""La couche d'ANALYSE des commentaires de l'organe des concerns (#26364, T7).

L'organe `scripts/ci/check_issue_concerns.py` parle au reseau (les lectures
`gh`), au disque (le cache local des fils) et au journal (stdout, stderr).
Sa fonction `analyse_comments` y melangeait ce qui se LIT (les commentaires
deja lus, l'etat de l'issue, l'instant de fermeture) et ce qui se DECIDE (les
six classes de recensement, le statut de chaque commentaire, la preuve qui le
referme, les ecarts publies).

Ce module ne parle a PERSONNE : il ne lit aucun fichier, n'appelle aucun
reseau, n'ecrit rien, ne rend aucun code de sortie et ne consulte aucune
horloge. Il recoit des structures deja lues et rend des structures.

Purete
------
La purete est verifiee sur l'ARBRE SYNTAXTIQUE du module
(`scripts/tests/test_issue_concerns_analyse.py`) : aucun import hors de la
bibliotheque standard pure (`re`, `dataclasses`, `datetime`), aucun appel
d'E/S, aucune racine d'attribut qui touche au monde, aucune lecture d'horloge
-- et surtout AUCUN import de l'organe (le cycle serait oriente vers
l'organe, et le module ne serait plus testable seul).

Ce qui RESTE a l'organe
-----------------------
Les EFFETS : la lecture des fils (`fetch_comments`), la lecture de l'etat
(`fetch_issue_state`), le cache local, la MESURE de la recherche GraphQL
(`_search_nodes` : l'organe appelle `gh`, le module decide de la forme de la
demande et de la lecture des noeuds), le rendu (`render_text`), le journal et
les codes de sortie.

Comportement
------------
Aucun comportement ne change : les memes entrees rendent le meme rapport, les
memes statuts, les memes preuves, les memes ecarts publies. Le corps des
decisions a ete deplace TEL QUEL ; l'organe RELIT chaque symbole depuis le
module (une seule definition, deux consommateurs : l'organe et ses tests).
"""

from __future__ import annotations

import re
from dataclasses import dataclass, field
from datetime import datetime, timezone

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

#: Un tag de protocole **cite dans un chapeau** de premiere ligne : le corps ne
#: commence pas par le tag, donc aucune signature ne le voit, et le post de
#: flotte tombe dans le seau des remarques du mainteneur. Mesure #20185 sur le
#: corpus hors ligne de la cache de l'organe (2 976 fils, 2026-12-16) : **13
#: commentaires de cette forme dans le corpus de cache**, dont **5 affirmaient
#: `NON REPONDU`** (#11601 deux fois, #11703, #27130, #28880) — or les cinq
#: sont des posts de flotte (compte rendu de cloture, correction d'une
#: livraison, rapport d'instrument). Le seuil d'escalade de la campagne
#: (3 occurrences d'une meme cause) est atteint : la cause a produit un
#: organe, pas un refus ecrit.
#:
#: La forme reste **ambigue** (une remarque du mainteneur peut citer un tag) :
#: elle est routee vers ``MANUAL_REVIEW``, jamais ecartee. La borne est la
#: premiere ligne : le motif `[^\n]{1,400}\[` accepte le crochet jusqu'au
#: **401e** caractere de la ligne (les 400 premiers caracteres de contenu,
#: plus le crochet) ; un tag cite dans une ligne ulterieure reste invisible,
#: comme avant.
#:
#: Un `?` dans la premiere ligne **elimine** la signature, meme dans une
#: citation ou une URL : c'est un choix conservateur, mesure par le signe de
#: question du mainteneur, et la sous-detection qu'il induit n'est pas
#: mesuree. Le retour est `NON REPONDU` (pas de regression), jamais une
#: exclusion.
_PROTOCOL_TAG_IN_LEAD_IN = re.compile(
    r"\A[^\n]{1,400}\[(?:CLAIMED|CLAIMED-AMEND|VERIFICATION|DELIVERED|"
    r"RELEASED|INFO|DONE|LIVRAISON|COMPLEMENT|ADJOINT PREFLIGHT|"
    r"CLOSURE PREFLIGHT|OVERRIDE|WARN|ERROR|BLOCKED|ASK|REPLY|ACK|"
    r"PROPOSAL)\]",
    re.IGNORECASE,
)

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
    issueCount
    nodes {
      ... on Issue { number updatedAt state closedAt comments { totalCount } }
      ... on PullRequest { number updatedAt state closedAt comments { totalCount } }
    }
  }
}
"""

#: Le plafond de pagination de la recherche GraphQL : **1 000 resultats au
#: plus**, par type de noeud. Au-dela, la pagination s'arrete et le reste de la
#: population disparait **en silence** (mesure #20185 : 5 378 issues
#: correspondaient a la fenetre `updated:>=2026-09-01`, 1 000 seulement ont ete
#: lues — le recensement ne portait que 18,5 % de la population).
SEARCH_CEILING = 1000


def search_total(data: dict) -> int | None:
    """La population totale d'une page de recherche (`search.issueCount`).

    **`None` quand la mesure est absente** (champ manquant, ou present mais
    non entier) ; `0` quand la mesure est presente et vaut zero. Un zero
    mesure et un total absent ne disent pas la meme chose : le premier est
    une population **vide**, le second une population **inconnue**.
    """
    search = (data or {}).get("search") or {}
    if "issueCount" not in search:
        return None
    try:
        return int(search["issueCount"])
    except (TypeError, ValueError):
        return None


def truncation_verdict(total: int | None, scanned: int) -> str:
    """`COMPLET`, `TRONQUE` ou `INCONNU` — la troncature est un etat PUBLIE.

    Une population mesuree plus large que la liste lue signifie que le
    recensement ne porte pas sur toute la fenetre : il doit etre dit, sinon la
    liste passe pour complete alors qu'elle est partielle.

    Une population **non mesuree** (`None` : liste explicite `--issues`, ou
    reponse GraphQL sans `issueCount`) ne vaut ni `COMPLET` ni `TRONQUE` :
    elle rend `INCONNU`. Une population mesuree a **zero** rend `INCONNU`
    aussi : un zero n'est jamais une preuve de completude. Publier `COMPLET`
    sans mesure serait exactement le silence que cet etat existe pour
    supprimer.
    """
    if not total:
        return "INCONNU"
    if scanned < total:
        return "TRONQUE"
    return "COMPLET"


def types_sans_total(population_par_type: dict[str, int | None]) -> list[str]:
    """Les types demandes dont la population n'a pas ete mesuree.

    Un type sans total n'est pas une population vide : c'est une population
    **inconnue**. La somme des totaux connus ne decrit alors pas la
    population de la fenetre.
    """
    return sorted(kind for kind, total in population_par_type.items()
                  if total is None)


def types_incoherents(
    population_par_type: dict[str, int | None], lus_par_type: dict[str, int]
) -> list[str]:
    """Les types dont les noeuds lus EXCEDENT la population mesuree.

    Un exces est une **incoherence**, pas une troncature : la lecture a rendu
    plus de noeuds que la population mesuree n'en compte. Mesure du 16/12 par
    l'adjoint (`myia-po-2025:CoursIA-2`) : 2 issues annoncees pour 1 noeud
    lu, 2 PR annoncees pour 3 noeuds lus -- les deux SOMMES valaient 4, le
    verdict etait `COMPLET`, et l'incoherence du type `pr` passait
    inapercue. Les sommes se compensent ; les types, non.
    """
    return sorted(kind for kind, total in population_par_type.items()
                  if total is not None
                  and lus_par_type.get(kind, 0) > total)


def census_verdict(
    population_par_type: dict[str, int | None], lus_par_type: dict[str, int]
) -> str:
    """Le verdict de completude se juge **PAR TYPE**, jamais sur une somme.

    `COMPLET` exige que **chaque type demande** porte une population
    mesuree ET que tous ses noeuds aient ete lus : une somme de totaux
    partiels ne decrit pas la fenetre, et deux sommes egales ne disent pas
    que les deux types sont complets. Le faux vert mesure le 16/12 par
    l'adjoint (`myia-po-2025:CoursIA-2`) : 2 issues mesurees + 1 PR sans
    `issueCount` donnaient `population_par_type = {'issue': 2}`,
    `population_lue = 3` et `recensement = COMPLET` — la somme des seuls
    totaux renseignes etait comparee aux noeuds de **tous** les types.

    L'ordre des verifications est celui du contrat : d'abord les
    **incoherences** (un type a rendu plus de noeuds lus que sa population
    mesuree), ensuite les **deficits** (moins de noeuds lus que de noeuds
    mesures). Une incoherence ne se compense pas avec un deficit : elle
    rend `INCONNU`.
    """
    if not population_par_type:
        return "INCONNU"
    if types_sans_total(population_par_type):
        return "INCONNU"
    if types_incoherents(population_par_type, lus_par_type):
        return "INCONNU"
    for kind, total in population_par_type.items():
        if lus_par_type.get(kind, 0) < total:
            return "TRONQUE"
    return "COMPLET"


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
    # #20185 : un tag de protocole CITE dans un chapeau de premiere ligne. La
    # signature vient APRES celle de tete (un tag en tete reste `head-tag`), et
    # une premiere ligne **interrogative** est exclue : une question du
    # mainteneur qui cite un dossier dans sa prose reste une remarque a traiter
    # (doctrine du depot, temoin
    # ``test_closure_preflight_mention_is_not_a_lane_signature``).
    premiere = decorated.split("\n", 1)[0]
    if "?" not in premiere and _PROTOCOL_TAG_IN_LEAD_IN.search(premiere):
        return "protocol-tag-in-lead-in"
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
            ambiguous = signature in {"head-tag", "astra-closure-preflight",
                                      "protocol-tag-in-lead-in"}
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
# Recherche : la FORME de la demande et la LECTURE des noeuds (pur)
# --------------------------------------------------------------------------- #


def fingerprint_of(node: dict) -> Fingerprint:
    """L'empreinte d'un noeud de recherche (etat, fermeture, fil).

    Meme conversion que celle de l'organe avant l'extraction : l'etat GraphQL
    (`OPEN` / `CLOSED` / `MERGED`) est rendu en semantique REST (`open` /
    `closed`), un etat inconnu reste inconnu, et un compteur de commentaires
    absent (ou non entier) ne vaut pas zero.
    """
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


def search_query(repo: str, kind: str, since: str, state: str) -> str:
    """La requete de recherche des issues (ou des PRs) d'une fenetre.

    L'etat restreint la fenetre (`is:open` / `is:closed`) ; un etat `all`
    ne restreint rien. Meme chaine que celle de l'organe avant l'extraction.
    """
    query = f"repo:{repo} is:{kind} updated:>={since}"
    if state == "open":
        query += " is:open"
    elif state == "closed":
        query += " is:closed"
    return query


def search_args(query: str, after: str | None = None) -> list[str]:
    """Les arguments `gh api graphql` d'une page de recherche.

    Le curseur `after` n'est passe que s'il existe : une premiere page n'en
    porte pas.
    """
    args = ["api", "graphql", "-f", f"query={GRAPHQL_SEARCH}", "-f", f"q={query}"]
    if after:
        args += ["-f", f"after={after}"]
    return args


def fingerprints_from_nodes(nodes: list[dict]) -> list[tuple[int, Fingerprint]]:
    """Les couples (numero, empreinte) d'une page de noeuds de recherche.

    `search` rend une union : un type que les fragments ne couvrent pas (une
    Discussion) revient sans `number`. Il est IGNORE, jamais fatal.
    """
    out: list[tuple[int, Fingerprint]] = []
    for node in nodes:
        number = node.get("number")
        if number is None:
            continue
        out.append((number, fingerprint_of(node)))
    return out
