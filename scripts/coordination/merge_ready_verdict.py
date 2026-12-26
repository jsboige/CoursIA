"""La COUCHE DE VERDICT de disponibilite a la fusion de l'organe merge_ready.

(#26364, tranche T7 -- dette technique des organes)

« merge_ready.py » decide, pour chaque PR ouverte, si elle est disponible a la
fusion : perimetre et tag Grain, disposition de review, approbation Lean,
etapes du job rouge, priorite de service, ordre de la file, forme de l'issue du
rouge de « main ». Ce module porte la PART QUI DECIDE de cette couche :
il recoit du TEXTE ou des STRUCTURES deja lues et rend des STRUCTURES.

Le module est PUR : ni lecture de fichier, ni appel reseau, ni ecriture, ni
code de sortie, ni lecture de l'horloge, ni journalisation, ni « print ». Il
n'importe jamais l'organe -- la fleche est a sens unique. Son contrat de purete
est verifie sur son ARBRE SYNTAXTIQUE par
« scripts/tests/test_merge_ready_verdict.py ».

Une fonction voisine reste dans l'organe : « advisory_jobs » lit le roster des
YAML de « .github/workflows » par « pr_gate.derive_advisory_jobs » et le memorise
dans un cache de module -- elle est IMPURE (disque + etat global) et n'est donc
pas deplacee. L'organe garde aussi ses lectures, ses appels « gh », son
horloge, son journal et son code de sortie : il MESURE, ce module DECIDE.

Aucune decision n'est dupliquee : l'organe importe les noms de ce module et
les expose dans son propre espace de noms.
"""
from __future__ import annotations

import json
import re

import pool_review_verdicts as review_canon
import pr_gate
from grain_tag import TIERS, parse_grain_tag

# --- course de base et erreurs de portee generale --------------------------

#: Motif de la course de base, dans le texte d'echec de « gh pr merge »
#: (GraphQL : « Base branch was modified. Review and try the merge again. »).
#: Reconnaissance LITTERALE : un motif non reconnu n'est jamais lu comme une
#: course, il garde le disjoncteur.
BASE_MODIFIED_MARKER = "base branch was modified"

# Marqueurs d'une erreur de PORTEE GENERALE : ce qui frappe tous les appels de
# la meme facon ne doit pas etre isole par PR, sinon une panne de jeton ou de
# quota se lit comme une collection de « run-error » attribuees a des PRs
# innocentes (#17672, point 3). Liste volontairement courte et litterale : un
# texte non reconnu fait ISOLER l'erreur (le balayage continue, rc=1, la PR
# est nommee), jamais l'inverse.
PASS_WIDE_ERROR_MARKERS = (
    "bad credentials",
    "requires authentication",
    "rate limit",
    "http 401",
    "http 403",
    "could not resolve host",
    "no such host",
    "connection refused",
    "connection reset",
    "timed out",
)

# --- disposition de review classee a la tete evaluee (point 1 de #17672) ----

# Trois etats, toujours lus a la tete que la ligne de journal declare :
#   « approved-exact-head »  une voix approbatrice gouverne CETTE tete ;
#   « approval-not-on-head » une approbation existe dans la fenetre lue, mais
#                             elle ne couvre pas la tete evaluee ;
#   « no-approval »          aucune approbation lue.
# Les deux surfaces du canon sont lues : l'etat REEL de l'API (APPROVED) et le
# verdict type du CORPS en COMMENT -- la seule surface dont dispose le jeton du
# cluster.
APPROVED_EXACT_HEAD = "approved-exact-head"
APPROVAL_NOT_ON_HEAD = "approval-not-on-head"
NO_APPROVAL = "no-approval"

#: Ce qui vaut approbation : l'etat REEL « APPROVED », ou le verdict type
#: « LGTM » emis en corps de voix.
APPROVING_VOICES = frozenset({"APPROVED", "LGTM"})

# --- motifs d'une PR sans approbation (#33864, point 6) --------------------
#
# Le journal distingue une PR que le coordinateur a REFUSEE d'une PR qu'il n'a
# jamais lue : les deux etaient motivees par le meme motif, la PR refusee
# attendait une correction, l'autre attendait une lecture.

#: Le coordinateur n'a jamais approuve cette PR (aucune voix, ou voix qui
#: n'approuve pas).
MOTIF_JAMAIS_APPROUVEE = "no-coordinator-approval"
#: La derniere voix du coordinateur demande des changements.
MOTIF_CHANGEMENTS_DEMANDES = "coordinator-changes-requested"
#: Les verdicts par lesquels le coordinateur refuse : l'etat REEL de l'API et le
#: verdict type en corps de voix (canon `pool_review_verdicts`).
VOIX_REFUSANTES = frozenset({"CHANGES_REQUESTED", "CONCERNS"})


def _motif_sans_approbation(derniere_voix: str | None) -> str:
    """Le motif d'une PR que la derniere voix du coordinateur n'approuve pas.

    Une voix qui REFUSE a son motif : la PR a ete lue, et refusee. Sans voix,
    ou avec une voix qui ne refuse pas, la PR n'est pas approuvee -- le motif
    d'avant (#33864).
    """
    if derniere_voix in VOIX_REFUSANTES:
        return MOTIF_CHANGEMENTS_DEMANDES
    return MOTIF_JAMAIS_APPROUVEE

# --- mergeabilite en cours de calcul ----------------------------------------

#: Etats de mergeabilite « en cours de calcul » : la valeur textuelle
#: « unknown » et l'ABSENCE de valeur (« null »).
MERGEABLE_PENDING_STATES = ("", "unknown")

# --- lecture groupee des approbations (ordre de service, #28009) -----------

#: PRs ouvertes par page GraphQL.
PRIORITE_PAGE = 50
#: Garde pathologique : 20 pages x 50 = 1 000 PRs ouvertes ; au-dela, la
#: lecture est INCOMPLETE, donc non mesuree.
PRIORITE_MAX_PAGES = 20
#: Dernieres reviews du coordinateur lues par PR et par voix.
PRIORITE_REVUES = 10
#: Borne de DUREE de la lecture entiere (mesure : 14 s pour 6 pages), portee
#: par le runner comme l'echeance d'une PR.
PRIORITE_BUDGET_S = 90.0
#: Un login entre dans la requete GraphQL : il est borne a la grammaire des
#: logins GitHub avant d'y etre ecrit (fail-closed : hors grammaire, la
#: lecture n'est pas mesuree).
PRIORITE_LOGIN_RE = re.compile(r"^[A-Za-z0-9-]+(?:\[bot\])?$")

PRIORITE_QUERY = """
query($after: String) {
  repository(owner: "%s", name: "%s") {
    pullRequests(first: %d, states: OPEN, after: $after,
                 orderBy: {field: CREATED_AT, direction: ASC}) {
      pageInfo { hasNextPage endCursor }
      nodes {
        number
        headRefOid
        isDraft
        reviewDecision
        %s
      }
    }
  }
}
"""

PRIORITE_LUE = "mesuree"
PRIORITE_NON_MESUREE = "non-mesuree"

#: Depot par defaut de la requete de priorite ; l'organe passe son « REPO ».
REPO_DEFAUT = "jsboige/CoursIA"

# --- identities du coordinateur ---------------------------------------------

#: Voix par defaut du coordinateur. L'organe passe ses propres constantes
#: (« COORDINATOR_VOICES », surchargeable par un test) ; ces valeurs servent
#: aux appels sans argument.
COORDINATOR_USER = "myia-ai-01"
COORDINATOR_LANE_APP_LOGIN = "coursia-coord-ai01[bot]"
COORDINATOR_VOICES = frozenset((COORDINATOR_USER, COORDINATOR_LANE_APP_LOGIN))

#: Les PRs réchauffées sont celles qui portent une VOIX du coordinateur.
WARMUP_VOICES = frozenset((COORDINATOR_USER, COORDINATOR_LANE_APP_LOGIN))

#: Etats d'une review qui disent « cette PR peut encore etre mergee ».
WARMUP_STATES = frozenset(("APPROVED", "COMMENTED", "LGTM"))

# --- issue canonique du rouge de « main » (#26706) ----------------------

#: Le titre est le prefixe ci-dessous, suivi du check et du test en echec.
MAIN_RED_ISSUE_TITLE_PREFIX = "[main-red]"

#: Marqueur HTML de l'issue du rouge.
MAIN_RED_ISSUE_MARKER = "<!-- coursia:main-red-sentinel -->"

#: Etapes d'INFRASTRUCTURE du job « Scripts Tests (CPU) ». Une « failure » dont
#: la PREMIERE etape en echec est l'une d'elles n'est pas un verdict de code :
#: le job n'a pas execute un seul test.
MAIN_RED_INFRA_STEP_MARKERS = (
    "set up job",
    "actions/checkout",
    "actions/setup-python",
    "install dependencies",
    "purger un work dir",
    "[heal]",
    # T-K (#25510) : les deux etapes du checkout borne.
    "t-k :",
)

# --- perimetre et tag Grain -------------------------------------------------

OUT_OF_FLEET_BRANCH_PREFIX = "claude/"

# --- PR empilee sur une parente non-encore mergee ---------------------------

# Conventions retenues pour detecter une PR empilee sur une parente non-encore
# mergee, dans le body de la PR courante : « Depends on #N », « Blocked by #N »
# et « Stacked on #N ». Les emojis prefixant la mention sont toleres.
_STACKED_PATTERNS = (
    re.compile(r"(?:^|\s|[\W_])(?:depends\s+on|blocked\s+by|stacked\s+on|"
               r"requires|stack\s*:)\s*#(\d+)", re.IGNORECASE | re.MULTILINE),
)

# --- checks non bloquants ---------------------------------------------------

#: Second marqueur de non-bloquant du depot : le gate reconnait « advisory »,
#: et le depot ecrit aussi « non-blocking » dans le nom de certains checks.
NON_BLOCKING_MARKER = "non-blocking"


class UnexpectedError(Exception):
    """Erreur inattendue d'un outil ou de l'API, non prevue par le contrat.

    Depuis #17672 (point 3), elle n'arrete plus le run par principe : le
    balayage distingue une erreur attribuable a la PR en cours d'une erreur de
    portee generale (jeton, quota, reseau), qui arrete tout (cf « is_pass_wide »).
    """


def scope_exclusion(path: str) -> str | None:
    """Raison d'exclusion de perimetre (b) pour un chemin, sinon None.

    Fail-closed : .claude/ et .github/ (repertoires), CLAUDE.md (tout
    niveau). Les separateurs sont normalises en / (gh rend des /, on
    accepte aussi des \\ par prudence).
    """
    p = (path or "").replace("\\", "/")
    if p == ".claude" or p.startswith(".claude/"):
        return f"scope:.claude:{path}"
    if p == ".github" or p.startswith(".github/"):
        return f"scope:.github:{path}"
    if p == "CLAUDE.md" or p.endswith("/CLAUDE.md"):
        return f"scope:CLAUDE.md:{path}"
    return None


def grain_exclusion(body: str | None, head_ref: str | None = None) -> str | None:
    """Raison d'exclusion du tag Grain, sinon None.

    Le lecteur est le parseur PARTAGE (grain_tag.parse_grain_tag, #9485) :
    formes tolerees (gras, titre, sans deux-points) et refus de substance
    (aucun TIER/GENRE lisible -> None). DEEP est dans le perimetre depuis
    Q131 (2026-10-19), sous la meme approbation prealable du coordinateur
    que MED et LIGHT. Une PR hors flotte (branche ``claude/*``) n'a pas de
    tag par construction : son absence n'est pas une exclusion. Ailleurs,
    un tag absent ou un tier hors (DEEP, MED, LIGHT) est illisible au sens
    de la grammaire -> fail-closed.
    """
    tag = parse_grain_tag(body)
    if tag is None:
        if (head_ref or "").startswith(OUT_OF_FLEET_BRANCH_PREFIX):
            return None
        return "grain-tier-unparsable"
    tier = tag.get("tier") or ""
    if tier not in TIERS:
        return f"grain-tier-unknown:{tier}"
    return None


def _review_voice_state(review: dict) -> str | None:
    """L'etat REEL d'une review, ou le verdict type de son corps (canal COMMENT).

    Meme lecture a deux surfaces que le canon (``REAL_STATES`` puis
    ``VERDICT_RE``), pour la meme raison : le jeton du cluster ne peut poster que
    des COMMENT, son verdict vit donc dans le corps (#16926). Une voix sans
    verdict type n'est pas une approbation -- un commentaire de lane, de CI ou
    un ``COMMENTED`` muet ne dit rien de la disposition.

    ``DISMISSED`` n'est jamais approbateur : une approbation ANNULEE ne
    gouverne plus, meme si son corps porte encore le jeton type (reserve 2
    Hermes 2026-09-26 : le croisement des deux surfaces manquait).
    """
    state = str(review.get("state") or "")
    if state == "DISMISSED":
        return None
    if state in review_canon.REAL_STATES:
        return state
    match = review_canon.VERDICT_RE.search(str(review.get("body") or ""))
    return match.group(1) if match else None


def review_disposition(view: dict, head: str) -> str:
    """La disposition de review, CLASSEE a la tete evaluee (point 1 de #17672).

    La tete gouverne : une approbation posee sur un commit anterieur ne couvre
    pas le commit qui va etre merge, et c'est cette difference que le dossier
    n'exprime pas (il hache l'oid de review sans le comparer). La voix qui
    gouverne une tete est la PLUS RECENTE des VOIX posees sur cette tete
    (latest-wins, la discipline du canon) : une approbation suivie, sur la
    meme tete, d'une voix qui n'approuve pas, n'est plus une approbation.
    Une ligne qui n'est pas une voix au sens du canon (pas d'etat REEL ni de
    ``VERDICT`` type en corps -- commentaire de lane, ``[OVERRIDE]``, CI) ne
    detrone rien : le latest-wins porte sur les voix, pas sur les lignes
    ``reviews[]`` (reserve 1 Hermes 2026-09-26).

    Fonction pure : la vue est deja fetchee, aucun appel supplementaire.
    """
    reviews = [row for row in (view.get("reviews") or []) if isinstance(row, dict)]
    at_head = [
        row
        for row in reviews
        if str(((row.get("commit") or {}).get("oid")) or "") == head
    ]
    voices_at_head = [row for row in at_head if _review_voice_state(row)]
    if voices_at_head:
        latest = max(voices_at_head, key=lambda row: str(row.get("submittedAt") or ""))
        if _review_voice_state(latest) in APPROVING_VOICES:
            return APPROVED_EXACT_HEAD
    if any(_review_voice_state(row) in APPROVING_VOICES for row in reviews):
        return APPROVAL_NOT_ON_HEAD
    return NO_APPROVAL


def _warmup_state(review: dict) -> str:
    """Etat d'une review, pour le CHOIX du rechauffage (aucun verdict).

    Un ``COMMENTED`` porte son verdict dans son CORPS (le canal du jeton du
    cluster) : c'est ce verdict qui compte, pas l'etat muet. L'extraction
    est celle du CANON (``pool_review_verdicts._voice``) -- la meme pour les
    deux formes (``VERDICT: X`` et le prefixe de persona) : un verdict
    reecrit ici derivera de celui qui gouverne.
    """
    state = str(review.get("state") or "")
    voice = review_canon._voice(review.get("body")) or {}
    verdict = str(voice.get("verdict") or "")
    if state == "COMMENTED" and verdict:
        return verdict
    return state or verdict


def warm_up_candidates(rows: list) -> list[int]:
    """PRs a rechauffer : celles qui portent une voix du coordinateur.

    Les PRs sans aucune voix du coordinateur s'arretent a l'etape 2 : elles
    n'atteignent jamais la lecture de mergeabilite, et les rechauffer
    consommerait le jeton partage pour rien. Mesure du 16/11 sur le pool
    vivant : 178 PRs ouvertes, 35 candidates.
    """
    out: list[int] = []
    for row in rows:
        if not isinstance(row, dict):
            continue
        number = row.get("number")
        if number is None:
            continue
        for review in row.get("latestReviews") or []:
            if not isinstance(review, dict):
                continue
            author = review.get("author") or {}
            login = str(author.get("login") or "") if isinstance(author, dict) else ""
            if login not in WARMUP_VOICES:
                continue
            if _warmup_state(review) in WARMUP_STATES:
                out.append(int(number))
                break
    return sorted(set(out))


def is_base_modified_race(message: str) -> bool:
    """Le message d'echec decrit-il une course de base (#26771) ?"""
    return BASE_MODIFIED_MARKER in (message or "").lower()


def is_pass_wide(exc: BaseException) -> bool:
    """L'erreur frappe-t-elle TOUTE la passe (jeton, quota, reseau) ou une seule PR ?

    Le texte cherche est celui que les appels gh renseignent avec le stderr de
    l'outil (cf ``fetch_pr_view``), donc un refus d'authentification
    ou un quota epuise y figure tel que gh l'a ecrit.
    """
    text = str(exc).lower()
    return any(marker in text for marker in PASS_WIDE_ERROR_MARKERS)


def _lean_attestation_reason(undeclared: list[str]) -> str:
    """Le motif rendu quand l'attestation manque ou est perimee.

    Un lake INTRODUIT par la PR et non declare au manifeste rend le motif
    generique muet (« pas d'attestation ») alors que le blocage est
    STRUCTUREL : aucune attestation ne peut couvrir un lake que le manifeste
    ne declare pas. On nomme donc le lake -- le motif porte le geste.
    """
    if undeclared:
        return "lean:lake-not-declared:" + ",".join(undeclared)
    return "lean:no-local-build-attestation"


def mergeable_pending(state: str) -> bool:
    """L'etat de mergeabilite est-il EN COURS DE CALCUL ?

    Deux formes, meme sens : la valeur textuelle ``unknown`` et l'absence de
    valeur (``null``). Une PR dont l'etat est en cours de calcul n'est pas
    une PR refusee : son etat se resout tout seul en 10 a 20 s (mesure du
    16/11). La traiter comme un refus evaluait une PR mergeable avant la
    fin de son calcul -- et la traiter comme un etat stable bloquait le
    passage (#26799).
    """
    return state in MERGEABLE_PENDING_STATES


def _is_non_blocking(name: str, jobs: frozenset[str]) -> bool:
    """Un check qui ne bloque pas, au sens du gate ET de #25059.

    Le test est celui du gate : ``pr_gate.is_advisory`` (le job porte le
    marqueur, ou son workflow le porte -- roster derive des YAML). Le second
    marqueur du depot (``non-blocking``) est ajoute ici parce qu'il n'est pas
    dans ``ADVISORY_MARKER`` : un check qui ne porte QUE ce marqueur ne
    bloque pas le gate, il ne doit pas bloquer l'organe de merge non plus.

    #32301 : le gate range aussi les noms de ``pr_gate.REVIEW_ONLY_CHECKS``
    dans le seau consultatif (``pr_gate._is_advisory_name`` : un check dont le
    verdict vit dans la review, pas dans le check-run). La constante est LUE
    dans ``pr_gate`` -- jamais recopiee -- et comparee avec la meme
    normalisation que le gate (casse et espaces des bords).
    """
    if (name or "").strip().lower() in pr_gate.REVIEW_ONLY_CHECKS:
        return True
    workflow_label = "advisory" if name in jobs else ""
    if pr_gate.is_advisory(name, workflow_label):
        return True
    return NON_BLOCKING_MARKER in (name or "").lower()


def _est_un_timeout(motif: str | None) -> bool:
    """Indique si un motif de verdict nomme un delai expire."""
    return bool(motif) and "timeout" in motif


def _est_un_timeout_d_etape(motif: str | None) -> bool:
    """Le delai expire est-il celui d'une ETAPE a delai PROPRE ?

    Une etape qui a SON delai (l'arbre combine : 900 s ; les
    revendications d'ordinal : 600 s) dispose de son propre budget : son
    depassement est un defaut de l'ETAPE, pas une evaluation gaspillee.

    La distinction compte (#32336) : ce cout n'arme pas le mode degrade.
    Sinon le mode degrade tronque l'etape -- et les PRs approuvees et
    `clean` sont ecartees en cascade sur `combined-tree-timeout` (mesure
    du 15/12 : 6 PRs a 4 min 35 s chacune, de 18:16Z a 18:43Z).
    """
    if not motif:
        return False
    return motif.startswith("combined-tree-") or motif == (
        "twin-collision-timeout:open-claims"
    )


def _priorite_aliases(voices: frozenset[str] | None = None) -> dict[str, str]:
    """Alias GraphQL -> login de la voix du coordinateur que lit cet alias.

    « voices » est fourni par l'organe (sa constante « COORDINATOR_VOICES » peut
    etre surchargee par un test) ; a defaut, les voix par defaut du module.
    """
    source = COORDINATOR_VOICES if voices is None else voices
    return {
        f"voix{index}": login
        for index, login in enumerate(sorted(source))
    }


def _priorite_query(voices: frozenset[str] | None = None,
                    repo: str = REPO_DEFAUT) -> str:
    """La requete d'une page ; leve « ValueError » sur un login hors grammaire."""
    owner, _, name = repo.partition("/")
    champs = []
    for alias, login in sorted(_priorite_aliases(voices).items()):
        if not PRIORITE_LOGIN_RE.match(login):
            raise ValueError(f"login hors grammaire : {login!r}")
        champs.append(
            f'{alias}: reviews(last: {PRIORITE_REVUES}, author: "{login}") '
            "{ totalCount nodes { state body submittedAt "
            "author { login __typename } commit { oid } } }"
        )
    return PRIORITE_QUERY % (owner, name, PRIORITE_PAGE, "\n".join(champs))


def _priorite_motif(texte: str) -> str:
    """Premiere ligne non vide d'un diagnostic, bornee.

    Le motif d'une lecture non mesuree est imprime dans le bilan : il nomme
    la CAUSE (stderr du runner, message GraphQL), pas le seul code de retour.
    """
    for ligne in (texte or "").splitlines():
        ligne = " ".join(ligne.split())
        if ligne:
            return ligne[:160]
    return ""


def _priorite_page(brut: str, noeuds: list[dict]) -> tuple[bool, str | None]:
    """Range une page dans ``noeuds`` ; dit s'il y en a une autre (curseur).

    Une reponse illisible, une erreur GraphQL ou un payload sans
    ``pullRequests`` leve ``UnexpectedError`` : une page doit etre LUE ENTIERE
    pour compter.
    """
    try:
        data = json.loads(brut)
    except json.JSONDecodeError as exc:
        raise UnexpectedError(f"page priorite : stdout illisible ({exc})") from exc
    if not isinstance(data, dict):
        raise UnexpectedError("page priorite : reponse illisible")
    if data.get("errors"):
        erreurs = data["errors"]
        premiere = erreurs[0] if isinstance(erreurs, list) and erreurs else None
        cause = (
            _priorite_motif(str(premiere.get("message") or ""))
            if isinstance(premiere, dict) else ""
        )
        raise UnexpectedError(
            "page priorite : erreur GraphQL" + (f" : {cause}" if cause else "")
        )
    donnees = data.get("data") if isinstance(data.get("data"), dict) else {}
    depot = donnees.get("repository") if isinstance(donnees.get("repository"), dict) else {}
    pulls = depot.get("pullRequests")
    if not isinstance(pulls, dict) or not isinstance(pulls.get("nodes"), list):
        raise UnexpectedError("page priorite : pullRequests absent du payload")
    noeuds.extend(node for node in pulls["nodes"] if isinstance(node, dict))
    info = pulls.get("pageInfo") if isinstance(pulls.get("pageInfo"), dict) else {}
    if not info.get("hasNextPage"):
        return False, None
    return True, (str(info.get("endCursor") or "") or None)


def _priorite_resume(priorite: dict) -> dict:
    """La priorite sous forme de payload (le bilan la nomme toujours)."""
    if priorite.get("lecture") != PRIORITE_LUE:
        return {"read": "unreadable", "reason": str(priorite.get("motif") or "")}
    resume = {
        "read": "measured",
        "approved": sorted(priorite.get("approuvees") or ()),
        "truncated": sorted(priorite.get("tronquees") or ()),
        "pages": int(priorite.get("pages") or 0),
        "read_prs": int(priorite.get("lues") or 0),
    }
    if priorite.get("ecartees"):
        # Sautees sur la seule lecture groupee, sans visite (#25510).
        resume["set_aside"] = len(priorite["ecartees"])
    return resume


def _ordonner_par_priorite(prs: list[int], approuvees: set[int]) -> list[int]:
    """Les PRs **approuvees a la tete exacte** d'abord, puis les autres.

    Ordre du coordinateur (#28009) : une PR approuvee est la seule qui puisse
    etre mergee, elle ne doit pas attendre derriere les autres quand la passe
    s'arrete sur son budget de duree. L'ordre RECUE est conserve DANS CHAQUE
    groupe (croissant, curseur de reprise compris) : un groupe trop gros pour
    une passe reprend donc apres sa derniere PR evaluee, lui aussi -- sans
    cela la passe repartirait des memes PRs approuvees et affamerait la fin du
    groupe, le defaut meme que le curseur ferme pour la file entiere.
    """
    avant = [pr for pr in prs if pr in approuvees]
    reste = [pr for pr in prs if pr not in approuvees]
    return avant + reste


def _motifs_groupes(
    noeuds: list[dict], tetes_approuvees: dict[int, str | None],
    dernieres_voix: dict[int, str] | None = None,
) -> dict[int, tuple[str, str]]:
    """PRs ecartees par la SEULE lecture groupee : ``{pr: (motif, tete)}``.

    Une PR que le coordinateur n'a jamais approuvee ne peut pas etre fusionnee
    par la passe : la visiter coutait 2 a 4 s, soit 10 min 26 s sur les
    22 min 58 s du passage du 22/12 (201 PRs sur 241).

    ``tetes_approuvees`` ne porte que les PRs dont la lecture est COMPLETE :
    le commit que la derniere voix du coordinateur approuve, ou ``None``. Une
    PR n'est ecartee que si tout le dit : lecture complete, aucun commit
    approuve, et GitHub ne la declare pas ``APPROVED`` -- une approbation que
    le filtre par auteur aurait manquee (voix App) garde donc sa visite. Un
    champ absent vaut lecture incomplete, jamais une absence d'approbation.

    ``dernieres_voix`` : l'etat de la derniere voix du coordinateur, PR par PR.
    Il distingue une PR refusee d'une PR jamais lue (`_motif_sans_approbation`).
    """
    ecartees: dict[int, tuple[str, str]] = {}
    for noeud in noeuds:
        pr = noeud.get("number")
        if pr not in tetes_approuvees or tetes_approuvees[pr] is not None:
            continue
        if "reviewDecision" not in noeud or noeud["reviewDecision"] == "APPROVED":
            continue
        if noeud.get("isDraft") is True:
            motif = "draft"
        else:
            motif = _motif_sans_approbation((dernieres_voix or {}).get(pr))
        ecartees[pr] = (motif, str(noeud.get("headRefOid") or ""))
    return ecartees


def _ordonner_avec_differees(prs: list[int], differees: set[int]) -> list[int]:
    """Les PRs dont l'evaluation a expire passent EN FIN de liste.

    L'ordre relatif des PRs non differees est conserve (#28973) : la passe
    continue a tourner dans le meme ordre, seule la PR qui a expire change
    de place. Une PR differee qui ABOUTIT sort de la memoire (le journal ne
    porte plus de timeout pour elle) : le report est donc passager.
    """
    if not differees:
        return list(prs)
    tete = [pr for pr in prs if pr not in differees]
    queue = [pr for pr in prs if pr in differees]
    return tete + queue


def _ordonner_apres_curseur(prs: list[int], curseur: int | None) -> list[int]:
    """Les PRs **au-dessus** du curseur d'abord, puis celles du dessous.

    La passe **boucle** : elle ne s'arrete plus toujours au meme endroit.
    L'ordre reste croissant par numero dans chaque groupe (c'est l'ordre de
    `list_open_prs`).
    """
    if curseur is None:
        return list(prs)
    return sorted(prs, key=lambda n: (0 if n > curseur else 1, n))


def main_red_issue_title(check: str, test: str) -> str:
    """Titre canonique de l'issue du rouge : `[main-red] <check> — <test>`."""
    return "{} {} — {}".format(
        MAIN_RED_ISSUE_TITLE_PREFIX, check, test or "test-non-identifie"
    )


def main_red_issue_body(sha: str, check: str, test: str) -> str:
    """Corps de l'issue : ce qui est rouge, ou, et ce qu'on attend."""
    return (
        "{marker}\n"
        "\n"
        "Rouge de `main` : le check `{check}` est en `failure` au commit `{sha}`.\n"
        "\n"
        "- **Test en echec** : `{test}`\n"
        "- **Commit juge** : `{sha}`\n"
        "- **Posee par** : `scripts/coordination/merge_ready.py` (sentinelle "
        "`main-red`, #24828)\n"
        "- **Effet** : la retenue globale `main-red-sentinel` est posee — "
        "aucun merge n'est possible tant que ce verdict tient.\n"
        "\n"
        "## Ce qu'une lane de reparation fait\n"
        "\n"
        "1. Reclamer cette issue : `[CLAIMED] lane <machine:workspace> -- "
        "<cause>`.\n"
        "2. Reparer la cause, pousser le correctif, le faire merger.\n"
        "3. Nommer la livraison : `See #N`, ou N est le numero de cette "
        "issue — **pas** `Closes`.\n"
        "\n"
        "**La fermeture appartient a la sentinelle, pas a la PR.** Le correctif "
        "fusionne alors que `main` n'a pas encore rejoue `Scripts Tests (CPU)` "
        "(20 a 30 min) : une fermeture par la PR rendrait l'episode sans "
        "issue ouverte pendant ce temps, et la branche « aucune issue → voie "
        "normale » enverrait alors chaque lane reparer seule. La PR porte donc "
        "`See #N`, et l'issue reste **ouverte** jusqu'au vert mesure par la "
        "sentinelle.\n"
        "\n"
        "L'issue est **fermee automatiquement** par la sentinelle des que le "
        "verdict redevient vert : aucune fermeture manuelle n'est necessaire.\n"
        "\n"
        "Refs #24828 · #26706\n"
    ).format(
        marker=MAIN_RED_ISSUE_MARKER,
        check=check,
        sha=sha,
        test=test or "test-non-identifie",
    )


def _job_id_of_check(check: dict) -> str:
    """Identifiant du job GitHub Actions qui a produit ce check-run.

    Le `details_url` d'un check-run de job porte le job : mesure sur le job
    cite par le coordinateur (131524893709), il vaut
    `https://github.com/jsboige/CoursIA/actions/runs/43316243195/job/131524893709`.
    On retombe sur l'identifiant du check-run lui-meme, qui vaut le job
    dans ce cas. Vide si rien n'est identifiable -- et alors on ne lit
    AUCUNE etape : une lecture impossible ne vaut pas un verdict.
    """
    details_url = str(check.get("details_url") or "")
    match = re.search(r"/job/(\d+)", details_url)
    if match:
        return match.group(1)
    raw = str(check.get("id") or "").strip()
    return raw if raw.isdigit() else ""


def _parse_job_steps(stdout: str) -> list[dict] | None:
    """Liste des etapes lue dans la reponse ``gh api``.

    ``None`` = lecture illisible (fail-closed) ; une liste vide = lecture
    reussie sans etape. Le retour accepte les deux formes de sortie de
    ``--jq`` : un tableau JSON (forme compacte) ou un objet par ligne.
    """
    text = (stdout or "").strip()
    if not text:
        return []
    try:
        payload = json.loads(text)
    except ValueError:
        payload = None
    if isinstance(payload, list):
        return [row for row in payload if isinstance(row, dict)]
    if isinstance(payload, dict):
        return [payload]
    steps: list[dict] = []
    for line in text.splitlines():
        line = line.strip()
        if not line:
            continue
        try:
            row = json.loads(line)
        except ValueError:
            return None
        if not isinstance(row, dict):
            return None
        steps.append(row)
    return steps or None


def _step_order(step: dict) -> int:
    """Numero d'etape (ordre d'execution) ; 0 quand il est absent."""
    try:
        return int(step.get("o") or 0)
    except (TypeError, ValueError):
        return 0


def _first_failing_step(steps: list[dict]) -> str:
    """Nom de la PREMIERE etape en echec ("" si aucune).

    Fonction PURE sur la liste des etapes : la decision se teste sans
    `jq` ni reseau. Le tri se fait sur le numero d'etape : l'API renvoie les
    etapes dans l'ordre, mais le tri le rend explicite.
    """
    failing = [row for row in steps
               if str(row.get("c") or "").lower() == "failure"]
    if not failing:
        return ""
    ordered = sorted(failing, key=_step_order)
    return str(ordered[0].get("n") or "")


def _runner_lost(steps: list[dict]) -> bool:
    """Vrai si le job a echoue SANS qu'aucune etape soit en echec.

    C'est la mesure du 2026-11-16 (run 43777127542, job 133012644184,
    runner `myia-ai-01-linux-main-1`) : le job a rendu `completed/failure`
    alors que l'etape 11 « Run tests » etait restee `in_progress` (conclusion
    nulle) et que les etapes suivantes etaient `pending` -- le runner a
    disparu au milieu d'une etape (reboot de l'hote a 00:32Z). Aucune etape
    n'etant en `failure`, la sentinelle lisait un **verdict de code** la ou
    il y avait une perte d'infrastructure.

    Fonction PURE : la liste des etapes suffit, rien n'est relu.

    - aucune etape en `failure` ET au moins une etape non `completed`
      -> runner perdu (infrastructure) ;
    - une etape en `failure` -> verdict de code, ce n'est pas un runner perdu ;
    - toutes les etapes `completed` sans etape en echec -> on ne sait pas :
      la retenue reste (fail-closed).
    """
    if not steps:
        return False
    if any(str(row.get("c") or "").lower() == "failure" for row in steps):
        return False
    return any(str(row.get("s") or "").lower() != "completed" for row in steps)


def _is_infra_step(step_name: str) -> bool:
    """Vrai si l'etape nommee est une etape d'INFRASTRUCTURE."""
    lowered = (step_name or "").lower()
    return any(marker in lowered for marker in MAIN_RED_INFRA_STEP_MARKERS)


def find_stacked_parents(body: str | None) -> list[int]:
    """Renvoie TOUS les numeros de parentes empilees declarees, dedupliques.

    Un body peut declarer plusieurs dependances **directes** de la meme PR :
    ``Depends on #A`` puis ``Blocked by #B``. Ce n'est pas une chaine
    recursive, ce sont deux parentes que la PR courante attend l'une **et**
    l'autre -- n'en lire qu'une laisse la seconde invisible, et si la
    premiere est MERGED le chemin nominal repart sans avoir examine la
    seconde (defaut mesure du 2026-10-08, review du coordinateur).

    Ne considere pas les PRs mentionnees en passant : le marqueur
    "depends on" / "blocked by" doit etre explicite. L'ordre d'apparition
    est conserve, les doublons retires -- un body qui repete la meme
    parente ne fait pas travailler le runner deux fois."""
    if not body:
        return []
    seen: dict[int, None] = {}
    for pattern in _STACKED_PATTERNS:
        for match in pattern.finditer(body):
            seen.setdefault(int(match.group(1)), None)
    return list(seen)
