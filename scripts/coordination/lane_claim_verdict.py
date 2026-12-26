"""La COUCHE DE DECISION du verdict de `scripts/check_lane_claim.py`.

(#26364, tranche T7 -- dette technique des organes)

_`run_check` repond a une seule question : ce grain est-il libre, bloque
par une autre lane, ou occupe implicitement par une PR ouverte ? Ce module
porte la PART QUI DECIDE :

- la qualification du grain (un grain ecarte n'est ni reclame ni edite) ;
- le classifieur de `query_scope` (`PATH_SCOPED`,
  `EPIC_WIDE_NO_PATHS_DECLARED`, `SCOPED_OCCUPIED`) ;
- les bornes de peremption : quels claims sont perimes, lesquels sont
  ranimes par une livraison en cours ;
- la restriction de la jambe IMPLICIT aux PRs ouvertes ANTERIEURES au
  claim de la lane appelante ;
- la decision de plafond d'EPIC (mesurer, ou nommer pourquoi on ne mesure
  pas) ;
- l'arbitrage FINAL du verdict et le TEXTE de ses motifs ;
- la FORME du rapport JSON (les cles ET leur ordre).

L'organe garde les EFFETS : lecture du payload, appels `gh`, promenades
dans l'arbre Git, horloge, journal, impression, code de sortie. Il MESURE,
puis demande ici la decision.

Le module est PUR : ni reseau, ni disque, ni horloge, ni journal. Il
n'importe jamais l'organe -- la fleche est a sens unique. Son contrat de
purete est verifie sur son ARBRE SYNTAXTIQUE par
`scripts/tests/test_lane_claim_verdict.py`.

Aucune decision n'est dupliquee : l'organe appelle ce module et garde les
effets.
"""
from __future__ import annotations

from dataclasses import dataclass, field
from typing import Any, Callable

# --- Les motifs du verdict -------------------------------------------------
#
# Le MOTIF est le NOM de la raison du verdict. Il est stable : un lecteur
# (le tapis, un sweep de coordinateur) peut s'y accrocher sans lire le
# texte humain, qui evolves avec les messages.

#: Aucun bloquant, aucune occupation implicite mesuree.
MOTIF_CLEAR = "CLEAR"

#: Une autre lane tient un claim actif sur le grain.
MOTIF_BLOCKED = "BLOCKED"

#: Le verdict n'a pas pu etre tranche sur le scope (#12322, #12345).
MOTIF_NOT_SCOPED = "NOT_SCOPED"

#: Le grain est servable : les claims des autres lanes sont bornes.
MOTIF_SCOPED_OCCUPIED = "SCOPED_OCCUPIED"

#: Le plafond hebdomadaire des EPICs refuse la visite (#22500 point 3).
MOTIF_EPIC_CAP = "EPIC_CAP"

#: Une PR ouverte d'une autre lane touche les chemins declares (#9959).
MOTIF_OPEN_PR = "OPEN_PR"

#: Une PR ouverte d'une autre lane reference le grain, sans marqueur (#14300).
MOTIF_IMPLICIT = "IMPLICIT"

#: La jambe IMPLICIT a ete demandee et n'a pas pu tourner (#28869).
MOTIF_IMPLICIT_UNMEASURED = "IMPLICIT_UNMEASURED"

#: Le grain est ecarte par la qualification du consommateur.
MOTIF_QUALIFICATION = "QUALIFICATION"

# --- Le classifieur de scope ------------------------------------------------

#: L'appelant a declare un perimetre (vivant, ou de creation).
SCOPE_PATH_SCOPED = "PATH_SCOPED"

#: L'appelant n'a declare aucun perimetre : la disjonction est unverifiable.
SCOPE_EPIC_WIDE_NO_PATHS = "EPIC_WIDE_NO_PATHS_DECLARED"

#: Le grain est servable : tous les claims des autres lanes sont bornes.
SCOPE_SCOPED_OCCUPIED = "SCOPED_OCCUPIED"

# --- La decision de plafond d'EPIC -----------------------------------------

#: Le plafond n'a pas ete demande.
EPIC_CAP_OFF = "off"

#: Le plafond doit etre mesure (la mesure est un EFFET, dans l'organe).
EPIC_CAP_MEASURE = "measure"

#: Le verdict est deja bloque par une lane : mesurer ne rapporterait rien.
EPIC_CAP_SKIPPED_BLOCKED = "skipped_blocked"

#: La lane appelante tient deja son claim : ce n'est pas une nouvelle visite.
EPIC_CAP_SKIPPED_OWN_CLAIM = "skipped_own_claim"

#: Le motif ecrit quand le verdict est deja bloque par une lane.
EPIC_CAP_SKIP_BLOCKED_TEXT = (
    "another lane already blocks -- verdict is exit 1 without the cap")

#: Le motif ecrit quand la lane appelante tient deja son claim actif.
EPIC_CAP_SKIP_OWN_CLAIM_TEXT = (
    "calling lane already holds an active claim on this issue "
    "-- resuming an open claim is not a new umbrella visit")


#: Le flux d'une ligne de verdict : la sortie standard de l'organe.
FLUX_OUT = "out"

#: Le flux d'une ligne de verdict : la sortie d'erreur de l'organe.
FLUX_ERR = "err"


@dataclass(frozen=True)
class Verdict:
    """Le verdict rendu : un code de sortie, un motif, et son texte.

    `lines` est la liste ORDONNEE des lignes a imprimer, chacune avec son
    flux (`FLUX_OUT` ou `FLUX_ERR`). L'ordre est celui de l'organe d'avant
    l'extraction : une ligne d'information sur stderr peut preceder une
    ligne-verdict sur stdout, et un lecteur qui redirige les deux flux
    ensemble doit les voir dans cet ordre.

    Le TEXTE d'un motif fait partie de la decision (il nomme le bloquant,
    l'action a prendre, la cause) ; l'IMPRESSION est un effet.

    Le code de sortie est la MESURE de la decision, pas un effet de bord :
    `0` libre, `1` bloque, `2` scope non tranche, `3` occupation
    implicite.
    """

    exit_code: int
    motif: str
    lines: tuple[tuple[str, str], ...] = ()


@dataclass(frozen=True)
class PathCollisionFacts:
    """Une PR ouverte qui touche les chemins de l'appelant (lecture seule).

    Projection pure de la collision de l'organe : le module ne connait pas
    la classe `PathCollision`, il ne voit que ses champs.
    """

    number: int | None = None
    lane: str | None = None
    head_ref: str = ""
    files: tuple[str, ...] = ()
    title: str = ""


@dataclass(frozen=True)
class StaleOutcome:
    """Le sort d'un claim perime : perime, ou ranime par une livraison."""

    lane: str
    stale: bool
    age_hours: float | None = None
    activity_age_hours: float | None = None
    revived: dict[str, Any] | None = None


@dataclass(frozen=True)
class VerdictFacts:
    """Les FAITS du verdict, tous deja mesures par l'organe.

    Aucun de ces champs n'est une lecture : ce sont des valeurs. Le module
    les combine ; il ne va rien chercher.
    """

    issue: int | None = None
    blockers: tuple[tuple[str, str, str | None], ...] = ()
    query_scope: str = SCOPE_PATH_SCOPED
    occupied_paths: dict[str, list[str]] = field(default_factory=dict)
    scope_intersections: dict[str, tuple[list[str], bool]] = field(
        default_factory=dict)
    free_paths: tuple[str, ...] = ()
    free_truncated: bool = False
    epic_cap: dict[str, Any] = field(default_factory=dict)
    open_pr_collisions: tuple[PathCollisionFacts, ...] = ()
    wide_collisions: tuple[PathCollisionFacts, ...] = ()
    implicit_occupation: tuple[dict[str, Any], ...] = ()
    implicit_leg_requested: bool = False
    implicit_occupation_measured: bool = True
    has_own_claim: bool = False
    stale_count: int = 0
    creation_scope_globs: tuple[str, ...] = ()
    caller_empty_scope: tuple[str, ...] = ()
    unresolved_delivered: tuple[tuple[str, int | None, str | None], ...] = ()
    dead_scope_blockers: tuple[tuple[str, tuple[str, ...]], ...] = ()
    locked_blockers: tuple[tuple[str, int | None], ...] = ()
    cap_action_line: Callable[[str, list], str] | None = None


# --- La qualification du grain ----------------------------------------------


def qualification_verdict(code: str, motif: str) -> Verdict:
    """Un grain ecarte par la qualification : ni reclame, ni edite.

    La qualification est un PREALABLE a l'action : le grain ne sera ni
    reclame ni edite, donc le check echoue (exit 1) plutot que de rendre
    un CLEAR qui autoriserait a ecrire.
    """
    return Verdict(
        exit_code=1,
        motif=MOTIF_QUALIFICATION,
        lines=((FLUX_ERR,
                f"[QUALIFICATION] {code} : {motif} -- grain non qualifie : "
                f"ni reclame, ni edite (la qualification est prealable a "
                f"l'action)."),),
    )


# --- Les bornes de peremption -----------------------------------------------


def stale_candidate_lanes(
    ages: dict[str, float | None],
    stale_threshold: float | None,
) -> list[str]:
    """Les lanes dont le claim depasse la borne de peremption (#9812).

    `ages` mappe une lane a l'age de son claim en heures, `None` quand la
    date serveur est illisible. Un age INCONNU ne perime jamais : on ne
    prouve pas l'age d'un claim, on ne leve donc pas un blocage sur une
    mesure absente.

    Sans seuil (`stale_threshold is None`), rien n'est mesure : la
    detection est OFF et tous les claims bloquent.
    """
    if stale_threshold is None:
        return []
    return [ln for ln, age in ages.items()
            if age is not None and age >= stale_threshold]


def partition_stale(
    candidates: list[str],
    activity: dict[str, tuple[int, float] | None],
    unreadable: list[str],
    ages: dict[str, float | None],
) -> list[StaleOutcome]:
    """Repartit les claims perimes : perimes, ou ranimes par une livraison.

    `activity` mappe une lane a la mesure de sa livraison (`(pr, age_h)`)
    ou a `None` quand rien n'a ete mesure. `unreadable` porte les lanes
    dont la mesure a ECHOUE : leur claim garde son verdict d'avant (perime)
    -- une lecture impossible n'est pas une preuve de livraison (#22408).

    L'ORDRE des sorties est celui des candidats : l'organe y imprime les
    WARN et les INFO dans cet ordre.
    """
    sorties: list[StaleOutcome] = []
    for ln in candidates:
        age = ages.get(ln)
        if ln in unreadable:
            sorties.append(StaleOutcome(lane=ln, stale=True, age_hours=age))
            continue
        live = activity.get(ln)
        if live is None:
            sorties.append(StaleOutcome(lane=ln, stale=True, age_hours=age))
            continue
        pr_number, activity_age_h = live
        sorties.append(StaleOutcome(
            lane=ln,
            stale=False,
            age_hours=age,
            activity_age_hours=activity_age_h,
            revived={
                "lane": ln,
                "claim_age_h": round(age or 0.0, 1),
                "pr": pr_number,
                "last_activity_age_h": round(activity_age_h, 1),
            },
        ))
    return sorties


# --- La jambe IMPLICIT ------------------------------------------------------


def filter_implicit_by_scope(
    findings: list[dict[str, Any]],
    my_paths: list[str] | None,
    path_matches: Callable[[str, list[str]], bool],
) -> list[dict[str, Any]]:
    """La jambe IMPLICIT ne retient que les PRs qui touchent le scope declare.

    Sur un appel scope a des chemins concrets, une PR qui occupe le grain
    ne bloque que si ses fichiers croisent ce scope. Une PR dont la liste
    de fichiers est INCONNUE (absente ou vide) reste retenue : la mesure
    est absente, on ne fabrique pas un verdict de liberation.
    """
    if not my_paths:
        return list(findings)
    retenues: list[dict[str, Any]] = []
    for finding in findings:
        files = finding.get("files")
        if not isinstance(files, list) or not files:
            retenues.append(finding)
            continue
        if any(path_matches(path, my_paths) for path in files):
            retenues.append(finding)
    return retenues


def filter_implicit_by_claim_date(
    findings: list[dict[str, Any]],
    claim_at: str | None,
) -> tuple[list[dict[str, Any]], list[dict[str, Any]]]:
    """La jambe IMPLICIT ne retient que les PRs ANTERIEURES au claim.

    Une PR tierce dont le tag de lane est LISIBLE occupe le grain a toute
    date : elle n'est pas la livraison de l'appelante (#26751). Une PR
    SANS tag lisible peut l'etre -- elle ne compte que si elle est
    anterieure au `createdAt` serveur du claim.

    Retourne les PRs retenues ET les PRs dont la date est ILLISIBLE : ces
    dernieres sont ecartees du verdict, jamais du diagnostic (l'organe les
    nomme sur stderr).
    """
    retenues: list[dict[str, Any]] = []
    illisibles: list[dict[str, Any]] = []
    for finding in findings:
        if finding.get("lane") is not None:
            retenues.append(finding)
            continue
        pr_at = finding.get("created_at")
        if not claim_at or not pr_at:
            illisibles.append(finding)
            continue
        if pr_at < claim_at:
            retenues.append(finding)
    return retenues, illisibles


# --- Le classifieur de scope ------------------------------------------------


def classify_query_scope(
    *,
    others_count: int,
    my_scope: list[str] | None,
    serve_bounded: bool,
    bounded: dict[str, list[str]],
    caller_empty_scope: list[str],
    creation_scope_globs: list[str],
) -> tuple[str, dict[str, list[str]]]:
    """Le classifieur de `query_scope` (#12322, #12345, #25873).

    Retourne `(query_scope, occupied_paths)`.

    - `EPIC_WIDE_NO_PATHS_DECLARED` : l'appelant n'a declare aucun
      perimetre (ni `--paths`, ni clause `paths:` sur son propre claim),
      ou son perimetre est ENTIEREMENT mort. On ne peut pas prouver la
      disjonction avec un bloc, alors le verdict n'est pas tranche (exit 2).
    - `PATH_SCOPED` : l'appelant a declare un perimetre, la disjonction se
      prouve.
    - `SCOPED_OCCUPIED` : le grain est SERVABLE -- tous les claims des
      autres lanes sont bornes a des chemins. Le verdict passe alors a 0 et
      le rapport porte les chemins occupes, pour que la lane travaille HORS
      de ce perimetre (#25873). Un seul claim epic-wide dans le mix
      reverrouille toute l'issue (CR #25906) : le mix borne + epic-wide ne
      doit pas clairer.
    """
    occupied_paths: dict[str, list[str]] = {}
    if others_count and my_scope is None and serve_bounded:
        if len(bounded) == others_count:
            return SCOPE_SCOPED_OCCUPIED, dict(bounded)
        return SCOPE_EPIC_WIDE_NO_PATHS, occupied_paths
    if others_count and my_scope is None:
        return SCOPE_EPIC_WIDE_NO_PATHS, occupied_paths
    if (caller_empty_scope and my_scope
            and len(caller_empty_scope) >= len(my_scope)):
        # #12862 -- un scope entierement mort mais SYNTACTIQUEMENT VALIDE
        # est une tranche de CREATION : les chemins vises n'existent pas
        # encore. La disjonction n'est pas prouvable, mais la scope reste
        # declaree : le verdict reste `PATH_SCOPED` (et donc bloquant si
        # une lane bloque).
        if len(creation_scope_globs) == len(caller_empty_scope):
            return SCOPE_PATH_SCOPED, occupied_paths
        return SCOPE_EPIC_WIDE_NO_PATHS, occupied_paths
    return SCOPE_PATH_SCOPED, occupied_paths


def umbrella_epic_wide(is_umbrella: bool, blocker_flags: list[bool]) -> bool:
    """Le signal #12156 : un umbrella tenu en epic-wide par les autres lanes.

    `blocker_flags` porte, pour chaque bloquant, le fait qu'il tient
    l'issue ENTIERE (pas de clause `paths:`, scope entierement mort, ou
    scope declare hors du marqueur). Le drapeau n'est vrai que sur un
    umbrella ET quand tous les bloquants sont epic-wide : un umbrella vide
    n'umbrella rien.
    """
    if not is_umbrella or not blocker_flags:
        return False
    return all(blocker_flags)


# --- La decision de plafond d'EPIC ------------------------------------------


def epic_cap_branch(
    *,
    requested: bool,
    others_block: bool,
    mine_holds_claim: bool,
    is_umbrella: bool,
) -> str:
    """La decision de plafond : mesurer, ou nommer pourquoi on ne mesure pas.

    - `EPIC_CAP_OFF` : le plafond n'a pas ete demande (le mode batch ne le
      demande jamais ; un appel direct non plus).
    - `EPIC_CAP_SKIPPED_BLOCKED` : le verdict est deja bloque par une
      lane. Payer la mesure pour le dire une seconde fois serait du cout
      sans information -- mais le motif est ECRIT, pour que
      `epic_visit_cap: null` ne se lise pas comme « plafond respecte ».
    - `EPIC_CAP_SKIPPED_OWN_CLAIM` : la lane appelante tient DEJA un
      claim actif : elle repare un travail en vol, elle ne fait pas une
      NOUVELLE visite de l'umbrella (#22687). JAMAIS sur l'umbrella
      lui-meme.
    - `EPIC_CAP_MEASURE` : la mesure est due (elle est un EFFET : elle
      reste dans l'organe).
    """
    if not requested:
        return EPIC_CAP_OFF
    if others_block:
        return EPIC_CAP_SKIPPED_BLOCKED
    if mine_holds_claim and not is_umbrella:
        return EPIC_CAP_SKIPPED_OWN_CLAIM
    return EPIC_CAP_MEASURE


def epic_cap_skipped_text(branch: str) -> str | None:
    """Le motif ecrit quand le plafond n'a pas ete mesure."""
    if branch == EPIC_CAP_SKIPPED_BLOCKED:
        return EPIC_CAP_SKIP_BLOCKED_TEXT
    if branch == EPIC_CAP_SKIPPED_OWN_CLAIM:
        return EPIC_CAP_SKIP_OWN_CLAIM_TEXT
    return None


def new_epic_cap_verdict() -> dict[str, Any]:
    """Le verdict de plafond NEUTRE -- la forme que le rapport attend."""
    return {"cause": None, "epic": None, "calls": None,
            "error": None, "skipped": None}


# --- La FORME du rapport ----------------------------------------------------


def collision_facts(collisions: Any) -> tuple[PathCollisionFacts, ...]:
    """Projette les collisions de l'organe sur des faits purs (lecture seule)."""
    return tuple(
        PathCollisionFacts(
            number=getattr(collision, "number", None),
            lane=getattr(collision, "lane", None),
            head_ref=getattr(collision, "headRefName", ""),
            files=tuple(getattr(collision, "files", ()) or ()),
            title=getattr(collision, "title", ""),
        )
        for collision in collisions
    )


def serialise_collision(collision: PathCollisionFacts) -> dict[str, Any]:
    """La forme JSON d'une collision de PR ouverte."""
    return {
        "number": collision.number,
        "title": collision.title,
        "headRefName": collision.head_ref,
        "lane": collision.lane,
        "files_intersecting": list(collision.files),
    }


def _active_claim_entry(
    ln: str,
    ev: Any,
    scope_intersections: dict[str, tuple[list[str], bool]],
) -> dict[str, Any]:
    """La fiche d'un claim actif dans le rapport JSON."""
    brut = scope_intersections.get(ln, ([], False))
    if isinstance(brut, tuple):
        paths, truncated = brut[0], brut[1]
    else:
        paths, truncated = brut, False
    return {
        "claimed_at": ev.get("created_at"),
        "by": ev.get("author"),
        "marker": ev.get("marker"),
        "url": ev.get("url"),
        "paths": ev.get("paths"),
        "scope_intersection_paths": paths,
        "scope_intersection_truncated": truncated,
        "scope_intersection_size": len(paths) if paths else 0,
        "pr_ref": ev.get("pr_ref"),
        "pr_state": ev.get("pr_state"),
        "locked": ev.get("locked", False),
        "unparseable_scope": ev.get("unparseable_scope") or [],
        "lane_scope_residue": ev.get("lane_scope_residue") or [],
        "empty_scope": ev.get("empty_scope") or [],
        "scope_resolution": ev.get("scope_resolution") or [],
        "live_paths": ev.get("live_paths") or [],
        "scope_declared_off_marker": ev.get("scope_declared_off_marker") or [],
    }


def build_summary(
    *,
    issue: int | None,
    title: str | None,
    my_lane: str,
    my_active_claim: bool,
    blocking_lanes: list[str],
    occupied_paths: dict[str, list[str]],
    stale_threshold: float | None,
    stale_claims: list[str],
    revived_claims: list[dict[str, Any]],
    is_umbrella: bool,
    epic_wide_on_umbrella: bool,
    active: dict[str, Any],
    scope_intersections: dict[str, tuple[list[str], bool]],
    events: list[Any],
    unattributed_markers: int,
    malformed_markers: int,
    malformed_marker_lines: list[str],
    suspected_typo_markers: int,
    suspected_typo_marker_lines: list[str],
    composite_single_line_markers: int,
    composite_single_line_marker_lines: list[str],
    epic_cap: dict[str, Any],
    free_paths: list[str],
    free_truncated: bool,
    my_scope_is_set: bool,
    blockers_all_epic_wide: bool,
    query_scope: str,
    caller_empty_scope: list[str],
    creation_scope_globs: list[str],
    dead_scope_globs: dict[str, list[str]],
    open_pr_collisions: tuple[PathCollisionFacts, ...],
    open_pr_scope: list[str] | None,
    open_pr_wide_scope: list[str] | None,
    open_pr_wide_collisions: tuple[PathCollisionFacts, ...],
    implicit_occupation: list[dict[str, Any]],
    implicit_occupation_measured: bool,
) -> dict[str, Any]:
    """La FORME du rapport JSON -- les cles ET leur ORDRE.

    L'ordre des cles est partie du CONTRAT : le rapport est lu par le
    tapis, par un sweep de coordinateur et par la voie batch, qui
    relisent le JSON tel quel. Les valeurs DERIVEES (le verdict
    `blocked`, le `stale_detection`, le `free_paths_size`, le resume
    d'intersection) sont calculees ICI : l'organe ne fait que mesurer.
    """
    intersection_summary = ""
    if (my_scope_is_set and not epic_wide_on_umbrella
            and not blockers_all_epic_wide):
        intersection_summary = (
            f"{sum(len(intersection[0]) for intersection in scope_intersections.values())} "
            f"fichiers bloques / {len(free_paths)} libres dans le scope"
        )

    return {
        "issue": issue,
        "title": title,
        "my_lane": my_lane,
        "my_active_claim": my_active_claim,
        "blocking_lanes": list(blocking_lanes),
        "occupied_paths": occupied_paths,
        "stale_claims": (list(stale_claims)
                         if stale_threshold is not None else None),
        "revived_claims": revived_claims,
        "stale_detection": ("active" if stale_threshold is not None
                            else "disabled"),
        "is_umbrella": is_umbrella,
        "epic_wide_on_umbrella": epic_wide_on_umbrella,
        "active_claims": {
            ln: _active_claim_entry(ln, ev, scope_intersections)
            for ln, ev in sorted(active.items())
        },
        "delivered_claims": sorted({
            ev.get("pr_ref")
            for ev in events
            if ev.get("marker") == "DELIVERED" and ev.get("pr_ref")
        }),
        "delivered_claims_pr_states": {
            ev.get("pr_ref"): ev.get("pr_state")
            for ev in events
            if ev.get("marker") == "DELIVERED" and ev.get("pr_ref") is not None
        },
        "unattributed_markers": unattributed_markers,
        "malformed_markers": malformed_markers,
        "malformed_marker_lines": list(malformed_marker_lines),
        "suspected_typo_markers": suspected_typo_markers,
        "suspected_typo_marker_lines": list(suspected_typo_marker_lines),
        "composite_single_line_markers": composite_single_line_markers,
        "composite_single_line_marker_lines": list(
            composite_single_line_marker_lines),
        "blocked": bool(blocking_lanes) or bool(epic_cap.get("cause")),
        "epic_visit_cap": epic_cap.get("cause"),
        "epic_visit_cap_epic": epic_cap.get("epic"),
        "epic_visit_cap_calls": epic_cap.get("calls"),
        "epic_visit_cap_error": epic_cap.get("error"),
        "epic_visit_cap_skipped": epic_cap.get("skipped"),
        "epic_visit_cap_dispatch": epic_cap.get("dispatch"),
        "free_paths": list(free_paths),
        "free_paths_size": len(free_paths),
        "free_paths_truncated": free_truncated,
        "intersection_summary": intersection_summary,
        "query_scope": query_scope,
        "caller_empty_scope": list(caller_empty_scope),
        "creation_scope_globs": list(creation_scope_globs),
        "dead_scope_globs": dead_scope_globs,
        "open_pr_collisions": [serialise_collision(c)
                               for c in open_pr_collisions],
        "open_pr_scope": open_pr_scope,
        "open_pr_wide_scope": open_pr_wide_scope,
        "open_pr_wide_collisions": [serialise_collision(c)
                                    for c in open_pr_wide_collisions],
        "implicit_occupation": implicit_occupation,
        "implicit_occupation_measured": implicit_occupation_measured,
    }


# --- L'arbitrage FINAL du verdict -------------------------------------------


def decide_verdict(facts: VerdictFacts) -> Verdict:
    """L'arbitrage FINAL du verdict, et le texte de ses motifs.

    L'ORDRE des branches est celui de l'organe d'avant l'extraction :

    1. `SCOPED_OCCUPIED` -- le grain est servable (exit 0) ;
    2. les bloquants -- `NOT_SCOPED` (exit 2) si l'appelant n'a pas declare
       de scope, `BLOCKED` (exit 1) sinon ;
    3. le plafond d'EPIC (exit 1) -- il passe AVANT la branche
       `NOT_SCOPED` : re-scoper ne leve pas un plafond de visite ;
    4. le scope entierement mort (exit 2) ;
    5. la collision de PR ouverte (exit 2) ;
    6. l'occupation implicite (exit 3) ;
    7. la jambe IMPLICIT demandee mais non mesuree (exit 2) ;
    8. le CLEAR (exit 0).
    """
    if facts.query_scope == SCOPE_SCOPED_OCCUPIED:
        return Verdict(
            exit_code=0,
            motif=MOTIF_SCOPED_OCCUPIED,
            lines=((FLUX_OUT, _scoped_occupied_lines(facts)),),
        )

    if facts.blockers:
        if facts.query_scope == SCOPE_EPIC_WIDE_NO_PATHS:
            return Verdict(
                exit_code=2,
                motif=MOTIF_NOT_SCOPED,
                lines=((FLUX_ERR, _not_scoped_no_paths_lines(facts)),),
            )
        return Verdict(
            exit_code=1,
            motif=MOTIF_BLOCKED,
            lines=tuple((FLUX_ERR, line)
                        for line in _blocked_lines(facts)),
        )

    if facts.epic_cap.get("cause"):
        return Verdict(
            exit_code=1,
            motif=MOTIF_EPIC_CAP,
            lines=((FLUX_ERR, _epic_cap_lines(facts)),),
        )

    if facts.query_scope == SCOPE_EPIC_WIDE_NO_PATHS:
        return Verdict(
            exit_code=2,
            motif=MOTIF_NOT_SCOPED,
            lines=((FLUX_ERR, _not_scoped_dead_scope_lines(facts)),),
        )

    if facts.open_pr_collisions:
        return Verdict(
            exit_code=2,
            motif=MOTIF_OPEN_PR,
            lines=((FLUX_ERR, _open_pr_lines(facts)),),
        )

    stderr: list[tuple[str, str]] = []
    if facts.wide_collisions:
        stderr.append((FLUX_ERR, _wide_collisions_lines(facts)))

    if facts.implicit_occupation:
        return Verdict(
            exit_code=3,
            motif=MOTIF_IMPLICIT,
            lines=tuple(stderr) + tuple(
                (FLUX_OUT, line) for line in _implicit_lines(facts)),
        )

    if facts.implicit_leg_requested and not facts.implicit_occupation_measured:
        return Verdict(
            exit_code=2,
            motif=MOTIF_IMPLICIT_UNMEASURED,
            lines=tuple(stderr) + ((FLUX_ERR, _implicit_unmeasured_line(facts)),),
        )

    return Verdict(
        exit_code=0,
        motif=MOTIF_CLEAR,
        lines=(tuple(stderr)
               + tuple((FLUX_OUT, line) for line in _clear_lines(facts))
               + tuple((FLUX_ERR, line)
                       for line in _clear_stderr_lines(facts))),
    )


def _scoped_occupied_lines(facts: VerdictFacts) -> str:
    """Le verdict SCOPED_OCCUPIED : le grain est servable, voici le perimetre."""
    lines = [
        f"SCOPED_OCCUPIED: #{facts.issue} est servable -- les "
        f"claims des autres lanes sont bornes a des chemins."
    ]
    for ln in sorted(facts.occupied_paths):
        lines.append(
            f"chemins occupés par {ln} : {', '.join(facts.occupied_paths[ln])}"
            f" -- travailler hors de ce périmètre"
        )
    return "\n".join(lines)


def _not_scoped_no_paths_lines(facts: VerdictFacts) -> str:
    """Le verdict NOT_SCOPED : l'appelant n'a pas declare de perimetre."""
    who = ", ".join(f"{ln} (@{who_text})"
                    for ln, who_text, _intent in facts.blockers)
    intent_block = "\n".join(
        f"  - {ln}: " + (intent or "(no intent)")
        for ln, _who, intent in facts.blockers
    )
    return (
        f"\nNOT_SCOPED: this call did not pass `--paths` so we cannot "
        f"prove disjointness on #{facts.issue}. The blockers "
        f"below may not actually conflict with the files you intend to "
        f"edit.\n"
        f"  Blocked-by (legacy `blocking_lanes` field, taken at face value): "
        f"{who}\n"
        f"  Claimed scopes (marker-line excerpts -- #10395 Variante 2):\n"
        f"{intent_block}\n"
        f"  ACTION: re-run with `--paths <glob1> --paths <glob2> ...` "
        f"matching the files you intend to edit. If your files intersect "
        f"the blockers' scopes the call returns BLOCKED at `exit 1` "
        f"(real conflict); if they are disjoint the call returns CLEAR "
        f"at `exit 0`. Exiting with `exit 2` (distinct from real "
        f"`exit 1` conflicts) so callers can branch on the verdict "
        f"without false-alarming on a scope-typo."
    )


def _blocked_lines(facts: VerdictFacts) -> tuple[str, ...]:
    """Le verdict BLOCKED : les bloquants, leurs scopes, et les lemites du verrou."""
    who = ", ".join(f"{ln} (@{who_text})"
                    for ln, who_text, _intent in facts.blockers)
    intent_block = "\n".join(
        f"  - {ln}: " + (intent or "(no intent)")
        for ln, _who, intent in facts.blockers
    )
    intersections = ""
    if (facts.scope_intersections
            and any(p for p, _ in facts.scope_intersections.values())):
        intersections = "\n".join(
            f"  - {ln}: scope_intersection_paths = "
            f"{paths if not truncated else paths + ['...(truncated)']}"
            for ln, (paths, truncated) in facts.scope_intersections.items()
            if paths
        ) + "\n"
    scope_line = ""
    if (facts.free_paths
            or any(p for p, _ in facts.scope_intersections.values())):
        free = list(facts.free_paths)
        scope_line = (
            f"\n  Scope intersection: "
            f"{sum(len(p) for p, _ in facts.scope_intersections.values())} "
            f"fichier(s) conteste(s) sur l'ensemble du scope. "
            f"Fichiers libres du scope (hors blockers): "
            f"{free[:10]}{'...' if len(free) > 10 else ''}"
            f"{' (truncated at 25)' if facts.free_truncated else ''}\n"
        )
    lines = [
        f"\nBLOCKED: another lane holds an active claim on "
        f"#{facts.issue}: {who}.\n"
        f"Claimed scopes (marker-line excerpts -- #10395 Variante 2):\n"
        f"{intent_block}\n"
        + intersections
        + scope_line
        + f"Do not start -- pick another grain, post a scope-narrowing "
          f"`[CLAIMED] paths: ...`, or wait for release.",
    ]
    if facts.dead_scope_blockers:
        dead_lines = []
        for ln, globs in facts.dead_scope_blockers:
            dead = ", ".join(repr(g) for g in globs)
            dead_lines.append(
                f"  - lane {ln} -- declared scope matches zero tracked "
                f"files ({dead})")
        lines.append(
            f"\nDEAD-SCOPE LOCK (#12905): the blocker(s) above hold a "
            f"`paths:` scope that matches NO tracked file yet. By the "
            f"#10958 fail-safe such a claim is treated as EPIC-WIDE and "
            f"locks the whole issue #{facts.issue} for every "
            f"lane -- including yours, even when your scope is provably "
            f"disjoint (the nominal case of a lane reserving a path it "
            f"is about to create). The lock lifts when the blocking lane "
            f"re-issues its claim once the path exists, posts "
            f"`[RELEASED]`, or a coordinator writes an "
            f"`[OVERRIDE] lane <m:w>` comment (cf #10223).\n"
            + "\n".join(dead_lines))
    if facts.locked_blockers:
        locked_lines = []
        for ln, pr in facts.locked_blockers:
            locked_lines.append(f"  - lane {ln} -- PR #{pr} MERGED on main")
        lines.append(
            f"\nLOCKED (v2): the issue is resolved on main by a MERGED "
            f"PR. A plain re-claim is not a path forward -- the substance "
            f"has reached `main` and the issue is considered done. The "
            f"only mechanical escape is a coordinator `[OVERRIDE] lane "
            f"<m:w>` comment on #{facts.issue} (cf #10223); "
            f"the writer lane that delivered the merge (or any other "
            f"lane) can also close the issue R5 (`Closes #N` in the next "
            f"PR body, or `gh issue close --reason COMPLETED`).\n"
            + "\n".join(locked_lines))
    for ln, pr, why in facts.unresolved_delivered:
        reason = f" ({why})" if why else ""
        lines.append(
            f"WARN: le [DELIVERED] lane {ln} -- PR #{pr} n'a pas libere "
            f"la voie : etat de PR NON RESOLU, echec non transitoire"
            f"{reason}. Fail-CLOSED #13336 -- la lane garde son lock "
            f"jusqu'a resolution (gh/schema) ou arbitrage coordinateur.")
    return tuple(lines)


def _epic_cap_lines(facts: VerdictFacts) -> str:
    """Le verdict de plafond d'EPIC : la cause, puis le grain a servir."""
    epic_number = facts.epic_cap.get("epic")
    where = (f"#{epic_number}" if epic_number is not None
             else "un EPIC parent")
    action = ""
    if facts.cap_action_line is not None:
        action = facts.cap_action_line(
            where, facts.epic_cap.get("daughters") or [])
    return (
        f"\nBLOCKED: {facts.epic_cap['cause']}\n"
        f"  #{facts.issue} EST l'EPIC {where}, deja visite "
        f"cette semaine : une sous-issue y a ete creee, ou un marqueur "
        f"de lane y a ete pose, il y a moins de 7 jours (#22500 point 3). "
        f"Le plafond exempte les EPICs de classe `consolidation`, et "
        f"l'issue elle-meme ne compte pas comme sa propre visite.\n"
        f"{action}"
    )


def _not_scoped_dead_scope_lines(facts: VerdictFacts) -> str:
    """Le verdict NOT_SCOPED : le scope declare est entierement mort."""
    dead = ", ".join(repr(g) for g in facts.caller_empty_scope)
    return (
        f"\nNOT_SCOPED: this call's declared scope is entirely dead "
        f"on #{facts.issue}: every glob in `--paths` matches "
        f"zero tracked files ({dead}). The lock is empty -- the call "
        f"does NOT clear to `exit 0` because a broken scope is not a "
        f"permissive scope (#12345 fail-CLOSED). Re-run with valid "
        f"`--paths <glob>` matching the files you intend to edit; if "
        f"they intersect any blocker the call returns BLOCKED at "
        f"`exit 1`, otherwise CLEAR at `exit 0`. Exiting with `exit 2` "
        f"so callers can branch on the verdict without false-alarming "
        f"on a scope-typo."
    )


def _open_pr_lines(facts: VerdictFacts) -> str:
    """Le verdict de collision de PR ouverte (#9959, #16570)."""
    tagged = [c for c in facts.open_pr_collisions if c.lane is not None]
    untagged = [c for c in facts.open_pr_collisions if c.lane is None]
    lines = [
        f"\nBLOCKED: OPEN PR(s) of other lanes touch this call's "
        f"`--paths` on #{facts.issue} -- no marker was posted, "
        f"so the claim record read CLEAR.",
        "",
    ]
    for c in tagged:
        lines.append(
            f"  - #{c.number} lane={c.lane} head={c.head_ref} "
            f"files=[{', '.join(c.files)}] -- {c.title}"
        )
    for c in untagged:
        lines.append(
            f"  - #{c.number} lane=UNREADABLE head={c.head_ref} "
            f"files=[{', '.join(c.files)}] -- {c.title}\n"
            f"    (no `Grain:` lane tag in body; cannot attribute. "
            f"Treat as a potential collision: coordinate before pushing.)"
        )
    lines.append(
        "\nCoordinate with the owner(s), re-scope to paths no OPEN PR "
        "touches, or pick another grain from the GLOBAL POOL "
        "(`python scripts/coordination/tapis_rapide.py --lane "
        "<machine:workspace>`)."
    )
    return "\n".join(lines)


def _wide_collisions_lines(facts: VerdictFacts) -> str:
    """Le conflit HORS `--paths` : NOMME, pas bloquant (#29837)."""
    lines = [
        f"\nINFO: {len(facts.wide_collisions)} PR(s) ouverte(s) d'autres lanes "
        f"touchent des fichiers de VOTRE claim actif, HORS des `--paths` "
        f"de cet appel. La jambe PR-ouverte est restreinte a vos "
        f"`--paths` (intention immediate de la tranche, #29837) : ce "
        f"conflit n'est PAS un blocage, mais il est a surveiller.",
        "",
    ]
    for c in facts.wide_collisions:
        lines.append(
            f"  - #{c.number} lane={c.lane or 'UNREADABLE'} "
            f"head={c.head_ref} files=[{', '.join(c.files)}] -- {c.title}"
        )
    return "\n".join(lines)


def _implicit_lines(facts: VerdictFacts) -> tuple[str, ...]:
    """Le verdict d'occupation implicite (#14300)."""
    lines = []
    for pr in facts.implicit_occupation:
        files = pr.get("files") or []
        shown = ", ".join(files[:3]) + (
            f" (+{len(files) - 3} autres)" if len(files) > 3 else "")
        delta = ""
        if pr.get("additions") is not None:
            delta = f"{pr['additions']}+/{pr['deletions'] or 0}-, "
        lane = pr.get("lane") or "lane ILLISIBLE"
        why = ""
        if pr.get("enumerative"):
            why = (f" (corps enumeratif : {pr.get('cited_issues')} "
                   f"numeros cites, reference forte retenue)")
        lines.append(
            f"IMPLICIT: lane {lane} a une PR ouverte "
            f"(#{pr.get('number')}, {delta}sur {shown or 'fichiers inconnus'}) "
            f"sans [CLAIMED] pose.{why}"
        )
    return (
        "\n" + "\n".join(lines),
        "          Traiter comme occupee. Poser le marqueur ou "
        "deconflicter avant d'editer (#14300).",
    )


def _implicit_unmeasured_line(facts: VerdictFacts) -> str:
    """La jambe IMPLICIT a ete demandee et n'a pas pu tourner (#28869)."""
    return (
        f"\nIMPLICIT_UNMEASURED: la jambe IMPLICIT (#14300) a ete "
        f"demandee sur #{facts.issue} et n'a pas pu tourner : "
        f"l'organe ne dit rien des PRs OUVERTES d'une autre lane qui "
        f"referencent ce grain, et ne rend donc PAS CLEAR (#28869). Le "
        f"WARN ci-dessus nomme la cause (slug `GH_REPO`, `gh` "
        f"joignable) ; la corriger et relancer. `exit 2` : l'appelant "
        f"branche sur l'absence de mesure, sans la lire comme un "
        f"BLOCKED d'une autre lane."
    )


def _clear_lines(facts: VerdictFacts) -> tuple[str, ...]:
    """Le verdict CLEAR : rien ne bloque, voici ce que le check a ecarte."""
    parts = []
    if facts.has_own_claim:
        parts.append("resuming your own active claim")
    if facts.stale_count:
        parts.append(f"{facts.stale_count} stale claim(s) bypassed")
    note = f" ({'; '.join(parts)})" if parts else ""
    lines = [f"\nCLEAR: no other lane claims #{facts.issue}{note}."]
    if facts.creation_scope_globs:
        lines.append(
            f"  scope de creation : {len(facts.creation_scope_globs)} glob(s) sans "
            f"correspondance sur les fichiers trackes, aucune lane bloquante "
            f"(blocking_lanes: []). Les chemins vises n'existent pas encore -- "
            f"etat attendu pour une tranche de creation (#12862)."
        )
    return tuple(lines)


def _clear_stderr_lines(facts: VerdictFacts) -> tuple[str, ...]:
    """Les WARN qui accompagnent un CLEAR (#13336)."""
    lines = []
    for ln, pr, why in facts.unresolved_delivered:
        reason = f" ({why})" if why else ""
        lines.append(
            f"WARN: [DELIVERED] lane {ln} -- PR #{pr} non resolu{reason}: "
            f"l'etat vivant de la PR n'a pas pu etre lu, verifiez-la "
            f"avant de demarrer (#13336)."
        )
    return tuple(lines)
