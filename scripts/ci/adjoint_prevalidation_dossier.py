#!/usr/bin/env python3
"""La couche de DECISION de la VALIDATION d'un dossier d'adjoint.

Le gate ``scripts/check_adjoint_prevalidation.py`` parle au reseau (les lectures
``gh``), a l'horloge et au disque. Sa fonction ``validate_dossier`` melangeait
la LECTURE et la DECISION : elle decide si UN dossier -- pose par une lane
TIERCE -- atteste valablement l'etat VIVANT d'une PR, et elle rend la LISTE
des refus, dans l'ordre, chacun nomme.

Ce module ne parle a PERSONNE : il ne lit pas le reseau, ni l'horloge, ni le
disque, n'ecrit aucun journal et ne rend aucun code de sortie. Les
collaborateurs de l'organe -- l'empreinte des surfaces de discussion, le
nombre de reviews attestees, l'ensemble des auteurs de dossier acceptes --
lui sont INJECTES en parametre : ils ne sont ni deplaces, ni reecrits, ni
dupliques ici.

Ce qui est decide ici
---------------------
* la COHERENCE du dossier seul (schema, verdict, provenance #18933) ;
* la CONTRADICTION de la claim ``checks:`` par les conclusions vivantes ;
* le REFUS de la base non-``main``, nomme PAR CAS (#19014) ;
* le PORTAGE de lane : la lane qui porte la PR ne peut pas s'auto-attester ;
* le REFUS du dossier BLOCKED qui ne nomme aucun champ bloquant (#17887) ;
* l'EMPREINTE des surfaces de discussion, comparee au tampon du dossier ;
* la STALITE des compteurs (commentaires, reviews, fils, diff) et de la tete ;
* les REFUS de l'etat, du draft, du fil non resolu et du diff vide.

Un module propose, il ne fait pas autorite : ce module ne rend AUCUN code de
sortie et ne lit AUCUNE PR. ``validate_dossier`` reste le seul point d'entree
de la decision ; l'organe garde la lecture, les ecritures, le journal et le
code de sortie.

Le vocabulaire des verdicts a UNE source : le module de DECISION de la
classification (``adjoint_prevalidation_classify``), lui-meme pur. Il est
relu ici, jamais recopie -- le gate, la file et ce module nomment la meme
chose.
"""
from __future__ import annotations

import re
from dataclasses import dataclass
from typing import Any, Callable

import adjoint_prevalidation_classify

#: Verdict du gate : la PR est mergeable sur la tete exacte.
VERDICT_READY = adjoint_prevalidation_classify.VERDICT_READY

#: Verdict du gate : la PR n'est PAS mergeable (dossier atteste ou refus).
VERDICT_BLOCKED = adjoint_prevalidation_classify.VERDICT_BLOCKED

#: Les deux verdicts que le contrat d'un dossier admet.
CANONICAL_VERDICTS = (VERDICT_READY, VERDICT_BLOCKED)

# A dossier is an act of third-party verification. Any cluster lane may emit one
# for a pull request it does not carry. The set is explicit so that an unknown or
# malformed lane string fails closed rather than passing as "some lane".
QUALIFYING_LANES = frozenset({
    "myia-ai-01:CoursIA",
    # Worker lane on the coordinator's machine (clone `D:/CoursIA-2`, opened
    # 2026-09-30). The machine does not make it the coordinator: it attests
    # for other lanes like any worker, never for its own pull requests.
    "myia-ai-01:CoursIA-2",
    "myia-po-2023:CoursIA",
    "myia-po-2023:CoursIA-2",
    "myia-po-2024:CoursIA",
    "myia-po-2024:CoursIA-2",
    "myia-po-2025:CoursIA",
    "myia-po-2025:CoursIA-2",
    "myia-po-2026:CoursIA",
    "myia-po-2026:CoursIA-2",
    # The secretary lane. It carries no pull request of its own -- its whole
    # function is to emit dossiers for the lanes that do -- so its absence from
    # this set silenced it entirely: every dossier it filed failed closed as an
    # unknown lane. Measured 2026-09-21: `CoursIA-3` occurred in zero files
    # under scripts/ and .claude/ while its dashboard had been written a minute
    # earlier, and zero [ADJOINT PREFLIGHT] dossiers existed fleet-wide.
    "myia-po-2026:CoursIA-3",
    "myia-po-2027:CoursIA",
    "myia-po-2027:CoursIA-2",
    # myia-po-2028 replaces myia-po-2026 (hardware failure, 2026-10-09). Its
    # three lanes were onboarded on 2026-10-20 and CoursIA-3 holds the
    # secretariat by user mandate. Absent from this set, they could only attest
    # by signing as the dead machine's lanes, which breaks the one-lane-one-agent
    # premise of the claim protocol. The myia-po-2026 entries stay so that
    # dossiers already posted under them keep being read; remove them once no
    # live dossier carries them.
    "myia-po-2028:CoursIA",
    "myia-po-2028:CoursIA-2",
    "myia-po-2028:CoursIA-3",
})
# `Grain: <genre> -- lane <machine:workspace>` in the pull request body names the
# lane that carries the work. The canonical reader is `grain_tag.extract_lane`,
# the one `scripts/check_lane_claim.py` uses; the patterns below are `findall`
# variants of it, kept because the consumers need EVERY marker of a body, not
# just the first.
#
# #15864 (4th variant of the self-block class) -- a sentence period is admitted
# by the token class (hostnames need it), so `lane myia-po-2023:CoursIA-2.` used
# to be captured as the lane `myia-po-2023:CoursIA-2.` -- a lane no cluster lane
# matches. A token can no longer END on a period; periods INSIDE it survive
# (`Foo.Bar:CoursIA-2` is unchanged), so the constraint only removes prose
# punctuation. Measured on #14549, 2026-10-09: `delivering_lanes` returned
# `myia-po-2023:CoursIA-2.`, and a lane named ONLY under the punctuated form is
# absent from the set -- its own self-attesting dossier then passes the gate.
LANE_TOKEN = r"[A-Za-z0-9_.-]*[A-Za-z0-9_-]:[A-Za-z0-9_.-]*[A-Za-z0-9_-]"
# #35798 -- le motif tolere les **backticks** autour du token : le lecteur
# canonique (`grain_tag_parse.extract_lane`) les supprime par le bruit
# markdown, cette copie non -- une PR dont le tag est ``lane `m:w` ``
# devenait invisible du dossier de l'adjoint.
GRAIN_LANE_RE = re.compile(r"Grain:[^\n]*?\blane\s*:?\s+`?(" + LANE_TOKEN + r")`?")
# The gate's only consumer. Every worker lane signs SHARED_GITHUB_LOGIN, so this
# login is the one surface author the coordinator can recognise as itself.
SHARED_GITHUB_LOGIN = "jsboige"

# The branch a PR must target for a dossier to claim READY. Any other base
# means the PR is stacked on top of another PR whose own merge state the
# dossier cannot carry -- a READY here would authorize a merge into a
# branch the gate has no jurisdiction on, including a branch that has been
# squash-merged (the work is already on `main` via a different path) or
# abandoned (the work is dead and the merge would resurrect nothing).
# #19002: the measure of 2026-10-03 caught 4 such PRs in the open pool
# (table in #19002 body), two of them (#18819, #18993) with a dead base.
CANONICAL_BASE = "main"

# The four contract fields that must sit at their READY value for a dossier to
# claim the pull request is mergeable (see validate_dossier, which enforces them
# exactly when `verdict: READY`). Their COMPLEMENT on an intact dossier is the
# attested reason -- and it is what the gate used to throw away: the rule tells
# the coordinator to "dispatch from the dossier's stated reason" (#17290) while
# exit 3 published an `errors: []` that is empty BY CONSTRUCTION, the dossier
# being intact. Order is the contract's own, so two dossiers blocked for the
# same reason render identically and the dispatch is groupable.
BLOCKING_FIELDS = (
    ("checks", ("latest-wins-green",)),
    ("b0", ("clear",)),
    ("scope", ("pass",)),
    ("domain", ("pass", "not-applicable")),
)
# Conclusions that do not refute `checks: latest-wins-green`. `skipped` and
# `neutral` are not failures; anything else completed (failure, timed_out,
# cancelled, action_required, startup_failure, stale...) does (#16957).
GREEN_CONCLUSIONS = {"success", "skipped", "neutral"}
# Checks whose PRESENCE a `latest-wins-green` claim requires (#18579). Only
# present checks can contradict the claim, so a head where the pull_request
# workflows never fired (CodeQL legs only, or nothing at all) read green by
# vacuity. `PR gate` is the check the protection of `main` requires; the
# protection itself is not readable without admin rights (404 under
# myia-ai-01, #9991), hence the list lives here.
REQUIRED_CHECK_NAMES = ("PR gate",)

#: Le SHA de tete : 40 caracteres hexadecimaux bas de casse.
SHA_RE = re.compile(r"[0-9a-f]{40}")

# #18933 (invariant B de #17020) : provenance du verdict. Champs OPTIONNELS au
# parse (un dossier BLOCKED ou legacy n'en porte pas), REQUIRED quand le
# verdict est READY -- un READY doit etre le rendu de l'organe, pas une
# appreciation (incident 2026-09-20 : 5 dossiers Haiku READY par defaut sur
# #16364/#16365/#16379/#16386, dont un Solution-leak HIGH).
VERDICT_ORGAN_FIELDS = ("organ", "organ-command", "organ-rc")

#: Le nom de l'organe : un READY doit citer l'organe qui l'a derive.
ORGAN_NAME = "check_adjoint_prevalidation.py"

# Les champs entiers du dossier : leur valeur doit etre canonique (un entier
# non negatif sans zero initial) et leur compte doit etre le compte VIVANT.
INTEGER_FIELDS = {
    "pr",
    "comments-reviewed",
    "reviews-reviewed",
    "threads-reviewed",
    "threads-unresolved",
    "diff-files",
    "diff-additions",
    "diff-deletions",
}


@dataclass(frozen=True)
class Collaborators:
    """Les collaborateurs de l'organe, injectes dans la decision.

    Aucun n'est deplace ni reecrit ici : le module les APPELLE, il ne les
    possede pas. Ce sont les LECTURES que l'organe fait -- l'empreinte des
    surfaces de discussion, le compte des reviews attestees, l'ensemble des
    auteurs de dossier acceptes -- et que la decision ne fait que CONSOMMER.

    L'organe les resout AU MOMENT DE L'APPEL : un test qui remplace un
    collaborateur sur l'organe voit la decision suivre le remplacement.
    """

    #: L'empreinte des surfaces de discussion (digest vivant, #16957).
    surfaces_fingerprint: Callable[[dict[str, Any], int | None, str | None], str]
    #: L'empreinte d'avant #18637 (commentaires de bot haches en entier).
    pre18637_surfaces_fingerprint: Callable[
        [dict[str, Any], int | None, str | None], str
    ]
    #: Le nommage de la surface divergente (#16931).
    first_divergent_surface: Callable[
        [dict[str, Any], int | None, str | None], str
    ]
    #: Les reviews attestees (celles du coordinateur posterieures exclues).
    attested_reviews: Callable[[dict[str, Any], str | None], list[dict[str, Any]]]
    #: Les auteurs de dossier acceptes (``gh_identity``, partage avec
    #: ``check_closure_dossier.py``).
    accepted_dossier_authors: frozenset[str]
    #: Le prefixe des identites App de la flotte (``gh_identity``).
    app_login_prefix: str
    #: Les lanes de la flotte autorisees a signer un dossier (``gh_identity``).
    app_dossier_lanes: tuple[str, ...]


@dataclass(frozen=True)
class Dossier:
    fields: dict[str, str]
    comment_index: int
    author: str
    created_at: str = ""


def _integer(fields: dict[str, str], key: str, errors: list[str]) -> int | None:
    value = fields.get(key, "")
    if not re.fullmatch(r"0|[1-9][0-9]*", value):
        errors.append(f"{key} must be a canonical non-negative integer")
        return None
    return int(value)


def _is_skipped_run(run: dict[str, Any]) -> bool:
    """Whether the check-run is a SKIPPED job.

    A skipped job measured NOTHING about the code: it is the absence of a
    verdict, not a verdict (#25510, tranche T-C).
    """
    if str(run.get("conclusion") or "").lower() == "skipped":
        return True
    return str(run.get("status") or "").lower() == "skipped"


def latest_wins_check_runs(check_runs: list[dict[str, Any]] | None) -> dict[str, dict[str, Any]]:
    """Last COMPLETED verdict per check name: group by name, latest ``started_at``
    (``id`` as tiebreak), keep that run.

    Runs still in flight have no verdict yet and are skipped; the name falls
    back to its latest completed run, which is the last word actually said.
    Grouping by name -- not reading the rollup twin -- is what avoids painting
    a head red with the cancelled run of a superseded pair (#16957).

    THE SKIPPED FALLBACK (#25510, tranche T-C), shared with the two canonical
    folds (``scripts/pr_gate.py::dedupe_latest`` and
    ``scripts/check_run_state.py::fold_latest``): a ``skipped`` run measured
    NOTHING about the code, so it never replaces an EARLIER non-skipped run of
    the same name. ``skipped`` counts as a PASS here, so under a plain
    latest-wins fold a job skipped by a guard (a title edit, a ``paths:``
    filter) would WHITEN a red head -- and this dossier would certify
    ``latest-wins-green`` on a head the gate itself reads as red. The three
    organs must measure the same "latest".
    """
    verdicts: dict[str, tuple[tuple, dict[str, Any]]] = {}
    for index, run in enumerate(check_runs or []):
        if (run.get("status") or "").lower() != "completed":
            continue
        key = run.get("name") or ""
        # La NATURE est en tete du rang (verdict reel > `skipped`) : le repli
        # est ainsi independant de l'ordre d'arrivee, alors que l'API rend les
        # check-runs du plus recent au plus ancien.
        rank = (not _is_skipped_run(run),
                run.get("started_at") or "",
                run.get("id") or 0,
                index)
        current = verdicts.get(key)
        if current is None:
            verdicts[key] = (rank, run)
            continue
        if rank >= current[0]:
            verdicts[key] = (rank, run)
    return {name: run for name, (rank, run) in verdicts.items()}


def check_claim_contradictions(
    claim: str, check_runs: list[dict[str, Any]] | None
) -> list[str]:
    """Re-verify a dossier's ``checks:`` claim against the live latest-wins state.

    Hashing check-runs certified their state at stamp time but never that the
    claim matched it (#16957); a check concluding after the dossier expired the
    stamp instead of being checked. The claim is now compared to what the head
    actually carries: every latest-wins conclusion must be green, else the
    check is named -- with the run's ``output.title`` when present (the PR-gate
    class DWELL/FAIL lives there, as information for the reader, not in the
    predicate).
    """
    if claim != "latest-wins-green":
        return []
    contradictions = []
    verdicts = latest_wins_check_runs(check_runs)
    # A required check with no completed run on the head is a contradiction
    # too: an absent check cannot be green (#18579). `None` means the snapshot
    # carries no check-runs at all (never the case live, where
    # `_head_check_runs` always fills the list) and keeps the historic reading.
    if check_runs is not None:
        for name in REQUIRED_CHECK_NAMES:
            if name not in verdicts:
                contradictions.append(
                    "checks claim 'latest-wins-green' is contradicted by the "
                    f"absence of required check '{name}' on the head (no "
                    "completed run: the pull_request workflows may never have "
                    "fired, #18579)"
                )
    for name, run in sorted(verdicts.items()):
        conclusion = (run.get("conclusion") or "").lower()
        if conclusion in GREEN_CONCLUSIONS:
            continue
        title = ((run.get("output") or {}).get("title") or "").strip()
        detail = f"'{name}' ({conclusion}"
        if title:
            detail += f"; {title}"
        detail += ")"
        contradictions.append(
            "checks claim 'latest-wins-green' is contradicted by live check "
            + detail
        )
    return contradictions


def carrying_lane(snapshot: dict[str, Any]) -> str | None:
    """Return the lane that carries this pull request, from its `Grain:` tag.

    Returns None when the body carries no readable tag. `validate_dossier` turns
    that None into a refusal: an absent tag means the self-attestation check
    CANNOT be made, and a check that cannot be made has not passed. Without that
    refusal, a qualifying lane carrying an untagged PR files its own dossier and
    clears a control that never ran -- the exact hole the third-party rule exists
    to close. Blast radius measured 2026-09-20: 4 of 221 open PRs carry no
    readable tag, and the escape is to add the tag, not to weaken the gate.
    """
    match = GRAIN_LANE_RE.search(snapshot.get("body") or "")
    return match.group(1) if match else None


def is_out_of_fleet(snapshot: dict[str, Any]) -> bool:
    """True when the pull request is carried by no fleet lane at all.

    Both conditions, mirroring the `tag_required` exemption (#17713/#17715,
    `variation_tag_required.py`): the head branch starts with ``claude/`` AND
    the body declares « Hors flotte ». Either alone is not out of fleet -- a
    fleet lane renaming its branch or copying the marker stays inside the
    third-party rule (#17791 acceptance 3).
    """
    head_ref = snapshot.get("headRefName") or ""
    return head_ref.startswith("claude/") and "Hors flotte" in (
        snapshot.get("body") or ""
    )


def dossier_self_consistency_errors(
    fields: dict[str, str], target_number: int | None = None
) -> list[str]:
    """Controls that depend on the DOSSIER alone -- no PR snapshot, no network.

    Split out of ``validate_dossier`` (#19312) so that ``post_dossier.py`` can
    refuse an incoherent dossier BEFORE it is published. The coherence between
    ``verdict`` and ``domain`` used to be checked only by the gate, which needs
    a live PR snapshot and therefore ran only after the POST: an incoherent
    dossier reached the PR and became a surface to delete by hand.

    ``target_number`` is the only live value some of these controls need -- the
    ``organ-command`` must name ``<organ> --derive-verdict <n>``. When it is
    None the dossier is not yet bound to a target and that control is skipped
    rather than guessed; the gate always passes a number.

    Structural integrity only: "is this a dossier I can trust?" -- NOT "is this
    PR mergeable?". The verdict is read separately by evaluate(), so an honest
    BLOCKED dossier stays a valid dossier instead of being indistinguishable
    from an absent one (#16800).
    """
    errors: list[str] = []
    expected = {
        "schema": "1",
        "complete": "true",
        "body": "read",
    }
    for key, value in expected.items():
        if fields.get(key) != value:
            errors.append(f"{key} must be {value!r}")
    verdict = fields.get("verdict", "")
    if verdict not in CANONICAL_VERDICTS:
        errors.append(
            "verdict must be one of " + ", ".join(repr(v) for v in CANONICAL_VERDICTS)
        )
    if verdict != VERDICT_READY:
        return errors
    for key, value in (
        ("checks", "latest-wins-green"),
        ("b0", "clear"),
        ("scope", "pass"),
    ):
        if fields.get(key) != value:
            errors.append(f"{key} must be {value!r} when verdict is READY")
    if fields.get("domain") not in {"pass", "not-applicable"}:
        errors.append("domain must be 'pass' or 'not-applicable' when verdict is READY")
    # #18933 -- un READY doit etre le rendu d'un organe : provenance
    # obligatoire et exacte. Sans elle, le verdict est une appreciation.
    for key in VERDICT_ORGAN_FIELDS:
        if not fields.get(key, "").strip():
            errors.append(
                f"{key} is required when verdict is READY -- the verdict "
                "must be the render of the organ, not an appreciation "
                "(#18933)"
            )
    if fields.get("organ") and fields.get("organ") != ORGAN_NAME:
        errors.append(
            f"organ must be {ORGAN_NAME!r} when verdict is READY, got "
            f"{fields.get('organ')!r} (#18933)"
        )
    command = fields.get("organ-command", "")
    if target_number is not None and command and not re.search(
        rf"{re.escape(ORGAN_NAME)}\s+--derive-verdict\s+{target_number}\b",
        command,
    ):
        errors.append(
            "organ-command must invoke '"
            f"{ORGAN_NAME} --derive-verdict {target_number}' "
            f"when verdict is READY, got {command!r} (#18933)"
        )
    if fields.get("organ-rc") and fields.get("organ-rc") != "0":
        errors.append(
            "organ-rc must be '0' (the organ derived READY at emission) "
            f"when verdict is READY, got {fields.get('organ-rc')!r} (#18933)"
        )
    return errors


def base_ref_error(base: Any, liveness: Any) -> str:
    """Le refus d'une base non-`main` nomme LEQUEL des deux cas s'applique (#19014).

    Une lane qui lit « retarget the PR » sur une PR empilee cherche une mort
    de branche qui n'existe pas : la base est vivante, il faut attendre le
    merge de la PR porteuse. Les deux motifs reprennent le vocabulaire de
    ``merge_ready.base_ref_liveness`` (une seule lecture, deux lecteurs) :
    ``base-live-not-main`` dit d'attendre, ``base-gone`` dit de recibler.
    Sans mesure exploitable (``unreadable``, ou un snapshot anterieur a
    #19014 qui ne porte pas le champ), le message generique reste --
    fail-CLOSED : le gate ne nomme pas un etat qu'il n'a pas lu.
    """
    if liveness == "live":
        return (
            f"base-live-not-main:{base} -- la base est une PR ouverte : "
            f"attendre son merge, puis recibler sur {CANONICAL_BASE!r} avant "
            f"de poser un nouveau dossier"
        )
    if liveness == "gone":
        return (
            f"base-gone:{base} -- la PR porteuse est mergee ou fermee : "
            f"recibler sur {CANONICAL_BASE!r} et rebaser avant de poser un "
            f"nouveau dossier"
        )
    return (
        f"baseRefName must be {CANONICAL_BASE!r} when verdict is READY "
        f"(got {base!r}); retarget the PR before stamping a new dossier"
    )


def validate_dossier(
    dossier: Dossier,
    snapshot: dict[str, Any],
    *,
    collaborators: Collaborators,
) -> list[str]:
    """Validate a parsed dossier against one live PR snapshot."""
    c = collaborators
    f = dossier.fields
    errors: list[str] = []
    integers = {key: _integer(f, key, errors) for key in INTEGER_FIELDS}

    # Self-contained controls first (#19312), then the ones that read the live
    # snapshot. Order is preserved: the extracted function emits the same errors
    # in the same sequence as the inline block it replaces.
    errors.extend(dossier_self_consistency_errors(f, snapshot.get("number")))

    verdict = f.get("verdict", "")
    ready_claimed = verdict == VERDICT_READY
    if ready_claimed:
        # The claim is not taken on faith: it is checked against the live
        # latest-wins verdicts, naming any contradicting check (#16957).
        errors.extend(
            check_claim_contradictions(
                f.get("checks", ""), snapshot.get("checkRuns")
            )
        )
        # A READY dossier must target the default branch. A PR stacked on a
        # feature branch carries a base whose own merge state lives outside
        # this dossier's jurisdiction -- including the dead branches the
        # measure of 2026-10-03 caught (squash-merged or abandoned, see
        # #19002). The dossier cannot attest a merge into a branch it has
        # not seen, so the gate refuses READY when the base is anything
        # other than `main`. The error names the base so the lane knows
        # which branch to retarget onto (the lane, not the gate, owns the
        # retarget: a base bump is a content decision, see git-workflow.md
        # L898 collision guard).
        base = snapshot.get("baseRefName")
        if base != CANONICAL_BASE:
            errors.append(base_ref_error(base, snapshot.get("baseLiveness")))
    elif verdict == VERDICT_BLOCKED and not blocking_fields(dossier):
        # Un BLOCKED qui ne nomme aucun champ bloquant est inerte : il occupe la
        # surface de gate sans dire quoi reparer, et ai-01 ne peut ni merger ni
        # dispatcher depuis lui. Le cas type est le conflit de merge, que le
        # contrat ne sait pas porter : il ne produit pas de dossier, il se tient
        # en HOLD a la lane porteuse (#17887, controle positif #17743 @bf7a086e).
        errors.append(
            "BLOCKED names no blocking field (checks/b0/scope/domain all at their "
            "READY value): the contract cannot carry this reason -- emit no "
            "dossier, HOLD the candidate at the carrying lane and DM it (#17887)"
        )

    dossier_lane = f.get("lane", "")
    if dossier_lane not in QUALIFYING_LANES:
        errors.append(
            f"lane must be one of the qualifying cluster lanes, got {dossier_lane!r}"
        )
    elif is_out_of_fleet(snapshot):
        # #17791 -- a maintainer cloud session (`claude/*` + « Hors flotte »)
        # carries no fleet lane: CLAUDE.md ('À qui ce fichier s'adresse') exempts
        # it from the Grain tag, so the third-party rule has no carrier to
        # compare against. Every qualifying lane is third-party by construction,
        # and the self-attestation check below is unreachable for it.
        pass
    else:
        carrier = carrying_lane(snapshot)
        if carrier is None:
            errors.append(
                "carrying lane cannot be established: the body carries no readable "
                "'Grain: ... lane <machine:workspace>' tag, so third-party "
                "prevalidation cannot be verified"
            )
        elif carrier == dossier_lane:
            errors.append(
                "self-prevalidation refused: the dossier lane "
                f"{dossier_lane!r} is the lane that carries this pull request"
            )
    # #17437: the accepted-author set lives in ``gh_identity``, shared with
    # ``check_closure_dossier.py`` -- the two gates read the same dossiers'
    # authors, and two copies of the set would drift at the first lane change.
    if dossier.author not in c.accepted_dossier_authors:
        errors.append(
            f"comment author {dossier.author!r} is not an accepted dossier author "
            f"(expected {SHARED_GITHUB_LOGIN!r} or a fleet App identity "
            f"{c.app_login_prefix}<lane>[bot] with <lane> in "
            f"{', '.join(c.app_dossier_lanes)})"
        )
    if not SHA_RE.fullmatch(f.get("head", "")):
        errors.append("head must be a full lowercase 40-character SHA")
    if not re.fullmatch(r"[0-9a-f]{64}", f.get("surfaces-sha256", "")):
        errors.append("surfaces-sha256 must be a lowercase SHA-256")
    # Dual acceptance (#16957): a stamp matches the post-fix fingerprint
    # (discussion surfaces only) or the pre-#18637 one (bot comments hashed
    # whole). Both certify every discussion surface; the pre-#18637 digest
    # is strictly more fields, so accepting either weakens nothing.
    # The pre-#16957 legacy algorithm (which also embedded the check rollup,
    # and with it the last GraphQL consumer of the snapshot) is retired
    # (#17315): its two carriers (#16950, #16891) are merged, and an eventual
    # residual legacy stamp now degrades to this refusal -- fail-closed, one
    # mechanical --template re-stamp recovers it.
    live_fingerprint = c.surfaces_fingerprint(
        snapshot, dossier.comment_index, dossier.created_at
    )
    pre18637_fingerprint = c.pre18637_surfaces_fingerprint(
        snapshot, dossier.comment_index, dossier.created_at
    )
    if f.get("surfaces-sha256") not in {
        live_fingerprint, pre18637_fingerprint
    }:
        # #16931 defaut 3 (mesure 16928) : deux hachages opaques sont
        # inexploitables — la lane refabrique le dossier EN AVEUGLE. Le refus
        # nomme la surface divergente, comme check_unaddressed_nits --json
        # nomme deja ignored_overrides[].why.
        divergent = c.first_divergent_surface(
            snapshot, dossier.comment_index, dossier.created_at
        )
        errors.append(
            "discussion surfaces changed or were not fully attested: "
            f"surface divergente = {divergent}; "
            f"dossier={f.get('surfaces-sha256', '?')}, live={live_fingerprint} "
            "(legacy stamps whose checks moved need one --template re-stamp; "
            "a re-stamp is a NEW comment posted right after --template -- a "
            "PATCHed dossier never matches, the template counts it)"
        )

    comparisons = {
        "pr": snapshot["number"],
        "comments-reviewed": dossier.comment_index,
        "reviews-reviewed": len(c.attested_reviews(snapshot, dossier.created_at)),
        "threads-reviewed": len(snapshot.get("threads") or []),
        "threads-unresolved": sum(
            not thread.get("isResolved", False)
            for thread in snapshot.get("threads") or []
        ),
        "diff-files": snapshot["changedFiles"],
        "diff-additions": snapshot["additions"],
        "diff-deletions": snapshot["deletions"],
    }
    for key, live_value in comparisons.items():
        if integers.get(key) is not None and integers[key] != live_value:
            errors.append(f"{key} is stale: dossier={integers[key]}, live={live_value}")

    if f.get("head") != snapshot["headRefOid"]:
        errors.append(
            f"head is stale: dossier={f.get('head', '?')}, live={snapshot['headRefOid']}"
        )
    if snapshot.get("state") != "OPEN":
        errors.append(f"pull request state must be OPEN, live={snapshot.get('state')}")
    # A draft, or an unresolved thread, is a reason a PR is NOT mergeable -- which
    # is precisely what a BLOCKED dossier is for. Only a READY claim is refuted.
    if ready_claimed:
        if snapshot.get("isDraft"):
            errors.append("draft pull request cannot be READY")
        if integers.get("threads-unresolved") not in {None, 0}:
            errors.append("READY requires zero unresolved threads")
        # A pull request that changes zero files has nothing to squash, whatever
        # its genre, domain or author. This is not a judgement on smallness --
        # `scripts/ci/check_trivial_diff.py` owns that, and deliberately lets a
        # two-line critical fix through (#15740). It is the absence of a deliverable.
        # Measured on #16975/#16976 (2026-09-22): both carried an INTACT dossier
        # declaring `diff-files: 0` and `verdict: READY`, so the gate returned 0
        # and authorised a merge that would have closed a grain having delivered
        # nothing (G.3). Only B.0, holding an unrelated morphological reserve,
        # happened to stop it. A dossier asserting READY over an empty diff is
        # self-contradictory, which is exactly what "no dossier worth trusting"
        # means -- hence the existing rc=1 path, not a new one. A BLOCKED dossier
        # over an empty diff stays intact: it attests, correctly, non-mergeability.
        if snapshot.get("changedFiles") == 0:
            errors.append("READY requires a non-empty diff: 0 files changed")
    return errors


def blocking_fields(dossier: Dossier) -> list[str]:
    """The attested fields that are NOT at their READY value -- the reason.

    A ``BLOCKED`` dossier may legitimately have none of them: `validate_dossier`
    constrains these four only when the dossier CLAIMS ready, so an honest
    blocked dossier can declare `checks: latest-wins-green` and carry its reason
    in prose. This returns ``[]`` then -- it names the fields that block, and
    never invents one to fill the silence.
    """
    fields = dossier.fields
    return [
        key for key, ready_values in BLOCKING_FIELDS
        if fields.get(key, "") not in ready_values
    ]
