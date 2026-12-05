#!/usr/bin/env python3
"""Fail-closed gate for the coordinator's adjoint prevalidation dossier.

The gate answers one narrow question: does this pull request have a complete,
exact-head, machine-readable READY dossier from a qualifying THIRD-PARTY lane?
It does not approve the pull request, replace B.0, or authorize a merge.

The binding constraint is third-party review, not the name of one lane. A
dossier written by the lane that carries the pull request is self-attestation
and is refused; a dossier written by any other qualifying lane carries the same
evidential weight as the adjoint's. Restricting emission to a single named lane
made that lane's throughput the merge throughput of the whole repository.

Canonical comment body (the marker must be the first line):

    [ADJOINT PREFLIGHT]
    schema: 1
    lane: myia-po-2025:CoursIA-2
    pr: 123
    head: 0123456789abcdef0123456789abcdef01234567
    complete: true
    body: read
    comments-reviewed: 4
    reviews-reviewed: 2
    threads-reviewed: 1
    threads-unresolved: 0
    surfaces-sha256: <printed by --fingerprint>
    diff-files: 3
    diff-additions: 42
    diff-deletions: 7
    checks: latest-wins-green
    b0: clear
    scope: pass
    domain: pass
    verdict: READY
    [/ADJOINT PREFLIGHT]

The comment count excludes the dossier comment itself. Any observable later
issue comment, review, inline-thread, PR-metadata, or head change invalidates
the dossier and requires a fresh one. Check-runs are NOT a hashed surface
(#16957): a check that concludes -- even in success -- must not expire a
dossier, because anything that triggers a workflow (a review, a comment, a
sweep) re-opens that race and the dossier writer can never win it. Instead the
gate recomputes the latest-wins check verdicts at evaluation time and refuses
the dossier when they contradict its `checks:` claim, naming the failing
check. Dossiers stamped before #16957 embedded the check state in
surfaces-sha256; their stamps remain accepted while that state is
byte-identical, and need one mechanical re-stamp (--template) once a check
moves. GitHub does not expose a stateless audit trail for an event that is
later deleted or reverted; this gate therefore certifies the current
surfaces, not erased history.

The `b0:` claim is re-verified the same way: when a dossier claims READY
with `b0: clear`, the gate runs the B.0 organ (`check_unaddressed_nits.py`)
and refuses the dossier if the organ still finds an unlifted remark, naming
each one. A green gate therefore no longer hides a red B.0. It still does not
dispense with reading the surfaces: the organ only sees its markers, and who
lifted a remark, when, and on what substance are read by hand (CLAUDE.md §B.0).

The same derivation carries a STACK door (#20251), and it closes the third
blind spot: the gate judges ONE pull request against `main` and could not see
that another OPEN pull request carries a newer version of the same commits. A
stack top came out READY, was merged first, and `main` received the version
that predated the corrections its own base branch had received hours earlier.
The door compares commit SUBJECTS (a rebase rewrites SHAs and leaves subjects
alone -- a stack top is precisely a rebased branch), skips pairs where this
head is an ancestor of the other's (a linear stack bottom merges first
correctly, so the door stays silent), and ignores re-trigger subjects. A
measurement it cannot complete removes the door and says so on stderr; it
never fabricates a refusal. `--stack-index` prints what the door reads.
Because `derive_verdict` is also reached by `refute_ready_verdict`, the door
covers the path the merge organ takes (since 2026-11-05 `merge_ready` calls
`stack_reasons` in process), not only the emitting lane's: what it prevents is a MERGE, and a
gate that only guarded emission would have let the founding incident through.

Exit codes -- dossier INTEGRITY and PR MERGEABILITY are two questions, and
conflating them is what this gate used to do (#16800):

    0  intact dossier, verdict READY
       -> the coordinator may open body, comments, reviews, threads, diff.
    3  intact dossier, verdict BLOCKED
       -> do NOT open the surfaces. Dispatch from the dossier's stated reason.
          An honest BLOCKED dossier is the point: making exit 0 depend on READY
          meant the coordinator could only ever read the pull requests that were
          already fine, never the oldest ones -- which are old precisely because
          they are blocked. It also pressured the adjoint into writing READY
          merely to be visible, which measurably produced a false `b0: clear` on
          a pull request carrying three open HIGH findings.
    1  no dossier worth trusting (absent, malformed, stale, wrong lane/author,
       broken fingerprint) -> route to the adjoint.
    2  the gate could not measure (gh/network/parse failure) -> fail closed.

Exit 3 is not a softer gate: a BLOCKED dossier must satisfy every structural
requirement, `surfaces-sha256` included. What it drops are the checks that
refute a READY *claim* (green checks, clear B.0, no unresolved thread, not a
draft) -- those are reasons a pull request is blocked, not reasons to distrust
the dossier that says so.

Cas FROZEN (rc 3 aussi) : un dossier READY portant une PR d'une campagne
gelee par un veto user (#17040) reste refuse -- ni le dossier ni B.0 ne
lisent un veto pose sur une issue. Le gate le lit au verdict via le module
partage ``frozen_campaigns`` (dispatch a la lane auteure, pas de merge).

One surface author is neutral: the coordinator itself, and only for rows it
wrote AFTER the dossier. Otherwise the act the gate authorises -- reading the
pull request, then lifting one's own reserve -- expires the dossier the gate
required, and a pull request blocked solely by a coordinator reserve could never
be merged without a full adjoint round-trip. A row from any other author, or a
coordinator row predating the dossier, still expires it.

Modes queue (#16480) -- au-dessus du contrat single-PR, sans le modifier :

    --queue <PRs...>  derive une file de consommation oldest-first, en JSON,
                      SANS etat persistant : chaque appel relit le plateau.
                      Verdicts par entree : READY (consommable maintenant) ·
                      REVIEW_READY (dossier et gardes verts, seule manque la
                      review qualifiante sur la tete exacte) · DWELL_PENDING
                      (seul rouge = plancher DWELL non ecoule, ``dwell_until``
                      porte l'echeance) · BLOCKED (cause nommee : B.0, jambe
                      rouge hors DWELL, rollup en vol, CHANGES_REQUESTED
                      recent, campagne gelee, dossier BLOCKED atteste) ·
                      STALE (mutation du fil apres le dossier, dossier trop
                      ancien, ou empreinte cassee). Les PR illisibles vont
                      dans ``unknown`` ; exit 2 uniquement si AUCUNE entree
                      n'a pu etre derivee.
    --consume <PR>    revalide UNE candidate a l'instant-T pour un merge
                      exact-head : relecture fraiche, refus de toute mutation
                      ou anciennete. Exit 0 ssi READY, sinon 1/2/3 selon la
                      cause (meme semantique que le mode single-PR).

La queue ne substitue jamais son verdict au 2ter de ``merge_ready``
(approbation coordinateur au merge) : ``review_qualifying`` est une porte
informee, l'autorite reste l'organe de merge. Le plancher DWELL se lit sur
la jambe PR gate vivante via ``merge_dwell.parse_pending_message`` (la forme
du message vit chez l'emetteur -- jamais de copie locale, #15910).
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
import re
import subprocess
import sys
import threading
import time
from concurrent.futures import Future, ThreadPoolExecutor, wait
from dataclasses import dataclass
from datetime import datetime, timezone
from typing import Any, Callable, Sequence

try:
    import gh_identity
    import check_unaddressed_nits
    import grain_tag
except ImportError:  # charge via importlib dans les tests (hors scripts/)
    # #13737 tranche 2 : gh_identity est reloge dans scripts/ci/ ; les deux
    # autres modules restent a la racine de scripts/.
    sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
    sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "ci"))
    import gh_identity  # type: ignore[no-redef]
    import check_unaddressed_nits  # type: ignore[no-redef]
    import grain_tag  # type: ignore[no-redef]

# Campagnes gelees par veto user (#17040) : definition PARTAGEE avec
# merge_ready dans scripts/coordination/frozen_campaigns.py. Ce gate ne peut
# pas importer merge_ready (merge_ready importe deja ce gate), les deux
# importent le module : un seul lecteur du veto, jamais deux qui derivent.
_COORDINATION_DIR = os.path.join(
    os.path.dirname(os.path.abspath(__file__)), "coordination"
)
if _COORDINATION_DIR not in sys.path:
    sys.path.insert(0, _COORDINATION_DIR)
from frozen_campaigns import frozen_umbrella_exclusion  # noqa: E402

REPO = "jsboige/CoursIA"
# The adjoint remains the canonical emitter: `--template` renders its lane, and
# it is the lane the coordinator nudges first. It is no longer the only one.
ADJOINT_LANE = "myia-po-2025:CoursIA-2"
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
GRAIN_LANE_RE = re.compile(r"Grain:[^\n]*?\blane\s+(" + LANE_TOKEN + r")")
SHARED_GITHUB_LOGIN = "jsboige"
# The gate's only consumer. Every worker lane signs SHARED_GITHUB_LOGIN, so this
# login is the one surface author the coordinator can recognise as itself.
COORDINATOR_LOGIN = "myia-ai-01"
# #17437: the coordinator machine's GitHub App identity, kept as a named
# literal so the tests pin the exact REST spelling (``[bot]`` suffix). It is
# NOT a coordinator voice -- see the COORDINATOR_IDENTITIES arbitration below
# (#26102, applied here by #26405).
COORDINATOR_APP_LOGIN = "coursia-lane-ai-01[bot]"
# #17437 (Q187, 2026-11-14): l'App PROPRE a la lane coordinateur. Elle
# existe desormais (App 5763709, slug ``coursia-coord-ai01``, creee le
# 2026-11-14 sur le go du user, installee sur jsboige/CoursIA seulement),
# avec sa cle dediee ``.secrets/github-apps/coursia-coord-ai01.pem`` --
# DISTINCTE de la cle de l'App de machine ci-dessus, que la lane worker
# soeur ``myia-ai-01:CoursIA-2`` lit aussi. C'est cette separation de cles
# qui la rend eligible a porter la voix du coordinateur. Elle rejoint
# ``gh_identity.ACCEPTED_DOSSIER_AUTHORS`` (litteral explicite, hors prefixe
# ``coursia-lane-``) et les voix ci-dessous.
COORDINATOR_LANE_APP_LOGIN = "coursia-coord-ai01[bot]"
# La voix du coordinateur : les logins HUMAINS, PLUS l'App propre a la lane
# coordinateur. L'App de machine ``coursia-lane-ai-01`` n'en fait TOUJOURS
# PAS partie (arbitrage ai-01 2026-11-13, porte par #26102 dans
# ``merge_ready.py`` ; ce module etait le troisieme residue, mesure par
# #26405, l'App propre le leve).
#
# L'App de machine reste exclue pour la raison d'origine : sa cle privee
# vit dans le clone du depot (``.secrets/github-apps/coursia-lane-ai-01.pem``,
# cf ``scripts/secrets/github_app_manifest.KEY_DIR``), et la machine porte
# DEUX lanes -- ``myia-ai-01:CoursIA`` (le coordinateur) et
# ``myia-ai-01:CoursIA-2`` (la lane worker soeur), qui lit le meme fichier
# et forge donc le meme jeton d'installation. La neutraliser, ce serait
# neutraliser des actes post-dossier qu'une lane NON coordinatrice peut
# ecrire : un commentaire ou une APPROVE de CoursIA-2 sous l'App vaudrait
# celle du coordinateur, et le dossier ne perimerait pas.
#
# La preuve d'identite reste TYPEE PAR LIGNE (normalisation
# ``gh_identity.normalize_author_login`` en amont de la comparaison) :
# l'App propre entre par une ligne typee ``Bot`` (repliee en forme REST
# suffixee) ; une forme nue sans type, ou l'homonyme UTILISATEUR type
# ``User``, reste nue donc hors de l'ensemble -- fail-closed.
#
# Deliberately NOT `gh_identity.ACCEPTED_DOSSIER_AUTHORS`: that set holds every
# lane's App, and neutralising a worker lane's row would delete the control
# `_is_own_later_act` exists to enforce. The App of the ai-01 machine stays an
# accepted dossier AUTHOR (signing a dossier is not a post-dossier act) -- it
# just never neutralises anything after it; only the coordinator's own App
# does, because only its key is out of the sister lane's reach.
COORDINATOR_IDENTITIES = frozenset(
    (COORDINATOR_LOGIN, SHARED_GITHUB_LOGIN, COORDINATOR_LANE_APP_LOGIN)
)

VERDICT_READY = "READY"
VERDICT_BLOCKED = "BLOCKED"
CANONICAL_VERDICTS = (VERDICT_READY, VERDICT_BLOCKED)

# The branch a PR must target for a dossier to claim READY. Any other base
# means the PR is stacked on top of another PR whose own merge state the
# dossier cannot carry -- a READY here would authorize a merge into a
# branch the gate has no jurisdiction on, including a branch that has been
# squash-merged (the work is already on `main` via a different path) or
# abandoned (the work is dead and the merge would resurrect nothing).
# #19002: the measure of 2026-10-03 caught 4 such PRs in the open pool
# (table in #19002 body), two of them (#18819, #18993) with a dead base.
CANONICAL_BASE = "main"

EXIT_READY = 0
EXIT_NO_DOSSIER = 1
EXIT_UNKNOWN = 2
EXIT_BLOCKED_WITH_SUBSTANCE = 3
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
START = "[ADJOINT PREFLIGHT]"
END = "[/ADJOINT PREFLIGHT]"
SHA_RE = re.compile(r"[0-9a-f]{40}")

REQUIRED_FIELDS = {
    "schema",
    "lane",
    "pr",
    "head",
    "complete",
    "body",
    "comments-reviewed",
    "reviews-reviewed",
    "threads-reviewed",
    "threads-unresolved",
    "surfaces-sha256",
    "diff-files",
    "diff-additions",
    "diff-deletions",
    "checks",
    "b0",
    "scope",
    "domain",
    "verdict",
}
# #18933 (invariant B de #17020) : provenance du verdict. Champs OPTIONNELS au
# parse (un dossier BLOCKED ou legacy n'en porte pas), REQUIRED quand le
# verdict est READY -- un READY doit etre le rendu de l'organe, pas une
# appreciation (incident 2026-09-20 : 5 dossiers Haiku READY par defaut sur
# #16364/#16365/#16379/#16386, dont un Solution-leak HIGH).
VERDICT_ORGAN_FIELDS = ("organ", "organ-command", "organ-rc")
ORGAN_NAME = "check_adjoint_prevalidation.py"

# #18934 (invariant C de #17020) : refutation d'un dossier precedent. Un
# dossier READY qui recouvre un dossier BLOCKED a tete constante doit citer
# l'ancien (supersedes: numero du commentaire) et nommer ce qu'il refute
# (supersedes-why). Champs OPTIONNELS au parse et hors contradiction --
# un dossier sans aine sur la meme tete n'a rien a citer.
SUPERSEDES_FIELDS = ("supersedes", "supersedes-why")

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
class Dossier:
    fields: dict[str, str]
    comment_index: int
    author: str
    created_at: str = ""


API_USAGE: dict[str, int] = {"rest": 0, "graphql": 0}

# #22938 : la queue lit plusieurs PRs en parallele, donc le compteur d'appels
# est ecrit par plusieurs threads. `d[k] += 1` n'est PAS atomique en CPython
# (lecture-modification-ecriture) : sans verrou, deux lectures simultanees
# peuvent perdre une unite -- et le compteur est une PREUVE de cout (appels
# par passe), donc il doit compter juste.
_API_USAGE_LOCK = threading.Lock()


def _count_api_call(kind: str) -> None:
    with _API_USAGE_LOCK:
        API_USAGE[kind] += 1


def _gh_invoke(args: list[str]) -> str:
    proc = subprocess.run(
        ["gh", *args], capture_output=True, text=True, encoding="utf-8"
    )
    # Compteur REST/GraphQL (#17315) : tout l'organe paie ici, la mesure aussi.
    # `api graphql` consomme le bucket partage de la flotte ; les endpoints
    # REST (`api repos/...`) payent le bucket core. Publie par ``--json``
    # (cle ``api_usage``) et sur stderr en fin d'invocation.
    #
    # #17315 (correction de classification, 06/11) : `pr view --json`,
    # `pr list --json` et `issue view --json` sont de l'API **GraphQL** -- la
    # CLI passe par GraphQL, donc par le BUCKET PARTAGE. Les compter comme du
    # REST sous-reportait la consommation du bucket que le levier 4 cherche a
    # reduire. La regle de classification est desormais unique et explicite.
    if (len(args) >= 2 and args[0] == "api" and args[1] == "graphql") or (
        args and args[0] in ("pr", "issue") and "--json" in args
    ):
        _count_api_call("graphql")
    else:
        _count_api_call("rest")
    if proc.returncode != 0:
        raise RuntimeError(proc.stderr.strip() or "gh command failed")
    return proc.stdout


def gh_json(args: list[str]) -> Any:
    return json.loads(_gh_invoke(args))


def gh_lines(args: list[str]) -> list[str]:
    """Lignes non vides d'une sortie ``gh`` brute.

    Existe pour les appels pagines a ``--jq`` scalaire (``.[].number``) :
    ``--paginate`` concatene un document par page et ``--slurp`` est refuse
    avec ``--jq``, donc la sortie n'est pas un JSON unique.
    """
    return [line for line in _gh_invoke(args).splitlines() if line.strip()]


def parse_dossier(
    body: str,
    comment_index: int,
    author: str,
    created_at: str = "",
) -> tuple[Dossier | None, list[str]]:
    """Parse one strictly delimited dossier comment without interpreting prose.

    Prose FOLLOWING the closing marker is ignored, not refused. The contract is
    the delimited block: `content` stops at `closing`, so trailing text can never
    reach a field. Refusing it discarded dossiers whose machine-readable block
    was complete and whose firsthand evidence was written below it for a human --
    measured on four pull requests in one cycle (#16928).

    Nothing is hidden by this. `check_unaddressed_nits.py` strips the dossier by
    its two delimiters, so a reserve written after the closing marker still
    reaches B.0 classification; only a reserve written INSIDE the block is
    absorbed, which is the intended semantics of #16442/#16443.
    """
    lines = body.strip().splitlines()
    if not lines or lines[0].strip() != START:
        return None, []
    errors: list[str] = []
    closing = next(
        (index for index, line in enumerate(lines[1:], 1) if line.strip() == END),
        None,
    )
    if closing is None:
        errors.append("missing closing marker")
        content = lines[1:]
    else:
        content = lines[1:closing]

    fields: dict[str, str] = {}
    for raw in content:
        if not raw.strip():
            continue
        if ":" not in raw:
            errors.append(f"malformed line: {raw.strip()}")
            continue
        key, value = (part.strip() for part in raw.split(":", 1))
        if key in fields:
            errors.append(f"duplicate field: {key}")
        fields[key] = value

    missing = sorted(REQUIRED_FIELDS - fields.keys())
    unknown = sorted(
        fields.keys()
        - REQUIRED_FIELDS
        - set(VERDICT_ORGAN_FIELDS)
        - set(SUPERSEDES_FIELDS)
    )
    if missing:
        errors.append("missing fields: " + ", ".join(missing))
    if unknown:
        errors.append("unknown fields: " + ", ".join(unknown))
    return Dossier(fields, comment_index, author, created_at), errors


def _login(row: dict[str, Any]) -> str:
    return (row.get("author") or {}).get("login", "")


# #16931 : bots marker-gardes qui RE-EDITENT leur commentaire en place
# (PATCH, pas nouveau post) derriere un marqueur HTML invisible. Le compte de
# commentaires ne bouge pas mais le corps change -> le sha256 change -> le
# gate refuse avec "discussion surfaces changed" pour une cause qui n'a rien
# change au fond de la PR. Mesure 2026-09-20 : dossier #16907 perime 26 min
# apres sa pose par une reecriture PR-PATH-COLLISION. Ces commentaires sont
# haches sur leur MARQUEUR SEUL : un humain qui edite le meme corps (le
# marqueur ne sera plus a l'offset 0) reste detecte, et la presence/absence
# du commentaire compte toujours -- seule la re-implementation interne du bot
# est neutralisee. La liste vit dans le code (jamais le dossier : il pourrait
# etre fabrique avec une allowlist elargie).
_BOT_MARKER_GUARDS: tuple[str, ...] = (
    "<!-- PR-PATH-COLLISION:",  # scripts/check_pr_path_collisions.py (START/END/RESOLVED)
    "<!-- variation-genre-signals -->",  # always-on-guards.yml / variation-light-genre.yml
    "<!-- gvar2-light-cap -->",  # always-on-guards.yml / variation-tag-guard.yml
    "<!-- trivial-diff-15740 -->",  # workflows idempotents
)

# #17039 -- Le predicat de "reserve vivante" n'est pas une liste de tokens :
# il est confie a scripts/check_unaddressed_nits.classify (meme semantique
# que B.0, encagement inclus). Reduire la detection a une seconde liste
# duplique CONCERN_MARKERS + SEVERITY_GLYPHS + BLOCK_VERDICTS tout en
# ignorant l'encagement, ce qui faisait perimer une levee ecrite dans la
# forme sure (le dos de la PR note que la duplication est une dette --
# dette reglee). Pas de second marqueur-statique ici.


def _comment_body_for_fingerprint(
    row: dict[str, Any], bot_forms_18637: bool = True
) -> str:
    """Corps a hacher : le marqueur seul pour un commentaire de bot marker-garde.

    Un corps qui COMMENCE par un marqueur connu est reduit a ce marqueur : la
    reecriture en place (seul le contenu change) ne perime plus le dossier,
    alors que l'apparition, la disparition ou une edition humaine (marqueur
    deplace) continuent de le faire.
    """
    body = row.get("body") or ""
    if not bot_forms_18637:
        # Normalisation d'avant #18637, gardee pour les dossiers deja poses.
        for marker in _BOT_MARKER_GUARDS:
            if body.startswith(marker):
                return marker
        return body
    key = _bot_advisory_key(row)
    return key if key is not None else body


# #17818 : la PREMIERE POSE d'un commentaire consultatif de bot marker-garde
# apres le dossier. #16931 avait neutralise la reecriture en place, mais une
# pose neuve comptait comme commentaire etranger : l'arrivee d'une PR voisine
# (qui declenche l'organe PR-PATH-COLLISION sur les README partages) perimait
# le dossier sans que le fond de la PR bouge. Mesure 2026-09-25 : dossiers de
# #17781 et #17797 perimes a 13:02Z par la pose consultative du bot seul.
# Ces quatre organes sont consultatifs par construction (« l'organe rend
# visible, il ne bloque pas »). Le login mesure est "github-actions[bot]"
# (suffixe [bot] reserve aux comptes d'app GitHub : un humain ne peut pas le
# porter) et l'AUTEUR compte, pas le texte seul -- un tiers qui recopie le
# marqueur perime toujours le dossier.
BOT_ADVISORY_LOGIN = "github-actions[bot]"


# #18637 : les autres commentaires consultatifs de bot. Mesure 2026-09-30
# 21:50Z : sur 22 PRs refusees « discussion changed after dossier », 19 ne
# l'etaient que par des commentaires de `github-actions[bot]` hors de la liste
# ci-dessus -- les poses et reecritures des advisories `stale-claim` et
# `factual-mislabel` (ajoutees le jour meme a toutes les PRs ouvertes), et les
# resumes cosmetiques des gardes notebook, re-edites a chaque run.
# Deux formes :
# - marocchino/sticky-pull-request-comment place son marqueur EN FIN de corps
#   (`<!-- Sticky Pull Request Comment<header> -->`), jamais a l'offset 0 ;
# - trois resumes de bot sans marqueur HTML, reconnus par leur premiere ligne.
# Les deux formes exigent l'auteur `github-actions[bot]` : un humain qui les
# recopie perime toujours le dossier. Seuls des en-tetes CONSULTATIFS sont
# listes -- leur verdict, quand il existe, vit dans un check-run que le champ
# `checks:` du dossier atteste deja.
_BOT_STICKY_ADVISORY_HEADERS: frozenset[str] = frozenset({
    "ascii-flowchart-advisory",
    "degraded-mode-advisory",
    "factual-mislabel-advisory",
    # #23394 : quatrieme detecteur de prose de la voie rapide (tableau
    # d'identifiants tronque). Meme raison que ses trois freres -- son verdict
    # vit dans un check-run, sa mise a jour de sticky ne doit pas etre lue
    # comme une surface de discussion modifiee par un tiers.
    "listing-coherence-advisory",
    "markdown-claims-output-advisory",
    # #22209 tranche 1b : `scan-md-hierarchy-drift.yml` postait un commentaire
    # NEUF a chaque push (aucun marqueur). Absorbe dans la voie rapide, il
    # pose desormais un sticky comme ses trois voisins -- sans cette entree,
    # chaque mise a jour serait lue comme une surface de discussion modifiee
    # par un tiers et perimerait le dossier de prevalidation.
    "md-hierarchy-drift-advisory",
    "organ-duplication-advisory",
    "outputs-text-fragmentation-advisory",
    "render-volume-delta-advisory",
    "stale-claim-advisory",
})
_STICKY_MARKER_RE = re.compile(
    r"<!-- Sticky Pull Request Comment(?P<header>[A-Za-z0-9_-]+) -->\s*\Z"
)
_BOT_ONLY_PREFIX_MARKERS: tuple[str, ...] = (
    "<!-- REVIEW-COVERAGE:START -->",  # scripts/coordination/review_coverage.py (advisory)
    "## Golden-Set Execution (H.7 P3)",  # notebook-execution-required.yml, resume cosmetique
    "## Notebook PR Validation: ",  # notebook-execution-required.yml, resume cosmetique
    "## Notebook outputs-required (H.4 schema): ",  # notebook-outputs-required.yml, PATCH en place
    # #15511 : le commentaire COLLANT unique des advisory (une section par
    # organe) est reecrit en place a chaque run -- comme les formes ci-dessus,
    # sa reecriture ne doit pas perimer un dossier de prevalidation. Le
    # prefixe est exige en TETE de corps (l'organe ecrit le marqueur en
    # premiere ligne), et l'AUTEUR `github-actions[bot]` est exige comme pour
    # les autres formes de #18637 : un humain qui recopie le marqueur perime
    # toujours le dossier.
    "<!-- coursia:advisory-sticky -->",
    # #15511 : le commentaire RENVOI d'un doublon fusionne (marqueur
    # principal retire, contenu porte par le canonique). Il n'est jamais
    # supprime -- il vit dans le fil, donc il compte comme une row et
    # perimerait le dossier s'il n'etait pas reconnu. Meme contrat que le
    # marqueur principal : prefixe en TETE de corps + AUTEUR
    # `github-actions[bot]` (un tiers qui recopie le marqueur perime quand
    # meme le dossier).
    "<!-- coursia:advisory-sticky:forwarded -->",
)


def _bot_advisory_key(row: dict[str, Any]) -> str | None:
    """Le marqueur qui identifie un commentaire consultatif de bot, sinon None.

    `_BOT_MARKER_GUARDS` garde son contrat historique (prefixe, tout auteur) ;
    les formes de #18637 exigent en plus l'auteur `github-actions[bot]`.
    """
    body = row.get("body") or ""
    for marker in _BOT_MARKER_GUARDS:
        if body.startswith(marker):
            return marker
    if _login(row) != BOT_ADVISORY_LOGIN:
        return None
    for marker in _BOT_ONLY_PREFIX_MARKERS:
        if body.startswith(marker):
            return marker
    match = _STICKY_MARKER_RE.search(body)
    if match and match.group("header") in _BOT_STICKY_ADVISORY_HEADERS:
        return match.group(0).strip()
    return None


def _is_bot_advisory_pose(row: dict[str, Any]) -> bool:
    """True pour la premiere pose d'un commentaire consultatif de bot marker-garde.

    Neutralise la row dans le decompte des commentaires posterieurs au
    dossier. Predicate conjonctif : auteur ET marqueur en tete de corps -- la
    disparition du commentaire, une edition humaine (marqueur deplace) ou un
    tiers recopiant le marqueur restent detectes.
    """
    if _login(row) != BOT_ADVISORY_LOGIN:
        return False
    return _bot_advisory_key(row) is not None


def _foreign_tail_rows(
    comments: list[dict[str, Any]], dossier: Dossier
) -> list[dict[str, Any]]:
    """Commentaires posterieurs au dossier qui periment reellement le fil.

    Predicat canonique partage par le gate et la queue : une row tardive
    n'est etrangere que si elle n'est ni la voix du coordinateur
    (``_is_own_later_act``) ni la pose consultative d'un bot marker-garde
    (``_is_bot_advisory_pose``). La queue comptait ces lignes en brut avant
    #16480-c2151 et reintroduisait, par un simple ``len``, exactement ce que
    #17818/#18637 avaient neutralise cote gate (mesure 11/10 : #20094 et
    #20372 STALE sur la seule pose PATH-COLLISION de ``github-actions[bot]``,
    6 PR sur 102 a 18:21Z).
    """
    return [
        row
        for row in comments[dossier.comment_index + 1:]
        if not _is_own_later_act(row, "createdAt", dossier.created_at)
        and not _is_bot_advisory_pose(row)
    ]


def _review_body_has_reserve_marker(author: str, body: str) -> bool:
    """True quand, en substance, cette review pose une reserve vivante.

    #17039 (et la revue de ai-01 sur #17693) : le predicat n'est pas une
    liste de tokens en dur. Il est delegue a ``check_unaddressed_nits.classify``
    -- la meme semantique que B.0, encagement inclus : une levee qui nomme le
    verdict qu'elle leve, encage (`backticks`, `« »`, bloc de code), reste
    neutre ; la meme phrase avec le token nu perime le dossier. C'est la
    forme prevue par ``pr-review-discipline.md`` ("repondre a une reserve --
    la forme sure", #17071) ; la centralisation ferme la boucle que la
    duplication avait rouverte cote gate (#16840 fondateur).

    Le cas mixte (une review qui leve ET pose une reserve) reste resolu
    cote EMISSION (consigne #16731 : le coordinateur ne melange jamais les
    deux sur la meme surface) : ``classify`` rend la valeur observee, pas
    une moyenne. Un verdict nu emetteur reste un verdict nu ; un narrateur
    encage reste un narrateur.
    """
    if not body:
        return False
    try:
        verdict = check_unaddressed_nits.classify(author, body)
    except Exception:
        return False  # fail-CLOSED sur dependance externe : on neutralise, on ne perime pas
    return verdict is not None


def _is_own_later_act(
    row: dict[str, Any],
    timestamp_key: str,
    neutral_after: str | None,
    *,
    row_kind: str = "comment",
) -> bool:
    """True when the coordinator itself authored this surface after the dossier.

    The dossier attests that the adjoint read every surface existing when it was
    written. A row the coordinator writes afterwards cannot be a surface the
    coordinator is unaware of -- it wrote it. Neutralising exactly those rows is
    what lets the coordinator lift its own reserve and still merge, without
    weakening the gate: a row from any other author still expires the dossier.

    Note (#16883): the coordinator account ``myia-ai-01`` and the shared worker
    sign-in ``jsboige`` both author coordinator-side actions on this gate's
    only consumer (cf. lane-claim protocol and the merged-account mandate).
    A neutralisation scoped to ``COORDINATOR_LOGIN`` alone misses every
    coordinator action posted under the shared sign-in -- the very loop
    measured on #16840. We accept either login as the coordinator's voice.

    #17039 -- ``row_kind`` precise le contrat de neutralisation :
    - "comment" : neutralise inconditionnellement (comportement historique).
    - "review" : neutralise UNIQUEMENT si la review NE pose PAS une reserve
      vivante. La detection est confiee a ``check_unaddressed_nits.classify``
      (voir commentaire de la fonction) -- un verdict Hermes nu, un glyphe
      🟡/🔴, un verdict **BLOCKED**, ou tout verdict qui resistre a
      l'encagement continuera de perimer le dossier. Une levee ecrite dans
      la forme sure (verdict encage) reste neutre.
    """
    if not neutral_after:
        return False
    author = _login(row)
    # #17437: normalisation defensive et idempotente. Les constructeurs de ce
    # gate normalisent deja les auteurs REST ; la forme canonique vit dans
    # gh_identity, et le correctif fonctionnel est l'ajout de l'App au voisinage
    # ferme du coordinateur (pas cette seconde normalisation).
    if gh_identity.normalize_author_login(row.get("author") or {}) not in COORDINATOR_IDENTITIES:
        return False
    if row_kind == "review" and _review_body_has_reserve_marker(author, row.get("body") or ""):
        return False
    stamp = row.get(timestamp_key) or ""
    return bool(stamp) and stamp > neutral_after


def _attested_reviews(
    snapshot: dict[str, Any], neutral_after: str | None
) -> list[dict[str, Any]]:
    return [
        row
        for row in snapshot.get("reviews") or []
        if not _is_own_later_act(row, "submittedAt", neutral_after, row_kind="review")
    ]


def _integer(fields: dict[str, str], key: str, errors: list[str]) -> int | None:
    value = fields.get(key, "")
    if not re.fullmatch(r"0|[1-9][0-9]*", value):
        errors.append(f"{key} must be a canonical non-negative integer")
        return None
    return int(value)


def _fingerprint_payload(
    snapshot: dict[str, Any],
    comment_limit: int | None = None,
    neutral_after: str | None = None,
    include_checks: bool = False,
    bot_forms_18637: bool = True,
) -> dict[str, Any]:
    """Payload canonique de la fingerprint — factorise pour le diagnostic.

    Partage entre ``surfaces_fingerprint`` (hachage) et
    ``_first_divergent_surface`` (nommage de la surface divergente, #16931) :
    une seule construction, jamais deux qui derivent.
    """
    comments = snapshot.get("comments") or []
    if comment_limit is not None:
        comments = comments[:comment_limit]
    reviews = _attested_reviews(snapshot, neutral_after)

    author = _login

    payload: dict[str, Any] = {
        "pr": {
            "number": snapshot.get("number"),
            "state": snapshot.get("state"),
            "title": snapshot.get("title"),
            "isDraft": snapshot.get("isDraft"),
            "baseRefName": snapshot.get("baseRefName"),
            "body": snapshot.get("body") or "",
        },
        "comments": [
            {
                "id": row.get("id"),
                "author": author(row),
                "createdAt": row.get("createdAt"),
                "body": _comment_body_for_fingerprint(row, bot_forms_18637),
            }
            for row in comments
        ],
        "reviews": [
            {
                "id": row.get("id"),
                "author": author(row),
                "submittedAt": row.get("submittedAt"),
                "state": row.get("state"),
                "commit": (row.get("commit") or {}).get("oid"),
                "body": row.get("body") or "",
            }
            for row in reviews
        ],
        "threads": snapshot.get("threads") or [],
    }
    if include_checks:
        # Diagnostic-only branch (#17315): reads the REST check-runs of the
        # head (present in every snapshot) instead of the retired GraphQL
        # rollup. Never hashed into a stamp since #16957.
        payload["checks"] = sorted(
            snapshot.get("checkRuns") or [],
            key=lambda row: json.dumps(
                row, sort_keys=True, separators=(",", ":")
            ),
        )
    return payload


def _digest(payload: dict[str, Any]) -> str:
    encoded = json.dumps(
        payload, ensure_ascii=False, sort_keys=True, separators=(",", ":")
    ).encode("utf-8")
    return hashlib.sha256(encoded).hexdigest()


def _first_divergent_surface(
    snapshot: dict[str, Any],
    comment_limit: int | None,
    neutral_after: str | None,
) -> str:
    """Nomme la premiere surface qui a diverge entre dossier et live.

    Le sha256 est opaque par construction ; le diagnostic, lui, peut lire les
    deux ensembles de surfaces : il identifie quelle section (corps de PR /
    commentaire n / review n / threads / checks) a change. Best-effort et
    deterministe : la premiere divergence dans l'ordre de construction du
    payload. Le compte de surfaces ne change pas sur une reecriture en place
    (meme cardinalite) ; si les longueurs different, la surface d'index hors
    portee est nommee.
    """
    # L'empreinte declaree du dossier n'est pas decomposable ; le diagnostic
    # compare donc le payload live A LUI-MEME section par section n'a pas de
    # sens. Ce qu'on peut faire : hacher CHAQUE section separement et
    # reporter laquelle, re-hachee depuis le dossier, divergerait — mais le
    # dossier ne porte qu'un seul sha. Le diagnostic utile et honnete est
    # structurel : cardinalites et horodatages des surfaces LIVE, pour que la
    # lane sache OU chercher sans refabriquer en aveugle.
    # Adaptation post-#16957 : le digest vivant exclut les checks (course
    # refermee par #16957) ; le diagnostic les re-inclut — il decrit le
    # paysage live, pas le digest.
    payload = _fingerprint_payload(
        snapshot, comment_limit, neutral_after, include_checks=True
    )
    comments = payload["comments"]
    reviews = payload["reviews"]
    parts = [f"comments={len(comments)}", f"reviews={len(reviews)}"]
    if comments:
        last = comments[-1]
        parts.append(
            "dernier commentaire: "
            f"{last.get('author') or '?'} {last.get('createdAt') or '?'}"
        )
    if reviews:
        last_r = reviews[-1]
        parts.append(
            "derniere review: "
            f"{last_r.get('author') or '?'} {last_r.get('submittedAt') or '?'}"
        )
    threads = payload["threads"]
    unresolved = sum(1 for t in threads if not t.get("isResolved", False))
    parts.append(f"threads={len(threads)} ({unresolved} non resolus)")
    parts.append(f"checks={len(payload['checks'])}")
    return ", ".join(parts)


def surfaces_fingerprint(
    snapshot: dict[str, Any],
    comment_limit: int | None = None,
    neutral_after: str | None = None,
) -> str:
    """Hash stable content from every DISCUSSION surface plus the PR body.

    Certifies: PR number/state/title/draft/base/body, issue comments,
    reviews (minus the coordinator's own later ones), review threads -- as
    read when the fingerprint is taken. Does NOT certify check-runs (#16957):
    a concluding check must not expire a stamp it contradicts nothing in; the
    gate re-verifies the live latest-wins conclusions against the dossier's
    ``checks:`` claim at evaluation time instead.

    ``neutral_after`` is the dossier's own timestamp. Reviews the coordinator
    submitted after it are excluded, because the coordinator authored them; see
    ``_is_own_later_act``. Rendering a template passes ``None``, so a fresh
    dossier still attests every surface that exists when it is written.
    """
    return _digest(
        _fingerprint_payload(snapshot, comment_limit, neutral_after, False)
    )


def pre18637_surfaces_fingerprint(
    snapshot: dict[str, Any],
    comment_limit: int | None = None,
    neutral_after: str | None = None,
) -> str:
    """Empreinte d'avant #18637 : les commentaires de bot hors
    ``_BOT_MARKER_GUARDS`` y sont haches sur leur corps ENTIER.

    Gardee pour que les dossiers poses avant #18637 restent verifiables tant
    que leurs surfaces n'ont pas bouge. Ce digest hache strictement plus de
    contenu que l'empreinte courante : l'accepter n'affaiblit rien. A retirer
    quand aucun dossier ouvert ne porte plus ce tampon.
    """
    return _digest(
        _fingerprint_payload(
            snapshot, comment_limit, neutral_after, False, bot_forms_18637=False
        )
    )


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


def b0_claim_contradictions(claim: str, result: dict[str, Any] | None) -> list[str]:
    """Re-verify a dossier's ``b0: clear`` claim against the live B.0 organ.

    The ``checks:`` claim has been re-verified since #16957; ``b0:`` was
    still taken on faith, and a READY dossier could attest ``b0: clear`` on a
    pull request the organ blocks. Measured on 2026-09-24: two READY dossiers
    (#16955 and #16987) declared ``b0: clear`` while ``check_unaddressed_nits.py``
    exited 1 on an unlifted Hermes reserve. Only the coordinator's separate B.0
    run caught them, and the gate's ``exit 0`` looked like a green light. Like
    the checks claim, the b0 claim is now compared with what the organ measures
    at evaluation time, and every unlifted remark is named.

    ``result`` is the dict returned by ``check_unaddressed_nits.analyse_pr``.
    A claim other than ``clear`` is not refuted here, because a BLOCKED dossier
    may say so.
    """
    if claim != "clear" or not result or not result.get("blocked"):
        return []
    blocking = list(result.get("blocking") or [])
    named = "; ".join(
        f"{row.get('kind', '?')} by {row.get('author', '?')} via {row.get('src', '?')}"
        for row in blocking[:5]
    )
    if len(blocking) > 5:
        named += f" (+{len(blocking) - 5} more)"
    return [
        "b0 claim 'clear' is contradicted by the live B.0 organ "
        f"(check_unaddressed_nits.py): {len(blocking)} unlifted remark(s)"
        + (f" -- {named}" if named else "")
    ]


def probe_b0(pr: int) -> dict[str, Any]:
    """Run the B.0 organ on ``pr``. A failure to measure is fail-closed.

    The import is lazy because the probe runs only for a dossier that claims
    READY (``refute_ready_b0``) or BLOCKED with b0 as its sole blocking field
    (``recheck_blocked_b0``, #19093): absent dossiers and other BLOCKED
    reasons never load the organ. A failure to import it is a failure to
    measure like any other -- it surfaces as ``RuntimeError``, which ``main``
    reports as UNKNOWN (exit 2), never as a traceback.
    """
    try:
        try:
            import check_unaddressed_nits
        except ImportError:  # charge via importlib dans les tests (hors scripts/)
            sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
            import check_unaddressed_nits
    except Exception as exc:  # noqa: BLE001 -- any failure means "not measured"
        raise RuntimeError(f"B.0 organ could not measure PR #{pr}: {exc}") from exc
    try:
        result = check_unaddressed_nits.analyse_pr(pr)
    except Exception as exc:  # noqa: BLE001 -- any failure means "not measured"
        raise RuntimeError(f"B.0 organ could not measure PR #{pr}: {exc}") from exc
    # #21882/#21964 : budget de passe epuise = « non mesure », jamais un resultat
    # qui laisserait `b0_claim_contradictions` lacher un dossier READY `b0: clear`
    # sans aucune mesure. Meme fail-closed que la panne d'organe ci-dessus
    # (RuntimeError -> UNKNOWN, exit 2 dans main).
    if result.get("budget_exhausted"):
        raise RuntimeError(
            f"B.0 organ budget exhausted measuring PR #{pr} (not a clean result)"
        )
    return result


def refute_ready_b0(
    pr: int,
    verdict: str,
    dossier: Dossier | None,
    probe: Any = None,
) -> tuple[str, list[str], Dossier | None]:
    """Demote a READY verdict whose ``b0: clear`` claim the organ refutes.

    The demotion is to "no dossier worth trusting" (exit 1), the same outcome
    as a contradicted ``checks:`` claim: a dossier that attests a false
    ``clear`` cannot be trusted on its other fields either. Only READY is
    probed, so the organ adds no API cost to BLOCKED or absent dossiers.
    """
    if verdict != VERDICT_READY or dossier is None:
        return verdict, [], dossier
    refuted = b0_claim_contradictions(
        dossier.fields.get("b0", ""), (probe or probe_b0)(pr)
    )
    if refuted:
        return "", refuted, None
    return verdict, [], dossier


# ---------------------------------------------------------------------------
# Porte « pile » (#20251)
#
# L'organe juge UNE PR contre `main`, a sa tete exacte. Il ne voyait pas qu'une
# AUTRE PR ouverte porte une version plus recente des memes fichiers : un sommet
# de pile pouvait donc sortir READY alors que les PRs du bas portaient des
# corrections qu'il n'avait pas.
#
# Instance fondatrice (2026-10-10) : la pile Percolation #19548 -> #19556 ->
# #19567, les trois de base `main`. #19567 avait ete rebatie AVANT les
# corrections poussees ensuite sur #19548 et #19556 (enonce en `Phi_iso(n)`,
# instrument R2 et verdict INCONCLUSIVE, re-execution C.2, reponse a un
# REQUEST_CHANGES). Le gate a rendu READY, #19567 a ete mergee en premier, et
# `main` a recu les versions anterieures aux corrections.
#
# Les commits sont apparies par SUJET, jamais par SHA : un rebase change les
# SHA sans changer ce qu'une PR apporte -- et un sommet de pile est justement
# une PR rebatie.
# ---------------------------------------------------------------------------

STACK_REF_PREFIX = "refs/remotes/prh/"
STACK_FETCH_TRIES = 6
# Sujets de re-declenchement : ils ne portent aucun contenu, et ne doivent pas,
# a eux seuls, faire passer une PR pour un sommet de pile.
STACK_NOISE_SUBJECTS = ("empty commit", "regenerer", "render-list")


@dataclass
class StackEntry:
    """Ce qu'une PR ouverte apporte par rapport a `main`."""

    number: int
    ref: str
    commits: list[str]
    # sha -> sujet. Le sujet est ce qui s'apparie entre deux versions d'une PR
    # rebatie ; le sha, lui, ne survit pas au rebase.
    subjects: dict[str, str]
    # #20641 -- SHA d'auteur (au-dela des fusions de rafraichissement de base
    # prouvees content-free). Recouvre `ref` quand la tete est elle-meme le
    # commit d'auteur, et un ancetre de `ref` quand un update-branch a
    # prepende une fusion content-free depuis `main`.
    author_ref: str = ""
    # #23100 -- noms de branches lus dans la meme enumeration que `number`
    # (aucun appel supplementaire). `head_name` = headRefName de la PR,
    # `base_name` = base.ref. Portent l'exemption « partenaire enfant » de
    # `_stack_partners` : vides (entrees construites hors enumeration, tests),
    # l'exemption est INERTE et la porte garde son comportement d'avant --
    # une mesure absente ne fabrique ni refus ni pass.
    head_name: str = ""
    base_name: str = ""
    # #23100 (seconde moitie, 2026-11-11) -- etat de fusion de la PR, mesure
    # par une passe GraphQL : "MERGEABLE", "CONFLICTING" ou "UNKNOWN".
    # Vide = mesure absente : l'exemption qui s'appuie dessus reste INERTE
    # (une mesure absente ne deroge a rien).
    mergeable: str = ""


def _git(args: list[str], check: bool = True) -> subprocess.CompletedProcess:
    proc = subprocess.run(
        ["git", *args], capture_output=True, text=True, encoding="utf-8",
        errors="replace",
    )
    if check and proc.returncode != 0:
        raise RuntimeError(f"git {' '.join(args[:3])} -> {proc.stderr.strip()[:200]}")
    return proc


#: Borne de la remontee first-parent (alignee sur ``merge_dwell._MAX_WALK``).
#: Une PR accumule rarement 50 rafraichissements de base non rebases, et
#: au-dela c'est un defaut cote PR -- la porte ne contourne pas.
_AUTHOR_REF_MAX_WALK = 50

#: Ref de la base canonique de toutes les PR de la porte pile. Le gate
#: exige ``baseRefName == CANONICAL_BASE`` pour un verdict READY (cf
#: ``baseRefName must be ...``), donc la base est toujours main.
_STACK_BASE_REF = "refs/remotes/origin/main"


def _author_ref(ref: str, base_ref: str = _STACK_BASE_REF) -> str:
    """#20641 -- SHA d'auteur de ``ref`` (au-dela des fusions content-free).

    La remontee first-parent est celle de ``last_authoritative_sha`` dans
    ``scripts/ci/merge_dwell.py`` : on saute une fusion si et seulement
    si elle est content-free (deux parents, second ancetre de la base,
    arbre du merge identique a l'auto-merge des parents). Une
    resolution de conflit (arbre different de l'auto-merge) reste du
    contenu d'auteur, et la remontee s'arrete la.

    On ne reimplemente pas ``last_authoritative_sha`` : le contrat est
    qu'on utilise la MEME condition de saut. Le predicat reste local-git
    ici -- la porte pile n'a pas besoin du GitHub API, elle dispose
    deja des refs de tete de chaque PR ouverte.

    Echec de mesure (git absent, SHA orphelin, sortie vide) : on rend
    ``ref`` inchange, jamais une exception. Une mesure impossible ne
    doit pas fabriquer de refus.
    """
    current = ref
    for _ in range(_AUTHOR_REF_MAX_WALK):
        # #22938 : parents ET arbre de tete dans UN seul appel git. Les deux
        # lectures portaient sur le MEME commit ; les fusionner retire un
        # processus git par etape de remontee, sans changer la mesure.
        # Mesure : `_author_ref` coute 0,63 s par PR (237,5 s cumules pour
        # 377 PRs), soit les deux tiers du cout de la porte pile.
        info_proc = _git(["log", "-1", "--format=%P%x09%T", current], check=False)
        if info_proc.returncode != 0:
            return current
        fields = (info_proc.stdout or "").strip().split("\t")
        if len(fields) != 2:
            return current
        parents = fields[0].split()
        if len(parents) != 2:
            return current
        first, second = parents
        # Le second parent doit etre un ancetre de la base.
        if (
            _git(
                ["merge-base", "--is-ancestor", second, base_ref], check=False
            ).returncode
            != 0
        ):
            return current
        # L'arbre du merge doit etre l'auto-merge des parents (meme
        # condition que `last_authoritative_sha`).
        current_tree = fields[1].strip()
        if not current_tree:
            return current
        # `git merge-tree --write-tree` (Git >= 2.38) ecrit l'arbre de
        # l'auto-merge ; une sortie non nulle signale des conflits, et
        # donc du contenu d'auteur.
        auto_proc = _git(
            ["merge-tree", "--write-tree", first, second], check=False
        )
        if auto_proc.returncode != 0:
            return current
        first_line = (auto_proc.stdout or "").splitlines()[:1]
        auto_tree = first_line[0].strip() if first_line else ""
        if not auto_tree or auto_tree != current_tree:
            return current
        current = first
    return current


def _own_ref_content(ref: str) -> tuple[list[str], dict[str, str]]:
    """``(commits, sha -> sujet)`` propres a ``ref`` : hors `main`, sans fusion.

    Un seul appel git par ref : les SHA et les sujets viennent du meme
    ``log``. Deux appels par PR doubleraient le cout d'une passe qui touche
    toutes les PR ouvertes.
    """
    proc = _git(
        ["log", "--no-merges", "--format=%H\t%s", ref, "--not", "origin/main"],
        check=False,
    )
    if proc.returncode != 0:
        return [], {}
    commits: list[str] = []
    subjects: dict[str, str] = {}
    for line in proc.stdout.splitlines():
        sha, _, subject = line.partition("\t")
        sha = sha.strip()
        if sha:
            commits.append(sha)
            subjects[sha] = subject.strip()
    return commits, subjects


def _fetch_pr_heads(numbers: list[int]) -> tuple[list[int], list[str]]:
    """Recupere les tetes des PR ouvertes en refs locales, plus `main`.

    Un lot dont une seule ref a disparu (branche de fork supprimee) echoue
    entierement : on retire la ref fautive et on relance, jusqu'a
    ``STACK_FETCH_TRIES``. Une ref de tete disparue n'est pas une candidate de
    pile, elle est simplement ecartee -- ce n'est pas un incident.

    `main` voyage dans le MEME lot, et c'est deliberé : ``own_commits`` se
    mesure ``--not origin/main``, donc un clone en retard ferait apparaitre
    comme « propres » des commits deja merges -- la porte inventerait des piles.
    Une passe qui rafraichit sa reference ne depend pas de la fraicheur de
    l'appelant.

    Le refspec des tetes de PR est **force** (`+`). Une tete de PR qui bouge
    (rebase, force-push) rend la ref locale non fast-forward : sans le `+`,
    git rejette le refspec, le LOT entier echoue, et la porte STACK -- celle qui
    detecte une base morte ou une pile -- se desactive pour tout le depot
    pendant que le gate rend quand meme son verdict. Mesure du 2026-10-22 :
    21 rejets `non-fast-forward` sur 272 PRs ouvertes, porte STACK inactivable
    sur tout le pool ; avec le `+`, le meme fetch rend rc=0.
    """
    remaining = list(numbers)
    for _ in range(STACK_FETCH_TRIES):
        specs = ["+main:refs/remotes/origin/main"]
        specs += [f"+pull/{p}/head:{STACK_REF_PREFIX}{p}" for p in remaining]
        # `--no-progress` et non `-q` : `-q` SUPPRIME la ligne de rejet
        # (`! [rejected] ... (non-fast-forward)`), donc un echec de lot
        # arrivait sans cause -- l'incident disait `rc=1` et rien d'autre.
        # La cause nommee vaut mieux qu'un code nu (#20251).
        proc = _git(["fetch", "--no-progress", "origin", *specs], check=False)
        if proc.returncode == 0:
            return remaining, []
        gone = set(re.findall(r"remote ref pull/(\d+)/head", proc.stderr or ""))
        if not gone:
            detail = (proc.stderr or "").strip()[:200] or f"rc={proc.returncode}"
            return [], [f"recuperation des tetes de PR impossible : {detail}"]
        remaining = [p for p in remaining if str(p) not in gone]
    return [], [
        "recuperation des tetes de PR : tentatives epuisees "
        "(des refs disparaissent a chaque passe)"
    ]


#: Les identifiants de noeud GitHub sont alphanumeriques : le filtre
#: ecarte tout ce qui ne l'est pas, avant d'atre inline dans la requete.
_NODE_ID_OK = re.compile(r"^[A-Za-z0-9_-]+$")


def _fetch_pr_merge_states(node_ids: list[str]) -> dict[int, str]:
    """Etat de fusion des PRs ouvertes, par numero (une passe GraphQL).

    L'enumeration REST ne le rend PAS : mesure du 2026-11-11 sur 100 PRs
    ouvertes, `mergeable_state` y est `null` sur les 100 -- le champ n'est
    pas peuple dans les reponses de liste. GraphQL rend `mergeable`
    ("MERGEABLE" / "CONFLICTING" / "UNKNOWN") : mesure sur 60 PRs, 59
    valeurs exploitables et une seule `UNKNOWN`.

    Les PRs sont demandees par `node_id` (lu dans la meme enumeration REST,
    sans cout supplementaire) : la requete porte donc sur EXACTEMENT les
    PRs de la passe, sans dependre d'un tri qui pourrait bouger entre deux
    pages.

    Une **relance** est prevue : GitHub calcule `mergeable` en fond, et la
    premiere requete sur une PR fraichement mise a jour rend `UNKNOWN`.
    Mesure du 2026-11-11 : une premiere passe sur cinq PRs a rendu
    `UNKNOWN` sur les cinq, la requete suivante -- immediate -- a rendu les
    cinq etats reels. La relance ne porte que sur les PRs non resolues.

    Une passe qui echoue rend les etats deja mesures et s'arrete : les PRs
    non mesurees gardent l'exemption INERTE et la porte garde son
    comportement d'avant -- une mesure absente ne fabrique ni derogation
    ni refus.
    """
    states: dict[int, str] = {}
    pending = [i for i in node_ids if i]
    for _ in range(2):
        if not pending:
            break
        resolved: set[str] = set()
        for start in range(0, len(pending), 100):
            chunk = pending[start:start + 100]
            # Les identifiants de noeud sont inlines dans la requete : `gh
            # api graphql -F ids=<json>` envoie la valeur comme une CHAINE
            # (mesure : `Could not resolve to a node with the global id of
            # '["PR_..."]'`), donc la variable `[ID!]!` ne recevait jamais
            # une liste. Un JSON de liste est une liste GraphQL valide, et
            # les identifiants sont filtres : seuls `[A-Za-z0-9_-]` passent.
            safe = [i for i in chunk if _NODE_ID_OK.match(i)]
            if not safe:
                continue
            query = (
                "query{nodes(ids:" + json.dumps(safe) + "){"
                "... on PullRequest{id number mergeable}}}"
            )
            try:
                data = gh_json(["api", "graphql", "-f", f"query={query}"])
            except Exception:  # noqa: BLE001 -- mesure indisponible, pas un crash
                # Les etats deja mesures restent valides ; les PRs non mesurees
                # gardent l'exemption INERTE (rien n'est derogue sans mesure).
                return states
            for node in (data.get("data") or {}).get("nodes") or []:
                if not node:
                    continue
                number = node.get("number")
                state = node.get("mergeable")
                if number is None or not state or state == "UNKNOWN":
                    continue
                states[int(number)] = str(state)
                if node.get("id"):
                    resolved.add(str(node["id"]))
        pending = [i for i in pending if i not in resolved]
    return states


def _prune_stack_refs(keep: list[int]) -> None:
    """Retire les refs de tetes qui ne correspondent plus a une PR ouverte.

    La passe ECRIT dans le clone de l'appelant (une ref par PR ouverte) : sans
    elagage, elle y laisserait une ref par PR jamais nettoyee, pour toujours.
    Une ref hors de l'ensemble courant n'est pas une mesure -- c'est un residu
    d'une passe precedente, et elle se supprime. Le cout est nul quand rien n'a
    ferme depuis la derniere passe.
    """
    proc = _git(["for-each-ref", "--format=%(refname)", STACK_REF_PREFIX])
    if proc.returncode != 0:
        return
    keep_refs = {f"{STACK_REF_PREFIX}{n}" for n in keep}
    for ref in proc.stdout.split():
        if ref and ref not in keep_refs:
            _git(["update-ref", "-d", ref], check=False)


#: Cause nommee rendue quand l'historique de la base est tronque dans le
#: clone de l'appelant (#23089). Le texte est celui de l'issue : il nomme le
#: symptome ET le geste qui le leve.
STACK_UNAVAILABLE_SHALLOW = (
    "stack check unavailable: shallow clone — git fetch --unshallow "
    "(racines mortes : python scripts/ci/merge_dwell.py --prune-shallow)"
)


def _base_history_truncated() -> bool:
    """L'historique de la base est-il tronque dans le clone de l'appelant ?

    La question est posee a `merge_dwell` (c'est la qu'un `fetch --depth=1`
    pouvait creer une borne) : meme predicat, meme source de verite. Lecture
    indisponible -> `False` : on ne refuse pas la mesure sur un doute.
    """
    try:
        from ci.merge_dwell import base_history_truncated
    except Exception:  # noqa: BLE001 - lecteur optionnel, fail-open
        return False
    try:
        return bool(base_history_truncated())
    except Exception:  # noqa: BLE001 - idem
        return False


def build_stack_index() -> tuple[dict[int, StackEntry] | None, list[str]]:
    """Une passe : ce que chaque PR ouverte apporte par rapport a `main`.

    Renvoie ``(None, incidents)`` quand la mesure n'est pas possible. Un
    incident ne fabrique JAMAIS un refus : il prive seulement l'organe d'une
    porte (cf la porte B.0, dont l'echec de mesure est fail-closed a l'inverse,
    parce qu'elle infirme une affirmation -- ici on ne peut que constater).
    """
    # #23089 : la porte pile compare `main..tete`. Sur un clone dont
    # l'historique de `main` est REELLEMENT tronque, la comparaison est
    # fausse : des commits deja merges apparaissent comme « propres », et la
    # porte invente des piles (mesure ai-01 du 2026-10-28 : #22244 et #22252
    # rendues BLOCKED sur des squash deja merges, `47b09bc383f` pour
    # #22011). La passe refuse donc de mesurer et rend une cause NOMINEE --
    # jamais un faux « stack top ».
    #
    # Le predicat est celui de `merge_dwell` (c'est la qu'un `fetch --depth=1`
    # pouvait creer une borne) : meme question, meme source. Une lecture
    # indisponible ne bloque pas la mesure -- elle la laisse au comportement
    # d'avant (fail-open de la porte, jamais un refus fabrique).
    #
    # #23110 (reserve ai-01 du 2026-10-28) : la passe LIT, elle n'ECRIT pas.
    # Elle appelait `merge_dwell.prune_dead_shallow_roots()` ici, donc une
    # garde reecrivait `.git/shallow` du clone de l'appelant a chaque passe --
    # un fichier que seul le transport (clone/fetch) a le droit d'ecrire. Le
    # nettoyage des racines mortes est devenu la commande explicite
    # `merge_dwell.py --prune-shallow` ; le message d'incident la nomme.
    if _base_history_truncated():
        return None, [STACK_UNAVAILABLE_SHALLOW]

    try:
        lines = list(gh_lines([
            "api", "--paginate", f"repos/{REPO}/pulls?state=open&per_page=100",
            "--jq", ".[] | [.number, .head.ref, .base.ref, .node_id]",
        ]))
    except Exception as exc:  # noqa: BLE001 -- mesure impossible, pas un crash
        return None, [f"enumeration des PR ouvertes impossible : {exc}"]
    # #23100 -- l'enumeration rend AUSSI headRefName et base.ref, dans le meme
    # appel (aucun cout supplementaire) : c'est ce qui permet a `_stack_partners`
    # de reconnaitre le partenaire ENFANT de la cible (sa base est la tete de la
    # cible) et de ne pas bloquer le bas d'une vraie pile. Une ligne COURTE
    # (champ absent, `[3]`) degrade en noms vides et l'exemption reste inerte.
    # #23100 (reserve NanoClaw 2026-11-05) -- une ligne MALFORMEE (non-JSON :
    # warning gh interleave, troncature) ne peut garder ni son numero ni ses
    # noms, tout est dans le JSON : l'entree sort de la passe -- ni porte ni
    # exemption pour cette PR seule. Le `json.loads` vivait avant sous le seul
    # try ci-dessus : une ligne bruitee eteignait la porte STACK pour TOUTES
    # les PRs du cycle. La degradation est desormais PAR LIGNE, et l'incident
    # se DIT sans fabriquer de refus (fail-open, convention du docstring).
    numbers: list[int] = []
    names: dict[int, tuple[str, str]] = {}
    node_ids: dict[int, str] = {}
    malformed: list[str] = []
    for line in lines:
        try:
            row = json.loads(line)
            p = int(row[0])
        except Exception as exc:  # noqa: BLE001 -- ligne isolee, pas la passe
            malformed.append(f"ligne d'enumeration ignoree ({exc}) : {line[:60]!r}")
            continue
        numbers.append(p)
        names[p] = (row[1] if len(row) > 1 else "", row[2] if len(row) > 2 else "")
        # #23100 (seconde moitie) -- le node_id rend l'etat de fusion
        # mesurable sans cout supplementaire (meme enumeration).
        node_ids[p] = row[3] if len(row) > 3 else ""
    fetched, incidents = _fetch_pr_heads(numbers)
    if incidents:
        return None, malformed + incidents
    # #23100 (seconde moitie) -- etat de fusion par numero. La passe est
    # OPTIONNELLE : son echec rend un dictionnaire vide, l'exemption reste
    # inerte et la porte garde son comportement d'avant.
    merge_states = _fetch_pr_merge_states(
        [node_ids[p] for p in fetched if node_ids.get(p)]
    )
    index: dict[int, StackEntry] = {}

    def _entry(p: int) -> tuple[int, StackEntry]:
        ref = f"{STACK_REF_PREFIX}{p}"
        commits, subjects = _own_ref_content(ref)
        # #20641 -- un cout de un appel git par PR (jusqu'a 50
        # first-parent walks), borne par `_AUTHOR_REF_MAX_WALK`. C'est
        # le seul ajout de la passe : sans lui, un rafraichissement
        # content-free (update-branch sans conflit) fait sortir la
        # base de la pile de l'ordre lineaire.
        head_name, base_name = names.get(p, ("", ""))
        return p, StackEntry(
            p, ref, commits, subjects, _author_ref(ref), head_name, base_name,
            merge_states.get(p, ""),
        )

    # #22938 : les mesures par PR sont INDEPENDANTES (git en lecture seule)
    # et coutent ~0,44 s chacune : mesure du 2026-10-29, ~165 s pour les 376
    # PRs ouvertes, de loin le poste le plus cher d'un passage de queue.
    # Elles se font donc en PARALLELE -- meme mesure, meme resultat, seule
    # l'ordonnancement change (~20 s a 8 lectures simultanees).
    with ThreadPoolExecutor(max_workers=STACK_INDEX_WORKERS) as pool:
        for p, entry in pool.map(_entry, fetched):
            index[p] = entry
    _prune_stack_refs(fetched)
    # #23100 (reserve NanoClaw 2026-11-05) -- deux entrees de meme `head_name`
    # (branche recreee apres renommage, fork duplique) s'ecrasent
    # silencieusement dans le `by_head` de `_is_stack_descendant`, et le
    # gagnant depend de l'ordre (parallele) de l'index : l'incident rend la
    # collision OBSERVABLE, il ne change pas le verdict.
    first_owner: dict[str, int] = {}
    collisions: list[str] = []
    for p in sorted(index):
        head = index[p].head_name
        if not head:
            continue
        if head in first_owner:
            collisions.append(
                f"head_name '{head}' porte par #{first_owner[head]} et #{p} : "
                "collision dans les remontees de pile, le gagnant depend de "
                "l'ordre de l'index"
            )
        else:
            first_owner[head] = p
    return index, malformed + collisions


def _subjects_of(entry: StackEntry) -> set[str]:
    return set(entry.subjects.values())


_PATCH_ID_CACHE: dict[str, str | None] = {}


def _patch_id(sha: str) -> str | None:
    """``git patch-id --stable`` du commit, ou ``None`` si incalculable.

    Le patch-id est l'identite de CONTENU d'un commit : il survit au rebase
    (un rebase reecrit les SHA, pas les patchs). C'est la corroboration que
    le repli par sujets exige -- cf ``_stack_partners``. Vide de diff (commit
    de re-declenchement), fusion ou SHA absent : ``None``, jamais une
    exception -- une mesure impossible ne doit pas fabriquer de refus.
    """
    if sha in _PATCH_ID_CACHE:
        return _PATCH_ID_CACHE[sha]
    # Pipeline unique : diff-tree produit le patch, patch-id le hache. Les
    # deux vivent dans le meme sous-processus pour ne pas vehiculer le patch
    # en Python (taille, encodage).
    proc = subprocess.run(
        f'git diff-tree -p {sha} | git patch-id --stable',
        shell=True, capture_output=True, text=True, encoding="utf-8",
        errors="replace",
    )
    pid = proc.stdout.split()[0] if (proc.returncode == 0 and proc.stdout.split()) else None
    _PATCH_ID_CACHE[sha] = pid
    return pid


def _subjects_corroborated(
    mine: StackEntry, other: StackEntry, shared_subjects: set[str]
) -> bool:
    """Le repli par sujets est-il corrobore par le CONTENU des commits ?

    Sujets partages seul = collision de titres, pas une pile : deux branches
    independantes depuis ``main`` portent souvent le meme prefixe canonique
    (« Fix: validation ... »). Un sujet ne compte que si AU MOINS une paire
    de commits (un de chaque cote, meme sujet) partage le meme patch-id --
    l'egalite qui survit au rebase. Un rebase a conflits resolu change le
    patch : ce cas tres particulier n'est plus vu par la porte par sujets
    (il est indiscernable d'une collision fortuite a ce niveau d'information
    ; l'organe exact-head du dossier reste le filet). ``None`` (mesure
    impossible) ne corrobore JAMAIS : echec de mesure => pas de blocage
    fabrique.
    """
    other_by_subject: dict[str, list[str]] = {}
    for sha, subject in other.subjects.items():
        other_by_subject.setdefault(subject, []).append(sha)
    for sha, subject in mine.subjects.items():
        if subject not in shared_subjects:
            continue
        mine_pid = _patch_id(sha)
        if mine_pid is None:
            continue
        for other_sha in other_by_subject.get(subject, []):
            if _patch_id(other_sha) == mine_pid:
                return True
    return False


def _is_stack_noise(subject: str) -> bool:
    return subject.startswith("Merge ") or any(
        token in subject for token in STACK_NOISE_SUBJECTS
    )


def _pair_blocks(
    entry: StackEntry, other: StackEntry, index: dict[int, StackEntry]
) -> bool:
    """``other`` fait-il de ``entry`` un sommet de pile perime ?

    Predicat d'UNE paire, dans UN sens. ``_stack_partners`` l'applique dans
    les deux sens pour reconnaitre la fourche soeur reciproque (#23100,
    troisieme angle).
    """
    if not entry.commits or not other.commits:
        return False
    mine = _subjects_of(entry)
    # #23100 (seconde moitie, 2026-11-11) -- un partenaire qui NE PEUT
    # PAS ATTERRIR ne doit pas bloquer la cible. Une PR soeur en conflit
    # avec `main` (`mergeable == "CONFLICTING"`) sera rebassee par son
    # porteur avant d'atterrir : exiger de la cible qu'elle attende
    # cette PR-la rend la cible inmergeable par une PR qui n'a pas
    # d'aliance -- c'est le titre de l'issue ("un fork de base commune
    # dont la PR soeur ne peut pas atterrir"). Mesure absente
    # ("UNKNOWN", passe GraphQL indisponible) : l'exemption est INERTE,
    # la porte garde son comportement d'avant. Le controle negatif
    # (une soeur rebassee et MERGEABLE reste bloquante) est preserve.
    if other.mergeable == "CONFLICTING":
        return False
    if not set(entry.commits) & set(other.commits):
        # #20263 -- un rebase reecrit les SHA : une intersection vide
        # ne prouve PAS l'independance, elle est exactement la
        # signature du sommet de pile rebati que la porte existe pour
        # attraper. Repli sur les SUJETS partages (hors bruit), comme
        # le contrat publie le promet : « par sujet, jamais par SHA ».
        # #20263 ( controle negatif de l'adjoint, dossier c6105057753)
        # -- un sujet partage seul ne prouve pas non plus la parente :
        # deux branches INDEPENDANTES depuis main portent souvent le
        # meme prefixe canonique, et la porte les appariait en BlocAGE
        # mutuel. Le repli exige la corroboration de CONTENU : au moins
        # un sujet partage dont les commits des deux cotes ont le MEME
        # patch-id (egalite qui survit au rebase). Les controles aval
        # (ancetre lineaire, apport reel) restent appliques.
        shared = [
            s for s in (mine & _subjects_of(other))
            if not _is_stack_noise(s)
        ]
        if not shared:
            return False
        if not _subjects_corroborated(entry, other, set(shared)):
            return False
    # Bas de pile lineaire : la tete d'AUTEUR (au-dela d'un eventuel
    # rafraichissement content-free, #20641) de `target` est un
    # ancetre de celle de `other`, donc merger `target` d'abord est
    # l'ordre correct. On utilise `author_ref`, pas `ref` : un
    # `gh pr update-branch` content-free prepende une fusion de
    # rafraichissement a `entry.ref` (et potentiellement a
    # `other.ref`), et la comparer brute faisait croire a un
    # sommet de pile la ou il y a un bas lineaire.
    if _git(
        ["merge-base", "--is-ancestor", entry.author_ref, other.author_ref], check=False
    ).returncode == 0:
        return False
    # #23100 -- l'enfant retarde de la cible. Le partenaire a pour BASE
    # la tete de la cible (ou la tete d'un descendant de la cible : la
    # chaine suit les liens base -> head a travers l'index, des piles de
    # trois existent -- instance fondatrice #19548 -> #19556 -> #19567).
    # La cible est alors le BAS d'une vraie pile : la merger d'abord est
    # l'ordre correct, l'enfant retombera par update-branch -- aucun
    # « sommet de pile perime » a signaler. La fausse instance qui a
    # fonde l'issue : #22811 basee sur la tete de #22741, enfant retarde
    # (le parent a avance apres le fork), et la porte bloquait le seul
    # merge executable de la paire. Noms absents (entrees construites
    # hors enumeration) : l'exemption est inerte, comportement d'avant.
    if _is_stack_descendant(other, entry, index):
        return False
    if not [
        s for s in (_subjects_of(other) - mine) if not _is_stack_noise(s)
    ]:
        return False
    return True


def _stack_partners(target: int, index: dict[int, StackEntry]) -> list[int]:
    """PRs ouvertes dont ``target`` est un sommet de pile (cf ``stack_reasons``).

    Predicat unique, partage par la porte et par ``--stack-index`` : deux
    enonces du meme critere divergeraient au premier amendement.
    """
    entry = index.get(target)
    if entry is None or not entry.commits:
        return []
    partners: list[int] = []
    for number in sorted(index):
        if number == target:
            continue
        other = index[number]
        if not _pair_blocks(entry, other, index):
            continue
        # #23100 (troisieme angle, 2026-11-16) -- la fourche soeur
        # RECIPROQUE. Deux PRs parties d'un meme commit non merge, dont
        # chacune porte ensuite un travail propre absent de l'autre : le
        # predicat tire dans les DEUX sens, chacune est le « sommet perime »
        # de l'autre, et aucune ne peut jamais atterrir. Instance fondatrice :
        # #26321 (SC-10) et #26323 (SC-11), forkees de `c2a6c7d54c3`,
        # MERGEABLE toutes deux, skippees en boucle par merge_ready
        # (`stack-top:26323` / `stack-top:26321`). Aucune des deux n'est la
        # version anterieure de l'autre : l'ordre se tranche, il ne se
        # deduit pas. La plus ANCIENNE (numero le plus bas) passe ; la plus
        # recente reste bloquee par elle, et se libere des que la premiere
        # a atterri (elle sort alors de l'index des PRs ouvertes). Le blocage
        # a sens unique -- la soeur qui porte des corrections absentes ici,
        # sans travail propre de notre cote -- reste inchange.
        if target < number and _pair_blocks(other, entry, index):
            continue
        partners.append(number)
    return partners


def _is_stack_descendant(
    other: StackEntry, entry: StackEntry, index: dict[int, StackEntry]
) -> bool:
    """``other`` a-t-il pour base la tete de ``entry`` ou d'un de ses descendants ?

    Suit les liens ``base_name`` -> ``head_name`` de l'index (un graphe de
    piles, sans appel git) : chaque pas remonte d'une PR a celle qu'elle
    etend. Le filtre d'arret est le nom de tete de ``entry`` ; un cycle de
    noms (donnees incoherentes) s'eteint par la borne de visites.
    """
    if not other.base_name or not entry.head_name:
        return False
    by_head: dict[str, StackEntry] = {
        e.head_name: e for e in index.values() if e.head_name
    }
    seen: set[str] = set()
    current = other
    while current.base_name and current.base_name not in seen:
        if current.base_name == entry.head_name:
            return True
        seen.add(current.base_name)
        parent = by_head.get(current.base_name)
        if parent is None:
            return False
        current = parent
    return False


def stack_reasons(target: int, index: dict[int, StackEntry]) -> list[str]:
    """Cause nommee quand ``target`` est un sommet de pile perime.

    ``target`` partage des commits avec une PR ouverte ``p`` qui en porte
    d'autres, absents de ``target``, et sa tete n'est PAS un ancetre de celle
    de ``p``. Deux cas :

    - **bas de pile lineaire** (tete de ``target`` ancetre de celle de ``p``) :
      merger ``target`` d'abord est l'ordre correct -- aucune raison, et c'est
      le controle negatif qui distingue la porte d'un simple « deux PRs se
      ressemblent » ;
    - **partenaire enfant** (#23100) : ``p`` a pour base la tete de ``target``
      ou celle d'un de ses descendants -- ``target`` est le bas d'une vraie
      pile, la merger d'abord est l'ordre correct, aucune raison ;
    - **sommet de pile** : ``p`` porte des corrections que ``target`` n'a pas.
      Merger ``target`` d'abord ferait atterrir sur `main` la version
      anterieure.
    """
    entry = index.get(target)
    if entry is None:
        return []
    mine = _subjects_of(entry)
    reasons: list[str] = []
    for number in _stack_partners(target, index):
        other = index[number]
        shared = set(entry.commits) & set(other.commits)
        missing = sorted(
            s for s in (_subjects_of(other) - mine) if not _is_stack_noise(s)
        )
        reasons.append(
            f"stack top: shares {len(shared)} commit(s) with OPEN #{number}, which "
            f"carries {len(missing)} commit(s) absent here -- merging this one first "
            f"would land the earlier version on main (e.g. {missing[0][:90]!r})"
        )
    return reasons


_STACK_INDEX_CACHE: dict[str, Any] = {"built": False, "index": None, "incidents": []}

#: Lectures git simultanees pour la construction de l'index pile (#22938).
#: Les mesures par PR sont independantes et ne font QUE de la lecture (aucun
#: `fetch`, aucune ecriture de ref) : 16 lectures simultanees sur une machine
#: a 32 coeurs laissent le disque et le CPU tranquilles. Mesure du
#: 2026-10-29 (375 PRs ouvertes) : 52,6 s a 8 lectures, **32,3 s a 16** --
#: la construction est donc le poste le plus cher d'un passage de queue.
STACK_INDEX_WORKERS = 16

#: Verrou de construction de l'index pile (#22938). La lecture en parallele
#: de la queue fait appeler `default_stack_index` par plusieurs fils a la
#: fois : sans verrou, chacun construisait son propre index -- huit
#: constructions concurrentes se disputent le verrou git
#: (« cannot lock ref 'refs/remotes/origin/main' ») et la porte pile se
#: retrouve desactivee sans que l'incident se voie.
_STACK_INDEX_LOCK = threading.Lock()
# Sentinelle : distingue « pas d'argument » (mesure live, mise en cache) de
# ``stack=None`` (desactivee explicitement, usage des tests).
_STACK_AUTO = object()


def default_stack_index() -> dict[int, StackEntry] | None:
    with _STACK_INDEX_LOCK:
        if not _STACK_INDEX_CACHE["built"]:
            index, incidents = build_stack_index()
            _STACK_INDEX_CACHE.update(built=True, index=index, incidents=list(incidents))
            for incident in incidents:
                # Un incident se DIT et ne bloque pas : sortie stderr, verdict
                # inchange. C'est la meme frontiere que l'organe #20250, ou une
                # base illisible ne fabrique aucun finding.
                print(f"STACK (WARN, mesure incomplete): {incident}", file=sys.stderr)
        return _STACK_INDEX_CACHE["index"]


def stack_measurement_state() -> str:
    """Etat de la porte STACK au moment du verdict : trois etats distincts.

    - ``not-run`` : la porte n'a pas ete exercee (aucun dossier READY a
      evaluer) -- la mesure n'a pas eu lieu, elle n'a pas echoue.
    - ``unmeasured`` : la porte a ete exercee et la mesure a echoue (tetes de
      PR inatteignables, enumeration impossible). La porte est alors
      **desactivee** : elle ne fabrique aucun refus (fail-open assume,
      convention UNKNOWN != rouge forge), mais l'absence de mesure doit
      etre visible.
    - ``measured`` : la porte a ete exercee et l'index a ete construit.

    L'incompletude ne vit plus seulement sur stderr (#22005) : le verdict
    JSON la nomme, pour qu'un READY sans STACK ne se lise pas comme un READY
    complet.
    """
    if not _STACK_INDEX_CACHE.get("built"):
        return "not-run"
    if (_STACK_INDEX_CACHE.get("incidents") or []) or _STACK_INDEX_CACHE.get("index") is None:
        return "unmeasured"
    return "measured"


def derive_verdict(
    snapshot: dict[str, Any], probe: Any = None, stack: Any = _STACK_AUTO
) -> tuple[str, list[str]]:
    """#18933 -- le verdict DERIVE de l'organe, pas ecrit par l'emetteur.

    L'organe refait au moment de l'appel les mesures que le gate refait a
    l'evaluation : latest-wins des checks (requis + verts), B.0 (organe
    ``check_unaddressed_nits``), threads non resolus, draft -- et, depuis
    le constat adjoint du 04/10 (PR #18984) : etat OPEN et diff non vide,
    les deux predicats que ``validate_dossier`` exigeait deja. Renvoie
    ``(VERDICT_READY, [])`` quand toutes sont vertes, sinon
    ``(VERDICT_BLOCKED, raisons)``. C'est le rendu de CETTE fonction -- via
    ``--derive-verdict`` -- qu'un dossier READY doit citer (organ,
    organ-command, organ-rc) et que le gate reexecute
    (``refute_ready_verdict``). Les actes de lecture (body lu, scope,
    domaine) restent des champs du dossier : ils ne determinent plus le
    verdict, ils l'accompagnent.
    """
    reasons: list[str] = list(
        check_claim_contradictions(
            "latest-wins-green", snapshot.get("checkRuns")
        )
    )
    if snapshot.get("isDraft"):
        reasons.append("draft pull request cannot be READY")
    unresolved = sum(
        not (thread.get("isResolved", False))
        for thread in snapshot.get("threads") or []
    )
    if unresolved:
        reasons.append(f"{unresolved} unresolved review thread(s)")
    # Les deux predicats que validate_dossier exigeait deja mais que la
    # derivation initiale omettait (constat adjoint 04/10, PR #18984) :
    # une PR MERGED ou CLOSED ne peut pas etre READY, et un diff vide
    # n'a rien a squasher -- garder derive et validate symetriques.
    if snapshot.get("state") != "OPEN":
        reasons.append(
            f"pull request state must be OPEN, live={snapshot.get('state')}"
        )
    if snapshot.get("changedFiles") == 0:
        reasons.append("READY requires a non-empty diff: 0 files changed")
    reasons.extend(
        b0_claim_contradictions("clear", (probe or probe_b0)(snapshot["number"]))
    )
    # Porte « pile » (#20251) : dernier ajout, pour ne pas deplacer l'ordre des
    # raisons deja produites par les portes precedentes.
    index = default_stack_index() if stack is _STACK_AUTO else stack
    if index:
        reasons.extend(stack_reasons(snapshot["number"], index))
    if reasons:
        return VERDICT_BLOCKED, reasons
    return VERDICT_READY, []


def refute_ready_verdict(
    snapshot: dict[str, Any],
    verdict: str,
    errors: list[str],
    dossier: Dossier | None,
    probe: Any = None,
) -> tuple[str, list[str], Dossier | None]:
    """Demote a READY verdict that the organ no longer derives (#18933).

    Meme geste que ``refute_ready_b0`` : le gate rederive le verdict des
    mesures vivantes a la tete. Un dossier READY dont le verdict n'est plus
    derive (check rouge, thread ouvert, B.0 leve, draft) est REFUSE (rc 1),
    pas requalifie en BLOCKED -- un dossier dont l'affirmation cles est
    fausse ne merite pas la confiance sur ses autres champs. Seul READY est
    redecompose : BLOCKED et dossier absent ne coutent rien.
    """
    if verdict != VERDICT_READY or dossier is None:
        return verdict, errors, dossier
    derived, reasons = derive_verdict(snapshot, probe)
    if derived != VERDICT_READY:
        return "", [*errors, (
            "verdict claim 'READY' is no longer derived by the organ "
            f"({ORGAN_NAME} --derive-verdict) at the head: " + "; ".join(reasons)
        )], None
    return verdict, errors, dossier
def recheck_blocked_b0(
    pr: int,
    verdict: str,
    dossier: Dossier | None,
    probe: Any = None,
) -> tuple[str, list[str], Dossier | None]:
    """Expire a BLOCKED dossier whose only blocking field, ``b0``, no longer blocks.

    Symmetric of ``refute_ready_b0`` (#19093). The READY probe compares the
    dossier's ``b0: clear`` claim with the live organ; this one asks the mirror
    question -- a dossier that attested ``b0: blocked`` for a remark a later
    lift has extinguished must not keep answering rc=3 forever. Measured
    instance (2026-10-04, #19012): dossier BLOCKED at 02:49Z for a review
    reserve, the coordinator's APPROVE lifts it at 06:13Z on the same head,
    and the gate still answered rc=3 at 10:24Z -- the pull request slept 4 h.
    Cause: ``surfaces_fingerprint`` neutralizes the coordinator's own later
    reviews (``_is_own_later_act``), so a lift by the coordinator expires
    neither a READY nor a BLOCKED stamp.

    Only the b0-ONLY case expires, and only toward a re-stamp: the answer
    becomes the no-dossier outcome (exit 1), which routes the pull request to
    a third-party lane for a fresh dossier -- never back to the author as
    mergeable. Any other blocking field keeps the dossier standing HERE: the
    ``checks`` field has its own recheck (``recheck_blocked_checks``), and
    ``scope``/``domain`` are judgments about a diff, which cannot move without
    a push -- and a push already expires the stamp.
    """
    if verdict != VERDICT_BLOCKED or dossier is None:
        return verdict, [], dossier
    if blocking_fields(dossier) != ["b0"]:
        return verdict, [], dossier
    result = (probe or probe_b0)(pr)
    if result and result.get("blocked"):
        return verdict, [], dossier
    return "", [
        "dossier BLOCKED for b0 only, but the live B.0 organ "
        f"(check_unaddressed_nits.py) no longer blocks PR #{pr} -- the "
        "dossier's stated reason is extinguished, a re-stamp is required: "
        "a third-party lane must post a fresh dossier (never merge on "
        "this one)"
    ], None


def recheck_blocked_checks(
    snapshot: dict[str, Any],
    verdict: str,
    dossier: Dossier | None,
) -> tuple[str, list[str], Dossier | None]:
    """Expire a BLOCKED dossier whose only blocking field, ``checks``, no longer blocks.

    Third of the family, after ``refute_ready_b0`` and ``recheck_blocked_b0``
    (#19093). ``checks`` is the ONE blocking field whose value moves without a
    head mutation: a check concludes asynchronously, so a dossier stamped while
    a leg was still running attests ``checks: BLOCKED`` for a state a later
    verdict extinguishes on the very same head. Measured instances: #19906
    (dossier BLOCKED at 2026-10-08T10:42:32Z, ``PR gate`` success at
    11:21:46Z on the same head ``4d3eb7f67a3f`` -- 95/95 legs green and the
    gate still answering rc=3) and #20058 (reported BLOCKED at 09:35:37Z, green
    at 10:00:36Z, still read as unmergeable 25 min later). ``scope`` and
    ``domain`` cannot move without a push, and a push already expires the
    stamp; ``checks`` can, and did.

    Unlike ``recheck_blocked_b0`` this costs no probe: ``checkRuns`` is already
    on the snapshot (``_head_check_runs``), so the comparison is local. The
    predicate is the one that refutes a false ``latest-wins-green`` claim --
    every latest-wins conclusion green AND every required check present -- read
    in the other direction.

    Only the checks-ONLY case expires, and only toward a re-stamp: the answer
    becomes the no-dossier outcome (exit 1), which routes the pull request to a
    third-party lane for a fresh dossier -- never back to the author as
    mergeable.
    """
    if verdict != VERDICT_BLOCKED or dossier is None:
        return verdict, [], dossier
    if blocking_fields(dossier) != ["checks"]:
        return verdict, [], dossier
    check_runs = snapshot.get("checkRuns")
    # `None` means "not measured", and a failure to measure is never a pass.
    # An empty list IS measured, and the required-check rule refutes it below.
    if check_runs is None:
        return verdict, [], dossier
    if check_claim_contradictions("latest-wins-green", check_runs):
        return verdict, [], dossier
    return "", [
        "dossier BLOCKED for checks only, but the live latest-wins state of the "
        f"head no longer blocks PR #{snapshot.get('number')} -- every conclusion "
        "is green and every required check is present, so the dossier's stated "
        "reason is extinguished and a re-stamp is required: a third-party lane "
        "must post a fresh dossier (never merge on this one)"
    ], None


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


def validate_dossier(dossier: Dossier, snapshot: dict[str, Any]) -> list[str]:
    """Validate a parsed dossier against one live PR snapshot."""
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
    if dossier.author not in gh_identity.ACCEPTED_DOSSIER_AUTHORS:
        errors.append(
            f"comment author {dossier.author!r} is not an accepted dossier author "
            f"(expected {SHARED_GITHUB_LOGIN!r} or a fleet App identity "
            f"{gh_identity.APP_LOGIN_PREFIX}<lane>[bot] with <lane> in "
            f"{', '.join(gh_identity.APP_DOSSIER_LANES)})"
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
    live_fingerprint = surfaces_fingerprint(
        snapshot, dossier.comment_index, dossier.created_at
    )
    pre18637_fingerprint = pre18637_surfaces_fingerprint(
        snapshot, dossier.comment_index, dossier.created_at
    )
    if f.get("surfaces-sha256") not in {
        live_fingerprint, pre18637_fingerprint
    }:
        # #16931 defaut 3 (mesure 16928) : deux hachages opaques sont
        # inexploitables — la lane refabrique le dossier EN AVEUGLE. Le refus
        # nomme la surface divergente, comme check_unaddressed_nits --json
        # nomme deja ignored_overrides[].why.
        divergent = _first_divergent_surface(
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
        "reviews-reviewed": len(_attested_reviews(snapshot, dossier.created_at)),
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
        # `check_trivial_diff.py` owns that, and deliberately lets a two-line
        # critical fix through (#15740). It is the absence of a deliverable.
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


def covered_blocked_dossier(
    previous: list[Dossier], head: str
) -> Dossier | None:
    """Dernier dossier BLOCKED anterieur a la meme tete, ou ``None`` (#19869).

    Cœur unique de la detection de couverture. Le gate
    (`mute_contradictions`) et l'emetteur (`find_previous_blocked_same_head`,
    qui alimente le pre-remplissage de `--emit`) doivent voir **le meme**
    dossier : deux recherches independantes derivent, et l'emetteur finit par
    pre-remplir un `supersedes` que le gate refuse -- c'est exactement le
    defaut rapporte par #19869, ou le seul organe qui mordait etait celui
    qu'on interrogeait en second.

    La recherche est **tete a tete** : un dossier anterieur sur une tete
    differente est deja perime par exact-head, et il n'y a rien a refuter.
    """
    for dossier in reversed(previous):
        if (
            dossier.fields.get("verdict") == VERDICT_BLOCKED
            and dossier.fields.get("head") == head
        ):
            return dossier
    return None


def mute_contradictions(
    dossier: Dossier,
    candidates: list[tuple[Dossier, list[str]]],
    comment_count: int,
) -> list[str]:
    """#18934 -- un READY qui recouvre un BLOCKED a tete constante refute par son nom.

    « Le dernier dossier gagne » : sans cette garde, un READY peut recouvrir
    en silence un BLOCKED anterieur du meme compte -- le masquage mesure le
    2026-09-20 etait intra-login, la preuve que le defaut vit dans la
    RELATION entre dossiers successifs, pas dans l'identite de l'emetteur ;
    il survit donc a tout elargissement d'auteurs. La contradiction se joue
    a tete constante (``head`` egaux) : a tete changee, l'ancien dossier est
    deja perime par exact-head et il n'y a rien a refuter.

    Le nouveau dossier doit porter ``supersedes: <numero du commentaire de
    l'ancien>`` (position 1-based dans le fil, celle que restamp_warning
    affiche deja) et ``supersedes-why: <texte>`` nommant ce qui est refute :
    preuve apportee, erreur de l'ancien, ou perimetre different. Muette, la
    contradiction refuse le dossier (rc 1) -- l'option A de la prescription,
    fail-closed comme le reste du gate. La direction conservatrice (BLOCKED
    apres READY) n'exige rien : elle serre, elle ne debloque pas.
    """
    if dossier.fields.get("verdict") != VERDICT_READY:
        return []
    covered = covered_blocked_dossier(
        [previous for previous, _errors in candidates[:-1]],
        dossier.fields.get("head") or "",
    )
    if covered is None:
        return []
    position = str(covered.comment_index + 1)
    if dossier.fields.get("supersedes", "").strip() != position:
        return [
            "mute contradiction (#18934): verdict READY covers the BLOCKED "
            f"dossier by {covered.author} from {covered.created_at} (comment "
            f"{position} of {comment_count}) at the same head without refuting "
            f"it -- set 'supersedes: {position}' and 'supersedes-why: <what "
            "changed or what the BLOCKED dossier got wrong>"
        ]
    if not dossier.fields.get("supersedes-why", "").strip():
        return [
            "mute contradiction (#18934): supersedes cites comment "
            f"{position} but supersedes-why is empty -- name what is refuted "
            "(proof brought, the old dossier's error, or a different scope)"
        ]
    return []


def evaluate_with_dossier(
    snapshot: dict[str, Any],
) -> tuple[str, list[str], Dossier | None]:
    """Select the newest candidate and return a fail-closed verdict.

    Returns one of ``VERDICT_READY`` (intact dossier claiming the PR is
    mergeable), ``VERDICT_BLOCKED`` (intact dossier attesting it is not) or
    ``""`` (no dossier worth trusting), plus the dossier that produced the
    verdict -- ``None`` whenever the verdict is ``""``. Separating dossier
    integrity from PR mergeability is the whole point: making the right to READ
    depend on the state of MERGEABILITY meant the coordinator could only ever
    open the pull requests that were already fine -- never the oldest ones,
    which are old precisely because they are blocked.

    The third element is what makes the verdict ACTIONABLE. On
    ``VERDICT_BLOCKED`` the ``errors`` list is empty by construction -- the
    dossier is intact, that is what exit 3 means -- so the reason the gate read
    has to travel separately or not at all (#17290).
    """
    comments = snapshot.get("comments") or []
    candidates: list[tuple[Dossier, list[str]]] = []
    for index, comment in enumerate(comments):
        dossier, parse_errors = parse_dossier(
            comment.get("body") or "",
            index,
            _login(comment),
            comment.get("createdAt") or "",
        )
        if dossier is not None:
            candidates.append((dossier, parse_errors))

    if not candidates:
        return "", ["no [ADJOINT PREFLIGHT] dossier comment found"], None

    dossier, errors = candidates[-1]
    errors = [*errors, *validate_dossier(dossier, snapshot)]
    errors.extend(mute_contradictions(dossier, candidates, len(comments)))
    # A dossier is a snapshot. Any later comment invalidates it, including a
    # reply that claims the PR is still ready -- unless the coordinator itself
    # wrote it, which it cannot be unaware of (see _is_own_later_act), or it
    # is the first pose of a consultative marker-guarded bot comment, which
    # attests nothing about the PR's substance (see _is_bot_advisory_pose).
    foreign = _foreign_tail_rows(comments, dossier)
    if foreign:
        errors.append(
            "discussion changed after dossier: a fresh adjoint preflight is required"
        )
    if errors:
        return "", errors, None
    return dossier.fields.get("verdict", ""), [], dossier


def evaluate(snapshot: dict[str, Any]) -> tuple[str, list[str]]:
    """The verdict and the reason, without the dossier (the historical shape).

    Kept as the callers' view so the gate's contract does not move under them;
    ``evaluate_with_dossier`` is the same computation plus what #17290 exposes.
    """
    verdict, errors, _ = evaluate_with_dossier(snapshot)
    return verdict, errors


# ---------------------------------------------------------------------------
# #16480 -- queue derivation (``--queue``) and exact-head consumption
# (``--consume``). Sans etat persistant : chaque appel relit le plateau.
# ---------------------------------------------------------------------------

#: Verdicts specifiques a la queue, au-dessus de READY/BLOCKED du gate.
QUEUE_VERDICT_REVIEW_READY = "REVIEW_READY"
QUEUE_VERDICT_DWELL_PENDING = "DWELL_PENDING"
QUEUE_VERDICT_STALE = "STALE"

#: Un dossier de plus de 24 h ne peut plus attester une tete exacte : la
#: conversation a trop bouge pour qu'un humain ne re-lise pas la queue.
STALE_AFTER_MINUTES_DEFAULT = 1440

#: Ancre de partition des raisons de ``derive_verdict`` : le prefixe exact que
#: ``check_claim_contradictions`` construit pour une jambe PR gate rouge. La
#: classe DWELL vit dans le ``output.title`` du run, jamais dans le predicat --
#: la queue le re-parse au travers de ``merge_dwell.parse_pending_message``
#: (la forme du message vit chez l'emetteur, une copie deriverait en silence).
_PR_GATE_CONTRADICTION_PREFIX = (
    "checks claim 'latest-wins-green' is contradicted by live check 'PR gate'"
)

#: Voix dont un APPROVED sur la tete exacte ouvre la porte du merge. La queue
#: expose cette porte a titre d'information : l'autorite de merge reste le
#: 2ter de ``merge_ready`` (approbation coordinateur), jamais ce champ.
#: Heritee de COORDINATOR_IDENTITIES : humains + App PROPRE a la lane
#: coordinateur (Q187), l'App de machine restant refusee, comme dans
#: ``merge_ready.COORDINATOR_VOICES`` (#26102 aligne par #26405, elargi par
#: la meme edition que ce module).
COORDINATOR_REVIEW_LOGINS = COORDINATOR_IDENTITIES


def _parse_ts(value: Any) -> datetime | None:
    """ISO-8601 GitHub (``...Z``) vers datetime UTC aware, ou None."""
    if not value or not isinstance(value, str):
        return None
    try:
        return datetime.fromisoformat(value.replace("Z", "+00:00"))
    except ValueError:
        return None


def _dwell_pending_message(run: dict[str, Any] | None) -> dict[str, Any] | None:
    """Champs du plancher NON ecoule lu sur la jambe PR gate, ou None.

    Délègue le parsing à ``merge_dwell.parse_pending_message`` -- l'inverse
    canonique du message que le gate émet. Si l'import du module échoue, la
    fonction rend ``None`` : un rouge DWELL non parsable reste un BLOCKED
    ordinaire (fail-closed), jamais un READY ni un DWELL_PENDING inventé.
    """
    if not run:
        return None
    output = run.get("output") or {}
    message = (output.get("title") or "").strip()
    if not message:
        message = (output.get("summary") or "").strip()
    if not message:
        return None
    try:
        from ci.merge_dwell import parse_pending_message
    except Exception:  # noqa: BLE001 - lecteur optionnel, fail-closed
        return None
    return parse_pending_message(message)


def _in_flight_names(
    check_runs: list[dict[str, Any]] | None,
) -> list[str]:
    """Noms des jambes sans conclusion sur la tete (en vol, en file, annulées?)."""
    if not check_runs:
        return []
    return sorted({
        (row.get("name") or "?")
        for row in check_runs
        if (row.get("status") or "") != "completed"
    })


def _review_disposition(
    snapshot: dict[str, Any],
) -> tuple[str, bool]:
    """(disposition de la dernière voix de review, porte coordinateur ouverte).

    La disposition lit la review la plus récente par ``submittedAt`` (latest
    voice wins, même règle que le 2ter de ``merge_ready``). Un CHANGES_REQUESTED
    récent n'est pas « une review manquante » : c'est une réserve à lever, la
    candidate va au dispatch, pas à la file de review -- divergence assumée
    du design #16483, motivée par le piège « réserve en prose libre » (#14658)
    qu'aucun marqueur ne couvre. Champ informatif : le 2ter reste l'autorité.
    """
    reviews = snapshot.get("reviews") or []
    if not reviews:
        return "unreviewed", False
    latest = max(reviews, key=lambda row: row.get("submittedAt") or "")
    state = (latest.get("state") or "").upper()
    if state == "CHANGES_REQUESTED":
        return "changes-requested", False
    if state == "APPROVED":
        oid = ((latest.get("commit") or {}).get("oid")) or ""
        if oid != (snapshot.get("headRefOid") or ""):
            return "approval-not-on-head", False
        login = gh_identity.normalize_author_login(latest.get("author") or {})
        return "approved-exact-head", login in COORDINATOR_REVIEW_LOGINS
    return "reviewed-without-disposition", False


@dataclass
class QueueEntry:
    """Une candidate de la queue, dérivée à l'instant de l'appel (#16480)."""

    pr: int
    verdict: str
    created_at: str = ""
    head: str = ""
    dossier_comment_id: str = ""
    dossier_created_at: str = ""
    # #16480 critere 6 : timestamp de merge du PR (None sur les PRs ouverts
    # ou fermes sans merge). Sert a deriver ``merged_after_dossier_minutes``
    # sans stockage. Meme regle que created_at : expose dans to_json, hors
    # du payload d'empreinte.
    merged_at: str = ""
    surfaces_sha256: str = ""
    b0_rc: str = ""
    checks: str = ""
    domain: str = ""
    review_qualifying: bool = False
    review_disposition: str = ""
    grain_tag: dict[str, Any] | None = None
    last_comment_is_dossier: bool = False
    tail_to_read: int = 0
    dossier_age_minutes: int | None = None
    dwell_until: str = ""
    reject_cause: str = ""

    def to_json(self) -> dict[str, Any]:
        return {
            "pr": self.pr,
            "verdict": self.verdict,
            "created_at": self.created_at,
            "head": self.head,
            "dossier_comment_id": self.dossier_comment_id,
            "dossier_created_at": self.dossier_created_at,
            "merged_at": self.merged_at,
            "surfaces_sha256": self.surfaces_sha256,
            "b0_rc": self.b0_rc,
            "checks": self.checks,
            "domain": self.domain,
            "review_qualifying": self.review_qualifying,
            "review_disposition": self.review_disposition,
            "grain_tag": self.grain_tag,
            "last_comment_is_dossier": self.last_comment_is_dossier,
            "tail_to_read": self.tail_to_read,
            "dossier_age_minutes": self.dossier_age_minutes,
            "dwell_until": self.dwell_until,
            "reject_cause": self.reject_cause,
        }


def _last_dossier_candidate(snapshot: dict[str, Any]) -> Dossier | None:
    """Dernier commentaire-dossier parse, SANS validation (selection du gate).

    Utilise par l'interception DWELL de la queue : le gate refuse un dossier
    dont la claim ``checks:`` est contredite, donc le dossier DWELL n'arrive
    jamais jusqu'a la classification -- la queue le re-connait pour annoter
    l'entree, sans jamais retablir un dossier que le gate a refuse.
    """
    last = None
    for index, comment in enumerate(snapshot.get("comments") or []):
        parsed, _ = parse_dossier(
            comment.get("body") or "",
            index,
            _login(comment),
            comment.get("createdAt") or "",
        )
        if parsed is not None:
            last = parsed
    return last


def classify_snapshot(
    snapshot: dict[str, Any],
    *,
    now: datetime,
    stale_after_minutes: int = STALE_AFTER_MINUTES_DEFAULT,
    probe: Any = None,
) -> QueueEntry:
    """Classifie une PR pour la queue -- REFUSE, STALE, DWELL, review, READY.

    Réutilise la chaîne du gate (``evaluate_with_dossier`` puis les mesures
    vivantes de ``derive_verdict``) et n'ajoute que ce que la queue demande :
    partition DWELL du rouge PR gate, détection du rollup en vol, porte de
    review qualifiante, gel de campagne, péremption par mutation du fil ou
    ancienneté du dossier. ``now`` est injecté pour les tests.
    """
    pr = snapshot.get("number") or 0
    check_runs = snapshot.get("checkRuns")
    in_flight = _in_flight_names(check_runs)
    verdicts = latest_wins_check_runs(check_runs)
    dwell = _dwell_pending_message(verdicts.get("PR gate"))
    disposition, qualifying = _review_disposition(snapshot)
    tag = grain_tag.parse_grain_tag(snapshot.get("body") or "")
    comments = snapshot.get("comments") or []

    verdict, errors, dossier = evaluate_with_dossier(snapshot)
    # Annotation des dossiers REFUSES (#16480) : quand le gate refuse le
    # dossier, la queue re-connait le dernier candidat pour exposer ses
    # champs (domaine, empreinte, age) -- jamais son verdict : le refus du
    # gate reste la seule verite, la queue ne retablit rien.
    refused = (
        None if dossier is not None else _last_dossier_candidate(snapshot)
    )
    record = dossier or refused

    def entry(verdict_value: str, cause: str = "") -> QueueEntry:
        tail = max(0, len(comments) - 1 - record.comment_index) if record else 0
        age = None
        if record and record.created_at:
            stamp = _parse_ts(record.created_at)
            if stamp is not None and now is not None:
                age = max(0, int((now - stamp).total_seconds() // 60))
        comment_id = ""
        if record:
            row = comments[record.comment_index] if (
                record and 0 <= record.comment_index < len(comments)
            ) else {}
            comment_id = str(row.get("id") or row.get("databaseId") or "")
        checks_label = (
            "in-flight" if in_flight
            else "latest-wins-green" if not check_claim_contradictions(
                "latest-wins-green", check_runs
            )
            else "not-green"
        )
        return QueueEntry(
            pr=pr,
            verdict=verdict_value,
            created_at=snapshot.get("createdAt") or "",
            head=snapshot.get("headRefOid") or "",
            dossier_comment_id=comment_id,
            dossier_created_at=record.created_at if record else "",
            merged_at=snapshot.get("mergedAt") or "",
            surfaces_sha256=record.fields.get("surfaces-sha256", "") if record else "",
            b0_rc=record.fields.get("b0", "") if record else "",
            checks=checks_label,
            domain=record.fields.get("domain", "") if record else "",
            review_qualifying=qualifying,
            review_disposition=disposition,
            grain_tag=tag,
            last_comment_is_dossier=bool(record) and record.comment_index == (
                len(comments) - 1
            ),
            tail_to_read=tail,
            dossier_age_minutes=age,
            dwell_until=(dwell or {}).get("lift_at", "") if dwell else "",
            reject_cause=cause,
        )

    if dossier is None:
        stale = any(
            "head is stale" in reason or "discussion changed after dossier" in reason
            for reason in errors
        )
        if stale:
            return entry(QUEUE_VERDICT_STALE, "; ".join(errors))
        # Interception DWELL (#16480) : le gate REFUSE le dossier dont la
        # claim ``checks:`` est contredite par la jambe PR gate -- mais un
        # rouge de classe DWELL est un minuteur, pas un defaut de dossier.
        # Si c'est la SEULE erreur, la queue re-connait le dossier refuse et
        # l'annote au lieu de l'enterrer en BLOCKED anonyme ; toute autre
        # erreur garde le refus integral (fail-closed).
        if dwell:
            candidate = _last_dossier_candidate(snapshot)
            if candidate is not None and not [
                reason for reason in errors
                if not reason.startswith(_PR_GATE_CONTRADICTION_PREFIX)
            ]:
                dossier = candidate
                if in_flight:
                    return entry(
                        VERDICT_BLOCKED,
                        "checks in-flight on the head: " + ", ".join(in_flight),
                    )
                lift = _parse_ts(dwell.get("lift_at"))
                if lift is not None and now < lift:
                    return entry(
                        QUEUE_VERDICT_DWELL_PENDING,
                        f"DWELL floor not elapsed until {dwell.get('lift_at')}",
                    )
                return entry(
                    VERDICT_BLOCKED,
                    f"DWELL floor elapsed at {dwell.get('lift_at')} -- replay the "
                    "leg (gh run rerun) or let the sweep conclude, then re-consume",
                )
        return entry(
            VERDICT_BLOCKED,
            "no dossier worth trusting: " + "; ".join(errors) if errors
            else "no dossier on this pull request",
        )

    tail = max(0, len(comments) - 1 - dossier.comment_index)
    foreign = _foreign_tail_rows(comments, dossier)
    age_minutes: int | None = None
    if dossier.created_at:
        stamp = _parse_ts(dossier.created_at)
        if stamp is not None:
            age_minutes = max(0, int((now - stamp).total_seconds() // 60))
    if foreign:
        # #16480-c2151 : le gate vient de valider ce dossier contre les
        # memes predicats, donc un STALE ici ne leve que sur des lignes NON
        # neutralisees -- le compte brut perimait des dossiers valides sur
        # la seule pose consultative d'un bot (mesure 11/10 : #20094,
        # #20372). ``tail`` reste le compte brut, a titre d'information.
        return entry(
            QUEUE_VERDICT_STALE,
            f"{len(foreign)} foreign comment(s) posted after the dossier "
            f"({tail} total) -- re-read the tail, "
            "the exact-head contract no longer holds",
        )
    if age_minutes is not None and age_minutes > stale_after_minutes:
        return entry(
            QUEUE_VERDICT_STALE,
            f"dossier is {age_minutes} min old (> {stale_after_minutes}) -- "
            "a fresh adjoint preflight is required",
        )

    frozen_cause = frozen_umbrella_exclusion(
        snapshot.get("title") or "",
        snapshot.get("body") or "",
        snapshot.get("headRefName") or "",
    )
    if frozen_cause:
        return entry(VERDICT_BLOCKED, f"frozen campaign: {frozen_cause}")

    if verdict == VERDICT_READY:
        derived, reasons = derive_verdict(snapshot, probe)
        if derived != VERDICT_READY:
            # NB : une contradiction checks fait deja refuser le dossier par
            # ``validate_dossier`` -- le cas DWELL est traite par
            # l'interception du chemin de refus ci-dessus ; ce qui reste ici
            # (B.0 refute, thread ouvert, draft) est une demotion a nommer.
            return entry(
                VERDICT_BLOCKED,
                "verdict READY no longer derived at the head: "
                + "; ".join(reasons),
            )
        if in_flight:
            return entry(
                VERDICT_BLOCKED,
                "checks in-flight on the head: " + ", ".join(in_flight),
            )
        if disposition == "changes-requested":
            return entry(
                VERDICT_BLOCKED,
                "latest review voice is CHANGES_REQUESTED -- lift the remark or "
                "obtain a re-review before consuming",
            )
        if not qualifying:
            return entry(
                QUEUE_VERDICT_REVIEW_READY,
                "only the qualifying review door is missing: "
                f"disposition={disposition}",
            )
        return entry(VERDICT_READY)

    # Dossier present, verdict BLOCKED atteste.
    _, expiry, refreshed = recheck_blocked_b0(pr, verdict, dossier, probe)
    if refreshed is None:
        return entry(
            VERDICT_BLOCKED,
            "dossier BLOCKED for b0 only, but the live B.0 organ no longer "
            "blocks -- a fresh third-party dossier is required: "
            + "; ".join(expiry),
        )
    return entry(
        VERDICT_BLOCKED,
        "dossier attests BLOCKED -- fields not at their READY value: "
        + ", ".join(blocking_fields(dossier)),
    )


def _summarize_stats(values: list[float]) -> dict[str, Any]:
    """Min/max/mean/median/count d'un echantillon.

    Vide = ``count: 0`` + ``None`` pour les autres champs, jamais un
    ``ZeroDivisionError`` ni une cle absente. L'organe de coordination
    agrege sans etat persistant (#16480 critere 6) ; les champs sont
    derives des horodatages deja lus, et le contrat d'interface reste
    stable que l'echantillon soit vide ou non.
    """
    if not values:
        return {"count": 0, "min": None, "max": None, "mean": None, "median": None}
    ordered = sorted(values)
    n = len(ordered)
    total = sum(ordered)
    median = (
        ordered[n // 2]
        if n % 2 == 1
        else (ordered[n // 2 - 1] + ordered[n // 2]) / 2
    )
    return {
        "count": n,
        "min": ordered[0],
        "max": ordered[-1],
        "mean": total / n,
        "median": median,
    }


def _consume_metrics(
    entry: QueueEntry | None,
    *,
    now: datetime,
) -> dict[str, Any]:
    """Metriques derivees d'un seul appel consume_pr (critere 6).

    ``attempts`` = 1 (cet appel). ``success`` = 1 si verdict READY.
    ``rejects_by_cause`` = {verdict: 1} si non-READY, ``{}`` sinon. Aucun
    fichier d'etat ; tout est derive du QueueEntry a l'instant-T. La
    structure reste stable quand ``entry`` est None (erreur reseau) :
    ``attempts=1, success=0, rejects_by_cause={"UNKNOWN": 1}``. On groupe
    par verdict (categorie metier) plutot que par la phrase descriptive
    du ``reject_cause`` : celle-ci est preservee par-entree et sert au
    diagnostic, l'agregat veut un bucket lisible pour la secretaire.
    """
    if entry is None:
        return {
            "attempts": 1,
            "success": 0,
            "rejects_by_cause": {"UNKNOWN": 1},
            "dossier_age_minutes_at_consume": None,
        }
    is_ready = entry.verdict == VERDICT_READY
    rejects: dict[str, int] = (
        {} if is_ready else {entry.verdict or "UNKNOWN": 1}
    )
    return {
        "attempts": 1,
        "success": 1 if is_ready else 0,
        "rejects_by_cause": rejects,
        "dossier_age_minutes_at_consume": entry.dossier_age_minutes,
    }


#: Nombre de lectures de PR en parallele dans la queue (#22938).
#:
#: La lecture est DOMINEE par le tour de reseau (~1,7 s par appel mesure le
#: 2026-10-29), pas par le processus `gh` (~17 ms de spawn) : le levier est
#: la concurrence, pas le nombre d'appels.
#:
#: 12 lectures simultanees : mesure sur 100 PRs ouvertes, 333 appels REST,
#: **45,2 s** (8 lectures : 63,0 s ; 100 PRs, 0 inconnue, aucune erreur de
#: rate-limit secondaire observee). Le defaut reste expose (`--queue-workers`)
#: pour redescendre sous la concurrence si GitHub sanctionne un client.
QUEUE_WORKERS_DEFAULT = 12

#: Signatures transitoires pour la relecture d'une PR (#22938). Meme famille
#: que celle de `check_lane_claim.py` et `pr_gate.py` : ce qui est MOTIF
#: D'ENVIRONNEMENT (reseau, quota, 5xx) se relit, tout le reste (PR
#: introuvable, schema casse) echoue aussitot. Une erreur inconnue n'est
#: PAS transitoire : le defaut reste fatal.
_TRANSIENT_READ_MARKERS = (
    "timed out",
    "timeout",
    "could not resolve host",
    "connection",
    "dial tcp",
    "temporary failure",
    "network",
    "rate limit",
    "http 429",
    "http 500",
    "http 502",
    "http 503",
    "http 504",
    "server error",
    "unexpected eof",
    "tls handshake",
)

#: Relectures consecutives permises pour UNE PR. Trois absorbent un hoquet ;
#: une panne de quota d'installation ne se franchit pas en quelques
#: secondes -- la PR reste illisible et la queue la nomme dans `unknown`.
_TRANSIENT_READ_ATTEMPTS = 3
_TRANSIENT_READ_BACKOFF = (2.0, 5.0)

#: Motif porte par les PRs non lues parce que le budget de temps est epuise.
BUDGET_EXHAUSTED_MARKER = "budget de temps depasse"


def _is_transient_read_error(exc: BaseException) -> bool:
    text = str(exc).lower()
    return any(marker in text for marker in _TRANSIENT_READ_MARKERS)


def _parallel_map(
    func: Callable[[Any], Any],
    items: Sequence[Any],
    *,
    workers: int,
    deadline: float | None = None,
) -> list[Any]:
    """Applique `func` a chaque element, en parallele borne, sous un budget.

    Les resultats sont rendus dans l'ORDRE des elements. Un element non
    traite (budget epuise) est ABSENT du resultat : l'appelant le nomme
    dans `unknown` -- la partie reste exploitable et nomme son trou.
    """
    items = list(items)
    if not items:
        return []
    if workers <= 1:
        out: list[Any] = []
        for item in items:
            if deadline is not None and time.monotonic() >= deadline:
                break
            out.append(func(item))
        return out
    pool = ThreadPoolExecutor(max_workers=max(1, workers))
    futures: dict[Future[Any], int] = {}
    try:
        for index, item in enumerate(items):
            futures[pool.submit(func, item)] = index
        remaining = (
            None if deadline is None
            else max(0.0, deadline - time.monotonic())
        )
        _done, not_done = wait(list(futures), timeout=remaining)
        for future in not_done:
            # Annule les travaux non encore commences ; ceux qui sont en cours
            # finissent (leur resultat reste utilisable) et le budget deborde
            # d'au plus un travail.
            future.cancel()
    finally:
        pool.shutdown(wait=True)
    pairs = [
        (index, future.result())
        for future, index in futures.items()
        if not future.cancelled()
    ]
    pairs.sort(key=lambda pair: pair[0])
    return [value for _index, value in pairs]


def _discussion_batch_safe(batch: Sequence[int]) -> dict[int, dict[str, Any]]:
    """`_discussion_batch` qui ne fait pas tomber le lot en entier."""
    try:
        return _discussion_batch(batch)
    except Exception:  # noqa: BLE001 - les PRs du lot retombent sur REST
        return {}


def _discussion_bulk_parallel(
    prs: Sequence[int], *, workers: int
) -> dict[int, dict[str, Any]]:
    """`discussion_bulk` avec les lots lus en parallele.

    Un lot = une requete GraphQL ; les lots sont independants, donc ils se
    lisent concurremment. La lecture reste GROUPEE (une passe par lot) :
    seul l'ordonnancement des lots change.
    """
    prs = list(prs)
    if not prs:
        return {}
    batches = [
        prs[index:index + DISCUSSION_BATCH]
        for index in range(0, len(prs), DISCUSSION_BATCH)
    ]
    if workers <= 1 or len(batches) == 1:
        return discussion_bulk(prs)
    results: dict[int, dict[str, Any]] = {}
    with ThreadPoolExecutor(max_workers=min(workers, len(batches))) as pool:
        for surfaces in pool.map(_discussion_batch_safe, batches):
            results.update(surfaces)
    return results


def build_queue(
    prs: list[int],
    *,
    now: datetime | None = None,
    stale_after_minutes: int = STALE_AFTER_MINUTES_DEFAULT,
    probe: Any = None,
    loader: Any = None,
    workers: int = QUEUE_WORKERS_DEFAULT,
    time_budget_seconds: float | None = None,
    progress: Callable[[dict[str, Any]], None] | None = None,
) -> dict[str, Any]:
    """Queue oldest-first sur les PRs demandees, sans etat persistant.

    Chaque PR est relue depuis le reseau au moment de l'appel ; une PR dont
    la lecture echoue (reseau, mutation pendant la lecture) part dans
    ``unknown`` -- la queue partielle reste exploitable et nomme son trou.

    Le bloc ``metrics`` cumule trois mesures derivees sans stockage (#16480
    critere 6) : compte par verdict, projections consume (attempts +
    success + rejets par cause), et timings (age du dossier au moment de
    la queue, delai dossier -> merge pour les PRs MERGED).

    #22938 : la lecture est desormais en deux temps. (1) Les surfaces de
    discussion sont lues en GROUPE (une passe GraphQL par lot de 8 PRs au
    lieu de trois lectures par PR). (2) Le reste de chaque PR (metadonnees du
    crochet d'identite, check-runs) est lu en PARALLELE borne, et chaque PR
    est CLASSIFIEE des que SA lecture est finie (pipeline, pas de barriere
    entre les deux temps). Le cout d'un passage tombe de ~8 s par PR a
    ~0,45 s par PR : la queue de 100 PRs passe de ~13 min (rc 124 mesure
    sur 74 PRs) a **45 s** (mesure du 2026-10-29, 100 PRs, 0 inconnue).

    ``time_budget_seconds`` borne le passage : a l'echeance, les PRs non
    lues partent dans ``unknown`` avec le motif du budget -- la queue
    partielle reste exploitable et nomme son trou, comme le veut la
    regle du fichier partiel.
    """
    now = now or datetime.now(timezone.utc)
    seen: set[int] = set()
    unique: list[int] = []
    for pr in prs:
        if pr in seen:
            continue
        seen.add(pr)
        unique.append(pr)
    started = time.monotonic()
    calls_before = dict(API_USAGE)

    # La porte PILE est une mesure REPO-WIDE : elle lit l'etat de chaque PR
    # OUVERTE (pas seulement celles de la file). Cout mesure le 2026-10-29 :
    # ~0,44 s par PR ouverte (une lecture `git log --not origin/main` + la
    # remontee first-parent), soit ~165 s pour les 376 PRs ouvertes -- de
    # loin le poste le plus cher d'un passage de queue. Elle est PARTAGEE par
    # toutes les PRs de la file, donc elle se construit UNE fois. Elle est
    # lancee EN TACHE DE FOND des le depart : elle se construit pendant les
    # lectures, elle est prete quand la premiere candidate READY l'atteint,
    # et elle ne bloque aucun lecteur.
    stack_warm: threading.Thread | None = None
    if loader is None and unique:
        stack_warm = threading.Thread(
            target=default_stack_index, name="stack-index-warm", daemon=True
        )
        stack_warm.start()

    # (1) Lecture GROUPEE des surfaces de discussion. Un `loader` injecte
    # (tests) n'a pas de surface pregroupee : on ne prefetch pas.
    discussion: dict[int, dict[str, Any]] = {}
    if loader is None and unique:
        discussion = _discussion_bulk_parallel(unique, workers=min(workers, 4))

    if loader is None:
        def _read(pr: int) -> dict[str, Any]:
            return load_snapshot(pr, discussion=discussion.get(pr))
    else:
        def _read(pr: int) -> dict[str, Any]:
            return loader(pr)

    def _read_with_retry(pr: int) -> dict[str, Any]:
        last: BaseException | None = None
        for attempt in range(_TRANSIENT_READ_ATTEMPTS):
            try:
                return _read(pr)
            except Exception as exc:
                # Le motif decide : une erreur permanente est RELANCEE, une
                # erreur transitoire est reessayee avec un recul.
                if not _is_transient_read_error(exc):
                    raise
                last = exc
                if attempt + 1 < _TRANSIENT_READ_ATTEMPTS:
                    time.sleep(_TRANSIENT_READ_BACKOFF[
                        min(attempt, len(_TRANSIENT_READ_BACKOFF) - 1)
                    ])
        assert last is not None
        raise last

    entries: list[QueueEntry] = []
    unknown: list[dict[str, Any]] = []
    deadline = (
        None if not time_budget_seconds
        else started + float(time_budget_seconds)
    )

    def _record(pr: int, entry: QueueEntry | None, error: dict[str, Any] | None) -> None:
        if entry is not None:
            entries.append(entry)
        if error is not None:
            unknown.append(error)
        if progress is not None:
            try:
                progress({
                    "pr": pr,
                    "verdict": entry.verdict if entry is not None else None,
                    "elapsed_seconds": round(time.monotonic() - started, 2),
                })
            except Exception:  # noqa: BLE001, S110
                # Le suivi ne doit rien casser : une erreur d'ecriture du
                # suivi ne doit pas interrompre la queue.
                pass

    # Phase 1 : la LECTURE puis le CLASSEMENT de chaque PR, dans le meme
    # fil. Les deux temps sont separes par une BARRIERE quand ils sont
    # deux phases : le classement d'une PR (et le probe B.0 d'une candidate,
    # ~4,3 s) attend alors que TOUTES les lectures soient finies. En
    # pipeline, le classement d'une PR demarre des que SA lecture est
    # finie, et le probe B.0 court pendant que les autres lectures avancent.
    # Mesure du 2026-10-29 : la barriere coutait ~17 s de queue.
    def _read_and_classify(
        pr: int,
    ) -> tuple[int, QueueEntry | None, dict[str, Any] | None]:
        try:
            snapshot = _read_with_retry(pr)
        except Exception as exc:  # noqa: BLE001 - une PR ne tue pas la queue
            return pr, None, {"pr": pr, "error": str(exc)[:300]}
        try:
            return pr, classify_snapshot(
                snapshot,
                now=now,
                stale_after_minutes=stale_after_minutes,
                probe=probe,
            ), None
        except Exception as exc:  # noqa: BLE001 - une PR ne tue pas la queue
            return pr, None, {"pr": pr, "error": str(exc)[:300]}

    results = _parallel_map(
        _read_and_classify, unique, workers=workers, deadline=deadline
    )
    attempted = {pr for pr, _entry, _err in results}
    for pr, entry, err in results:
        _record(pr, entry, err)
    for pr in unique:
        if pr not in attempted:
            _record(pr, None, {"pr": pr, "error": BUDGET_EXHAUSTED_MARKER})

    # La construction de l'index pile se termine avant la sortie : elle
    # `fetch` les tetes de PR, et un `git fetch` interrompu peut laisser un
    # verrou de ref derriere lui. Le classement qui a besoin de la pile
    # attend de toute facon le verrou -- ici, on attend la FIN.
    if stack_warm is not None:
        stack_warm.join()

    entries.sort(key=lambda item: (
        _parse_ts(item.created_at) or datetime.max.replace(tzinfo=timezone.utc),
        item.pr,
    ))
    # Les trous sont nommes dans un ordre STABLE (par numero de PR) : la
    # lecture en parallele les rend dans l'ordre d'arrivee, et deux passages
    # sur le meme pool doivent produire le meme fichier.
    unknown.sort(key=lambda item: item.get("pr") or 0)
    metrics: dict[str, Any] = {}
    for item in entries:
        metrics[item.verdict] = metrics.get(item.verdict, 0) + 1
    # #16480 critere 6 : agregations derivees (consume + timing) -- aucune
    # nouvelle lecture, tout vient des QueueEntry deja classifies.
    # Le `reject_cause` de chaque entree est une phrase descriptive unique
    # (cf. `entry()` en queue), trop fine pour un agregat lisible ; on groupe
    # par verdict (categorie metier), et la phrase reste par-entree dans
    # `entry.reject_cause` pour le diagnostic.
    consume: dict[str, Any] = {
        "attempts": len(entries),
        "success": 0,
        "rejects_by_cause": {},
    }
    dossier_ages: list[float] = []
    merge_delays: list[float] = []
    for item in entries:
        if item.verdict == VERDICT_READY:
            consume["success"] += 1
        else:
            bucket = item.verdict or "UNKNOWN"
            consume["rejects_by_cause"][bucket] = (
                consume["rejects_by_cause"].get(bucket, 0) + 1
            )
        if item.dossier_age_minutes is not None:
            dossier_ages.append(float(item.dossier_age_minutes))
        # Le delai dossier->merge se mesure sur l'historique, pas sur le
        # verdict courant : un PR MERGED dont le gate derive aujourd'hui
        # un BLOCKED (e.g. live B.0 contredit) reste un PR dont le merge
        # a ete declenche apres la pose du dossier -- le delta est un fait,
        # pas une hypothese.
        if item.merged_at and item.dossier_created_at:
            merged_ts = _parse_ts(item.merged_at)
            dossier_ts = _parse_ts(item.dossier_created_at)
            if merged_ts is not None and dossier_ts is not None:
                diff_minutes = (merged_ts - dossier_ts).total_seconds() / 60.0
                if diff_minutes >= 0:
                    merge_delays.append(diff_minutes)
    metrics["consume"] = consume
    metrics["timing"] = {
        "dossier_age_minutes": _summarize_stats(dossier_ages),
        "merged_after_dossier_minutes": _summarize_stats(merge_delays),
    }
    return {
        "schema": "1",
        "stale_after_minutes": stale_after_minutes,
        "requested": sorted(seen),
        "queue": [item.to_json() for item in entries],
        "unknown": unknown,
        "metrics": metrics,
        # #22938 : le cout du passage, mesure DANS le passage -- un lecteur
        # verifie la cible (100 PRs en moins de 60 s) sans repasser la
        # commande.
        "run": {
            "workers": workers,
            "elapsed_seconds": round(time.monotonic() - started, 2),
            "time_budget_seconds": time_budget_seconds,
            "budget_exhausted": any(
                item.get("error") == BUDGET_EXHAUSTED_MARKER for item in unknown
            ),
            "prs_requested": len(unique),
            "prs_classified": len(entries),
            "api_calls": {
                "rest": API_USAGE["rest"] - calls_before["rest"],
                "graphql": API_USAGE["graphql"] - calls_before["graphql"],
            },
        },
    }


def consume_pr(
    pr: int,
    *,
    now: datetime | None = None,
    stale_after_minutes: int = STALE_AFTER_MINUTES_DEFAULT,
    probe: Any = None,
    loader: Any = None,
    metrics_out: dict[str, Any] | None = None,
) -> QueueEntry:
    """Revalide UNE candidate a l'instant-T pour consommation exact-head.

    Relecture fraiche garantie (aucun cache n'existe, la fonction ne partage
    rien avec un eventuel ``--queue`` precedent) et refus de toute mutation :
    un commentaire poste apres le dossier, une jambe en vol, un plancher non
    ecoule ou le moindre point de review non leve rendent la sortie non-READY.

    ``metrics_out`` (#16480 critere 6) : si fourni, le dict est peuple en
    place avec la projection consume de cet appel (attempts=1, success 0/1,
    rejets par cause, age du dossier au moment du consume). Permet au CLI
    d'integrer la metrique dans la reponse JSON sans repasser par la queue.
    """
    now = now or datetime.now(timezone.utc)
    load = loader or load_snapshot
    try:
        entry = classify_snapshot(
            load(pr),
            now=now,
            stale_after_minutes=stale_after_minutes,
            probe=probe,
        )
    except Exception as exc:  # noqa: BLE001 - UNKNOWN, pas un crash
        if metrics_out is not None:
            metrics_out.clear()
            metrics_out.update(_consume_metrics(None, now=now))
            metrics_out["error"] = str(exc)[:300]
        raise
    if metrics_out is not None:
        metrics_out.clear()
        metrics_out.update(_consume_metrics(entry, now=now))
    return entry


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


def dossier_payload(dossier: Dossier) -> dict[str, Any]:
    """Every field the gate READ, plus where it read it.

    This publishes what `parse_dossier` already parsed: the dossier contract
    itself is unchanged, no field is added to what an emitting lane must write.
    """
    payload: dict[str, Any] = dict(dossier.fields)
    payload["author"] = dossier.author
    payload["created_at"] = dossier.created_at
    payload["comment_index"] = dossier.comment_index
    return payload


def build_result(
    pr: int,
    snapshot: dict[str, Any],
    verdict: str,
    errors: list[str],
    dossier: Dossier | None,
) -> dict[str, Any]:
    """The ``--json`` payload, built without touching the network.

    The `dossier` block rides ONLY with a verdict the gate accepted. A refused
    dossier must keep reading as refused: exposing the attested reason must not
    make a PR whose fingerprint is broken look prevalidated -- the negative
    control of #17290.
    """
    result: dict[str, Any] = {
        "pr": pr,
        "head": snapshot["headRefOid"],
        "ready": verdict == VERDICT_READY,
        "verdict": verdict or "NO_DOSSIER",
        "errors": errors,
        "out_of_fleet": is_out_of_fleet(snapshot),
        # #22005 : l'etat de la porte STACK. Une porte non mesuree ne
        # fabrique aucun refus (fail-open assume) mais elle ne doit pas se
        # lire comme une porte mesuree -- le champ la nomme.
        "stack": stack_measurement_state(),
    }
    stack_incidents = _STACK_INDEX_CACHE.get("incidents") or []
    if stack_incidents:
        result["stack_incidents"] = list(stack_incidents)
    if dossier is not None and verdict:
        result["dossier"] = dossier_payload(dossier)
        result["blocking_fields"] = blocking_fields(dossier)
    return result


REVIEW_THREADS_BATCH = 8

_REVIEW_THREADS_FIELDS = (
    "reviewThreads(first:100){"
    "nodes{id isResolved isOutdated path line "
    "comments(first:100){totalCount "
    "nodes{id body createdAt author{login}}}} "
    "pageInfo{hasNextPage endCursor}}"
)


def _check_inline_pagination(nodes: list[dict[str, Any]]) -> None:
    for thread in nodes:
        inline = thread.get("comments") or {}
        if inline.get("totalCount", 0) > len(inline.get("nodes") or []):
            raise RuntimeError(
                "inline thread has more than 100 comments; complete pagination required"
            )


def _review_threads_paginated(pr: int) -> list[dict[str, Any]]:
    """Per-PR cursor pagination -- the fallback when one PR fills a page."""
    query = f"""
    query($owner:String!,$repo:String!,$number:Int!,$cursor:String){{
      repository(owner:$owner,name:$repo){{
        pullRequest(number:$number){{
          {_REVIEW_THREADS_FIELDS}
        }}
      }}
    }}"""
    owner, repo = REPO.split("/", 1)
    cursor: str | None = None
    threads: list[dict[str, Any]] = []
    while True:
        args = [
            "api", "graphql", "-f", f"query={query}",
            "-F", f"owner={owner}", "-F", f"repo={repo}",
            "-F", f"number={pr}",
        ]
        if cursor is not None:
            args.extend(["-f", f"cursor={cursor}"])
        data = gh_json(args)
        connection = data["data"]["repository"]["pullRequest"]["reviewThreads"]
        nodes = connection.get("nodes") or []
        _check_inline_pagination(nodes)
        threads.extend(nodes)
        page = connection["pageInfo"]
        if not page["hasNextPage"]:
            return threads
        cursor = page["endCursor"]


def review_threads_bulk(prs: Sequence[int]) -> dict[int, list[dict[str, Any]]]:
    """Review threads of N pull requests in ONE GraphQL query per batch.

    #17315: mass passes (gate sweeps, B.0 probes over the fleet) paid one
    paginated query per pull request for the third B.0 surface; aliases
    collapse N pulls into a single operation per batch, ~N/8 times fewer.
    A pull request whose threads overflow the first page (rare) falls back
    to per-PR pagination for that PR alone.
    """
    results: dict[int, list[dict[str, Any]]] = {}
    owner, repo = REPO.split("/", 1)
    remaining = list(dict.fromkeys(prs))
    while remaining:
        batch = remaining[:REVIEW_THREADS_BATCH]
        del remaining[:REVIEW_THREADS_BATCH]
        aliases = [f"p{i}" for i in range(len(batch))]
        defs = "".join(f",${alias}:Int!" for alias in aliases)
        body = "".join(
            f"{alias}: repository(owner:$owner,name:$repo)"
            f"{{pullRequest(number:${alias}){{{_REVIEW_THREADS_FIELDS}}}}}"
            for alias in aliases
        )
        query = f"query($owner:String!,$repo:String!{defs}){{{body}}}"
        args = [
            "api", "graphql", "-f", f"query={query}",
            "-F", f"owner={owner}", "-F", f"repo={repo}",
        ]
        for alias, pr in zip(aliases, batch):
            args.extend(["-F", f"{alias}={pr}"])
        data = gh_json(args)
        for alias, pr in zip(aliases, batch):
            # L'alias nomme le `repository`; la connexion vit sous `pullRequest`.
            # Mesure 2026-10-08 : lire `[alias]["reviewThreads"]` leve un KeyError
            # -- le format de reponse se verifie sur un appel LIVE, un fixture
            # ecrit depuis la meme lecture reproduit l'erreur a l'identique.
            connection = data["data"][alias]["pullRequest"]["reviewThreads"]
            nodes = connection.get("nodes") or []
            _check_inline_pagination(nodes)
            if connection["pageInfo"]["hasNextPage"]:
                results[pr] = _review_threads_paginated(pr)
            else:
                results[pr] = nodes
    return results


def review_threads(pr: int) -> list[dict[str, Any]]:
    """Single-PR convenience over the aliased bulk fetch: one operation."""
    return review_threads_bulk([pr])[pr]


# --- Lecture groupee des surfaces de discussion (#22938) --------------------
#
# La queue lisait TROIS surfaces de discussion par PR en TROIS appels
# separees (commentaires, reviews, threads), plus les deux lectures de
# metadonnees (le crochet d'identite) et les check-runs : SIX appels par PR,
# 600 appels pour 100 PRs. Chaque appel coute ~0,8 s de tour de reseau, donc
# ~8 s par PR et ~13 min pour le pool ouvert -- mesure : `--queue` sur 74 PRs
# n'a pas rendu en 600 s (rc 124).
#
# Les trois surfaces de discussion tiennent dans UNE passe GraphQL aliasee
# (un lot de 8 PRs par requete). La forme rendue est BYTE-IDENTIQUE a celle
# des lecteurs REST : c'est la condition pour que l'empreinte
# (`surfaces-sha256`) des dossiers vivants reste valide. Mesure live du
# 2026-10-29 (#23196, #23041, #23166) : commentaires, reviews et threads
# identiques champ par champ et DANS L'ORDRE, normalisation `[bot]`
# comprise (`github-actions[bot]`, type `Bot` via `__typename`).
#
# Les threads sont hashes tels quels dans l'empreinte : leur selection de
# champs est donc reprise MOT POUR MOT de `_REVIEW_THREADS_FIELDS` -- un
# champ de plus changerait le sha256 et perimerait les dossiers vivants.
DISCUSSION_BATCH = 8

_DISCUSSION_FIELDS = (
    "comments(first:100){"
    "nodes{id author{login __typename} createdAt body} "
    "pageInfo{hasNextPage endCursor}} "
    "reviews(first:100){"
    "nodes{id author{login __typename} submittedAt state commit{oid} body} "
    "pageInfo{hasNextPage endCursor}} "
    + _REVIEW_THREADS_FIELDS
)


def _gq_author(row: dict[str, Any]) -> dict[str, Any]:
    """Auteur GraphQL rendu dans la forme REST (login normalise, type)."""
    author = row.get("author") or {}
    return {
        "login": gh_identity.normalize_author_login({
            "login": author.get("login"),
            "__typename": author.get("__typename"),
        }),
        "type": author.get("__typename") or "",
    }


def _gq_comments(node: dict[str, Any]) -> list[dict[str, Any]]:
    return [
        {
            "id": row.get("id"),
            "author": _gq_author(row),
            "createdAt": row.get("createdAt"),
            "body": row.get("body") or "",
        }
        for row in ((node.get("comments") or {}).get("nodes") or [])
    ]


def _gq_reviews(node: dict[str, Any]) -> list[dict[str, Any]]:
    return [
        {
            "id": row.get("id"),
            "author": _gq_author(row),
            "submittedAt": row.get("submittedAt"),
            "state": row.get("state"),
            "commit": {"oid": (row.get("commit") or {}).get("oid")},
            "body": row.get("body") or "",
        }
        for row in ((node.get("reviews") or {}).get("nodes") or [])
    ]


def _discussion_batch(batch: Sequence[int]) -> dict[int, dict[str, Any]]:
    """UNE passe GraphQL aliasee pour les surfaces de discussion du lot.

    Renvoie, par PR, les surfaces lues en entier. Une surface qui deborde
    sa page (plus de 100 elements) est OMISE : le lecteur par PR la
    relit alors par le chemin historique (REST pagine), seul chemin verifie
    sur des donnees reelles. Une surface illisible (thread a plus de 100
    commentaires) est omise de meme.
    """
    owner, repo = REPO.split("/", 1)
    aliases = [f"p{i}" for i in range(len(batch))]
    defs = "".join(f",${alias}:Int!" for alias in aliases)
    body = "".join(
        f"{alias}: repository(owner:$owner,name:$repo)"
        f"{{pullRequest(number:${alias}){{{_DISCUSSION_FIELDS}}}}}"
        for alias in aliases
    )
    query = f"query($owner:String!,$repo:String!{defs}){{{body}}}"
    args = [
        "api", "graphql", "-f", f"query={query}",
        "-F", f"owner={owner}", "-F", f"repo={repo}",
    ]
    for alias, pr in zip(aliases, batch):
        args.extend(["-F", f"{alias}={pr}"])
    data = gh_json(args)
    surfaces: dict[int, dict[str, Any]] = {}
    for alias, pr in zip(aliases, batch):
        node = ((data.get("data") or {}).get(alias) or {}).get("pullRequest")
        if not isinstance(node, dict):
            continue
        entry: dict[str, Any] = {}
        comments = node.get("comments") or {}
        if not (comments.get("pageInfo") or {}).get("hasNextPage"):
            entry["comments"] = _gq_comments(node)
        reviews = node.get("reviews") or {}
        if not (reviews.get("pageInfo") or {}).get("hasNextPage"):
            entry["reviews"] = _gq_reviews(node)
        threads = node.get("reviewThreads") or {}
        if not (threads.get("pageInfo") or {}).get("hasNextPage"):
            try:
                _check_inline_pagination(threads.get("nodes") or [])
            except RuntimeError:
                pass
            else:
                entry["threads"] = threads.get("nodes") or []
        surfaces[pr] = entry
    return surfaces


def discussion_bulk(prs: Sequence[int]) -> dict[int, dict[str, Any]]:
    """Surfaces de discussion de N PRs, en ~N/8 appels au lieu de 3N.

    Un lot dont la passe echoue ne condamne pas ses PRs : GraphQL rejette la
    requete entiere quand un numero de PR ne resout pas, donc le lot retombe
    sur les lecteurs par PR (chemin historique, une PR qui echoue reste
    seule a echouer).
    """
    results: dict[int, dict[str, Any]] = {}
    remaining = list(dict.fromkeys(prs))
    while remaining:
        batch = remaining[:DISCUSSION_BATCH]
        del remaining[:DISCUSSION_BATCH]
        try:
            results.update(_discussion_batch(batch))
        except Exception:  # noqa: BLE001 - un lot ne doit pas condamner ses PRs
            for pr in batch:
                results.setdefault(pr, {})
    return results


def _issue_comments(pr: int) -> list[dict[str, Any]]:
    rows = gh_json([
        "api", f"repos/{REPO}/issues/{pr}/comments", "--paginate",
    ])
    if not isinstance(rows, list):
        raise RuntimeError("issue comments response is not a list")
    # #21818 : l'auteur est lu en REST ici, donc deja en orthographe REST --
    # mais la normalisation passe par le point de passage UNIQUE
    # (`gh_identity.normalize_author_login`), pour que les deux gates
    # comparent la MEME forme quelle que soit la surface qui a lu l'auteur
    # (GraphQL rend le login d'un `Bot` SANS le suffixe `[bot]`).
    return [
        {
            "id": row.get("node_id") or row.get("id"),
            "author": {
                "login": gh_identity.normalize_author_login(row.get("user") or {}),
                "type": (row.get("user") or {}).get("type") or "",
            },
            "createdAt": row.get("created_at"),
            "body": row.get("body") or "",
        }
        for row in rows
    ]


def _reviews(pr: int) -> list[dict[str, Any]]:
    rows = gh_json([
        "api", f"repos/{REPO}/pulls/{pr}/reviews", "--paginate",
    ])
    if not isinstance(rows, list):
        raise RuntimeError("reviews response is not a list")
    return [
        {
            "id": row.get("node_id") or row.get("id"),
            "author": {
                "login": gh_identity.normalize_author_login(row.get("user") or {}),
                "type": (row.get("user") or {}).get("type") or "",
            },
            "submittedAt": row.get("submitted_at"),
            "state": row.get("state"),
            "commit": {"oid": row.get("commit_id")},
            "body": row.get("body") or "",
        }
        for row in rows
    ]


def _head_check_runs(head_sha: str) -> list[dict[str, Any]]:
    """Check-runs of the exact head commit, paginated (#16957).

    Read from the commit rather than the PR rollup because the rollup surfaces
    the cancelled twin when two runs share a SHA; latest-wins per name is
    computed downstream, never on the raw list.
    """
    runs: list[dict[str, Any]] = []
    page = 1
    while True:
        data = gh_json([
            "api",
            f"repos/{REPO}/commits/{head_sha}/check-runs?per_page=100&page={page}",
        ])
        batch = data.get("check_runs") if isinstance(data, dict) else None
        if batch is None:
            raise RuntimeError("check-runs response has no 'check_runs' array")
        runs.extend(batch)
        if len(batch) < 100:
            return runs
        page += 1


def _base_liveness(base_ref_name: Any) -> str:
    """Vivacite d'une base non-`main` (#19014).

    `main` n'a pas besoin de la mesure. Un `base` absent est ``unreadable``
    -- fail-CLOSED : le gate ne nomme pas un etat qu'il n'a pas lu, et le
    refus generique reste en place. Sinon, la liste ``gh pr list --state all
    --search head:<base>`` tranche, avec le meme vocabulaire que
    ``merge_ready.base_ref_liveness`` : une PR OPEN sur cette tete est
    ``live`` (attendre son merge, puis recibler), tout le reste est ``gone``
    (la PR porteuse est mergee ou fermee : recibler sur `main` et rebaser).
    Une erreur `gh` rend ``unreadable``, jamais un etat devine.
    """
    if not base_ref_name:
        return "unreadable"
    if base_ref_name == CANONICAL_BASE:
        return "main"
    try:
        rows = gh_json([
            "pr", "list", "--repo", REPO, "--state", "all",
            "--search", f"head:{base_ref_name}",
            "--json", "number,state", "--limit", "5",
        ])
    except RuntimeError:
        return "unreadable"
    if not isinstance(rows, list):
        return "unreadable"
    for row in rows:
        if isinstance(row, dict) and str(row.get("state") or "").upper() == "OPEN":
            return "live"
    return "gone"


def _pr_metadata(pr: int) -> dict[str, Any]:
    # Scalar fields come from REST (`repos/.../pulls/N`) -- the whole snapshot
    # bracket no longer touches GraphQL (#17315): the check rollup it used to
    # carry served only the retired legacy fingerprint. Keys keep the exact
    # shape `gh pr view --json` produced, so fingerprints and the identity
    # bracket stay byte-compatible with dossiers stamped before this change.
    row = gh_json(["api", f"repos/{REPO}/pulls/{pr}"])
    if not isinstance(row, dict):
        raise RuntimeError("pull request response is not an object")
    state = row.get("state") or ""
    # Read once: the base feeds both the field and the liveness measure.
    # A REST row without `base` yields None, which `_base_liveness` renders
    # `unreadable` -- the fail-closed half of acceptance #19014.
    base_ref_name = (row.get("base") or {}).get("ref")
    return {
        "number": row.get("number"),
        "title": row.get("title"),
        "body": row.get("body") or "",
        # REST renders state lowercase and folds MERGED into "closed";
        # `gh pr view` rendered uppercase with a distinct MERGED state, and
        # the fingerprint payload hashes this field verbatim.
        "state": "MERGED" if row.get("merged") else state.upper(),
        "isDraft": row.get("draft"),
        "baseRefName": base_ref_name,
        # Rides for the READY refusal only (#19014). NOT in the fingerprint
        # payload, which `_fingerprint_payload` builds from explicit keys --
        # adding this field cannot expire a stamp that says nothing about it.
        # It IS in the stability identity, deliberately: the gate reads it,
        # so a base that goes live->gone while we read must abort the
        # snapshot like any other surface that moved.
        "baseLiveness": _base_liveness(base_ref_name),
        "headRefOid": (row.get("head") or {}).get("sha"),
        # Rides for the frozen-campaign check only (merge_ready reads it via
        # the same shared module). NOT in the fingerprint payload, which uses
        # explicit keys -- adding this field must not change surfaces-sha256.
        "headRefName": (row.get("head") or {}).get("ref"),
        "updatedAt": row.get("updated_at"),
        # #16480 : la queue triera les candidates par anciennete de PR. Meme
        # statut que headRefName -- hors empreinte (cles explicites), donc
        # l'ajouter n'invalide aucun dossier vivant.
        "createdAt": row.get("created_at"),
        # #16480 critere 6 : temps entre l'arrivee du dossier READY et le
        # merge, derive sans stockage. Meme statut que createdAt -- hors
        # empreinte (cles explicites), donc l'ajouter n'invalide aucun
        # dossier vivant. None si le PR n'est pas MERGED (la valeur REST
        # reste None sur les PRs ouverts ou fermes sans merge).
        "mergedAt": row.get("merged_at"),
        "changedFiles": row.get("changed_files"),
        "additions": row.get("additions"),
        "deletions": row.get("deletions"),
    }


def _metadata_identity(data: dict[str, Any]) -> str:
    return json.dumps(
        data, ensure_ascii=False, sort_keys=True, separators=(",", ":")
    )


def load_snapshot(pr: int, *, discussion: dict[str, Any] | None = None) -> dict[str, Any]:
    before = _pr_metadata(pr)
    snapshot = dict(before)
    # #22938 : les surfaces de discussion peuvent venir de la lecture
    # GROUPEE (une passe GraphQL par lot de 8 PRs). La forme rendue est
    # identique a celle des lecteurs REST -- l'empreinte ne bouge pas. Une
    # surface absente du lot (page debordee, PR en erreur dans le lot) est
    # relue par le lecteur par PR, chemin historique.
    prefetched = discussion or {}
    snapshot["comments"] = (
        prefetched["comments"] if "comments" in prefetched
        else _issue_comments(pr)
    )
    snapshot["reviews"] = (
        prefetched["reviews"] if "reviews" in prefetched
        else _reviews(pr)
    )
    snapshot["threads"] = (
        prefetched["threads"] if "threads" in prefetched
        else review_threads(pr)
    )
    # Fetched inside the before/after bracket, keyed on the head read BEFORE
    # it: a push landing during the read moves headRefOid, the second metadata
    # read disagrees, and the snapshot is refused (transient UNKNOWN, the
    # caller retries) rather than pairing the old head's check-runs with the
    # new one. Since #17315 the bracket covers PR scalar fields only -- the
    # rollup that used to carry check state is gone, so a check changing
    # conclusion mid-read is not itself a bracket event; the claim
    # verification below compares against the live check-runs. The B.0 probe
    # (`probe_b0`) is NOT in this bracket: it runs after, and only on a READY
    # dossier. A remark posted between the snapshot and the probe therefore
    # makes the organ contradict a `b0: clear` claim -- a conservative
    # refusal, which a rerun names as a changed discussion surface.
    snapshot["checkRuns"] = _head_check_runs(snapshot["headRefOid"])
    after = _pr_metadata(pr)
    if _metadata_identity(before) != _metadata_identity(after):
        raise RuntimeError("pull request changed while prevalidation snapshot was read")
    return snapshot


def restamp_warning(snapshot: dict[str, Any]) -> str | None:
    """Name the only re-stamp gesture that can pass when a dossier already exists.

    `render_template` counts EVERY comment present, the existing dossier
    included, while the gate counts only the comments BEFORE the dossier it
    reads (`dossier.comment_index`) and fingerprints those. A dossier
    re-stamped by PATCH therefore always lands one comment short of its own
    template: `comments-reviewed is stale: dossier=N+1, live=N`. The gate reads
    the LAST dossier of the pull request, so a NEW comment posted right after
    the template matches exactly. Measured on #18072, #17985 and #18134
    (2026-09-28): three PATCH re-stamps refused, the cause read as rerolling
    checks, which the fingerprint does not cover since #16957.
    """
    for index in range(len(snapshot.get("comments") or []) - 1, -1, -1):
        comment = snapshot["comments"][index]
        dossier, _errors = parse_dossier(
            comment.get("body") or "",
            index,
            _login(comment),
            comment.get("createdAt") or "",
        )
        if dossier is not None:
            return (
                f"a dossier already exists (comment {index + 1} of "
                f"{len(snapshot['comments'])}, by {_login(comment)}): this "
                "template counts it. Re-stamp = POST this block as a NEW "
                "comment, with no other comment in between; never PATCH the "
                "existing dossier, it can never match its own template."
            )
    return None


def render_template(snapshot: dict[str, Any], lane: str = ADJOINT_LANE) -> str:
    """Render the mechanical fields; the emitting lane sets the verdict fields.

    `lane` defaults to the adjoint because it emits most dossiers, but a template
    that hardcoded one lane would hand every other lane a dossier declaring a
    name that is not its own -- and a borrowed name defeats the self-attestation
    refusal in `validate_dossier`. A lane renders its OWN name here.
    """
    fields = (
        ("schema", "1"),
        ("lane", lane),
        ("pr", str(snapshot["number"])),
        ("head", snapshot["headRefOid"]),
        ("complete", "REPLACE_WITH_true"),
        ("body", "REPLACE_WITH_read"),
        ("comments-reviewed", str(len(snapshot.get("comments") or []))),
        ("reviews-reviewed", str(len(snapshot.get("reviews") or []))),
        ("threads-reviewed", str(len(snapshot.get("threads") or []))),
        (
            "threads-unresolved",
            str(sum(
                not thread.get("isResolved", False)
                for thread in snapshot.get("threads") or []
            )),
        ),
        ("surfaces-sha256", surfaces_fingerprint(snapshot)),
        ("diff-files", str(snapshot["changedFiles"])),
        ("diff-additions", str(snapshot["additions"])),
        ("diff-deletions", str(snapshot["deletions"])),
        ("checks", "REPLACE_WITH_latest-wins-green_OR_BLOCKED"),
        ("b0", "REPLACE_WITH_clear_OR_blocked"),
        ("scope", "REPLACE_WITH_pass_OR_fail"),
        ("domain", "REPLACE_WITH_pass_OR_not-applicable_OR_fail"),
        ("verdict", "REPLACE_WITH_READY_OR_BLOCKED"),
        # #18933 -- provenance du verdict : un READY cite l'organe qui l'a
        # derive. Optionnel sur BLOCKED (supprimer les trois lignes ou les
        # remplir), REQUIRED sur READY.
        ("organ", "REPLACE_WITH_check_adjoint_prevalidation.py"),
        (
            "organ-command",
            "REPLACE_WITH_python scripts/check_adjoint_prevalidation.py"
            f" --derive-verdict {snapshot['number']}",
        ),
        ("organ-rc", "REPLACE_WITH_0_OR_3"),
    )
    return "\n".join([START, *(f"{key}: {value}" for key, value in fields), END])


def find_previous_blocked_same_head(
    snapshot: dict[str, Any], current_head: str
) -> tuple[int, Dossier] | None:
    """#19869 -- dossier BLOCKED anterieur a la meme tete, vu par l'emetteur.

    Lit le fil, puis **delegue** a `covered_blocked_dossier` : la recherche
    que l'emetteur emploie pour pre-remplir `supersedes` est litteralement
    celle du gate, pas un miroir qui pourrait en diverger (#19869). La
    position est 1-based (celle que `restamp_warning` affiche deja), pour
    que l'auto-remplissage par `--emit` rime avec le verdict du gate sans
    qu'aucune re-edition soit necessaire.

    Renvoie ``(position, Dossier)`` du dossier BLOCKED anterieur, ou
    ``None`` si rien ne correspond.
    """
    comments = snapshot.get("comments") or []
    dossiers: list[Dossier] = []
    for index, comment in enumerate(comments):
        dossier, _errors = parse_dossier(
            comment.get("body") or "",
            index,
            _login(comment),
            comment.get("createdAt") or "",
        )
        if dossier is not None:
            dossiers.append(dossier)
    covered = covered_blocked_dossier(dossiers, current_head)
    if covered is None:
        return None
    return (covered.comment_index + 1, covered)


def render_emitted_dossier(
    snapshot: dict[str, Any], lane: str = ADJOINT_LANE, probe: Any = None
) -> tuple[str, str, list[str]]:
    """#18933 -- rendre un dossier COMPLET : verdict DERIVE + provenance.

    Le rendu part du template mecanique (``render_template``), remplace la
    ligne ``verdict:`` par le verdict derive par l'organe et insere le bloc
    de provenance (organ / organ-command / organ-rc) avant END. Seuls les
    actes de lecture (complete/body/scope/domain, et le champ bloquant a
    nommer si BLOCKED) restent a remplir par la lane emettrice. Renvoie
    (bloc, verdict, raisons) -- l'emetteur rapporte le rc mesure
    (0 READY / 3 BLOCKED) sans le choisir.

    #19869 -- si le verdict derive est READY et qu'un dossier BLOCKED
    anterieur existe a la meme tete, l'emetteur **DOIT** pre-renseigner
    `supersedes` et `supersedes-why` (cf. `mute_contradictions` l.1307) :
    sans ces deux champs, le gate refuse le dossier pose avec NO-DOSSIER.
    L'auto-texte invite la lane emettrice a le remplacer par une prose
    nommant la preuve qui a change (cf. corps de `supersedes-why`).
    """
    template = render_template(snapshot, lane)
    verdict, reasons = derive_verdict(snapshot, probe)
    organ_rc = EXIT_READY if verdict == VERDICT_READY else EXIT_BLOCKED_WITH_SUBSTANCE
    provenance = {
        "verdict": str(verdict),
        "organ": ORGAN_NAME,
        "organ-command": (
            "python scripts/" f"{ORGAN_NAME} --derive-verdict {snapshot['number']}"
        ),
        "organ-rc": str(organ_rc),
    }
    supersedes_lines: list[str] = []
    if verdict == VERDICT_READY:
        previous = find_previous_blocked_same_head(
            snapshot, snapshot["headRefOid"]
        )
        if previous is not None:
            position, dossier = previous
            supersedes_lines = [
                f"supersedes: {position}",
                (
                    "supersedes-why: auto -- covers BLOCKED dossier from "
                    f"{dossier.author} ({dossier.created_at}) at the same head; "
                    f"re-attestation derived by {ORGAN_NAME} (organ-rc "
                    f"{organ_rc}); replace this line with the proof that "
                    "changed (or the old dossier's error)"
                ),
            ]
    lines = []
    for line in template.split("\n"):
        key = line.split(":", 1)[0] if ":" in line else None
        if key in provenance and line.startswith(key + ":"):
            lines.append(f"{key}: {provenance[key]}")
        else:
            lines.append(line)
    # Insertion des supersedes-* avant END (derniere ligne du template).
    # C'est le contrat `parse_dossier` : tout ce qui est entre START et END
    # est un champ ; placer apres END serait ignore.
    if supersedes_lines and lines and lines[-1].strip() == END:
        lines = lines[:-1] + supersedes_lines + [lines[-1]]
    return "\n".join(lines), verdict, reasons


def main() -> int:
    # Warn-fort + poursuite (pas d'abort) : l'echec BRUYANT est porte par le
    # helper, gh_identity --whoami et detect_shared_login.py ; fermer l'organe
    # sur une lane sans compte machine (#17418 Phase B/C) arreterait les
    # dossiers pendant la transition.
    try:
        gh_identity.pin_gh_token()
    except gh_identity.GhIdentityError as exc:
        print(f"GH-IDENTITY (WARN, poursuite sous compte actif): {exc}", file=sys.stderr)
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "pr", type=int, nargs="?", default=None, help="pull request number"
    )
    parser.add_argument(
        "--queue", type=int, nargs="+", default=None, metavar="PR",
        help="#16480: derive a merge queue for the given pull requests -- "
        "oldest-first JSON, no persistent state. Verdicts per entry: "
        "READY / REVIEW_READY / DWELL_PENDING / BLOCKED / STALE, plus "
        "metrics and an `unknown` list for unreadable pull requests.",
    )
    parser.add_argument(
        "--consume", type=int, default=None, metavar="PR",
        help="#16480: revalidate ONE candidate at instant-T for an exact-head "
        "merge -- refuses any mutation (comment after the dossier, checks "
        "in-flight, DWELL floor not elapsed, unlifted review point). "
        "Exit 0 iff READY.",
    )
    parser.add_argument(
        "--queue-workers", type=int, default=QUEUE_WORKERS_DEFAULT,
        help="#22938: number of pull requests read in parallel "
             f"(default: {QUEUE_WORKERS_DEFAULT}; 1 = the sequential legacy "
             "path, kept for the callers that compare orderings).",
    )
    parser.add_argument(
        "--queue-time-budget", type=float, default=0.0, metavar="SECONDS",
        help="#22938: wall-clock budget for the queue pass. On expiry the "
             "partial queue is returned and the pull requests that were not "
             "read are named in `unknown` (0 = no budget).",
    )
    parser.add_argument(
        "--queue-progress", action="store_true",
        help="#22938: print one JSON line per classified pull request on "
             "stderr -- the payload on stdout stays complete and parseable.",
    )
    parser.add_argument(
        "--stale-after-minutes", type=int, default=STALE_AFTER_MINUTES_DEFAULT,
        help=f"dossier age beyond which a queue entry is STALE "
        f"(default: {STALE_AFTER_MINUTES_DEFAULT})",
    )
    parser.add_argument("--json", action="store_true", help="emit machine-readable output")
    parser.add_argument(
        "--lane",
        default=ADJOINT_LANE,
        choices=sorted(QUALIFYING_LANES),
        help="lane emitting the dossier, for --template (default: the adjoint)",
    )
    parser.add_argument(
        "--fingerprint",
        action="store_true",
        help="print the live discussion fingerprint for a new dossier "
        "(compute it LAST, after every body edit and comment you intend "
        "to write -- any later human surface invalidates it, cf #16931)",
    )
    parser.add_argument(
        "--template",
        action="store_true",
        help="render a complete dossier template from the live snapshot",
    )
    parser.add_argument(
        "--derive-verdict",
        action="store_true",
        help="ORGAN MODE (#18933): derive the verdict from the live "
        "measurements (latest-wins checks + B.0 organ + unresolved threads "
        "+ draft), print it and exit 0 (READY) / 3 (BLOCKED). A READY "
        "dossier cites this command and its rc.",
    )
    parser.add_argument(
        "--emit",
        action="store_true",
        help="render a COMPLETE dossier (#18933): mechanical fields + "
        "verdict DERIVED by the organ + provenance "
        "(organ/organ-command/organ-rc). Only the reading acts "
        "(complete/body/scope/domain) stay for the emitting lane to fill.",
    )
    parser.add_argument(
        "--stack-index",
        action="store_true",
        help="#20251: print the open-PR stack index the stack door reads "
        "(per PR: own commits off main, and the PRs it is a stack top of). "
        "Read-only, no PR argument; exits 2 when the measurement itself "
        "fails, which is the same policy the door applies.",
    )
    args = parser.parse_args()
    if args.stack_index:
        index, incidents = build_stack_index()
        if index is None:
            for incident in incidents:
                print(f"STACK (WARN, mesure incomplete): {incident}",
                      file=sys.stderr)
            return EXIT_UNKNOWN
        payload = {
            "open_prs": len(index),
            "entries": {
                str(n): {
                    "own_commits": len(e.commits),
                    "stack_top_of": _stack_partners(n, index),
                    "reasons": stack_reasons(n, index),
                }
                for n, e in sorted(index.items())
            },
        }
        print(json.dumps(payload, ensure_ascii=False, indent=2))
        return EXIT_READY
    modes = sum(bool(m) for m in (args.pr, args.queue, args.consume))
    if modes != 1:
        parser.error(
            "exactly one of <pr>, --queue <PRs...>, --consume <PR> is required"
        )
    if args.queue is not None:
        def _progress(item: dict[str, Any]) -> None:
            print(json.dumps(item, ensure_ascii=False), file=sys.stderr, flush=True)
        result = build_queue(
            args.queue,
            stale_after_minutes=args.stale_after_minutes,
            workers=max(1, args.queue_workers),
            time_budget_seconds=(
                args.queue_time_budget if args.queue_time_budget > 0 else None
            ),
            progress=_progress if args.queue_progress else None,
        )
        print(json.dumps(result, ensure_ascii=False, indent=2))
        # File partielle = exploitable (les trous sont nommes dans `unknown`) ;
        # seule l'illegibilite TOTALE rend la queue inutilisable.
        return (
            EXIT_UNKNOWN
            if not result["queue"] and result["unknown"]
            else EXIT_READY
        )
    if args.consume is not None:
        consume_metrics: dict[str, Any] = {}
        try:
            item = consume_pr(
                args.consume,
                stale_after_minutes=args.stale_after_minutes,
                metrics_out=consume_metrics,
            )
        except Exception as exc:  # noqa: BLE001 - UNKNOWN, pas un crash
            payload = {
                "pr": args.consume,
                "verdict": "UNKNOWN",
                "error": str(exc)[:300],
            }
            payload.setdefault("metrics", consume_metrics)
            print(json.dumps(payload, ensure_ascii=False, indent=2))
            return EXIT_UNKNOWN
        payload = item.to_json()
        payload["metrics"] = consume_metrics
        print(json.dumps(payload, ensure_ascii=False, indent=2))
        return EXIT_READY if item.verdict == VERDICT_READY else (
            EXIT_NO_DOSSIER
            if item.verdict == VERDICT_BLOCKED and "no dossier" in item.reject_cause
            else EXIT_BLOCKED_WITH_SUBSTANCE
        )
    try:
        snapshot = load_snapshot(args.pr)
        if args.derive_verdict:
            verdict, reasons = derive_verdict(snapshot)
            print(verdict)
            for reason in reasons:
                print(f"- {reason}", file=sys.stderr)
            return (
                EXIT_READY if verdict == VERDICT_READY
                else EXIT_BLOCKED_WITH_SUBSTANCE
            )
        if args.emit:
            block, verdict, reasons = render_emitted_dossier(
                snapshot, args.lane
            )
            print(block)
            for reason in reasons:
                print(f"# derived-blocked: {reason}", file=sys.stderr)
            return (
                EXIT_READY if verdict == VERDICT_READY
                else EXIT_BLOCKED_WITH_SUBSTANCE
            )
        if args.template:
            print(render_template(snapshot, args.lane))
            warning = restamp_warning(snapshot)
            if warning:
                print(f"WARNING: {warning}", file=sys.stderr)
            return 0
        if args.fingerprint:
            print(surfaces_fingerprint(snapshot))
            print(
                "certifies: PR body/title/state/base + issue comments + reviews "
                "+ review threads, as read just now (#16957)",
                file=sys.stderr,
            )
            print(
                "does NOT certify: check-runs. The gate re-verifies the live "
                "latest-wins check conclusions against the dossier's "
                "'checks:' claim at evaluation time and names any "
                "contradicting check. Pre-#16957 stamps that embedded checks "
                "stay acceptable only while that state is unchanged.",
                file=sys.stderr,
            )
            return 0
        verdict, errors, dossier = evaluate_with_dossier(snapshot)
        if not errors:
            verdict, errors, dossier = refute_ready_b0(args.pr, verdict, dossier)
            verdict, errors, dossier = refute_ready_verdict(
                snapshot, verdict, errors, dossier
            )
        if not errors:
            verdict, errors, dossier = recheck_blocked_b0(args.pr, verdict, dossier)
        if not errors:
            verdict, errors, dossier = recheck_blocked_checks(
                snapshot, verdict, dossier
            )
    except (
        RuntimeError,
        KeyError,
        TypeError,
        ValueError,
        OSError,
        UnicodeError,
        json.JSONDecodeError,
    ) as exc:
        errors = [f"UNKNOWN: {exc}"]
        # #17418 Phase A : un rc=2 par rate-limit ne doit plus se lire comme
        # « pas de dossier » (rc=1). La banniere nomme la cause et la
        # remediation — c'est la confusion des deux qui a coute ~3 h de merge.
        if gh_identity.is_rate_limit_error(str(exc)):
            banner = gh_identity.rate_limit_banner(str(exc))
            print(banner, file=sys.stderr)
            errors.append(banner)
        result = {
            "pr": args.pr,
            "ready": False,
            "verdict": "UNKNOWN",
            "errors": errors,
            "stack": stack_measurement_state(),
        }
        print(json.dumps(result, ensure_ascii=False) if args.json else f"UNKNOWN -- {exc}")
        return EXIT_UNKNOWN

    # Veto user sur campagne gelee (#17040) : un dossier READY n'autorise pas
    # a merger une PR gelee. Le veto ne vit sur AUCUNE surface que le dossier
    # couvre -- le gate le lit au moment de se prononcer, via le module
    # partage frozen_campaigns (meme lecteur que merge_ready).
    #
    # Avant #19630 : le gel n'etait evalue que si `verdict == VERDICT_READY`.
    # Une PR sans dossier sortait en `NO-DOSSIER` (rc=1) et le gel n'etait
    # jamais lu, alors qu'il etait detectable depuis le snapshot des la
    # recuperation. Le fix evalue le gel systematiquement (le snapshot est
    # toujours disponible, on l'a sous la main pour le verdict) ; sa
    # detection N'INVERSE PAS le verdict existant (un NO-DOSSIER reste
    # NO-DOSSIER, un BLOCKED reste BLOCKED) mais AJOUTE la mention du gel
    # dans la sortie. Le gel reste bloquant ; il devient lisible. Une lane
    # qui consulte le gate avant de porter une PR au coord voit la verite
    # complete.
    frozen_reason = frozen_umbrella_exclusion(
        snapshot.get("title"),
        snapshot.get("body"),
        snapshot.get("headRefName"),
    )
    ready = verdict == VERDICT_READY and frozen_reason is None
    result = build_result(args.pr, snapshot, verdict, errors, dossier)
    if frozen_reason is not None:
        # Le dossier reste intact et publie : ce que le gate refuse est le
        # MERGE, pas la lecture de la PR -- meme action documentee que rc=3.
        # En mode --json, on enrichit le payload avec le motif sans changer
        # le verdict fonctionnel (un NO-DOSSIER reste NO-DOSSIER cote
        # verdict, mais le champ frozen informe le caller).
        result["frozen"] = frozen_reason
        if verdict == VERDICT_READY:
            result["ready"] = False
            result["verdict"] = "FROZEN"
    # #17315 : le cout de l'invocation est publie avec le verdict -- le
    # compteur distingue les deux buckets (REST core vs GraphQL partage).
    result["api_usage"] = dict(API_USAGE)
    if args.json:
        print(json.dumps(result, ensure_ascii=False))
    elif frozen_reason is not None and verdict == VERDICT_READY:
        print(
            f"FROZEN -- PR #{args.pr} belongs to a frozen campaign "
            f"({frozen_reason}); do not merge, dispatch to the lane author."
        )
    elif frozen_reason is not None:
        # Gel sur NO-DOSSIER ou BLOCKED : on COMPLETE la sortie du verdict
        # fonctionnel avec la mention du gel, sans la remplacer (#19630).
        if verdict == VERDICT_BLOCKED:
            print(
                f"BLOCKED-WITH-SUBSTANCE -- PR #{args.pr} has an intact adjoint dossier at "
                f"{snapshot['headRefOid']} attesting it is NOT mergeable."
            )
            print("  Do not open its surfaces: dispatch from the dossier's stated reason.")
            attested = ", ".join(
                f"{key}={dossier.fields.get(key, '')}" for key, _ in BLOCKING_FIELDS
            )
            blocked = ",".join(blocking_fields(dossier)) or "none named by the contract"
            print(f"  attested reason: {attested} (blocking: {blocked})")
        else:
            print(f"NO-DOSSIER -- PR #{args.pr} is not adjoint-prevalidated")
            for error in errors:
                print(f"  - {error}")
        print(
            f"  note: PR also belongs to a frozen campaign "
            f"({frozen_reason}); do not merge even if a dossier is added later."
        )
    elif ready:
        print(f"READY -- PR #{args.pr} prevalidated by adjoint at {snapshot['headRefOid']}")
        if is_out_of_fleet(snapshot):
            print(
                "  note: hors-flotte PR (claude/* + 'Hors flotte'): no fleet "
                "lane carries it, any qualifying lane is third-party (#17791)"
            )
    elif verdict == VERDICT_BLOCKED:
        print(
            f"BLOCKED-WITH-SUBSTANCE -- PR #{args.pr} has an intact adjoint dossier at "
            f"{snapshot['headRefOid']} attesting it is NOT mergeable."
        )
        print("  Do not open its surfaces: dispatch from the dossier's stated reason.")
        attested = ", ".join(
            f"{key}={dossier.fields.get(key, '')}" for key, _ in BLOCKING_FIELDS
        )
        blocked = ",".join(blocking_fields(dossier)) or "none named by the contract"
        print(f"  attested reason: {attested} (blocking: {blocked})")
    else:
        print(f"NO-DOSSIER -- PR #{args.pr} is not adjoint-prevalidated")
        for error in errors:
            print(f"  - {error}")
    if ready:
        code = EXIT_READY
    elif dossier is not None:
        # Dossier atteste : verdict fonctionnel (READY ou BLOCKED) tient.
        # BLOCKED+gel ou READY+gel -> rc=3 (le gate refuse le MERGE, le
        # gel COMPLETE la sortie). Un NO-DOSSIER+gel garde rc=1 : ce que le
        # gate refuse est le MERGE, pas la lecture de la PR (#19630).
        code = EXIT_BLOCKED_WITH_SUBSTANCE
    else:
        code = EXIT_NO_DOSSIER
    # #17315 : chiffres publies sur stderr (stdout reste le verdict parse par
    # les appelants) -- une lane secretaire peut agreger le cout par invocation.
    print(
        f"API usage: {API_USAGE['rest']} REST, "
        f"{API_USAGE['graphql']} GraphQL operation(s)",
        file=sys.stderr,
    )
    return code


if __name__ == "__main__":
    sys.exit(main())
