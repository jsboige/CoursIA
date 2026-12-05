#!/usr/bin/env python3
"""Review-coverage detector -- the missing ORGAN for issue #11232.

Hermes and the human reviewer (ai-01) read ``reviews[]`` and the three surfaces
of section B.0 of pr-review-discipline.md. None of those gestures detect a
review that is simply *absent*. A PR with zero reviews and zero open reserves
reads green on every visible signal: ``gh pr checks`` 0 failures, 0 pending,
``mergeable: MERGEABLE``, ``reviews[].state`` empty.

Measured firsthand 2026-08-16 on the Lean track, the absence correlates
inversely with the diff size: the two largest PRs of the window
(``#11132`` at 1041 LOC, ``#11210`` at 883 LOC) had **no review at all**,
bot or human, while the 318-LOC ``#11217`` triggered ``second-reviewer``.
The threshold is applied inconsistently by the same reviewer, and the
coverage hole is the larger defect -- this organ targets the hole.

This tool is ADVISORY, never blocking: it cannot block, because the defect
is the absence of a review and the only remedy is to obtain one. On each
sweep it:

  - flags OPEN non-draft PRs (base=main) with ``additions > THRESHOLD`` AND
    no review on EITHER surface -- ``reviews[]`` OR a persona-attributed
    review pass in the issue comments (cf. ``review_pass_in_comments``) ;
  - labels ``large-pr-no-review`` (regular) and posts a one-shot comment
    (marker-guarded, no spam on re-runs) ;
  - removes the label on the next sweep once a review arrives (or the diff
    shrinks below the threshold), so the label is a current-state signal,
    not a sticky one.

Acceptance mirrors the issue body: the signal is the **absence**, not the
content. A check that posted ``rien trouve`` on a PR with no review would
itself be the defect; this one labels the absence.

The classification core (``classify``) is a PURE function -- no network --
so it is unit-tested with fixtures in
``scripts/tests/test_review_coverage.py``. The ``main`` driver wires it to
``gh`` and applies/removes labels and comments idempotently.

Usage::

    python scripts/coordination/review_coverage.py --dry-run        # log only, no labels
    python scripts/coordination/review_coverage.py                  # apply (CI cron)
    python scripts/coordination/review_coverage.py --threshold 200  # override default
    python scripts/coordination/review_coverage.py --label NAME     # override label name

Exit code is always 0 (advisory). The actionable payload is the set of
labeled PRs and their comments, NEVER the green conclusion.

Threshold rationale (cf. docs/reference/review-coverage-threshold.md) :
200 was the threshold Hermes applied to ``#11217`` (318 LOC) per the issue
body table; 300 is a slightly more permissive default that catches ``#11132``
and ``#11210`` without flooding the dashboard. The cron reads it from the
``--threshold`` arg so it can be tuned without a code change.
"""

from __future__ import annotations

import argparse
import json
import re
import subprocess
import sys
from pathlib import Path
from typing import Iterable

# Le motif qui identifie une voix de persona (`[Hermes]`, `[NanoClaw]`) vit
# dans l'organe canonique `check_unaddressed_nits`, deja importe ainsi par
# `audit/nit_lift_authorship.py`. On ne le redefinit PAS : il a ete durci par
# incidents (un tag en backtick est une CITATION, #13030 ; un en-tete en gras
# `**[NanoClaw]**` doit compter, #14503) et une copie locale divergerait en
# silence. Cf. `review_pass_in_comments`.
sys.path.insert(0, str(Path(__file__).resolve().parent))
# #13737 tranche 4 : `check_unaddressed_nits` reste a la racine de scripts/.
sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import check_unaddressed_nits as nits  # noqa: E402

# The label is the *signal* -- a current-state flag the reviewer/coordinator
# reads. Color is red (the absence is a coverage hole, not a failure).
LABEL_DEFAULT = "large-pr-no-review"
LABEL_COLOR = "b60205"
# L'API REST refuse les descriptions > 100 chars (422) : la premiere version
# (189 chars, run 2026-08-29) rendait gh label create muet en echec -- garde
# par test_label_constants_within_github_api_limits.
LABEL_DESC = (
    "PR > seuil sans review (ni bot ni humaine) -- retire quand une review "
    "arrive (#11232)"
)

# Authors whose reviews count as "bot" for this purpose. We do NOT exclude
# bot reviews; the signal is the absence of any review at all, not the
# absence of a human one. Hermes approvals count, so do ours. The intent
# is to surface PRs that *no one* has read.
# (Kept here as a hook for future narrowing, e.g. "human review only" -- not
#  used by classify() today.)
_BOT_AUTHORS: tuple[str, ...] = (
    "app/github-actions",
    "github-actions[bot]",
)

# Marker framing the advisory comment, so re-runs can find and update it.
# Same pattern as pr-gate-missing: idempotent, not a stream of duplicates.
COMMENT_MARKER_START = "<!-- REVIEW-COVERAGE:START -->"
COMMENT_MARKER_END = "<!-- REVIEW-COVERAGE:END -->"
# The REST id of an issue comment, recovered from its html url. See the
# docstring of framed_comments() for why `.comments[].id` cannot be used.
_COMMENT_REST_ID_RE = re.compile(r"#issuecomment-(\d+)\s*$")

# Remediation text. Must name the action (request a review) explicitly and
# say that close/reopen does not help (the diff is what the reviewer has to
# read, not the PR state).
REMEDIATION = (
    "Cette PR depasse le seuil de couverture review (par defaut 300 "
    "additions) et n'a recu **aucune review** -- ni bot, ni humaine.\n\n"
    "Le label ``large-pr-no-review`` est pose par l'organe "
    "[`scripts/coordination/review_coverage.py`](../../scripts/coordination/review_coverage.py) "
    "porte par l'issue #11232. Aucun remede automatique : il faut "
    "**obtenir une review** (Hermes, ai-01, ou review humaine).\n\n"
    "Le label est **retire au balayage suivant** (quotidien) des qu'une "
    "review arrive -- dans ``reviews[]`` ou en commentaire de verdict -- ou "
    "que le diff passe sous le seuil. Fermer/rouvrir la PR ne suffit pas -- "
    "la mesure porte sur le diff, pas sur l'etat de la PR.\n\n"
    "Seuil, historique et exceptions : cf. "
    "[`docs/reference/review-coverage-threshold.md`]"
    "(../../docs/reference/review-coverage-threshold.md)."
)

THRESHOLD_DEFAULT = 300


def review_pass_in_comments(comments: Iterable[dict] | None) -> bool:
    """Une passe de review a-t-elle ete emise en COMMENTAIRE d'issue ?

    Le perimetre ``reviews[]`` seul rendait cet organe aveugle a un mode
    d'emission **structurel** du cluster : une persona emet son verdict en
    commentaire quand elle est contrainte en jetons (verbatim du fil :
    « contrainte token : COMMENT only — opener `jsboige`, cap self-review
    #3219 »). Mesure du 2026-09-15 sur le jeu labellise :

    | PR | passe emise dans le fil | l'organe publiait |
    |---|---|---|
    | #16133 | ``VERDICT: CONCERNS`` + tag, 12:29:47Z | « aucune review » 12:38:21Z |
    | #16145 | ``VERDICT: LGTM`` + tag, 12:31:38Z | « aucune review » 12:38:10Z |

    **Le signal est le TAG, et lui seul** -- motif durci du canon, qui exclut
    la citation en backtick (#13030) et admet l'en-tete en gras (#14503).

    Ce qu'on ne compte PAS, et pourquoi -- chaque exclusion est mesuree :

    - ``nits.classify()`` : cet organe classe les **reserves**, pas les
      passes. Sur ces deux memes corps : ``VERDICT: CONCERNS`` ->
      ``BOT-CONCERN`` mais ``VERDICT: LGTM`` -> ``None``. Un predicat bati
      dessus fermerait #16133 en laissant #16145 faux -- le defaut meme que
      ce correctif ferme, deplace sur la surface des approbations ;
    - le **login** alias de persona, seul : sur les 121 PR ouvertes du
      2026-09-15, ``clusterManager-Myia`` a commente 10 fois -- 9 passes
      portant le tag, et 1 sans tag qui est une **levee**
      (``#15795`` : « Levee a la tete exacte ... -- review 5202580554 »).
      Ce n'est pas une passe. Honnetement : sur ce corpus les deux predicats
      rendent le **meme** verdict (cette levee tombe sur une PR sous le
      seuil), donc le login seul ne coute rien **aujourd'hui** -- mais la
      classe non taggee existe et n'est pas une revue, et le jour ou une
      telle levee tombe sur une PR large non revue, le login la declarerait
      **couverte** : le trou de #11232 rendu invisible. Le canon demande le
      marqueur, le login n'etant qu'un conjoint (#13316 : sans marqueur, un
      login partage ne prouve pas qu'on a relu) ;
    - notre **propre** commentaire, reconnu a ses marqueurs. Sans cette
      garde, le jour ou le texte de remediation nommerait un tag entre
      crochets, l'organe se reconnaitrait comme revu et ne poserait plus
      jamais son label -- une auto-desactivation silencieuse.

    ``comments`` : entree de ``gh pr list --json comments`` (``body`` lu seul).
    ``None`` (projection anterieure, fixture) = pas de commentaires, jamais
    une exception.
    """
    for comment in comments or []:
        body = comment.get("body") or ""
        if COMMENT_MARKER_START in body:
            continue  # le notre -- ne s'auto-exempte jamais
        if nits._PERSONA_MARKERS_RE.search(body):
            return True
    return False


def classify(pr: dict, threshold: int = THRESHOLD_DEFAULT) -> str:
    """Classify a PR (as returned by ``gh pr view --json ...``).

    Returns one of:
      - ``"flag"``     : PR exceeds threshold AND has no review (any author,
                         on either surface -- ``reviews[]`` or a
                         persona-attributed review pass in the comments)
      - ``"clear"``    : PR is below threshold OR has at least one review
      - ``"skip_draft"``: PR is draft (excluded by design)
      - ``"skip_base"`` : PR base is not ``main`` (excluded by design)

    The order of checks matters: a draft is a draft even if it is large.
    The PR is in the ``clear`` class the moment any condition that would
    lift the flag holds (review present, or below threshold).
    """
    # Skips first -- they are not just "no flag", they are "out of scope".
    if pr.get("isDraft"):
        return "skip_draft"
    base_ref = (pr.get("baseRefName") or "").strip()
    if base_ref and base_ref != "main":
        return "skip_base"

    additions = pr.get("additions", 0) or 0
    reviews = pr.get("reviews") or []
    if additions < threshold:
        return "clear"
    if len(reviews) > 0:
        return "clear"
    if review_pass_in_comments(pr.get("comments")):
        return "clear"
    return "flag"


def fetch_open_prs(threshold: int) -> list[dict]:
    """Fetch OPEN non-draft PRs as the minimum JSON the classifier needs.

    Why minimum JSON: ``gh pr list`` on a 800-PR repo with full payloads
    is slow and noisy. The classifier reads only ``number``, ``title``,
    ``isDraft``, ``baseRefName``, ``additions``, ``reviews``, ``comments``.
    We use ``--jq`` to project server-side and skip the rest.

    ``comments`` joined the projection with the second review surface
    (#16284). Its cost is measured, not assumed: on 121 open PRs the sweep
    went 4.7 s / 466 Ko -> 11.7 s / 1.67 Mo, once a day, on an advisory cron.
    The alternative (a second, per-candidate fetch) trades a bounded constant
    for a re-classify dance; the union belongs in ONE place, ``classify``.
    """
    cmd = [
        "gh", "pr", "list",
        "--state", "open",
        "--base", "main",
        "--json", "number,title,isDraft,baseRefName,additions,reviews,author,url,comments,isCrossRepository",
        "--limit", "300",
    ]
    out = subprocess.run(cmd, capture_output=True, text=True, encoding="utf-8", errors="replace", check=True)
    return json.loads(out.stdout)


def has_label(pr_number: int, label: str) -> bool:
    """Return True iff the PR currently carries ``label`` (idempotent core)."""
    out = subprocess.run(
        ["gh", "pr", "view", str(pr_number), "--json", "labels",
         "--jq", f'[.labels[] | select(.name == "{label}")] | length'],
        capture_output=True, text=True, encoding="utf-8", errors="replace", check=True,
    )
    return out.stdout.strip() == "1"


def add_label(pr_number: int, label: str) -> None:
    """Create the label if missing, then add it. Both steps are idempotent.

    La creation echoue BRUYAMMENT (check=True) : le run 2026-08-29 l'a vue
    echouer en silence (422 description > 100 chars), puis gh pr edit
    echouer sur label absent -- un sweep vert dont le payload ne s'applique
    jamais est exactement le defaut que #11232 decrit, pas un etat sain.
    """
    subprocess.run(
        ["gh", "label", "create", label,
         "--color", LABEL_COLOR, "--description", LABEL_DESC,
         "--force"],
        capture_output=True, text=True, encoding="utf-8", errors="replace", check=True,
    )
    subprocess.run(
        ["gh", "pr", "edit", str(pr_number), "--add-label", label],
        capture_output=True, text=True, encoding="utf-8", errors="replace", check=True,
    )


def remove_label(pr_number: int, label: str) -> None:
    """Idempotent -- if the label is not on the PR, this is a no-op.

    ``check=True`` : le no-op idempotent est un **200** de l'API, pas une
    exception ; un code de sortie non nul est donc toujours un vrai echec.
    Sans lui, l'appelant ne pouvait pas le distinguer (#22758 point 4) :
    son ``except subprocess.CalledProcessError`` etait du code mort, et la
    PR restait comptee « cleared » avec son label toujours pose.
    """
    subprocess.run(
        ["gh", "pr", "edit", str(pr_number), "--remove-label", label],
        capture_output=True, text=True, encoding="utf-8", errors="replace",
        check=True,
    )


def framed_comments(pr_number: int) -> list[tuple[str | None, str]]:
    """Return ``[(rest_id, body)]`` for the comments carrying BOTH markers.

    Two traps live on this path, and both fail *silently* -- which is why
    the lookup is a named function with its own fixtures rather than three
    lines inlined in :func:`upsert_comment`.

    1. **The body is raw text, not JSON.** ``gh pr view --json comments
       --jq '.comments[].body'`` prints each body as multi-line plain text
       (verified: ``| cat -A`` shows real newlines, no escaping). Splitting
       that on ``\\n`` and asking whether a *single line* holds both markers
       can never be true of a framed comment -- START and END are on
       different lines by construction. The detection therefore returned
       empty forever: the "idempotent by content" no-op never fired, the
       delete loop never ran, and each daily sweep would have posted one
       more comment per flagged PR. We ask for a JSON array instead, so a
       body stays one value whatever it contains.

    2. **``id`` is a GraphQL node id, the delete path is REST.**
       ``.comments[].id`` yields ``IC_kwDOH2Odns8AAAABPNf6UA`` while
       ``DELETE /repos/{owner}/{repo}/issues/comments/{id}`` wants the
       numeric id. Verified non-destructively with a GET on the same path:
       node id -> ``HTTP 404``, numeric id -> the comment. So even once (1)
       is fixed, deleting by ``id`` would 404 -- and with no ``check`` on
       that subprocess, it would 404 without a word. The numeric id is
       carried by the comment ``url`` (``...#issuecomment-<n>``).

    A comment whose url cannot be parsed is returned with ``None`` as its
    id: it still counts for the content comparison, and
    :func:`upsert_comment` reports it rather than dropping it.
    """
    out = subprocess.run(
        ["gh", "pr", "view", str(pr_number), "--json", "comments",
         "--jq", "[.comments[] | {url, body}]"],
        capture_output=True, text=True, encoding="utf-8", errors="replace", check=True,
    )
    try:
        items = json.loads(out.stdout or "[]")
    except json.JSONDecodeError:
        return []
    found: list[tuple[str | None, str]] = []
    for c in items:
        body = c.get("body") or ""
        if COMMENT_MARKER_START not in body or COMMENT_MARKER_END not in body:
            continue  # not ours -- user comments are never touched
        m = _COMMENT_REST_ID_RE.search(c.get("url") or "")
        found.append((m.group(1) if m else None, body))
    return found


def upsert_comment(pr_number: int, body: str) -> list[str]:
    """Post or update the marker-framed comment. No-op if the body matches.

    An existing comment with the same markers is replaced wholesale; one
    without them is left alone (we do not touch user comments). A re-run
    posting the exact same body is a no-op (idempotent by content, not just
    by marker).

    Returns the list of *warnings* -- stale comments we failed to delete.
    They are surfaced through the sweep's ``errors`` rather than raised: the
    check is ADVISORY and must never block, but a delete that fails has to
    be visible or the comment count creeps back up without a signal.
    """
    existing = framed_comments(pr_number)
    framed = f"{COMMENT_MARKER_START}\n{body}\n{COMMENT_MARKER_END}"
    if len(existing) == 1 and existing[0][1].strip() == framed.strip():
        return []  # exactly one, identical -> nothing to do
    warnings: list[str] = []
    for cid, _ in existing:
        if cid is None:
            warnings.append(f"#{pr_number}: framed comment with unparsable url, not deleted")
            continue
        res = subprocess.run(
            ["gh", "api", f"repos/{{owner}}/{{repo}}/issues/comments/{cid}", "-X", "DELETE"],
            capture_output=True, text=True, encoding="utf-8", errors="replace",
        )
        if res.returncode != 0:
            warnings.append(f"#{pr_number}: delete of comment {cid} failed: "
                            f"{res.stderr.strip()[:120]}")
    subprocess.run(
        ["gh", "pr", "comment", str(pr_number), "--body", framed],
        capture_output=True, text=True, encoding="utf-8", errors="replace", check=True,
    )
    return warnings


def sweep(threshold: int, dry_run: bool, label: str) -> dict:
    """Run one sweep and return counts (for the dashboard / test fixtures)."""
    prs = fetch_open_prs(threshold)
    skipped_fork = [pr["number"] for pr in prs if pr.get("isCrossRepository")]
    prs = [pr for pr in prs if not pr.get("isCrossRepository")]
    flagged, cleared, skipped_draft, skipped_base = [], [], [], []
    errors: list[str] = []
    for pr in prs:
        verdict = classify(pr, threshold=threshold)
        if verdict == "skip_draft":
            skipped_draft.append(pr["number"])
            continue
        if verdict == "skip_base":
            skipped_base.append(pr["number"])
            continue
        if verdict == "flag":
            flagged.append(pr["number"])
            if not dry_run:
                try:
                    add_label(pr["number"], label)
                    errors.extend(upsert_comment(pr["number"], REMEDIATION))
                except subprocess.CalledProcessError as e:
                    errors.append(f"#{pr['number']}: {e}")
        elif verdict == "clear":
            # `cleared` ne nomme que les PR dont le label est REELLEMENT
            # absent a la sortie du tour : l'ajouter avant l'ecriture faisait
            # rapporter « cleared » une PR dont le retrait avait echoue
            # (#22758 point 4).
            if dry_run or not has_label(pr["number"], label):
                cleared.append(pr["number"])
            else:
                try:
                    remove_label(pr["number"], label)
                except subprocess.CalledProcessError as e:
                    errors.append(f"#{pr['number']} (remove): {e}")
                else:
                    cleared.append(pr["number"])
    return {
        "threshold": threshold,
        "dry_run": dry_run,
        "flagged": flagged,
        "cleared": cleared,
        "skipped_fork": len(skipped_fork),
        "skipped_fork_numbers": skipped_fork,
        "skipped_draft": skipped_draft,
        "skipped_base": skipped_base,
        "errors": errors,
    }


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--dry-run", action="store_true",
                        help="log only, do not apply labels or comments")
    parser.add_argument("--threshold", type=int, default=THRESHOLD_DEFAULT,
                        help=f"additions threshold (default {THRESHOLD_DEFAULT})")
    parser.add_argument("--label", default=LABEL_DEFAULT,
                        help=f"label name (default {LABEL_DEFAULT!r})")
    args = parser.parse_args(argv)

    result = sweep(args.threshold, args.dry_run, args.label)
    print(json.dumps(result, indent=2, ensure_ascii=False))
    # Always exit 0 -- advisory. The actionable payload is the labels/comments,
    # NEVER the green conclusion (cf. docstring & issue #11232).
    return 0


if __name__ == "__main__":
    sys.exit(main())
