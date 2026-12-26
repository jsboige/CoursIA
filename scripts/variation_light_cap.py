#!/usr/bin/env python3
"""Detect G-VAR-2 cap-reached: a LIGHT PR merged past the lane's daily budget.

G-VAR-2 (variation-protocol.md) caps the protocol at **max(1, lane grains
merged today // 3) LIGHT PRs per lane per day, all LIGHT sub-categories
confounded** (guard, doc, refs, ... share a single budget). The cap is a
RATIO, not a flat one-per-day: see `light_budget()` below and the rationale
block above it. It is the only gate of the protocol that is **cross-PR** -- it
needs to know what the lane has ALREADY merged today -- so until now it was
counted by hand by the coordinator, who merged a 2nd LIGHT twice in one cycle
(issue #8964: measured firsthand on the 2026-07-30 wave). This tool makes the
fact VISIBLE (advisory, exit 0), it does not block.

La COUPE DE MESURE -- la lecture du tag `Grain:`, la canonicalisation
des genres, le tally de la lane-journée, les séries de genres LIGHT,
la corroboration par les chemins du diff et le bilan des signaux --
vit dans `scripts/variation_signals.py`, un module PUR. Cet organe
garde la MESURE (la lecture du jeu de la journée, le rattrapage
`gh pr view --json files`), les COMMANDES CLI et les ÉCRITURES ; il
ne décide plus. Les noms sont RELUS depuis ce module : le
comportement observable ne change pas.

Input: a JSON array of the day's merged PRs, each `{number, body, mergedAt,
baseRefName, ...}`, produced by:

    gh pr list --state merged --search 'merged:<YYYY-MM-DD>' --limit 500 \
        --json number,body,mergedAt,labels,files,baseRefName

`baseRefName` est **obligatoire** depuis #18940 : sans lui, les PRs empilees
sur une branche de feature seraient comptées dans le budget G-VAR-2 de la
lane. Les producteurs anterieurs au fix restent charges tels quels (filtre
retrocompatible) ; le contrat d'entrée est en `scripts/ci/variation_base_main.py`.

Modes
-----
  --replay <file>      Acceptance-test mode (#8964): for every LIGHT PR in the
                       dataset, report whether it is cap-reached (a LIGHT of the
                       same lane merged EARLIER today). Prints a table + a JSON
                       summary on stdout. The replay over the 2026-07-30 wave
                       must flag #8951 (2nd LIGHT of myia-po-2023:CoursIA) and
                       NOT flag #8909 / #8910 / #8913 (each the 1st LIGHT of its
                       lane).

  --check-pr <N>       CI mode (the current PR): report whether PR <N> would be
                       cap-reached given the already-merged PRs in <file>.
                       Consumes BOTH cap axes as a single source (#10480): the
                       TIER cap (declared/effective LIGHT count) AND the GENRE
                       cap (LIGHT-genre count, regardless of declared tier). A
                       MED/readme can therefore be `cap_reached` even though its
                       declared tier never spends the TIER budget -- closing the
                       bypass where --check-pr returned `false` while
                       --genre-signals returned `CAP-EXCEEDED-BY-GENRE` on the
                       same lane-day. Emits `cap_reached` (the union, when the
                       candidate carries the LIGHT-genre motif, #10341),
                       `tier_cap_reached`, `cap_exceeded_by_genre`, `lane`,
                       `consumed_by`, `budget_spent_by` (#14899: a ready-made
                       citation of the grain(s) that spent the budget -- the
                       merged LIGHT for the TIER axis, the merged light-genre
                       grains for the GENRE axis -- so the guard's message
                       never falls back to naming nothing), and a
                       `counts: "tier+genre"` disclosure.

Parsing
-------
Bodies are read as FULL TEXT, never line-by-line. The line-by-line bug measured
hand counted "18/38 untagged" when the true figure was "2/38": the tag is often
on the 2nd+ line of a multi-line body, and a per-line scan misses it (#8964).

Agnostic to separator and case (#8938): the three shapes observed in the wild
all parse identically after markdown noise is stripped --

    Grain: LIGHT/guard -- lane myia-po-2023:CoursIA      (em-dash)
    **Grain:** LIGHT/guard - lane myia-ai-01:CoursIA     (bold, hyphen)
    `Grain: LIGHT/refs` . **Lane:** myia-po-2024:CoursIA-2  (backticks, middot)

Exit 0 always (advisory).
"""


from __future__ import annotations

import argparse

# Filtre ``--base main`` partage (#18940) : elimine les PRs empilees sur
# une branche de feature du comptage G-VAR-2. Voir scripts/ci/variation_base_main.py
# pour la justification et le controle positif (#18910).
try:
    from variation_base_main import filter_base_main as _filter_base_main
except ImportError:
    # Fallback : un no-op (la liste est conservee telle quelle). Les anciens
    # contextes d'execution ou le module n'est pas sur sys.path continuent
    # de fonctionner -- mais le filet de comptage reste present.
    def _filter_base_main(merged_prs, *, warn=None):  # type: ignore[no-redef]
        return list(merged_prs)
import json
import shlex
import subprocess
import sys
from pathlib import Path



# #26364 (tranche T7) : la COUPE DE MESURE des signaux de variation sort
# dans un module PUR (`scripts/variation_signals.py`) : la lecture du tag
# `Grain:`, la canonicalisation des genres, le tally de la lane-journée, les
# séries de genres LIGHT, la corroboration par les chemins du diff, les trois
# axes d'adjacence (veine / chaîne `prev:` / défaut de lane) et le bilan des
# signaux. L'organe garde la MESURE (la lecture du fichier de jeu, le
# rattrapage `gh pr view --json files`), les COMMANDES CLI et les ÉCRITURES ;
# il ne décide plus.
#
# Ces ALIAS gardent les noms historiques pour les consommateurs existants
# (`from variation_light_cap import canonicalize_genre`, cf.
# `scripts/pick_idle_grain.py` et `scripts/ci/variation_adjacency_guard.py`) :
# ce sont des POINTEURS vers le module pur, pas une décision de l'organe.
try:
    import variation_signals as signals
except ImportError:  # même shim que le lecteur partage (tests hors scripts/)
    sys.path.insert(0, str(Path(__file__).resolve().parent))
    import variation_signals as signals

parse_grain = signals.parse_grain
label_names = signals.label_names
extract_vein_key = signals.extract_vein_key
effective_tier = signals.effective_tier
light_budget = signals.light_budget
canonicalize_genre = signals.canonicalize_genre
genre_counts_light = signals.genre_counts_light
genre_resolves = signals.genre_resolves
effective_genre = signals.effective_genre
lane_genre_tally = signals.lane_genre_tally
genre_runs = signals.genre_runs
vein_runs = signals.vein_runs
prev_chain_runs = signals.prev_chain_runs
prev_lane_mismatches = signals.prev_lane_mismatches
run_exception_status = signals.run_exception_status
compute_signals = signals.compute_signals

#: Les noms PRIVÉS restent accessibles depuis l'organe (`_genre_from_paths`,
#: `_GENRE_ALIASES` -- ils sont consultés par les tests) : ils sont RELUS
#: du module pur, pas reecrits.
_lane_of = signals.lane_of
_candidate_record = signals.candidate_records
_pr_file_paths = signals.pr_file_paths
_genre_from_paths = signals.genre_from_paths

#: La nomenclature et la table d'aliases, RELUES du module pur -- c'est lui
#: qui décide du genre canonique.
GENRES = signals.GENRES
LIGHT_GENRES = signals.LIGHT_GENRES
GENRE_UNKNOWN_KEY = signals.GENRE_UNKNOWN_KEY
_GENRE_ALIASES = signals.GENRE_ALIASES


# --- mesure du jour --------------------------------------------------------

# L'organe garde la MESURE : la lecture du fichier de labels écrit par le
# workflow, l'attribution des PRs à leur lane, le COMPTE du budget LIGHT et le
# replay de la journée. La COUPE (canonicalisation des genres, tally, séries,
# corroboration par les chemins du diff, axes d'adjacence, bilan des signaux)
# vit dans `scripts/variation_signals.py`, qui est PUR.


def load_labels_file(path: Path) -> list[str]:
    """Load the current PR's labels from a JSON file written by the CI workflow.

    The workflow writes ``gh pr view --json labels`` output, which is the
    OBJECT ``{"labels": [{name,...}]}`` -- not a bare array (#9971). ``gh pr
    list`` returns a bare array of PR objects (each carrying ``.labels``), and
    a hand-written file may hold a bare ``[{...}]`` or ``["str"]``. Accept all
    three shapes so the verdict never depends on which ``gh`` subcommand fed
    the file: previously the object form was double-wrapped into
    ``{"labels": {"labels": [...]}}`` and ``label_names`` iterated only the key
    string ``"labels"``, silently dropping every real label.
    """
    if path.exists() and path.read_text(encoding="utf-8").strip():
        try:
            raw = json.loads(path.read_text(encoding="utf-8"))
        except json.JSONDecodeError:
            raw = []
    else:
        # Tolerate a missing/empty file (treat as no labels) rather than crash:
        # the CI workflow always writes valid JSON (`gh pr view` or a `printf
        # '[]'` fallback), but a manual invocation should not hard-fail.
        raw = []
    if isinstance(raw, dict):
        raw = raw.get("labels") or []
    return label_names({"labels": raw})




def unattributed(merged_prs: list[dict]) -> list[dict]:
    """PRs the organ could NOT attribute to any lane (no readable `Grain:` tag).

    These are invisible to every count above: absent from each lane's
    numerator AND denominator. That is the right arithmetic -- guessing a lane
    would be worse -- but it must never be reported as a clean day. An audit
    that says `cap-reached: 0` over a set where most PRs landed here has
    measured nothing; the summary prints this count so the two cannot be
    confused (#9465).
    """
    return [pr for pr in merged_prs if _lane_of(pr) is None]


# --- cap logic -------------------------------------------------------------

# G-VAR-2 est un RATIO, pas un plafond absolu : `max(1, grains // 3)` -- le
# budget lui-même est décidé par le module pur (`light_budget`), l'organe
# compte les grains de la lane et applique le ratio.


def lane_grains(merged_prs: list[dict], target_lane: str) -> list[dict]:
    """Every merged PR attributed to `target_lane`, ANY tier.

    This is the ratio's denominator: DEEP and MED grains are what EARN the
    LIGHT budget, so they must be counted, not just the LIGHTs.
    """
    return [pr for pr in merged_prs if _lane_of(pr) == target_lane]


def lane_lights(merged_prs: list[dict], target_lane: str) -> list[dict]:
    """Merged PRs of `target_lane` whose EFFECTIVE tier is LIGHT (#8970).

    A declared LIGHT re-qualified up to MED does NOT spend the budget; a
    declared DEEP re-qualified down to LIGHT DOES.
    """
    out = []
    for pr in merged_prs:
        if _lane_of(pr) != target_lane:
            continue
        if effective_tier(pr.get("body", ""), label_names(pr)) != "LIGHT":
            continue
        out.append(pr)
    return out


def light_cap_status(merged_prs: list[dict], target_lane: str) -> dict:
    """Given the day's ALREADY-MERGED PRs, would a NEW LIGHT of `target_lane`
    exceed its budget?

    CI semantics: the current PR is OPEN (not yet merged), so it is NOT in
    `merged_prs`. It is nonetheless counted in the denominator (`+ 1`): the
    candidate is itself a grain of the day. Counting it is deliberately
    conservative early in the day -- it stops a lane front-loading LIGHTs at
    02:00 against a throughput it has not produced yet.

    Returns {cap_reached, budget, spent, lane_grains, consumed_by} where
    consumed_by is the earliest merged LIGHT of the lane (kept for the
    workflow's message), or None.
    """
    grains = lane_grains(merged_prs, target_lane)
    lights = lane_lights(merged_prs, target_lane)
    budget = light_budget(len(grains) + 1)  # +1 = the open candidate
    lights.sort(key=lambda p: p.get("mergedAt", ""))
    reached = len(lights) >= budget
    first = lights[0] if lights else None
    return {
        "cap_reached": reached,
        "budget": budget,
        "spent": len(lights),
        "lane_grains": len(grains) + 1,
        "consumed_by": (
            {"number": first.get("number"), "mergedAt": first.get("mergedAt")}
            if reached and first else None
        ),
    }


def replay(merged_prs: list[dict]) -> list[dict]:
    """For every LIGHT PR in the set, decide cap_reached against the FULL set.

    The day is over here (audit path), so each lane's denominator is KNOWN:
    its budget is `max(1, lane_grains // 3)` over the whole set. The k-th LIGHT
    of a lane (chronological, 1-based) is cap-reached iff `k > budget`. Under a
    budget of 1 this reduces exactly to the old rule -- the first LIGHT of each
    lane is never flagged.

    Returns the list sorted by mergedAt (chronological replay).
    """
    # denominator per lane: ALL attributed grains, any tier (they earn budget)
    grains_by_lane: dict[str, int] = {}
    for pr in merged_prs:
        lane = _lane_of(pr)
        if lane:
            grains_by_lane[lane] = grains_by_lane.get(lane, 0) + 1

    lights = []
    for pr in merged_prs:
        lane = _lane_of(pr)
        if not lane:
            continue
        if effective_tier(pr.get("body", ""), label_names(pr)) != "LIGHT":
            continue
        lights.append({**pr, "_tier": "LIGHT", "_lane": lane})
    lights.sort(key=lambda p: p.get("mergedAt", ""))

    # one pass: per lane, the k-th LIGHT spends the k-th unit of budget
    spent: dict[str, list[int]] = {}
    out = []
    for pr in lights:
        lane = pr["_lane"]
        budget = light_budget(grains_by_lane.get(lane, 0))
        prior = spent.setdefault(lane, [])
        cap = len(prior) >= budget
        out.append({
            "number": pr.get("number"),
            "lane": lane,
            "mergedAt": pr.get("mergedAt"),
            "cap_reached": cap,
            "budget": budget,
            "lane_grains": grains_by_lane.get(lane, 0),
            # the LIGHT that spent the last budget unit, for the message
            "consumed_by": prior[-1] if cap and prior else None,
        })
        if not cap:
            prior.append(pr.get("number"))
    return out




def collect_files_by_pr(
    merged_prs: list[dict],
    numbers: set[int],
    fetch_missing: bool = True,
) -> dict[int, set[str]]:
    """Files-by-PR map for `numbers`, bounded to the run members (#14357).

    Embedded `files` first (the producer includes them since #14357);
    PRs of `numbers` whose record carries none are lazily fetched via
    `gh pr view <n> --json files` when `fetch_missing` -- ONE call per
    PR, only ever invoked for the members of a count >= 2 run (a
    handful), never for the whole day set. A fetch that fails (no gh, no
    network, timeout) leaves the PR ABSENT from the map: unreadable !=
    exempt, the fail-CLOSED posture of #13475 applied to the exception.
    """
    out, missing = signals.embedded_files_by_pr(merged_prs, numbers)
    if fetch_missing:
        for n in missing:
            try:
                res = subprocess.run(
                    ["gh", "pr", "view", str(n), "--json", "files", "--jq",
                     "[.files[].path]"],
                    capture_output=True, text=True, timeout=20,
                    encoding="utf-8", errors="replace",
                )
                paths = set(json.loads(res.stdout)) if res.returncode == 0 else None
            except (OSError, subprocess.TimeoutExpired, json.JSONDecodeError):
                paths = None
            if paths is not None:
                out[n] = paths
    return out


# Picker-call helper (#11343 tranche 2, amendement ai-01 2026-08-16T22:53Z) :
# when VEINE-RUN trips, the cap is no longer advisory. The lane must
# DRAW the next grain from `pick_idle_grain.py`, the same posture as
# `queue vide` -- the picker knows the 300-deep pool, the 30-issue gh
# truncation, and does not bias by family. The function returns the
# shell command string to run, or None when no vein is over the cap.
# `vein` is one entry of `vein_runs()`: `{vein_key, count, numbers}`.
def picker_command_for_vein(
    vein: dict,
    lane: str,
    vein_cap: int = 2,
) -> str | None:
    """Return the `pick_idle_grain.py` shell command for a tripped vein.

    The command shape is fixed by the picker CLI (`--lane` mandatory,
    `--prev-genre` optional but recommended after a vein -- the lane has
    just spent its budget on one genre of work and the picker should
    lean away from it). We pass `--prev-genre tooling` as the SAFE
    default: when the actual genre of the contributing PRs is
    unknown to this function (it usually is, the picker-call happens
    on the *next* grain, not the contributing ones), `tooling` is
    the lightest penalty in the picker's urn -- it does not block
    any genre, only de-prioritises tooling, which is what we want
    when a tooling-vein is what's tripping.

    Returns None when the vein is below the cap (defensive: callers
    should filter on `count >= vein_cap` first; the function refuses
    to print a picker command for a non-tripped vein).
    """
    if vein.get("count", 0) < vein_cap:
        return None
    return (
        f"python scripts/pick_idle_grain.py "
        f"--lane {shlex.quote(lane)} "
        f"--prev-genre tooling"
    )




# --- CLI -------------------------------------------------------------------

# `gh pr list` pagine a 30 par defaut et ne le dit pas. Un dataset de
# *exactement* 30 PRs est donc presque toujours une page tronquee, pas une
# journee a 30 merges -- et la troncature attaque le DENOMINATEUR du ratio
# G-VAR-2 : lane_grains sous-compte, `max(1, n // 3)` retombe sur son plancher
# de 1, et l'organe accuse de CAP-EXCEEDED la lane la plus productive du jour
# (exactement l'inverse de ce que le ratio existe pour proteger). Constate le
# 2026-08-10 sur #10328 : 60 PRs mergees, l'organe en voyait 30, la lane
# `myia-po-2024:CoursIA` comptait 11 grains vus comme <=2 -> cap=1, faux
# positif. Le correctif est le `--limit` cote workflow ; ce tell existe pour
# que la PROCHAINE copie de l'idiome ne puisse pas le reintroduire en silence.
_GH_DEFAULT_PAGE = 30


class CapInputError(Exception):
    """The merged-PR replay file is absent, unreadable, or not a JSON array.

    #14849: this is an UNKNOWN verdict, never a permissive False. Pre-fix,
    _load crashed (or sys.exit'd) before any JSON hit stdout, the workflow's
    `|| echo "False"` reader turned the crash into "cap not reached", and a
    LIGHT over budget was silently re-authorized. Raising lets main() emit
    {"cap_reached": null, "verdict": "unknown"} so the workflow can warn and
    leave labels untouched instead of guessing.
    """


def _files_map_for_runs(merged: list[dict], lane: str, fetch: bool) -> dict[int, set[str]]:
    """#14357 CLI backfill: files map for the members of count >= 2 runs only.

    Bounded by construction -- `collect_files_by_pr` never sees a number
    outside a flagged run, so the `gh pr view` backfill is a handful of
    calls on a lane-day that actually trips G-VAR-3, zero otherwise.
    """
    runs = [r for r in genre_runs(merged, lane) if r["count"] >= 2]
    if not runs:
        return {}
    need = {m["number"] for r in runs for m in r["members"]}
    return collect_files_by_pr(merged, need, fetch_missing=fetch)


def _load(path: str, raw_count: int | None = None) -> list[dict]:
    try:
        text = Path(path).read_text(encoding="utf-8")
    except OSError as e:
        raise CapInputError(f"replay file absent/unreadable: {path} ({e})") from e
    try:
        data = json.loads(text)
    except json.JSONDecodeError as e:
        raise CapInputError(f"replay file is not valid JSON: {path} ({e})") from e
    if not isinstance(data, list):
        raise CapInputError(
            f"--replay/--check-pr expects a JSON array, got {type(data).__name__}"
        )
    # #27012 (R1) : le compte BRUT decide l'alerte de troncature. Le filtre
    # --base main (#18940) retire les PRs empilees APRES ce compte ; decider
    # l'alerte sur la liste FILTREE la faisait taire des qu'une page pleine de
    # 30 contenait une PR empilee (28 entrees filtrees -> plus d'alerte,
    # troncature silencieuse). Le producteur qui filtre lui-meme (jq) passe
    # `--raw-count` pour que l'organe decide sur le meme nombre.
    brut = len(data) if raw_count is None else int(raw_count)
    # Filtre --base main (#18940) : elimine les PRs empilees du comptage
    # G-VAR-2. Voir scripts/ci/variation_base_main.py pour le contrat et
    # le controle positif #18910 (PR empilee sur test/18775-...).
    data = _filter_base_main(data, warn=lambda m: print(m, file=sys.stderr))
    if brut == _GH_DEFAULT_PAGE:
        reste = (
            f" ({len(data)} entrees apres le filtre --base main.)"
            if len(data) != brut
            else ""
        )
        print(
            f"AVERTISSEMENT: le jeu BRUT fait exactement {_GH_DEFAULT_PAGE} "
            "entrees = la taille de page par defaut de `gh pr list`. Si le "
            "producteur du dataset n'a pas passe --limit, le set est TRONQUE : "
            "le denominateur de G-VAR-2 sous-compte et le cap retombe a son "
            "plancher de 1 (faux CAP-EXCEEDED sur les lanes productives)."
            + reste,
            file=sys.stderr,
        )
    return data


def main(argv: list[str] | None = None) -> int:
    p = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    p.add_argument("--replay", metavar="FILE",
                   help="JSON array of the day's merged PRs (the counting set)")
    p.add_argument("--raw-count", metavar="N", type=int,
                   help="nombre d'entrees du set BRUT, avant tout filtrage cote "
                        "producteur (jq --base main). Decide l'alerte de "
                        "troncature (#27012 R1) : sans lui, l'organe ne voit que "
                        "le set filtre, et une page pleine de 30 contenant une PR "
                        "empilee ne declenche plus rien. Defaut : la taille du "
                        "fichier lu, avant le filtre de l'organe.")
    g = p.add_mutually_exclusive_group(required=True)
    g.add_argument("--replay-mode", action="store_true",
                   help="acceptance-test mode: report cap_reached for every "
                        "LIGHT in the --replay set")
    g.add_argument("--check-pr", metavar="N", type=int,
                   help="CI mode: assess PR <N> (the current open PR) against "
                        "the --replay merged set")
    g.add_argument("--genre-signals", action="store_true",
                   help="emit the four G-VAR-2/3-by-GENRE signals (#10020): "
                        "TIER-INFLATION, GENRE-RUN, CAP-EXCEEDED-BY-GENRE, "
                        "GENRE-MISMATCH. Pairs with --lane (the lane to "
                        "assess). Advisory, exit 0; signal carried in the "
                        "output JSON and intended for the workflow label.")
    p.add_argument("--body", metavar="TEXT",
                   help="--check-pr / --genre-signals: body of the current PR "
                        "(used to read its Grain tag -- not in the merged set)")
    p.add_argument("--body-file", metavar="FILE",
                   help="--check-pr / --genre-signals: path to a file holding "
                        "the current PR body (alternative to --body)")
    p.add_argument("--labels-file", metavar="FILE",
                   help="--check-pr / --genre-signals: JSON array of the "
                        "current PR's labels (so a requalification label on "
                        "the open PR is honored; symmetric to the "
                        "requalification read on merged PRs)")
    p.add_argument("--lane", metavar="LANE",
                   help="--genre-signals only: target lane (machine:workspace). "
                        "Required for --genre-signals; not used by the other "
                        "modes (which read the lane from the current PR body)")
    p.add_argument("--files", metavar="LIST",
                   help="--genre-signals only: comma-separated list of diff "
                        "paths of the current PR (for the GENRE-MISMATCH "
                        "corroboration). If absent, GENRE-MISMATCH is "
                        "inactive (no false positive on missing input).")
    p.add_argument("--no-fetch-files", action="store_true",
                   help="disable the `gh pr view --json files` backfill of "
                        "the #14357 exception (offline / test contexts). "
                        "Embedded `files` keys are still honored; PRs whose "
                        "diff cannot be read are NOT exempt (fail-CLOSED).")
    args = p.parse_args(argv)

    if not args.replay:
        p.error("--replay FILE (the merged-PR set) is required")

    try:
        merged = _load(args.replay, args.raw_count)
    except CapInputError as e:
        # #14849: unassessable input = UNKNOWN verdict (same family as the
        # no-Grain-tag / no-lane paths: cap_reached null), never a permissive
        # False. Advisory organ -> exit 0; the workflow surfaces ::warning::
        # and leaves labels untouched. A valid empty array `[]` still computes
        # a legitimate False (it goes through _load without raising).
        print(f"ENTREE NON EXPLOITABLE : {e} -- verdict UNKNOWN, cap non calcule.",
              file=sys.stderr)
        print(json.dumps({"cap_reached": None, "verdict": "unknown", "reason": str(e)}))
        return 0

    if args.check_pr is not None:
        # CI mode: the current PR is OPEN, so its body is NOT in the merged set.
        #
        # G-VAR-2 by GENRE (#10480): the verdict consumes BOTH cap axes -- the
        # TIER cap (declared/effective LIGHT count, `light_cap_status`) AND the
        # GENRE cap (LIGHT-genre count, `lane_genre_tally`). The defect this
        # closes: a lane declared MED on readme grains saw `cap_reached: false`
        # from --check-pr (the tier axis was empty) while --genre-signals
        # screamed `CAP-EXCEEDED-BY-GENRE` (the genre axis was saturated) --
        # same lane, same day, same script, contradictory verdicts, and the
        # merge-gate (which reads --check-pr) let the bypass through. The
        # single-source fix: --check-pr surfaces both axes, the `counts` field
        # discloses which were tallied, and `cap_reached` is the UNION when the
        # candidate itself carries the LIGHT-genre motif (#10341 preserves the
        # innocent-CONTENT candidate from a lane-day aggregate it does not
        # contribute to).
        body = None
        if args.body is not None:
            body = args.body
        elif args.body_file:
            body = Path(args.body_file).read_text(encoding="utf-8")
        if body is None:
            p.error("--check-pr requires --body or --body-file")
        cur_labels: list[str] = []
        if args.labels_file:
            cur_labels = load_labels_file(Path(args.labels_file))
        # Effective tier (#8970): a requalification label overrides the declared
        # one. Only an EFFECTIVE LIGHT spends the TIER budget. The GENRE budget
        # is read off the declared genre (`effective_genre`), which a
        # requalification label does NOT override -- the genre is the worker's
        # substance claim, not a coordinator re-qualification field.
        eff = effective_tier(body, cur_labels)
        g = parse_grain(body)
        cand_genre = effective_genre(body, cur_labels)
        candidate_is_light_genre = cand_genre in LIGHT_GENRES

        # UNASSESSABLE vs ASSESSED (#9465). `cap_reached: false` must mean one
        # thing only: "assessed, and within budget". A body with no readable
        # tag, or a tag without a lane, is not an exemption -- it is a
        # measurement the organ could not take, and reporting it as `false`
        # made the gate green precisely where it was blind. `null` is the
        # third state; the caller (variation-tag-guard.yml) compares against
        # "True", so this stays advisory and no CI behaviour changes.
        if eff is None or not g:
            print(json.dumps({
                "cap_reached": None,
                "reason": "unassessable -- no Grain: tag in body",
            }))
            return 0
        lane = g["lane"]
        # A non-LIGHT tier never spends the TIER budget; a non-LIGHT-GENRE
        # grain never spends the GENRE budget. A candidate that carries
        # NEITHER axis (DEEP/lean, MED/tooling) gets the historical "not
        # LIGHT" verdict -- the #10341 guard: a lane-day aggregate pattern
        # must not be posed on a CONTENT candidate that does not carry it.
        # Only a non-LIGHT tier that IS a LIGHT-genre (the MED/readme defect
        # case) falls through to the structured assessment where the genre
        # cap can flip `cap_reached`.
        if eff != "LIGHT" and not candidate_is_light_genre:
            out: dict = {"cap_reached": False, "reason": f"not LIGHT (effective {eff})"}
            if lane:
                # The lane's genre-cap may already be saturated by OTHER
                # grains of the day. Surface it informationally (it does NOT
                # flip `cap_reached` -- this candidate does not carry the
                # motif) so the coordinator sees the lane-day pattern at
                # merge time without the gate holding an innocent grain.
                tally_info = lane_genre_tally(merged, lane)
                if tally_info["light_genre"] > tally_info["cap"]:
                    out["lane_genre_saturated"] = True
                # VEIN-RUN (#11343 tranche 2) : the vein is INDEPENDENT
                # of tier/genre -- a CONTENT candidate may still find
                # its lane's day tripping a vein. Surface picker_command
                # so the lane points at the picker regardless of where
                # in the assessment it branched.
                sig_early = compute_signals(
                    merged, lane,
                    files_by_pr=_files_map_for_runs(
                        merged, lane, fetch=not args.no_fetch_files) or None,
                    candidate_number=args.check_pr,
                    candidate_body=body,
                )
                vein_early = sig_early.get("vein_runs", [])
                if vein_early:
                    out["vein_exceeded"] = True
                    out["vein_key"] = vein_early[0]["vein_key"]
                    out["vein_count"] = vein_early[0]["count"]
                    out["picker_command"] = picker_command_for_vein(
                        vein_early[0], lane,
                    )
                else:
                    out["vein_exceeded"] = False
                    out["vein_key"] = None
                    out["vein_count"] = 0
                    out["picker_command"] = None
                # PREV-CHAIN-RUN (#21067 correctif 2) : meme posture que la
                # veine -- le signal est independant du tier et du genre, et
                # une branche non-LIGHT le porte aussi. Une chaine dit que la
                # lane a ENCHAiNE dans le meme EPIC ; le grain suivant se tire
                # au tapis. Informatif ici : le correctif ne HOLD pas la
                # tranche en cours (meme amendement que #11343).
                chain_early = sig_early.get("prev_chain_runs", [])
                out["prev_chain_exceeded"] = bool(chain_early)
                out["prev_chain_key"] = (
                    chain_early[0]["vein_key"] if chain_early else None
                )
                out["prev_chain_count"] = (
                    chain_early[0]["count"] if chain_early else 0
                )
            print(json.dumps(out))
            return 0
        if not lane:
            # An effective LIGHT (or a LIGHT-genre MED) with no lane is the one
            # case where an axis is known and the answer still cannot be
            # computed: both budgets are per-lane, so without a lane there is
            # no denominator to compare to on either axis.
            print(json.dumps({
                "cap_reached": None,
                "reason": "unassessable -- LIGHT (or LIGHT-genre) but no lane in tag",
            }))
            return 0
        # Structured assessment: effective LIGHT, OR a LIGHT-genre MED/DEEP.
        # The two cap axes share the SAME CI window (lane_grains + 1 -- the
        # open candidate is itself a grain of the day, counted in both
        # denominators). The GENRE axis is aligned on the TIER window here;
        # --genre-signals (the audit path) keeps the merged-only window
        # because the day is over there and the denominator is KNOWN.
        status = light_cap_status(merged, lane)
        tally = lane_genre_tally(merged, lane)
        light_genre_count = tally["light_genre"] + (1 if candidate_is_light_genre else 0)
        genre_cap = light_budget(tally["lane_grains"] + 1)  # +1 candidate, aligned
        cap_exceeded_by_genre = light_genre_count > genre_cap
        tier_cap_reached = status["cap_reached"]
        # UNION only when the candidate carries the axis motif (#10341 for
        # genre, #13632 for tier): a LIGHT/tooling (tier LIGHT, genre not
        # LIGHT) cannot trip the genre cap; a MED/readme (tier MED, genre
        # LIGHT) can -- and symmetrically a non-LIGHT-tier candidate cannot
        # inherit the TIER budget spent by other grains of the day
        # (`tier_cap_reached` is a lane-day aggregate, blind to the
        # candidate's declared tier; unguarded it blocked DEEP/guard on a
        # budget only an EFFECTIVE LIGHT spends, cf L1022 comment).
        cap_reached = (tier_cap_reached and eff == "LIGHT") \
            or (cap_exceeded_by_genre and candidate_is_light_genre)
        # VEIN-RUN (#11343 tranche 2) : when the lane's day trips a vein
        # (2+ PRs citing the same issue), the cap must point the lane
        # at the picker. The picker-call is informationally added to
        # the JSON, NOT a hard HOLD: the existing tranche in flight
        # still merges (amendement ai-01 verbatim : « le plafond ne
        # bloque PAS le merge de la tranche en cours, c'est la
        # SUIVANTE de la meme veine qui declenche le tirage »).
        sig = compute_signals(
            merged, lane,
            files_by_pr=_files_map_for_runs(
                merged, lane, fetch=not args.no_fetch_files) or None,
            candidate_number=args.check_pr,
            candidate_body=body,
        )
        vein_runs_list = sig.get("vein_runs", [])
        picker_cmd = None
        if vein_runs_list:
            picker_cmd = picker_command_for_vein(vein_runs_list[0], lane)
        # #14899 : the workflow's "budget deja consomme" message must NAME the
        # grain(s) that spent it. `consumed_by` only knows the TIER axis
        # (earliest merged LIGHT); when the GENRE axis is what fired (MED/readme,
        # MED/guard, ... -- "light-genre, quel que soit le tier declare"), it is
        # null and the message fell back to "une LIGHT anterieure de cette
        # lane", naming nothing. That anonymity is what forced the manual
        # forensics behind #14899 (and the misread that followed).
        if status["consumed_by"]:
            budget_spent_by = (
                f"#{status['consumed_by']['number']} "
                f"(merge a {status['consumed_by']['mergedAt']})"
            )
        else:
            genre_consumers = [
                r for r in _candidate_record(merged, lane) if r["is_light_genre"]
            ]
            if genre_consumers:
                detail = ", ".join(
                    f"#{r['number']} ({r['tier']}/{r['genre']}, "
                    f"merge a {r['mergedAt']})"
                    for r in genre_consumers
                )
                budget_spent_by = (
                    "axe genre G-VAR-2/3 (light-genre, quel que soit le "
                    f"tier declare) : {detail}"
                )
            else:
                budget_spent_by = None
        print(json.dumps({
            "pr": args.check_pr,
            "lane": lane,
            "cap_reached": cap_reached,
            "tier_cap_reached": tier_cap_reached,
            "cap_exceeded_by_genre": cap_exceeded_by_genre,
            "vein_exceeded": sig["signals"]["VEIN-RUN"],
            "vein_key": vein_runs_list[0]["vein_key"] if vein_runs_list else None,
            "vein_count": vein_runs_list[0]["count"] if vein_runs_list else 0,
            "prev_chain_exceeded": sig["signals"]["PREV-CHAIN-RUN"],
            "prev_chain_key": (sig["prev_chain_runs"][0]["vein_key"]
                               if sig["prev_chain_runs"] else None),
            "prev_chain_count": (sig["prev_chain_runs"][0]["count"]
                                 if sig["prev_chain_runs"] else 0),
            "picker_command": picker_cmd,
            "budget": status["budget"],
            "spent": status["spent"],
            "light_genre": light_genre_count,
            "genre_cap": genre_cap,
            "lane_grains": status["lane_grains"],
            "consumed_by": status["consumed_by"],
            "budget_spent_by": budget_spent_by,
            "counts": "tier+genre+vein",
        }))
        return 0

    if args.genre_signals:
        # --genre-signals mode (#10020): emit the four advisory signals for
        # `--lane`. The candidate PR's body is read for GENRE-MISMATCH
        # (compared to the diff paths passed via --files). When the body
        # is absent, GENRE-MISMATCH stays inactive -- a missing input is
        # a missing signal, never a false positive.
        if not args.lane:
            p.error("--genre-signals requires --lane LANE")
        cand_body = None
        if args.body is not None:
            cand_body = args.body
        elif args.body_file:
            cand_body = Path(args.body_file).read_text(encoding="utf-8")
        cand_labels: list[str] = []
        if args.labels_file:
            cand_labels = load_labels_file(Path(args.labels_file))
        cand_genre = effective_genre(cand_body, cand_labels) if cand_body else None
        cand_files = [f.strip() for f in (args.files or "").split(",") if f.strip()] \
            if args.files is not None else None
        sig = compute_signals(
            merged,
            args.lane,
            candidate_genre=cand_genre,
            candidate_files=cand_files,
            files_by_pr=_files_map_for_runs(
                merged, args.lane, fetch=not args.no_fetch_files) or None,
            candidate_body=cand_body,
        )
        # Picker-call wiring (#11343 tranche 2) : the signals are
        # advisory, but the FIRST tripped vein (highest count, lowest
        # vein_key per `vein_runs` order) carries the picker command
        # the lane must run for its NEXT grain. The coordinator reads
        # `picker_command` alongside the labels.
        vein_runs_list = sig.get("vein_runs", [])
        if vein_runs_list:
            sig["picker_command"] = picker_command_for_vein(
                vein_runs_list[0], args.lane,
            )
        else:
            sig["picker_command"] = None
        # The workflow reads the JSON and applies a label per True signal;
        # we do NOT throw a non-zero exit -- the gate is advisory, the
        # consumer is the coordinator at merge time. Same posture as
        # --check-pr's cap_reached branch.
        print(json.dumps(sig, ensure_ascii=False))
        return 0

    # replay mode: the acceptance test
    rows = replay(merged)
    flagged = [r for r in rows if r["cap_reached"]]
    blind = unattributed(merged)
    print(f"LIGHT PRs replayed: {len(rows)} | cap-reached: {len(flagged)}"
          f" | unattributed: {len(blind)}/{len(merged)}")
    if blind:
        # Without this line a day whose PRs are all untagged prints exactly
        # like a clean day (#9465): `replayed: 0 | cap-reached: 0`.
        print(f"  WARNING: {len(blind)} of {len(merged)} merged PRs carry no "
              f"readable `Grain:` tag -- they are counted in NO lane, so the "
              f"figures above measure only the tagged remainder.")
        print("  unattributed: "
              + ", ".join(f"#{pr.get('number')}" for pr in blind))
    print(f"{'PR':>7}  {'lane':<28} {'mergedAt':<21} cap")
    for r in rows:
        mark = "CAP-REACHED" if r["cap_reached"] else "ok"
        print(f"  #{r['number']:<5} {r['lane']:<28} {r['mergedAt']:<21} {mark}"
              + (f"  (consumed by #{r['consumed_by']})" if r["cap_reached"] else ""))
    print(json.dumps({
        "rows": rows,
        "unattributed": [pr.get("number") for pr in blind],
    }, ensure_ascii=False))
    return 0


if __name__ == "__main__":
    sys.exit(main())
