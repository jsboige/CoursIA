#!/usr/bin/env python3
"""Verify the perennial-reference lane convention -- issue #14623 (sens perenne).

This is the mirror of ``check_docs_transients_lane.py`` for the *perennial*
direction: the living reference documents under ``docs/`` (outside the transient
lane and the archive) that must carry the marking

    > REFERENCE — vivante — dernière révision <date>

The issue's defect 2 was that, at a glance, one could not tell whether a file
was a dated report (transient) or a living reference (perennial); a marking that
nothing checks is a declaration, so this organ is the measurable half. Convention
and rationale: ``docs/transients/README.md`` (section "Sens perenne").

The organ runs in TWO modes (review of #22527, squash-merge convention):

  tree mode   (default, no ``--base``): marker presence + coverage floor over
              the whole perennial set. Dates are deliberately NOT compared:
              on this repository the merge is a squash whose committer date is
              the merge time (#22216: last branch commit 05:57Z, squash %cs
              10:32Z), so ``git log -1 --format=%cs`` of a merged doc is the
              merge time, not the date its content was last revised -- a
              tree-wide date equality would redden ``main`` and every PR at
              each merge crossing a UTC day. The tree is judged only on what
              survives a squash: the marker and the floor.

  PR mode     (``--base <ref>``): dates ARE compared, but only for the docs the
              PR ITSELF modifies -- its OWN commits, against the PR's base:
              ``git log <base>..HEAD --no-merges --name-only -- docs/``. A
              mismatch means the document was revised without refreshing its
              header (``STALE_DATE``); a failing git call is a finding
              (``GIT_LOG_FAILED``), never a silent pass. Run it from the PR
              HEAD checkout, or pass the PR head with ``--head``: on the merge
              ref, the first-parent chain of ``HEAD`` follows the base and holds
              none of the PR's commits, so the check would be vacuously green.

              A revision can also live INSIDE a merge commit: when the PR
              merges ``main`` and resolves a conflict on a doc, the resolution
              (e.g. the refreshed header itself) is carried by the merge, not
              by any ordinary commit -- ``--no-merges`` then measures the doc
              at its last ordinary revision and reddens a correct header
              (#27861, founder PR #27242, merge ``2b0573f8``). So a merge of
              the PR's first-parent chain whose tree DIFFERS from the
              auto-merge of its parents on ``docs/`` (``git merge-tree``)
              counts as a revision, at the merge's committer date. A trivial
              merge (tree == auto-merge on ``docs/``) still counts for
              nothing: the docs ``main`` modified through an update-branch
              stay main's business, not the PR's (#24482).

              ``GIT_LOG_FAILED`` **replaces** the ``GIT_DIFF_FAILED`` code this
              organ used to publish on the same path: the touched-doc list is
              now read by ``git log``, so it is a failing ``git log`` that is
              reported. The published finding code changes with it -- a
              consumer filtering on ``GIT_DIFF_FAILED`` would stop seeing it.
              The sibling organ ``check_docs_transients_lane.py`` reads a
              ``git diff`` of its own and keeps publishing its own
              ``GIT_DIFF_FAILED``.

              Two properties of that range are load-bearing:

              - the range is measured against the **PR's base**, not against
                ``origin/main``: on a STACKED PR, ``origin/main..HEAD`` also
                contains the commits of the base branch, and the false positive
                of #24482 would survive the fix;
              - ``--no-merges`` and ``--first-parent``: an ``update-branch``
                or a ``git merge origin/main`` must not turn the docs that
                ``main`` modified into docs the PR modified -- neither the
                merge commit itself nor the ordinary commits it brings in.

              A header the PR carries may still be the BASE's own revision
              date, and that is not the PR's finding (#34189): the base
              revised a doc AFTER the PR's own last revision of it and
              refreshed its header; the PR merged the base (a trivial merge
              on ``docs/``, so the merge is not the PR's revision) and now
              carries that header, while its own last revision is older.
              The refreshed header belongs to the base's revision -- that
              finding belongs to the PR that made the change. So a header
              STRICTLY NEWER than the PR's own last revision, and equal to
              the base's own header for that doc, is not a finding. Two
              neighbours keep the signal intact: a header OLDER than the
              PR's own last revision stays ``STALE_DATE`` (the PR revised
              the doc and left its date behind), and a date the PR set
              itself -- one the base does not carry -- stays ``STALE_DATE``
              too. The base's own header is read from the base's version of
              the doc (``git show <base>:<doc>``); when that version cannot
              be read (blob absent in a partial clone), the base's last
              commit date for the doc decides instead.

  coverage    (both modes) a monotone ratchet over the whole perennial set: the
              number of documents carrying the header must not drop below
              ``--baseline`` (default = ``DEFAULT_BASELINE``, the coverage
              measured on the tree -- 162 of 377 at the 2026-12-05, after
              wave 8).
              Coverage may only grow; it is deliberately NOT required to be
              100% on day one, so the lane is adopted wave by wave and the
              floor is raised as waves land.

Header matching tolerates the dash variant (em dash, en dash, hyphen) and the
accent variants (derni[èe]re / r[ée]vision) a writer may produce; what it enforces
is the marker, the ``vivante`` qualifier, and the date. Only header position
counts, so a document may quote the convention in its body without tripping the
organ.

Verdicts:
    CONFORME   both directions hold (exit 0)
    VIOLATION  at least one finding (exit 1)

Usage:
    python scripts/check_docs_reference_lane.py                     # tree mode
    python scripts/check_docs_reference_lane.py --base origin/main  # PR mode
    python scripts/check_docs_reference_lane.py --json
    python scripts/check_docs_reference_lane.py --baseline 9
"""

from __future__ import annotations

import argparse
import json
import re
import subprocess
import sys
from pathlib import Path

def _repo_root() -> Path:
    """Remonter jusqu'au .git le plus proche (fichier ou dossier, worktree inclus)."""
    root = Path(__file__).resolve().parent
    while not (root / ".git").exists() and root.parent != root:
        root = root.parent
    return root


REPO_ROOT = _repo_root()

TRANSIENTS_REL = Path("docs") / "transients"
ARCHIVE_REL = Path("docs") / "archive"

# Default coverage floor = the perennial documents marked by the waves that
# landed, counted as MEASURED on the tree (`--json` -> `perenne_covered`):
#   wave 1  docs/notebook-metadata/    9
#   wave 2  docs/qc/                   8
#   wave 3  docs/genai/               16
#   wave 4  docs/reference/           72
#   wave 5  docs/ci/ 3 + docs/translation/ 2 + docs/coordination/ 3 = 8
#   vague 5 docs/ict (#14623)        20
#   vague 6 docs/reference/ 12 (docs nouveaux depuis la vague 4 ; les 4 pages
#   a proprietaire -- pyodide-eligibilite.md, lean-theorem-duplicates.md,
#   lean-material-map.md, slides-image-provenance.md -- sont hors vague : leur
#   generateur reecrit le fichier entier, la balise doit y etre portee par le
#   generateur, pas a la main)
#   vague 7 docs/harness/ 1 + docs/probas/ 1 + docs/cadrage/ 1 = 3 (index et
#   lecture croisee qui s'auto-declarent references durables)
#   vague 8 docs/reference/ 2 (canon-fichiers-plats.md, un canon qui se revise ;
#   twin-alignment-organ.md, la reference de l'organe d'alignement des jumeaux.
#   Les deux autres candidats qu'aucune PR ouverte ne touchait ont ete lus et
#   NON marques : renvois-video-vignettes.md dit encore « rien n'en est sur
#   main » alors que #29770 y est mergee depuis le 2026-12-04, et son sujet est
#   vivant (#29781) ; lean-theorem-duplicates.md est une page a generateur)
#   vague 9 docs/reference/ 4 (cited-paths-scanner.md, la reference du scanner
#   de chemins cites, dont les tables suivent l'arbre ; rename-ledger.d/
#   README.md, le format du registre des renommages ; les deux documents de
#   l'Epic #29530 -- localized-repos-generation-plan.md, dont le §6 porte des
#   mesures datees a refaire, et localized-repos-contribution-circuit.md, la
#   spec du circuit de contribution. scripts-reference.md, quatrieme candidat,
#   reste a la PR #29850 ouverte qui l'edite)
#   somme annoncee par les vagues                 154
# The floor is NOT that sum: it is the MEASUREMENT on the tree. Twelve more
# perennial documents carry the header without belonging to a wave's PR --
# 154 + 12 = 166, measured at the 2026-12-07 on `docs/` outside `archive/`
# and `transients/`, as the excess of each directory over the waves above:
#   docs/reference/ 6, docs/ict/ 1, docs/genai/ 1, docs/translation/ 1,
#   docs/audit/ 1, docs/lean/ 1, docs/ledgers/ 1
# Directory totals on that measurement (they sum to 166): reference 96,
# ict 21, genai 17, notebook-metadata 9, qc 8, ci 3, coordination 3,
# translation 3, audit 1, cadrage 1, harness 1, lean 1, ledgers 1, probas 1.
# The count is the measurement, not a claim about which PR marked what: a
# wave's PR is one contribution among several (the permanent index #25274 and
# #25439 also carry headers). The nit ai-01 of the 2026-11-11 asked for the
# comment to stop carrying a stale count -- the count and its difference from
# the waves are now both the measured ones.
# Raise it as perenne waves land; it is a monotone floor, never a target.
# Vague 10 (2026-12-08): 167 -> 170. Three hand-written references of
# `docs/reference/` (`renvois-video-vignettes`, `scripts-reference`,
# `tapis-historique`) carry the header. `lean-theorem-duplicates.md` was part of
# this wave until ai-01's review of #31125: it is GENERATED by
# `scripts/lean/lean_theorem_duplicates.py`, and a hand-written header there
# fails that generator's `--check` and is erased by its next `--write`. It is
# left out, together with the other generated pages of the same directory
# (`lean-material-map`, `pyodide-eligibilite`, `slides-image-provenance`). A
# header on such a page has to be written by the generator itself.
# Vague 11 (2026-12-15): 170 -> 197. The living references of the theme
# directories carry the header: `docs/lean/` 12 (ab-methodology,
# coordinator-workflow, decidable_instance_propagation,
# discrepancy-as-negative-control, i18n-sibling-patterns,
# l750-pivot-scope-discipline, l902_tactic_pitfalls, lean-anchor-naming,
# lean4game-entree, life-components-schema, llm-endpoints, migration-4.35),
# `docs/qc/` 2 (qc-pieges-mesures, qc-ligue-substrats), and one each in
# `docs/genai/` (parametres-par-modele), `docs/ml/` (tsad-benchmark-flaws),
# `docs/cadrage/` (data-policy), `docs/i18n/` (CSV-by-series-design),
# `docs/harness/` (backup-plan) and `docs/reference/` (exercise-key). The
# tree measured 177 covered before this wave and 197 after. Left out on
# purpose: the dated reports (pre-enregistrements, campaign results, build
# journals), the pages a script rewrites, and the references under another
# lane's open PR (`python-kernel-census`, `qc-strategies-status`,
# `series-environment`, `claudish-consumer-perimeter`,
# `vibe-coding-workspace-map`, `vllm-endpoint-auth`).
# Vague 12 (2026-12-17): 197 -> 217. The hand-written living references that
# were still unmarked and free of any other lane's open PR carry the header:
# `docs/curriculum/` 11 (aima-mapping/README, aima-walk, aima-walk-competences,
# grille-intuition-avant-formalisme, ia-hybride, symbolic-formalization,
# qualification/README, qualification/dimension-recherche,
# qualification/echelle-difficulte, qualification/pilot-nlp,
# taxonomy/README), `docs/lean/` 3 (README, windows-native-toolchain,
# sorry-cibles), `docs/reference/series-environment` and
# `docs/TUTORIEL-GITHUB-TP`. The tree measured 201 covered before this wave and
# 217 after. Left out on purpose: the dated reports (pre-enregistrements,
# resultats, audits, ledgers, veilles), the pages a script rewrites
# (`bibliotheques-par-serie`, generated by `rust_ecosystem_census.py`), the
# proposal notes that carry their own dated status (`PARCOURS`, the cadrage
# notes, the cycle strategies) and the references under another lane's open PR.
# Vague 13 (2026-12-18): 217 -> 224. The six last living references, free of
# any other lane's open PR, carry the header: the QC source of truth
# (`docs/qc/qc-strategies-status.md`), the GenAI workspaces map
# (`docs/genai/vibe-coding-workspace-map.md`), the Lean 4 SOTA synthesis
# (`docs/lean/sota-2026-analysis.md`), the cross-lake duplicates triage
# (`docs/lean/cross-lake-duplicates-triage.md`) and two Lean design notes
# (`docs/lean/iit-lean-escalier.md`, `docs/lean/approval-core-bgp2026-design.md`).
# The tree measured 218 covered before this wave and 224 after; what is left
# unmarked is deliberately the dated reports (pre-enregistrements, resultats,
# scans, ledgers, veilles), the script-written pages, the proposal notes with
# their own dated status and the references under another lane's open PR.
DEFAULT_BASELINE = 224  # mesure de l'arbre apres la vague 13 (218 + 6)

# "> REFERENCE — vivante — dernière révision 2026-10-31"
# (marker, then "vivante", then "derniere revision" with its trailing date --
# the fields are separated by dashes; em dash, en dash, hyphen and accent
# variants all tolerated)
REF_HEADER_RE = re.compile(
    r"^>\s*REFERENCE\s*[—–-]\s*vivante\s*[—–-]\s*"
    r"derni[èe]re\s+r[eé]vision\s+(?P<date>\d{4}-\d{2}-\d{2})\s*$",
    re.IGNORECASE,
)

# How many leading non-empty lines count as "header position".
HEADER_WINDOW = 5


def _is_generated(path: Path) -> bool:
    """Generated artefacts (catalogs) are not hand-maintained references."""
    name = path.name.lower()
    return "generated" in name or name.startswith("course_catalog")


def _header_lines(path: Path, window: int = HEADER_WINDOW) -> list[str]:
    """First ``window`` non-empty stripped lines of ``path`` (best effort)."""
    try:
        text = path.read_text(encoding="utf-8", errors="replace")
    except OSError:
        return []
    lines = [line.strip() for line in text.splitlines() if line.strip()]
    return lines[:window]


def _header_match(lines: list[str]) -> re.Match | None:
    for line in lines:
        match = REF_HEADER_RE.match(line)
        if match:
            return match
    return None


def _git(root: Path, *args: str) -> str:
    """Run git in ``root``; raises CalledProcessError/OSError on failure."""
    proc = subprocess.run(
        ["git", "-c", "core.quotePath=false", "-C", str(root), *args],
        capture_output=True,
        text=True,
        encoding="utf-8",
        errors="replace",
        check=True,
    )
    return proc.stdout


def _pr_own_commits(
    root: Path, base: str, head: str = "HEAD"
) -> list[tuple[str, list[str]]] | None:
    """The PR's OWN commits: (committer date, docs touched), most recent first.

    The range is ``base..head``, the merges are excluded, and only the FIRST
    parent chain is walked. Three properties are load-bearing, and the first
    two were false positives before (arbitration of the coordinator,
    2026-11-04):

      - the range is measured against the **PR's base**, not ``origin/main``:
        on a stacked PR, ``origin/main..HEAD`` also contains the commits of
        the base branch, and the false positive of #24482 (a doc the PR never
        touched, reddened because the BASE branch had touched it) would
        survive the fix;
      - ``--no-merges``: an ``update-branch`` or a ``git merge origin/main``
        must not make the docs that ``main`` modified look like the PR's;
        the exception is the conflict-resolving merge: a merge whose tree
        differs from the auto-merge on ``docs/`` revises a doc IN the merge
        (#27861) -- those merges are counted separately, by
        ``_merge_resolved_docs``, and their resolved docs join the PR's own
        revisions at the merge's committer date;
      - ``--first-parent``: the commits that an update-branch merge BRINGS IN
        are not merge commits -- they are ordinary commits that became
        reachable from the PR's head. Without this flag they stay in the
        range, and the false positive of #24482 survives the two fixes above:
        on that PR, the only source of ``docs/genai/decision-models.md`` in
        the range was main's squash commit ``3903e1c5`` (dated 2026-11-04,
        header 2026-11-03), reached through the merge.

    Returns ``None`` when git cannot answer -- the caller turns that into a
    finding (fail-closed), never into a silent pass.
    """
    try:
        out = _git(root, "log", f"{base}..{head}", "--no-merges", "--first-parent",
                   "--format=@@@%H %cs", "--name-only", "--", "docs/")
    except (subprocess.CalledProcessError, OSError):
        return None
    commits: list[tuple[str, list[str]]] = []
    date: str | None = None
    files: list[str] = []
    for line in out.splitlines():
        if line.startswith("@@@"):
            if date is not None:
                commits.append((date, files))
            parts = line[3:].split()
            date = parts[1] if len(parts) > 1 else None
            files = []
        elif line.strip() and date is not None:
            files.append(line.strip().replace("\\", "/"))
    if date is not None:
        commits.append((date, files))
    return commits


def _merge_docs_differing_from_automerge(root: Path, sha: str) -> list[str]:
    """Docs whose content in merge ``sha`` is NOT what the auto-merge of its
    parents would produce -- the signature of a conflict resolution (or manual
    edit) made in the merge itself (#27861, founder PR #27242, merge
    ``2b0573f8``).

    ``git merge-tree --write-tree <p1> <p2>`` prints the auto-merged tree OID
    as its first stdout line (exit 1 when the auto-merge carries conflict
    markers -- the OID is still printed); the docs where the merge's own tree
    differs from that auto tree are the ones the merge revised. A merge with
    anything else than two parents (octopus, root) is skipped, and any git
    failure yields an empty list: an unmeasured merge counts as trivial, which
    is the pre-#27861 behaviour -- it can only leave a false positive in
    place, never pass a wrong one.
    """
    try:
        parents = _git(root, "rev-list", "--parents", "-n", "1", sha).split()
        if len(parents) != 3:
            return []
        _, p1, p2 = parents
        proc = subprocess.run(
            ["git", "-C", str(root), "merge-tree", "--write-tree", p1, p2],
            capture_output=True,
            text=True,
            encoding="utf-8",
            errors="replace",
        )
        auto_tree = proc.stdout.splitlines()[0].strip() if proc.stdout else ""
        if not auto_tree:
            return []
        merge_tree = _git(root, "rev-parse", f"{sha}^{{tree}}").strip()
        out = _git(root, "diff", "--name-only", auto_tree, merge_tree, "--", "docs/")
    except (subprocess.CalledProcessError, IndexError, OSError):
        return []
    return [line.strip().replace("\\", "/") for line in out.splitlines() if line.strip()]


def _merge_resolved_docs(
    root: Path, base: str, head: str = "HEAD"
) -> list[tuple[str, list[str]]]:
    """Conflict-resolving merges of the PR's first-parent chain:
    (committer date, docs resolved), most recent first.

    Only merges whose tree differs from the auto-merge on ``docs/`` are
    returned -- a trivial ``update-branch`` merge (tree == auto-merge on
    ``docs/``) revises nothing and must keep counting for nothing, or the
    docs ``main`` modified would become the PR's business again (#24482).
    """
    try:
        out = _git(root, "log", f"{base}..{head}", "--merges", "--first-parent",
                   "--format=@@@%H %cs")
    except (subprocess.CalledProcessError, OSError):
        return []
    entries: list[tuple[str, list[str]]] = []
    for line in out.splitlines():
        if not line.startswith("@@@"):
            continue
        parts = line[3:].split()
        if len(parts) < 2:
            continue
        sha, date = parts[0], parts[1]
        docs = _merge_docs_differing_from_automerge(root, sha)
        if docs:
            entries.append((date, docs))
    return entries


def _perenne_docs(root: Path) -> list[Path]:
    """All perennial reference docs under docs/ (sorted, stable)."""
    docs_dir = root / "docs"
    if not docs_dir.is_dir():
        return []
    out: list[Path] = []
    for path in sorted(docs_dir.rglob("*.md")):
        rel = path.relative_to(root)
        parts = rel.parts  # ("docs", <subdir>, ...)
        if len(parts) > 1 and parts[1] in ("transients", "archive"):
            continue
        if _is_generated(path):
            continue
        out.append(path)
    return out


def _base_header_date(root: Path, base: str, rel: str) -> tuple[str | None, bool]:
    """The date the perennial header carries in the BASE's version of a doc,
    and whether that version could be read at all.

    ``git show <base>:<rel>`` reads the doc as the base has it. The second
    element of the pair is False when git cannot answer (path absent on the
    base, blob unavailable in a partial clone): the caller then falls back on
    the base's commit date for that doc.
    """
    try:
        out = _git(root, "show", f"{base}:{rel}")
    except (subprocess.CalledProcessError, OSError):
        return None, False
    lines = [line.strip() for line in out.splitlines() if line.strip()][:HEADER_WINDOW]
    match = _header_match(lines)
    return (match.group("date") if match else None), True


def _base_commit_date(root: Path, base: str, rel: str) -> str | None:
    """The committer date of the base's last commit touching ``rel`` (None
    when the base never touched it or git cannot answer)."""
    try:
        out = _git(root, "log", "-1", "--format=%cs", base, "--", rel)
    except (subprocess.CalledProcessError, OSError):
        return None
    for line in out.splitlines():
        if line.strip():
            return line.strip()
    return None


def _header_is_base_own(root: Path, base: str, rel: str, header_date: str) -> bool:
    """Whether the header date the PR carries is the BASE's own revision date
    for that doc -- the signal that the header belongs to the base's
    revision, not to the PR's (see ``scan_perenne``)."""
    base_date, readable = _base_header_date(root, base, rel)
    if readable:
        # The base's own header is readable: it decides. A base that carries
        # no header at all introduced none, so the PR's header is its own.
        return base_date == header_date
    # The base's version could not be read: fall back on the base's last
    # commit date for that doc (commits and trees only, no blob).
    return _base_commit_date(root, base, rel) == header_date


def _changed_docs(root: Path, base: str, head: str = "HEAD") -> set[str] | None:
    """Docs under docs/ changed between ``base`` and ``head`` (repo-relative,
    forward slashes), or None when git cannot answer (fail-closed).

    The PR's own commits decide WHEN a doc was revised (see
    ``_pr_own_commits``); this net diff only removes the docs those commits
    touched and then restored to the base content.
    """
    try:
        out = _git(root, "diff", "--name-only", f"{base}...{head}", "--", "docs/")
    except (subprocess.CalledProcessError, OSError):
        return None
    return {line.strip().replace("\\", "/") for line in out.splitlines() if line.strip()}


def scan_perenne(
    root: Path, baseline: int, base: str | None = None, head: str = "HEAD"
) -> tuple[list[dict], dict]:
    """Check the coverage direction always, and the date direction only in
    PR mode (``base`` given), only for the docs the PR itself modifies."""
    findings: list[dict] = []
    covered = 0
    date_checked = 0
    docs = _perenne_docs(root)
    total = len(docs)

    touched: set[str] | None
    date_of: dict[str, str] = {}
    if base is None:
        touched = None  # tree mode: no date comparison at all
    else:
        commits = _pr_own_commits(root, base, head)
        if commits is None:
            findings.append(
                {
                    "file": "docs/**",
                    "reason": "GIT_LOG_FAILED: ne peut pas lire git log "
                    "{base}..{head} --no-merges --name-only -- docs/".format(
                        base=base, head=head
                    ),
                }
            )
            touched = set()
        else:
            # The PR's OWN commits decide both WHICH docs it is answerable
            # for and WHEN it revised them -- and a conflict-resolving merge
            # is one of the PR's own revisions (#27861): when the PR merges
            # main and resolves a conflict on a doc, the refreshed header
            # lives in the merge, invisible to ``--no-merges``. A doc that
            # only the base branch or main touched is not the PR's business
            # -- that finding belongs to the PR that made the change.
            revisions = commits + _merge_resolved_docs(root, base, head)
            revisions.sort(key=lambda entry: entry[0], reverse=True)  # ISO dates
            touched = set()
            for commit_date, files in revisions:  # most recent first
                for name in files:
                    if name not in date_of:
                        date_of[name] = commit_date
                    touched.add(name)
            # A doc the PR's commits touched and then restored to the base
            # content is not a revision of the PR: its net diff is empty, so
            # nothing in it is the PR's to date (#27838, a revert of
            # docs/reference/cluster-agents.md reddened a PR that no longer
            # modified it). When git cannot answer, keep every touched doc.
            net = _changed_docs(root, base, head)
            if net is not None:
                touched &= net

    for path in docs:
        rel = path.relative_to(root)
        rel_str = str(rel).replace("\\", "/")
        match = _header_match(_header_lines(path))
        if match is None:
            continue  # not (yet) covered: counts against coverage, no integrity check
        covered += 1
        if touched is None or rel_str not in touched:
            continue  # date judged only for the docs this PR modifies
        last = date_of.get(rel_str)
        if last is None:
            continue  # the PR's own commits never touched it: not its revision
        date_checked += 1
        header_date = match.group("date")
        if last != header_date:
            # The header the PR carries may be the BASE's own revision date:
            # the base revised that doc after the PR's own last revision, and
            # the PR merged the base (a trivial merge on docs/, so the merge
            # is not the PR's revision). The refreshed header then belongs to
            # the base's revision -- that finding belongs to the PR that made
            # the change, not to the one that merged the base (#34189). An
            # OLDER header stays a finding: the PR revised the doc and left
            # its date behind. A header the PR set itself (a date the base
            # does not carry) stays a finding too.
            if header_date > last and base is not None and _header_is_base_own(
                root, base, rel_str, header_date
            ):
                continue
            findings.append(
                {
                    "file": rel_str,
                    "reason": "STALE_DATE: en-tete {} != derniere revision {} "
                    "(a rafraichir)".format(header_date, last),
                }
            )
    if covered < baseline:
        findings.append(
            {
                "file": "docs/**",
                "reason": "COVERAGE_BELOW_FLOOR: {}/{} docs perennes balises, "
                "plancher {}".format(covered, total, baseline),
            }
        )
    stats = {
        "perenne_total": total,
        "perenne_covered": covered,
        "baseline": baseline,
        "mode": "tree" if base is None else "pr",
        "base": base,
        "date_checked": date_checked,
    }
    return findings, stats


def run(
    root: Path = REPO_ROOT,
    baseline: int = DEFAULT_BASELINE,
    base: str | None = None,
    head: str = "HEAD",
) -> dict:
    root = Path(root).resolve()
    findings, stats = scan_perenne(root, baseline, base=base, head=head)
    report = dict(stats)
    report.update(
        {
            "verdict": "VIOLATION" if findings else "CONFORME",
            "root": str(root),
            "findings": findings,
        }
    )
    return report


def format_report(report: dict) -> str:
    mode = "PR (base {base}, {date_checked} doc(s) date-verifie(s))".format(**report) \
        if report["mode"] == "pr" else "arbre (marqueur + plancher)"
    lines = [
        "Lane perenne docs/ (sens reference vivante) -- #14623",
        "  mode        : {m}".format(m=mode),
        "  balises     : {perenne_covered}/{perenne_total} doc(s) perenne(s), "
        "plancher {baseline}".format(**report),
    ]
    if report["findings"]:
        lines.append("")
        lines.append("  VIOLATION -- {n} finding(s)".format(n=len(report["findings"])))
        for finding in report["findings"]:
            lines.append("    - {file}".format(**finding))
            lines.append("      {reason}".format(**finding))
    else:
        lines.append("")
        lines.append("  CONFORME -- le contrat de la lane tient dans ce mode")
    return "\n".join(lines)


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Verifie la convention de la lane perenne docs/ (#14623, sens reference)."
    )
    parser.add_argument(
        "--root",
        default=str(REPO_ROOT),
        help="racine du depot (defaut : racine deduite du script)",
    )
    parser.add_argument(
        "--baseline",
        type=int,
        default=DEFAULT_BASELINE,
        help=(
            "plancher de couverture : nombre minimal de docs perennes balises "
            "(defaut {} = couverture mesuree sur l'arbre apres la derniere "
            "vague)"
        ).format(DEFAULT_BASELINE),
    )
    parser.add_argument(
        "--base",
        default=None,
        metavar="REF",
        help=(
            "mode PR : ne verifier que les docs modifies par les commits PROPRES "
            "de la PR -- git log REF..HEAD --no-merges --name-only -- docs/ -- "
            "REF est la base de la PR (sur une PR empilee, la branche de base, "
            "PAS origin/main). Defaut (absent) : mode arbre, marqueur + plancher "
            "seulement (survit au squash-merge)."
        ),
    )
    parser.add_argument(
        "--head",
        default="HEAD",
        metavar="REV",
        help=(
            "tete de la PR (defaut HEAD). A passer quand le checkout est la ref "
            "de FUSION : la chaine de premiers parents de HEAD y suit la base, "
            "elle ne contient aucun commit de la PR et la garde rendrait un vert "
            "vide. Le contenu des docs reste lu dans l'arbre de travail."
        ),
    )
    parser.add_argument("--json", action="store_true", help="sortie machine")
    args = parser.parse_args(argv)

    report = run(root=args.root, baseline=args.baseline, base=args.base, head=args.head)
    if args.json:
        print(json.dumps(report, ensure_ascii=False, indent=2))
    else:
        print(format_report(report))
    return 1 if report["findings"] else 0


if __name__ == "__main__":
    sys.exit(main())
