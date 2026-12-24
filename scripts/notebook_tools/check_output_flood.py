"""Ratchet gate: a re-execution must not let a notebook's output-object count
explode per cell or in totality.

Issue: user report 2026-09-06 (Sudoku-15-Infer-CSharp.ipynb, then 45 434 lines).
A re-execution of the notebook on a machine where ``InferenceEngine.ShowProgress``
defaults to true made every Infer.NET run emit one dot PER ITERATION, and the
``.net-csharp`` kernel turns each ``Console.Write(".")`` into a separate
``stream`` output object. Measured on the committed artifact (cells 27/25/34/9/14/19
carrying 3018 / 2243 / 376 / 112 / 111 / 55 output objects -- 5 992 objects for the
whole notebook, 2 900 of them single dot characters).

The three surfaces consulted at merge time all returned CLEAN:

  1. ``output_type == "error"``: 0. The flood is stdout, not an exception.
  2. The failure-text / machine-path ratchet (check_output_failure_text.py): 0.
     A dot character is neither a tool-failure banner nor a path.
  3. The exec-count check: every cell carries a real ``execution_count``.

Surface 3 is what this file exists to close: nothing counted OUTPUT OBJECTS, so a
notebook could grow from ~29k to ~45k lines (26k -> 45k bytes of dot output
multiplied into 5 300+ objects) while every existing gate stayed green.

Two axes, both ratcheted 0 -> N against the merge base and capped with an
absolute floor:

  CELL    a code cell whose output-object count GREW beyond ``CELL_CAP``, or a
          cell ADDED by the branch already above ``CELL_CAP``.
  TOTAL   the notebook's summed output-object count GREW beyond ``TOTAL_CAP``.

Content objects only: a stream write that merely repaints one terminal
line -- ``\r``-prefixed with no newline, i.e. a tqdm/progress refresh --
is excluded on BOTH sides. Its count measures repaint RATE (machine
timing), not output volume: re-executing the same cell on a busier GPU
emits one extra object per repaint with byte-identical sources
(measured #21099: chatterbox sampling at 16-18 it/s vs the base run's
30-36 it/s, +106 objects, effective count 38 -> 38). A closed bar
(newline-terminated repaint) stays counted.

Cap calibration (measured on origin/main 2026-09-06): median per-cell output
count is 1, p99 is 40. The flood family starts at 55; the clear outliers above
CELL_CAP are the named degeneration and a few other legacy notebooks which the
ratchet leaves untouched unless they grow -- this is a ratchet, not a repo-wide
scold. Pre-existing debt is surfaced by ``--all`` (advisory sweep), never by the
gate.

Cells are matched BASE -> HEAD by nbformat cell ``id`` when both sides carry one,
falling back to positional index (the capability axis of the sibling does the
same thing); an id-aligned match survives cell insertions, so a PR that inserts a
benign cell before a legacy-flood cell is not misattributed. A notebook ADDED by
the branch has no baseline and is reported ADVISORY, never gated.

Usage:
    python check_output_flood.py <base-ref> [--json]
    python check_output_flood.py <base-ref> --pr-body-file <file>
    python check_output_flood.py --all [--json]
    python check_output_flood.py --self-test

Base ref is resolved to merge-base(base-ref, HEAD), same as the sibling.

Exit 1 iff at least one changed notebook grew either axis -- unless that
growth is a declared AND verified restoration (next section).

Declared restoration
--------------------
A PR may RESTORE a notebook to a byte-identical version that the repository
already carries: #34220 restores the Fort Boyard notebook that an in-place
migration had rewritten (#34102). The ratchet then compares the restored
version (60 output objects in one cell) with the migrated one (2 objects) and
reports a growth that is NOT a growth -- the 60 objects were already
published on main, and re-executing the notebook would DESTROY the
restoration.

The gate cannot tell that case from a real flood, so the author DECLARES the
restoration in the PR body and the gate VERIFIES it. The declaration is one
line, starting at the beginning of a line:

    output-flood: restauration assumee -- <notebook.ipynb> : <reason>

Both conditions must hold for the notebook to be accepted:

  1. the body carries such a marker naming THIS notebook, with a non-empty
     reason (an em-dash is accepted in place of ``--``; the notebook may be
     named by its file name or by its full path);
  2. the CURRENT content of the notebook (``git hash-object -- <path>``) is
     a blob that already existed AT THIS PATH in the history of the base
     (``git log --raw --no-abbrev --no-renames <base> -- <path>``, blobs
     before and after).

Neither condition suffices alone: a notebook that was never published stays
blocked (the marker alone would whitewash a fresh flood), and an old copy
brought back by a late branch IS a regression to catch (the identity alone
is not a declaration). A history that cannot be read (shallow or broken
clone) is reported UNVERIFIED, never "never published": the notebook stays
blocked, but nobody is sent to re-execute a restoration on a measurement
that did not take place. Without ``--pr-body-file``, or with an unreadable
file, the verdict is unchanged.
"""

import argparse
import json
import re
import sys
from pathlib import Path

# Reuse the sibling's git plumbing and notebook resolution so the two ratchets
# share one implementation of "what changed between the merge base and HEAD".
from check_output_failure_text import (
    EXCLUDE_MARKERS,
    changed_notebooks,
    git,
    renamed_notebooks,
    resolve_base,
    read_notebook_at,
)

CELL_CAP = 50
TOTAL_CAP = 400

# Founding commit, replayed by --self-test. 954d1cd7fef5 (v3 solver, PR #11828)
# grew Sudoku-15 from 29 665 to 44 173 lines by ADDING a v3-test cell carrying 376
# output objects (the parent already carried the 2243/3018 cells at 5 583 total).
SELF_TEST_COMMIT = "954d1cd7fef5"
SELF_TEST_MIN_CELL = 1
SELF_TEST_MIN_TOTAL = 100  # head total - base total on that commit (measured +372)

_MIN_NOTEBOOK_SAMPLES = 0


def _cell_key(cell, index):
    """nbformat v4.5 cell id when present, else a positional key."""
    cid = cell.get("id")
    return cid if cid else "@%d" % index


def _is_refresh_write(output):
    """Terminal repaint write: repaints ONE line, adds no content.

    tqdm and friends emit one ``\r``-prefixed write per repaint with no
    newline until the bar closes, so N repaints are ONE visual line and
    their object count measures repaint RATE, not output volume.
    Measured on #21099: chatterbox sampled at 16-18 it/s instead of the
    base run's 30-36 it/s -- +106 repaint objects, byte-identical
    sources, effective count unchanged (38 -> 38).
    """
    if output.get("output_type") != "stream":
        return False
    text = output.get("text", [])
    if isinstance(text, list):
        text = "".join(text)
    return text.startswith("\r") and "\n" not in text


def _is_import_echo(cell, output):
    """Markdown re-render echoed by a ``#!import`` replay.

    An import cell replays another notebook: the kernel echoes each of
    its markdown cells as ``display_data:text/markdown``. Those objects
    measure the IMPORTED notebook's prose, not this cell's output
    volume -- a kernel upgrade that echoes 27 instead of 20 of them
    (measured on Sudoku-04, #32751) is drift, not a flood. Excluded on
    both sides, only in import cells: a markdown display produced by a
    cell's own code stays counted.
    """
    if output.get("output_type") != "display_data":
        return False
    if set(output.get("data", {}) or {}) != {"text/markdown"}:
        return False
    source = cell.get("source", [])
    if isinstance(source, list):
        source = "".join(source)
    return source.lstrip().startswith("#!import")


def _cell_counts(nb):
    """{(id-or-positional-key): CONTENT-object count} for every code cell.

    Terminal repaint writes (see _is_refresh_write) and import markdown
    echoes (see _is_import_echo) are excluded: they are excluded on both
    sides of every comparison this module makes.
    """
    if not nb:
        return {}
    counts = {}
    for i, c in enumerate(nb.get("cells", []) or []):
        if c.get("cell_type") != "code":
            continue
        counts[_cell_key(c, i)] = sum(
            1 for o in (c.get("outputs", []) or [])
            if not _is_refresh_write(o) and not _is_import_echo(c, o))
    return counts


def analyze(base_nb, head_nb):
    """Pure per-notebook growth on two parsed notebooks.

    ``base_nb`` is None for a notebook ADDED by the branch (advisory, never
    gated). Returns one row dict (the shape ``compare`` aggregates).
    """
    added = base_nb is None
    bm, hm = _cell_counts(base_nb), _cell_counts(head_nb)

    b_total = sum(bm.values())
    h_total = sum(hm.values())

    cell_findings = []
    for key, count in hm.items():
        bc = bm.get(key)
        if bc is None:
            if count > CELL_CAP:
                cell_findings.append({"cell": key, "kind": "added",
                                      "head": count})
        elif count > bc and count > CELL_CAP:
            cell_findings.append({"cell": key, "kind": "grew",
                                  "base": bc, "head": count})

    total_finding = None
    if h_total > b_total and h_total > TOTAL_CAP:
        total_finding = {"base": b_total, "head": h_total,
                         "delta": h_total - b_total}

    # Regress only on non-adopted notebooks (a fresh notebook is advisory).
    regressed = (not added) and (bool(cell_findings) or total_finding is not None)
    return {
        "added": added,
        "base_total": b_total,
        "head_total": h_total,
        "cells": cell_findings,
        "total": total_finding,
        "regressed": regressed,
    }


def compare(base_ref, head_ref, paths, cwd=None, renames=None):
    """Per-notebook growth of each axis between two refs.

    ``head_ref`` is None for the working tree (same contract as the sibling).
    ``renames`` ({chemin tete: chemin base}, cf. ``renamed_notebooks``) lit la
    base a l'ancien chemin d'un carnet renomme -- sans lui, un pur renommage
    compte comme croissance de branche (#26381).
    """
    rows = []
    for path in paths:
        base_nb = read_notebook_at(base_ref, (renames or {}).get(path, path),
                                   cwd=cwd)
        head_nb = read_notebook_at(head_ref, path, cwd=cwd)
        if head_nb is None:
            continue
        row = analyze(base_nb, head_nb)
        row["notebook"] = path
        rows.append(row)
    return rows


def all_notebooks(cwd=None):
    """Every tracked deliverable notebook (advisory sweep)."""
    import subprocess
    out = subprocess.run(["git", "-c", "core.quotePath=false", "ls-files", "*.ipynb"], cwd=cwd,
                         capture_output=True, encoding="utf-8", errors="replace")
    if out.returncode != 0:
        return []
    paths = []
    for line in out.stdout.splitlines():
        posix = line.strip().replace("\\", "/")
        if posix and not any(m in "/" + posix for m in EXCLUDE_MARKERS):
            paths.append(posix)
    return sorted(paths)


# ---------------------------------------------------------------------------
# Declared restoration (see module docstring)
# ---------------------------------------------------------------------------

#: A valid marker names THIS notebook and carries a non-empty reason. Model:
#: ``_parse_pr_body_markers`` in detect_md_content_loss.py -- beginning of a
#: line, ``--`` or an em-dash (GitHub editors transpose one into the other),
#: and a notebook token compared as a SUFFIX so the CI runner's cwd and a
#: reviewer's habit (file name or full path) cannot change the verdict.
_RESTORATION_MARKER_RE = re.compile(
    r"^output-flood[ \t]*:[ \t]*restaura(?:ci|ti)[oó]n[ \t]+assum[eé]e"
    r"[ \t]*(?:--|\u2014)[ \t]*"
    r"(?P<nb>[^\n]+?)[ \t]*:[ \t]*(?P<reason>[^\n]*\S[^\n]*)$",
    re.MULTILINE,
)

MARKER_HINT = "output-flood: restauration assumee -- {nb} : <reason>"


def _marker_nb_token_matches(nb_token, notebook_name):
    """Does the token of a marker designate THIS notebook?

    Basename OR path ending with ``/basename``; a trailing ``/`` or ``:``
    glued to the token stays readable. Same predicate as the model's
    ``_marker_nb_token_matches`` (detect_md_content_loss.py), not imported
    from it: that module pulls ``scripts/translation/check_perimeter.py`` at
    import time, for the sake of a one-line predicate.
    """
    token = nb_token.strip().rstrip("/").rstrip(":")
    return token == notebook_name or token.endswith("/" + notebook_name)


def _parse_restoration_markers(pr_body, notebook_path):
    """Reasons declared for THIS notebook by a valid restoration marker.

    Pure regex on the PR body (no notebook read, no git ref). An incomplete
    marker -- other notebook, or no non-blank reason after the colon -- is
    IGNORED, i.e. it opens nothing.
    """
    if not pr_body:
        return []
    name = Path(notebook_path).name
    reasons = []
    for m in _RESTORATION_MARKER_RE.finditer(pr_body):
        if not _marker_nb_token_matches(m.group("nb"), name):
            continue
        reason = m.group("reason").strip()
        if reason:
            reasons.append(reason)
    return reasons


def _read_pr_body(pr_body_file):
    """PR body text, or ``""`` when absent or unreadable (behaviour unchanged)."""
    if not pr_body_file:
        return ""
    try:
        return Path(pr_body_file).read_text(encoding="utf-8", errors="replace")
    except OSError as exc:
        print("note: PR body unreadable (" + str(exc) + ") -- ratchet "
              "runs unchanged, no restoration can be accepted", file=sys.stderr)
        return ""


def _historical_blobs(base_ref, path, cwd=None):
    """Blob ids that ever existed at ``path`` in the history of ``base_ref``.

    ``git log --raw`` lists, for every commit that touched the path, the
    blob BEFORE and the blob AFTER; the union is every content this path
    has carried. All-zero ids (creation, deletion) are dropped. Returns
    ``None`` when the history itself cannot be read (shallow or broken
    clone): the caller must then say "unverified", not "never published".
    """
    out = git("log", "--format=", "--raw", "--no-abbrev", "--no-renames",
              base_ref, "--", path, cwd=cwd)
    if out is None:
        return None
    blobs = set()
    for line in out.splitlines():
        if not line.startswith(":"):
            continue
        parts = line.split()
        if len(parts) < 4:
            continue
        blobs.update(p for p in parts[2:4] if set(p) != {"0"})
    # The content AT the base itself is a published content too (a path whose
    # last change is a merge commit shows no raw line).
    at_base = git("rev-parse", "--verify", "-q", base_ref + ":" + path, cwd=cwd)
    if at_base and at_base.strip():
        blobs.add(at_base.strip())
    return blobs


def _current_blob(path, cwd=None):
    """Blob id of the notebook as it stands in the working tree.

    ``hash-object`` applies the path's own attributes (``*.ipynb text
    eol=lf``, core.autocrlf) the way a commit would, so the id compares to
    a stored blob on any platform.
    """
    out = git("hash-object", "--", path, cwd=cwd)
    return out.strip() if out and out.strip() else None


def restoration_identity(base_ref, path, cwd=None):
    """``(blob, known, readable)`` for the notebook's CURRENT content.

    ``blob`` is its id; ``known`` tells whether that blob was already
    published at this path in the history of ``base_ref``; ``readable`` is
    False when the history could not be read -- ``known`` is then False
    WITHOUT meaning "never published".
    """
    blob = _current_blob(path, cwd=cwd)
    published = _historical_blobs(base_ref, path, cwd=cwd)
    if published is None:
        return blob, False, False
    return blob, blob is not None and blob in published, True


def _restoration_refusal(base_ref, path, reasons, blob, known, readable):
    """Why a regressed notebook stays blocked; ``""`` for a plain flood.

    Says which half is missing when exactly one is present: the declaration
    without the published content (REFUSED), the published content without
    the declaration (UNDECLARED, with the marker to write). A declaration
    that could not be checked (history unreadable) is UNVERIFIED.
    """
    base12 = str(base_ref)[:12]
    if reasons and not readable:
        return (
            "RESTORATION UNVERIFIED: the PR body declares a restoration, "
            "but the history of " + base12 + " at this path could not be "
            "read here (git log failed: shallow or broken clone). The "
            "identity was NOT measured -- the notebook stays blocked, do "
            "not re-execute it; re-run on a complete clone.")
    if reasons and not known:
        return (
            "RESTORATION REFUSED: the PR body declares a restoration, but "
            "the current content is not a blob that ever existed at this "
            "path in the history of " + base12 + " -- it was never "
            "published, so this is a new flood: fix the source and "
            "re-execute, the marker opens nothing.")
    if known and not reasons:
        return (
            "RESTORATION UNDECLARED: the current content is blob "
            + str(blob)[:12] + ", already published at this path in the "
            "history of " + base12 + ". If this IS a restoration, declare "
            "it in the PR body, at the beginning of a line: `"
            + MARKER_HINT.format(nb=path) + "`.")
    return ""


def apply_restorations(rows, base_ref, pr_body, cwd=None):
    """Split the regressed rows into ``(blocking, restored)``.

    A notebook opens on BOTH halves -- a marker naming it (the declaration)
    AND a current content already published at its path (the identity);
    either alone stays blocking. A restored row leaves the blocking list
    and keeps an explicit trace (``restored``, ``restored_blob``,
    ``restored_reason``); a refused, undeclared or unverified one stays
    blocking with a ``restoration_note`` saying why.
    """
    blocking, restored = [], []
    for row in rows:
        if not row.get("regressed"):
            continue
        path = row["notebook"]
        reasons = _parse_restoration_markers(pr_body, path)
        blob, known, readable = restoration_identity(base_ref, path, cwd=cwd)
        if reasons and known:
            row["restored"] = True
            row["restored_blob"] = blob
            row["restored_reason"] = reasons[0]
            restored.append(row)
            continue
        note = _restoration_refusal(base_ref, path, reasons, blob, known,
                                    readable)
        if note:
            row["restoration_note"] = note
        blocking.append(row)
    return blocking, restored


def _self_test_restoration():
    """Replay of the declared restoration on a throwaway git repository.

    v1 (60 output objects, published) -> v2 (2 objects, the base) -> v1
    again (the head): the ratchet sees a growth, and a declared restoration
    must open it -- but only with BOTH halves. Every other combination
    (identity alone, i.e. no body; marker naming another notebook; marker
    without a reason; marker on an unpublished content; declared restoration
    on an unreadable history) must stay blocking.
    """
    import subprocess
    import tempfile

    path = "Series/NB.ipynb"
    failures = []

    def nb_text(n):
        return json.dumps({"cells": [{"cell_type": "code", "id": "a",
                                      "outputs": [{}] * n}]})

    def run(tmp, *args):
        return subprocess.run(
            ["git", "-c", "user.name=self-test",
             "-c", "user.email=self-test@example.invalid",
             "-c", "commit.gpgsign=false", *args],
            cwd=tmp, capture_output=True, encoding="utf-8",
            errors="replace", check=False)

    with tempfile.TemporaryDirectory(prefix="flood-restoration-") as tmp:
        if run(tmp, "init", "-q").returncode != 0:
            print("SKIP restoration replay: git unavailable")
            return []

        def commit(n):
            target = Path(tmp, path)
            target.parent.mkdir(parents=True, exist_ok=True)
            target.write_bytes(nb_text(n).encode("utf-8"))
            run(tmp, "add", path)
            run(tmp, "commit", "-q", "-m", "v" + str(n))

        commit(60)                                   # v1, published
        commit(2)                                    # v2, the base (migrated)
        base = run(tmp, "rev-parse", "HEAD").stdout.strip()
        commit(60)                                   # v1 restored: the head

        marker = ("output-flood: restauration assumee -- " + path
                  + " : old copy brought back (#34220)\n")

        def rows_now():
            # The head is read from the COMMIT (HEAD), not from the working
            # tree: the replay must not depend on the caller's directory.
            return [dict(r) for r in compare(base, "HEAD", [path], cwd=tmp)]

        base_rows = rows_now()
        if not base_rows or not base_rows[0]["regressed"]:
            failures.append("restoration replay: v1 -> v2 -> v1 not a growth")
            return failures

        blocking, restored = apply_restorations(rows_now(), base, marker, cwd=tmp)
        if len(restored) != 1 or blocking:
            failures.append("declared + published restoration not accepted")

        blocking, restored = apply_restorations(rows_now(), base, "", cwd=tmp)
        if restored or len(blocking) != 1:
            failures.append("undeclared restoration accepted")
        elif "UNDECLARED" not in blocking[0].get("restoration_note", ""):
            failures.append("undeclared restoration: no marker hint")

        blocking, restored = apply_restorations(
            rows_now(), base,
            "output-flood: restauration assumee -- Autre.ipynb : x\n", cwd=tmp)
        if restored or len(blocking) != 1:
            failures.append("marker naming another notebook accepted")

        blocking, restored = apply_restorations(
            rows_now(), base,
            "output-flood: restauration assumee -- " + path + " : \n", cwd=tmp)
        if restored or len(blocking) != 1:
            failures.append("marker without a reason accepted")

        # Unpublished content: the marker alone opens nothing.
        Path(tmp, path).write_bytes(nb_text(80).encode("utf-8"))
        blocking, restored = apply_restorations(rows_now(), base, marker, cwd=tmp)
        if restored or len(blocking) != 1:
            failures.append("marker on an unpublished content accepted")
        elif "REFUSED" not in blocking[0].get("restoration_note", ""):
            failures.append("unpublished content: no refusal note")

        # An unreadable history (shallow or broken clone) is UNVERIFIED,
        # never "never published": blocked, but nobody is told to re-execute.
        blocking, restored = apply_restorations(
            rows_now(), "0" * 40, marker, cwd=tmp)
        if restored or len(blocking) != 1:
            failures.append("declared restoration accepted on unreadable history")
        elif "UNVERIFIED" not in blocking[0].get("restoration_note", ""):
            failures.append("unreadable history: no UNVERIFIED note")

    print("restoration replay: v1 -> v2 -> v1, declared + published opened,"
          " 5 combinations held blocking")
    return failures


def self_test(cwd=None):
    """Positive and negative control, then the founding-commit replay.

    A detector that cannot be shown to fire is indistinguishable from one that
    is unplugged -- the same contract that keeps the sibling honest.
    """
    failures = []

    def _nb(code_cells, added=False):
        """Build a synthetic notebook from [(id, outputs)]; None base = added."""
        return None if added else {
            "cells": [{"cell_type": "code", "id": k, "outputs": [{}] * n}
                      for k, n in code_cells]}

    def _analyze(base_cells, head_cells, added=False):
        return analyze(_nb(base_cells, added), _nb(head_cells))

    # 1. existing cell floods
    if not _analyze([("a", 3)], [("a", 3018)])["cells"]:
        failures.append("existing-cell flood (3 -> 3018) not flagged")
    # 2. added cell above cap
    if not any(c["cell"] == "b" for c in _analyze([("a", 3)], [("a", 3), ("b", 80)])["cells"]):
        failures.append("added flooding cell (80) not flagged")
    # 3. benign growth stays silent
    if _analyze([("a", 5)], [("a", 12)])["cells"]:
        failures.append("benign growth (5 -> 12) flagged")
    # 4. improvement stays silent (3018 -> 500)
    if _analyze([("a", 3018)], [("a", 500)])["cells"]:
        failures.append("flood reduction (3018 -> 500) flagged")
    # 5. new benign cell stays silent
    if _analyze([("a", 3)], [("a", 3), ("b", 40)])["cells"]:
        failures.append("benign new cell (40) flagged")
    # 6. index-shift is not misattributed: insert benign cell before a legacy
    #    flooded (but unchanged) cell. Id-alignment must NOT flag the legacy one.
    if any(c["cell"] == "a" for c in _analyze([("a", 3000)], [("zz", 10), ("a", 3000)])["cells"]):
        failures.append("legacy flooded cell flagged after benign insert")
    # 7. diffuse flood across many cells catches TOTAL (40 cells 5 -> 30)
    if not _analyze([(f"c{i}", 5) for i in range(40)],
                    [(f"c{i}", 30) for i in range(40)])["total"]:
        failures.append("diffuse flood (40 cells 5->30) not flagged on TOTAL")
    # 8. added notebook is advisory, not gated
    if _analyze([], [("a", 800)], added=True)["regressed"]:
        failures.append("added notebook gated instead of advisory")

    # 9. repaint-only growth is not a flood: 3 -> 3 content + 500
    #    refresh writes stays silent (measured #21099: +106 refresh
    #    objects on a busier GPU, effective count 38 -> 38).
    repaint = {"output_type": "stream", "name": "stderr",
               "text": "\rSampling:  50%|#####     | 500/1000"}
    nb9b = {"cells": [{"cell_type": "code", "id": "a",
                       "outputs": [{}] * 3}]}
    nb9h = {"cells": [{"cell_type": "code", "id": "a",
                       "outputs": [{}] * 3 + [repaint] * 500}]}
    if analyze(nb9b, nb9h)["cells"] or analyze(nb9b, nb9h)["total"]:
        failures.append("repaint-only growth (3 -> 3+500 refresh) flagged")

    # 10. refresh writes must not MASK a real flood: same cell also
    #     growing 3 -> 303 content objects still fires.
    nb10h = {"cells": [{"cell_type": "code", "id": "a",
                        "outputs": [{}] * 303 + [repaint] * 500}]}
    if not analyze(nb9b, nb10h)["cells"]:
        failures.append("content flood (3 -> 303) masked by refresh writes")

    # 11. a CLOSED bar (newline-terminated repaint) is content: 60 of
    #     them above the cap still fires.
    closed = {"output_type": "stream", "name": "stderr",
              "text": "\rSampling: 100%|##########| 1000/1000\n"}
    nb11h = {"cells": [{"cell_type": "code", "id": "a",
                        "outputs": [{}] * 3 + [closed] * 60}]}
    if not analyze(nb9b, nb11h)["cells"]:
        failures.append("newline-terminated repaint excluded from count")

    # 12. import markdown-echo growth is not a flood: a #!import cell
    #     echoing 20 -> 27 markdown renders of the imported notebook
    #     stays silent (measured Sudoku-04 #32751: kernel drift, the
    #     computational outputs -- stream/plain/html -- unchanged).
    md_echo = {"output_type": "display_data", "data": {"text/markdown": "## x"}}
    nb12b = {"cells": [{"cell_type": "code", "id": "imp",
                        "source": ["#!import Other.ipynb"],
                        "outputs": [md_echo] * 20}]}
    nb12h = {"cells": [{"cell_type": "code", "id": "imp",
                        "source": ["#!import Other.ipynb"],
                        "outputs": [md_echo] * 27 + [{}] * 30}]}
    if analyze(nb12b, nb12h)["cells"] or analyze(nb12b, nb12h)["total"]:
        failures.append("import markdown-echo growth (20 -> 27) flagged")

    # 13. markdown echoes in a NON-import cell are content: 3 -> 60
    #     display_data:text/markdown from the cell's own code still fires.
    nb13h = {"cells": [{"cell_type": "code", "id": "a",
                        "source": ["Display(Markdown(\"x\"))"],
                        "outputs": [{}] * 3 + [md_echo] * 60}]}
    if not analyze(nb9b, nb13h)["cells"]:
        failures.append("markdown flood in non-import cell masked")

    # 14. declared restoration: the MARKER parser is pure. A marker naming
    #     ANOTHER notebook, or without a reason, opens nothing; a marker
    #     that does not start a line is not a marker.
    body14 = (
        "output-flood: restauration assumee -- Series/NB.ipynb : old copy (#34220)\n"
        "output-flood: restauration assumée — NB-Autre.ipynb : autre carnet\n"
        "output-flood: restauration assumee -- Series/NB.ipynb :   \n"
        "texte output-flood: restauration assumee -- Series/NB.ipynb : pas en tete\n"
    )
    got14 = _parse_restoration_markers(body14, "Series/NB.ipynb")
    if got14 != ["old copy (#34220)"]:
        failures.append("restoration marker parser: " + repr(got14))

    # 15. declared restoration, git-backed: v1 (published) -> v2 (base) ->
    #     v1 again (head). The marker AND the published blob open the
    #     notebook; either half alone, an unpublished content, or no body
    #     keeps it blocked.
    failures += _self_test_restoration()

    # 16. the PR body file: absent or unreadable means NO body -- the
    #     ratchet then runs unchanged (no restoration can open anything);
    #     a readable file yields its text.
    import os
    import tempfile
    if _read_pr_body("") != "":
        failures.append("absent --pr-body-file read as a body")
    absent = os.path.join(tempfile.gettempdir(),
                          "flood-absent-body-" + str(os.getpid()) + ".md")
    if _read_pr_body(absent) != "":
        failures.append("unreadable --pr-body-file read as a body")
    with tempfile.NamedTemporaryFile("w", suffix=".md", delete=False,
                                     encoding="utf-8") as handle:
        handle.write("output-flood: restauration assumee -- X.ipynb : raison\n")
        body_file = handle.name
    if "restauration assumee" not in _read_pr_body(body_file):
        failures.append("readable --pr-body-file not read")
    try:
        os.unlink(body_file)
    except OSError:
        pass

    # Replay the founding commit against its parent.
    if git("cat-file", "-e", SELF_TEST_COMMIT, cwd=cwd) is None:
        print("SKIP replay: " + SELF_TEST_COMMIT[:12] + " not in this clone")
    else:
        parent = SELF_TEST_COMMIT + "^"
        paths = changed_notebooks(parent, SELF_TEST_COMMIT, cwd=cwd)
        rows = compare(parent, SELF_TEST_COMMIT, paths, cwd=cwd)
        n_cell = sum(len(r["cells"]) for r in rows)
        n_total = sum(1 for r in rows if r["total"] is not None)
        d_total = sum((r["total"] or {}).get("delta", 0) for r in rows)
        print("replay " + SELF_TEST_COMMIT[:12] + ": " + str(len(paths))
              + " notebooks, CELL flood " + str(n_cell)
              + ", TOTAL delta +" + str(d_total))
        if n_cell < SELF_TEST_MIN_CELL:
            failures.append("replay CELL flood " + str(n_cell) + " < "
                            + str(SELF_TEST_MIN_CELL) + " expected")
        if d_total < SELF_TEST_MIN_TOTAL:
            failures.append("replay TOTAL delta +" + str(d_total) + " < +"
                            + str(SELF_TEST_MIN_TOTAL) + " expected")

    for f in failures:
        print("SELF-TEST FAIL: " + f)
    if failures:
        return 1
    print("SELF-TEST OK: witnesses matched, benign growth silent, replay fires")
    return 0


def main(argv=None):
    ap = argparse.ArgumentParser(
        description="Ratchet: no NEW output-object explosion in a notebook."
                    " Counts output objects per code cell and per notebook, "
                    "against the merge base.")
    ap.add_argument("base", nargs="?",
                    help="Base git ref (CI: origin/<base branch>)")
    ap.add_argument("--all", action="store_true",
                    help="Advisory sweep of every tracked notebook (no gate)")
    ap.add_argument("--self-test", action="store_true",
                    help="Positive + negative control, then replay the founding"
                         " commit")
    ap.add_argument("--json", action="store_true", dest="as_json")
    ap.add_argument("--pr-body-file", default="",
                    help="File holding the PR body. A declared restoration "
                         "(`output-flood: restauration assumee -- <notebook> "
                         ": <reason>`) opens a notebook whose current content "
                         "is a blob already published at that path. Absent or "
                         "unreadable file: behaviour unchanged.")
    args = ap.parse_args(argv)

    if args.self_test:
        return self_test()

    if args.all:
        head = None
        rows = []
        for path in all_notebooks():
            H = read_notebook_at(None, path)
            if H is None:
                continue
            cm = _cell_counts(H)
            tot = sum(cm.values())
            # Absolute floor for the sweep: report cells above CELL_CAP.
            big = [(k, n) for k, n in cm.items() if n > CELL_CAP]
            if big or tot > TOTAL_CAP:
                rows.append({"notebook": path, "cells_above_cap": big,
                             "total": tot})
        if args.as_json:
            print(json.dumps({"mode": "sweep", "notebooks": len(rows),
                              "rows": rows}, indent=2, ensure_ascii=False))
        else:
            print("ADVISORY sweep (" + str(len(rows))
                  + " notebook(s) with a cell above " + str(CELL_CAP)
                  + " objects or a total above " + str(TOTAL_CAP) + ")")
            for r in rows:
                print("  " + r["notebook"] + "  total=" + str(r["total"])
                      + "  cells=" + str([c for c, n in r["cells_above_cap"]]))
        return 0

    if not args.base:
        ap.error("base ref required (or --all / --self-test)")

    base = resolve_base(args.base)
    paths = changed_notebooks(base)
    rows = compare(base, None, paths, renames=renamed_notebooks(base))
    body = _read_pr_body(args.pr_body_file)
    bad, restored = apply_restorations(
        [r for r in rows if r["regressed"]], base, body)

    if args.as_json:
        print(json.dumps({"base_ref": args.base, "merge_base": base,
                          "changed": len(paths), "regressions": len(bad),
                          "restored": len(restored),
                          "rows": rows}, indent=2, ensure_ascii=False))
    else:
        print("base " + str(args.base) + " -> merge-base " + base[:12]
              + " | " + str(len(paths)) + " changed notebooks | "
              + str(len(bad)) + " regressed | " + str(len(restored))
              + " restored (declared)")
        for r in rows:
            if r.get("added") and (r["cells"] or r["total"]):
                print("  ADVISORY (added by this branch, no baseline) "
                      + r["notebook"])
        for r in restored:
            print("RESTORED " + r["notebook"] + " = blob "
                  + r["restored_blob"][:12])
            print("  declared: " + r["restored_reason"])
        for r in bad:
            print("\nFAIL " + r["notebook"])
            for cf in r["cells"]:
                if cf["kind"] == "grew":
                    print("  CELL: " + cf["cell"] + " " + str(cf["base"]) + " -> "
                          + str(cf["head"]) + " outputs (+"
                          + str(cf["head"] - cf["base"]) + ")")
                else:
                    print("  CELL (added): " + cf["cell"] + " "
                          + str(cf["head"]) + " outputs at birth")
            if r["total"]:
                t = r["total"]
                print("  TOTAL: " + str(t["base"]) + " -> " + str(t["head"])
                      + " (+" + str(t["delta"]) + ")")
            if r.get("restoration_note"):
                print("  " + r["restoration_note"])
        if bad:
            print("\nContent-object growth (terminal repaint writes -- "
                  "\\r with no newline -- are already excluded on both "
                  "sides): typically a loop printing one output object per "
                  "iteration (ShowProgress, per-line Console.Write in a "
                  "loop, one display per table row). Fix the source and "
                  "RE-EXECUTE; never hand-edit a committed output "
                  "(Stop & Repair).")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
