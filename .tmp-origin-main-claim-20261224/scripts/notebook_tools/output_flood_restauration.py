"""Declared restoration, read by ``check_output_flood.py``.

A PR may bring a notebook back to a version the repository already
published. The output-flood ratchet then sees a growth that is not one. This
module holds the whole exception: the marker read from the PR body, the
identity check against the history of the base, and the refusal wording. The
rule itself is stated in the docstring of ``check_output_flood.py``.
"""

import json
import re
import sys
from pathlib import Path

from check_output_failure_text import git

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


def self_test_restoration(compare):
    """Replay of the declared restoration on a throwaway git repository.

    v1 (60 output objects, published) -> v2 (2 objects, the base) -> v1
    again (the head): the ratchet sees a growth, and a declared restoration
    must open it -- but only with BOTH halves. Every other combination
    (identity alone, i.e. no body; marker naming another notebook; marker
    without a reason; marker on an unpublished content; declared restoration
    on an unreadable history) must stay blocking.

    ``compare`` is the ratchet's own comparison, passed in so that this
    module does not import the organ that imports it.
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
