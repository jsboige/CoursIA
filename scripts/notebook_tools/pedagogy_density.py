#!/usr/bin/env python3
"""Measure pedagogy DENSITY (prose per code cell) per notebook (#10479 Grain 2).

The user's observation (2026-08-11) was that the introductive part of a series
can lack pedagogical notes in markdown. The metric the user proposed --
percentage of markdown -- was MEASURED and detects nothing: on the five
incriminated Lean notebooks the markdown share was 44-51%, with no run of >=3
code cells without prose between. The metric that discriminates is **chars of
prose per code cell** -- how much text accompanies each thing to explain:

    chars / cellule code = sum(len(markdown cell sources)) / count(code cells)

Calibration (this tool's definition, verified against the issue table): for
every notebook published in #10479, the raw ``len()`` of the joined markdown
sources divided by the code-cell count reproduces the published value EXACTLY
(Lean-15b 1126=1126, Lean-13 1985=1985; and the post-enrichment values
Lean-2 1620, Lean-4 2100, Lean-5 1039, Lean-6 1263 on the enriched files).
Whitespace and newlines count: the length is the raw source length.

This is the missing ORGAN for that observation: it wires the density measure to
PRs, exactly as check_pr_exercises.py did for the >=3 exercises convention
(#8814). It is ADVISORY by design (issue #10479 acceptance): it always exits 0;
the actionable payload is the ``pedagogy-density-below-threshold`` LABEL the
workflow poses, never the green conclusion of the job (green by construction --
the same trap that let #8797 through for exercises).

Consumes, never re-implements, the corpus/kind classification of
``count_exercises.py`` (issue #10479 acceptance): the out-of-corpus kinds
(artifact/template/vendored/archive/legacy/tooling/student) and the setup
exemption are imported, not duplicated -- the label and the canonical tool must
not diverge. The density floor applies to the ``standard`` AND ``lean`` kinds
(the series that motivated the issue is a Lean series); a ``setup`` notebook is
exempt (environment scaffolding has no prose budget); an out-of-corpus notebook
is exempt. The md% share is REPORTED but never the criterion (measured: it
cannot discriminate).

A SECOND label, ``pedagogy-density-unmeasured``, covers notebooks the tool could
not read (JSON parse failure) or that have no code cell to divide by. This is
the #8819 lesson applied to density: "I could not measure" and "I measured, it
is below threshold" call for different reactions, so they never collapse into
one label -- and the summary never claims conformity while ``unmeasured > 0``.

Usage:
    python pedagogy_density.py                                   # whole corpus
    python pedagogy_density.py MyIA.AI.Notebooks/SymbolicAI/Lean # one family
    python pedagogy_density.py path/to/a.ipynb path/to/b.ipynb   # explicit
    python pedagogy_density.py --paths a.ipynb --json
    git diff --name-only BASE HEAD -- '*.ipynb' \\
        | python pedagogy_density.py --stdin --json

Always exits 0 (advisory): the signal is the label, not this exit code.
Sole exception -- ``--check-orphans`` exits 1 when the baseline and the tracked
tree disagree in a way that costs the ratchet a reference: #13815
``ORPHAN_KEY`` (a key with no file) or #16122 ``LOST_KEY`` (a rename that
deleted a key instead of moving it -- the #15917 regression). It also REPORTS
``UNKEYED_FILE``, the inventory of judged notebooks the baseline does not key;
that inventory is not a failure (measured: mostly notebooks added after the
baseline freeze, never under the ratchet). That mode is a correctness check,
not a pedagogical judgement: its non-zero is a verdict, never a crash. Each
direction is printed under its own label so the message names which question
failed.
"""

from __future__ import annotations

import argparse
import json
import sys
from dataclasses import asdict, dataclass, field
from pathlib import Path

# Import the canonical classification rather than re-implementing it (issue
# #10479 acceptance: the two must not diverge).
_TOOLS_DIR = Path(__file__).resolve().parent
if str(_TOOLS_DIR) not in sys.path:
    sys.path.insert(0, str(_TOOLS_DIR))

from count_exercises import (  # noqa: E402
    EXCLUDE_DIRS,
    NOTEBOOKS_DIR,
    OUT_OF_CORPUS_KINDS,
    classify_notebook,
)

#: The density floor: chars of markdown prose per code cell. Calibrated on the
#: Lean series (#10479): the five language-teaching notebooks stood at 303-550
#: chars/code-cell vs ~2000 in the applied notebooks; the floor is the bottom
#: of the applied band (Lean-18 at 1056, Lean-15b at 1126), not its mean (a
#: homage-notebook target unsuited to a learning notebook).
DENSITY_THRESHOLD = 1200

#: Kinds judged against the density floor. ``standard`` is the ordinary course
#: notebook; ``lean`` stays in the density corpus even though the exercises
#: rule exempts it (0-2) -- the series that motivated this organ IS a Lean
#: series, so exempting Lean would make the tool detect nothing where it is
#: needed. The exercises exemption and the density exemption are different
#: rules with different rationales; each consumes ``classify_notebook`` and
#: applies its own judgment on top.
DENSITY_JUDGED_KINDS = frozenset({"standard", "lean"})

#: Label for "measured, below the density floor" (issue #10479 acceptance).
LABEL_NAME = "pedagogy-density-below-threshold"
#: A SECOND, distinct label for notebooks the tool could NOT measure (issue
#: #8819 lesson, transposed): unparseable JSON or zero code cells. Never
#: collapsed into the below-threshold label.
LABEL_UNMEASURED = "pedagogy-density-unmeasured"

#: Baseline file (issue #10479 amendment, 2026-08-11 19:31Z): the tool records
#: the density of every tracked pedagogical notebook from Phase 1 onward, so
#: the Phase-2 regression ratchet ("do not grow") is never retro-fitted on an
#: already-reworked corpus. The metric is CONTINUOUS (float per notebook), not
#: a set of hashes. Population derives from `git ls-files` (amendment
#: 19:40Z), never an rglob -- untracked files would silently skew it.
BASELINE_FILE = _TOOLS_DIR / "pedagogy_density_baseline.json"
BASELINE_FRAGMENTS_DIR = BASELINE_FILE.with_name("pedagogy_density_baseline.d")

#: A UNKEYED_FILE is reported for every judged notebook the baseline does not
#: key, because that is the population the ratchet silently exempts (#16122).
#: It is NOT what the gate fails on, and the distinction is measured, not
#: stylistic: on 2026-09-15 the baseline holds 811 keys while the judged tracked
#: population is 1094, and the 283 un-keyed notebooks were almost all ADDED on
#: 2026-09-07..13 -- i.e. after the 2026-08-11 freeze ("burn down, do not grow",
#: confirmed over 7 baseline-touching commits whose ``count`` stayed 811 through
#: two large rename waves). Failing on the inventory would therefore redden every
#: PR that ADDS a notebook -- a brand-new notebook was never under the ratchet,
#: so its absence weakens nothing -- and the fleet would inherit a gate that
#: cries on its most common change.
#:
#: What the gate DOES fail on is the regression the #15917 incident actually
#: produced: a notebook that HELD a key and lost it while remaining tracked
#: (a renumber whose key was deleted rather than moved). That one is a real loss
#: -- the ratchet drops a reference it used to hold -- and it is detectable
#: exactly, by pairing the baseline's keys with git's rename detection against
#: the change's base (``--base``), so it needs no allowance file and cannot be
#: confused with the growth of the corpus.

#: Acceptance #1 of #16122 asks the organ to name the unkeyed files, not merely
#: count them: a count says the ratchet exempts something without saying WHAT.
#: The listing is bounded because that inventory is 283 entries on main -- an
#: unbounded dump would flood every PR log (it is reported on the failing path
#: too, deliberately). The head is what a reader recognises the families from;
#: the tail is announced rather than silently dropped.
UNKEYED_LIST_CAP = 20


@dataclass
class DensityVerdict:
    """One notebook's density verdict, with the evidence the label needs."""

    path: str
    kind: str
    exempt: bool  # exempt from the density floor (out of corpus, or setup)
    threshold: int  # the floor it would be judged against (1200), for display
    prose_chars: int  # total markdown source chars
    code_cells: int
    md_cells: int
    density: int | None  # chars per code cell; None if exempt or unmeasured
    md_pct: float | None  # reported, never the criterion (#10479 measurement)
    status: str  # 'below_threshold' | 'ok' | 'exempt' | 'unmeasured'
    detail: str = ""


@dataclass
class DensityResult:
    """Aggregate verdict over all scanned notebooks."""

    below_threshold: list[DensityVerdict] = field(default_factory=list)
    ok: list[DensityVerdict] = field(default_factory=list)
    exempt: list[DensityVerdict] = field(default_factory=list)
    unmeasured: list[DensityVerdict] = field(default_factory=list)

    def as_payload(self) -> dict:
        """Machine-readable payload for the workflow to decide the labels.

        Issue #8819 applied to density: a notebook the tool could not measure is
        NOT conforming -- it is UNMEASURED. The summary exposes ``unmeasured``
        FIRST, and carries TWO labels: ``below_threshold`` (measured, below the
        floor) and ``unmeasured`` (could not measure). The workflow raises each
        when its count is > 0 and never claims "all meet the floor" while
        ``unmeasured > 0``.
        """
        n_below = len(self.below_threshold)
        n_un = len(self.unmeasured)
        n_ok = len(self.ok)
        n_exempt = len(self.exempt)
        return {
            "labels": {
                "below_threshold": {"name": LABEL_NAME, "count": n_below},
                "unmeasured": {"name": LABEL_UNMEASURED, "count": n_un},
            },
            "summary": {
                # unmeasured FIRST: a glance makes the gap obvious (#8819).
                "unmeasured": n_un,
                "total": n_below + n_ok + n_exempt + n_un,
                "judged": n_below + n_ok + n_un,  # subject to the floor
                "exempt": n_exempt,  # out of corpus, or setup
                "below_threshold": n_below,
            },
            "below_threshold": [asdict(v) for v in self.below_threshold],
            "ok": [asdict(v) for v in self.ok],
            "exempt": [asdict(v) for v in self.exempt],
            "unmeasured": [asdict(v) for v in self.unmeasured],
        }


def _cell_source(cell: dict) -> str:
    """The cell source as one string (nbformat may store a list of lines)."""
    src = cell.get("source", "")
    if isinstance(src, list):
        return "".join(src)
    return src or ""


def _measure(path: Path) -> tuple[int, int, int, int]:
    """Return ``(prose_chars, code_chars, n_code, n_md)`` for a notebook.

    ``prose_chars`` is the raw length of every markdown cell source -- the
    definition calibrated against the #10479 table (whitespace and newlines
    count). ``code_chars`` (raw length of every code cell source) feeds the
    REPORTED markdown share. Raises ValueError on JSON parse failure.
    """
    try:
        data = json.loads(path.read_text(encoding="utf-8"))
    except (OSError, json.JSONDecodeError) as exc:  # unreadable = unmeasured
        raise ValueError(f"cannot parse: {exc}") from exc
    md_chars = 0
    code_chars = 0
    n_code = 0
    n_md = 0
    for cell in data.get("cells", []):
        ctype = cell.get("cell_type")
        if ctype == "markdown":
            md_chars += len(_cell_source(cell))
            n_md += 1
        elif ctype == "code":
            code_chars += len(_cell_source(cell))
            n_code += 1
    return md_chars, code_chars, n_code, n_md


def check_paths(paths: list[Path]) -> DensityResult:
    """Classify + measure each path, bucketing by density status.

    A notebook is ``below_threshold`` only when it is a density-judged kind
    (standard or lean), measurable (>=1 code cell, parseable), and its
    chars-per-code-cell is below :data:`DENSITY_THRESHOLD`. A ``setup`` or
    out-of-corpus notebook is exempt -- the classification is CONSUMED from
    ``count_exercises.py``, not re-decided here.
    """
    result = DensityResult()
    for path in paths:
        kind, _ = classify_notebook(path)
        exempt = kind in OUT_OF_CORPUS_KINDS or kind == "setup"
        if exempt:
            result.exempt.append(
                DensityVerdict(
                    path=str(path), kind=kind, exempt=True,
                    threshold=DENSITY_THRESHOLD, prose_chars=0, code_cells=0,
                    md_cells=0, density=None, md_pct=None, status="exempt",
                    detail=(
                        f"exempt from the density floor (kind={kind}) -- "
                        "the rule does not apply"
                    ),
                )
            )
            continue
        try:
            prose_chars, code_chars, n_code, n_md = _measure(path)
        except ValueError as exc:
            result.unmeasured.append(
                DensityVerdict(
                    path=str(path), kind=kind, exempt=False,
                    threshold=DENSITY_THRESHOLD, prose_chars=0, code_cells=0,
                    md_cells=0, density=None, md_pct=None, status="unmeasured",
                    detail=str(exc),
                )
            )
            continue
        if n_code == 0:
            result.unmeasured.append(
                DensityVerdict(
                    path=str(path), kind=kind, exempt=False,
                    threshold=DENSITY_THRESHOLD, prose_chars=prose_chars,
                    code_cells=0, md_cells=n_md, density=None, md_pct=None,
                    status="unmeasured",
                    detail="no code cell to divide by -- density undefined",
                )
            )
            continue
        density = prose_chars // n_code
        # Reported, never the criterion: #10479 measured that the markdown
        # share alone cannot discriminate (44-51% on both sides of the gap).
        md_pct = round(100 * prose_chars / max(prose_chars + code_chars, 1), 1)
        status = "ok" if density >= DENSITY_THRESHOLD else "below_threshold"
        verdict = DensityVerdict(
            path=str(path), kind=kind, exempt=False,
            threshold=DENSITY_THRESHOLD, prose_chars=prose_chars,
            code_cells=n_code, md_cells=n_md, density=density,
            md_pct=md_pct, status=status,
        )
        if density < DENSITY_THRESHOLD:
            result.below_threshold.append(verdict)
        else:
            result.ok.append(verdict)
    return result


def _collect_paths(argv_paths: list[str], from_stdin: bool) -> list[Path]:
    """Resolve targets from CLI args and/or stdin into notebook paths.

    A target may be a notebook file OR a directory (globbed for ``*.ipynb``
    under it, skipping the canonical excluded dirs). Blank lines and duplicates
    are dropped; non-existent targets are warned and skipped.
    """
    raw: list[str] = list(argv_paths)
    if from_stdin:
        raw += [ln.strip() for ln in sys.stdin if ln.strip()]
    seen: set[str] = set()
    paths: list[Path] = []
    for r in raw:
        if r in seen:
            continue
        seen.add(r)
        p = Path(r)
        if p.is_dir():
            paths.extend(
                q for q in _glob_notebooks(p)
                if str(q) not in seen and not seen.add(str(q))
            )
            continue
        if not p.exists():
            print(f"warning: {r} does not exist (deleted?), skipping", file=sys.stderr)
            continue
        if p.suffix != ".ipynb":
            continue
        paths.append(p)
    return paths


def _glob_notebooks(directory: Path) -> list[Path]:
    """All ``*.ipynb`` under ``directory``, skipping canonical excluded dirs.

    Consumes :data:`EXCLUDE_DIRS` from ``count_exercises.py`` so the scan mode
    and the fleet scan see the same world.
    """
    out: list[Path] = []
    for p in sorted(directory.rglob("*.ipynb")):
        if any(part in EXCLUDE_DIRS for part in p.parts):
            continue
        if p.name.startswith("."):  # .ipynb_checkpoints/* (also in EXCLUDE_DIRS)
            continue
        out.append(p)
    return out


def _baseline_population() -> list[Path]:
    """Tracked pedagogical notebooks, derived from ``git ls-files``.

    The population of the density baseline (#10479 amendment 19:40Z): exactly
    the notebooks git tracks, never an rglob -- untracked files (papermill
    ``_output.ipynb``, scratchpads) would inflate the population and skew the
    stored values. The kind filter (density-judged kinds only: standard +
    lean) drops setup and out-of-corpus notebooks, mirroring the 859
    "notebooks suivis" figure of the amendment.
    """
    import subprocess

    repo_root = _TOOLS_DIR.parents[1]  # scripts/notebook_tools -> repo root
    listed = subprocess.run(
        ["git", "-C", str(repo_root), "-c", "core.quotepath=false", "ls-files", "--", "MyIA.AI.Notebooks/**/*.ipynb"],
        capture_output=True, text=True, encoding="utf-8", errors="replace", check=True,
    ).stdout.splitlines()
    out: list[Path] = []
    for line in listed:
        p = Path(line)
        if any(part in EXCLUDE_DIRS for part in p.parts):
            continue
        kind, _ = classify_notebook(p)
        if kind in DENSITY_JUDGED_KINDS:
            out.append(p)
    return out


_BASELINE_COMMENT = (
    "Pedagogy-density baseline (#10479). Burn down, do not grow. "
    "One float per TRACKED pedagogical notebook: chars of markdown "
    "prose per code cell (continuous metric). Population: "
    "`git ls-files 'MyIA.AI.Notebooks/**/*.ipynb'` minus EXCLUDE_DIRS "
    "minus setup/out-of-corpus kinds. Regenerate with: "
    "python scripts/notebook_tools/pedagogy_density.py --update-baseline"
)


class BaselineUnreadable(RuntimeError):
    """A baseline artifact EXISTS but cannot be read.

    An unreadable baseline is NOT an empty baseline. Reading it as ``{}``
    made the write path rewrite an amputated baseline (the frozen keys lost,
    the fragments' keys lost), silently -- the defect the coordinateur's
    review of #30895 names ("un fragment mal forme vide la baseline au lieu
    de refuser"). Every caller must REFUSE on this exception.
    """


def _read_frozen_payload() -> dict:
    """The frozen baseline file ALONE -- no fragment union.

    This is the artifact the organ WRITES: the frozen file holds the set of
    record and its values, the fragments hold fresher overrides for some of
    those keys. Mixing them here is what made the frozen file absorb the
    fragments' entries (#30895, revue du coordinateur).
    """
    if not BASELINE_FILE.exists():
        return {}
    try:
        data = json.loads(BASELINE_FILE.read_text(encoding="utf-8"))
    except (OSError, json.JSONDecodeError) as exc:
        raise BaselineUnreadable(
            f"baseline gelé illisible : {BASELINE_FILE} ({exc})"
        ) from exc
    if not isinstance(data, dict) or not isinstance(data.get("notebooks"), dict):
        raise BaselineUnreadable(f"baseline gelé mal formé : {BASELINE_FILE}")
    return data


def _read_fragment_payloads() -> dict[Path, dict]:
    """Every fragment of the union, in deterministic (sorted) order.

    The fragment directory is derived from ``BASELINE_FILE`` at call time, not
    from the import-time :data:`BASELINE_FRAGMENTS_DIR`: a caller that repoints
    ``BASELINE_FILE`` (each unit-test fixture does) then repoints the fragment
    directory with it, so a real fragment in the repo can no longer leak into a
    fixture's baseline union and surface its keys as ``ORPHAN_KEY``.
    """
    fragments_dir = BASELINE_FILE.with_name("pedagogy_density_baseline.d")
    payloads: dict[Path, dict] = {}
    if not fragments_dir.is_dir():
        return payloads
    for fragment in sorted(fragments_dir.glob("*.json")):
        try:
            payload = json.loads(fragment.read_text(encoding="utf-8"))
        except (OSError, json.JSONDecodeError) as exc:
            raise BaselineUnreadable(
                f"fragment de densite illisible : {fragment} ({exc})"
            ) from exc
        if not isinstance(payload, dict) or not isinstance(payload.get("notebooks"), dict):
            raise BaselineUnreadable(f"fragment de densite mal forme : {fragment}")
        payloads[fragment] = payload
    return payloads


def _read_baseline_payload() -> dict:
    """The baseline as the organ READS it: the frozen file + the fragment union.

    The fragments WIN over the frozen file (they hold the fresher values).

    Raises :class:`BaselineUnreadable` when an artifact exists but cannot be
    read. The ABSENT baseline is still ``{}`` -- absence is not corruption --
    but an unreadable one is a REFUSAL for every caller, not an empty
    baseline (#30895, revue du coordinateur).
    """
    frozen = _read_frozen_payload()
    fragments = _read_fragment_payloads()
    if not frozen and not fragments:
        return {}
    merged = dict(frozen)
    notebooks = dict(frozen.get("notebooks") or {})
    for payload in fragments.values():
        notebooks.update(payload.get("notebooks") or {})
    merged["notebooks"] = notebooks
    return merged


def _repo_relative_key(path: str) -> str:
    """Normalise a caller-supplied path to a repo-relative POSIX key.

    The baseline keys are repo-relative POSIX paths (that is what
    ``git ls-files`` yields); a caller may hand an absolute path or a
    Windows-style relative one, and the two must resolve to the same key.
    """
    p = Path(path)
    if p.is_absolute():
        repo_root = _TOOLS_DIR.parents[1]
        try:
            p = p.resolve().relative_to(repo_root.resolve())
        except ValueError:
            return path.replace("\\", "/")
    return p.as_posix()


def _write_json_preserving_eol(path: Path, payload: dict) -> None:
    """Write *payload* as canonical JSON, keeping the file's existing line endings.

    ``Path.write_text`` translates ``\\n`` to the platform line separator
    (``\\r\\n`` on Windows), which silently rewrites a LF baseline in CRLF on a
    Windows seat (#32047). The newline style of an existing file is preserved;
    a new file is written LF.
    """
    text = json.dumps(payload, indent=2, ensure_ascii=False) + "\n"
    try:
        existing = path.read_bytes()
    except OSError:
        existing = b""
    eol = "\r\n" if b"\r\n" in existing else "\n"
    if eol != "\n":
        text = text.replace("\n", eol)
    with open(path, "w", encoding="utf-8", newline="") as handle:
        handle.write(text)


def _move_baseline_keys(moves: list[tuple[str, str]]) -> int:
    """Move baseline keys in place for a notebook rename (#32047).

    A rename does not change a notebook's content, so its density value must
    NOT be re-measured (``--only`` would change the value and re-arm the
    ratchet). This mode moves ``OLD -> NEW`` in the artifact that OWNS the key
    (the frozen file or its fragment), preserves the value verbatim, keeps the
    canonical sorted order and the file's existing line endings.

    Refusals (exit 2, nothing written): missing source key, destination key
    already present, duplicate or overlapping moves.
    """
    if not moves:
        print("REFUS : aucune paire OLD NEW a deplacer", file=sys.stderr)
        return 2
    try:
        frozen_payload = _read_frozen_payload()
        fragment_payloads = _read_fragment_payloads()
    except BaselineUnreadable as exc:
        print(f"REFUS : {exc}", file=sys.stderr)
        return 2

    normalized: list[tuple[str, str]] = []
    seen_old: set[str] = set()
    seen_new: set[str] = set()
    for raw_old, raw_new in moves:
        old = _repo_relative_key(raw_old)
        new = _repo_relative_key(raw_new)
        if old == new:
            print(f"REFUS : deplacement vers la meme cle : {old}", file=sys.stderr)
            return 2
        if old in seen_old or new in seen_new:
            print(f"REFUS : paire de deplacement en double : {old} -> {new}", file=sys.stderr)
            return 2
        seen_old.add(old)
        seen_new.add(new)
        normalized.append((old, new))
    overlap = seen_old & seen_new
    if overlap:
        print("REFUS : cle a la fois source et destination : "
              + ", ".join(sorted(overlap)), file=sys.stderr)
        return 2

    frozen_values = dict(frozen_payload.get("notebooks") or {})
    fragment_values = {
        fragment: dict(payload.get("notebooks") or {})
        for fragment, payload in fragment_payloads.items()
    }
    # Owner resolution mirrors _update_baseline: the last fragment in sorted
    # order holding the key wins; otherwise the frozen file owns it.
    owner: dict[str, Path] = {}
    for fragment in sorted(fragment_payloads):
        for key in fragment_values[fragment]:
            owner[key] = fragment
    existing = set(frozen_values)
    for values in fragment_values.values():
        existing.update(values)

    for old, new in normalized:
        if old not in existing:
            print(f"REFUS : cle absente de la baseline : {old}", file=sys.stderr)
            return 2
        if new in existing:
            print(f"REFUS : cle deja presente dans la baseline : {new}", file=sys.stderr)
            return 2

    # Apply the moves per artifact (owner only); no measurement, no value change.
    for old, new in normalized:
        fragment = owner.get(old)
        if fragment is None:
            frozen_values[new] = frozen_values.pop(old)
            for entry in frozen_payload.get("unmeasured") or []:
                if entry.get("path") == old:
                    entry["path"] = new
        else:
            values = fragment_values[fragment]
            values[new] = values.pop(old)
            for entry in fragment_payloads[fragment].get("unmeasured") or []:
                if entry.get("path") == old:
                    entry["path"] = new

    written: list[Path] = []
    new_frozen = dict(frozen_payload)
    if frozen_values != (frozen_payload.get("notebooks") or {}):
        new_frozen["notebooks"] = dict(sorted(frozen_values.items()))
        if "count" in frozen_payload:
            new_frozen["count"] = len(frozen_values)
        if new_frozen != frozen_payload:
            _write_json_preserving_eol(BASELINE_FILE, new_frozen)
            written.append(BASELINE_FILE)
    for fragment, values in fragment_values.items():
        old_payload = fragment_payloads[fragment]
        new_payload = dict(old_payload)
        new_payload["notebooks"] = dict(sorted(values.items()))
        if "count" in old_payload:
            new_payload["count"] = len(values)
        if new_payload != old_payload:
            _write_json_preserving_eol(fragment, new_payload)
            written.append(fragment)

    for path in written:
        print(f"Baseline written: {path}")
    print(f"Moved keys : {len(normalized)}")
    return 0


def _delete_baseline_keys(keys: list[str]) -> int:
    """Delete baseline keys in place for a deleted notebook (#35111).

    A deleted notebook leaves no ratchet to hold, so its key must be able to
    disappear WITHOUT a complete re-measure (``--update-baseline`` would
    re-arm the ratchet on the whole population). This mode removes each key
    from the artifact that OWNS it (the frozen file or its fragment), drops
    any ``unmeasured`` entry for the same path, keeps the canonical sorted
    order and the file's existing line endings.

    Refusals (exit 2, nothing written): no key, duplicate key, key absent
    from the baseline union.
    """
    if not keys:
        print("REFUS : aucune cle a supprimer", file=sys.stderr)
        return 2
    try:
        frozen_payload = _read_frozen_payload()
        fragment_payloads = _read_fragment_payloads()
    except BaselineUnreadable as exc:
        print(f"REFUS : {exc}", file=sys.stderr)
        return 2

    normalized: list[str] = []
    seen: set[str] = set()
    for raw in keys:
        key = _repo_relative_key(raw)
        if key in seen:
            print(f"REFUS : cle de suppression en double : {key}", file=sys.stderr)
            return 2
        seen.add(key)
        normalized.append(key)

    frozen_values = dict(frozen_payload.get("notebooks") or {})
    fragment_values = {
        fragment: dict(payload.get("notebooks") or {})
        for fragment, payload in fragment_payloads.items()
    }
    # Owner resolution mirrors _move_baseline_keys / _update_baseline.
    owner: dict[str, Path] = {}
    for fragment in sorted(fragment_payloads):
        for key in fragment_values[fragment]:
            owner[key] = fragment
    existing = set(frozen_values)
    for values in fragment_values.values():
        existing.update(values)

    for key in normalized:
        if key not in existing:
            print(f"REFUS : cle absente de la baseline : {key}", file=sys.stderr)
            return 2

    # Apply the deletions per artifact (owner only); no measurement.
    for key in normalized:
        fragment = owner.get(key)
        if fragment is None:
            frozen_values.pop(key)
            frozen_payload["unmeasured"] = [
                entry for entry in frozen_payload.get("unmeasured") or []
                if entry.get("path") != key
            ]
        else:
            fragment_values[fragment].pop(key)
            fragment_payloads[fragment]["unmeasured"] = [
                entry for entry in fragment_payloads[fragment].get("unmeasured") or []
                if entry.get("path") != key
            ]

    written: list[Path] = []
    new_frozen = dict(frozen_payload)
    if frozen_values != (frozen_payload.get("notebooks") or {}):
        new_frozen["notebooks"] = dict(sorted(frozen_values.items()))
        if "count" in new_frozen:
            new_frozen["count"] = len(new_frozen["notebooks"])
        if not new_frozen.get("unmeasured"):
            new_frozen.pop("unmeasured", None)
        if new_frozen != frozen_payload:
            _write_json_preserving_eol(BASELINE_FILE, new_frozen)
            written.append(BASELINE_FILE)
    for fragment, values in fragment_values.items():
        old_payload = fragment_payloads[fragment]
        new_payload = dict(old_payload)
        new_payload["notebooks"] = dict(sorted(values.items()))
        if "count" in new_payload:
            new_payload["count"] = len(new_payload["notebooks"])
        if not new_payload.get("unmeasured"):
            new_payload.pop("unmeasured", None)
        if new_payload != old_payload:
            _write_json_preserving_eol(fragment, new_payload)
            written.append(fragment)

    for path in written:
        print(f"Baseline written: {path}")
    print(f"Deleted keys : {len(normalized)}")
    return 0


def _update_baseline(
    only: list[str] | None = None,
    admit_unkeyed: bool = False,
) -> int:
    """Write :data:`BASELINE_FILE` with one float per tracked notebook.

    The float is the CONTINUOUS metric (prose_chars / code_cells), not the
    integer floor the advisory label uses -- the Phase-2 regression ratchet
    compares continuous densities. Notebooks that cannot be measured (parse
    failure, zero code cells) have no float and are recorded separately: a
    continuous metric with a hole is not continuous.

    Two modes (#26762):

    * **complete** (default) -- the values of the notebooks the baseline
      ALREADY keys are re-measured. A notebook the baseline never keyed is
      NOT admitted: admitting 155 notebooks is a DECISION, not a side effect
      of a rename, so it needs an explicit ``--admit-unkeyed``.
    * **incremental** (``--only <paths>``) -- only the named keys are
      rewritten; every other key is carried over verbatim.

    Both write the keys in the canonical (sorted) order, so a run that
    changes no value produces a byte-identical file -- an empty diff, not a
    churn of re-ordered lines.

    The write follows the OWNER of each key (#30895, revue du coordinateur):
    a key the fragments hold is rewritten in ITS fragment, a key the frozen
    file holds is rewritten in the frozen file. The frozen file therefore
    never absorbs a fragment's entries -- it stays the frozen baseline of
    record -- and an artifact whose content does not change is not rewritten
    at all (its bytes stay untouched).
    """
    try:
        frozen_payload = _read_frozen_payload()
        fragment_payloads = _read_fragment_payloads()
    except BaselineUnreadable as exc:
        # An unreadable artifact is a REFUSAL, never an empty baseline (#30895).
        print(f"REFUS : {exc}", file=sys.stderr)
        return 2

    frozen_values_old = dict(frozen_payload.get("notebooks") or {})
    fragment_values_old = {
        fragment: dict(payload.get("notebooks") or {})
        for fragment, payload in fragment_payloads.items()
    }
    # The OWNER of a key: the last fragment that holds it (the union lets the
    # fragments win, in sorted order). A key no fragment holds belongs to the
    # frozen file. The write follows the owner -- the frozen file never
    # absorbs a fragment's entries.
    owner: dict[str, Path] = {}
    for fragment in sorted(fragment_payloads):
        for key in fragment_values_old[fragment]:
            owner[key] = fragment
    existing: dict[str, float] = dict(frozen_values_old)
    for fragment in sorted(fragment_payloads):
        existing.update(fragment_values_old[fragment])
    population = _baseline_population()
    population_keys = {str(p).replace("\\", "/"): p for p in population}

    # -- which notebooks are measured in this run --
    if only:
        targets: list[str] = []
        outside: list[str] = []
        for raw in only:
            key = _repo_relative_key(raw)
            if key not in population_keys:
                outside.append(key)
            elif key not in targets:
                targets.append(key)
        if outside:
            print(
                "REFUS : chemin(s) hors population de densite "
                "(non suivi, hors corpus ou de kind exclu) : "
                + ", ".join(outside),
                file=sys.stderr,
            )
            return 2
    else:
        targets = list(population_keys)

    measured: dict[str, float] = {}
    fresh_unmeasured: list[dict[str, str]] = []
    for key in targets:
        path = population_keys[key]
        try:
            prose_chars, _code_chars, n_code, _n_md = _measure(path)
        except ValueError as exc:
            fresh_unmeasured.append({"path": key, "detail": str(exc)})
            continue
        if n_code == 0:
            fresh_unmeasured.append(
                {"path": key, "detail": "no code cell to divide by"}
            )
            continue
        measured[key] = round(prose_chars / n_code, 3)

    if only:
        # Incremental: the untouched keys are carried over verbatim, orphans
        # included (dropping them here would destroy the ORPHAN_KEY evidence
        # the orphan organ reads).
        unkeyed = [k for k in targets if k not in existing]
        if unkeyed and not admit_unkeyed:
            print(
                "REFUS : carnet(s) jamais keye(s) dans la baseline ; "
                "admettre un carnet est une decision (--admit-unkeyed) : "
                + ", ".join(unkeyed),
                file=sys.stderr,
            )
            return 2
    else:
        unkeyed = []

    # -- the values, per artifact --
    # Incremental: every key is carried over; only the measured ones move, and
    # a named notebook that became unmeasurable keeps its previous value (the
    # ratchet stays on the last known float). Complete: the keys the baseline
    # already keyed are re-measured, and a key that leaves the population or
    # cannot be measured leaves the set (it is reported under `unmeasured`).
    def _values_for(keys: dict[str, float]) -> dict[str, float]:
        out: dict[str, float] = {}
        for key, value in keys.items():
            if only:
                out[key] = measured.get(key, value)
                continue
            if key not in population_keys:
                continue
            if key in measured:
                out[key] = measured[key]
        return out

    frozen_values = _values_for(frozen_values_old)
    fragment_values = {
        fragment: _values_for(values)
        for fragment, values in fragment_values_old.items()
    }

    # The admissions: a key no artifact holds. It enters the frozen file --
    # the set of record -- and never a fragment (a fragment is an override of
    # keys the baseline already holds).
    if admit_unkeyed:
        for key in targets:
            if key in existing:
                continue
            if key in measured:
                frozen_values[key] = measured[key]

    # -- the unmeasured entries, per artifact --
    touched = set(targets)
    if only:
        frozen_unmeasured = [
            entry
            for entry in (frozen_payload.get("unmeasured") or [])
            if entry.get("path") not in touched
        ]
        fragment_unmeasured = {
            fragment: [
                entry
                for entry in (payload.get("unmeasured") or [])
                if entry.get("path") not in touched
            ]
            for fragment, payload in fragment_payloads.items()
        }
    else:
        frozen_unmeasured = []
        fragment_unmeasured = {fragment: [] for fragment in fragment_payloads}
    for entry in fresh_unmeasured:
        fragment = owner.get(entry.get("path"))
        if fragment is None:
            frozen_unmeasured.append(entry)
        else:
            fragment_unmeasured[fragment].append(entry)

    # -- the write: one artifact, one owner --
    written: list[Path] = []
    payload = {
        "_comment": _BASELINE_COMMENT,
        "metric": "prose_chars / code_cells",
        "count": len(frozen_values),
        "notebooks": dict(sorted(frozen_values.items())),
    }
    if frozen_unmeasured:
        payload["unmeasured"] = frozen_unmeasured
    if payload != frozen_payload or not BASELINE_FILE.exists():
        _write_json_preserving_eol(BASELINE_FILE, payload)
        written.append(BASELINE_FILE)
    for fragment, values in fragment_values.items():
        old = fragment_payloads[fragment]
        new = dict(old)
        new["notebooks"] = dict(sorted(values.items()))
        entries = fragment_unmeasured[fragment]
        if entries:
            new["unmeasured"] = entries
        else:
            new.pop("unmeasured", None)
        if new != old:
            _write_json_preserving_eol(fragment, new)
            written.append(fragment)

    for path in written:
        print(f"Baseline written: {path}")
    print(f"Notebooks recorded : {len(frozen_values)}")
    print(f"Unmeasured (no float): {len(frozen_unmeasured)}")
    return 0


def _tracked_notebook_paths() -> set[str]:
    """All tracked ``*.ipynb`` paths, relative to the repo root.

    The orphan test is against *any* tracked notebook (not just the
    density-judged kinds): a baseline key whose path is not tracked at all is a
    stale density whatever kind the notebook once had.
    """
    import subprocess

    repo_root = _TOOLS_DIR.parents[1]  # scripts/notebook_tools -> repo root
    listed = subprocess.run(
        ["git", "-C", str(repo_root), "-c", "core.quotepath=false", "ls-files", "--", "*.ipynb"],
        capture_output=True, text=True, encoding="utf-8", errors="replace", check=True,
    ).stdout.splitlines()
    return {line for line in listed if line}


def _baseline_orphan_keys(baseline: dict[str, float], tracked: set[str]) -> list[str]:
    """Baseline keys whose path is no longer a tracked notebook.

    #13815 -- a rename or a delete leaves the old path out of ``git ls-files``;
    its density float becomes a stale measurement that the Phase-2 ratchet would
    read as if the notebook still existed there. Sorted for a deterministic diff.
    """
    return sorted(k for k in baseline if k not in tracked)


def _baseline_unkeyed_files(
    baseline: dict[str, float],
    population: set[str],
) -> list[str]:
    """Density-judged tracked notebooks with NO baseline key (the #16122 organ).

    The counterpart of :func:`_baseline_orphan_keys`. #13815 asks "does every
    key have a file?"; this asks the opposite question -- "does every file have
    a key?" -- which the guard never posed. A notebook the baseline does not key
    is not "uncovered", it is EXEMPT IN SILENCE: no future density regression of
    it can ever be refused, and nothing says so.

    The comparison is against :func:`_baseline_population` (density-judged
    kinds), NOT against every tracked notebook: ``setup`` and out-of-corpus
    notebooks are legitimately absent from the baseline, and flagging them would
    be a false positive by construction. Sorted for a deterministic diff.
    """
    return sorted(p for p in population if p not in baseline)


def _baseline_at(ref: str) -> dict | None:
    """Parse :data:`BASELINE_FILE` as it stood at ``ref``; ``None`` if unreadable.

    LOST_KEY is defined against the state the change FORKS FROM -- the
    merge-base, not the tip of the base (residu de #10403, cf :func:`_merge_base`), so
    the caller passes the merge-base commit. ``None`` means "could not read"
    (shallow clone, absent object) and is propagated as "not evaluated" --
    never silently treated as an empty baseline, which would report every key
    as newly added and every rename as clean.
    """
    import subprocess

    repo_root = _TOOLS_DIR.parents[1]
    rel = BASELINE_FILE.resolve().relative_to(repo_root.resolve())
    proc = subprocess.run(
        ["git", "-C", str(repo_root), "show", f"{ref}:{rel.as_posix()}"],
        capture_output=True, text=True, encoding="utf-8", errors="replace",
    )
    if proc.returncode != 0:
        return None
    try:
        return json.loads(proc.stdout)
    except json.JSONDecodeError:
        return None


def _merge_base(ref: str, head: str = "HEAD") -> str | None:
    """Point de fork entre ``ref`` et ``head`` (``git merge-base ref head``).

    LOST_KEY et l'apport de la PR se definissent contre l'etat d'AVANT la PR,
    c'est-a-dire au merge-base, pas a la pointe de la base (residu de #10403). Sur une
    PR empilee dont la base a gagne des commits depuis le fork, la pointe de
    la base porte deja des cles que `main` a ajoutees (une regeneration du
    baseline en ajoute a chaque fois) : les lire attribue a la PR un
    franchissement qu'elle n'a pas cause -- un carnet renomme par la PR, dont
    la cle n'existait pas au fork, ressort en LOST_KEY.

    ``None`` = merge-base indeterminable (clone superficiel, objet absent) :
    l'appelant dit "non evalue", il ne retombe jamais sur la pointe de la
    base.
    """
    import subprocess

    repo_root = _TOOLS_DIR.parents[1]
    proc = subprocess.run(
        ["git", "-C", str(repo_root), "merge-base", ref, head],
        capture_output=True, text=True, encoding="utf-8", errors="replace",
    )
    if proc.returncode != 0:
        return None
    merge_base = proc.stdout.strip()
    return merge_base or None


def _head_parents() -> list[str]:
    """Les parents de HEAD (``git rev-list --parents -n 1 HEAD``).

    Un parent pour un commit ordinaire, deux pour un commit de fusion. C'est
    le NOMBRE qui distingue les deux : le parent unique d'un commit ordinaire
    n'est pas une ref de fusion, c'est l'etat d'avant.
    """
    import subprocess

    repo_root = _TOOLS_DIR.parents[1]
    proc = subprocess.run(
        ["git", "-C", str(repo_root), "rev-list", "--parents", "-n", "1", "HEAD"],
        capture_output=True, text=True, encoding="utf-8", errors="replace",
    )
    if proc.returncode != 0:
        return []
    fields = proc.stdout.split()
    return fields[1:]


def _pr_head_ref() -> str:
    """La TETE de la PR, et non la ref de fusion que la CI checkout (#28910).

    ``actions/checkout`` pose ``refs/pull/N/merge`` par defaut : c'est un
    commit de fusion dont le premier parent est la tete de la branche de la PR
    et le second la pointe de la base. Comparer CETTE ref a la base attribue
    a la PR tout ce que la base a recu depuis le ``base.sha`` de l'evenement
    -- renommages de `main` compris. Mesure (#28910) : sur une PR qui ne
    touche pas la serie, l'organe imputait a la PR 55 renommages recus par
    `main`, dont un seul suffisait a faire sortir un LOST_KEY sur un carnet
    que la PR n'avait pas touche.

    Le premier parent d'une ref de fusion EST la tete de la PR : c'est donc
    lui qu'il faut comparer. Quand HEAD n'est pas une fusion (run local sur
    une branche), HEAD EST la tete de la PR -- et son parent unique n'est
    PAS la tete : c'est l'etat d'avant.
    """
    parents = _head_parents()
    return parents[0] if len(parents) >= 2 else "HEAD"


def _renamed_notebook_pairs(
    base_ref: str,
    head_ref: str = "HEAD",
) -> list[tuple[str, str]] | None:
    """``(old, new)`` pairs git reports as renames between ``base_ref`` and ``head_ref``.

    ``-M`` enables rename detection; ``--name-status`` gives ``R<score> old new``.
    Returns ``None`` when the base ref cannot be resolved (shallow clone, absent
    object), so the caller can say "not evaluated" instead of claiming a
    conformity it never measured -- the #8819 lesson transposed.

    La forme est en TROIS points (``base_ref...head_ref``), donc deja resolue au
    merge-base : passer la pointe de la base ou le merge-base rend le meme
    jeu de paires -- sur une branche lineaire. L'hypothese NE TIENT PLUS
    d'une ref de fusion dont le parent cote base est en avance sur la base
    comparee : la, la forme en trois points couvre tout ce que la base a
    recu (55 renommages mesures, #28910). L'appelant compare donc la TETE de
    la PR (cf :func:`_pr_head_ref`), pas la ref de fusion.
    """
    import subprocess

    repo_root = _TOOLS_DIR.parents[1]
    proc = subprocess.run(
        ["git", "-C", str(repo_root), "-c", "core.quotepath=false", "diff",
         "-M", "--name-status", f"{base_ref}...{head_ref}", "--", "*.ipynb"],
        capture_output=True, text=True, encoding="utf-8", errors="replace",
    )
    if proc.returncode != 0:
        return None
    pairs: list[tuple[str, str]] = []
    for line in proc.stdout.splitlines():
        parts = line.split("\t")
        if len(parts) == 3 and parts[0].startswith("R"):
            pairs.append((parts[1], parts[2]))
    return pairs


def _keys_lost_by_rename(
    base_baseline: dict[str, float],
    head_baseline: dict[str, float],
    renamed: list[tuple[str, str]],
) -> list[tuple[str, str]]:
    """Renames that DROPPED a baseline key instead of moving it (#16122).

    The regression the #15917 incident produced: ``02-7-Song-Generation.ipynb``
    was renamed to ``Audio-02-7-YuE2-Song-Generation-Python.ipynb`` and its key was deleted
    rather than moved -- the check-run stayed green and the ratchet silently
    lost its reference (count 811 -> 810). A rename that MOVES its key (what the
    renumber waves do) is not a finding.

    Returns ``(old, new)`` pairs, sorted, for a deterministic diff.
    """
    lost = [
        (old, new)
        for old, new in renamed
        if old in base_baseline and new not in head_baseline
        and not _key_prolonged(old, base_baseline, head_baseline)
    ]
    return sorted(lost)


#: Marqueurs de "genre" d'un carnet : meme famille, chemin different.
#: Ordonnes du plus long au plus court -- le premier qui matche est retire.
_KIND_MARKERS = (
    "-output-Python", "-output-Rust", "-output-CSharp", "-output-Dotnet",
    "-output-Lean", "-output-Julia", "-output",
    "-Python", "-Rust", "-CSharp", "-Dotnet", "-Lean", "-Julia",
)


def _radical(path: str) -> str:
    """Le radical d'un chemin de carnet : sa famille, sans son marqueur de genre.

    ``SL-12c-PavlovDLS-Reproduction.ipynb``,
    ``SL-12c-PavlovDLS-Reproduction-Python.ipynb`` et
    ``SL-12c-PavlovDLS-Reproduction-output-Python.ipynb`` partagent le meme
    radical : ce sont des declinaisons d'un meme carnet, pas trois carnets
    distincts. Le radical permet de reconnaitre une cle DEPLACEE vers une
    declinaison voisine -- ce que ``git diff -M`` ne sait pas faire quand il
    apparie le mauvais jumeau (#28910).
    """
    stem = path[: -len(".ipynb")] if path.endswith(".ipynb") else path
    for marker in _KIND_MARKERS:
        if stem.endswith(marker):
            return stem[: -len(marker)]
    return stem


def _key_prolonged(
    old: str,
    base_baseline: dict[str, float],
    head_baseline: dict[str, float],
) -> bool:
    """Vrai si une cle de meme radical, NOUVELLE a HEAD, prolonge l'ancienne.

    Le cas mesure (#28910) : ``git diff -M`` apparie l'ancien chemin a son
    jumeau ``-output-...`` plutot qu'a la declinaison qui porte vraiment la
    cle. La cle n'est pas perdue -- elle a change de declinaison -- mais le
    test la lisait comme une perte.

    Seule une cle ABSENTE du baseline de base compte : une cle deja presente
    appartient a un autre carnet, et sa presence ne dit rien de ce
    renommage. La regle ne peut donc pas masquer une vraie perte : elle
    exige une cle neuve de meme radical.
    """
    radical = _radical(old)
    for key in head_baseline:
        if key in base_baseline:
            continue
        if _radical(key) == radical:
            return True
    return False


def _check_orphans(base_ref: str | None = None) -> int:
    """Report EVERY direction of the baseline <-> tree correspondence (#13815, #16122).

    Loads :data:`BASELINE_FILE`, cross-references against ``git ls-files``, and
    prints each finding under the direction that produced it:

    - ``ORPHAN_KEY``   -- a baseline key whose path is no longer tracked
                          (renamed or deleted, #13815);
    - ``UNKEYED_FILE`` -- a density-judged tracked notebook with no baseline key
                          (#16122): the inventory of what the ratchet exempts in
                          silence. REPORTED, never a failure -- see the module
                          constant's note: these are overwhelmingly notebooks
                          ADDED after the baseline freeze, and a brand-new
                          notebook was never under the ratchet;
    - ``LOST_KEY``     -- a rename that DELETED a key the baseline held instead
                          of moving it (#16122), the #15917 regression. BLOCKING,
                          and reported only when ``base_ref`` is given: it is
                          defined against the change's base, so without one the
                          organ says "not evaluated" rather than "clean".

    Intentionally NOT advisory (unlike the density label): ORPHAN_KEY and
    LOST_KEY are correctness defects, not soft pedagogical thresholds -- so a
    non-empty finding exits non-zero. The directions are printed separately so
    the message names which question failed instead of collapsing distinct
    failures into one count.
    """
    try:
        data = _read_baseline_payload()
    except BaselineUnreadable as exc:
        print(f"REFUS : {exc}", file=sys.stderr)
        return 2
    if not data:
        print(f"REFUS : baseline illisible : {BASELINE_FILE}", file=sys.stderr)
        return 2
    baseline = data.get("notebooks", {})
    tracked = _tracked_notebook_paths()
    orphans = _baseline_orphan_keys(baseline, tracked)

    population = {str(p).replace("\\", "/") for p in _baseline_population()}
    unkeyed = _baseline_unkeyed_files(baseline, population)

    lost: list[tuple[str, str]] = []
    if not base_ref:
        lost_note = (
            "LOST_KEY non evalue (pas de --base : la perte se definit contre la base)"
        )
    else:
        # La comparaison se fait au MERGE-BASE, pas a la pointe de `--base`
        # (residu de #10403) : une base en retard a gagne des commits depuis le fork, et
        # lire son etat attribue a la PR les cles que `main` a ajoutees.
        #
        # Et elle se fait sur la TETE DE LA PR, pas sur la ref de fusion que la
        # CI checkout (#28910) : comparer la ref de fusion attribue a la PR les
        # renommages recus par `main` entre le `base.sha` de l'evenement et la
        # pointe de la base.
        pr_head = _pr_head_ref()
        merge_base = _merge_base(base_ref, pr_head)
        if merge_base is None:
            lost_note = (
                f"LOST_KEY non evalue (merge-base entre {base_ref} et la tete de "
                f"la PR {pr_head} "
                f"indeterminable dans ce clone -- clone superficiel ?) "
                f"-- conformite ni affirmee ni niee"
            )
        else:
            base_data = _baseline_at(merge_base)
            renamed = _renamed_notebook_pairs(merge_base, pr_head)
            if base_data is None or renamed is None:
                lost_note = (
                    f"LOST_KEY non evalue (merge-base {merge_base} illisible dans "
                    f"ce clone) -- conformite ni affirmee ni niee"
                )
            else:
                lost = _keys_lost_by_rename(
                    base_data.get("notebooks", {}), baseline, renamed)
                head_note = ""
                if pr_head != "HEAD":
                    head_note = (
                        f" (ref de fusion : compare a la tete de la PR {pr_head})"
                    )
                lost_note = (
                    f"LOST_KEY evalue contre {base_ref}, au merge-base "
                    f"{merge_base} "
                    f"({len(renamed)} renommage(s) de notebook detecte(s))"
                    f"{head_note}"
                )

    failed = False
    if orphans:
        print(f"WARN: {len(orphans)} ORPHAN_KEY (cle(s) du baseline sans fichier suivi):")
        for key in orphans:
            print(f"  ORPHAN_KEY {key}")
        failed = True
    if lost:
        print(
            f"WARN: {len(lost)} LOST_KEY (renommage(s) ayant SUPPRIME une cle du "
            f"baseline au lieu de la deplacer -- cliquet amputé en silence):"
        )
        for old, new in lost:
            print(f"  LOST_KEY {old} -> {new}")
        failed = True

    # The inventory is reported on BOTH paths: a failing gate must not hide the
    # state of the ratchet it just refused (the reader needs the whole picture).
    print(
        f"INFO: inventaire UNKEYED_FILE : {len(unkeyed)} notebook(s) juge(s) sans cle "
        f"sur {len(population)} (non bloquant), "
        f"vs {len(tracked)} notebooks suivi(s). {lost_note}"
    )
    # Named, not just counted (acceptance #1): the reader must be able to see
    # WHICH notebooks the ratchet exempts. Bounded -- see UNKEYED_LIST_CAP.
    for path in unkeyed[:UNKEYED_LIST_CAP]:
        print(f"  UNKEYED_FILE {path}")
    if len(unkeyed) > UNKEYED_LIST_CAP:
        print(
            f"  ... (+{len(unkeyed) - UNKEYED_LIST_CAP} autre(s) non liste(s). "
            f"Inventaire complet = population jugee moins les cles du baseline, "
            f"les deux ensemble ci-dessus.)"
        )
    if failed:
        return 1
    print(f"OK: {len(baseline)} cles du baseline, 0 ORPHAN_KEY, 0 LOST_KEY.")
    return 0


def _render_text(result: DensityResult) -> str:
    """Human-readable summary (the workflow log; the labels are separate).

    Mirrors check_pr_exercises: the closing line asserts ONLY what was
    measured -- ``unmeasured > 0`` means the honest statement is "N not
    measured", never a blanket conformity claim over notebooks never read.
    """
    s = result.as_payload()["summary"]
    lines = [
        f"Notebooks scanned   : {s['total']}",
        f"Judged vs floor     : {s['judged']}",
        f"Exempt              : {s['exempt']}",
        f"Below {DENSITY_THRESHOLD} c/cell: {s['below_threshold']}",
        f"Unmeasured          : {s['unmeasured']}",
    ]
    if result.below_threshold:
        lines.append(f"\n--- Below threshold (label: {LABEL_NAME}) ---")
        for v in result.below_threshold:
            lines.append(
                f"  [{v.density}/{v.threshold}] ({v.kind}) "
                f"md%={v.md_pct} {v.path}"
            )
    if result.exempt:
        lines.append("\n--- Exempt (kind-classified, not labelled) ---")
        for v in result.exempt:
            lines.append(f"  ({v.kind}) {v.path} -- {v.detail}")
    if result.unmeasured:
        lines.append(f"\n--- Unmeasured (label: {LABEL_UNMEASURED}) ---")
        for v in result.unmeasured:
            lines.append(f"  {v.path}: {v.detail[:120]}")
    if s["unmeasured"] > 0:
        lines.append(
            f"\n{s['unmeasured']} notebook(s) could not be measured -- "
            "conformity neither claimed nor denied."
        )
    elif not result.below_threshold:
        lines.append(
            "\nAll judged notebooks meet the density floor."
        )
    return "\n".join(lines)


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description=(
            "Measure pedagogy density (chars of prose per code cell) per "
            "notebook (#10479). Always exits 0 (advisory): the signal is the "
            f"'{LABEL_NAME}' label, not this exit code."
        ),
    )
    parser.add_argument(
        "targets", nargs="*", default=[],
        help="Notebook files or directories to scan (default: whole corpus).",
    )
    parser.add_argument(
        "--paths", nargs="*", default=[],
        help="Explicit notebook paths (PR mode).",
    )
    parser.add_argument(
        "--stdin", action="store_true",
        help="Also read paths from stdin (one per line; e.g. git diff output).",
    )
    parser.add_argument(
        "--json", dest="json_out", action="store_true",
        help="Emit machine-readable JSON (the workflow parses this for the label).",
    )
    parser.add_argument(
        "--update-baseline", action="store_true",
        help=(
            "Rewrite the density baseline (#10479 amendment 19:31Z). Population "
            "= tracked pedagogical notebooks (git ls-files, never rglob), one "
            "CONTINUOUS float per notebook. Records Phase-1 densities so the "
            "Phase-2 regression ratchet is never retro-fitted."
        ),
    )
    parser.add_argument(
        "--only", nargs="*", default=None, metavar="PATHS",
        help=(
            "Incremental mode (#26762): rewrite ONLY the named keys of the "
            "baseline, every other key being carried over verbatim. A named "
            "notebook the baseline never keys requires an explicit "
            "--admit-unkeyed. The write keeps the canonical (sorted) order, "
            "so a run that changes no value produces an empty diff."
        ),
    )
    parser.add_argument(
        "--move-key", action="append", nargs=2, default=[],
        metavar=("OLD", "NEW"),
        help=(
            "Rename mode (#32047): move OLD -> NEW in the baseline keeping the "
            "value verbatim, without re-measuring (a rename does not change a "
            "notebook's density). Repeatable. Exclusive of --only and "
            "--admit-unkeyed; requires --update-baseline."
        ),
    )
    parser.add_argument(
        "--delete-key", action="append", default=[],
        metavar="PATH",
        help=(
            "Deletion mode (#35111): remove PATH from the baseline in the "
            "artifact that owns it, without re-measuring (a deleted notebook "
            "leaves no ratchet). Repeatable. Exclusive of --only, "
            "--move-key and --admit-unkeyed; requires --update-baseline."
        ),
    )
    parser.add_argument(
        "--admit-unkeyed", action="store_true",
        help=(
            "Allow the update to key notebooks the baseline never keyed (155 "
            "as of 2026-11-15). Admitting them is a DECISION, not a side "
            "effect of a rename, so it is never implicit."
        ),
    )
    parser.add_argument(
        "--check-orphans", action="store_true",
        help=(
            "Report every direction of the baseline <-> tree correspondence "
            "(#13815, #16122). Fail (non-zero) on ORPHAN_KEY (a baseline key no "
            "longer tracked -- renamed or deleted) and on LOST_KEY (a rename "
            "that DELETED a key instead of moving it, the #15917 regression). "
            "UNKEYED_FILE (a judged notebook the baseline does not key) is "
            "REPORTED as an inventory, never a failure: measured 2026-09-15, "
            "those are overwhelmingly notebooks ADDED after the baseline freeze, "
            "which were never under the ratchet. NOT advisory by design: the two "
            "blocking directions are correctness defects, not soft pedagogical "
            "thresholds."
        ),
    )
    parser.add_argument(
        "--base", default=None, metavar="REF",
        help=(
            "Base ref of the change (e.g. the PR base sha). Required to evaluate "
            "LOST_KEY, which is defined against the base; without it the organ "
            "reports 'LOST_KEY non evalue' rather than claiming clean."
        ),
    )
    # The floor is deliberately NOT a CLI flag: it is locked by calibration
    # against the #10479 table. A mutable threshold would silently change what
    # the label means from one invocation to the next.
    args = parser.parse_args(argv)

    if args.update_baseline:
        if args.move_key:
            if args.only is not None or args.admit_unkeyed or args.delete_key:
                parser.error("--move-key is exclusive of --only, --admit-unkeyed "
                             "and --delete-key")
            return _move_baseline_keys([tuple(pair) for pair in args.move_key])
        if args.delete_key:
            if args.only is not None or args.admit_unkeyed:
                parser.error("--delete-key is exclusive of --only and --admit-unkeyed")
            return _delete_baseline_keys(args.delete_key)
        if args.only is not None and not args.only:
            parser.error("--only requires at least one path")
        return _update_baseline(
            only=args.only,
            admit_unkeyed=args.admit_unkeyed,
        )

    if args.move_key:
        parser.error("--move-key requires --update-baseline")
    if args.delete_key:
        parser.error("--delete-key requires --update-baseline")
    if args.only is not None or args.admit_unkeyed:
        parser.error("--only and --admit-unkeyed require --update-baseline")

    if args.check_orphans:
        return _check_orphans(args.base)

    targets = list(args.paths) + list(args.targets)
    if not targets and not args.stdin:
        targets = [str(NOTEBOOKS_DIR)]  # fleet scan mode (like count_exercises)
    paths = _collect_paths(targets, args.stdin)
    if not paths:
        msg = "No notebooks to measure."
        if args.json_out:
            payload = DensityResult().as_payload()
            payload["note"] = msg
            print(json.dumps(payload, indent=2, ensure_ascii=False))
        else:
            print(msg)
        return 0

    result = check_paths(paths)
    if args.json_out:
        print(json.dumps(result.as_payload(), indent=2, ensure_ascii=False))
    else:
        print(_render_text(result))
    # Advisory: NEVER exit non-zero (issue #10479 acceptance).
    return 0


if __name__ == "__main__":
    sys.exit(main())
