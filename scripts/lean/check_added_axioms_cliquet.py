#!/usr/bin/env python3
"""Cliquet: lines added to ``*.lean`` files that introduce ``native_decide``,
``sorry`` or ``admit``.

Why this organ exists
---------------------

``LeanVerifier.check_axioms(module, fail_on_sorry=True)`` reads the axiom
graph of the **named constants** of a Lean module. A Lean ``example`` does
not create a constant -- so an ``example : P := by native_decide`` is
invisible to ``check_axioms`` by construction. The same applies to ``sorry``
and ``admit`` written inside an ``example``.

Instance: the compression stack ``#18706`` adds 9 ``native_decide`` anchors,
all inside ``example`` blocks. The CI proof-integrity leg stays green, and
a third-party reviewer attested "0 native_decide in the diff" on the
strength of that green job (review 5568326526 on PR #20584).

Main already carries 221 lines containing ``native_decide`` in 50 own
``.lean`` files, so a retroactive audit would be invasive. The organ
targets the **added** lines of a pull request diff only.

What it does
------------

Given a base SHA and a head SHA:

1. ``git diff`` the in-scope ``*.lean`` files.
2. For each file in the diff, parse the **head** version to build a list of
   declarations with their line ranges. Re-uses the header regex from
   ``count_code_sorry`` (``theorem | lemma | def | example | ...``).
3. For each added line containing a real ``native_decide``, ``sorry`` or
   ``admit`` token (word-boundary, outside comments and string literals),
   find the enclosing declaration by line number.
4. Emit a structured report listing the file, line, token, declaration
   kind, declaration name and whether the line sits in an ``example``.

A control positive (``#20584`` at ``3e9c8504c2``) must render 3 entries,
all in ``example``. A control negative (a Lean PR with no such tokens)
must render an empty list.

Out of scope (matches ``count_code_sorry``): ``.lake/packages/``,
``.mathlib-cache``, ``_peters``, ``agent_tests/.../reference_docs/``,
``foundry-lib/lib/**``. Only own ``*.lean`` files are measured.

Declarative escape
------------------

A ``sorry`` skeleton (open statement, target of a prover, definition absent
from Mathlib) or a documented ``native_decide`` anchor is legitimate; CLAUDE.md
§D forbids only the **replacement** of an existing proof. The reviewer keeps
the judgement on the motive, exactly as for a declared pedagogical copy: the
author writes, one line per declaration, in the **body of the pull request**:

    [LEAN-ANCHOR-DECLARED] <fichier>:<decl> -- <motif>

``<decl>`` is ``<kind> <name>`` exactly as ``declared_line`` renders it -- for
an anonymous ``example`` (or a top-level line) the name is empty, so the
declaration reads ``<fichier>:example -- <motif>``. Anchors inside ``example``
and top-level anchors follow the **same rule** as named ones: they redden
unless declared (#21387 -- that is the whole point, since ``check_axioms``
cannot see them by construction). An
anchor passes only if **its own** declaration is named there -- no per-file or
global wildcard. A malformed line is ignored (fail-closed: the anchor stays
rouge). Declared anchors are listed in the output so a reviewer sees them.

Usage
-----

    # Diff against origin/main on the current branch:
    python scripts/lean/check_added_axioms_cliquet.py

    # Explicit SHAs:
    python scripts/lean/check_added_axioms_cliquet.py --base <sha> --head <sha>

    # With the declarative escape of the PR body:
    python scripts/lean/check_added_axioms_cliquet.py --body-file <corps.md>

    # Restrict to specific paths (default: own lakes):
    python scripts/lean/check_added_axioms_cliquet.py --paths 'MyIA.AI.Notebooks/SciencesCalcul/Informatique/Compression/Compression_lean/*.lean'

    # JSON for CI consumption:
    python scripts/lean/check_added_axioms_cliquet.py --json

Exit codes:
    0  -- no anchor added, or every added anchor (named declaration,
          ``example`` or top-level line alike, #21387) is declared in the body
    1  -- at least one added anchor not declared in the body (rouge)
    2  -- invocation error (bad SHA, no lean files in scope)

Module usage:
    from check_added_axioms_cliquet import diff_added_anchors, scan_added_lines
"""
from __future__ import annotations

import argparse
import json
import os
import re
import subprocess
import sys
from dataclasses import dataclass, field, asdict
from pathlib import Path
from typing import Iterable

# Re-use the existing comment stripper; for the declaration model, we add
# ``example`` to the keyword list. ``count_code_sorry`` omits it on purpose:
# ``example`` declarations are anonymous, so they have no sorry/vacuous
# attribution to surface. The cliquet is the opposite problem -- it needs
# to KNOW the enclosing declaration is anonymous so it can flag the anchor
# as ``in_example`` rather than ``in_named``.
sys.path.insert(0, str(Path(__file__).resolve().parent))
from count_code_sorry import (  # noqa: E402
    _DECL_MODIFIERS,
    _INSTANCE_ANON_RE,
    strip_lean_comments,
)

# Local, extended keyword list: standard named decls + ``example`` (nameless).
_CLIQUET_DECL_KEYWORDS = (
    "theorem", "lemma", "def", "opaque", "axiom",
    "structure", "inductive", "class", "abbrev",
    "example",
)
_CLIQUET_DECL_RE = re.compile(
    rf"^(?P<indent>\s*){_DECL_MODIFIERS}"
    rf"(?P<kw>{'|'.join(_CLIQUET_DECL_KEYWORDS)}|instance)\s+"
    rf"(?P<name>[A-Za-z_][A-Za-z0-9_']*)?"
)

# --------------------------------------------------------------------------- #
# Configuration
# --------------------------------------------------------------------------- #

# Tokens the cliquet looks for in added lines. Word-boundary anchored so
# ``sorrying`` or ``admitted`` do not match. A real ``sorry`` tactic is
# rendered as ``by sorry`` (with a space) and ``admit`` similarly; ``decide``
# is not the same as ``native_decide`` and is out of scope.
ANCHOR_TOKENS = ("native_decide", "sorry", "admit")
_ANCHOR_RES = {tok: re.compile(rf"\b{re.escape(tok)}\b") for tok in ANCHOR_TOKENS}

# Directories that are NOT own lakes. Same convention as count_code_sorry.
EXCLUDE_DIR_PARTS = (
    ".lake",
    ".mathlib-cache",
    "_peters",
    "reference_docs",
    "foundry-lib",
)


# --------------------------------------------------------------------------- #
# Data model
# --------------------------------------------------------------------------- #


@dataclass
class Declaration:
    kind: str               # theorem / example / def / instance / ...
    name: str               # declaration name ("" for anonymous / example)
    header_line: int        # 1-based line of the header


@dataclass
class AnchorHit:
    file: str
    line: int
    token: str
    decl_kind: str
    decl_name: str
    in_example: bool        # True when decl_kind == "example" (or anon instance)


@dataclass
class AnchorDeclaration:
    """One ``[LEAN-ANCHOR-DECLARED]`` line read from a pull request body."""
    file: str
    decl: str          # "<kind> <name>" as rendered by declared_line
    motif: str
    raw: str


@dataclass
class CliquetReport:
    base: str
    head: str
    hits: list[AnchorHit] = field(default_factory=list)
    files_scanned: int = 0
    lines_added: int = 0
    declared: list[AnchorDeclaration] = field(default_factory=list)

    @property
    def hits_in_named_decls(self) -> list[AnchorHit]:
        """Anchors that sit inside a NAMED declaration. Reporting view only:
        since the declarative cliquet (residue #21387), ``example`` and
        top-level anchors ALSO require their own declaration -- the red path
        is ``hits_undeclared``, which covers every hit.
        """
        return [h for h in self.hits if not h.in_example]

    def _declared_keys(self) -> set[tuple[str, str]]:
        return {(d.file, d.decl) for d in self.declared}

    @property
    def hits_undeclared(self) -> list[AnchorHit]:
        """Anchors -- named declarations, ``example`` blocks and top-level
        lines alike -- whose OWN declaration is absent from the body's
        declarative lines (#21387: the red must cover every added anchor,
        examples included, precisely because ``check_axioms`` is blind to
        them by construction). Matching is exact on (file, declaration) --
        no per-file or global wildcard, so one declared anchor cannot silence
        its neighbours.
        """
        keys = self._declared_keys()
        return [h for h in self.hits
                if (h.file, f"{h.decl_kind} {h.decl_name}".strip()) not in keys]

    @property
    def hits_declared(self) -> list[AnchorHit]:
        keys = self._declared_keys()
        return [h for h in self.hits
                if (h.file, f"{h.decl_kind} {h.decl_name}".strip()) in keys]


# --------------------------------------------------------------------------- #
# Diff parsing
# --------------------------------------------------------------------------- #


def _is_excluded(path: Path) -> bool:
    return any(part in EXCLUDE_DIR_PARTS for part in path.parts)


def _git_rev_list(base: str, head: str, repo_root: Path | None = None) -> list[Path]:
    """Return the in-scope ``*.lean`` file paths that differ between base
    and head. Includes added, modified and deleted files; the consumer
    filters by content.
    """
    # Three-dot: PR-diff semantics (merge-base..head), aligned with the
    # fast-lane host (`scripts/ci/fast_lane.py` uses ``{base}...HEAD``).
    # Two-dot on a stale base inverts recent main commits: a ``sorry`` that
    # main *removed* after the fork point surfaces as "re-added" by the PR
    # (measured on PR #27066, issue #27072).
    cmd = ["git", "-c", "core.quotePath=false", "diff", "--name-only", "--diff-filter=AM", f"{base}...{head}"]
    out = subprocess.run(cmd, capture_output=True, text=True, encoding="utf-8", check=True, cwd=repo_root)
    paths = [Path(p) for p in out.stdout.splitlines() if p.endswith(".lean")]
    return [p for p in paths if not _is_excluded(p)]


def _git_show_file(sha: str, path: Path, repo_root: Path | None = None) -> str | None:
    """Return the file content at ``sha`` (or None if absent)."""
    res = subprocess.run(
        ["git", "show", f"{sha}:{path.as_posix()}"],
        capture_output=True, text=True, encoding="utf-8", cwd=repo_root,
    )
    if res.returncode != 0:
        return None
    return res.stdout


def _git_diff_added_lines(base: str, head: str, path: Path, repo_root: Path | None = None) -> list[int]:
    """Return 1-based line numbers of ADDED lines (no context, no deletions)
    in ``path`` between base and head.
    """
    # Three-dot, same rationale as _git_rev_list (merge-base..head = PR diff).
    cmd = ["git", "diff", "--unified=0", "--no-color", f"{base}...{head}", "--", path.as_posix()]
    res = subprocess.run(cmd, capture_output=True, text=True, encoding="utf-8", cwd=repo_root)
    if res.returncode != 0:
        return []
    added: list[int] = []
    head_line = 0
    for raw in res.stdout.splitlines():
        if raw.startswith("@@"):
            # @@ -<base_start>[,<count>] +<head_start>[,<count>] @@
            m = re.match(r"^@@ -\d+(?:,\d+)? \+(\d+)(?:,\d+)? @@", raw)
            if m:
                head_line = int(m.group(1))
            continue
        if not raw or len(raw) < 1:
            continue
        # git diff metadata: file headers ("diff --git", "+++", "---",
        # "new file mode", "index", ...) and "\ No newline at end of file".
        if raw[:1] in ("\\",) or raw.startswith("diff ") or raw.startswith("+++") or raw.startswith("---") or raw.startswith("new ") or raw.startswith("deleted ") or raw.startswith("old ") or raw.startswith("index "):
            continue
        prefix = raw[0]
        if prefix == "+":
            added.append(head_line)
            head_line += 1
        elif prefix == "-":
            # deletions do not advance head line counter
            continue
        elif prefix == " ":
            # context: advance head line counter
            head_line += 1
        # else: unknown line, ignore
    return added


# --------------------------------------------------------------------------- #
# Declaration parsing of HEAD content
# --------------------------------------------------------------------------- #

# ``example`` and anonymous ``instance`` are declarations that produce no
# named constant in the Lean environment. The cliquet flags anchors inside
# them with ``in_example=True`` -- a REPORTING field: since the declarative
# cliquet (#21387) these anchors follow the same rule as named ones and DO
# cause a non-zero exit unless their own declaration is in the body.
NAMELESS_KINDS = {"example", "instance"}


def parse_declarations(content: str) -> list[Declaration]:
    """Parse HEAD content of a ``.lean`` file, returning the header of every
    declaration in source order. A declaration's body is taken to span from
    its header line to the next declaration header (regardless of column).
    """
    code = strip_lean_comments(content)
    decls: list[Declaration] = []
    for idx, line in enumerate(code.splitlines(), start=1):
        hdr = _CLIQUET_DECL_RE.match(line) or _INSTANCE_ANON_RE.match(line)
        if not hdr:
            continue
        kw = hdr.groupdict().get("kw") or "instance"
        name = hdr.groupdict().get("name") or ""
        decls.append(Declaration(kind=kw, name=name, header_line=idx))
    return decls


def enclosing_declaration(decls: list[Declaration], line: int) -> Declaration | None:
    """Return the declaration that owns ``line`` (last header strictly <= line).
    Returns ``None`` for top-level (above any declaration) or for module-level
    axioms/opaques that have no body.
    """
    owner: Declaration | None = None
    for d in decls:
        if d.header_line <= line:
            owner = d
        else:
            break
    return owner


# --------------------------------------------------------------------------- #
# Token detection in code (post-comment-strip)
# --------------------------------------------------------------------------- #


def detect_anchors(line_code: str) -> list[str]:
    """Return the subset of ANCHOR_TOKENS found in a code line (already
    comment-stripped and quote-safe via ``strip_lean_comments``).
    """
    return [tok for tok in ANCHOR_TOKENS if _ANCHOR_RES[tok].search(line_code)]


# --------------------------------------------------------------------------- #
# Pipeline
# --------------------------------------------------------------------------- #


def scan_added_lines(
    base: str,
    head: str,
    paths: Iterable[Path] | None = None,
    repo_root: Path | None = None,
) -> CliquetReport:
    """Diff ``base...head`` (merge-base..head, PR-diff semantics) for
    ``*.lean`` files and return a structured report.
    ``paths`` is the in-scope set; ``None`` means "all own-lake lean files
    that differ between base and head". ``repo_root`` is the directory in
    which to run ``git`` (defaults to the process cwd).
    """
    report = CliquetReport(base=base, head=head)
    if paths is None:
        paths = _git_rev_list(base, head, repo_root=repo_root)
    paths = [p for p in paths if not _is_excluded(p)]
    for path in paths:
        head_content = _git_show_file(head, path, repo_root=repo_root)
        if head_content is None:
            # file deleted in head -- no anchors possible
            continue
        added_lines = _git_diff_added_lines(base, head, path, repo_root=repo_root)
        if not added_lines:
            continue
        report.files_scanned += 1
        report.lines_added += len(added_lines)
        decls = parse_declarations(head_content)
        code_lines = strip_lean_comments(head_content).splitlines()
        for lineno in added_lines:
            if lineno - 1 >= len(code_lines):
                continue
            code_line = code_lines[lineno - 1]
            tokens = detect_anchors(code_line)
            if not tokens:
                continue
            owner = enclosing_declaration(decls, lineno)
            for tok in tokens:
                if owner is None:
                    kind, name, in_example = "<top-level>", "", True
                else:
                    kind = owner.kind
                    name = owner.name
                    in_example = kind in NAMELESS_KINDS
                report.hits.append(AnchorHit(
                    file=path.as_posix(),
                    line=lineno,
                    token=tok,
                    decl_kind=kind,
                    decl_name=name,
                    in_example=in_example,
                ))
    return report


# --------------------------------------------------------------------------- #
# Output
# --------------------------------------------------------------------------- #


def declared_line(hit: AnchorHit) -> str:
    """La ligne declarative et nominative d'une ancre nommee.

    Format : ``[LEAN-ANCHOR-DECLARED] <fichier>:<decl> -- <motif>``. Elle se
    grep tel quel et se parse sur ``" -- "`` puis sur le premier ``":"`` : le
    compte seul ne dit pas QUELLE declaration rendrait le merge impossible.
    """
    decl = f"{hit.decl_kind} {hit.decl_name}".strip()
    return f"[LEAN-ANCHOR-DECLARED] {hit.file}:{decl} -- {hit.token}"


_DECLARED_RE = re.compile(
    r"\[LEAN-ANCHOR-DECLARED\]\s+(?P<file>\S+?):(?P<decl>\S.*?)\s+--\s+(?P<motif>\S.*?)\s*$"
)


def parse_declared(body: str) -> list[AnchorDeclaration]:
    """Lit les lignes ``[LEAN-ANCHOR-DECLARED]`` d'un corps de PR.

    Le separateur est ``" -- "`` et la premiere ``":"`` de ce qui suit
    decompose ``<fichier>:<decl>``. Une ligne malformee (marqueur seul,
    separateur absent, fichier vide, declaration vide) est **ignoree** :
    fail-CLOSED, l'ancre qu'elle pretendait declarer reste rouge.
    """
    out: list[AnchorDeclaration] = []
    for raw in body.splitlines():
        line = raw.strip().lstrip(">").strip() if raw.strip().startswith(">") else raw.strip()
        m = _DECLARED_RE.match(line)
        if not m:
            continue
        decl = m.group("decl").strip()
        if not decl:
            continue
        out.append(AnchorDeclaration(
            file=m.group("file").strip(),
            decl=decl,
            motif=m.group("motif").strip(),
            raw=raw.strip(),
        ))
    return out


def render_text(report: CliquetReport) -> str:
    if not report.hits:
        return (
            f"OK: 0 anchor added across {report.files_scanned} file(s), "
            f"{report.lines_added} line(s) added."
        )
    lines = [
        f"REPORT: {len(report.hits)} anchor(s) added across "
        f"{report.files_scanned} file(s), {report.lines_added} line(s) added.",
        "",
        f"{'file':<60} {'line':>4}  {'token':<14}  {'decl':<24}  {'in_example':>10}",
        "-" * 120,
    ]
    for h in report.hits:
        decl = f"{h.decl_kind} {h.decl_name}".strip()
        lines.append(
            f"{h.file:<60} {h.line:>4}  {h.token:<14}  {decl:<24}  {str(h.in_example):>10}"
        )
    undeclared = report.hits_undeclared
    if undeclared:
        lines.append("")
        lines.append(
            f"ROUGE: {len(undeclared)} anchor(s) ajoutee(s) "
            f"(declaration nommee, example ou top-level) non declaree(s) "
            f"dans le corps de la PR."
        )
    if report.hits_declared:
        lines.append("")
        lines.append(
            f"DECLARE: {len(report.hits_declared)} anchor(s) "
            f"couvertes par une ligne [LEAN-ANCHOR-DECLARED] du corps : "
            f"jugement du motif laisse au reviewer."
        )
        for h in report.hits_declared:
            lines.append(f"  {declared_line(h)}")
    if undeclared:
        # Une ligne declarative et nominative par ancre NON declaree : le
        # compte seul ne dit pas QUELLE declaration rendrait le merge
        # impossible. A recopier dans le corps de la PR.
        lines.append("")
        for h in undeclared:
            lines.append("  A DECLARER DANS LE CORPS : " + declared_line(h))
    return "\n".join(lines)


# --------------------------------------------------------------------------- #
# CLI
# --------------------------------------------------------------------------- #


def main(argv: list[str] | None = None) -> int:
    p = argparse.ArgumentParser(description=__doc__.split("\n", 1)[0])
    p.add_argument("--base", default="origin/main",
                   help="base SHA (default: origin/main)")
    p.add_argument("--head", default="HEAD",
                   help="head SHA (default: HEAD)")
    p.add_argument("--paths", nargs="*", default=None,
                   help="restrict to specific .lean file paths")
    p.add_argument("--body-file",
                   help="fichier portant le corps de la PR : source des "
                        "lignes [LEAN-ANCHOR-DECLARED] (echappement declaratif)")
    p.add_argument("--body-env", default="LEAN_CLIQUET_PR_BODY",
                   help="variable d'environnement portant le corps de la PR ; "
                        "prioritaire sur --body-file (canal in-memory, cf "
                        "always-on-guards.yml -- pas d'ecriture de fichier sur "
                        "le runner)")
    p.add_argument("--json", action="store_true",
                   help="emit machine-readable JSON")
    args = p.parse_args(argv)

    # Validate SHAs early (fail-closed: typo in SHA -> exit 2, not 0).
    for label, sha in (("--base", args.base), ("--head", args.head)):
        res = subprocess.run(
            ["git", "rev-parse", "--verify", f"{sha}^{{commit}}"],
            capture_output=True, text=True, encoding="utf-8",
        )
        if res.returncode != 0:
            print(f"ERROR: {label}={sha!r} does not resolve to a commit.",
                  file=sys.stderr)
            return 2

    paths = [Path(x) for x in args.paths] if args.paths else None
    report = scan_added_lines(args.base, args.head, paths=paths)

    # Source du corps : l'env in-memory d'abord (canal des workflow), le
    # fichier en repli (usage local).
    body_text = os.environ.get(args.body_env)
    body_source = f"env:{args.body_env}"
    if body_text is None and args.body_file:
        body_path = Path(args.body_file)
        if not body_path.is_file():
            print(f"ERROR: --body-file={args.body_file!r} is not a readable file.",
                  file=sys.stderr)
            return 2
        body_text = body_path.read_text(encoding="utf-8")
        body_source = f"file:{args.body_file}"
    if body_text is not None:
        report.declared = parse_declared(body_text)

    if args.json:
        print(json.dumps({
            "base": report.base,
            "head": report.head,
            "files_scanned": report.files_scanned,
            "lines_added": report.lines_added,
            "hits": [asdict(h) for h in report.hits],
            "hits_in_named": [asdict(h) for h in report.hits_in_named_decls],
            "declared_in_body": [asdict(d) for d in report.declared],
            "hits_declared": [declared_line(h) for h in report.hits_declared],
            "hits_undeclared": [declared_line(h) for h in report.hits_undeclared],
            "body_source": body_source,
        }, indent=2, ensure_ascii=False))
    else:
        print(render_text(report))

    # Non-zero exit when ANY added anchor -- named declaration, example or
    # top-level -- is not declared in the body (#21387: example anchors are
    # precisely the blind spot of check_axioms, so the declarative red is the
    # only gate that sees them). Declared anchors pass: the reviewer judges
    # the motive.
    return 1 if report.hits_undeclared else 0


if __name__ == "__main__":
    sys.exit(main())
