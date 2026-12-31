#!/usr/bin/env python3
"""Choose a fail-closed Quarto render scope for the Pages deployment cache.

Unlike the PR scope checker, a deployed site reuses the previous site's HTML.
Only document-local edits can therefore be scoped. Project configuration,
render-pipeline changes, deletions, unknown paths, and changed pages with
inbound anchor references force a clean full render. A missing, invalid, or
non-ancestor cache base also forces a full render.

CI machinery the deploy job never executes cannot alter the rendered site:
scripts outside RENDER_PIPELINE_SCRIPTS (and their local-import closure) and
workflows other than the deploy workflow are classified non-rendering instead
of forcing a full render (#31958). The sync test
scripts/tests/test_quarto_incremental_pipeline_sync.py keeps the pipeline set
exhaustive against the workflow's invocations and imports, so a new wiring
change fails closed until the set is updated.

Source helpers and repo-tooling dotfiles are likewise non-rendering:
notebooks are rendered statically (``execute.enabled: false``, freeze auto)
and no rendered document inlines source files, so a ``.cs``/``.py``/``.rs``/
``.lean``/``.toml`` helper or a ``.gitignore``/``.gitattributes``/``.gitleaks.toml``
edit cannot change any page (#31958, measured on the 25 completed push runs
since #33079: 11 forced full renders on such paths alone).

Changed non-render files no longer force a full render: after a scoped
render, ``scripts/ci/quarto_sync_resources.py`` copies every added or
modified non-render file from the delta into the cached ``_site/<path>``
(Quarto publishes linked source files as resources, so the sync keeps
them current). Deletions and renames still force a full render, so a
stale cached resource is never retained.
"""
from __future__ import annotations

import argparse
import os
import posixpath
import subprocess
import sys
from html.parser import HTMLParser
from pathlib import Path, PurePosixPath
from urllib.parse import unquote, urlsplit

import quarto_render_scope as qrs

REPO_ROOT = Path(__file__).resolve().parent.parent.parent
CACHE_BASE = REPO_ROOT / ".quarto-cache" / "base.sha"
SAFE_NON_RENDER_CHANGES = {
    "scripts/ci/quarto_site_link_targets.py",
    "scripts/ci/tests/test_quarto_site_link_targets.py",
}
SAFE_NON_RENDER_PREFIXES = ("slides/",)
# Source helpers and repo-tooling dotfiles: no rendering effect while
# execution is disabled and no document inlines them (see module docstring).
# `.quarto-ignore` is deliberately absent: Quarto honours it.
SAFE_NON_RENDER_SUFFIXES = (".cs", ".py", ".rs", ".lean", ".toml", ".cfg", ".ini", ".sh", ".ps1")
SAFE_NON_RENDER_DOTFILES = {".gitignore", ".gitattributes", ".gitleaks.toml"}
GLOBAL_SCOPE_PATHS = {
    "_quarto.yml",
    ".github/workflows/quarto-pages-deploy.yml",
    "scripts/ci/quarto_render_scope.py",
    "scripts/ci/quarto_incremental_render.py",
    "scripts/ci/compare_quarto_sites.py",
    "scripts/ci/quarto_navigation.py",
    "scripts/ci/quarto_css_delta.py",
    "scripts/ci/quarto_readme_titles.py",
    "scripts/ci/quarto_yaml_safe.py",
    "scripts/ci/quarto_csharp_kernel_fix.py",
    "scripts/ci/regen_quarto_render.py",
    "styles.css",
    "favicon.ico",
}
# Scripts the deploy job executes (workflow run: invocations) plus their local
# import closure. A change to any of these can transform every rendered
# document, so it forces a full render. Everything else under scripts/ is CI
# tooling the deploy job never runs: no rendering effect. This set is kept
# exhaustive by scripts/tests/test_quarto_incremental_pipeline_sync.py, which
# re-derives it from the workflow's invocations and the scripts' imports.
RENDER_PIPELINE_SCRIPTS = {
    "scripts/ci/quarto_sync_resources.py",
    "scripts/ci/quarto_render_timing.py",
    # #35875 : ecrit _site/llms.txt a chaque deploy -- une modification du
    # generateur change le site servi, donc rendu complet (et pas un scope
    # sur la seule liste de documents rendus).
    "scripts/ci/generate_llms_txt.py",
    "scripts/curriculum/generate_prereq_map.py",
    "scripts/curriculum/prereq_map_derive.py",
    "scripts/notebook_tools/build_jupyterlite_site.py",
    "scripts/notebook_tools/curriculum/launch_buttons.py",
    "scripts/notebook_tools/pyodide_eligibility.py",
    "scripts/notebook_tools/pyodide_eligibility_report.py",
    "scripts/notebook_tools/pyodide_suffisance.py",
    "scripts/notebook_tools/pyodide_target_stdlib.py",
}


def is_ancestor(base: str, head: str) -> bool:
    """Return whether base is a valid commit ancestor of head."""
    result = subprocess.run(
        ["git", "merge-base", "--is-ancestor", base, head],
        cwd=REPO_ROOT,
        check=False,
        stdout=subprocess.DEVNULL,
        stderr=subprocess.DEVNULL,
    )
    return result.returncode == 0


def cache_base() -> str | None:
    """Read and validate the cached site's source commit."""
    try:
        base = CACHE_BASE.read_text(encoding="utf-8").strip()
    except OSError:
        return None
    if not base:
        return None
    exists = subprocess.run(
        ["git", "cat-file", "-e", f"{base}^{{commit}}"],
        cwd=REPO_ROOT,
        check=False,
        stdout=subprocess.DEVNULL,
        stderr=subprocess.DEVNULL,
    )
    return base if exists.returncode == 0 else None


def is_render_document(path: str) -> bool:
    """Recognize source documents; render-list membership is checked later."""
    return path.endswith((".ipynb", ".qmd", ".md"))


def force_full_for_rows(rows: list[tuple[str, ...]]) -> str | None:
    """Return a reason when a deployment delta is unsafe to scope."""
    for row in rows:
        status, path = row[0], row[1]
        if path in GLOBAL_SCOPE_PATHS:
            return f"{path} changed (deployment-wide rendering effect)"
        if status.startswith("R"):
            return f"{path} renamed (cached-site integrity)"
        if path in SAFE_NON_RENDER_CHANGES:
            continue
        if path.startswith(SAFE_NON_RENDER_PREFIXES):
            continue
        if path.startswith("scripts/"):
            if path in RENDER_PIPELINE_SCRIPTS:
                return f"{path} changed (render-pipeline input)"
            # CI tooling the deploy job never executes: no rendering effect.
            # Exhaustiveness of this split is enforced by the sync test.
            continue
        if path.startswith(".github/"):
            # Only the deploy workflow (GLOBAL_SCOPE_PATHS) affects rendering;
            # other workflows never write _site nor preprocess documents.
            continue
        if status == "D":
            # Even a path currently outside the render list may be linked from
            # a rendered page; do not retain a stale cached output on deletion.
            return f"{path} deleted (cached-site integrity)"
        if path == ".quarto-ignore":
            # Quarto honours .quarto-ignore: a change can hide files from
            # every render, so it stays fail-closed (never synced).
            return f"{path} changed (Quarto honours it)"
        if path in SAFE_NON_RENDER_DOTFILES or path.endswith(SAFE_NON_RENDER_SUFFIXES):
            # Source helper or repo-tooling dotfile, modified or added: no
            # rendering effect (execution disabled, nothing inlines them).
            continue
        # Other added/modified non-render files (assets, linked sources) are
        # copied into the cached site by quarto_sync_resources.py after the
        # scoped render; deletions and renames above stay fail-closed.
    return None


class _AnchorLinkParser(HTMLParser):
    """Collect local anchor links from rendered HTML pages."""

    def __init__(self) -> None:
        super().__init__(convert_charrefs=True)
        self.hrefs: list[str] = []

    def handle_starttag(self, tag: str, attrs: list[tuple[str, str | None]]) -> None:
        if tag in {"a", "area"}:
            href = dict(attrs).get("href")
            if href:
                self.hrefs.append(href)


def _rendered_paths(source_paths: list[str]) -> tuple[set[str], set[str]]:
    """Map changed source documents to both source and output relative paths."""
    sources: set[str] = set()
    outputs: set[str] = set()
    for path in source_paths:
        if not is_render_document(path):
            continue
        sources.add(PurePosixPath(path).as_posix())
        outputs.add(PurePosixPath(path).with_suffix(".html").as_posix())
    return sources, outputs


def _anchor_target(href: str, page_path: str) -> tuple[str, bool] | None:
    """Resolve an href's target and whether it names an anchor fragment."""
    parts = urlsplit(href)
    if not parts.fragment:
        return None

    if parts.scheme or parts.netloc:
        github_prefix = "/jsboige/CoursIA/blob/main/"
        if parts.hostname == "github.com" and parts.path.startswith(github_prefix):
            return unquote(parts.path[len(github_prefix):]), True
        return None

    target = unquote(parts.path)
    if not target:
        return page_path, True
    if target.startswith("/"):
        target = target.lstrip("/")
    else:
        target = posixpath.join(PurePosixPath(page_path).parent.as_posix(), target)
    target = posixpath.normpath(target)
    if target == ".." or target.startswith("../"):
        return None
    if target.endswith("/"):
        target += "README.html"
    return target, True


def has_inbound_anchor_references(site: Path, changed_documents: list[str]) -> bool:
    """Fail closed when an unchanged rendered page links to a changed anchor."""
    if not (site / "index.html").is_file():
        return True
    changed_sources, changed_outputs = _rendered_paths(changed_documents)
    for page in sorted(site.rglob("*.html")):
        if not page.is_file():
            continue
        page_path = page.relative_to(site).as_posix()
        if page_path in changed_outputs:
            continue  # this page will be rerendered with the selected documents
        try:
            parser = _AnchorLinkParser()
            parser.feed(page.read_text(encoding="utf-8", errors="replace"))
        except OSError:
            return True
        for href in parser.hrefs:
            target = _anchor_target(href, page_path)
            if target and target[0] in changed_sources | changed_outputs:
                return True
    return False


def choose_scope(base: str, head: str, entries: list[str]) -> tuple[str, list[str], str]:
    """Use the PR scope engine after enforcing deployment-specific safety."""
    rows = qrs.changed_files(base, head)
    unsafe = force_full_for_rows(rows)
    if unsafe:
        return "full", [], unsafe
    mode, files, reason = qrs.decide(rows, entries, named_assets=qrs.config_named_assets())
    if mode in {"scoped", "empty"}:
        cached_site = REPO_ROOT / "_site"
        if not (cached_site / "index.html").is_file():
            return "full", [], "cached site is missing or incomplete"
    if mode == "scoped" and has_inbound_anchor_references(cached_site, files):
        return "full", [], "unchanged page links to an anchor in a changed document"
    return mode, files, reason


def write_github_output(mode: str, reason: str) -> None:
    """Append machine-readable outputs for the workflow."""
    output = os.environ.get("GITHUB_OUTPUT")
    if output:
        encoded_reason = reason.replace("%", "%25").replace("\n", "%0A")
        with open(output, "a", encoding="utf-8") as stream:
            stream.write(f"mode={mode}\n")
            stream.write(f"reason={encoded_reason}\n")


def write_render_list(path: Path, files: list[str]) -> None:
    """Write selected source paths for explicit one-file Quarto renders."""
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text("".join(f"{name}\n" for name in files), encoding="utf-8")


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--head", required=True, help="commit being rendered")
    parser.add_argument("--mode", choices=("auto", "full", "incremental", "compare"), default="auto")
    parser.add_argument("--expected-base", help="require this exact cached source commit")
    parser.add_argument("--compare-scope", action="append", default=[],
                        help="document to rerender in same-commit comparison mode")
    parser.add_argument("--render-list", type=Path,
                        help="write selected source paths for explicit Quarto renders")
    parser.add_argument("--github-output", action="store_true")
    args = parser.parse_args()

    head = args.head
    base = cache_base()
    mode = "full"
    files: list[str] = []
    reason = "full render requested"

    if args.mode == "compare":
        if not args.compare_scope:
            parser.error("--compare-scope is required with --mode compare")
        entries = qrs.render_list_entries(qrs.QUARTO_YML.read_text(encoding="utf-8"))
        if not entries:
            reason = "_quarto.yml has an empty render list"
        else:
            rows = [("M", path) for path in args.compare_scope]
            mode, files, reason = qrs.decide(rows, entries, named_assets=qrs.config_named_assets())
            if mode != "scoped" or set(files) != set(args.compare_scope) or len(files) != len(args.compare_scope):
                print("::error::comparison scope is not exactly renderable", file=sys.stderr)
                return 2
    elif args.mode == "incremental" and base is None:
        reason = "incremental render requested but cached base is missing or invalid"
    elif args.expected_base and base != args.expected_base:
        reason = f"expected cache base {args.expected_base}, found {base or 'none'}"
    elif args.mode == "auto" and base is None:
        reason = "cached base is missing or invalid"
    elif args.mode != "full" and base and not is_ancestor(base, head):
        reason = f"cached base {base} is not an ancestor of {head}"
    elif args.mode != "full" and base:
        entries = qrs.render_list_entries(qrs.QUARTO_YML.read_text(encoding="utf-8"))
        if not entries:
            reason = "_quarto.yml has an empty render list"
        else:
            mode, files, reason = choose_scope(base, head, entries)

    if args.render_list:
        write_render_list(args.render_list, files)
    print(f"[quarto-incremental] base={base or 'none'} head={head}")
    print(f"[quarto-incremental] mode={mode} ({reason})")
    for path in files:
        print(f"[quarto-incremental]   {path}")
    if args.github_output:
        write_github_output(mode, reason)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
