#!/usr/bin/env python3
"""Copy changed non-render resources into the cached Quarto site.

A scoped render only re-renders changed documents on top of the cached
``_site``. Quarto publishes source files linked from rendered pages as
resources at their repo-root-relative paths (measured 24/12/2026: 330
``.py``/``.cs``/``.lean``/``.rs`` files linked by READMEs/notebooks, 29/30
sampled live URLs return 200). Without a sync, a modified proof or script
keeps being served in its old version until the next full render, and a
file added together with the README that links it gives a dead link.

This organ copies every file added or modified in the push delta that is
not a render document into ``_site/<repo-relative path>``. These files are
already public in the repository, so there is nothing to triage. The
workflow runs it only in scoped mode, after the render step; full renders
rebuild ``_site`` from scratch and need no sync.

Deletions and the old side of a rename are handled upstream:
``plan_removals`` in ``quarto_incremental_render.py`` lists the old path,
and the workflow deletes it from ``_site`` before rendering. The new side
of a rename reaches this organ as an addition (see ``delta_rows``).
"""
from __future__ import annotations

import argparse
import shutil
import subprocess
import sys
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parent.parent.parent

# Paths whose change forces a full render in quarto_incremental_render.py;
# a scoped sync never sees them, but skip defensively.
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
# Rendered by the separate slides pipeline; raw markdown is never a resource.
NON_RESOURCE_PREFIXES = ("slides/", ".github/", ".quarto-cache/")
# Repo-tooling dotfiles, not resources (coordinator: simply ignored).
NON_RESOURCE_DOTFILES = {".gitignore", ".gitattributes", ".gitleaks.toml"}
RENDER_DOCUMENT_SUFFIXES = (".ipynb", ".qmd", ".md")


def delta_rows(base: str, head: str, repo_root: Path) -> list[tuple[str, str]]:
    """Return (status, path) pairs changed between base and head.

    ``--no-renames`` is load-bearing: with Git's default rename detection a
    renamed resource surfaces as a single ``R`` row, which the ``AM`` filter
    drops, so the new path would never be copied into the cached site (the
    old path is removed by ``plan_removals`` upstream). Seen as a deletion
    plus an addition, the addition lands here and is synced.
    """
    result = subprocess.run(
        [
            "git", "-c", "core.quotePath=false", "diff", "--name-status",
            "--no-renames", "--diff-filter=AM", base, head,
        ],
        cwd=repo_root,
        check=True,
        capture_output=True,
        text=True,
        encoding="utf-8",
        errors="replace",
    )
    rows: list[tuple[str, str]] = []
    for line in result.stdout.splitlines():
        if not line.strip():
            continue
        parts = line.split("\t")
        if len(parts) != 2:
            continue
        rows.append((parts[0], parts[1]))
    return rows


def is_syncable(path: str) -> bool:
    """Whether a changed path is a resource to copy into the cached site."""
    if path in GLOBAL_SCOPE_PATHS or path in NON_RESOURCE_DOTFILES:
        return False
    if path.startswith(NON_RESOURCE_PREFIXES):
        return False
    if path.endswith(RENDER_DOCUMENT_SUFFIXES):
        # Rendered by the scoped render loop; the HTML output is the page.
        return False
    return True


def sync_resources(
    base: str,
    head: str,
    repo_root: Path,
    site_dir: Path,
) -> list[str]:
    """Copy added/modified non-render files from the delta into the site.

    Returns the sorted list of copied repo-relative paths. Raises
    FileNotFoundError if a delta file is missing from the checkout, so a
    stale or partial checkout fails the deploy loudly instead of serving
    silently outdated resources.
    """
    copied: list[str] = []
    for _status, path in delta_rows(base, head, repo_root):
        if not is_syncable(path):
            continue
        source = repo_root / path
        if not source.is_file():
            raise FileNotFoundError(f"delta file missing from checkout: {path}")
        target = site_dir / path
        target.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(source, target)
        copied.append(path)
    return sorted(copied)


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--base", required=True, help="cached site source commit")
    parser.add_argument("--head", required=True, help="commit being deployed")
    parser.add_argument("--site", default="_site", help="cached site directory")
    parser.add_argument("--repo-root", default=str(REPO_ROOT))
    args = parser.parse_args()

    copied = sync_resources(
        args.base,
        args.head,
        Path(args.repo_root),
        Path(args.site),
    )
    for path in copied:
        print(f"[quarto-sync] {path} -> {Path(args.site) / path}")
    print(f"[quarto-sync] {len(copied)} resource(s) synced")
    return 0


if __name__ == "__main__":
    sys.exit(main())
