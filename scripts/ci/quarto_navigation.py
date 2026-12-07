"""Helpers for identifying Quarto navigation-only configuration changes.

Extracted from quarto_render_scope.py for #29522; behavior remains unchanged.
"""
from __future__ import annotations

import re
from collections.abc import Callable
from pathlib import Path

NAV_ROOTS = ("site", "website")
NAV_BLOCKS = ("navbar", "sidebar")
_KEY_RE = re.compile(r"^(?P<indent>[ ]*)(?P<key>[A-Za-z_][\w-]*):\s*(?:#.*)?$")
_HREF_VALUE_RE = re.compile(r"href:\s*(?P<value>\"[^\"]*\"|'[^']*'|[^\s#]+)")


def _block_end(lines: list[str], start: int, indent: int) -> int:
    """Return the first line after a block with the given indentation."""
    i = start + 1
    while i < len(lines):
        line = lines[i]
        if not line.strip():
            i += 1
            continue
        if len(line) - len(line.lstrip(" ")) <= indent:
            return i
        i += 1
    return len(lines)


def nav_block_ranges(lines: list[str]) -> list[tuple[int, int]]:
    """Return ranges of direct navbar/sidebar children of site/website roots."""
    ranges: list[tuple[int, int]] = []
    i = 0
    while i < len(lines):
        m = _KEY_RE.match(lines[i])
        if not m or len(m.group("indent")) != 0:
            i += 1
            continue
        if m.group("key") not in NAV_ROOTS:
            i = _block_end(lines, i, 0)
            continue
        j = i + 1
        while j < len(lines):
            cm = _KEY_RE.match(lines[j])
            if cm is None:
                j += 1
                continue
            indent = len(cm.group("indent"))
            if indent == 0:
                break
            if indent == 2:
                if cm.group("key") in NAV_BLOCKS:
                    end = _block_end(lines, j, 2)
                    ranges.append((j, end))
                    j = end
                    continue
                j = _block_end(lines, j, 2)
                continue
            j += 1
        i = j
    return ranges


def outside_nav_blocks(yml_text: str) -> str:
    """Return YAML with navigation blocks removed."""
    lines = yml_text.splitlines()
    ranges = nav_block_ranges(lines)
    if not ranges:
        return yml_text
    skip = {i for start, end in ranges for i in range(start, end)}
    return "\n".join(line for i, line in enumerate(lines) if i not in skip)


def nav_hrefs(yml_text: str) -> list[str]:
    """Return every href declared inside a site navigation block."""
    lines = yml_text.splitlines()
    hrefs: list[str] = []
    for start, end in nav_block_ranges(lines):
        for line in lines[start:end]:
            for match in _HREF_VALUE_RE.finditer(line):
                value = match.group("value").strip().strip("\"'")
                if value:
                    hrefs.append(value)
    return hrefs


def classify_nav_href(href: str, repo_root: Path) -> tuple[str, str | None]:
    """Classify an href as external, file, directory, or missing."""
    if not href:
        return "missing", None
    if "://" in href or href.startswith(("mailto:", "tel:")):
        return "external", None
    path = href.split("#", 1)[0].split("?", 1)[0].strip().lstrip("/")
    if not path:
        return "missing", None
    for suffix in ("", ".qmd", ".md", ".ipynb"):
        candidate = path + suffix
        if (repo_root / candidate).is_file():
            return "file", candidate
    if (repo_root / path).is_dir():
        for index in ("index.qmd", "index.md"):
            if (repo_root / path / index).is_file():
                return "file", path + "/" + index
        return "dir", path
    return "missing", None


def yml_nav_delta(base: str, head: str,
                  outside_render_block: Callable[[str], str]) -> tuple[bool, list[str]]:
    """Return whether a YAML delta is nav-only and the hrefs added by the PR."""
    outside_base = outside_render_block(outside_nav_blocks(base))
    outside_head = outside_render_block(outside_nav_blocks(head))
    if outside_base != outside_head:
        return False, []
    base_hrefs = set(nav_hrefs(base))
    added = [href for href in nav_hrefs(head) if href not in base_hrefs]
    return True, added


def nav_scope(base_yml: str, head_yml: str, repo_root: Path,
              outside_render_block: Callable[[str], str]) -> tuple[str, list[str], str]:
    """Return nav scope status, targets and reason; missing hrefs fail closed."""
    confined, added = yml_nav_delta(base_yml, head_yml, outside_render_block)
    if not confined:
        return "other", [], "the _quarto.yml delta is not confined to a navigation block"
    targets: list[str] = []
    missing: list[str] = []
    for href in added:
        kind, path = classify_nav_href(href, repo_root)
        if kind == "missing":
            missing.append(href)
        elif kind == "file" and path:
            targets.append(path)
    if missing:
        return "missing", missing, ("navigation href(s) designate no existing page: %s"
                                     % ", ".join(missing))
    return "confined", targets, ("%d navigation target(s) designated by the added href(s)"
                                 % len(targets))
