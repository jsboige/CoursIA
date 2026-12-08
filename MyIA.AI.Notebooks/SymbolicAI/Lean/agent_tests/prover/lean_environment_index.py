"""Exact oracle of a lemma name: Lean's own environment (#31082).

`prover/lemma_admission.py` confirms a name with two sources that read the
**text** of the sources: the project's `.lean` files, then the static Mathlib
index. Both under-approximate what Lean knows -- the static index stores names
without their namespace (`mem_univ`, never `Finset.mem_univ`) and sees neither
Lean's core, nor constructors, nor structure projections, nor aliases. Measured
on 07/12: 4 of 22 real names confirmed, 18 missed.

This module reads the exact oracle written by
`scripts/lean/lean_environment_index.py`: the list of `env.constants` of an
environment that imports Mathlib (795,212 names on 07/12, toolchain v4.33.0),
stored off-repo under a `(toolchain, Mathlib revision)` key.

The contract, and what keeps a stale index harmless:

* an index is consulted only when its key **equals** the lake's key -- a
  toolchain or Mathlib bump makes the index stale, and a stale index is not
  read at all: the admission falls back to the `[unconfirmed name]` label;
* an index that is absent, empty or unreadable is the same named state -- no
  oracle, therefore no refusal (doctrine of the absence of verdict, #24581);
* only a key match lets an absent name be refused.

Stdlib only, like `mathlib_index.py` and `forensic_guards.py`: its tests load
it by file path, without the LLM stack.
"""

from __future__ import annotations

import json
import os
from pathlib import Path
from typing import Dict, Optional

__all__ = [
    "ENVIRONMENT_INDEX_ENV_VAR",
    "EnvironmentIndex",
    "EnvironmentIndexError",
    "build_command",
    "default_index_dir",
    "index_key",
    "lake_key",
    "load_index",
    "resolve_index_path",
]

#: Environment variable that names the index to read (a `names` file or the
#: directory holding one sub-directory per key).
ENVIRONMENT_INDEX_ENV_VAR = "LEAN_ENVIRONMENT_INDEX_PATH"

NAMES_FILE = "env_names.txt"
MANIFEST_FILE = "manifest.json"
HEADER_PREFIX = "-- constants:"

#: Cache of loaded name sets: (resolved path, mtime_ns) -> EnvironmentIndex.
#: The dump is a few megabytes with 795k lines; re-reading it per admitted
#: name would cost more than the admission itself.
_LOADED: Dict[tuple, "EnvironmentIndex"] = {}


class EnvironmentIndexError(RuntimeError):
    """The environment index is absent, empty, unreadable, or stale."""


def default_index_dir() -> Path:
    """Where the writer organ stores its indexes (off-repo)."""
    base = os.environ.get("LOCALAPPDATA") or str(Path.home() / ".local" / "share")
    return Path(base) / "CoursIA" / "lean-environment-index"


def _sanitize(text: str) -> str:
    """File-name fragment: alphanumerics, dot, dash and underscore only."""
    return "".join(char if (char.isalnum() or char in "._-") else "-"
                   for char in text)


def index_key(toolchain: Optional[str], mathlib_rev: Optional[str]) -> str:
    """Key of an index: the (toolchain, Mathlib revision) pair.

    Mirrors `scripts/lean/lean_environment_index.py::index_key` -- the two
    sides must agree, or a current index would read as stale.
    """
    tool = _sanitize(toolchain or "unknown-toolchain")
    rev = _sanitize((mathlib_rev or "local")[:12])
    return f"{tool}__{rev}"


def read_toolchain(lake_root: Path) -> Optional[str]:
    """`lean-toolchain` content of the lake, or None when absent."""
    try:
        text = (Path(lake_root) / "lean-toolchain").read_text(
            encoding="utf-8").strip()
    except OSError:
        return None
    return text or None


def read_mathlib_rev(lake_root: Path) -> Optional[str]:
    """Pinned Mathlib revision from the lake manifest, or None."""
    root = Path(lake_root).resolve()
    for candidate in (root / "lake-manifest.json",
                      root / ".lake" / "lake-manifest.json"):
        if not candidate.is_file():
            continue
        try:
            data = json.loads(candidate.read_text(encoding="utf-8"))
        except (OSError, ValueError):
            continue
        for package in data.get("packages", []):
            if package.get("name") == "mathlib":
                return package.get("rev")
    return None


def lake_key(lake_root: Path) -> str:
    """Key of a lake: its toolchain and pinned Mathlib revision."""
    return index_key(read_toolchain(lake_root), read_mathlib_rev(lake_root))


def build_command(index_dir: Optional[Path] = None) -> str:
    """Build command, quoted in error messages."""
    target = index_dir or default_index_dir()
    return (
        "python scripts/lean/lean_environment_index.py "
        "--lake-root <lac> --out-dir " + str(target)
    )


class EnvironmentIndex:
    """The exact names of one Lean environment, and the key they belong to."""

    __slots__ = ("key", "toolchain", "mathlib_rev", "names_path",
                 "constants", "names")

    def __init__(self, key: str, toolchain: Optional[str],
                 mathlib_rev: Optional[str], names_path: Path,
                 constants: int, names: set):
        self.key = key
        self.toolchain = toolchain
        self.mathlib_rev = mathlib_rev
        self.names_path = names_path
        self.constants = constants
        self.names = names

    def __len__(self) -> int:
        return len(self.names)

    def contains(self, name: str) -> bool:
        """True when Lean's environment declares exactly this name."""
        return name in self.names


def _read_names(path: Path) -> set:
    """Names of a dump, header skipped. Empty set when the file is empty."""
    names: set = set()
    with path.open("r", encoding="utf-8", errors="replace") as handle:
        for line in handle:
            line = line.rstrip("\r\n")
            if not line or line.startswith(HEADER_PREFIX):
                continue
            names.add(line)
    return names


def _candidate_paths(path: Path) -> list:
    """Files to try for `path`: the file itself, or `<dir>/<key>/names`."""
    if path.is_file():
        return [path]
    if not path.is_dir():
        return []
    found = []
    for child in sorted(path.iterdir()):
        if (child / NAMES_FILE).is_file():
            found.append(child / NAMES_FILE)
    return found


def resolve_index_path(lake_root: Optional[Path] = None,
                       path: Optional[object] = None) -> Optional[Path]:
    """The names file to read: argument, environment variable, default dir.

    Returns None when the caller asked for an implicit lookup and none of the
    candidate locations exists -- an absent oracle is a named state, not an
    exception to raise here.
    """
    if path is not None:
        candidates = _candidate_paths(Path(path))
        return candidates[0] if candidates else Path(path)
    env = os.environ.get(ENVIRONMENT_INDEX_ENV_VAR)
    if env:
        candidates = _candidate_paths(Path(env))
        return candidates[0] if candidates else Path(env)
    if lake_root is None:
        return None
    key = lake_key(Path(lake_root))
    return default_index_dir() / key / NAMES_FILE


def load_index(lake_root: Optional[Path] = None,
               path: Optional[object] = None) -> EnvironmentIndex:
    """Load the exact oracle, or raise `EnvironmentIndexError` naming why not.

    `lake_root` pins the key: an index whose key differs from the lake's is
    reported as STALE and never returned -- a stale oracle refusing a name
    would refuse true names, which is exactly the defect #31082 closes.
    """
    names_path = resolve_index_path(lake_root, path)
    if names_path is None:
        raise EnvironmentIndexError(
            "no lake root and no index path: " + build_command())
    if not names_path.is_file():
        raise EnvironmentIndexError(
            f"environment index not found at {names_path}. Build it with: "
            + build_command())
    try:
        stat = names_path.stat()
    except OSError as exc:
        raise EnvironmentIndexError(f"unreadable environment index: {exc}")
    cache_key = (str(names_path), stat.st_mtime_ns, stat.st_size)
    cached = _LOADED.get(cache_key)
    if cached is not None:
        _check_key(cached, lake_root, names_path)
        return cached
    manifest = {}
    manifest_file = names_path.parent / MANIFEST_FILE
    if manifest_file.is_file():
        try:
            manifest = json.loads(manifest_file.read_text(encoding="utf-8"))
        except (OSError, ValueError):
            manifest = {}
    try:
        names = _read_names(names_path)
    except OSError as exc:
        raise EnvironmentIndexError(f"unreadable environment index: {exc}")
    if not names:
        raise EnvironmentIndexError(
            f"environment index at {names_path} is EMPTY: not an oracle. "
            "Rebuild it with: " + build_command())
    if manifest and manifest.get("complete") is not True:
        # The writer proves the dump complete (header count == names written).
        # A truncated dump would refuse true names, so it is not an oracle.
        raise EnvironmentIndexError(
            f"environment index {names_path} is INCOMPLETE "
            f"({manifest.get('names')} names for {manifest.get('constants')} "
            "announced): not an oracle. Rebuild it with: " + build_command())
    index = EnvironmentIndex(
        key=str(manifest.get("key") or names_path.parent.name),
        toolchain=manifest.get("toolchain"),
        mathlib_rev=manifest.get("mathlib_rev"),
        names_path=names_path,
        constants=int(manifest.get("constants") or len(names)),
        names=names)
    _check_key(index, lake_root, names_path)
    _LOADED.clear()  # one oracle is live at a time; keeps memory bounded
    _LOADED[cache_key] = index
    return index


def _check_key(index: EnvironmentIndex, lake_root: Optional[Path],
               names_path: Path) -> None:
    """Raise `EnvironmentIndexError` when the index does not match the lake."""
    if lake_root is None:
        return
    expected = lake_key(Path(lake_root))
    if index.key == expected:
        return
    raise EnvironmentIndexError(
        f"environment index {names_path} is STALE: its key is {index.key!r}, "
        f"the lake's is {expected!r}. Rebuild it with: " + build_command())
