#!/usr/bin/env python
# -*- coding: utf-8 -*-


# Copy of `argumentation_analysis/utils/taxonomy_name_lookup.py` from
# the 2025-Epita-Intelligence-Symbolique project
# (https://github.com/jsboigeEpita/2025-Epita-Intelligence-Symbolique),
# Copyright (c) 2025 jsboigeEpita, MIT License.
# Source commit: 9a7cb6b2d (2026-12-22, #16457 lot 5).
# Upstream git blob: cc5d9a5e18c64bbdef628a419716b5c212ab0f9f.
# Import rationale: the literal `argumentation_analysis.*` imports resolve
# through `_epita_vendor_shim.py` -- see NOTICE-EPITA in this directory.
#
# Verbatim integrity: file content below this header is identical to the
# upstream source at the cited commit (LF line ends). No CoursIA modification.
"""One lookup from a fallacy label to the taxonomy node it names (#3773).

The one-shot writers record, on a detection, the family of the node its label
names — so a recorded state replays the same whatever the vendored CSV
becomes. They resolve that node here, by the restitution reader's rule
(``act2_narrative_plugin._reconcile_family``): the exact name first, then a
name that contains the other, in the taxonomy's row order, the first row
carrying the name winning. The two sides are pinned to one answer by
``test_one_shot_taxonomy_record_3773.py`` over the vendored names.

Straight and typographic apostrophes are one letter here, as in the reader
(#3780): most vendored names that carry one exist under a single spelling,
so a lookup that told the two apart answered « hors taxonomie » for the other
spelling.

A label that names no node names none: the caller keeps its own answer and
no family is invented for it (#1019).
"""

from __future__ import annotations

from typing import Any, Dict, Iterable, List, Mapping, Optional, TypeVar

#: The taxonomy's two French name columns, in the order they are read.
NAME_COLUMNS = ("nom_vulgarisé", "text_fr")

_VALUE = TypeVar("_VALUE")


def taxonomy_name_key(name: str) -> str:
    """Fold a name: surrounding space, case, and the apostrophe."""
    return (name or "").strip().lower().replace("’", "'")


def names_relate(name: str, other: str) -> bool:
    """Whether two folded names name one node: equal, or one holds the other.

    A label may be « ad hominem circonstanciel » while the taxonomy holds
    « ad hominem ».
    """
    if not name or not other:
        return False
    return name in other or other in name


def taxonomy_node_names(row: Mapping[str, Any]) -> List[str]:
    """The folded names a row answers to; none for a row without a family."""
    if not str(row.get("Famille") or "").strip():
        return []
    return [
        key
        for key in (
            taxonomy_name_key(str(row.get(column) or "")) for column in NAME_COLUMNS
        )
        if key
    ]


def index_taxonomy_nodes(
    rows: Iterable[Mapping[str, Any]],
) -> Dict[str, Mapping[str, Any]]:
    """Folded name → the row carrying it, the first one winning."""
    index: Dict[str, Mapping[str, Any]] = {}
    for row in rows:
        for key in taxonomy_node_names(row):
            index.setdefault(key, row)
    return index


def lookup_taxonomy_name(name: str, index: Mapping[str, _VALUE]) -> Optional[_VALUE]:
    """What ``index`` holds for the node ``name`` names, or ``None``."""
    key = taxonomy_name_key(name)
    if not key:
        return None
    if key in index:
        return index[key]
    for known, value in index.items():
        if names_relate(key, known):
            return value
    return None


def node_is_named(node: Mapping[str, Any], name: str) -> bool:
    """Whether ``name`` is one of the names ``node`` answers to."""
    key = taxonomy_name_key(name)
    return any(names_relate(key, known) for known in taxonomy_node_names(node))
