"""CLASS_DESC_DISTANT -- opt-in triage helper of scan_cell_ordering (#29923).

Kept in its own module so that scan_cell_ordering.py stays under the 800-line
ceiling of the script-size ratchet (#26364). scan_cell_ordering imports it only
when --check-class-distance is passed; it is never part of the default pipeline
and never affects the exit code.
"""
from __future__ import annotations

import re

from scan_cell_ordering import _lines

# ---- CLASS_DESC_DISTANT (triage opt-in, #29923) ----
# A markdown cell names a class (`ClassName` in backticks) that a code cell of
# the same notebook defines (`class ClassName(` or `class ClassName:`), yet
# neither the nearest code cell before it nor the nearest after it defines
# that class, and the definition comes LATER. The prose describes code the
# reader has not reached yet: the QC-Py-10 pattern of #29922, invisible to
# the other checks because each cell is locally plausible.
#
# Precision guards, measured on main 1f2bf2fbe68 (#29923):
#   - forward only: a backward mention ("la classe `X` vue plus haut") is a
#     legitimate recall -- the symmetric variant flags 393 cells in 175
#     notebooks, the forward-only one 58 in 42;
#   - a mention that also names a class defined EARLIER is a recall, skipped;
#   - a markdown cell before the first code cell is an introduction that
#     announces the notebook's classes, skipped -- 58 -> 40 cells in 27
#     notebooks, without losing any of the nine QC-Py-10 candidates.
# Still ADVISORY: an exercise statement naming the class its stub defines a
# few cells later, or a section overview, remain legitimate. Severity grows
# with the distance (in cells) between the description and the definition.

_CLASS_DEF_RE = re.compile(r"^\s*class\s+([A-Za-z_]\w*)\s*[(:]", re.M)
_BACKTICK_NAME_RE = re.compile(r"`([A-Za-z_]\w*)`")
CLASS_DESC_MED_DISTANCE = 10


def scan_class_description_distance(cells: list[dict]) -> list[dict]:
    """Triage markdown cells that describe a class defined further down.

    ADVISORY ONLY (see the section comment): candidates to eyeball, never a
    verdict. Severity: MED when the definition is at least
    CLASS_DESC_MED_DISTANCE cells away, LOW otherwise.
    """
    defs: dict[str, int] = {}
    code_idx: list[int] = []
    for i, cell in enumerate(cells):
        if cell.get("cell_type") != "code":
            continue
        code_idx.append(i)
        src = cell.get("source", [])
        for m in _CLASS_DEF_RE.finditer(src if isinstance(src, str) else "".join(src)):
            defs.setdefault(m.group(1), i)
    if not defs:
        return []
    findings = []
    for i, cell in enumerate(cells):
        if cell.get("cell_type") != "markdown":
            continue
        body = "\n".join(_lines(cell.get("source", [])))  # fenced blocks dropped
        names = set(_BACKTICK_NAME_RE.findall(body)) & set(defs)
        if not names:
            continue
        prev_code = max((j for j in code_idx if j < i), default=None)
        if prev_code is None:
            continue  # introduction before any code -- out of scope
        next_code = min((j for j in code_idx if j > i), default=None)
        if any(defs[n] in (prev_code, next_code) for n in names):
            continue  # the description sits next to its class
        if any(defs[n] < i for n in names):
            continue  # recalls a class already defined -- legitimate
        name = min(names, key=lambda n: defs[n])
        distance = defs[name] - i
        findings.append({
            "cell_index": i, "category": "CLASS_DESC_DISTANT",
            "severity": "MED" if distance >= CLASS_DESC_MED_DISTANCE else "LOW",
            "evidence": " ".join(body.split())[:120],
            "message": (
                f"describes `{name}`, defined {distance} cell(s) further down "
                f"(cell #{defs[name]}); neither neighbouring code cell defines it "
                f"(#29923; eyeball before acting)"
            ),
        })
    return findings
