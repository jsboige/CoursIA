"""Extrait du cadrage éditorial EPITA-IS, commit fa8bf9c9b.

Source : argumentation_analysis/agents/core/reading/first_reading.py.
Licence MIT, Copyright (c) 2025 jsboigeEpita ; voir NOTICE-EPITA.
"""

from typing import List, Optional, Tuple

EDITORIAL_SPAN_MIN_CHARS = 20


def editorial_span_for(raw: str, start: int, end: int) -> Optional[Tuple[int, int]]:
    """Retourne la plus petite note entre crochets contenant [start, end)."""
    if not isinstance(start, int) or not isinstance(end, int):
        return None
    if start < 0 or end < start or end > len(raw):
        return None
    spans: List[Tuple[int, int]] = []
    stack: List[int] = []
    for position, char in enumerate(raw):
        if char == "[":
            stack.append(position)
        elif char == "]" and stack:
            spans.append((stack.pop(), position + 1))
    containing = [
        span
        for span in spans
        if span[0] <= start
        and span[1] >= end
        and span[1] - span[0] >= EDITORIAL_SPAN_MIN_CHARS
    ]
    if not containing:
        return None
    return min(containing, key=lambda span: span[1] - span[0])


def unit_editorial_span(
    raw: str,
    offset: object,
    unit_text: object = "",
    source_quote: object = None,
) -> Optional[Tuple[int, int]]:
    """Retourne la note qui contient entièrement l'unité, si elle existe."""
    if not isinstance(offset, int) or isinstance(offset, bool):
        return None
    text = str(raw or "")
    if not text or not (0 <= offset < len(text)):
        return None
    end = offset + max(len(str(unit_text or "")), len(str(source_quote or "")))
    return editorial_span_for(text, offset, min(end, len(text)))
