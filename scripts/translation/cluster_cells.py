"""Lecture d'une cellule : son texte, ses sorties, et ce qui bouge à chaque exécution (#35372)."""
from __future__ import annotations

import re

# Ce qu'une réexécution change sans rien changer au cours : date, version, durée, débit, bruit d'arrondi.
_VOLATILE = re.compile(
    r"\b20\d\d-\d\d-\d\d(?:[T ]\d\d:\d\d(?::\d\d(?:\.\d+)?)?)?"
    r"|\b\d+\.\d+\.\d+\b"
    r"|(?<=\bversion)(?:\s*[:=])?\s*\d+(?:\.\d+)+\b"
    r"|(?:(?<=seconds': )|(?<=time_ms': )|(?<=[a-z]{3}/s=))\d+(?:\.\d+)?(?:e[+-]?\d+)?"
    r"|(?<![\w.])\d+(?:[.,]\d+)?\s?(?:[kmg]i?)?(?:o|b|octets|bytes|it|tokens)/s\b"
    r"|(?<![\w.])(?![01]s)\d+(?:[.,]\d+)?(?:e-?\d+)?\s?(?-i:ms|[µu]s|ns|s(?!['’])|sec|secondes?|seconds?|min|minutes?)\b"
    r"|(?<![\w.])\d(?:\.\d+)?e-1[4-9]\b", re.I)


def text_of(cell: dict) -> str:
    """Source d'une cellule, en une seule chaîne."""
    src = cell.get("source", "")
    return src if isinstance(src, str) else "".join(src)


def output_of(cell: dict) -> str:
    """Texte des sorties d'une cellule : flux et `text/plain`, images exclues."""
    parts, flow = [], None
    for out in cell.get("outputs", []):
        data = out.get("data", {})
        if any(k.startswith("image/") for k in data):
            continue
        txt = out.get("text") or data.get("text/plain") or ""
        txt = txt if isinstance(txt, str) else "".join(txt)
        if flow and out.get("name") == flow:  # un même flux, enregistré en deux morceaux
            parts[-1] += txt
        else:
            parts.append(txt)
        flow = out.get("name")
    return "\n".join(p.rstrip("\n") for p in parts if p.strip())


def steady(text: str) -> str:
    """Texte sans ce qui change à chaque exécution ; une durée reste une durée."""
    return _VOLATILE.sub("<t>", text.replace("\\", "/"))
