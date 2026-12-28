#!/usr/bin/env python3
"""

La couche de DÉTECTION des bandeaux de sonde (#26364, tranche T7).

`scripts/notebook_tools/environnement/strip_probe_banner.py` (l'organe) lit les carnets,
réécrit les fichiers réparés, parcourt le dépôt et rend les codes de sortie.
Ce module ne lit RIEN : il reçoit du texte ou des structures DÉJÀ lues et
rend des structures.

Ce que ce module décide
-----------------------
* la RECONNAISSANCE d'un bandeau (`has_banner`, `has_discovery_variant`) ;
* les ENSEMBLES de signatures (`BANNER_SIGNATURES`,
  `DISCOVERY_VARIANT_SIGNATURES`, `VARIANTS`) ;
* la forme d'une ENVELOPPE VIDE laissée par une réparation antérieure
  (`is_empty_envelope`) ;
* les BORNES et les DÉCOUPES du texte JSON brut, avec conscience des
  chaînes JSON (`_json_array_bodies`, `_json_top_level_spans`,
  `_find_text_html_list_bounds`) ;
* le RETRAIT des enveloppes vides d'un texte brut (`_drop_empty_envelopes`) ;
* le GARDE structurel du bootstrap découverte (`_is_single_div_block`) ;
* la TABLE de décision des variantes (`variant_steps`).

Ce qui reste dans l'organe
--------------------------
Les effets : la lecture des carnets sur le disque, l'écriture des fichiers
réparés, l'énumération des carnets du dépôt, la ligne de commande et les
codes de sortie. Deux des fonctions visées par la tranche sont IMPURES et
restent donc dans l'organe, leur cœur de décision étant ici :
* `strip_banner_in_place` — elle ouvre puis réécrit le carnet ; le choix de
  la variante, lui, est `variant_steps` ;
* `count_banner_units` — elle lit le carnet ; le choix de la variante, lui,
  est `variant_steps`.

Un organe propose, il ne fait pas autorité : ce module ne rend AUCUN code de
sortie, n'écrit AUCUN fichier, ne lit AUCUNE horloge, n'émet AUCUNE
journalisation et ne parle à AUCUN réseau. La flèche est à sens unique :
l'organe importe ce module, ce module n'importe jamais l'organe.
"""

from __future__ import annotations

import json
import re

# Distinctive substrings the dotnet-interactive kernel always embeds in the
# probeAddresses banner. ANY of these in ``data["text/html"]`` flags the
# output as the banner (verified on .NET notebooks produced by
# dotnet-interactive 1.0.x — also covers ``probingAddresses`` and the
# ``loadDotnetInteractiveApi`` bootstrap helper the script calls).
# This is the PROBE-ONLY set: the probe stripper in ``strip_probe_banner``
# restricts itself to these tokens, because the discovery bootstrap occupies
# a WHOLE output and dropping only its signature-bearing line would leave a
# broken bootstrap remnant. The guard-facing detection set is
# ``BANNER_SIGNATURES`` (defined below, after the discovery set), which now
# includes the discovery token too — see the widening note there (#23530).
PROBE_SIGNATURES = ("probeAddresses", "probingAddresses", "loadDotnetInteractiveApi")


# The .NET Interactive kernel emits TWO distinct bootstrap banners:
#
# 1. the ``probeAddresses`` HTTP bootstrap -- the three signatures above,
#    whose script enumerates the worker's network interfaces;
# 2. the "this cell" discovery bootstrap -- a
#    ``<div id='dotnet-interactive-this-cell-$CACHE_BUSTER$'>`` plus a
#    require.js bootstrap fetching ``${rootUrl}discovery``. It carries NONE
#    of the three signatures above: it is a different banner, not a variant
#    of the same text, hence its own detection set.
#
# The two sets were kept DISJOINT until the residue was swept: ``BANNER_SIGNATURES``
# is the detection set of the repo-wide banner guard
# (``scripts/ci/fast_lane_registry.py`` -> ``--scan-all --check``), calibrated
# against the COMMITTED corpus, so appending the discovery signature reported
# the INHERITED residue as defects -- 177 grandfathered notebooks measured on
# 2026-10-30 -- which is exactly the widening that was measured and reverted
# on #22728. The sweep (#23530) stripped the last 24 carriers on 2026-12-24
# (scan --variant discovery --check: 0 notebooks), so the guard may now
# widen: ``BANNER_SIGNATURES`` is the union, and the default
# ``--scan-all --check`` flags a future discovery output as well.
# ``DISCOVERY_VARIANT_SIGNATURES`` stays the named discovery set for
# ``has_discovery_variant`` and the output-level discovery stripper; the
# probe stripper keeps using ``PROBE_SIGNATURES`` alone (dropping only the
# signature-bearing line of a discovery output would leave a broken
# bootstrap behind, which the discovery stripper then refuses).
#
# Measured shape of the discovery banner (origin/main, 2026-10-30): one
# output per notebook, its ``data`` keys exactly ``["text/html"]``, and no
# ``<pre>``/``<span>`` (the bootstrap is the whole output). The unit to
# strip is therefore the OUTPUT, not a line inside it.
DISCOVERY_VARIANT_SIGNATURES = ("dotnet-interactive-this-cell",)

# Guard-facing detection set: both banners. ``has_banner`` defaults to this.
BANNER_SIGNATURES = PROBE_SIGNATURES + DISCOVERY_VARIANT_SIGNATURES

# Named detection sets, selected by ``--variant``. ``probe`` is the default
# and keeps the behaviour of the repo-wide guard byte-identical.
VARIANTS = {
    "probe": BANNER_SIGNATURES,
    "discovery": DISCOVERY_VARIANT_SIGNATURES,
    "both": PROBE_SIGNATURES + DISCOVERY_VARIANT_SIGNATURES,
}


def has_banner(blob, signatures=BANNER_SIGNATURES):
    """Return True if any banner signature appears in the HTML blob.

    The on-disk format is a ``list[str]`` (one line per element) but a single
    string is also tolerated for robustness.

    ``signatures`` defaults to the guard-facing ``BANNER_SIGNATURES``; the
    discovery bootstrap is detected through its own set (see
    ``has_discovery_variant``).
    """
    if isinstance(blob, list):
        return any(any(sig in line for sig in signatures) for line in blob)
    if isinstance(blob, str):
        return any(sig in blob for sig in signatures)
    return False


def has_discovery_variant(blob):
    """True if the blob carries the "this cell" discovery bootstrap."""
    return has_banner(blob, DISCOVERY_VARIANT_SIGNATURES)


def variant_steps(variant):
    """Les etapes que la variante demande, dans l'ordre d'execution.

    - ``probe`` (défaut) : le bootstrap HTTP ``probeAddresses`` seul ;
    - ``discovery`` : le bootstrap "this cell" seul ;
    - ``both`` : les deux, sonde puis découverte.

    Une variante inconnue retombe sur ``probe``, comme la cascade de ``if``
    de l'organe : la table de décision vit ici, l'organe se contente de
    mesurer puis d'appliquer les étapes dans cet ordre.
    """
    if variant == "discovery":
        return ("discovery",)
    if variant == "both":
        return ("probe", "discovery")
    return ("probe",)


def is_empty_envelope(obj):
    """True for the envelope the banner strip itself leaves behind (#20190).

    Shape produced on disk once the banner is removed::

        {"output_type": "display_data", "data": {"text/html": ""}, "metadata": {}}

    An empty ``display_data`` renders nothing, so the whole output carries no
    information — it is the *wrapper* of a banner that is gone, not a result.
    It also survives every later run of this tool: with no banner left,
    ``count_banner_lines`` returns 0 and the notebook is skipped, so the
    residue is permanent by construction (53 notebooks tracked in #20190).
    """
    if not isinstance(obj, dict) or obj.get("output_type") != "display_data":
        return False
    data = obj.get("data")
    if not isinstance(data, dict) or list(data.keys()) != ["text/html"]:
        return False
    v = data["text/html"]
    if isinstance(v, list):
        v = "".join(str(part) for part in v)
    return isinstance(v, str) and v.strip() == ""


def _json_array_bodies(text, key):
    """``(body_start, body_end)`` of every ``"<key>": [ ... ]`` array body.

    Bracket balancing with JSON-string awareness: brackets inside string
    literals (the banner embeds JS array literals) must not move the depth.
    """
    out = []
    for m in re.finditer(re.escape(key) + r"\s*:\s*\[", text):
        start = m.end()
        depth = 1
        in_str = False
        esc = False
        i = start
        while i < len(text):
            ch = text[i]
            if in_str:
                if esc:
                    esc = False
                elif ch == "\\":
                    esc = True
                elif ch == '"':
                    in_str = False
            elif ch == '"':
                in_str = True
            elif ch == "[":
                depth += 1
            elif ch == "]":
                depth -= 1
                if depth == 0:
                    out.append((start, i))
                    break
            i += 1
    return out


def _json_top_level_spans(body):
    """``(start, end)`` of each top-level element of a JSON array body."""
    spans = []
    depth = 0
    in_str = False
    esc = False
    start = None
    i = 0
    while i < len(body):
        ch = body[i]
        if in_str:
            if esc:
                esc = False
            elif ch == "\\":
                esc = True
            elif ch == '"':
                in_str = False
        elif ch == '"':
            in_str = True
            if depth == 0 and start is None:
                start = i
        elif ch in "[{":
            if depth == 0 and start is None:
                start = i
            depth += 1
        elif ch in "]}":
            depth -= 1
            if depth == 0 and start is not None:
                spans.append((start, i + 1))
                start = None
        elif ch == "," and depth == 0:
            if start is not None:
                spans.append((start, i))
                start = None
        elif depth == 0 and start is None and not ch.isspace():
            start = i
        i += 1
    if start is not None and body[start:].strip():
        spans.append((start, len(body)))
    return spans


def _drop_empty_envelopes(new_text):
    """Remove empty ``display_data`` envelopes from every ``outputs`` array.

    Operates on raw notebook text so every other byte is preserved (same
    philosophy as the banner passes). Returns ``(new_text, dropped)``.
    """
    dropped = 0
    # Reverse file-offset order: each edit shrinks the file, so earlier
    # offsets stay valid.
    for body_start, body_end in reversed(_json_array_bodies(new_text, '"outputs"')):
        body = new_text[body_start:body_end]
        spans = _json_top_level_spans(body)
        drops = []
        for s, e in spans:
            chunk = body[s:e]
            try:
                obj = json.loads(chunk)
            except json.JSONDecodeError:
                continue
            if not is_empty_envelope(obj):
                continue
            if re.match(r"\s*,", body[e:]):
                tail = re.match(r"\s*,", body[e:])
                after_comma = e + tail.end()
                # Also take the line break + indentation that opened the NEXT
                # element: the element we keep already has its own preceding
                # indentation, so leaving both would strand a whitespace-only
                # line in the array (valid JSON, but off the canonical
                # one-output-per-line shape). Require a newline in the run so a
                # compact single-line array is never mangled.
                ws = re.match(r"[ \t]*\n[ \t]*", body[after_comma:])
                drops.append((s, after_comma + (ws.end() if ws else 0)))
            else:
                pre = re.search(r",\s*$", body[:s])
                if pre:
                    drops.append((pre.start(), e))
                else:
                    # Only element: drop it and the line it sat on, so the
                    # array reads as an empty one rather than one holding a
                    # blank line.
                    lead = re.search(r"[ \t]*\n[ \t]*$", body[:s])
                    drops.append((lead.start() if lead else s, e))
        if not drops:
            continue
        parts = []
        prev_end = 0
        for s, e in sorted(drops):
            if s < prev_end:  # overlap guard (adjacent envelopes)
                continue
            parts.append(body[prev_end:s])
            prev_end = e
        parts.append(body[prev_end:])
        new_body = "".join(parts)
        if new_body != body:
            new_text = new_text[:body_start] + new_body + new_text[body_end:]
            dropped += len(drops)
    return new_text, dropped


def _find_text_html_list_bounds(raw):
    """Return list of ``(body_start, body_end)`` for each ``"text/html": [...]``
    block in ``raw`` notebook JSON.

    ``body_start`` is the offset of the first char AFTER the opening ``[``,
    ``body_end`` is the offset of the closing ``]`` (exclusive — so the body
    is ``raw[body_start:body_end]``).

    The scan is **JSON-string-aware**: ``]`` characters appearing inside JSON
    string literals (e.g. a banner element containing a JS array literal
    ``"probeAddresses([\"http://...\"])"``) are NOT treated as list-end
    markers. This is essential because the .NET bootstrap banner embeds an
    inline JS array literal ``probeAddresses(["http://...","http://..."])``
    that would otherwise prematurely close the JSON list-form value.

    Naive regex ``r'"text/html"\\s*:\\s*\\[([^\\]]*)\\]'`` fails on real
    GameTheory-10 notebook because of this — ``[^\\]]*`` stops at the first ``]``
    inside a banner element, truncating the body to ~970 chars and missing
    6 of 9 banner elements.

    Returned bounds are valid against the raw bytes; callers should re-scan
    after each text edit (since the body shifts when banner elements are
    dropped).
    """
    blocks = []
    head_pat = re.compile(r'"text/html"\s*:\s*\[')
    for head in head_pat.finditer(raw):
        body_start = head.end()  # index right after the [
        depth = 1
        i = body_start
        in_string = False
        escape_next = False
        while i < len(raw):
            ch = raw[i]
            if escape_next:
                escape_next = False
                i += 1
                continue
            if in_string:
                if ch == "\\":
                    escape_next = True
                elif ch == '"':
                    in_string = False
                i += 1
                continue
            # not in string
            if ch == '"':
                in_string = True
                i += 1
                continue
            if ch == "[":
                depth += 1
            elif ch == "]":
                depth -= 1
                if depth == 0:
                    blocks.append((body_start, i))
                    break
            i += 1
    return blocks


_DIV_TAG = re.compile(r"<(/?)div\b[^>]*>")


def _is_single_div_block(html):
    """True when ``html`` is ONE balanced ``<div>...</div>`` block, nothing else.

    The discovery bootstrap occupies a whole output as a single
    ``display:none`` placeholder div (measured: 98 list elements, opening on
    ``<div>`` and closing on ``</div>``). A genuine result sharing that output
    would sit OUTSIDE the root block -- so this guard, and not the mime-key
    check (which only says *which keys* the output carries), is what stops the
    whole-body delete on the list form from destroying real content.

    False positives are the safe direction here: a refused output is reported
    as ``SKIP`` and left byte-identical, while a destroyed one is
    unrecoverable.
    """
    if isinstance(html, list):
        text = "".join(part for part in html if isinstance(part, str))
    elif isinstance(html, str):
        text = html
    else:
        return False
    s = text.strip()
    if not s.startswith("<div"):
        return False
    depth = 0
    for m in _DIV_TAG.finditer(s):
        if m.group(1):
            depth -= 1
            if depth == 0:
                return not s[m.end():].strip()
        else:
            depth += 1
    return False
