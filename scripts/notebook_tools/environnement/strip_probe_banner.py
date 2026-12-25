#!/usr/bin/env python3
"""Strip the .NET Interactive ``probeAddresses`` HTTP-bootstrap banner from notebooks.

When ``dotnet-interactive`` (the .NET kernel) executes the first code cell of a
notebook, it injects a ``display_data`` output whose ``data["text/html"]`` is a
``<script>`` that calls ``probeAddresses`` / ``loadDotnetInteractiveApi`` /
``probingAddresses``. The script text embeds the worker's full network interface
list, including:

- host **LAN IPv4** (``192.168.x.x``),
- **WSL/Docker bridge** IPs (``172.x.x.x``),
- **link-local IPv6** (``fe80::...``),
- and the host's **public globally-routable IPv6** (``2a01:e0a:...`` Orange-FR /32,
  ISP + geo, internet-reachable).

On a **public** repo this leaks the maintainer's real internet-facing host
addresses. The banner is dead noise in a static notebook (only acts inside a
live kernel session) — zero pedagogical value.

This is a regression of #2727/#2733 (the original scrub was output-only and
**non-durable**: every kernel re-exec re-injects the banner). See
``gh issue view 6309`` for the full post-mortem (183 notebooks affected at the
time of writing; subsequent firsthand scans show 203 .NET notebooks carrying
the banner). The fix is to make the leak **un-committable** by running this
script as a pre-commit hook so every commit is screened before landing.

The strip is **output-only** — no source code is touched, ``execution_count``
is preserved, the surrounding ``outputs: [...]`` shape is unchanged. This is
the same surgical philosophy as ``scrub_papermill_paths.py``: a text-level edit
on the on-disk JSON so the rest of the file is byte-identical (no JSON
re-serialization, no float coercion, no metadata churn).

Usage:
    python strip_probe_banner.py --scan <path>      # dry-run, list only
    python strip_probe_banner.py --scan-all         # dry-run repo-wide
    python strip_probe_banner.py --scan-all --check # exit 1 if defects found
    python strip_probe_banner.py --apply <path>     # fix in place
    python strip_probe_banner.py --apply-all        # fix repo-wide

Variants (``--variant``):

- ``probe`` (default) — the ``probeAddresses`` HTTP bootstrap above. This is
  the detection set the repo-wide guard is calibrated on; the default path is
  byte-identical to the historical behaviour.
- ``discovery`` — the "this cell" discovery bootstrap
  (``dotnet-interactive-this-cell``), a DIFFERENT banner emitted by the
  kernel, which occupies a whole ``display_data`` output. The strip removes
  the output, not lines inside it.
- ``both`` — the two sets together.

The sets were deliberately **disjoint** until the residue was swept: the
guard is calibrated against the committed corpus, so folding the discovery
signature into ``BANNER_SIGNATURES`` would report the inherited residue
(177 notebooks measured on 2026-10-30) as new defects. The sweep (#23530)
stripped the last 24 carriers on 2026-12-24, so ``BANNER_SIGNATURES`` now
includes the discovery token and the default guard flags both banners. The
*stripper* stays split: the probe step drops only signature-bearing lines
and restricts itself to ``PROBE_SIGNATURES`` (dropping the div line of a
discovery output would leave a broken bootstrap behind); discovery outputs
are removed whole by the ``discovery`` step.
"""

import argparse
import glob
import json
import os
import re
import sys


# La couche de DÉTECTION (prédicats, ensembles de signatures, bornes et
# découpes du JSON brut, enveloppes vides) vit dans un module PUR :
# `probe_banner_detect`. L'organe la ré-exporte sous ses noms historiques et
# garde les effets (lecture, écriture, parcours du dépôt, ligne de commande).
if __package__:
    try:
        from ..probe_banner_detect import (
            BANNER_SIGNATURES,
            PROBE_SIGNATURES,
            DISCOVERY_VARIANT_SIGNATURES,
            VARIANTS,
            _drop_empty_envelopes,
            _find_text_html_list_bounds,
            _is_single_div_block,
            _json_array_bodies,
            _json_top_level_spans,
            has_banner,
            has_discovery_variant,
            is_empty_envelope,
            variant_steps,
        )
    except ImportError:  # racine environnement. : notebook_tools sur sys.path
        sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
        from probe_banner_detect import (
            BANNER_SIGNATURES,
            PROBE_SIGNATURES,
            DISCOVERY_VARIANT_SIGNATURES,
            VARIANTS,
            _drop_empty_envelopes,
            _find_text_html_list_bounds,
            _is_single_div_block,
            _json_array_bodies,
            _json_top_level_spans,
            has_banner,
            has_discovery_variant,
            is_empty_envelope,
            variant_steps,
        )
else:  # invocation en script (`python scripts/notebook_tools/environnement/strip_probe_banner.py`, hook pre-commit)
    sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
    from probe_banner_detect import (
        BANNER_SIGNATURES,
        PROBE_SIGNATURES,
        DISCOVERY_VARIANT_SIGNATURES,
        VARIANTS,
        _drop_empty_envelopes,
        _find_text_html_list_bounds,
        _is_single_div_block,
        _json_array_bodies,
        _json_top_level_spans,
        has_banner,
        has_discovery_variant,
        is_empty_envelope,
        variant_steps,
    )


def count_banner_lines(nb_path, signatures=BANNER_SIGNATURES):
    """Count the total banner-bearing list elements across the notebook.

    Each ``text/html`` output can contain multiple lines that embed a banner
    signature (the .NET bootstrap script is multi-line: ``probeAddresses`` is
    on one line, ``loadDotnetInteractiveApi`` on another, etc.). ``find_banner_outputs``
    counts OUTPUTS (one per cell); this counts the number of *distinct*
    banner-bearing list elements (multiple per output) so the strip PASS/FAIL
    decision is meaningful.

    The semantic is **distinct banner-bearing elements**, not **signature
    occurrences** — a single element like
    ``"async function probeAddresses(probingAddresses) {"`` embeds two
    signatures but counts once (matches what the strip removes). Without this
    semantic alignment, `count_banner_lines` and the strip return count
    diverge (3 banner elements vs 9 signature hits on real
    GameTheory-10 notebook), and the ``FIXED == pre`` reporting invariant
    fails.
    """
    try:
        with open(nb_path, encoding="utf-8") as f:
            nb = json.load(f)
    except (OSError, json.JSONDecodeError):
        return 0
    n = 0
    for cell in nb.get("cells", []):
        if cell.get("cell_type") != "code":
            continue
        for out in cell.get("outputs", []):
            data = out.get("data", {})
            if not isinstance(data, dict):
                continue
            html = data.get("text/html")
            if isinstance(html, list):
                for line in html:
                    # One banner-bearing list element = +1, regardless of how
                    # many of the signatures it embeds.
                    if any(sig in line for sig in signatures):
                        n += 1
            elif isinstance(html, str):
                if any(sig in html for sig in signatures):
                    n += 1
    return n


def count_discovery_outputs(nb_path):
    """Count the outputs carrying the "this cell" discovery bootstrap.

    The unit is the OUTPUT (not a line inside it): the bootstrap occupies a
    whole ``display_data`` output -- measured on the inherited corpus
    (177 carriers on 2026-10-30, 24 on 2026-12-24), one output each,
    ``data`` keys exactly ``["text/html"]``.

    An output carrying the bootstrap AND other mime keys is counted here
    but REFUSED by the strip (blanking it would destroy a real result).
    """
    try:
        with open(nb_path, encoding="utf-8") as f:
            nb = json.load(f)
    except (OSError, json.JSONDecodeError):
        return 0
    n = 0
    for cell in nb.get("cells", []):
        if cell.get("cell_type") != "code":
            continue
        for out in cell.get("outputs", []) or []:
            data = out.get("data")
            if not isinstance(data, dict):
                continue
            if has_discovery_variant(data.get("text/html")):
                n += 1
    return n


def count_banner_units(nb_path, variant="probe"):
    """Count the strip units of the selected variant.

    - ``probe``: banner-bearing list elements (the historical semantic);
    - ``discovery``: outputs carrying the discovery bootstrap;
    - ``both``: the sum of the two.

    The count is what the strip is expected to remove, so the caller's
    ``FIXED == pre`` invariant holds for every variant. L'organe mesure (il
    lit le carnet), le module décide quelles étapes la variante demande.
    """
    total = 0
    for step in variant_steps(variant):
        if step == "discovery":
            total += count_discovery_outputs(nb_path)
        else:
            # Apply units: probe-only signatures. The probe stripper never
            # touches discovery outputs (see _strip_probe_banner_in_place),
            # so counting discovery lines here would break the
            # FIXED == pre invariant. Detection (what --check flags) is
            # count_defects below, which uses the full BANNER_SIGNATURES.
            total += count_banner_lines(nb_path, PROBE_SIGNATURES)
    return total


def count_defects(nb_path, variant="probe"):
    """Detection count for the selected variant (what ``--check`` flags).

    Unlike ``count_banner_units`` (the units the strip will remove), the
    ``probe`` variant counts banner-bearing lines under the full
    ``BANNER_SIGNATURES`` — including the discovery token since the
    #23530 sweep — so a discovery-only notebook is a defect for the
    default guard even though the probe *stripper* leaves it to the
    discovery step.
    """
    total = 0
    for step in variant_steps(variant):
        if step == "discovery":
            total += count_discovery_outputs(nb_path)
        else:
            total += count_banner_lines(nb_path)
    return total


def count_empty_envelopes(nb_path):
    """Count empty ``display_data`` envelopes across the notebook (see #20190)."""
    try:
        with open(nb_path, encoding="utf-8") as f:
            nb = json.load(f)
    except (OSError, json.JSONDecodeError):
        return 0
    n = 0
    for cell in nb.get("cells", []):
        for out in cell.get("outputs", []) or []:
            if is_empty_envelope(out):
                n += 1
    return n


def find_banner_outputs(nb_path, signatures=BANNER_SIGNATURES):
    """Return list of (cell_index, output_index) for banner outputs.

    Only inspects code-cell ``outputs[].data["text/html"]``. Markdown cells and
    other output types (``stream``, ``error``) are never banner targets — the
    kernel only injects ``display_data``.
    """
    try:
        with open(nb_path, encoding="utf-8") as f:
            nb = json.load(f)
    except (OSError, json.JSONDecodeError):
        return []

    hits = []
    for ci, cell in enumerate(nb.get("cells", [])):
        if cell.get("cell_type") != "code":
            continue
        for oi, out in enumerate(cell.get("outputs", [])):
            data = out.get("data", {})
            if not isinstance(data, dict):
                continue
            html = data.get("text/html")
            if has_banner(html, signatures):
                hits.append((ci, oi))
    return hits


def _strip_probe_banner_in_place(nb_path):
    """Remove banner ``text/html`` outputs by editing the data key on disk.

    Surgical text-level edit preserving every other byte (no JSON
    re-serialization, no float coercion, no metadata churn — same philosophy
    as ``scrub_papermill_paths.py``).

    Two on-disk shapes for ``data["text/html"]`` are handled:

    1. **list[str]** (one HTML line per element, common in older Jupyter /
       nbformat 4): each banner-bearing element is dropped in place via a
       regex rewrite on the raw JSON. The list shape (``[... , ..., ...]``)
       is preserved.

    2. **str** (one inline HTML string, common when the kernel emits a single
       ``<script>...</script>`` block): the whole ``display_data`` output is
       dropped from ``outputs`` via a targeted text rewrite. Blanking the
       string instead (the previous behaviour) left an empty envelope behind
       — ``{"data": {"text/html": ""}, ...}`` — which no later run could see
       again, since with no banner left the tool skips the notebook. That
       residue is #20190 (53 notebooks).

    Any empty envelope already on disk (whatever put it there) is removed by
    the same call, so the fix is self-healing for notebooks stripped by an
    older version.

    Returns ``(outputs_with_banner, lines_fixed)``. ``lines_fixed`` counts
    banner-bearing JSON list elements rewritten (case 1) or string
    replacements performed (case 2, always 1 per output) — envelope removals
    are not counted, so the caller's ``FIXED == pre`` invariant (banner
    count) still holds.

    Probe-only: outputs bearing a discovery token but no probe signature
    are NOT hits here. Dropping only their signature-bearing line would
    leave a broken bootstrap behind; the discovery step removes the whole
    output (``--variant discovery`` or ``--variant both``).
    """
    hits = find_banner_outputs(nb_path, PROBE_SIGNATURES)

    with open(nb_path, encoding="utf-8") as f:
        text = f.read()

    # Build a per-cell per-output picture from the JSON: for each hit, decide
    # whether the data["text/html"] is a string (case 2 — easy: replace the
    # whole string with "") or a list (case 1 — rewrite each banner element).
    try:
        with open(nb_path, encoding="utf-8") as f:
            nb = json.load(f)
    except (OSError, json.JSONDecodeError):
        return (len(hits), 0)

    new_text = text
    fixed = 0
    # String-form: anchor on the JSON substring pattern ``"text/html": "<...>"``.
    str_pat = re.compile(
        r'"text/html"\s*:\s*"((?:[^"\\]|\\.)*)"',
    )
    # List-form: bounds are computed by _find_text_html_list_bounds() (JSON-
    # string-aware bracket-balancing scanner), not by a regex, because banner
    # elements can embed inner ``[...]`` JS array literals (e.g.
    # ``probeAddresses([\"http://...\"]);``) that would prematurely close
    # ``[^\]]*``.

    # First, handle string-form banners by replacing the full string with "".
    # We walk the list of (cell_idx, output_idx) hits in REVERSE order of
    # file offset (so earlier offsets stay valid after each edit).
    str_targets = []  # list of (output_idx_in_file_offset_terms, sigs, full_str)
    # Rebuild (file_offset, full_banner_string) pairs for string-form hits.
    for ci, oi in hits:
        try:
            cell = nb["cells"][ci]
        except (IndexError, KeyError):
            continue
        outs = cell.get("outputs", [])
        if oi >= len(outs):
            continue
        html = outs[oi].get("data", {}).get("text/html")
        if isinstance(html, str) and has_banner(html, PROBE_SIGNATURES):
            str_targets.append((ci, oi, html))
        # list-form is handled by the bracket-scanner below; we don't need
        # to rebuild it.

    # Apply string-form replacements first (each one shrinks the file, so we
    # walk from the END of the file backwards to keep earlier offsets valid).
    # We re-search after each edit to get fresh offsets.
    for ci, oi, banner_str in reversed(str_targets):
        for m in list(str_pat.finditer(new_text)):
            raw_value = m.group(1)
            # Decode JSON escape sequences to compare with the parsed string.
            try:
                decoded = json.loads('"' + raw_value + '"')
            except json.JSONDecodeError:
                continue
            if decoded == banner_str:
                # Replace the whole "text/html": "<...>" with "text/html": "".
                new_text = new_text[:m.start()] + '"text/html": ""' + new_text[m.end():]
                fixed += 1
                break

    # Then, handle list-form banners by dropping banner-bearing elements.
    # Process blocks in REVERSE order of file offset so earlier offsets stay
    # valid after each edit (each edit shrinks the file).
    blocks = _find_text_html_list_bounds(new_text)
    # Filter to blocks that correspond to banner outputs (recompute via
    # JSON parse + per-block signature scan, matching find_banner_outputs
    # semantic: any signature-bearing element → block is "banner-bearing").
    banner_block_bounds = []
    elem_pat = re.compile(r'"((?:[^"\\]|\\.)*)"')
    for body_start, body_end in blocks:
        body = new_text[body_start:body_end]
        for em in elem_pat.finditer(body):
            try:
                decoded = json.loads('"' + em.group(1) + '"')
            except json.JSONDecodeError:
                continue
            if has_banner(decoded, PROBE_SIGNATURES):
                banner_block_bounds.append((body_start, body_end))
                break
    # Process list-form banner blocks: drop each banner-bearing element AND its
    # following comma (if any), OR its preceding comma (if it's the last
    # element in the list). Walk blocks in REVERSE file-offset order so
    # earlier offsets stay valid after each edit (each edit shrinks the
    # file). For each block, walk elements in NATURAL (forward) order over
    # the ORIGINAL `body` (captured before any modification), then assemble
    # the new body once at the end — this avoids offset drift caused by
    # repeated `new_body` rewrites.
    for body_start, body_end in reversed(banner_block_bounds):
        body = new_text[body_start:body_end]
        elems = list(elem_pat.finditer(body))
        if not elems:
            continue

        # Decide spans to DROP from the original body. Each drop span covers
        # either: (a) the entire element plus its trailing comma+whitespace,
        # (b) the entire element plus its preceding comma+whitespace (if the
        # element is the last in the list, no trailing comma), or (c) the
        # element only (single-element list — we later replace its content
        # with "" to preserve list shape).
        drop_spans = []  # list of (start, end, mode) where mode in {"trail","head","only"}
        replaced_here = 0
        for em in elems:
            try:
                decoded = json.loads('"' + em.group(1) + '"')
            except json.JSONDecodeError:
                continue
            if not has_banner(decoded, PROBE_SIGNATURES):
                continue
            replaced_here += 1
            after = em.end()
            tail_match = re.match(r'\s*,', body[after:])
            if tail_match:
                drop_spans.append((em.start(), after + tail_match.end(), "trail"))
            else:
                before = em.start()
                pre_match = re.search(r',\s*$', body[:before])
                if pre_match:
                    drop_spans.append((pre_match.start(), em.end(), "head"))
                else:
                    # Only element in the list. Replace its content with "".
                    drop_spans.append((em.start(), em.end(), "only"))

        if not replaced_here:
            continue

        # Build new_body by walking drop_spans (sorted by start) and
        # concatenating kept regions. For the single-element case, replace
        # the element content with "".
        if len(drop_spans) == 1 and drop_spans[0][2] == "only":
            new_body = '""'
        else:
            new_body_parts = []
            prev_end = 0
            for ds, de, mode in drop_spans:
                new_body_parts.append(body[prev_end:ds])
                prev_end = de
            new_body_parts.append(body[prev_end:])
            new_body = ''.join(new_body_parts)

        if new_body != body:
            new_text = new_text[:body_start] + new_body + new_text[body_end:]
            fixed += replaced_here

    # The banner passes above leave an empty envelope behind whenever the
    # banner occupied a whole output (case 2, and the single-element list
    # case, both end up with ``"text/html": ""``). Drop those entries — and
    # any inherited from a run of an older version of this tool (#20190).
    new_text, _dropped = _drop_empty_envelopes(new_text)

    if new_text != text:
        with open(nb_path, "w", encoding="utf-8", newline="") as f:
            f.write(new_text)

    return (len(hits), fixed)


def strip_discovery_variant_in_place(nb_path):
    """Remove the outputs carrying the "this cell" discovery bootstrap.

    The bootstrap occupies a WHOLE ``display_data`` output, so the strip
    blanks that output's ``text/html`` and then drops the now-empty envelope
    (``_drop_empty_envelopes``) -- the exact shape the probe strip already
    produces (#20190). Output-only: no source touched, ``execution_count``
    preserved, every other byte of the file left identical.

    An output is REFUSED -- counted, none fixed, notebook left byte-identical
    -- unless it carries the bootstrap ALONE: its mime keys must be exactly
    ``["text/html"]`` *and* its whole body must be one balanced ``<div>``
    block (``_is_single_div_block``). Both halves matter: the key check alone
    would destroy a ``["<div>bootstrap</div>", "<table>real result</table>"]``
    output, and the block check alone would strip a ``text/html`` output that
    also carries a PNG. A refusal is visible in the caller's report (unit
    counted, none fixed).

    Only a ``text/html`` value that decodes to the EXACT string of a target
    output is rewritten, so a source cell quoting the bootstrap literal is
    never touched.

    Returns ``(outputs_found, outputs_fixed)``.
    """
    try:
        with open(nb_path, encoding="utf-8") as f:
            nb = json.load(f)
    except (OSError, json.JSONDecodeError):
        return (0, 0)

    targets = []
    strippable = []
    for ci, cell in enumerate(nb.get("cells", [])):
        if cell.get("cell_type") != "code":
            continue
        for oi, out in enumerate(cell.get("outputs", []) or []):
            data = out.get("data")
            if not isinstance(data, dict):
                continue
            html = data.get("text/html")
            if not has_discovery_variant(html):
                continue
            targets.append((ci, oi))
            if list(data.keys()) == ["text/html"] and _is_single_div_block(html):
                strippable.append((ci, oi))

    if not targets:
        return (0, 0)
    if len(strippable) != len(targets):
        # Either a MIXED output exists (bootstrap + other mime keys), or an
        # output carries content OUTSIDE the bootstrap's root <div> block --
        # in both cases blanking would destroy a real result. The raw-text
        # pass cannot attribute a block to its output, so the refusal is
        # notebook-wide. Not reachable on the inherited corpus (measured:
        # every one of the 177 outputs carries ``["text/html"]`` alone and is
        # a single balanced <div> block) -- it is a guard, not a routine path.
        return (len(targets), 0)

    with open(nb_path, encoding="utf-8") as f:
        text = f.read()

    new_text = text
    fixed = 0
    elem_pat = re.compile(r'"((?:[^"\\]|\\.)*)"')

    # String form FIRST ("text/html" holding one JSON string): blank it.
    # Two disciplines, both taken from the probe path:
    #  - the match must decode to the EXACT string of a target output.
    #    Matching on the bootstrap token alone would also hit a ``source``
    #    cell quoting it, and the "output-only" promise would not be
    #    structurally held;
    #  - targets are consumed in REVERSE order and the search is re-run per
    #    target (``break`` on the first hit), because every edit shrinks the
    #    file: offsets captured before the first rewrite would splice the
    #    JSON at the wrong place from the second output onward.
    str_pat = re.compile(r'"text/html"\s*:\s*"((?:[^"\\]|\\.)*)"')
    str_targets = [nb["cells"][ci]["outputs"][oi]["data"]["text/html"]
                   for ci, oi in strippable
                   if isinstance(nb["cells"][ci]["outputs"][oi]["data"]["text/html"], str)]
    for banner_str in reversed(str_targets):
        for m in str_pat.finditer(new_text):
            try:
                decoded = json.loads('"' + m.group(1) + '"')
            except json.JSONDecodeError:
                continue
            if decoded == banner_str:
                new_text = new_text[:m.start()] + '"text/html": ""' + new_text[m.end():]
                fixed += 1
                break

    # List form: blank the block body (the block becomes an empty list).
    # Blocks are walked in REVERSE file-offset order: each edit shrinks the
    # file, so earlier offsets stay valid.
    for body_start, body_end in reversed(_find_text_html_list_bounds(new_text)):
        body = new_text[body_start:body_end]
        hit = False
        for em in elem_pat.finditer(body):
            try:
                decoded = json.loads('"' + em.group(1) + '"')
            except json.JSONDecodeError:
                continue
            if has_discovery_variant(decoded):
                hit = True
                break
        if not hit:
            continue
        new_text = new_text[:body_start] + new_text[body_end:]
        fixed += 1

    # The blanked outputs are empty ``display_data`` envelopes: drop them.
    new_text, _dropped = _drop_empty_envelopes(new_text)

    if new_text != text:
        with open(nb_path, "w", encoding="utf-8", newline="") as f:
            f.write(new_text)

    return (len(targets), fixed)


def strip_banner_in_place(nb_path, variant="probe"):
    """Strip the banner(s) of the selected variant, in place.

    ``variant`` is one of ``VARIANTS``' keys:

    - ``probe`` (default): the ``probeAddresses`` HTTP bootstrap -- the
      historical behaviour, and the one the repo-wide guard relies on;
    - ``discovery``: the "this cell" discovery bootstrap;
    - ``both``: the two.

    Returns ``(units_found, units_fixed)`` where a unit is a banner-bearing
    list element (probe) or a banner-bearing output (discovery). Les étapes
    et leur ordre viennent de ``variant_steps`` (module pur) ; l'organe, lui,
    ouvre et réécrit le carnet.
    """
    found = 0
    fixed = 0
    for step in variant_steps(variant):
        if step == "discovery":
            etape_found, etape_fixed = strip_discovery_variant_in_place(nb_path)
        else:
            etape_found, etape_fixed = _strip_probe_banner_in_place(nb_path)
        found += etape_found
        fixed += etape_fixed
    return (found, fixed)


def iter_notebooks(nb_root):
    for path in glob.glob(os.path.join(nb_root, "**", "*.ipynb"), recursive=True):
        if "_output" in os.path.basename(path) or "_executed" in os.path.basename(path):
            continue
        yield path


def submodule_dirs(repo_root):
    """Absolute paths of git submodule directories declared in .gitmodules.

    Used by --exclude-submodules so the CI banner-guard scans main-repo
    notebooks only. Submodules are separate repos with their own CI (e.g. the
    Z3.Linq notebook residual is tracked in #6633 against MyIntelligenceAgency/Z3.Linq).
    """
    gitmodules = os.path.join(repo_root, ".gitmodules")
    dirs = []
    if not os.path.isfile(gitmodules):
        return dirs
    with open(gitmodules, "r", encoding="utf-8") as fh:
        for line in fh:
            stripped = line.strip()
            if stripped.startswith("path"):
                _, _, rel = stripped.partition("=")
                rel = rel.strip()
                if rel:
                    dirs.append(os.path.abspath(os.path.join(repo_root, rel)))
    return dirs


def main():
    parser = argparse.ArgumentParser(
        description="Strip the .NET Interactive probeAddresses banner from notebooks"
    )
    group = parser.add_mutually_exclusive_group(required=True)
    group.add_argument("--scan", metavar="PATH",
                       help="dry-run scan a file or dir; list banner outputs")
    group.add_argument("--scan-all", action="store_true",
                       help="dry-run scan repo-wide")
    group.add_argument("--apply", metavar="PATH", nargs="+",
                       help="fix file(s) in place (strip banners); accepts one or "
                            "more paths so the pre-commit hook (which appends every "
                            "staged .ipynb) does not hit argparse on >=2 files")
    group.add_argument("--apply-all", action="store_true",
                       help="fix repo-wide in place")
    parser.add_argument("--check", action="store_true",
                        help="with --scan-all: exit 1 if any banner found")
    parser.add_argument("--variant", choices=sorted(VARIANTS), default="probe",
                        help="which bootstrap to work on: 'probe' (the "
                             "probeAddresses HTTP bootstrap -- the default, and "
                             "the detection set the repo-wide guard relies on), "
                             "'discovery' (the 'this cell' discovery bootstrap, "
                             "a WHOLE output), or 'both'. The sets are "
                             "deliberately disjoint: the guard stays calibrated "
                             "against the committed corpus while the inherited "
                             "discovery residue is being swept (#23530).")
    parser.add_argument("--exclude-submodules", action="store_true",
                        help="skip notebooks inside git submodules (main-repo only; "
                             "used by the CI banner-guard so it stays green while a "
                             "submodule residual is tracked in its own repo)")
    args = parser.parse_args()

    repo_root = os.path.dirname(os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__)))))
    nb_root = os.path.join(repo_root, "MyIA.AI.Notebooks")

    do_apply = args.apply is not None or args.apply_all

    paths = []
    if args.scan_all or args.apply_all:
        paths = list(iter_notebooks(nb_root))
    else:
        # --apply is nargs="+" (a list; a pre-commit hook appends the staged
        # notebooks here). --scan is a single path. Default to the notebook root.
        targets = args.apply if args.apply else ([args.scan] if args.scan else [nb_root])
        for target in targets:
            if os.path.isdir(target):
                paths.extend(iter_notebooks(target))
            elif os.path.isfile(target):
                paths.append(target)
            else:
                parser.error("path not found: %s" % target)
        paths = list(dict.fromkeys(paths))  # de-dup while preserving order

    if args.exclude_submodules:
        subs = submodule_dirs(repo_root)
        if subs:
            before = len(paths)
            paths = [p for p in paths
                     if not any(os.path.abspath(p).startswith(s + os.sep) for s in subs)]
            excluded = before - len(paths)
            if excluded:
                print("(excluded %d notebook(s) inside %d submodule(s))"
                      % (excluded, len(subs)))

    total_files = 0
    total_banners_found = 0
    total_banners_fixed = 0
    total_envelopes_found = 0
    total_envelopes_left = 0
    files_with_defect = 0
    skipped = []
    unit_label = {"probe": "banner line(s)",
                  "discovery": "output(s)",
                  "both": "banner line(s)+output(s)"}[args.variant]
    for p in sorted(paths):
        # Count FIRST so the apply report shows the pre-strip counts (after
        # the strip they drop to 0; we'd otherwise miss the file in the
        # summary). Two defects are counted: the banner itself, and the empty
        # ``display_data`` envelope a previous strip left behind (#20190) —
        # the second one carries no banner, so a banner-only count skips the
        # notebook and the residue becomes permanent. `found` is the
        # DETECTION count (count_defects, full BANNER_SIGNATURES) — what
        # --check flags. The post-strip re-measurement below (count_defects
        # again) decides FIXED / PARTIAL / SKIP; no pre-strip apply-unit
        # count is compared, because detection and apply use different
        # bases (#34317 point 3).
        found = count_defects(p, args.variant)
        envelopes = count_empty_envelopes(p)
        fixed = 0
        if do_apply and (found or envelopes):
            fixed = strip_banner_in_place(p, args.variant)[1]
            envelopes_left = count_empty_envelopes(p)
        else:
            envelopes_left = envelopes
        if not found and not envelopes:
            continue
        total_files += 1
        files_with_defect += 1
        total_banners_found += found
        total_banners_fixed += fixed
        total_envelopes_found += envelopes
        total_envelopes_left += envelopes_left
        rel = os.path.relpath(p, repo_root)
        unit = unit_label
        detail = "%d %s" % (found, unit)
        if envelopes:
            detail += ", %d empty envelope(s)" % envelopes
        if do_apply:
            # FIXED requires a post-strip re-measurement: detection counts
            # (lines, full set) and apply units (probe-only lines + outputs)
            # are different bases, so comparing them flags nothing. A
            # discovery-only notebook under --variant probe keeps
            # count_defects == 1 after the strip and must not report a
            # repair it did not make (#34317 point 3).
            defects_left = count_defects(p, args.variant) if (found or envelopes) else 0
            ok = defects_left == 0 and envelopes_left == 0
            tag = "FIXED" if ok else ("PARTIAL" if (fixed or envelopes_left < envelopes) else "SKIP")
            print("[%s] %s  (%s%s)" % (tag, rel, detail, ", %d banner fixed" % fixed))
            if defects_left:
                print("    [hint] %d defect(s) remain: "
                      "python scripts/notebook_tools/strip_probe_banner.py "
                      "--variant both --apply %s" % (defects_left, rel))
            if not ok:
                skipped.append(rel)
        else:
            print("[DEFECT] %s  (%s)" % (rel, detail))

    mode = "apply" if do_apply else "scan"
    label = {"probe": "probeAddresses banner line(s)",
             "discovery": "discovery bootstrap output(s)",
             "both": "banner line(s) + discovery output(s)"}[args.variant]
    print("\n%s summary [variant=%s]: %d notebook(s) carrying %d %s "
          "and %d empty display_data envelope(s)"
          % (mode, args.variant, files_with_defect, total_banners_found, label,
             total_envelopes_found))
    if do_apply:
        print("  banner units fixed: %d   empty envelopes left: %d   skipped: %d file(s)"
              % (total_banners_fixed, total_envelopes_left, len(skipped)))
        for rel in skipped:
            print("    [unfixed] %s" % rel)

    if args.check and (total_banners_found > 0 or total_envelopes_left > 0):
        sys.exit(1)


if __name__ == "__main__":
    main()
