#!/usr/bin/env python
# -*- coding: utf-8 -*-


# Copy of `argumentation_analysis/utils/taxonomy_local_overrides.py` from
# the 2025-Epita-Intelligence-Symbolique project
# (https://github.com/jsboigeEpita/2025-Epita-Intelligence-Symbolique),
# Copyright (c) 2025 jsboigeEpita, MIT License.
# Source commit: 9a7cb6b2d (2026-12-22, #16457 lot 5; supersedes ecfd9b9c (2026-09-29)).
# Upstream git blob: e56831d9e45e6845545ba1d534daf081ab304a79.
# Import rationale: the literal `argumentation_analysis.*` imports resolve
# through `_epita_vendor_shim.py` -- see NOTICE-EPITA in this directory.
#
# NOT-VERBATIM, one declared adaptation (#26793): one docstring line names
# the taxonomy integrity guard by the path it has in the upstream tree
# (tests/unit/scripts/...), which this repository does not have; here the
# guard lives in scripts/fallacy_detection/tests/. No code line changes.
# The adaptation is declared in
# scripts/tests/test_argumentation_funnel_revendor.py. Everything else is the
# upstream source (LF line ends).
"""Code-level overrides applied to the vendored Argumentum taxonomy at load.

The vendored CSV (``argumentum_fallacies_taxonomy.csv``) is a byte-faithful
mirror of upstream ArgumentumGames/Argumentum at the commit
``argumentum_taxonomy_provenance.json`` pins — the integrity guard
(scripts/fallacy_detection/tests/test_argumentum_taxonomy_integrity.py) holds that
mirror, and re-pulls must keep diffing cleanly against upstream. Local
fixes therefore NEVER edit the CSV: they live here, addressed by PK,
reviewable and revertible the day upstream fixes the same rows.

#2036 tranche 1 — purge of the two raw editorial notes in ``nom_vulgarisé``
(PK 41 and PK 992): **retired on 2026-11-30 (#3764)**. Upstream fixed both
rows — PK 41 is empty, PK 992 carries the plain name « Versatilité » — so
the purge had become a no-op on one row and a contradiction on the other
(it would have erased a real name). The table is empty and stays: it is
where a future note goes, and a test reddens on an entry that no longer
changes a row.

#2036 item 2 — attested display aliases for broken-register ``text_fr``
names. Arbitration: display-only aliases are allowed ONLY where the French
term is *attested* (published title, reference glossary, established
proverb) — never forged. Every alias left has its attestation in
``RENDER_ALIAS_SOURCES`` and is machine-checked (a sourced-table/test pair
reddens on an unsourced alias, and on one that no longer renames anything).

Three of the four original aliases were retired on 2026-11-30 (#3764),
because upstream renamed the rows itself: PK 320 and PK 328 now carry the
very terms the aliases held (« Pensez aux enfants », « Sagesse du dégoût »)
— no-ops; PK 1311 carries « Grand mensonge », another attested rendering
of « big lie », where our alias said « Gros mensonge » — kept, it would
have shown the reader a name the taxonomy no longer has. One alias remains,
PK 449.

The alias is display-ONLY. It must never ride the loaded data: the lexical
matcher reads ``nom_vulgarisé`` (substring) and ``text_fr`` (words > 4
chars) from the same loaded rows, so an alias in those fields would change
what matches. It applies at name-resolution-for-reader sites only —
detector state writes, benchmark name preference, navigator prompt renders
— via :func:`render_alias`.

Nodes left without an alias because no attested French term was found
(searched 2026-09-05): PK 41 « Je le sais quand je le vois », PK 980 « La
science s'est déjà trompée », PK 992 « Vouloir le beurre et l'argent du
beurre » (attested idiom, no alternative technical term), PK 1009 « Où est
le mal ? ». The 7 borderlines are deliberately untouched (established
idioms).

#3394 follow-up (R1142, reworked R1143) — register repairs for ``desc_fr``.
Two upstream cells lost their leading « V » (``ous adhérez …``, ``ous
justifiez …``): a truncation, repaired here by PK. Re-checked on
2026-11-30 against the #3764 re-pull: both cells are still truncated
upstream, so both repairs stay. The register itself is NOT rewritten
upstream: the R1142 head re-personed three impersonal cells (PK 501, 589,
1057) and the coordinator's re-review sent it back — an impersonal
definition is correct in another register, and the addressee the taxonomy
speaks to is stated by the ONE producer the writer reads
(``taxonomy_definition_note``, #3394), not by editing upstream content.
"""

from __future__ import annotations

from typing import Dict, Iterable, Union

# PK -> {field: replacement}. Keys are ints; loaders normalise to str for
# DictReader rows.
#
# Empty since #3764: upstream fixed both rows this table used to hold.
EDITORIAL_NOTE_PURGES: Dict[int, Dict[str, str]] = {}

# PK -> attested display alias (#2036 item 2). Every entry MUST have a
# citation in RENDER_ALIAS_SOURCES — an alias without a source is a forged
# name and fails the guard test.
RENDER_ALIASES: Dict[int, str] = {
    449: "Mieux vaut peu que rien",
}

RENDER_ALIAS_SOURCES: Dict[int, str] = {
    449: "proverbe français attesté — linternaute.fr/proverbe/2008, dicocitations.com",
}

# PK -> truncation-repaired ``desc_fr`` (#3394 R1142, reworked R1143). Each
# value restores the leading « V » upstream had cut off — nothing else in the
# sentence moves. The guard test pins that the upstream cell IS truncated (a
# dead override reddens) and that the fix is not.
REGISTER_FIXES: Dict[int, str] = {
    1253: (
        "Vous adhérez à une approche qui attribue tout comportement humain à "
        "l’environnement et aux stimuli externes, négligeant les facteurs "
        "internes comme les pensées et les émotions."
    ),
    1265: (
        "Vous justifiez ou participez à l’utilisation de la violence et de "
        "l’intimidation, surtout contre les civils, pour des fins politiques "
        "ou idéologiques."
    ),
}


def render_alias(pk, default_name: str) -> str:
    """Return the attested display alias for a node, else the default name.

    Display-only: callers pass the name they resolved for a reader (state
    write, name preference, prompt render); the matching fields in the
    loaded taxonomy are never rewritten. A malformed PK is a passthrough —
    this helper must never be the reason a render crashes.
    """
    try:
        key = int(pk)
    except (TypeError, ValueError):
        return default_name
    return RENDER_ALIASES.get(key, default_name)


def purge_row(row: Dict[str, str]) -> Dict[str, str]:
    """Apply the local overrides to one DictReader row, in place.

    Both override families ride this entry point: the editorial-note purges,
    then the ``desc_fr`` register fixes — a row leaving here carries the
    register every other loaded row already speaks.
    """
    pk = str(row.get("PK", ""))
    overrides = EDITORIAL_NOTE_PURGES.get(int(pk)) if pk.isdigit() else None
    if overrides:
        for field, replacement in overrides.items():
            row[field] = replacement
    if pk.isdigit() and int(pk) in REGISTER_FIXES:
        row["desc_fr"] = REGISTER_FIXES[int(pk)]
    return row


def purge_rows(rows: Iterable[Dict[str, str]]) -> list:
    """Apply the editorial-note purges to DictReader rows, in place."""
    return [purge_row(row) for row in rows]


def purge_dataframe(df) -> None:
    """Apply the editorial-note purges to a pandas DataFrame in place.

    Addresses rows by the ``PK`` column (string-normalised comparison) and
    only rewrites columns the override table names, so a schema change
    upstream fails loudly at the missing-column access rather than purging
    the wrong cell.
    """
    if "PK" not in df.columns:
        return
    pk_column = df["PK"].astype(str)
    for pk, overrides in EDITORIAL_NOTE_PURGES.items():
        mask = pk_column == str(pk)
        if not mask.any():
            continue
        for field, replacement in overrides.items():
            df.loc[mask, field] = replacement
    for pk, fixed_desc in REGISTER_FIXES.items():
        mask = pk_column == str(pk)
        if mask.any():
            df.loc[mask, "desc_fr"] = fixed_desc
