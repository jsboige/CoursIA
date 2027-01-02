"""Consignes et formats de réponse du moteur par grappes (#35372) : le vocabulaire, la grappe, la relecture."""
from __future__ import annotations

SYSTEM = (
    "You translate French teaching notebooks. You receive a CLUSTER: consecutive cells where the "
    "prose comments on the code and on the printed output. Code, expected output and readings must "
    "stay consistent with each other after translation.")

RULES = """Translate this cluster from French into {lang}.
- Return every cell, same ids, same order.
- MARKDOWN: translate all prose, headings and table text. Keep link targets, math and numbers unchanged. Keep the same number of `inline code` spans, in the same order. When a span quotes a printed label or a data value that you translated, use the translated form; otherwise keep it byte-identical.
- Navigation lines are prose too: translate the label of each link, never its target. Use {lang} punctuation and quotation marks, not « ». When the French text explains a {lang} term with its French name, drop the French name. For English, use American spelling, sentence case in headings and labels, and no space before a colon unless it aligns a column.
- CODE: translate every comment, docstring and human-readable string: printed text (units and plurals included), table headers, figure titles, legends and labels, and French data values that are phrases, such as course names. Never touch logic, identifiers, dictionary keys, column names, file names, URLs, query strings, language tags or numbers. Keep the spacing that aligns printed columns.
- EXPECTED OUTPUT: for each code cell, return exactly what your translated code will print. Same numbers, same lines.
- Values read from a data file are not in the code: they print unchanged, so keep them unchanged in the expected output and wherever a reading quotes them.
- Proper names and work titles stay as they are, and so do notebook names such as `Search-02`, in titles and link labels too.
- GLOSSARY: always reuse the given pairs. Return the new French -> {lang} pairs for labels, data values and recurring terms."""

SEED = """Here are the headings, labels and printed texts of a French teaching notebook. Return the French -> {lang} glossary that every part of the notebook must share: recurring terms, heading patterns (for example the numbered series of examples or exercises), table headers, labels. One translation per term, the same word for its singular and plural; when two translations compete, choose one. Use the dictionary form and sentence case. Leave out a word whose translation depends on its context. Leave out proper names, work titles, code identifiers and words that do not change. For English, use American spelling."""

REVIEW = """These short texts come from the {lang} translation of a French teaching notebook. Return only those that still contain French and should have been translated, each with its {lang} translation, spacing and placeholders kept. Leave out proper names, work titles, file names, code, technical terms used as they are in {lang}, and words that are also correct {lang}."""

TOOL = {
    "name": "submit_cluster",
    "description": "Return the translated cluster.",
    "input_schema": {
        "type": "object",
        "properties": {
            "cells": {"type": "array", "items": {
                "type": "object",
                "properties": {"id": {"type": "string"}, "source": {"type": "string"},
                               "expected_output": {"type": "string"}},
                "required": ["id", "source"]}},
            "glossary": {"type": "array", "items": {
                "type": "object",
                "properties": {"fr": {"type": "string"}, "to": {"type": "string"}},
                "required": ["fr", "to"]}},
        },
        "required": ["cells", "glossary"],
    },
}

PAIRS_TOOL = {
    "name": "submit_pairs",
    "description": "Return French -> target pairs.",
    "input_schema": {"type": "object", "required": ["pairs"], "properties": {"pairs": TOOL["input_schema"]["properties"]["glossary"]}},
}
