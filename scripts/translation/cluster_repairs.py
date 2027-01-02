"""Réparations sans appel : ce qu'une traduction a de travers et qu'une seule réponse peut corriger (#35372)."""
from __future__ import annotations

import ast
import re
import tokenize

import check_code_translation as cct
from cluster_code import frozen, joined, shown_ids, structure_change
from cluster_tokens import code_tokens

_GUILLEMETS = re.compile(r"(`[^`\n]+`)|«\s*([^«»]*?)\s*»")


def restore_names(before: str, after: str) -> str:
    """``after`` avec les variables et les fonctions du code français, quand elles seules ont changé de nom."""
    try:
        if not structure_change(joined(before), joined(after)):
            return after
        left, right = ([t for t in code_tokens(s) if t[0] == tokenize.NAME] for s in (before, after))
    except (tokenize.TokenError, SyntaxError):
        return after  # code invalide : `code_problems` le signale
    restored = after
    for (_, name, _, _), (_, _, a, b) in reversed(list(zip(left, right))):
        restored = restored[:a] + name + restored[b:]
    try:
        return after if structure_change(joined(before), joined(restored)) else restored
    except SyntaxError:
        return after


def english_quotes(text: str) -> str:
    """« mot » devient “mot”, sauf entre accents graves."""
    return _GUILLEMETS.sub(lambda m: m[1] or f"“{m[2]}”", text)


def plain_texts(source: str, tree: ast.AST) -> list[ast.Constant]:
    """Textes écrits d'un seul tenant, avec leurs guillemets : un morceau de f-string n'en a pas."""
    return [c for c in cct._string_constants(tree) if re.fullmatch(r"'[^'\\\n]*'|\"[^\"\\\n]*\"", ast.get_source_segment(source, c) or "")]


def harmonize(codes: list[tuple[str, dict]], computed: set[str] = frozenset(), free: set[str] = frozenset(),
              settled: dict[tuple[str, bool], str] | None = None) -> None:
    """Un texte français, une traduction dans tout le carnet : la première fait foi.

    Une clé, une requête et un texte sur lequel le code calcule reprennent leur
    français. ``codes`` associe chaque code français à sa réponse, dont ``source``
    et ``expected_output`` sont corrigés sur place. ``settled`` porte les choix
    d'une traduction antérieure : ils passent avant la première réponse.
    """
    settled = settled or {}
    chosen: dict[tuple[str, bool], str] = dict(settled)
    held = []
    for before, row in codes:
        try:
            left, right = ast.parse(before), ast.parse(row["source"])
        except SyntaxError:
            continue
        if structure_change(left, right):
            continue
        shown, plain = shown_ids(left, free), {id(c) for c in plain_texts(row["source"], right)}
        pairs = [(b, (a.value, id(a) in shown)) for a, b in zip(*map(cct._string_constants, (left, right))) if id(b) in plain]
        for a, b in zip(*map(cct._string_constants, (left, right))):
            key = (a.value, id(a) in shown)
            if a.value in computed or key not in settled and frozen(a, shown):
                chosen[key] = a.value
            elif id(b) in plain and a.value != b.value:
                chosen.setdefault(key, b.value)
        held.append((row, pairs))
    for row, pairs in held:
        lines = row["source"].encode("utf-8").splitlines(keepends=True)
        for b, key in sorted(pairs, key=lambda p: (p[0].lineno, p[0].col_offset), reverse=True):
            to = chosen.get(key, b.value)
            if to == b.value:
                continue
            line = lines[b.lineno - 1]  # les positions d'`ast` comptent des octets
            mark = line[b.col_offset:b.col_offset + 1].decode()
            text = mark + to + mark if mark not in to and not re.search(r"[\\\n]", to) else repr(to)
            lines[b.lineno - 1] = line[:b.col_offset] + text.encode("utf-8") + line[b.end_col_offset:]
            if re.search(r"[^\W\d_]{3}", b.value) and row.get("expected_output"):
                row["expected_output"] = re.sub(rf"(?<!\w){re.escape(b.value)}(?!\w)", lambda _: to, row["expected_output"])
        row["source"] = b"".join(lines).decode("utf-8")
