#!/usr/bin/env python3
"""Traduit un carnet par grappes : texte, code, sorties et lectures ensemble (#35372).

Le moteur par cellule (`translate_csv.py`) envoie chaque cellule seule. Une
lecture y perd la sortie qu'elle commente : « Réalisateur » devient « Director »
dans le texte et reste « Realisateur » dans le tableau imprimé. Ici, l'unité de
travail est la **grappe** : une introduction, son code, la sortie attendue et la
lecture qui suit partent dans le même appel et reviennent dans le même JSON,
selon le principe du DatasetUpdater d'Argumentum (enregistrements liés, voisins
déjà traduits gardés en contexte, plusieurs champs mis à jour ensemble).

Un premier appel fixe le vocabulaire du carnet (titres, libellés, textes
imprimés), que toutes les grappes reçoivent. Le modèle rend, pour chaque cellule
de code, le code traduit **et** la sortie qu'il en attend. Le carnet est ensuite
exécuté, et l'exécution arbitre :

  1. le code ne change que par ses commentaires et ses textes ;
  2. un même texte français reçoit partout la même traduction ;
  3. la sortie réelle est la sortie attendue, avec les nombres du carnet français ;
  4. ce qu'une lecture cite entre accents graves se retrouve dans le code ou les
     sorties du carnet traduit ;
  5. aucune cellule ne manque et aucun texte français ne reste : les titres,
     libellés, chaînes et commentaires traduits sont relus par un appel séparé,
     qui ne connaît pas la réponse précédente.

Un seul écart et le carnet n'est pas rendu (code de sortie 1). Les sorties
écrites viennent toujours de l'exécution, jamais du modèle. Périmètre : carnets
Python sans commande magique (sinon, code de sortie 3).

Usage ::

    ANTHROPIC_API_KEY=... python scripts/translation/translate_clusters.py \\
        --notebook X.ipynb --lang en --out dossier/X.ipynb --max-cost-usd 1
"""
from __future__ import annotations

import argparse
import ast
import copy
import io
import json
import os
import re
import sys
import tokenize
import unicodedata
from collections import Counter

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

import anthropic_provider as ap  # noqa: E402
import check_code_translation as cct  # noqa: E402
from translate_prompts import LANG_NAMES  # noqa: E402

CLUSTER_CHARS = 12_000
OUTPUT_CHARS = 4_000
MAX_TOKENS = 16_000
REFUSALS = 2

_NUMBER = re.compile(r"(?<![\w.])\d+(?:[.,]\d+)?")
_SPAN = re.compile(r"(?<!`)`([^`\n]+)`(?!`)")
_LINK = re.compile(r"\]\(([^)\s]+)\)")
_DATA_FILE = re.compile(r"\.(?:csv|tsv|json|jsonl|txt|ttl|nt|rdf|owl|xml|ya?ml)$", re.I)
_QUERY = re.compile(r"\b(?:SELECT|PREFIX|CONSTRUCT|ASK)\b")
_FRENCH = re.compile(r"\b(?:les|des|une|est|dans|pour|avec|sont|du|aux|cette|qui|sur|par|ne|pas)\b", re.I)


# ---------------------------------------------------------------- lecture
def text_of(cell: dict) -> str:
    """Source d'une cellule, en une seule chaîne."""
    src = cell.get("source", "")
    return src if isinstance(src, str) else "".join(src)


def bare(text: str) -> str:
    """Texte sans accents ni casse : « Données » et « donnees » sont le même mot."""
    return "".join(c for c in unicodedata.normalize("NFKD", text) if not unicodedata.combining(c)).casefold()


def not_python(cells: list[dict]) -> list[str]:
    """Cellules de code que `ast` ne lit pas : commandes magiques, autre langage."""
    found = []
    for cell in cells:
        try:
            ast.parse(text_of(cell) if cell["cell_type"] == "code" else "")
        except SyntaxError:
            found.append(cell["id"])
    return found


def output_of(cell: dict) -> str:
    """Texte des sorties d'une cellule : flux et `text/plain`, images exclues."""
    parts = []
    for out in cell.get("outputs", []):
        data = out.get("data", {})
        if any(k.startswith("image/") for k in data):
            continue
        txt = out.get("text") or data.get("text/plain") or ""
        parts.append(txt if isinstance(txt, str) else "".join(txt))
    return "\n".join(p.rstrip("\n") for p in parts if p.strip())


def build_clusters(cells: list[dict], limit: int = CLUSTER_CHARS) -> list[list[int]]:
    """Indices des cellules, groupés sans jamais séparer un code de sa lecture.

    Une unité va jusqu'à la première cellule de texte qui suit du code ; les
    unités voisines sont réunies tant que la grappe reste sous ``limit``.
    """
    units, current, seen_code = [], [], False
    for i, cell in enumerate(cells):
        current.append(i)
        if cell["cell_type"] == "code":
            seen_code = True
        elif seen_code:
            units.append(current)
            current, seen_code = [], False
    if current:
        units.append(current)
    clusters, size = [], 0
    for unit in units:
        weight = sum(len(text_of(cells[i])) + len(output_of(cells[i])[:OUTPUT_CHARS]) for i in unit)
        if clusters and size + weight <= limit:
            clusters[-1].extend(unit)
            size += weight
        else:
            clusters.append(list(unit))
            size = weight
    return clusters


# ---------------------------------------------------------------- appel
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
- Proper names and work titles stay as they are.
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


def cluster_payload(cells: list[dict], idx: list[int], glossary: dict[str, str]) -> dict:
    """JSON envoyé au modèle pour une grappe."""
    rows = []
    for i in idx:
        row = {"id": cells[i]["id"], "type": cells[i]["cell_type"], "source": text_of(cells[i])}
        if cells[i]["cell_type"] == "code" and output_of(cells[i]):
            row["expected_output"] = output_of(cells[i])[:OUTPUT_CHARS]
        rows.append(row)
    return {"glossary": glossary, "cells": rows}


class Model:
    """Les trois questions posées au modèle, sous un seul compteur de dépense."""

    def __init__(self, lang: str, model: str, key: str, max_cost_usd: float, spend_file: str) -> None:
        self.lang, self.model, self.key = LANG_NAMES[lang], model, key
        self.cap, self.spend_file, self.spend = max_cost_usd, spend_file, ap.load_spend(spend_file)
        self.prices = ap.resolve_prices(model, None, None)

    def _ask(self, rules: str, data, tool: dict) -> dict:
        """Un appel, réponse forcée au format de ``tool`` ; vide si elle est incomplète."""
        if ap.cap_reached(self.spend, self.cap):
            raise SystemExit(f"plafond atteint : {self.spend['cost_usd']:.4f} USD")
        resp = json.loads(ap._request(ap.ANTHROPIC_BASE_URL + "/v1/messages", {
            "model": self.model, "max_tokens": MAX_TOKENS, "system": SYSTEM,
            "tools": [tool], "tool_choice": {"type": "tool", "name": tool["name"]},
            "messages": [{"role": "user", "content": rules.format(lang=self.lang) + "\n\n"
                          + json.dumps(data, ensure_ascii=False)}]}, self.key, 600))
        price_in, price_out, d_in, d_out = self.prices
        ap.record_usage(self.spend, ap._usage_of(resp), price_in, price_out,
                        model=self.model, default_in=d_in, default_out=d_out)
        ap.save_spend(self.spend_file, self.spend)
        blocks = [b["input"] for b in resp.get("content", []) if b.get("type") == "tool_use"]
        return blocks[0] if blocks and resp.get("stop_reason") == "tool_use" else {}

    def _pairs(self, rules: str, texts: list[str]) -> dict[str, str]:
        rows = self._ask(rules, texts, PAIRS_TOOL).get("pairs", []) if texts else []
        return {p["fr"]: p["to"] for p in rows if p.get("fr") and p.get("to") and bare(p["fr"]) != bare(p["to"])}

    def seed(self, texts: list[str]) -> dict[str, str]:
        """Vocabulaire commun du carnet."""
        return self._pairs(SEED, texts)

    def review(self, texts: list[str]) -> dict[str, str]:
        """Parmi des textes traduits, ceux qui sont encore en français."""
        return {fr: to for fr, to in self._pairs(REVIEW, texts).items() if fr in texts}

    def cluster(self, payload: dict, previous: list[dict], problems: list[str], solved: list[str]) -> dict:
        """Traduction d'une grappe, ou sa correction quand ``problems`` n'est pas vide."""
        data = {"cluster": payload}
        if problems:
            data.update(your_previous_answer=previous, problems_to_fix=problems, solved_before=solved,
                        request="Checks and a real execution found these problems. Fix all of them, change "
                                "nothing else, do not bring back the ones solved before, and return the "
                                "cells concerned in full.")
        return self._ask(RULES, data, TOOL)


# ---------------------------------------------------------------- contrôles
def numbers(text: str) -> list[str]:
    """Nombres d'un texte, virgule décimale ramenée au point."""
    return [n.replace(",", ".") for n in _NUMBER.findall(text)]


PLOT_CALLS = frozenset({"title", "suptitle", "set_title", "xlabel", "ylabel", "set_xlabel", "set_ylabel",
                        "set_zlabel", "text", "annotate", "legend", "figtext"})
PLOT_KEYWORDS = frozenset({"label", "title", "xlabel", "ylabel"})


def displayed(node: ast.AST) -> list[ast.Constant]:
    """Chaînes qu'une expression peut rendre : elle-même, ou chaque branche de ``'OUI' if ok else 'NON'``."""
    if isinstance(node, ast.IfExp):
        return displayed(node.body) + displayed(node.orelse)
    return [node] if isinstance(node, ast.Constant) and isinstance(node.value, str) else []


def shown_ids(tree: ast.AST) -> set[int]:
    """Chaînes affichées : impressions, textes de figures, trous ``f"{'Note':<5}"`` et ``f"{'OUI' if ok else 'NON'}"``."""
    shown = cct._displayable_string_ids(tree)
    for node in ast.walk(tree):
        if not isinstance(node, ast.Call):
            continue
        plotted = [k.value for k in node.keywords if k.arg in PLOT_KEYWORDS]
        if cct._call_name(node) in PLOT_CALLS:
            plotted += node.args
        shown |= {id(c) for arg in plotted for c in ast.walk(arg)
                  if isinstance(c, ast.Constant) and isinstance(c.value, str)}
        if cct._call_name(node) in cct.DISPLAY_FUNCTIONS:
            for arg in node.args:
                holes = [v.value for v in arg.values if isinstance(v, ast.FormattedValue)] \
                    if isinstance(arg, ast.JoinedStr) else [arg]
                shown |= {id(c) for hole in holes for c in displayed(hole)}
    return shown


def columns(tree: ast.AST) -> list[tuple[str, int]]:
    """En-têtes imprimés à largeur fixe, ``f"{'Note':<5}"``, avec leur largeur."""
    found = []
    for node in ast.walk(tree):
        if isinstance(node, ast.FormattedValue) and isinstance(node.value, ast.Constant) and node.format_spec:
            width = re.match(r".?[<>^]?(\d+)", ast.unparse(node.format_spec).strip("f'\""))
            if width and isinstance(node.value.value, str):
                found.append((node.value.value, int(width.group(1))))
    return found


def code_problems(before: str, after: str, pairs: dict[str, str]) -> list[str]:
    """Écarts de code. ``pairs`` retient la première traduction de chaque texte."""
    try:
        left, right = ast.parse(before), ast.parse(after)
    except SyntaxError as exc:
        return [f"the code does not parse: {exc}"]
    if cct._normalized_dump(before) != cct._normalized_dump(after):
        return ["the code structure changed: only comments and strings may differ"]
    out, shown = [], shown_ids(left)
    if len(comment_rows(before)) != len(comment_rows(after)):
        out.append(f"comments: {len(comment_rows(before))} expected, {len(comment_rows(after))} received "
                   "(comment lines that follow each other count as one)")
    out += [f"the label {b!r} is wider than its column ({width} characters): shorten it"
            for (a, _), (b, width) in zip(columns(left), columns(right)) if len(b) > width >= len(a)]
    for a, b in zip(cct._string_constants(left), cct._string_constants(right)):
        first = pairs.setdefault(a.value, b.value)
        if first != b.value:
            out.append(f"one text, several translations: write {first!r}, not {b.value!r}")
        if a.value == b.value:
            continue
        if numbers(a.value) != numbers(b.value):
            out.append(f"numbers changed in a string: {a.value!r} -> {b.value!r}")
        elif frozen(a, shown):
            out.append(f"a query, an address, a key or a single-word value must stay unchanged: {a.value[:60]!r}")
    return out


def markdown_problems(before: str, after: str) -> list[str]:
    """Écarts de structure d'une cellule de texte."""
    out = []
    if _LINK.findall(before) != _LINK.findall(after):
        out.append("link targets changed")
    if len(_SPAN.findall(before)) != len(_SPAN.findall(after)):
        out.append(f"inline code spans: {len(_SPAN.findall(before))} expected, {len(_SPAN.findall(after))} received")
    if Counter(numbers(before)) != Counter(numbers(after)):
        diff = (Counter(numbers(before)) - Counter(numbers(after))) + (Counter(numbers(after)) - Counter(numbers(before)))
        out.append(f"numbers changed: {sorted(diff)[:8]}")
    for name, rx in (("headings", r"(?m)^#{1,6} "), ("table rows", r"(?m)^\|"), ("list items", r"(?m)^\s*(?:[-*]|\d+\.) ")):
        if len(re.findall(rx, before)) != len(re.findall(rx, after)):
            out.append(f"{name}: count changed")
    return out


def frozen(node: ast.Constant, shown: set[int]) -> bool:
    """Vrai si une chaîne doit rester telle quelle : requête, adresse, clé ou mot isolé non affiché."""
    return bool(_QUERY.search(node.value) or "://" in node.value
                or (id(node) not in shown and not re.search(r"\s", node.value.strip())))


def comments_of(src: str) -> list[str]:
    """Commentaires d'un code Python, sans leur dièse."""
    try:
        return [t.string.lstrip("# ") for t in tokenize.generate_tokens(io.StringIO(src).readline)
                if t.type == tokenize.COMMENT]
    except (tokenize.TokenError, SyntaxError):
        return []  # code invalide : `code_problems` le signale


def comment_rows(src: str) -> list[int]:
    """Lignes où commence un commentaire ; des lignes de commentaire qui se suivent n'en font qu'un.

    Un paragraphe de quatre lignes peut en prendre trois une fois traduit.
    """
    try:
        found = [(t.start[0], not t.line[:t.start[1]].strip())
                 for t in tokenize.generate_tokens(io.StringIO(src).readline) if t.type == tokenize.COMMENT]
    except (tokenize.TokenError, SyntaxError):
        return []
    alone = {row for row, whole in found if whole}
    return [row for row, whole in found if not (whole and row - 1 in alone)]


def texts_of(cell: dict) -> list[str]:
    """Textes courts d'une cellule qu'un lecteur voit : chaînes et commentaires, titres, libellés, en-têtes."""
    src = text_of(cell)
    if cell["cell_type"] == "code":
        tree = ast.parse(src)
        shown = shown_ids(tree)
        found = [c.value for c in cct._string_constants(tree) if not frozen(c, shown)] + comments_of(src)
    else:
        found = re.findall(r"(?m)^#{1,6} +(.+)$", src) + re.findall(r"(?<!!)\[([^\]]+)\]\(", src)
        found += [c.strip() for row in re.findall(r"(?m)^\|(.+)\|\s*$", src) for c in row.split("|")]
    return [t for t in found if re.search(r"[^\W\d_]{3}", _SPAN.sub("", t))]


def titles(kind: str, src: str) -> str:
    """Titres d'une cellule de texte, ou commentaires d'une cellule de code."""
    return "\n".join(comments_of(src) if kind == "code" else re.findall(r"(?m)^#{1,6} .*$", src))


def terms(headings: str, glossary: dict[str, str]) -> dict[str, str]:
    """Expressions du glossaire présentes dans des titres français, une fois chacune."""
    return dict({fr.lower(): (fr, to) for fr, to in glossary.items()
                 if " " in fr.strip() and fr.lower() in headings.lower()}.values())


def uses(term: str, text: str) -> bool:
    """Vrai si chaque mot de ``term`` est dans ``text``, à l'accord près : « tie » reconnaît « ties » et « tied »."""
    there = words(text.lower())
    return all(any(w.startswith(t[:max(3, len(t) - 2)]) for w in there) for t in words(term.lower()))


def french_left(text: str) -> list[str]:
    """Lignes où il reste au moins deux mots-outils français, hors code et liens."""
    bare = [_LINK.sub("]", _SPAN.sub("", line)) for line in text.splitlines()]
    return [b.strip()[:90] for b in bare if len({m.lower() for m in _FRENCH.findall(b)}) >= 2]


def static_problems(cells: list[dict], answer: dict[str, dict], glossary: dict[str, str]) -> dict[str, list[str]]:
    """Contrôles sans exécution, par identifiant de cellule."""
    found: dict[str, list[str]] = {}
    pairs: dict[str, str] = {}
    for cell in cells:
        cid, src = cell["id"], text_of(cell)
        got = answer.get(cid)
        if got is None or (src.strip() and not got["source"].strip()):
            found[cid] = ["missing cell"]
            continue
        check = (lambda a, b: code_problems(a, b, pairs)) if cell["cell_type"] == "code" else markdown_problems
        issues = check(src, got["source"]) + [f"French left: {x!r}" for x in french_left(got["source"])]
        if "«" in _SPAN.sub("", got["source"]):
            issues.append("French quotation marks « » left")
        heads = [titles(cell["cell_type"], t) for t in (src, got["source"])]
        issues += [f"title or comment: the shared term for {fr!r} is {to!r}"
                   for fr, to in terms(heads[0], glossary).items() if not uses(to, heads[1])]
        if issues:
            found[cid] = issues
    return found


def execution_problems(french: list[dict], translated: list[dict], answer: dict[str, dict]) -> dict[str, list[str]]:
    """Compare les deux carnets exécutés, puis les lectures aux sorties réelles."""
    found: dict[str, list[str]] = {}
    seen_fr = seen_to = ""
    printed: dict[str, str] = {}  # ligne imprimée en français -> même ligne du carnet traduit
    for a, b in zip(french, translated):
        issues = []
        if a["cell_type"] == "code":
            errors = [o for o in b.get("outputs", []) if o.get("output_type") == "error"]
            real_fr, real = output_of(a), output_of(b)
            if errors:
                issues.append(f"execution error: {errors[0].get('ename')}: {errors[0].get('evalue')}")
            if numbers(real_fr) != numbers(real):
                issues.append("the printed numbers differ from the French notebook")
            want = Counter(answer[a["id"]].get("expected_output", "").split())
            have = Counter(real[:OUTPUT_CHARS].split()) if len(real_fr) > OUTPUT_CHARS else Counter(real.split())
            if not want and have:
                issues.append("expected_output is missing: return it with this cell. "
                              f"The translated code printed:\n{real[:OUTPUT_CHARS]}")
            elif want != have and len(real_fr) <= OUTPUT_CHARS:
                issues.append("expected output and real output differ: "
                              f"announced only {sorted((want - have))[:8]}, printed only {sorted((have - want))[:8]}")
            issues += [f"French printed: {x!r}" for x in french_left(real)]
            seen_fr += text_of(a) + "\n" + real_fr + "\n"
            seen_to += text_of(b) + "\n" + real + "\n"
            if len(real_fr.splitlines()) == len(real.splitlines()):
                printed.update(zip(map(str.strip, real_fr.splitlines()), map(str.strip, real.splitlines())))
        else:
            for x, y in zip(_SPAN.findall(text_of(a)), _SPAN.findall(text_of(b))):
                if x in seen_fr and y not in seen_to:
                    now = next((t for f, t in printed.items() if x in f), "")
                    issues.append(f"the reading quotes `{y}` (French `{x}`), absent from the translated code and outputs"
                                  + (f"; that line now prints `{now}`: quote it exactly" if now else ""))
        if issues:
            found[a["id"]] = issues
    return found


def words(text: str) -> set[str]:
    """Mots d'un texte, casse gardée."""
    return set(re.findall(r"\w+(?:-\w+)*", text))


def data_words(cells: list[dict], cwd: str) -> set[str]:
    """Mots des fichiers de données que le code du carnet nomme et qui existent dans ``cwd``."""
    found: set[str] = set()
    for cell in cells:
        if cell["cell_type"] != "code":
            continue
        for node in cct._string_constants(ast.parse(text_of(cell))):
            path = os.path.join(cwd, node.value) if _DATA_FILE.search(node.value) else ""
            if path and os.path.isfile(path):
                with open(path, encoding="utf-8", errors="replace") as f:
                    found |= words(f.read())
    return found


def glossary_problems(french: list[dict], translated: list[dict], glossary: dict[str, str],
                      data: set[str] = frozenset()) -> dict[str, list[str]]:
    """La sortie réelle corrige le glossaire.

    Une valeur venue des données s'imprime en français même dans le carnet
    traduit : elle est dans un fichier lu, ou aucun texte du code ne la porte.
    Si le glossaire la traduisait, l'entrée est ramenée à la valeur imprimée, et
    chaque cellule qui employait la traduction est signalée.
    """
    written = set().union(*(words(n.value) for c in french if c["cell_type"] == "code"
                            for n in cct._string_constants(ast.parse(text_of(c)))))
    code = [(a, b) for a, b in zip(french, translated) if a["cell_type"] == "code"]
    printed = set.intersection(*(set().union(*(words(output_of(c[k])) for c in code)) for k in (0, 1)))
    found: dict[str, list[str]] = {}
    for fr, to in list(glossary.items()):
        if fr == to or fr not in printed or (fr in written and fr not in data):
            continue
        glossary[fr] = fr
        for a, b in zip(french, translated):
            if fr in words(text_of(a)) and fr not in words(text_of(b)):
                found.setdefault(a["id"], []).append(f"{fr!r} comes from a data file and prints as {fr!r}: do not write {to!r}")
    return found


def untranslated(cells: list[dict], answer: dict[str, dict], known: dict[str, str | None], review,
                 data: set[str] = frozenset(), refused: Counter | None = None) -> dict[str, list[str]]:
    """Textes courts de la traduction que la relecture juge encore français.

    ``known`` garde les verdicts d'une passe à l'autre. Deux cas ne sont pas des
    écarts : les mots à changer viennent tous des données lues, ou le traducteur
    a maintenu le texte deux fois (``refused``), ce que le rapport signale.
    """
    refused = Counter() if refused is None else refused
    shorts = {c["id"]: list(dict.fromkeys(texts_of({**c, "source": answer[c["id"]]["source"]}))) for c in cells}
    texts = {t for kept in shorts.values() for t in kept}
    refused.update(t for t in texts if known.get(t))
    asked = sorted(texts - set(known))
    verdicts = review(asked)
    known.update({t: None if words(t) - words(verdicts.get(t, t)) <= data else verdicts[t] for t in asked})
    return {cid: issues for cid, kept in shorts.items()
            if (issues := [f"French left: {t!r}; translate it in its context, for example {known[t]!r}"
                           for t in kept if known[t] and refused[t] < REFUSALS])}


# ---------------------------------------------------------------- exécution
def execute(nb: dict, cwd: str, kernel: str | None, timeout: int = 600) -> dict:
    """Exécute un carnet dans ``cwd`` ; les erreurs restent dans les sorties."""
    import nbformat
    from nbclient import NotebookClient
    node = nbformat.reads(json.dumps(nb), as_version=4)
    NotebookClient(node, timeout=timeout, kernel_name=kernel or nb["metadata"]["kernelspec"]["name"],
                   resources={"metadata": {"path": cwd}}, allow_errors=True).execute()
    return json.loads(nbformat.writes(node))


def assemble(nb: dict, answer: dict[str, dict]) -> dict:
    """Carnet traduit, sans sorties : elles viendront de l'exécution."""
    out = copy.deepcopy(nb)
    for cell in out["cells"]:
        cell["source"] = answer[cell["id"]]["source"].splitlines(keepends=True)
        if cell["cell_type"] == "code":
            cell["outputs"], cell["execution_count"] = [], None
    return out


def point_decimals(nb: dict) -> dict:
    """Formules à la française, ``0{,}5``, écrites ``0.5`` : sans effet sur le code ni sur les sorties."""
    for cell in nb["cells"]:
        if cell["cell_type"] == "markdown":
            cell["source"] = re.sub(r"(?<=\d)\{,\}(?=\d)", ".", text_of(cell)).splitlines(keepends=True)
    return nb


def merge(found: dict[str, list[str]], more: dict[str, list[str]]) -> None:
    """Ajoute les écarts ``more`` à ``found``, sans doublon."""
    for cid, issues in more.items():
        found.setdefault(cid, []).extend(i for i in issues if i not in found.get(cid, []))


def translate(nb: dict, model, run, retries: int = 3, data: set[str] = frozenset(),
              log=print) -> tuple[dict | None, dict[str, list[str]], dict]:
    """Traduit, contrôle, exécute, et renvoie au modèle les grappes en défaut.

    ``model`` répond à ``seed``, ``cluster`` et ``review`` ; ``run(carnet)`` rend
    le carnet exécuté ; ``data`` porte les mots des fichiers lus. Retourne le
    carnet ou ``None``, les écarts et les réponses.
    """
    cells, clusters = nb["cells"], build_clusters(nb["cells"])
    french = run(nb)
    glossary = model.seed(list(dict.fromkeys(t for c in cells for t in texts_of(c))))
    log(f"[vocabulaire] {len(glossary)} termes")
    answer: dict[str, dict] = {}
    known: dict[str, str | None] = {}
    refused: Counter = Counter()
    todo, found = list(range(len(clusters))), {}
    past: dict[str, list[str]] = {}
    for attempt in range(1, retries + 2):
        for k in todo:
            ids = [cells[i]["id"] for i in clusters[k]]
            got = model.cluster(cluster_payload(french["cells"], clusters[k], glossary),
                                [{"id": c, **answer[c]} for c in ids if c in answer],
                                [f"cell {c}: {p}" for c in ids for p in found.get(c, [])],
                                [f"cell {c}: {p}" for c in ids for p in past.get(c, []) if p not in found.get(c, [])])
            for row in got.get("cells", []):
                # Une correction ne touche que les cellules en défaut : les autres sont acquises.
                if row.get("id") in ids and "source" in row and (not found or row["id"] in found):
                    answer[row["id"]] = {x: row[x] for x in ("source", "expected_output") if x in row}
            for pair in got.get("glossary", []):
                glossary.setdefault(pair.get("fr", ""), pair.get("to", ""))
        found, result = static_problems(cells, answer, glossary), None
        if not any(p.startswith(("missing cell", "the code does not parse")) for ps in found.values() for p in ps):
            merge(found, untranslated(cells, answer, known, model.review, data, refused))
            result = run(assemble(nb, answer))
            merge(found, execution_problems(french["cells"], result["cells"], answer))
            merge(found, glossary_problems(french["cells"], result["cells"], glossary, data))
        log(f"[passe {attempt}] {len(todo)} grappe(s) envoyée(s) sur {len(clusters)}, cellules en défaut : {len(found)}")
        merge(past, found)
        for cid, issues in found.items():
            log(f"    {cid}: " + " | ".join(issues)[:400])
        if not found:
            kept = sorted(t for t, n in refused.items() if n >= REFUSALS)
            log(f"[à relire] textes gardés malgré la relecture : {kept}")
            return result, {}, answer
        todo = [k for k, idx in enumerate(clusters) if any(cells[i]["id"] in found for i in idx)]
    return None, found, answer


def main(argv: list[str] | None = None) -> int:
    p = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    p.add_argument("--notebook", required=True)
    p.add_argument("--lang", default="en", choices=sorted(LANG_NAMES))
    p.add_argument("--out", required=True, help="carnet traduit, écrit seulement si tout passe")
    p.add_argument("--report", help="journal JSON des réponses et des écarts")
    p.add_argument("--model", default=ap.DEFAULT_MODEL)
    p.add_argument("--kernel", help="noyau d'exécution (défaut : celui du carnet)")
    p.add_argument("--retries", type=int, default=3, help="passes de correction après la première")
    p.add_argument("--max-cost-usd", type=float, required=True)
    p.add_argument("--spend-file", required=True)
    args = p.parse_args(argv)
    key = ap.anthropic_key()
    if not key:
        print(ap.KEY_MISSING, file=sys.stderr)
        return 2
    with open(args.notebook, encoding="utf-8") as f:
        nb = json.load(f)
    foreign = not_python(nb["cells"])
    if foreign:
        print(f"HORS PERIMETRE : cellules de code qui ne sont pas du Python pur : {foreign}", file=sys.stderr)
        return 3
    model = Model(args.lang, args.model, key, args.max_cost_usd, args.spend_file)
    cwd = os.path.dirname(os.path.abspath(args.notebook))
    result, found, answer = translate(nb, model, lambda n: execute(n, cwd, args.kernel), args.retries,
                                      data_words(nb["cells"], cwd))
    if args.report:
        with open(args.report, "w", encoding="utf-8", newline="\n") as f:
            json.dump({"found": found, "answer": answer, "spend": model.spend}, f, ensure_ascii=False, indent=1)
    print(f"[spend] {model.spend['calls']} appels, {model.spend['cost_usd']:.4f} USD")
    if result is None:
        print(f"REFUSE : {len(found)} cellule(s) en défaut, rien n'est écrit")
        return 1
    with open(args.out, "w", encoding="utf-8", newline="\n") as f:
        json.dump(point_decimals(result) if args.lang == "en" else result, f, ensure_ascii=False, indent=1)
        f.write("\n")
    print(f"ADMIS : {args.out}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
