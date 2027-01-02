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
Python sans commande magique (sinon, code de sortie 3), dont la réexécution en
français redonne les sorties du dépôt (sinon, code de sortie 4, avant tout appel).
Durées, dates et versions peuvent bouger, tant que la prose ne les cite pas.

Le carnet rendu porte l'empreinte du carnet français dont il vient
(`metadata.coursia.translation`). Relancer la commande ne coûte rien tant que le
français n'a pas changé ; s'il a changé, le carnet est traduit à nouveau.

Usage ::

    ANTHROPIC_API_KEY=... python scripts/translation/translate_clusters.py \\
        --notebook X.ipynb --lang en --out dossier/X.ipynb --max-cost-usd 1
"""
from __future__ import annotations

import argparse
import ast
import copy
import hashlib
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
TERM_WORDS = 5
# Écarts de jugement : le traducteur qui maintient sa réponse ``REFUSALS`` fois a le dernier mot,
# et le journal le signale. La structure, les nombres et l'exécution n'en font jamais partie.
SHARED = "title or comment: the shared term for"
ONE_WORD = "a key or a single-word value must stay unchanged:"
IN_BLOCK = "French left in a code block:"
ANNOUNCED = "expected output and real output differ:"
JUDGED = (SHARED, ONE_WORD, IN_BLOCK, ANNOUNCED)

_NUMBER = re.compile(r"(?<![\w.])\d+(?:[.,]\d+)?")
_THOUSANDS = re.compile(r"(?<![\w.,])\d{1,3}(?:(?:[ \u00a0\u202f]\d{3})+|(?:,\d{3}){2,})(?!\w)")
_GLUED = re.compile(r"([^\W\d_]{3})(?=\d)")
_NAME = re.compile(r"[A-Z][A-Za-z]+(?:-[A-Z][A-Za-z]+)*-\d+[a-z]?(?!\w)")  # un carnet : « Search-02 »
_WIDTH = re.compile(r"(.?[<>^])\d+([,_]?(?:\.\d+)?[a-zA-Z%]?)")  # « >14, » ou « <12.2% » : seule la largeur varie
# Ce qu'une réexécution change sans rien changer au cours : date, version, durée, bruit d'arrondi.
_VOLATILE = re.compile(
    r"\b20\d\d-\d\d-\d\d(?:[T ]\d\d:\d\d(?::\d\d(?:\.\d+)?)?)?"
    r"|\b\d+\.\d+\.\d+\b"
    r"|(?<=version)(?:\s*[:=])?\s*\d+(?:\.\d+)+\b"
    r"|(?:(?<=seconds': )|(?<=time_ms': ))\d+(?:\.\d+)?(?:e-?\d+)?"
    r"|(?<![\w.])\d+(?:[.,]\d+)?(?:e-?\d+)?\s?(?:ms|[µu]s|ns|s|sec|secondes?|seconds?|min|minutes?)\b"
    r"|(?<![\w.])\d(?:\.\d+)?e-1[4-9]\b", re.I)
_SPAN = re.compile(r"(?<!`)`([^`\n]+)`(?!`)")
_LINK = re.compile(r"\]\(([^)\s]+)\)")
_DATA_FILE = re.compile(r"\.(?:csv|tsv|json|jsonl|txt|ttl|nt|rdf|owl|xml|ya?ml)$", re.I)
_YEAR = re.compile(r"\((?:1[89]|20)\d\d\w?\)")  # une référence : « Knuth, D.E. (1976). **Mariages stables** »
_TITLE = re.compile(r"(\*{1,3}|_)(?=\S).+?(?<=\S)\1|\"[^\"]+\"|“[^”]+”")
_QUERY = re.compile(r"\b(?:SELECT|PREFIX|CONSTRUCT|ASK)\b")
_FRENCH = re.compile(r"\b(?:les|des|une|est|dans|pour|avec|sont|du|aux|cette|qui|sur|par|ne|pas)\b", re.I)
_ENGLISH = re.compile(r"\b(?:the|of|and|is|are|in|to|with|for|that|by|not|this|from)\b", re.I)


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


def source_hash(cells: list[dict]) -> str:
    """Empreinte du carnet français : textes, codes et sorties, sans ce qui bouge à chaque exécution."""
    parts = [[c["id"], c["cell_type"], text_of(c), steady(output_of(c))] for c in cells]
    return hashlib.sha256(json.dumps(parts, ensure_ascii=False).encode("utf-8")).hexdigest()[:16]


def origin_of(path: str) -> dict:
    """Langue et empreinte inscrites dans un carnet déjà traduit ; vide s'il n'y en a pas."""
    if not os.path.exists(path):
        return {}
    with open(path, encoding="utf-8") as f:
        return (json.load(f)["metadata"].get("coursia") or {}).get("translation") or {}


def drifted(committed: list[dict], rerun: list[dict]) -> dict[str, list[str]]:
    """Cellules dont la réexécution française s'écarte des sorties du dépôt.

    Une durée, une date ou une version peut bouger, sauf si la prose la cite :
    la lecture traduite commenterait un chiffre que le carnet n'imprime plus.
    """
    prose = " ".join(" ".join(text_of(c) for c in committed if c["cell_type"] != "code").split())
    found = {}
    for a, b in zip(committed, rerun):
        if a["cell_type"] != "code":
            continue
        before, after = " ".join(output_of(a).split()), " ".join(output_of(b).split())
        if steady(before) != steady(after):
            found[a["id"]] = ["the French notebook no longer prints its committed output"]
            continue
        gone = [v.strip() for v in _VOLATILE.findall(before) if v not in after and v.strip() in prose]
        if gone:
            found[a["id"]] = [f"the prose quotes values that changed: {sorted(set(gone))[:5]}"]
    return found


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


def cluster_payload(cells: list[dict], idx: list[int], glossary: dict[str, str]) -> dict:
    """JSON envoyé au modèle pour une grappe."""
    rows = []
    for i in idx:
        row = {"id": cells[i]["id"], "type": cells[i]["cell_type"], "source": text_of(cells[i])}
        if cells[i]["cell_type"] == "code" and output_of(cells[i]):
            row["expected_output"] = output_of(cells[i])[:OUTPUT_CHARS]
        rows.append(row)
    return {"glossary": glossary, "cells": rows}


def records(answer: dict, name: str) -> list[dict]:
    """Enregistrements d'une réponse ; ce que le modèle a mal formé est laissé de côté, donc redemandé."""
    rows = answer.get(name)
    return [r for r in rows if isinstance(r, dict)] if isinstance(rows, list) else []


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
        rows = records(self._ask(rules, texts, PAIRS_TOOL), "pairs") if texts else []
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
    """Nombres d'un texte : virgule décimale ramenée au point, milliers recollés, « classe1 » lu « classe 1 »."""
    text = _THOUSANDS.sub(lambda m: re.sub(r"\D", "", m[0]), _GLUED.sub(r"\1 ", text))
    return [n.replace(",", ".") for n in _NUMBER.findall(text)]


SPELLED = {"0": ("zéro", "zero", "nul"), "1": ("un", "one"), "2": ("deux", "two"), "3": ("trois", "three"),
           "4": ("quatre", "four"), "5": ("cinq", "five"), "6": ("six",), "7": ("sept", "seven"),
           "8": ("huit", "eight"), "9": ("neuf", "nine"), "10": ("dix", "ten")}


def number_diff(before: str, after: str) -> tuple[Counter, Counter]:
    """Nombres du seul texte français, puis de la seule traduction ; « 7 794 » se dit « 7,794 »."""
    left, right = Counter(numbers(before)), Counter(numbers(after))
    left, right = left - right, right - left
    for n in list(left):
        grouped = f"{int(n):,}" if n.isdigit() else ""
        if grouped.count(",") == 1 and grouped in after:
            same = min(left[n], right[grouped.replace(",", ".")])
            left[n] -= same
            right[grouped.replace(",", ".")] -= same
    return +left, +right


def prints_other_numbers(before: str, after: str) -> bool:
    """Vrai si deux sorties n'ont pas les mêmes nombres, ligne à ligne quand elles ont autant de lignes."""
    rows = before.splitlines(), after.splitlines()
    return any(any(number_diff(a, b)) for a, b in (zip(*rows) if len(rows[0]) == len(rows[1]) else [(before, after)]))


def number_gaps(before: str, after: str) -> list[str]:
    """Nombres présents d'un seul côté, sauf un petit nombre que l'autre côté écrit en lettres.

    « vecteurs privés de 0 » se dit « nonzero vectors » ; « deux champs » se dit « the 2 fields ».
    """
    left, right = number_diff(before, after)
    gaps = [(n, after) for n in left] + [(n, before) for n in right]
    return sorted(n for n, other in gaps if not any(w in other.lower() for w in SPELLED.get(n, ())))


PLOT_CALLS = frozenset({"title", "suptitle", "set_title", "xlabel", "ylabel", "set_xlabel", "set_ylabel",
                        "set_zlabel", "text", "annotate", "legend", "figtext"})
PLOT_KEYWORDS = frozenset({"label", "title", "xlabel", "ylabel"})


def displayed(node: ast.AST) -> list[ast.Constant]:
    """Chaînes qu'une expression peut rendre : elle-même, ou chaque branche de ``'OUI' if ok else 'NON'``."""
    if isinstance(node, ast.IfExp):
        return displayed(node.body) + displayed(node.orelse)
    if isinstance(node, ast.BoolOp):  # ``', '.join(noms) or 'AUCUN'``
        return [c for value in node.values for c in displayed(value)]
    return [node] if isinstance(node, ast.Constant) and isinstance(node.value, str) else []


def label_ids(tree: ast.AST) -> set[int]:
    """Noms d'un seul mot rangés dans une liste ou un tuple : ``("Log-normale", gen)``, ``["Uniforme[-1,1]"]``.

    Une majuscule les distingue d'une option, et ils ne servent nulle part
    ailleurs dans la cellule, donc ni de clé ni de valeur comparée.
    """
    keys = {id(n) for s in ast.walk(tree) if isinstance(s, ast.Subscript) for n in ast.walk(s.slice)}
    held = [e for n in ast.walk(tree) if isinstance(n, (ast.List, ast.Tuple)) and id(n) not in keys for e in n.elts
            if isinstance(e, ast.Constant) and isinstance(e.value, str) and re.match(r"[^\W\d_a-zà-ÿ]\S*$", e.value)]
    elsewhere = Counter(c.value for c in cct._string_constants(tree)) - Counter(e.value for e in held)
    return {id(e) for e in held if e.value not in elsewhere}


def shown_ids(tree: ast.AST) -> set[int]:
    """Chaînes affichées : impressions, textes de figures, trous ``f"{'Note':<5}"`` et ``f"{'OUI' if ok else 'NON'}"``."""
    shown = cct._displayable_string_ids(tree) | label_ids(tree)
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


class _Joined(ast.NodeTransformer):
    """``'par l' + 'étudiant'`` devient un seul texte : la traduction n'a pas à le couper au même endroit.

    Un filet, ``'-' * 58``, perd sa longueur : il suit la largeur des colonnes traduites.
    """

    def visit_BinOp(self, node: ast.BinOp) -> ast.AST:
        self.generic_visit(node)
        if isinstance(node.op, ast.Add) and all(
                isinstance(x, ast.Constant) and isinstance(x.value, str) for x in (node.left, node.right)):
            return ast.copy_location(ast.Constant(node.left.value + node.right.value), node)
        if isinstance(node.op, ast.Mult) and isinstance(node.left, ast.Constant) and isinstance(node.right, ast.Constant) \
                and isinstance(node.left.value, str) and re.fullmatch(r"([-=_*~#.─═])\1*", node.left.value):
            node.right = ast.copy_location(ast.Constant(1), node.right)
        return node


def joined(src: str) -> str:
    """``src``, textes constants mis bout à bout ; les commentaires n'y sont plus."""
    return ast.unparse(_Joined().visit(ast.parse(src)))


def code_problems(before: str, after: str, pairs: dict[tuple[str, bool], str],
                  computed: set[str] = frozenset()) -> list[str]:
    """Écarts de code. ``pairs`` retient la première traduction de chaque texte, affiché ou non.

    Un même mot peut être une clé ici et un libellé là : la clé reste, le libellé se traduit.
    ``computed`` porte les textes sur lesquels le code calcule, à laisser en français.
    """
    try:
        left, right = ast.parse(joined(before)), ast.parse(joined(after))
    except SyntaxError as exc:
        return [f"the code does not parse: {exc}"]
    if cct._normalized_dump(joined(before)) != cct._normalized_dump(joined(after)):
        return ["the code structure changed: only comments and strings may differ"]
    out, shown = [], shown_ids(left)
    if len(comment_rows(before)) != len(comment_rows(after)):
        out.append(f"comments: {len(comment_rows(before))} expected, {len(comment_rows(after))} received "
                   "(comment lines that follow each other count as one)")
    out += [f"the label {b!r} is wider than its column ({width} characters): shorten it"
            for (a, _), (b, width) in zip(columns(left), columns(right)) if len(b) > width >= len(a)]
    for a, b in zip(cct._string_constants(left), cct._string_constants(right)):
        if a.value in computed:
            if a.value != b.value:
                out.append(f"the code computes on this text: keep it in French: {a.value[:80]!r}")
            continue
        key = (a.value, id(a) in shown)
        if a.value == b.value and key not in pairs:
            continue  # resté en français : `untranslated` juge s'il fallait le traduire
        widths = [_WIDTH.fullmatch(t.value) for t in (a, b)]
        if all(widths) and widths[0].groups() == widths[1].groups():
            continue  # une colonne s'élargit avec son libellé
        first = pairs.setdefault(key, b.value)
        if first != b.value:
            out.append(f"one text, several translations: write {first!r}, not {b.value!r}")
        if a.value == b.value:
            continue
        if any(number_diff(a.value, b.value)):
            out.append(f"numbers changed in a string: {a.value!r} -> {b.value!r}")
        elif frozen(a, shown):
            out.append((ONE_WORD if not (_QUERY.search(a.value) or "://" in a.value) else
                        "a query or an address must stay unchanged:") + f" {a.value[:60]!r}")
    return out


def repeated_spans(before: str, after: str) -> Counter:
    """Citations de code ajoutées par la traduction et déjà écrites dans le texte français.

    « L'homme préfère » devient « Man `m` prefers », ou un mot que le code garde
    en français est mis entre accents graves : la lecture y gagne.
    """
    added = Counter(_SPAN.findall(after)) - Counter(_SPAN.findall(before))
    there = words(before)
    return Counter({x: n for x, n in added.items() if x in there})


def notebook_names(text: str) -> set[str]:
    """Noms de carnets d'un texte : ceux que portent ses liens, et celui du titre principal."""
    named = {m[0] for t in _LINK.findall(text) if (m := _NAME.match(t.rsplit("/", 1)[-1]))}
    return (named | set(re.findall(rf"(?m)^# ({_NAME.pattern})", text))) & set(_NAME.findall(_LINK.sub("]", text)))


def fences(text: str) -> tuple[str, str]:
    """Un texte sans ses blocs de code, puis ces blocs."""
    parts = re.split(r"(?ms)^(```.*?^```)[ \t]*$", text)
    return "".join(parts[::2]), "\n".join(parts[1::2])


def markdown_problems(before: str, after: str) -> list[str]:
    """Écarts de structure d'une cellule de texte."""
    out = []
    if _LINK.findall(before) != _LINK.findall(after):
        out.append("link targets changed")
    if lost := sorted(notebook_names(before) - set(_NAME.findall(after))):
        out.append(f"notebook names stay as they are: {lost}")
    quoted, now = _SPAN.findall(before), _SPAN.findall(after)
    if not 0 <= len(now) - len(quoted) <= sum(repeated_spans(before, after).values()):
        out.append(f"inline code spans: {len(quoted)} expected, {len(now)} received; only in French: "
                   f"{sorted((Counter(quoted) - Counter(now)))[:5]}, only in the translation: "
                   f"{sorted((Counter(now) - Counter(quoted)))[:5]}")
    if gaps := number_gaps(before, after):
        out.append(f"numbers changed: {gaps[:8]}")
    for name, rx in (("headings", r"(?m)^#{1,6} "), ("table rows", r"(?m)^\|"), ("list items", r"(?m)^\s*(?:[-*]|\d+\.) ")):
        if len(re.findall(rx, before)) != len(re.findall(rx, after)):
            out.append(f"{name}: count changed")
    return out


def frozen(node: ast.Constant, shown: set[int]) -> bool:
    """Vrai si une chaîne doit rester telle quelle : requête, adresse, clé ou mot isolé non affiché.

    Un mot bordé d'espaces, ``' garde '``, sert à composer une phrase : il se traduit.
    """
    return bool(_QUERY.search(node.value) or "://" in node.value
                or (id(node) not in shown and not re.search(r"\s", node.value)))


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
    """Expressions du glossaire présentes dans des titres français, une fois chacune.

    Une phrase entière n'est pas un terme, et un terme contenu dans un autre suit le plus long.
    """
    there = {fr.lower(): (fr, to) for fr, to in glossary.items()
             if 2 <= len(fr.split()) <= TERM_WORDS and bare(fr) != bare(to) and fr.lower() in headings.lower()}
    return dict(pair for low, pair in there.items() if not any(low != other and low in other for other in there))


def uses(term: str, text: str) -> bool:
    """Vrai si chaque mot de ``term`` est dans ``text``, à l'accord près.

    « tie » reconnaît « ties » et « tied » ; « heavy tail » reconnaît « heavy-tailed ».
    """
    there, wanted = (words(t.lower().replace("-", " ")) for t in (text, term))
    return all(any(w.startswith(t[:max(3, len(t) - 2)]) for w in there) for t in wanted)


def french_left(text: str, kept: set[str] = frozenset()) -> list[str]:
    """Lignes où il reste au moins deux mots-outils français, hors code, liens et mots de ``kept``.

    Une ligne qui a plus de mots-outils anglais que de français est une phrase
    anglaise qui cite un texte français. Une référence garde le titre de l'ouvrage.
    """
    found = []
    for line in text.splitlines():
        line = _TITLE.sub("", line) if _YEAR.search(line) else line
        line = _LINK.sub("]", _SPAN.sub("", line))
        left = [m.lower() for m in _FRENCH.findall(line) if m.lower() not in kept]
        if len(set(left)) >= 2 and len(left) >= len(_ENGLISH.findall(line)):
            found.append(line.strip()[:90])
    return found


def without(text: str, kept: set[str]) -> str:
    """``text`` sans les textes français qu'il doit garder."""
    for known in sorted(kept, key=len, reverse=True):
        text = text.replace(known, "")
    return text


def computed_texts(french: list[dict], translated: list[dict]) -> set[str]:
    """Textes rangés dans une liste ou un dictionnaire et traduits, avant le premier nombre imprimé qui change.

    Un corpus d'entraînement, des documents à classer : le code compte leurs
    mots, et les traduire change les résultats que les lectures commentent. Un
    code abîmé ou en erreur change aussi les nombres : il se répare d'abord.
    """
    found: set[str] = set()
    for a, b in zip(french, translated):
        if a["cell_type"] != "code":
            continue
        trees = ast.parse(text_of(a)), ast.parse(text_of(b))
        if (cct._normalized_dump(text_of(a)) != cct._normalized_dump(text_of(b))
                or any(o.get("output_type") == "error" for o in b.get("outputs", []))):
            return set()
        shown = shown_ids(trees[0])
        held = {id(c) for n in ast.walk(trees[0]) if isinstance(n, (ast.List, ast.Tuple, ast.Set, ast.Dict))
                for c in ast.walk(n) if isinstance(c, ast.Constant)}
        found |= {x.value for x, y in zip(*map(cct._string_constants, trees))
                  if id(x) in held - shown and x.value != y.value and " " in x.value.strip()}
        if prints_other_numbers(output_of(a), output_of(b)):
            return found
    return set()


def frozen_words(cells: list[dict]) -> set[str]:
    """Mots que le code garde en français : clés et valeurs d'un seul mot. Un texte peut les citer."""
    found: set[str] = set()
    for cell in cells:
        if cell["cell_type"] == "code":
            tree = ast.parse(text_of(cell))
            shown = shown_ids(tree)
            found |= {w for c in cct._string_constants(tree) if frozen(c, shown) for w in words(c.value)}
    return found


def static_problems(cells: list[dict], answer: dict[str, dict], glossary: dict[str, str],
                    computed: set[str] = frozenset()) -> dict[str, list[str]]:
    """Contrôles sans exécution, par identifiant de cellule."""
    found: dict[str, list[str]] = {}
    pairs: dict[tuple[str, bool], str] = {}
    for cell in cells:
        cid, src = cell["id"], text_of(cell)
        got = answer.get(cid)
        if got is None or (src.strip() and not got["source"].strip()):
            found[cid] = ["missing cell"]
            continue
        code = cell["cell_type"] == "code"
        issues = code_problems(src, got["source"], pairs, computed) if code else markdown_problems(src, got["source"])
        prose, blocks = (got["source"], "") if code else fences(got["source"])
        issues += [f"French left: {x!r}" for x in french_left(without(prose, computed))]
        issues += [f"{IN_BLOCK} {x!r}" for x in french_left(without(blocks, computed))]
        if "«" in _SPAN.sub("", got["source"]):
            issues.append("French quotation marks « » left")
        heads = [titles(cell["cell_type"], t) for t in (src, got["source"])]
        issues += [f"{SHARED} {fr!r} is {to!r}"
                   for fr, to in terms(heads[0], glossary).items() if not uses(to, heads[1])]
        if issues:
            found[cid] = issues
    return found


def execution_problems(french: list[dict], translated: list[dict], answer: dict[str, dict],
                       computed: set[str] = frozenset()) -> dict[str, list[str]]:
    """Compare les deux carnets exécutés, puis les lectures aux sorties réelles."""
    found: dict[str, list[str]] = {}
    kept = {w.lower() for t in computed for w in words(t)}
    seen_fr = seen_to = ""
    printed: dict[str, str] = {}  # ligne imprimée en français -> même ligne du carnet traduit
    written: list[str] = []  # textes du code traduit : ce qui s'imprime sans y être vient d'un module ou d'un fichier
    for a, b in zip(french, translated):
        issues = []
        if a["cell_type"] == "code":
            errors = [o for o in b.get("outputs", []) if o.get("output_type") == "error"]
            real_fr, real = output_of(a), output_of(b)
            if errors:
                issues.append(f"execution error: {errors[0].get('ename')}: {errors[0].get('evalue')}")
            if prints_other_numbers(steady(real_fr), steady(real)):
                issues.append("the printed numbers differ from the French notebook")
            want = Counter(steady(answer[a["id"]].get("expected_output") or "").split())
            have = Counter(steady(real[:OUTPUT_CHARS] if len(real_fr) > OUTPUT_CHARS else real).split())
            if not want and have:
                issues.append("expected_output is missing: return it with this cell. "
                              f"The translated code printed:\n{real[:OUTPUT_CHARS]}")
            elif want != have and real.strip() and len(real_fr) <= OUTPUT_CHARS:  # rien d'imprimé, rien à citer
                issues.append(f"{ANNOUNCED} announced only {sorted((want - have))[:8]}, printed only "
                              f"{sorted((have - want))[:8]}. The translated code printed:\n{real[:OUTPUT_CHARS]}")
            written += [n.value for n in cct._string_constants(ast.parse(text_of(b)))]
            issues += [f"French printed: {x!r}" for x in french_left(real, kept)
                       if x not in real_fr or any(t in " ".join(words_of(w)) for w in written for t in triples(x))]
            seen_fr += text_of(a) + "\n" + real_fr + "\n"
            seen_to += text_of(b) + "\n" + real + "\n"
            if len(real_fr.splitlines()) == len(real.splitlines()):
                printed.update(zip(map(str.strip, real_fr.splitlines()), map(str.strip, real.splitlines())))
        else:
            quoted, now = _SPAN.findall(text_of(a)), _SPAN.findall(text_of(b))
            extra = repeated_spans(text_of(a), text_of(b))
            if len(now) > len(quoted):  # une citation répétée décale les paires : on la retire
                quoted, now = ([x for x in spans if x not in extra] for spans in (quoted, now))
            # Une autre différence de nombre est nommée par `markdown_problems`.
            for x, y in zip(quoted, now) if len(quoted) == len(now) else ():
                if x in seen_fr and y not in seen_to:
                    now = next((t for f, t in printed.items() if x in f), "")
                    issues.append(f"the reading quotes `{y}` (French `{x}`), absent from the translated code and outputs"
                                  + (f"; that line now prints `{now}`: quote it exactly" if now else ""))
        if issues:
            found[a["id"]] = issues
    return found


def words_of(text: str) -> list[str]:
    """Mots d'un texte, dans l'ordre et en minuscules."""
    return re.findall(r"\w+", text.lower())


def triples(text: str) -> list[str]:
    """Suites de trois mots d'un texte."""
    found = words_of(text)
    return [" ".join(found[i:i + 3]) for i in range(len(found) - 2)]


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
    data = data | {n for c in cells if c["cell_type"] == "markdown" for n in notebook_names(text_of(c))}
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


def settle(found: dict[str, list[str]], kept: Counter) -> dict[str, list[str]]:
    """``found`` sans les écarts de jugement que le traducteur a maintenus ``REFUSALS`` fois ; ``kept`` les compte."""
    left = {}
    for cid, issues in found.items():
        keys = [(cid, next((p if p == ANNOUNCED else i for p in JUDGED if i.startswith(p)), "")) for i in issues]
        still = [i for i, key in zip(issues, keys) if not key[1] or kept[key] < REFUSALS]
        kept.update({key for key in keys if key[1]})
        if still:
            left[cid] = still
    return left


def translate(nb: dict, model, run, retries: int = 3, data: set[str] = frozenset(),
              log=print, french: dict | None = None) -> tuple[dict | None, dict[str, list[str]], dict]:
    """Traduit, contrôle, exécute, et renvoie au modèle les grappes en défaut.

    ``model`` répond à ``seed``, ``cluster`` et ``review`` ; ``run(carnet)`` rend
    le carnet exécuté ; ``data`` porte les mots des fichiers lus ; ``french`` est
    le carnet français déjà exécuté. Retourne le carnet ou ``None``, les écarts et
    les réponses.
    """
    cells, clusters = nb["cells"], build_clusters(nb["cells"])
    french = french or run(nb)
    glossary = model.seed(list(dict.fromkeys(t for c in cells for t in texts_of(c))))
    log(f"[vocabulaire] {len(glossary)} termes")
    answer: dict[str, dict] = {}
    data = data | frozen_words(cells)
    computed: set[str] = set()
    known: dict[str, str | None] = {}
    refused: Counter = Counter()
    judged: Counter = Counter()
    todo, found = list(range(len(clusters))), {}
    past: dict[str, list[str]] = {}
    for attempt in range(1, retries + 2):
        for k in todo:
            ids = [cells[i]["id"] for i in clusters[k]]
            got = model.cluster(cluster_payload(french["cells"], clusters[k], glossary),
                                [{"id": c, **answer[c]} for c in ids if c in answer],
                                [f"cell {c}: {p}" for c in ids for p in found.get(c, [])],
                                [f"cell {c}: {p}" for c in ids for p in past.get(c, []) if p not in found.get(c, [])])
            for row in records(got, "cells"):
                # Une correction ne touche que les cellules en défaut : les autres sont acquises.
                if row.get("id") in ids and "source" in row and (not found or row["id"] in found):
                    answer[row["id"]] = {x: row[x] for x in ("source", "expected_output") if x in row}
            for pair in records(got, "glossary"):
                glossary.setdefault(pair.get("fr", ""), pair.get("to", ""))
        found, result = static_problems(cells, answer, glossary, computed), None
        if not any(p.startswith(("missing cell", "the code does not parse")) for ps in found.values() for p in ps):
            merge(found, untranslated(cells, answer, known, model.review, data, refused))
            result = run(assemble(nb, answer))
            more = computed_texts(french["cells"], result["cells"]) - computed
            if more:
                computed |= more
                known.update(dict.fromkeys(more))
                data = data | {w for t in more for w in words(t)}
                merge(found, static_problems(cells, answer, glossary, computed))
            merge(found, execution_problems(french["cells"], result["cells"], answer, computed))
            merge(found, glossary_problems(french["cells"], result["cells"], glossary, data))
        found = settle(found, judged)
        log(f"[passe {attempt}] {len(todo)} grappe(s) envoyée(s) sur {len(clusters)}, cellules en défaut : {len(found)}")
        merge(past, found)
        for cid, issues in found.items():
            log(f"    {cid}: " + " | ".join(issues)[:400])
        if not found:
            kept = sorted(t for t, n in refused.items() if n >= REFUSALS)
            log(f"[à relire] textes gardés malgré la relecture : {kept}")
            log(f"[à relire] textes laissés en français, le code calcule dessus : {sorted(computed)}")
            log(f"[à relire] écarts maintenus par le traducteur : {sorted(k for k, n in judged.items() if n > REFUSALS)}")
            log(f"[à relire] lignes imprimées en français, venues d'un module ou d'un fichier : "
                f"{[x for c in result['cells'] if c['cell_type'] == 'code' for x in french_left(output_of(c))]}")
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
    p.add_argument("--retries", type=int, default=5, help="passes de correction après la première")
    p.add_argument("--max-cost-usd", type=float, required=True)
    p.add_argument("--spend-file", required=True)
    args = p.parse_args(argv)
    key = ap.anthropic_key()
    if not key:
        print(ap.KEY_MISSING, file=sys.stderr)
        return 2
    with open(args.notebook, encoding="utf-8") as f:
        nb = json.load(f)
    if any("id" not in cell for cell in nb["cells"]):
        print("HORS PERIMETRE : carnet d'un ancien format, sans identifiant de cellule", file=sys.stderr)
        return 3
    foreign = not_python(nb["cells"])
    if foreign:
        print(f"HORS PERIMETRE : cellules de code qui ne sont pas du Python pur : {foreign}", file=sys.stderr)
        return 3
    origin = {"lang": args.lang, "source_hash": source_hash(nb["cells"])}
    if origin_of(args.out) == origin:
        print(f"A JOUR : {args.out} vient déjà de ce carnet français, aucun appel")
        return 0
    cwd = os.path.dirname(os.path.abspath(args.notebook))
    french = execute(nb, cwd, args.kernel)
    drift = drifted(nb["cells"], french["cells"])
    if drift:
        print("ECARTE : la réexécution française ne redonne pas les sorties du dépôt, aucun appel\n"
              + "\n".join(f"    {cid}: {issues[0]}" for cid, issues in drift.items()), file=sys.stderr)
        return 4
    model = Model(args.lang, args.model, key, args.max_cost_usd, args.spend_file)
    result, found, answer = translate(nb, model, lambda n: execute(n, cwd, args.kernel), args.retries,
                                      data_words(nb["cells"], cwd), french=french)
    if args.report:
        with open(args.report, "w", encoding="utf-8", newline="\n") as f:
            json.dump({"found": found, "answer": answer, "spend": model.spend}, f, ensure_ascii=False, indent=1)
    print(f"[spend] {model.spend['calls']} appels, {model.spend['cost_usd']:.4f} USD")
    if result is None:
        print(f"REFUSE : {len(found)} cellule(s) en défaut, rien n'est écrit")
        return 1
    result["metadata"].setdefault("coursia", {})["translation"] = origin
    with open(args.out, "w", encoding="utf-8", newline="\n") as f:
        json.dump(point_decimals(result) if args.lang == "en" else result, f, ensure_ascii=False, indent=1)
        f.write("\n")
    print(f"ADMIS : {args.out}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
