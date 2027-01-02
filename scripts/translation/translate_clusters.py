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
imprimés, commentaires courts), que toutes les grappes reçoivent. Le modèle rend, pour chaque cellule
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
Durées, débits, dates et versions peuvent bouger, tant que la prose ne les cite pas.

Le carnet rendu porte l'empreinte du carnet français dont il vient
(`metadata.coursia.translation`). Relancer la commande ne coûte rien tant que le
français n'a pas changé. S'il a changé, `--memory FRANCAIS TRADUIT` donne la version d'avant et sa
traduction : cellule déplacée, zéro appel ; cellule modifiée, seul le diff part (`cluster_memory`).

Une dernière passe (`cluster_words`) redemande, avec leur voisinage, les mots restés
identiques dans les deux langues : elle sépare le mot français oublié du mot que
l'anglais partage. `--last-words` ne fait que cette passe, sur un carnet déjà traduit,
dont les cellules répondent encore une à une à celles du français. Le carnet n'est
réexécuté que si un mot change dans le code ; un mot de prose seule ne change pas les sorties.

Usage ::

    ANTHROPIC_API_KEY=... python scripts/translation/translate_clusters.py \\
        --notebook X.ipynb --lang en --out dossier/X.ipynb --max-cost-usd 1
"""
from __future__ import annotations

import argparse
import ast
import copy
import hashlib
import json
import os
import re
import sys
from collections import Counter

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

import anthropic_provider as ap  # noqa: E402
import check_code_translation as cct  # noqa: E402
from cluster_cells import _VOLATILE, output_of, steady, text_of  # noqa: E402
from cluster_code import ONE_WORD, code_problems, comments_of, frozen, shown_ids, sought_ids  # noqa: E402
from cluster_french import backwards, bare, free_words, french_left, french_words, identifiers  # noqa: E402
from cluster_memory import TERM_WORDS, Memory, load_csv, load_pair, recall  # noqa: E402
from cluster_numbers import number_gaps, prints_other_numbers  # noqa: E402
from cluster_prompts import PAIRS_TOOL, REVIEW, REVISE, REVISE_TOOL, RULES, SEED, SYSTEM, TOOL, WORDS, WORDS_TOOL  # noqa: E402
from cluster_repairs import english_quotes, harmonize, restore_names  # noqa: E402
from cluster_words import last_words  # noqa: E402
from translate_prompts import LANG_NAMES  # noqa: E402

CLUSTER_CHARS = 12_000
OUTPUT_CHARS = 4_000
MAX_TOKENS = 32_000
REFUSALS = 2
PIECES = 40  # morceaux par question
# Écarts de jugement : le traducteur qui maintient sa réponse ``REFUSALS`` fois a le dernier mot,
# et le journal le signale. La structure, les nombres et l'exécution n'en font jamais partie.
SHARED = "title or comment: the shared term for"
IN_BLOCK = "French left in a code block:"
ANNOUNCED = "expected output and real output differ:"
QUOTED = "nothing prints this quote, keep it only if it names something in the code:"
JUDGED = (SHARED, ONE_WORD, IN_BLOCK, ANNOUNCED, QUOTED)
NO_OUTPUT = "expected_output is missing:"  # une cellule reprise d'une mémoire n'en annonce pas

_NAME = re.compile(r"[A-Z][A-Za-z]+(?:-[A-Z][A-Za-z]+)*-\d+[a-z]?(?!\w)")  # un carnet : « Search-02 »
_SPAN = re.compile(r"(?<!`)`([^`\n]+)`(?!`)")
_LINK = re.compile(r"\]\(([^)\s]+)\)")
_DATA_FILE = re.compile(r"\.(?:csv|tsv|json|jsonl|txt|ttl|nt|rdf|owl|xml|ya?ml)$", re.I)


# ---------------------------------------------------------------- lecture
def not_python(cells: list[dict]) -> list[str]:
    """Cellules de code que `ast` ne lit pas : commandes magiques, autre langage."""
    found = []
    for cell in cells:
        try:
            ast.parse(text_of(cell) if cell["cell_type"] == "code" else "")
        except SyntaxError:
            found.append(cell["id"])
    return found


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


def comes_from(path: str, french: list[dict], origin: dict) -> bool:
    """Vrai si le carnet traduit vient de ce carnet français, cellule pour cellule.

    L'empreinte seule ne suffit pas : elle dit de quel français vient la traduction,
    pas qu'une cellule du traduit a été retirée, ajoutée ou déplacée depuis.
    """
    if origin_of(path) != origin:
        return False
    with open(path, encoding="utf-8") as f:
        done = json.load(f)["cells"]
    return [(c.get("id"), c["cell_type"]) for c in done] == [(c["id"], c["cell_type"]) for c in french]


def drifted(committed: list[dict], rerun: list[dict]) -> dict[str, list[str]]:
    """Cellules dont la réexécution française s'écarte des sorties du dépôt.

    Une durée, un débit, une date ou une version peut bouger, sauf si la prose la cite :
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


def build_clusters(cells: list[dict], limit: int = CLUSTER_CHARS, done: set[str] = frozenset()) -> list[list[int]]:
    """Indices des cellules, groupés sans jamais séparer un code de sa lecture.

    Une unité va jusqu'à la première cellule de texte qui suit du code ; les
    unités voisines sont réunies tant que la grappe reste sous ``limit``. Une
    unité dont toutes les cellules sont dans ``done`` reste seule : rien à envoyer.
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
    clusters, size, last = [], 0, False
    for unit in units:
        weight = sum(len(text_of(cells[i])) + len(output_of(cells[i])[:OUTPUT_CHARS]) for i in unit)
        new = any(cells[i]["id"] not in done for i in unit)
        if clusters and new and last and size + weight <= limit:
            clusters[-1].extend(unit)
            size += weight
        else:
            clusters.append(list(unit))
            size = weight
        last = new
    return clusters


def halves(idx: list[int], cells: list[dict], answer: dict[str, dict]) -> list[list[int]]:
    """Une grappe, ou ses deux moitiés quand le modèle n'en a rien rendu : sa réponse était trop longue."""
    if any(cells[i]["id"] in answer for i in idx):
        return [idx]
    parts = build_clusters([cells[i] for i in idx], 0)  # une unité par morceau, code et lecture ensemble
    middle = sum(len(p) for p in parts[:len(parts) // 2])
    return [idx[:middle], idx[middle:]] if middle else [idx]


# ---------------------------------------------------------------- appel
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
    """Les cinq questions posées au modèle, sous un seul compteur de dépense."""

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

    def _pairs(self, rules: str, texts: list[str] | dict[str, str], tool: dict = PAIRS_TOOL) -> dict[str, str]:
        rows = records(self._ask(rules, texts, tool), "pairs") if texts else []
        return {p["fr"]: p["to"] for p in rows if p.get("fr") and p.get("to") and bare(p["fr"]) != bare(p["to"])
                and p.get("language", "French") == "French"}

    def seed(self, texts: list[str]) -> dict[str, str]:
        """Vocabulaire commun du carnet."""
        return self._pairs(SEED, texts)

    def review(self, texts: list[str]) -> dict[str, str]:
        """Parmi des textes traduits, ceux qui sont encore en français."""
        return {fr: to for fr, to in self._pairs(REVIEW, texts).items() if fr in texts}

    def words(self, seen: dict[str, str]) -> dict[str, str]:
        """Parmi des expressions restées telles quelles, montrées dans leur ligne, celles qui sont françaises et leur traduction."""
        return self._pairs(WORDS, seen, WORDS_TOOL)

    def revise(self, asked: dict[str, dict], glossary: dict[str, str]) -> dict[str, str]:
        """Morceaux changés depuis une traduction antérieure, et leur texte d'aujourd'hui."""
        rows, out = list(asked.values()), {}
        for i in range(0, len(rows), PIECES):
            text = json.dumps(rows[i:i + PIECES], ensure_ascii=False).lower()
            terms_ = {fr: to for fr, to in glossary.items() if fr.lower() in text}
            got = records(self._ask(REVISE, {"glossary": terms_, "pieces": rows[i:i + PIECES]}, REVISE_TOOL), "pieces")
            out |= {str(r["id"]): english_quotes(str(r["text"])) for r in got if r.get("id") in asked and r.get("text")}
        return out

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
    lost, added = number_gaps(before, after)
    if lost or added:
        out.append(f"numbers changed: only in French {lost[:6]}, only in the translation {added[:6]}; write the "
                   "numbers of the French text, with the same digits")
    for name, rx in (("headings", r"(?m)^#{1,6} "), ("table rows", r"(?m)^\|"), ("list items", r"(?m)^\s*(?:[-*]|\d{1,2}\.) ")):
        if len(re.findall(rx, before)) != len(re.findall(rx, after)):
            out.append(f"{name}: count changed")
    return out


def texts_of(cell: dict, free: set[str] = frozenset()) -> list[str]:
    """Textes courts d'une cellule qu'un lecteur voit : chaînes et commentaires, titres, libellés, en-têtes."""
    src = text_of(cell)
    if cell["cell_type"] == "code":
        tree = ast.parse(src)
        shown = shown_ids(tree, free)
        found = [c.value for c in cct._string_constants(tree) if not frozen(c, shown)] + comments_of(src)
    else:
        found = re.findall(r"(?m)^#{1,6} +(.+)$", src) + re.findall(r"(?<!!)\[([^\]]+)\]\(", src)
        found += [c.strip() for row in re.findall(r"(?m)^\|(.+)\|\s*$", src) for c in row.split("|")]
    return [t for t in found if re.search(r"[^\W\d_]{3}", _SPAN.sub("", t)) or french_words(t)]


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


def without(text: str, kept: set[str]) -> str:
    """``text`` sans les textes français qu'il doit garder."""
    for known in sorted(kept, key=len, reverse=True):
        text = text.replace(known, "")
    return text


def computed_texts(french: list[dict], translated: list[dict], free: set[str] = frozenset()) -> set[str]:
    """Textes rangés dans une liste ou un dictionnaire et traduits, avant le premier nombre imprimé qui change.

    Un corpus d'entraînement, des documents à classer : le code compte leurs
    mots, et les traduire change les résultats que les lectures commentent. Un
    code abîmé change aussi les nombres : il se répare d'abord. En erreur, il
    cherchait peut-être un texte traduit dans un fichier resté français.
    """
    found: set[str] = set()
    for a, b in zip(french, translated):
        if a["cell_type"] != "code":
            continue
        trees = ast.parse(text_of(a)), ast.parse(text_of(b))
        if cct._normalized_dump(text_of(a)) != cct._normalized_dump(text_of(b)):
            return set()
        if any(o.get("output_type") == "error" for o in b.get("outputs", [])):
            sought = sought_ids(trees[0])
            return {x.value for x, y in zip(*map(cct._string_constants, trees)) if id(x) in sought and x.value != y.value}
        shown = shown_ids(trees[0])
        held = {id(c) for n in ast.walk(trees[0]) if isinstance(n, (ast.List, ast.Tuple, ast.Set, ast.Dict))
                for c in ast.walk(n) if isinstance(c, ast.Constant)}
        found |= {x.value for x, y in zip(*map(cct._string_constants, trees))
                  if id(x) in held and x.value != y.value
                  and (x.value in free or id(x) not in shown and " " in x.value.strip())}
        if prints_other_numbers(output_of(a), output_of(b)):
            return found
    return set()


def frozen_words(cells: list[dict], free: set[str] = frozenset()) -> set[str]:
    """Mots que le code garde en français : clés et valeurs d'un seul mot. Un texte peut les citer."""
    found: set[str] = set()
    for cell in cells:
        if cell["cell_type"] == "code":
            tree = ast.parse(text_of(cell))
            shown = shown_ids(tree, free)
            found |= {w for c in cct._string_constants(tree) if frozen(c, shown) for w in words(c.value)}
    return found


def static_problems(cells: list[dict], answer: dict[str, dict], glossary: dict[str, str],
                    computed: set[str] = frozenset(), free: set[str] = frozenset(),
                    settled: dict[tuple[str, bool], str] | None = None) -> dict[str, list[str]]:
    """Contrôles sans exécution, par identifiant de cellule."""
    found: dict[str, list[str]] = {}
    pairs: dict[tuple[str, bool], str] = dict(settled or {})
    for cell in cells:
        cid, src = cell["id"], text_of(cell)
        got = answer.get(cid)
        if got is None or (src.strip() and not got["source"].strip()):
            found[cid] = ["missing cell"]
            continue
        code = cell["cell_type"] == "code"
        issues = code_problems(src, got["source"], pairs, computed, free, settled) if code else \
            markdown_problems(src, got["source"])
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
    seen_fr = ""
    named = "\n".join(text_of(b) for b in translated if b["cell_type"] == "code")
    everywhere = named + "\n" + "\n".join(map(output_of, translated))
    printed: dict[str, str] = {}  # ligne imprimée en français -> même ligne du carnet traduit
    written: list[str] = []  # textes du code traduit : ce qui s'imprime sans y être vient d'un module ou d'un fichier
    for a, b in zip(french, translated):
        issues = []
        if a["cell_type"] == "code":
            errors = [o for o in b.get("outputs", []) if o.get("output_type") == "error"]
            real_fr, real = output_of(a), output_of(b)
            if errors:
                issues.append(f"execution error: {errors[0].get('ename')}: {errors[0].get('evalue')}")
            if other := prints_other_numbers(steady(real_fr), steady(real)):
                issues.append("the printed numbers differ from the French notebook: "
                              + " -> ".join(f"`{x.strip()[:200]}`" for x in other))
            want = Counter(steady(answer[a["id"]].get("expected_output") or "").split())
            have = Counter(steady(real[:OUTPUT_CHARS] if len(real_fr) > OUTPUT_CHARS else real).split())
            if not want and have:
                issues.append(f"{NO_OUTPUT} return it with this cell. "
                              f"The translated code printed:\n{real[:OUTPUT_CHARS]}")
            elif want != have and real.strip() and len(real_fr) <= OUTPUT_CHARS:  # rien d'imprimé, rien à citer
                issues.append(f"{ANNOUNCED} announced only {sorted((want - have))[:8]}, printed only "
                              f"{sorted((have - want))[:8]}. The translated code printed:\n{real[:OUTPUT_CHARS]}")
            written += [n.value for n in cct._string_constants(ast.parse(text_of(b)))]
            issues += [f"French printed: {x!r}" for x in french_left(real, kept)
                       if x not in real_fr or any(t in " ".join(words_of(w)) for w in written for t in triples(x))]
            seen_fr += text_of(a) + "\n" + real_fr + "\n"
            for rows in ((comments_of(text_of(a)), comments_of(text_of(b))), (real_fr.splitlines(), real.splitlines())):
                if len(rows[0]) == len(rows[1]):
                    printed.update(zip(*([x.strip() for x in side] for side in rows)))
        else:
            quoted, now = _SPAN.findall(text_of(a)), _SPAN.findall(text_of(b))
            extra = repeated_spans(text_of(a), text_of(b))
            if len(now) > len(quoted):  # une citation répétée décale les paires : on la retire
                quoted, now = ([x for x in spans if x not in extra] for spans in (quoted, now))
            # Une autre différence de nombre est nommée par `markdown_problems`.
            for x, y in zip(quoted, now) if len(quoted) == len(now) else ():
                if quotes(x, seen_fr) and y not in everywhere:
                    line = next((t for f, t in printed.items() if quotes(x.lstrip("# "), f)), "")
                    issues.append((f"{QUOTED} " if words(y) <= words(named) else "")
                                  + f"the reading quotes `{y}` (French `{x}`), absent from the translated code and outputs"
                                  + (f"; that line now reads `{line}`: quote it exactly" if line else ""))
        if issues:
            found[a["id"]] = issues
    return found


def quotes(quote: str, text: str) -> bool:
    """Vrai si ``text`` contient la citation en entier : ``q`` n'est pas dans « que »."""
    return bool(quote) and re.search(rf"(?<!\w){re.escape(quote)}(?!\w)", text) is not None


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
                 data: set[str] = frozenset(), refused: Counter | None = None,
                 free: set[str] = frozenset()) -> dict[str, list[str]]:
    """Textes courts de la traduction que la relecture juge encore français, ou qui portent un mot français.

    ``known`` garde les verdicts d'une passe à l'autre. Trois cas ne sont pas des
    écarts : les mots à changer viennent tous des données lues, la relecture
    propose du français, ou le traducteur a maintenu le texte deux fois
    (``refused``), ce que le rapport signale.
    """
    refused = Counter() if refused is None else refused
    shorts = {c["id"]: list(dict.fromkeys(texts_of({**c, "source": answer[c["id"]]["source"]}, free))) for c in cells}
    texts = {t for kept in shorts.values() for t in kept}
    data = data | {n for c in cells if c["cell_type"] == "markdown" for n in notebook_names(text_of(c))}
    refused.update(t for t in texts if known.get(t))
    asked = sorted(texts - set(known))
    verdicts = review(asked)
    french = {bare(t) for c in cells for t in texts_of(c, free)}
    named = identifiers(cells)
    known.update({t: None if words(t) - words(verdicts.get(t, t)) <= data or backwards(t, verdicts[t], french)
                  else f"translate it in its context, for example {verdicts[t]!r}" for t in asked})
    # La relecture en laisse passer : un mot français dans une ligne anglaise suffit, sauf s'il nomme une variable.
    known.update({t: f"these words are French: {sorted(left)}" for t in asked if not known[t] and t not in verdicts
                  and (left := french_words(t) - data - named)})
    return {cid: issues for cid, kept in shorts.items()
            if (issues := [f"French left: {t[:400]!r}; {known[t]}"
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


def unreadable(issues: list[str]) -> bool:
    """Vrai pour une cellule absente ou un code qui ne se lit pas : rien à exécuter, et rien à garder de la réponse."""
    return any(p.startswith(("missing cell", "the code does not parse")) for p in issues)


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
              log=print, french: dict | None = None, memory: Memory | None = None) -> tuple[dict | None, dict[str, list[str]], dict]:
    """Traduit, contrôle, exécute, et renvoie au modèle les grappes en défaut.

    ``model`` répond à ``seed``, ``cluster`` et ``review`` ; ``run(carnet)`` rend
    le carnet exécuté ; ``data`` porte les mots des fichiers lus ; ``french`` est
    le carnet français déjà exécuté ; ``memory`` porte des traductions antérieures,
    et le modèle répond alors aussi à ``revise``. Retourne le carnet ou ``None``, les
    écarts et les réponses.
    """
    cells, memory = nb["cells"], memory or Memory()
    french = french or run(nb)
    free = free_words(cells, "\n".join(output_of(c) for c in french["cells"] if c["cell_type"] == "code"))
    glossary, settled = memory.glossary(texts_of), memory.settled()
    same, revised = recall(memory, cells, free, lambda asked: model.revise(asked, glossary), log) if memory else ({}, {})
    answer: dict[str, dict] = {cid: {"source": text} for cid, text in {**same, **revised}.items()}
    recalled, new = set(answer), [c for c in cells if c["id"] not in answer]
    if 2 * len(new) > len(cells):  # la mémoire ne suffit pas à fixer le vocabulaire
        glossary = {**model.seed(list(dict.fromkeys(t for c in new for t in texts_of(c, free)))), **glossary}
    log(f"[vocabulaire] {len(glossary)} termes")
    data = data | frozen_words(cells, free)
    french_code = {c["id"]: text_of(c) for c in cells if c["cell_type"] == "code"}
    computed: set[str] = set()
    known: dict[str, str | None] = {t: None for _, b in memory.pairs for t in texts_of(b, free)}
    refused: Counter = Counter()
    judged: Counter = Counter()
    found = {c["id"]: ["missing cell"] for c in new} if recalled else {}
    clusters = build_clusters(cells, done=recalled)
    todo = [k for k, idx in enumerate(clusters) if any(cells[i]["id"] not in recalled for i in idx)]
    past: dict[str, list[str]] = {}
    for attempt in range(1, retries + 2):
        for k in todo:
            ids = [cells[i]["id"] for i in clusters[k]]
            got = model.cluster(cluster_payload(french["cells"], clusters[k], glossary),
                                [{"id": c, **answer[c]} for c in ids if c in answer and not unreadable(found.get(c, []))],
                                [f"cell {c}: {p}" for c in ids for p in found.get(c, [])],
                                [f"cell {c}: {p}" for c in ids for p in past.get(c, []) if p not in found.get(c, [])])
            for row in records(got, "cells"):
                # Une correction ne touche que les cellules en défaut : les autres sont acquises.
                if row.get("id") in ids and "source" in row and (not found or row["id"] in found):
                    recalled.discard(row["id"])
                    answer[row["id"]] = {x: english_quotes(str(row[x])) for x in ("source", "expected_output") if x in row}
                    if french_code.get(row["id"]):
                        answer[row["id"]]["source"] = restore_names(french_code[row["id"]], answer[row["id"]]["source"])
            for pair in records(got, "glossary"):
                glossary.setdefault(pair.get("fr", ""), pair.get("to", ""))
        mine = [c for c in cells if c["id"] not in recalled or c["id"] in revised]  # le reste est acquis, sans relecture
        harmonize([(text_of(c), answer[c["id"]]) for c in mine if c["id"] in answer and c["id"] in french_code], computed, free, settled)
        found, result = static_problems(mine, answer, glossary, computed, free, settled), None
        if not any(map(unreadable, found.values())):
            merge(found, untranslated(cells, answer, known, model.review, data, refused, free))
            result = run(assemble(nb, answer))
            more = computed_texts(french["cells"], result["cells"], free) - computed
            if more:
                computed |= more
                known.update(dict.fromkeys(more))
                data = data | {w for t in more for w in words(t)}
                merge(found, static_problems(cells, answer, glossary, computed, free, settled))
            merge(found, execution_problems(french["cells"], result["cells"], answer, computed))
            merge(found, glossary_problems(french["cells"], result["cells"], glossary, data))
        for cid in recalled & set(found):  # le traducteur d'alors a tranché les écarts de jugement
            found[cid] = [i for i in found[cid] if not i.startswith((*JUDGED, NO_OUTPUT))]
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
        clusters = [half for idx in clusters for half in halves(idx, cells, answer)]
        todo = [k for k, idx in enumerate(clusters) if any(cells[i]["id"] in found for i in idx)]
    return None, found, answer


def write(nb: dict, path: str) -> None:
    """Écrit un carnet, fins de ligne Unix."""
    with open(path, "w", encoding="utf-8", newline="\n") as f:
        json.dump(nb, f, ensure_ascii=False, indent=1)
        f.write("\n")


def main(argv: list[str] | None = None) -> int:
    p = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    p.add_argument("--notebook", required=True)
    p.add_argument("--lang", default="en", choices=sorted(LANG_NAMES))
    p.add_argument("--out", required=True, help="carnet traduit, écrit seulement si tout passe")
    p.add_argument("--last-words", action="store_true",
                   help="reprend le carnet déjà traduit, pour ses seuls mots isolés restés en français")
    p.add_argument("--memory", nargs=2, action="append", default=[], metavar=("FRANCAIS", "TRADUIT"),
                   help="carnet français et sa traduction : une cellule connue ou à peine changée n'est pas retraduite")
    p.add_argument("--memory-csv", action="append", default=[], help="CSV de traduction du dépôt, lu comme mémoire")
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
    cwd = os.path.dirname(os.path.abspath(args.notebook))
    if args.last_words:
        if not comes_from(args.out, nb["cells"], origin):
            print(f"SANS OBJET : {args.out} ne vient pas de ce carnet français, cellule pour cellule", file=sys.stderr)
            return 4
        with open(args.out, encoding="utf-8") as f:
            done = json.load(f)
        model = Model(args.lang, args.model, key, args.max_cost_usd, args.spend_file)
        write(last_words(nb["cells"], done, model.words, lambda n: execute(n, cwd, args.kernel)), args.out)
        print(f"[spend] {model.spend['calls']} appels, {model.spend['cost_usd']:.4f} USD\nREPRIS : {args.out}")
        return 0
    if comes_from(args.out, nb["cells"], origin):
        print(f"A JOUR : {args.out} vient déjà de ce carnet français, aucun appel")
        return 0
    french = execute(nb, cwd, args.kernel)
    drift = drifted(nb["cells"], french["cells"])
    if drift:
        print("ECARTE : la réexécution française ne redonne pas les sorties du dépôt, aucun appel\n"
              + "\n".join(f"    {cid}: {issues[0]}" for cid, issues in drift.items()), file=sys.stderr)
        return 4
    memory = Memory()
    for before, after in args.memory:
        with open(before, encoding="utf-8") as f:
            if origin_of(after) != {"lang": args.lang, "source_hash": source_hash(json.load(f)["cells"])}:
                print(f"MEMOIRE REFUSEE : {after} ne vient pas de {before}", file=sys.stderr)
                return 2
        load_pair(memory, before, after)
    for path in args.memory_csv:
        load_csv(memory, path, args.lang)
    model = Model(args.lang, args.model, key, args.max_cost_usd, args.spend_file)
    result, found, answer = translate(nb, model, lambda n: execute(n, cwd, args.kernel), args.retries,
                                      data_words(nb["cells"], cwd), french=french, memory=memory)
    if args.report:
        with open(args.report, "w", encoding="utf-8", newline="\n") as f:
            json.dump({"found": found, "answer": answer, "spend": model.spend}, f, ensure_ascii=False, indent=1)
    print(f"[spend] {model.spend['calls']} appels, {model.spend['cost_usd']:.4f} USD")
    if result is None:
        print(f"REFUSE : {len(found)} cellule(s) en défaut, rien n'est écrit")
        return 1
    try:
        result = last_words(french["cells"], result,
                            lambda seen: model.words({fr: line for fr, line in seen.items() if fr not in memory.told}), lambda n: execute(n, cwd, args.kernel))
    except SystemExit as stop:  # le plafond arrête cette passe de finition, pas la traduction déjà payée
        print(f"[derniers mots] passe non faite : {stop}")
    result["metadata"].setdefault("coursia", {})["translation"] = origin
    write(point_decimals(result) if args.lang == "en" else result, args.out)
    print(f"ADMIS : {args.out}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
