#!/usr/bin/env python3
"""Contrôle mécanique des cellules de code traduites (#35372, étape 2).

Un modèle peut traduire un commentaire ou une chaîne affichée ; il ne doit
jamais changer la logique, les noms, les clés de données, les directives
d'import ni les chaînes non affichées. Ce module le vérifie sans réseau :

  - Python : ``ast.parse`` des deux côtés, arbre normalisé identique (docstrings
    retirées, chaque constante chaîne remplacée par ``"<str>"``), et constantes
    chaîne byte-identiques hors positions « affichables » ;
  - autres langages : un lexeur qui retire commentaires et chaînes (chaque
    chaîne devient le token ``«S»``, les trous d'interpolation sont re-lexés
    en code), puis lignes directives et nombre de chaînes comparés.

Module feuille : ni réseau, ni clé. La garde moteur l'utilise avant d'écrire
une traduction de cellule ``code`` ; la CLI le rend utilisable sur des
notebooks ou sur le CSV pivot.
"""
from __future__ import annotations

import argparse
import ast
import copy
import csv
import json
import os
import re
import sys

# Appels dont les arguments sont affichés à l'utilisateur : seuls leurs
# arguments positionnels (ou mots-clés msg/message/text/file) peuvent changer.
# Le nom lu est le dernier maillon : ``logging.info`` et ``console.print``
# comptent autant que ``print``.
DISPLAY_FUNCTIONS = frozenset({
    "print", "display", "print_html", "log", "info", "debug", "warning",
    "error", "write", "warn",
})
DISPLAY_KEYWORDS = frozenset({"msg", "message", "text", "file"})
STRING_TOKEN = "«S»"

_DIRECTIVE_PREFIXES = ("#r", "#load", "#i", "#nullable", "#!")


# ----------------------------------------------------------------------------
# Python
# ----------------------------------------------------------------------------
def _is_docstring(node: ast.AST) -> bool:
    """Vrai si ``node`` est une docstring (``Expr`` d'une constante chaîne)."""
    return (isinstance(node, ast.Expr) and isinstance(node.value, ast.Constant)
            and isinstance(node.value.value, str))


def _remove_docstrings(tree: ast.AST) -> None:
    """Retire la première instruction ``Expr``->``Constant[str]`` de chaque corps."""
    for node in ast.walk(tree):
        if isinstance(node, (ast.Module, ast.FunctionDef, ast.AsyncFunctionDef,
                             ast.ClassDef)):
            if node.body and _is_docstring(node.body[0]):
                node.body = node.body[1:]


def _blank_string_constants(tree: ast.AST) -> None:
    """Remplace chaque ``Constant[str]`` par ``Constant("<str>")``."""
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, str):
            node.value = "<str>"


def _normalized_dump(source: str) -> str:
    """Dérive l'arbre normalisé d'une source Python et le sérialise."""
    tree = copy.deepcopy(ast.parse(source))
    _remove_docstrings(tree)
    _blank_string_constants(tree)
    return ast.dump(tree, include_attributes=False)


def _walk_ordered(node: ast.AST):
    """Parcours déterministe : le nœud, puis ses enfants dans l'ordre des champs."""
    yield node
    for child in ast.iter_child_nodes(node):
        yield from _walk_ordered(child)


def _string_constants(tree: ast.AST) -> list[ast.Constant]:
    """Toutes les constantes chaîne, dans l'ordre de parcours déterministe."""
    return [n for n in _walk_ordered(tree)
            if isinstance(n, ast.Constant) and isinstance(n.value, str)]


def _call_name(node: ast.Call) -> str | None:
    """Dernier maillon du nom de la fonction appelée, ou ``None``."""
    func = node.func
    if isinstance(func, ast.Name):
        return func.id
    if isinstance(func, ast.Attribute):
        return func.attr
    return None


def _mark_displayable(node: ast.AST, displayable: set[int]) -> None:
    """Marque les constantes chaîne des arguments affichables d'un appel.

    Dans une f-string, seuls les ``Constant[str]`` directement dans
    ``JoinedStr.values`` (le texte autour des trous) sont affichables ; tout
    le sous-arbre ``FormattedValue`` (trous, spécifications de format,
    f-strings imbriquées) reste non affichable.
    """
    if isinstance(node, ast.JoinedStr):
        for value in node.values:
            if isinstance(value, ast.Constant) and isinstance(value.value, str):
                displayable.add(id(value))
        return
    if isinstance(node, ast.Constant) and isinstance(node.value, str):
        displayable.add(id(node))


def _displayable_string_ids(tree: ast.AST) -> set[int]:
    """Identités des constantes chaîne traduisibles : docstrings et arguments
    affichables des appels de ``DISPLAY_FUNCTIONS``."""
    displayable: set[int] = set()
    for node in _walk_ordered(tree):
        if isinstance(node, (ast.Module, ast.FunctionDef, ast.AsyncFunctionDef,
                             ast.ClassDef)) and node.body and _is_docstring(node.body[0]):
            displayable.add(id(node.body[0].value))
    for node in ast.walk(tree):
        if not isinstance(node, ast.Call) or _call_name(node) not in DISPLAY_FUNCTIONS:
            continue
        for arg in node.args:
            _mark_displayable(arg, displayable)
        for keyword in node.keywords:
            if keyword.arg in DISPLAY_KEYWORDS:
                _mark_displayable(keyword.value, displayable)
    return displayable


def python_check(src_before: str, src_after: str) -> tuple[bool, list[str]]:
    """Vérifie une cellule Python : même arbre hors commentaires et chaînes.

    Deux moitiés : (1) les arbres normalisés (docstrings retirées, constantes
    chaîne blanchies) doivent être identiques ; (2) chaque constante chaîne
    doit être byte-identique, sauf en position affichable (docstring, ou
    argument d'un appel d'affichage).
    """
    try:
        tree_before = ast.parse(src_before)
    except SyntaxError as exc:
        return False, [f"syntax-error: source avant : {exc}"]
    try:
        tree_after = ast.parse(src_after)
    except SyntaxError as exc:
        return False, [f"syntax-error: source reçue : {exc}"]

    errors: list[str] = []
    if _normalized_dump(src_before) != _normalized_dump(src_after):
        errors.append("ast-drift: les arbres normalisés (hors commentaires et "
                      "chaînes) diffèrent")

    before_strs = _string_constants(tree_before)
    after_strs = _string_constants(tree_after)
    if len(before_strs) != len(after_strs):
        errors.append(f"string count drift: avant={len(before_strs)} "
                      f"reçu={len(after_strs)}")
    displayable = _displayable_string_ids(tree_before)
    for index, (before, after) in enumerate(zip(before_strs, after_strs)):
        if before.value != after.value and id(before) not in displayable:
            errors.append(
                f"string drift at string #{index} "
                f"(ligne {before.lineno}, colonne {before.col_offset}) : "
                f"avant={before.value!r} reçu={after.value!r}")
    return not errors, errors


# ----------------------------------------------------------------------------
# Lexeur non-Python
# ----------------------------------------------------------------------------
class _Lexer:
    """Retire commentaires et chaînes d'une source, en conservant le code.

    Chaque chaîne devient un token ``«S»`` ; les trous d'interpolation
    ``{...}`` sont re-lexés comme du code (et les accolades doublées sont
    des accolades littérales, donc pas des trous).
    """

    def __init__(self, lang: str, code: str):
        self.lang = lang
        self.code = code
        self.pos = 0
        self.out: list[str] = []

    def run(self) -> str:
        self._scan_code(in_hole=False)
        return re.sub(r"\s+", " ", "".join(self.out)).strip()

    # -- boucle principale -------------------------------------------------
    def _scan_code(self, in_hole: bool) -> None:
        """Recopie le code ; dans un trou, s'arrête à l'accolade de fermeture
        de profondeur 0 (qui n'est pas recopiée par cette fonction)."""
        depth = 0
        while self.pos < len(self.code):
            ch = self.code[self.pos]
            if in_hole and ch == "{":
                depth += 1
                self.out.append(ch)
                self.pos += 1
                continue
            if in_hole and ch == "}":
                if depth == 0:
                    return
                depth -= 1
                self.out.append(ch)
                self.pos += 1
                continue
            if self._try_line_comment():
                continue
            if self._try_block_comment():
                continue
            if self._try_string():
                continue
            if self.lang in ("csharp", "rust") and self._try_char_literal():
                continue
            self.out.append(ch)
            self.pos += 1

    # -- commentaires --------------------------------------------------------
    def _try_line_comment(self) -> bool:
        if self.lang == "lean":
            if self.code.startswith("--", self.pos):
                self._skip_to_eol()
                return True
            return False
        if self.code.startswith("//", self.pos):
            self._skip_to_eol()
            return True
        return False

    def _skip_to_eol(self) -> None:
        while self.pos < len(self.code) and self.code[self.pos] not in "\r\n":
            self.pos += 1
        self.out.append(" ")

    def _try_block_comment(self) -> bool:
        nested = self.lang in ("rust", "lean")
        if self.code.startswith("/*", self.pos) or (
                self.lang == "lean" and self.code.startswith("/-", self.pos)):
            closing = "-/" if self.lang == "lean" else "*/"
            depth = 1
            self.pos += 2
            while self.pos < len(self.code) and depth:
                if self.code.startswith("/*", self.pos) or (
                        self.lang == "lean" and self.code.startswith("/-", self.pos)):
                    depth += 1 if nested else 0
                    self.pos += 2
                    continue
                if self.code.startswith(closing, self.pos):
                    depth -= 1
                    self.pos += 2
                    continue
                self.pos += 1
            self.out.append(" ")
            return True
        return False

    # -- caractères (csharp, rust) -------------------------------------------
    def _try_char_literal(self) -> bool:
        """Lit ``'x'`` / ``'\\n'`` ; en rust, un lifetime ``'a`` n'est pas un
        caractère et n'est pas consommé (l'apostrophe reste du code)."""
        code = self.code
        if code[self.pos] != "'" or self.pos + 1 >= len(code):
            return False
        nxt = code[self.pos + 1]
        if nxt == "\\":
            end = self.pos + 2
            while end < len(code) and code[end] != "'":
                end += 1
            if end < len(code) and end > self.pos + 2:
                self.out.append(code[self.pos:end + 1])
                self.pos = end + 1
                return True
            return False
        if self.pos + 2 < len(code) and code[self.pos + 2] == "'":
            self.out.append(code[self.pos:self.pos + 3])
            self.pos += 3
            return True
        return False

    # -- chaînes ---------------------------------------------------------------
    def _try_string(self) -> bool:
        """Détecte et consomme une chaîne ; retourne Vrai si c'en est une."""
        match = self._string_prefix()
        if match is None:
            return False
        _prefix, interpolated, verbatim, hashes = match
        self.out.append(STRING_TOKEN)
        self.pos += len(_prefix) + 1 + hashes
        self._scan_string_body(interpolated, verbatim, hashes)
        return True

    def _string_prefix(self) -> tuple[str, bool, bool, int] | None:
        """Préfixe de chaîne à ``self.pos`` : (préfixe, interpolée, verbatim,
        nombre de ``#`` du délimiteur rust), ou ``None``."""
        code, pos = self.code, self.pos
        if self.lang == "csharp":
            if code.startswith(('$@"', '@$"'), pos):
                return code[pos:pos + 2], True, True, 0
            if code.startswith('@"', pos):
                return "@", False, True, 0
            if code.startswith('$"', pos):
                return "$", True, False, 0
            if code.startswith('"', pos):
                return "", False, False, 0
            return None
        if self.lang == "rust":
            match = re.match(r'(br|b|r)?(#+)?"', code[pos:])
            if not match:
                return None
            prefix = match.group(1) or ""
            hashes = len(match.group(2) or "")
            if prefix in ("r", "br"):
                return match.group(0)[:-1 - hashes], False, True, hashes
            if prefix in ("b", ""):
                return prefix, False, False, hashes
            return None
        if self.lang == "lean":
            if code.startswith(('s!"', 'f!"'), pos):
                return code[pos:pos + 2], True, False, 0
            if code.startswith('r!"', pos):
                return "r!", False, False, 0
            if code.startswith('"', pos):
                return "", False, False, 0
            return None
        if code.startswith('"', pos):
            return "", False, False, 0
        return None

    def _scan_string_body(self, interpolated: bool, verbatim: bool,
                          hashes: int) -> None:
        """Saute le corps d'une chaîne déjà ouverte, en re-lexant les trous."""
        code = self.code
        closing = '"' + "#" * hashes
        while self.pos < len(code):
            ch = code[self.pos]
            if interpolated and ch == "{":
                if code.startswith("{{", self.pos):
                    self.pos += 2
                    continue
                self.out.append("{")
                self.pos += 1
                self._scan_code(in_hole=True)
                if self.pos < len(code) and code[self.pos] == "}":
                    self.out.append("}")
                    self.pos += 1
                continue
            if interpolated and ch == "}" and code.startswith("}}", self.pos):
                self.pos += 2
                continue
            if ch == "\\" and not verbatim:
                self.pos += 2
                continue
            if verbatim and code.startswith('""', self.pos):
                self.pos += 2
                continue
            if code.startswith(closing, self.pos):
                self.pos += len(closing)
                return
            self.pos += 1
        # Chaîne non fermée : on arrive en fin de source, rien d'autre à faire.


def strip_comments_and_strings(lang: str, code: str) -> str:
    """Retire commentaires et chaînes ; chaque chaîne devient ``«S»``.

    Les trous d'interpolation sont re-scannés en code. Le résultat est
    normalisé : les runs de blancs deviennent un espace, les bords sont coupés.
    Langages inconnus : ``generic`` (``//``, ``/* */``, ``"..."`` seulement).
    """
    return _Lexer(lang, code).run()


def _directive_lines(code: str) -> list[str]:
    """Lignes byte-identiques attendues : directives et lignes import/open."""
    kept = []
    for line in code.splitlines():
        stripped = line.lstrip()
        if stripped.startswith(_DIRECTIVE_PREFIXES):
            kept.append(line)
        elif stripped in ("import", "open") or re.match(r"(import|open)\s+\S", stripped):
            kept.append(line)
    return kept


def other_check(lang: str, before: str, after: str) -> tuple[bool, list[str]]:
    """Vérifie une cellule non-Python : code hors commentaires/chaînes égal.

    En plus de la comparaison normalisée, les lignes directives et les lignes
    ``import``/``open`` doivent être byte-identiques ligne à ligne, et le
    nombre de tokens ``«S»`` doit être égal.
    """
    stripped_before = strip_comments_and_strings(lang, before)
    stripped_after = strip_comments_and_strings(lang, after)
    errors: list[str] = []
    if stripped_before != stripped_after:
        errors.append("stripped drift: le code hors commentaires et chaînes "
                      "diffère (avant: " + repr(stripped_before)[:120] + " ; "
                      "reçu: " + repr(stripped_after)[:120] + ")")
    directives_before = _directive_lines(before)
    directives_after = _directive_lines(after)
    if directives_before != directives_after:
        errors.append(f"directive drift: lignes directives avant={directives_before!r} "
                      f"reçu={directives_after!r}")
    count_before = stripped_before.count(STRING_TOKEN)
    count_after = stripped_after.count(STRING_TOKEN)
    if count_before != count_after:
        errors.append(f"string count drift: avant={count_before} reçu={count_after}")
    return not errors, errors


def compare_code_cell(lang: str, before: str, after: str) -> tuple[bool, list[str]]:
    """Point d'entrée unique : ``python_check`` pour Python, sinon ``other_check``."""
    if lang == "python":
        return python_check(before, after)
    return other_check(lang, before, after)


def language_from_notebook(notebook_path: str) -> str | None:
    """Langue d'une cellule déduite du suffixe de famille du carnet.

    Le radical du nom de fichier (``os.path.basename``, sans ``.ipynb``) se
    termine par ``-<famille>`` : ``python``, ``csharp``, ``rust`` ou ``lean``
    (insensible à la casse). Ce suffixe couvre la quasi-totalité du corpus
    (27 275 lignes sur 28 644 mesurées) et prime sur toute détection
    heuristique du texte. Renvoie ``None`` pour les carnets sans suffixe
    reconnu (``scratch``, ``Recommenders``, ``Scratch``, ``RDF.Net``…) : le
    garde moteur replie alors sur ``detect_code_language``.
    """
    stem = os.path.basename(notebook_path)
    if stem.lower().endswith(".ipynb"):
        stem = stem[: -len(".ipynb")]
    if "-" not in stem:
        return None
    suffix = stem.rsplit("-", 1)[-1].lower()
    return suffix if suffix in ("python", "csharp", "rust", "lean") else None


def detect_code_language(text: str) -> str:
    """Heuristique prudente de langage d'une cellule de code.

    Repli pour les carnets sans suffixe de famille reconnu (voir
    ``language_from_notebook``). Ordre : C# ancré en début de ligne
    (``#r "nuget:``, ``using X;``) ; Rust ancré (``fn``/``impl`` en début de
    ligne, ``let mut``) ; ``ast.parse`` réussi -> Python (avant le Lean) ;
    Lean (``theorem``/``lemma`` en début de ligne, ou ligne ``import`` +
    ligne ``open`` sans parenthèse) ; sinon ``generic``. Le doute retombe
    sur ``generic``.
    """
    if re.search(r'^\s*#r\s+"nuget:', text, re.MULTILINE) \
            or re.search(r"^\s*using\s+[\w.]+\s*;", text, re.MULTILINE):
        return "csharp"
    if re.search(r"^\s*(?:pub\s+)?fn\s+\w+", text, re.MULTILINE) \
            or re.search(r"\blet\s+mut\b", text) \
            or re.search(r"^\s*(?:pub\s+)?impl\b", text, re.MULTILINE):
        return "rust"
    try:
        ast.parse(text)
    except SyntaxError:
        pass
    else:
        return "python"
    if re.search(r"^\s*(?:theorem|lemma)\s", text, re.MULTILINE):
        return "lean"
    has_import = bool(re.search(r"^\s*import\s+\S", text, re.MULTILINE))
    has_open = bool(re.search(r"^\s*open\s+\S", text, re.MULTILINE))
    if has_import and has_open and "open(" not in text:
        return "lean"
    return "generic"


# ----------------------------------------------------------------------------
# CLI
# ----------------------------------------------------------------------------
def _cell_text(cell: dict) -> str:
    """Texte source d'une cellule notebook (liste ou chaîne)."""
    source = cell.get("source", "")
    return "".join(source) if isinstance(source, list) else str(source)


def _language_from_kernelspec(notebook: dict) -> str | None:
    """Langue du kernelspec, mappée sur les langages connus, sinon ``None``."""
    kernelspec = notebook.get("metadata", {}).get("kernelspec", {})
    for key in ("language", "name"):
        value = str(kernelspec.get(key, "")).lower()
        if value in ("python", "csharp", "rust", "lean"):
            return value
    return None


def _check_notebook_pair(before_path: str, after_path: str) -> list[dict] | None:
    """Compare les cellules code de deux notebooks ; ``None`` si entrée invalide."""
    try:
        with open(before_path, encoding="utf-8") as handle:
            before_nb = json.load(handle)
        with open(after_path, encoding="utf-8") as handle:
            after_nb = json.load(handle)
    except (OSError, json.JSONDecodeError) as exc:
        print(f"[erreur] lecture des notebooks : {exc}", file=sys.stderr)
        return None
    if not isinstance(before_nb, dict) or not isinstance(after_nb, dict):
        print("[erreur] un des fichiers n'est pas un notebook JSON", file=sys.stderr)
        return None
    language = _language_from_kernelspec(before_nb) or _language_from_kernelspec(after_nb)
    after_cells = after_nb.get("cells", [])
    by_id = {cell.get("id"): cell for cell in after_cells if cell.get("id")}
    results: list[dict] = []
    for index, cell in enumerate(before_nb.get("cells", [])):
        if cell.get("cell_type") != "code":
            continue
        paired = by_id.get(cell.get("id"))
        if paired is None and index < len(after_cells) \
                and after_cells[index].get("cell_type") == "code":
            paired = after_cells[index]
        label = f"cellule {index} ({cell.get('id') or 'sans id'})"
        if paired is None:
            results.append({"cell": label, "ok": False,
                            "errors": ["missing: cellule appariée absente"]})
            continue
        lang = language or detect_code_language(_cell_text(cell))
        ok, errors = compare_code_cell(lang, _cell_text(cell), _cell_text(paired))
        results.append({"cell": label, "ok": ok, "errors": errors})
    return results


def _check_csv(pivot_path: str, lang: str, to_lang: str) -> list[dict] | None:
    """Compare ``text_fr`` et ``text_<to_lang>`` des lignes code du pivot CSV."""
    try:
        with open(pivot_path, encoding="utf-8-sig", newline="") as handle:
            rows = list(csv.DictReader(handle))
    except OSError as exc:
        print(f"[erreur] lecture du CSV : {exc}", file=sys.stderr)
        return None
    if not rows or f"text_{to_lang}" not in (rows[0] or {}):
        print(f"[erreur] colonne text_{to_lang} absente du CSV", file=sys.stderr)
        return None
    results: list[dict] = []
    for index, row in enumerate(rows):
        if row.get("cell_type", "").strip() != "code":
            continue
        effective = detect_code_language(row.get("text_fr", "")) if lang == "auto" else lang
        ok, errors = compare_code_cell(effective, row.get("text_fr", ""),
                                       row.get(f"text_{to_lang}", ""))
        results.append({"cell": f"ligne {index} "
                                f"({row.get('notebook', '')} {row.get('cell_id', '')})",
                        "ok": ok, "errors": errors})
    return results


def main(argv: list[str] | None = None) -> int:
    """Point d'entrée CLI : 0 si tout est OK, 1 sinon, 2 si usage/entrée invalide."""
    parser = argparse.ArgumentParser(
        description="Contrôle mécanique de cellules de code traduites.")
    notebook_group = parser.add_mutually_exclusive_group()
    notebook_group.add_argument("--before", help="notebook source (.ipynb)")
    notebook_group.add_argument("--csv", help="CSV pivot du moteur T3")
    parser.add_argument("--after", help="notebook traduit (.ipynb)")
    parser.add_argument("--lang", default="auto",
                        choices=("python", "csharp", "rust", "lean", "auto"),
                        help="langage des lignes code du CSV (défaut : auto)")
    parser.add_argument("--to", default="en", help="langue cible du CSV (défaut : en)")
    parser.add_argument("--json", action="store_true", help="sortie JSON")
    args = parser.parse_args(argv)

    if args.before or args.after:
        if not (args.before and args.after):
            parser.error("--before et --after vont ensemble")
        results = _check_notebook_pair(args.before, args.after)
    elif args.csv:
        results = _check_csv(args.csv, args.lang, args.to)
    else:
        parser.error("indiquer --before/--after ou --csv")
    if results is None:
        return 2
    if args.json:
        print(json.dumps({"ok": all(r["ok"] for r in results), "results": results},
                         ensure_ascii=False, indent=2))
    else:
        for result in results:
            if not result["ok"]:
                print(f"KO {result['cell']} : {result['errors'][0] if result['errors'] else 'inconnu'}")
    return 0 if all(r["ok"] for r in results) else 1


if __name__ == "__main__":
    sys.exit(main())
