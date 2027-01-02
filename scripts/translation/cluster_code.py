"""Code d'un carnet et de sa traduction : seuls les commentaires et les textes changent (#35372)."""
from __future__ import annotations

import ast
import copy
import difflib
import io
import re
import tokenize
from collections import Counter

import check_code_translation as cct
from cluster_numbers import string_gaps

ONE_WORD = "a key or a single-word value must stay unchanged:"

_WIDTH = re.compile(r"(.?[<>^])\d+([,_]?(?:\.\d+)?[a-zA-Z%]?)")  # « >14, » ou « <12.2% » : seule la largeur varie
_SPEC = re.compile(r"((?:.?[<>^=])?[-+ ]?#?0?)\d+([,_]?(?:\.\d+)?[a-zA-Z%]?)")  # et « 14.4g », dans un trou de f-string
_URL = re.compile(r"\w+://[^\s)>\"']+")
_QUERY = re.compile(r"\b(?:SELECT|PREFIX|CONSTRUCT|ASK)\b")

PLOT_CALLS = frozenset({"title", "suptitle", "set_title", "xlabel", "ylabel", "set_xlabel", "set_ylabel",
                        "set_zlabel", "text", "annotate", "legend", "figtext"})
SEARCHES = frozenset({"startswith", "endswith", "find", "index", "removeprefix", "removesuffix", "partition", "search"})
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


def shown_ids(tree: ast.AST, free: set[str] = frozenset()) -> set[int]:
    """Chaînes affichées : impressions, textes de figures, trous ``f"{'Note':<5}"`` et ``f"{'OUI' if ok else 'NON'}"``.

    ``free`` porte les mots isolés que tout le carnet ne fait qu'afficher.
    """
    shown = cct._displayable_string_ids(tree) | label_ids(tree)
    shown |= {id(c) for c in cct._string_constants(tree) if c.value in free}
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
    Une f-string reçoit un texte, parfois vide, de chaque côté de ses trous :
    ``f"fenêtre {nom}"`` peut devenir ``f"{nom} window"``.
    """

    def visit_FormattedValue(self, node: ast.FormattedValue) -> ast.AST:
        node.value = self.visit(node.value)  # la largeur de colonne reste telle quelle
        return node

    def visit_JoinedStr(self, node: ast.JoinedStr) -> ast.AST:
        self.generic_visit(node)
        parts: list[ast.expr] = []
        for part in [*node.values, None]:
            if not isinstance(part, ast.Constant) and not (parts and isinstance(parts[-1], ast.Constant)):
                parts.append(ast.copy_location(ast.Constant(""), node))
            parts += [part] if part else []
        node.values = parts
        return node

    def visit_BinOp(self, node: ast.BinOp) -> ast.AST:
        self.generic_visit(node)
        if isinstance(node.op, ast.Add) and all(
                isinstance(x, ast.Constant) and isinstance(x.value, str) for x in (node.left, node.right)):
            return ast.copy_location(ast.Constant(node.left.value + node.right.value), node)
        if isinstance(node.op, ast.Mult) and isinstance(node.left, ast.Constant) and isinstance(node.right, ast.Constant) \
                and isinstance(node.left.value, str) and re.fullmatch(r"([-=_*~#.─═])\1*", node.left.value):
            node.right = ast.copy_location(ast.Constant(1), node.right)
        return node


def joined(src: str) -> ast.AST:
    """Arbre de ``src``, textes constants mis bout à bout."""
    return _Joined().visit(ast.parse(src))


def skeleton(tree: ast.AST) -> ast.AST:
    """Le même code, chaînes vidées et documentation retirée."""
    bones = copy.deepcopy(tree)
    cct._remove_docstrings(bones)
    cct._blank_string_constants(bones)
    return bones


def structure_change(left: ast.AST, right: ast.AST) -> str:
    """Premières lignes de code qui changent hors des textes, ou rien."""
    bones = skeleton(left), skeleton(right)
    if ast.dump(bones[0]) == ast.dump(bones[1]):
        return ""
    lines = difflib.unified_diff(*(ast.unparse(b).splitlines() for b in bones), lineterm="", n=0)
    return " ; ".join(x[:200] for x in lines if not x.startswith(("---", "+++", "@@")))[:900]


def code_problems(before: str, after: str, pairs: dict[tuple[str, bool], str],
                  computed: set[str] = frozenset(), free: set[str] = frozenset(),
                  settled: dict[tuple[str, bool], str] | None = None) -> list[str]:
    """Écarts de code. ``pairs`` retient la première traduction de chaque texte, affiché ou non.

    Un même mot peut être une clé ici et un libellé là : la clé reste, le libellé se traduit.
    ``computed`` porte les textes sur lesquels le code calcule, à laisser en français ;
    ``settled``, ce qu'une traduction antérieure a choisi, clés renommées comprises.
    """
    try:
        left, right = joined(before), joined(after)
    except SyntaxError as exc:
        return [f"the code does not parse: {exc}"]
    if change := structure_change(left, right):
        return ["the code structure changed: only comments and strings may differ, every variable and function "
                f"keeps its French name. Expected (-) and received (+), strings emptied: {change}"]
    out, shown = [], shown_ids(left, free)
    if len(comment_rows(before)) != len(comment_rows(after)):
        out.append(f"comments: {len(comment_rows(before))} expected, {len(comment_rows(after))} received "
                   "(comment lines that follow each other count as one)")
    out += [f"the label {b!r} is wider than its column ({width} characters): shorten it"
            for (a, _), (b, width) in zip(columns(left), columns(right)) if len(b) > width >= len(a)]
    specs = {id(c) for n in ast.walk(left) if isinstance(n, ast.FormattedValue) and n.format_spec
             for c in ast.walk(n.format_spec)}
    # Une phrase autour de ses trous : le texte peut passer de l'autre côté d'une valeur, ses nombres aussi.
    phrases = [[c for c in n.values if isinstance(c, ast.Constant)]
               for n in ast.walk(left) if isinstance(n, ast.JoinedStr) and not {id(c) for c in n.values} & specs]
    inside = {id(c) for phrase in phrases for c in phrase}
    to = {id(a): b.value for a, b in zip(cct._string_constants(left), cct._string_constants(right))}
    for phrase in phrases:
        fr, now = " ".join(c.value for c in phrase), " ".join(to[id(c)] for c in phrase)
        if fr != now and string_gaps(fr, now):
            out.append(f"numbers changed in a string: {fr!r} -> {now!r}")
    for a in cct._string_constants(left):
        b = to[id(a)]
        if a.value in computed:
            if a.value != b:
                out.append(f"the code computes on this text: keep it in French: {a.value[:80]!r}")
            continue
        key = (a.value, id(a) in shown)
        if not re.search(r"[^\W_]", a.value + b) or settled and settled.get(key) == b:
            continue  # « : » ou « : » sans espace : rien à traduire
        if a.value == b and key not in pairs:
            continue  # resté en français : `untranslated` juge s'il fallait le traduire
        widths = [(_SPEC if id(a) in specs else _WIDTH).fullmatch(x) for x in (a.value, b)]
        if a.value == b and id(a) in specs or all(widths) and widths[0].groups() == widths[1].groups():
            continue  # une colonne s'élargit avec son libellé
        if id(a) in inside and not (a.value.strip() and b.strip()):
            continue  # le texte est passé de l'autre côté d'une valeur
        first = b if id(a) in specs else pairs.setdefault(key, b)
        if first.split() != b.split() and not (id(a) in inside and len(a.value.split()) < 3):  # « sur » : « of » ou « on »
            out.append(f"one text, several translations: write {first!r}, not {b!r}")
        if a.value == b:
            continue
        if id(a) not in inside and string_gaps(a.value, b):
            out.append(f"numbers changed in a string: {a.value!r} -> {b!r}")
        elif frozen(a, shown) or _URL.findall(a.value) != _URL.findall(b):
            out.append((ONE_WORD if not (_QUERY.search(a.value) or "://" in a.value) else
                        "a query or an address must stay unchanged:") + f" {a.value[:60]!r}")
    return out


def frozen(node: ast.Constant, shown: set[int]) -> bool:
    """Vrai si une chaîne doit rester telle quelle : requête, adresse, clé ou mot isolé non affiché.

    Un texte affiché autour d'une adresse, « Voir : https://… », se traduit ; l'adresse reste.
    Un mot bordé d'espaces, ``' garde '``, sert à composer une phrase : il se traduit.
    """
    return bool(_QUERY.search(node.value)
                or (id(node) not in shown and ("://" in node.value or not re.search(r"\s", node.value))))


def sought_ids(tree: ast.AST) -> set[int]:
    """Textes que le code cherche dans un autre, ``s.startswith('# --- Imports')`` : souvent dans un fichier français."""
    return {id(c) for n in ast.walk(tree) if isinstance(n, ast.Call) and cct._call_name(n) in SEARCHES
            for arg in n.args for c in ast.walk(arg) if isinstance(c, ast.Constant) and isinstance(c.value, str)}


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
