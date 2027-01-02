"""Mémoire de traduction : un carnet restructuré ne repaie que ce qui a changé (#35372).

Une mémoire vient de carnets français et de leurs traductions. Elle répond par
le **texte** d'une cellule, jamais par sa place ni par son carnet :

  - une cellule déplacée, dans le carnet ou vers un autre, retrouve sa traduction
    sans appel, et un français revenu à une version d'avant la retrouve aussi ;
  - une cellule modifiée se découpe en morceaux (lignes d'un texte ; commentaires
    et chaînes d'un code). Un morceau connu reprend sa traduction, et la logique
    d'un code vient du nouveau français ;
  - un morceau où seuls changent un nombre, une cible de lien, un nom de carnet ou
    une citation de code reçoit le même changement dans sa traduction ;
  - les morceaux qui restent partent au modèle avec le français d'avant, sa
    traduction et le français d'aujourd'hui : un diff entre, un diff sort.

Une cellule surtout faite de texte neuf n'est pas un diff : le moteur la traduit
avec sa grappe. Rien n'est admis sur parole : le carnet entier est réexécuté.
"""
from __future__ import annotations

import ast
import csv
import difflib
import io
import json
import re
import tokenize
from collections import Counter
from dataclasses import dataclass, field

import check_code_translation as cct
from cluster_cells import text_of
from cluster_code import frozen, joined, shown_ids, structure_change
from cluster_repairs import plain_texts
from cluster_words import unchanged

NEW_SHARE = 0.5  # au-delà, le texte sans ancêtre fait une cellule neuve, à traduire avec sa grappe
ALIKE = 0.6  # ressemblance à partir de laquelle un texte a un ancêtre ; 0,3 suffit sous le même identifiant
SAME_ID = 0.3
TERM_WORDS = 5
AROUND = 300  # caractères montrés au-dessus et au-dessous d'un morceau
_LETTERS = re.compile(r"[^\W\d_]{2,}")
_QUIET = re.compile(r"`[^`\n]*`|\$[^$\n]*\$|\]\([^)\n]*\)|<[^>\n]+>|\w+://\S+")  # ce qu'une traduction recopie
_HOLE = re.compile(r"\{[^{}'\"]*\}")
_PREFIX = re.compile(r"^[a-zA-Z]{1,2}(?=['\"])")
_FIXED = re.compile(  # ce qui se remplace sans traduire : code cité, cible de lien, nom de carnet, nombre
    r"`[^`\n]+`|(?<=\]\()[^)\s]+(?=\))|[A-Z][A-Za-z]+(?:-[A-Z][A-Za-z]+)*-\d+[a-z]?(?!\w)"
    r"|(?<![\w.,])\d+(?:[.,]\d+)*(?![\w%]|\s+[^\W\d_])")  # « 3 étapes » s'accorde : le modèle s'en charge
_MARK = re.compile(r"\s*(?:#{1,6} |\||[-*+] |\d{1,3}[.)] |>|```|\$\$|</?[a-zA-Z]|---)")  # une ligne qui commence un morceau
_ALONE = re.compile(r"\s*(?:#{1,6} |\||---|\$\$)")  # une ligne que rien ne continue
_DECIMAL = re.compile(r"(?<=\d)(?:\{,\}|,)(?=\d)")
_LAYOUT = {tokenize.NL, tokenize.NEWLINE, tokenize.INDENT, tokenize.DEDENT, tokenize.ENDMARKER}


@dataclass
class Gap:
    """Un morceau que la mémoire ne sait pas traduire, avec son ancêtre quand il en a un."""

    french: str
    before: str = ""
    was: str = ""


@dataclass
class Draft:
    """Une cellule reprise : morceaux traduits, blancs et code tels quels, et trous à remplir."""

    parts: list = field(default_factory=list)

    @property
    def gaps(self) -> list[Gap]:
        return [p for p in self.parts if isinstance(p, Gap)]

    def text(self) -> str:
        return "".join(p.was or p.french if isinstance(p, Gap) else p for p in self.parts)


# ---------------------------------------------------------------- découpe
def code_pieces(src: str) -> list[tuple[bool, str]]:
    """Un code en morceaux, dans l'ordre : ``(True, texte)`` pour ce qui se traduit, ``(False, code)`` sinon.

    Des commentaires ou des chaînes qui se suivent sans code entre eux font un
    seul morceau : quatre lignes de commentaire peuvent en donner trois.
    """
    starts = [0]
    for line in src.split("\n"):
        starts.append(starts[-1] + len(line) + 1)
    spans: list[list[int]] = []
    depth, glued, opened = 0, False, 0
    for t in tokenize.generate_tokens(io.StringIO(src).readline):
        name = tokenize.tok_name[t.type]
        begin, end = (starts[row - 1] + col for row, col in (t.start, t.end))
        if name in ("FSTRING_START", "TSTRING_START"):
            opened = opened if depth else begin
            depth += 1
            continue
        if name in ("FSTRING_END", "TSTRING_END"):
            depth -= 1
            begin = opened
        if depth or t.type in _LAYOUT:
            continue
        if name.endswith("STRING_END") or t.type in (tokenize.STRING, tokenize.COMMENT):
            if glued:
                spans[-1][1] = end
            else:
                spans.append([begin, end])
            glued = True
        else:
            glued = False
    out, at = [], 0
    for a, b in spans:
        out += [(False, src[at:a]), (True, src[a:b])]
        at = b
    return [(text, piece) for text, piece in [*out, (False, src[at:])] if piece]


def prose_pieces(src: str) -> list[tuple[bool, str]]:
    """Un texte en lignes logiques ; les fins de ligne et les lignes vides sont à part.

    Un titre, une puce, une rangée de tableau ou un paragraphe est un morceau, avec
    les lignes qui le continuent : la traduction ne coupe pas un paragraphe aux mêmes mots.
    """
    out: list[tuple[bool, str]] = []
    fenced, open_ = False, False  # dans un bloc de code ; une ligne simple continue le morceau
    for line in src.splitlines(keepends=True):
        body = line.rstrip("\r\n")
        fence = body.lstrip().startswith("```")
        if open_ and (fenced or body.strip() and not fence and not _MARK.match(body)):
            out[-2:] = [(True, out[-2][1] + out[-1][1] + body)]
        elif body.strip():
            out.append((True, body))
        elif body:
            out.append((False, body))
        fenced = fenced != fence
        open_ = bool(fenced or body.strip() and not fence and not _ALONE.match(body) and not body.endswith("  "))
        out.append((False, line[len(body):]))
    return [(text, piece) for text, piece in out if piece]


def pieces(kind: str, src: str) -> list[tuple[bool, str]]:
    """Morceaux d'une cellule ; aucun pour un code qui ne se lit pas."""
    try:
        return prose_pieces(src) if kind != "code" else code_pieces(src)
    except (tokenize.TokenError, SyntaxError):
        return []


def aligned(kind: str, before: str, after: str) -> list[tuple[str, str]]:
    """Morceaux français et leur traduction ; rien si les deux côtés ne se répondent pas un à un."""
    rows, texts = [], []
    for src in (before, after):
        cut = pieces(kind, src)
        texts.append([piece for text, piece in cut if text])
        # Le code autour, aux nombres près (un filet suit la largeur d'un tableau) ; la forme d'une ligne de texte.
        rows.append([(_MARK.match(piece) or [""])[0].strip(" 0123456789") if text and kind != "code" else
                     "\0" if text else re.sub(r"\d+", "0", piece) for text, piece in cut])
    return list(zip(*texts)) if rows[0] == rows[1] else []


def neutral(kind: str, piece: str, held: set[str]) -> bool:
    """Vrai pour un morceau sans rien à traduire : filet, formule, adresse, clé que le code garde."""
    if kind != "code":
        return not _LETTERS.search(_QUIET.sub("", piece))
    if not _LETTERS.search(_HOLE.sub("", _PREFIX.sub("", piece))):
        return True
    try:
        return ast.literal_eval(piece) in held
    except (SyntaxError, ValueError, TypeError):
        return False  # un commentaire, une f-string


def held_values(src: str, free: set[str]) -> set[str]:
    """Chaînes d'un code qui restent telles quelles partout où il les emploie."""
    tree = ast.parse(src)
    shown = shown_ids(tree, free)
    kept, told = set(), set()
    for c in cct._string_constants(tree):
        (kept if frozen(c, shown) else told).add(c.value)
    return kept - told


def carried(before: str, was: str, now: str) -> str | None:
    """La traduction ``was`` de ``before``, où les seuls nombres, liens, noms et citations changés changent aussi.

    ``None`` si le reste du texte a bougé, ou si ce qui change ne se retrouve pas à
    l'identique, et autant de fois, dans la traduction.
    """
    before, now = (_DECIMAL.sub(".", t) for t in (before, now))
    if before == now:
        return was  # « 0.5 » devenu « 0,5 » : la langue d'arrivée a déjà la sienne
    old, new = _FIXED.findall(before), _FIXED.findall(now)
    if _FIXED.sub("\0", before) != _FIXED.sub("\0", now) or len(old) != len(new):
        return None
    moved: dict[str, str] = {}
    for a, b in zip(old, new):
        if moved.setdefault(a, b) != b:
            return None  # un même nombre change ici et pas là
    there = Counter(_FIXED.findall(was))
    if any(a != b and there[a] != n for (a, b), n in ((pair, Counter(old)[pair[0]]) for pair in moved.items())):
        return None
    return _FIXED.sub(lambda m: moved.get(m[0], m[0]), was)


def likeness(a: str, b: str, floor: float) -> float:
    """Ressemblance de deux textes, ou 0 sous ``floor``."""
    match = difflib.SequenceMatcher(None, a, b, autojunk=False)
    if match.real_quick_ratio() < floor or match.quick_ratio() < floor:
        return 0.0
    return ratio if (ratio := match.ratio()) >= floor else 0.0


def readable(cell: dict) -> bool:
    """Vrai pour un texte, ou un code que Python lit."""
    try:
        ast.parse(text_of(cell) if cell["cell_type"] == "code" else "")
    except SyntaxError:
        return False
    return True


# ---------------------------------------------------------------- mémoire
class Memory:
    """Cellules françaises et leur traduction, d'un ou de plusieurs carnets."""

    def __init__(self) -> None:
        self.pairs: list[tuple[dict, dict]] = []
        self.whole: dict[tuple[str, str], list[dict]] = {}  # (type, français) -> cellules traduites
        self.parts: dict[tuple[str, str], str] = {}  # (type, morceau français) -> morceau traduit
        self.told: set[str] = set()  # expressions déjà jugées bonnes telles quelles

    def __bool__(self) -> bool:
        return bool(self.pairs)

    def add(self, french: list[dict], translated: list[dict]) -> None:
        """Ajoute un carnet et sa traduction, cellule pour cellule."""
        both = [(a, b) for a, b in zip(french, translated, strict=True) if text_of(b).strip() and readable(a) and readable(b)]
        if any(a["cell_type"] != b["cell_type"] for a, b in both):
            raise ValueError("la traduction ne répond pas au carnet français cellule pour cellule")
        for a, b in both:
            kind, src = a["cell_type"], text_of(a)
            self.whole.setdefault((kind, src.strip()), []).append(b)
            for before, after in aligned(kind, src, text_of(b)):
                self.parts.setdefault((kind, before), after)
        self.pairs += both
        self.told |= set(unchanged([a for a, _ in both], [b for _, b in both]))

    def settled(self) -> dict[tuple[str, bool], str]:
        """Traduction de chaque chaîne du code, affichée ou non : une clé que le carnet traduit a renommée le reste."""
        out: dict[tuple[str, bool], str] = {}
        for a, b in self.pairs:
            before, after = text_of(a), text_of(b)
            if a["cell_type"] != "code" or structure_change(joined(before), joined(after)):
                continue
            left, right = ast.parse(before), ast.parse(after)
            plain, shown = {id(c) for c in plain_texts(after, right)}, shown_ids(left)
            texts = [cct._string_constants(tree) for tree in (left, right)]
            for x, y in zip(*texts) if len(texts[0]) == len(texts[1]) else ():
                if id(y) in plain:
                    out.setdefault((x.value, id(x) in shown), y.value)
        for (value, shown_), to in list(out.items()):
            if not shown_ and value != to:
                out.setdefault((value, True), to)
        return out

    def glossary(self, texts_of) -> dict[str, str]:
        """Libellés et titres courts, et leur traduction ; ``texts_of`` rend les textes courts d'une cellule."""
        out: dict[str, str] = {}
        for a, b in self.pairs:
            left, right = texts_of(a), texts_of(b)
            for fr, to in zip(left, right) if len(left) == len(right) else ():
                if fr != to and len(fr.split()) <= TERM_WORDS:
                    out.setdefault(fr, to)
        return out

    def same(self, cell: dict) -> str | None:
        """Traduction d'une cellule au texte connu ; celle du même identifiant d'abord."""
        found = self.whole.get((cell["cell_type"], text_of(cell).strip()), [])
        best = next((c for c in found if c.get("id") == cell["id"]), found[0] if found else None)
        return text_of(best) if best else None

    def ancestor(self, cell: dict) -> tuple[dict, dict] | None:
        """Cellule d'avant la plus proche : même identifiant, sinon le texte qui ressemble le plus."""
        src, near = text_of(cell), [p for p in self.pairs if p[0]["cell_type"] == cell["cell_type"]]
        for pair in near:
            if pair[0].get("id") == cell["id"] and likeness(text_of(pair[0]), src, SAME_ID):
                return pair
        scored = [(likeness(text_of(a), src, ALIKE), k) for k, (a, _) in enumerate(near)]
        score, k = max(scored, default=(0.0, 0))
        return near[k] if score else None

    def draft(self, cell: dict, free: set[str] = frozenset()) -> Draft | None:
        """Une cellule modifiée, reprise morceau par morceau ; ``None`` si c'est surtout du texte neuf."""
        kind, src = cell["cell_type"], text_of(cell)
        if not (cut := pieces(kind, src)):
            return None
        pair = self.ancestor(cell)
        own = dict(aligned(kind, *map(text_of, pair))) if pair else {}
        held = held_values(src, free) if kind == "code" else set()
        out, fresh, total = Draft(), 0, 0
        for text, piece in cut:
            known = own.get(piece) or self.parts.get((kind, piece))
            if not text or known is None and neutral(kind, piece, held):
                out.parts.append(piece)
                continue
            total += len(piece)
            if known is None:
                known = self._near(kind, piece, own)
                fresh += len(piece) if isinstance(known, Gap) and not known.was else 0
            out.parts.append(known)
        return out if fresh <= NEW_SHARE * total else None

    def _near(self, kind: str, piece: str, own: dict[str, str]) -> str | Gap:
        """Un morceau changé : sa traduction si elle se déduit, sinon un trou avec le morceau d'avant."""
        for known in (own, {before: after for (k, before), after in self.parts.items() if k == kind}):
            score, before = max(((likeness(x, piece, ALIKE), x) for x in known), default=(0.0, ""))
            if score:
                done = carried(before, known[before], piece)
                return done if done is not None else Gap(piece, before, known[before])
        return Gap(piece)


def load_csv(memory: Memory, path: str, lang: str) -> int:
    """Ajoute les cellules traduites d'un CSV du dépôt (``text_fr``, ``text_<lang>``) ; rend leur nombre."""
    books: dict[str, list[tuple[dict, dict]]] = {}
    csv.field_size_limit(2 ** 31 - 1)
    with open(path, encoding="utf-8", newline="") as f:
        for row in csv.DictReader(f):
            if row.get("text_fr") and row.get(f"text_{lang}"):
                books.setdefault(row["notebook"], []).append(tuple(
                    {"id": row["cell_id"], "cell_type": row["cell_type"], "source": row[c]} for c in ("text_fr", f"text_{lang}")))
    for both in books.values():
        memory.add([a for a, _ in both], [b for _, b in both])
    return sum(map(len, books.values()))


# ---------------------------------------------------------------- reprise
def questions(drafts: dict[str, Draft], kinds: dict[str, str]) -> dict[str, dict]:
    """Un enregistrement par trou : le français d'avant, sa traduction, le français d'aujourd'hui, et les voisins."""
    out = {}
    for cid, draft in drafts.items():
        for k, part in enumerate(draft.parts):
            if not isinstance(part, Gap):
                continue
            above, below = ("".join(p if isinstance(p, str) else p.was for p in side)
                            for side in (draft.parts[:k], draft.parts[k + 1:]))
            row = {"id": f"{cid}#{k}", "kind": "text" if kinds[cid] != "code" else "code", "french": part.french,
                   "above": above[-AROUND:].strip(), "below": below[:AROUND].strip()}
            if part.was:
                row["before"] = {"french": part.before, "translation": part.was}
            out[row["id"]] = row
    return out


def fill(drafts: dict[str, Draft], answers: dict[str, str]) -> set[str]:
    """Remplit les trous ; rend les cellules dont un trou reste, à traduire en entier."""
    left = set()
    for cid, draft in drafts.items():
        for k, part in enumerate(draft.parts):
            if isinstance(part, Gap):
                text = answers.get(f"{cid}#{k}", "")
                if not text.strip():
                    left.add(cid)
                    continue
                margin = re.match(r"\s*", part.french)[0]  # la marge d'une liste porte du sens
                draft.parts[k] = margin + text.strip()
    return left


def recall(memory: Memory, cells: list[dict], free: set[str], revise, log=print) -> tuple[dict[str, str], dict[str, str]]:
    """Cellules reprises telles quelles, puis cellules reprises morceau par morceau : identifiant -> texte traduit.

    ``revise`` reçoit les trous et rend ``{identifiant: texte}`` ; il n'est pas
    appelé quand il n'y en a pas.
    """
    same = {c["id"]: to for c in cells if (to := memory.same(c) if text_of(c).strip() else text_of(c)) is not None}
    drafts = {c["id"]: d for c in cells if c["id"] not in same and (d := memory.draft(c, free))}
    asked = questions(drafts, {c["id"]: c["cell_type"] for c in cells})
    left = fill(drafts, revise(asked)) if asked else set()
    revised = {cid: d.text() for cid, d in drafts.items() if cid not in left}
    log(f"[mémoire] {len(same)} cellules reprises telles quelles, {len(revised)} par morceaux "
        f"({len(asked)} morceaux demandés), {len(cells) - len(same) - len(revised)} à traduire")
    return same, revised


def load_pair(memory: Memory, french: str, translated: str) -> dict:
    """Ajoute un carnet français et sa traduction, lus sur disque ; rend l'origine inscrite dans la traduction."""
    books = []
    for path in (french, translated):
        with open(path, encoding="utf-8") as f:
            books.append(json.load(f))
    memory.add(*(b["cells"] for b in books))
    return (books[1]["metadata"].get("coursia") or {}).get("translation") or {}
