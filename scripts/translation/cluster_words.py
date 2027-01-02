"""Derniers mots français d'un carnet traduit : une passe finale, arbitrée par l'exécution (#35372).

Le moteur juge des phrases et des textes courts. Un mot isolé lui échappe quand
le code s'en sert : ``statut == 'echec'`` interdit d'y toucher, le tableau imprime
« echec », et la lecture anglaise garde « echec » à son tour. Ici, le mot se
remplace **partout à la fois**, clés, comparaisons, impressions et lectures. Le
carnet est réexécuté, et il doit rendre les mêmes sorties au mot près. Un mot qui
les change garde sa forme française.
"""
from __future__ import annotations

import ast
import copy
import re
import tokenize
from collections import Counter

import check_code_translation as cct
from cluster_cells import output_of, steady, text_of
from cluster_code import comments_of, structure_change
from cluster_french import _ENGLISH, _FRENCH, french_words, identifiers
from cluster_numbers import prints_other_numbers
from cluster_tokens import code_tokens

RUNS = 3
ASKS = 2  # le modèle oublie des expressions ; il revoit une fois celles qu'il a laissées
BATCH = 30  # expressions par question : sur une liste longue, le modèle en oublie
LENGTH = 6  # mots d'une expression ; au-delà, c'est une phrase, et les autres contrôles la lisent
CONTEXT = 45  # caractères montrés au modèle de part et d'autre d'une expression
# Un mot entier : ni morceau d'identifiant, de chemin ou d'adresse, ni nom de fonction appelée.
_START = r"(?<![\w./\\@$-])"
_END = r"(?![\w/\\(-]|\.\w)"
_WORD = re.compile(_START + r"[^\W\d_]{2,}(?:-[^\W\d_]+)*" + _END)
_TOOL = re.compile(r"(?:an?|au|aux|ce|de|des|du|elle|en|est|et|il|la|le|les|on|ou|par|pas|pour|que|qui|sa|se|ses|son|sur|un|une)", re.I)
_LINK_WORD = re.compile(r"\b(?:de|et|la|le|au|en|un)\b", re.I)  # « longueur de Planck »
_GAP = re.compile(r" (?:[àa] |(?:[ldnscjmt]|qu)['’])?", re.I)  # ce qui sépare deux mots d'une même expression : « mort de l'univers »
_ELISION = re.compile(r"(?<![\w\\])(?:[cdjlmnst]|(?:jus|lors|puis)?qu)['’]$", re.I)  # « l' » et « qu' » partent avec leur mot
# Ce qu'une phrase garde tel quel : code cité, formule, cible de lien, balise, adresse.
_KEEP = re.compile(r"(`[^`\n]*`|\$[^$\n]*\$|\]\([^)\n]*\)|<[^>\n]+>|\w+://\S+)")
_CUT = re.compile(r'("[^"\n]*"|“[^”\n]*”|«[^»\n]*»|\|)')  # une citation et une case de tableau se jugent seules
_YEAR = re.compile(r"\((?:[^()\d]*, )?(?:1[89]|20)\d\d\w?\)|, (?:1[89]|20)\d\d, pp?\.")  # une référence garde le titre de l'ouvrage
_TEXTS = {tokenize.STRING, tokenize.COMMENT} | {getattr(tokenize, n) for n in ("FSTRING_MIDDLE", "TSTRING_MIDDLE")
                                                if hasattr(tokenize, n)}


def unescaped(text: str) -> str:
    """Un texte du code, à longueur égale, où « \\nErreur » commence par « Erreur » ; une formule, « \\rho », reste."""
    raw = "$" in text or text.startswith("#") or re.match(r"[a-zA-Z]*[rR][a-zA-Z]*['\"]", text)
    return text if raw else re.sub(r"\\[ntr](?=[^\W\d_])", "  ", text)


def texts_in(src: str) -> list[tuple[int, int]]:
    """Place des textes et des commentaires d'un code Python, du dernier au premier."""
    return [(a, b) for kind, _, a, b in code_tokens(src) if kind in _TEXTS][::-1]


def written(cell: dict) -> list[str]:
    """Lignes qu'un auteur a écrites : la prose sans ce qu'elle cite, ou les textes du code."""
    src = text_of(cell)
    if cell["cell_type"] == "code":
        return [line for a, b in texts_in(src) for line in unescaped(src[a:b]).splitlines()]
    return [masked(line) for line in src.splitlines()] if cell["cell_type"] == "markdown" else []


def masked(line: str) -> str:
    """Une ligne de prose, à longueur égale, sans ce qu'elle cite."""
    return _KEEP.sub(lambda m: " " * len(m[0]), line)


def zones(cell: dict) -> list[str]:
    """Lignes qu'un lecteur voit : ce qui est écrit, et les sorties."""
    return written(cell) + (output_of(cell).splitlines() if cell["cell_type"] == "code" else [])


def matcher(pairs: dict[str, str], prose: bool = False) -> re.Pattern:
    """Reconnaît les expressions de ``pairs``, la plus longue d'abord.

    Dans une prose, une barre sépare deux mots (« mémoire/robustesse ») ; dans un code, elle est celle d'un chemin.
    """
    start, end = (_START.replace("/", ""), _END.replace("/", "")) if prose else (_START, _END)
    return re.compile(start + "(?:" + "|".join(map(re.escape, sorted(pairs, key=len, reverse=True))) + ")" + end)


def mostly_french(text: str) -> bool:
    """Vrai pour un texte qui a plus de mots français que de mots-outils anglais."""
    return len(_FRENCH.findall(text)) + len(_LINK_WORD.findall(text)) + len(french_words(text)) > len(_ENGLISH.findall(text))


def still_french(text: str, pairs: dict[str, str], left: dict[str, str]) -> bool:
    """Vrai pour un texte français qui le reste : un corpus, une citation, un libellé traduit en partie seulement.

    ``left`` porte les expressions que l'exécution interdit de traduire : un
    libellé qui en contient une reste entier, plutôt qu'à moitié anglais.
    """
    if any(pairs[m[0]] != m[0] and _ELISION.search(text[:m.start()]) for m in matcher(pairs).finditer(text)):
        return True
    rest = matcher(pairs).sub(lambda m: m[0] if pairs[m[0]] == m[0] else " ", text)
    return mostly_french(rest) or bool(left and not _ENGLISH.search(rest) and matcher(left).search(rest))


def english_words(french: list[dict], translated: list[dict]) -> set[str]:
    """Mots que la traduction emploie dans une cellule où le français ne les a pas : ils sont anglais."""
    before, after = ([{w.lower() for line in zones(c) for w in _WORD.findall(line)} for c in cells] for cells in (french, translated))
    return set().union(*(b - a for a, b in zip(before, after)))


def neighbours(text: str) -> list[list[re.Match]]:
    """Mots d'un texte, groupés tant que rien d'autre qu'une espace ou une élision ne les sépare."""
    groups: list[list[re.Match]] = []
    for m in _WORD.finditer(text):
        if groups and _GAP.fullmatch(text, groups[-1][-1].end(), m.start()):
            groups[-1].append(m)
        else:
            groups.append([m])
    return groups


def begins(text: str, word: re.Match) -> int:
    """Début d'un mot, avec l'élision qui le précède."""
    elided = _ELISION.search(text[:word.start()])
    return elided.start() if elided else word.start()


def placed(line: str) -> list[tuple[int, str]]:
    """Citations, cases de tableau et reste d'une ligne, avec leur place."""
    at, out = 0, []
    for piece in _CUT.split(line):
        out.append((at, piece))
        at += len(piece)
    return out


def sentences(cell: dict) -> list[str]:
    """Lignes des textes et des commentaires d'un code."""
    texts = [c.value for c in cct._string_constants(ast.parse(text_of(cell)))] + comments_of(text_of(cell))
    return [line for text in texts for line in text.splitlines()]


def unchanged(french: list[dict], translated: list[dict]) -> dict[str, str]:
    """Expressions communes à une cellule et à sa traduction, avec la ligne traduite où chacune se lit.

    Une expression va aussi loin que le texte français : « valeurs propres » se
    demande en entier, même si « valeurs » est aussi le nom d'une variable ou un
    mot que l'anglais emploie ailleurs. Seule, une variable garde son nom, et
    avec elle tout texte du même nom. Un texte du code resté tout entier en
    français se demande d'un bloc : un libellé se traduit en entier, un corpus
    que le carnet étudie reste en entier.
    """
    english, named = english_words(french, translated), identifiers(translated)
    found: dict[str, str] = {}
    for before, cell in zip(french, translated):
        native = {t[a.start():b.end()] for line in written(before) for t in _CUT.split(line)
                  for group in neighbours(t) for a, b in zip(group, group[1:])}
        for line, at, piece in ((line, at, t) for line in written(cell) for at, t in placed(line)):
            for group in neighbours(piece):
                cuts = [i for i, (a, b) in enumerate(zip(group, group[1:]), 1) if piece[a.start():b.end()] not in native]
                for run in (group[i:j] for i, j in zip([0, *cuts], [*cuts, len(group)])):
                    first = begins(piece, run[0])
                    text = piece[first:run[-1].end()]
                    if len(run) <= LENGTH and any(m[0].lower() not in english and m[0] not in named and not _TOOL.fullmatch(m[0])
                                                  for m in run) and not _YEAR.search(line) and not still_french(piece, {text: ""}, {}):
                        start = at + first
                        found.setdefault(text, line[max(0, start - CONTEXT):start + len(text) + CONTEXT].strip())
        for line in sentences(cell) if cell["cell_type"] == "code" else ():
            spots = list(_WORD.finditer(line))
            text = line[begins(line, spots[0]):].rstrip(" .:;,!?…=-") if spots else ""
            if len(spots) > 1 and text in text_of(before) and mostly_french(line):
                found.setdefault(text, line.strip())
    return found


def swap(line: str, pairs: dict[str, str], left: dict[str, str], see=unescaped) -> str:
    """Une ligne où chaque expression de ``pairs`` prend sa traduction, sauf dans un texte resté français.

    ``see`` rend la ligne telle qu'un lecteur la voit, à longueur égale.
    """
    seen, done, last = see(line), [], 0
    if not pairs or _YEAR.search(seen):
        return line
    wide = {fr: to for fr, to in pairs.items() if _CUT.search(fr)}  # un texte entier, avec ses citations ou ses colonnes
    if wide and matcher(wide).search(seen):
        return matcher(wide).sub(lambda m: wide[m[0]], line)
    for at, piece in placed(seen):
        for m in matcher(pairs, see is masked).finditer(piece) if not still_french(piece, pairs, left) else ():
            done += [line[last:at + m.start()], pairs[m[0]]]
            last = at + m.end()
    return "".join(done) + line[last:]


def swap_code(src: str, pairs: dict[str, str], left: dict[str, str]) -> str:
    """Le même code, textes et commentaires repris."""
    for a, b in texts_in(src):
        src = src[:a] + "".join(swap(x, pairs, left) for x in src[a:b].splitlines(keepends=True)) + src[b:]
    return src


def swap_prose(src: str, pairs: dict[str, str], quoted: dict[str, str]) -> str:
    """Le même texte ; ``quoted`` porte les mots que le code a changés, donc ceux qu'une citation suit."""
    if quoted:
        src = _KEEP.sub(lambda k: matcher(quoted).sub(lambda m: quoted[m[0]], k[0]) if k[0][0] == "`" else k[0], src)
    return "".join(swap(line, pairs, {}, masked) for line in src.splitlines(keepends=True))


def rewritten(translated: list[dict], prose: dict[str, str], code: dict[str, str], left: dict[str, str]) -> list[dict]:
    """Cellules reprises : ``code`` partout, ``prose`` dans les textes seulement, ``left`` nulle part.

    Une expression qui se traduit par elle-même protège les mots qu'elle contient.
    """
    out = copy.deepcopy(translated)
    for cell in out:
        if cell["cell_type"] == "code":
            cell["source"] = swap_code(text_of(cell), code, left).splitlines(keepends=True)
        elif cell["cell_type"] == "markdown":
            cell["source"] = swap_prose(text_of(cell), {**prose, **code}, code).splitlines(keepends=True)
    return out


def words(text: str) -> set[str]:
    """Mots d'un texte, sans les chiffres."""
    return set(re.findall(r"[^\W\d_]+", text))


def tokens(text: str) -> Counter:
    """Mots d'une sortie ; la longueur d'un filet suit celle des libellés."""
    return Counter(re.sub(r"([-=_*~─═])\1{2,}", r"\1\1\1", steady(text)).split())


def culprits(before: list[dict], after: list[dict], code: dict[str, str], left: dict[str, str]) -> set[str]:
    """Expressions dont la traduction change autre chose qu'elles-mêmes : une erreur, un nombre, une ligne.

    Une expression encore imprimée en français après le remplacement vient aussi
    d'un module ou d'un fichier : elle est rendue au français, partout.
    """
    moved = {fr: to for fr, to in code.items() if fr != to}
    known, found = matcher(moved), set()
    for a, b in zip(before, after):
        if a["cell_type"] != "code":
            continue
        old, new = (known.sub(lambda m: moved[m[0]], output_of(c)) for c in (a, b))
        if any(o.get("output_type") == "error" for o in b.get("outputs", [])) \
                or tokens(old) != tokens(new) or prints_other_numbers(steady(old), steady(new)):
            rows = old.splitlines(), new.splitlines()
            pairs = [(x, y) for x, y in zip(*rows) if tokens(x) != tokens(y)] if len(rows[0]) == len(rows[1]) else [(old, new)]
            gap = words(" ".join(t for x, y in pairs for t in (tokens(x) - tokens(y)) + (tokens(y) - tokens(x))))
            named = {fr for fr, to in moved.items() if gap & (words(fr) ^ words(to))}
            there = {fr for fr, to in moved.items() for row in pairs if words(to) <= words(" ".join(row))}
            found |= named or there or set(known.findall(text_of(a))) or set(moved)
        found |= {fr for line in output_of(b).splitlines() if swap(line, code, left) != line for fr in known.findall(line)}
    return found


def plausible(text: str, to: str, line: str, own: set[str]) -> bool:
    """Vrai si ``to`` peut traduire ``text``, lu dans ``line``.

    Le modèle se trompe de trois façons : il recopie la ligne montrée, il balise
    sa réponse, ou il prend un mot anglais pour du français et rend
    « étiquettes » pour « labels ». ``own`` porte les mots du seul carnet français.
    """
    return not (text == to or re.search(rf"(?<!\w){re.escape(to)}(?!\w)", line)
                or len(to.split()) > len(text.split()) + 3 or set(to) & set("'\"\\{}`\n<>#*|$") - set(text)
                or french_words(to) or {w.lower() for w in words(to)} <= own)


def last_words(french: list[dict], nb: dict, ask, run, log=print) -> dict:
    """Carnet traduit et exécuté, sans les mots français qui peuvent en partir.

    ``ask`` reçoit ``{mot: ligne}`` et rend ``{mot: traduction}`` ; ``run`` exécute
    un carnet. Un mot que seules les sorties portent vient d'un module ou d'un
    fichier : il reste, et la prose qui le cite avec lui.
    """
    cells = nb["cells"]
    seen = unchanged(french, cells)
    own = {w.lower() for c in french for line in zones(c) for w in words(line)} - english_words(french, cells)
    found: dict[str, str] = {}
    for _ in range(ASKS):
        rest = [(fr, line) for fr, line in seen.items() if fr not in found]
        answers = [ask(dict(rest[i:i + BATCH])) for i in range(0, len(rest), BATCH)]
        found |= {fr: to for got in answers for fr, to in got.items()
                  if fr in seen and fr not in found and plausible(fr, to, seen[fr], own)}
    if not found:
        return nb
    codes = [c for c in cells if c["cell_type"] == "code"]
    coded = set(matcher(found).findall("\n".join(text_of(c)[a:b] for c in codes for a, b in texts_in(text_of(c)))))
    printed = set(matcher(found).findall("\n".join(map(output_of, codes))))
    values, native = ({n.value for c in side if c["cell_type"] == "code" for n in cct._string_constants(ast.parse(text_of(c)))}
                      for side in (codes, french))
    code: dict[str, str] = {}
    for fr, to in found.items():  # deux valeurs distinctes le restent
        if fr in coded and not (fr in values and (to in values & native or to in {code[w] for w in code if w in values})):
            code[fr] = to
    prose = {fr: to for fr, to in found.items() if fr not in coded | printed}
    left = {fr: to for fr, to in found.items() if fr not in {**prose, **code}}
    whole = {text: text for text in seen if " " in text and text not in found}  # jamais « valeurs eigenvalues »
    for _ in range(RUNS if code else 0):
        new = rewritten(cells, prose, {**whole, **code}, left)
        if any(structure_change(ast.parse(text_of(a)), ast.parse(text_of(b)))
               for a, b in zip(cells, new) if a["cell_type"] == "code"):
            code = {}
            break
        result = run({**nb, "cells": [{**c, "outputs": [], "execution_count": None} if c["cell_type"] == "code" else c
                                      for c in new]})
        wrong = culprits(cells, result["cells"], {**whole, **code}, left)
        if not wrong:
            log(f"[derniers mots] code et lectures : {code} ; lectures seules : {prose}")
            return result
        log(f"[derniers mots] gardés en français, l'exécution change : {sorted(wrong)}")
        left |= {fr: code.pop(fr) for fr in wrong}
        if not code:
            break
    else:
        code = {}
    log(f"[derniers mots] lectures seules : {prose}")
    return {**nb, "cells": rewritten(cells, {**whole, **prose}, {}, {})}
