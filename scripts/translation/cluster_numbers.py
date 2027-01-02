"""Nombres d'un carnet et de sa traduction : ce qui a changé, et ce qui n'est qu'une autre écriture (#35372).

« 1 071,51 », « 1{,}4 », « les années 90 », « l'ordre 2 » et « XIIe siècle »
s'écrivent en anglais « 1,071.51 », « 1.4 », « the 1990s », « second order » et
« 12th century » : le nombre est le même. Un nombre modifié, perdu ou rendu plus
précis reste un écart.
"""
from __future__ import annotations

import re
from collections import Counter

_NUMBER = re.compile(r"(?<!\w)(?<!\d\.)\d+(?:[.,]\d+)?")
_COMMA = re.compile(r"(?<=\d)\{,\}(?=\d)")  # « 0{,}5 », la virgule décimale d'une formule
_THIN = re.compile(r"(?<=\d)(?:\\[, ]|~)(?=\d{3}(?!\d))")  # « 12\,500 »
_FINE = re.compile(r"(?<![\w.,])\d+[.,]\d{3}(?:[ \u00a0\u202f]\d{3})+(?!\d)")  # « 2,070 389 »
_HOUR = re.compile(r"(?<=\d)[ \u00a0]?h[ \u00a0]?(?=[0-5]\d(?!\w))")  # « 9h30 »
_LIST = re.compile(r"(?<![\w.,])\d+(?:,\d+){2,}(?![\w.])")  # « 0,1,1,2 »
_GROUPS = re.compile(r"\d{1,3}(?:,\d{3})+")
_THOUSANDS = re.compile(
    r"(?<![\w.,])\d{1,3}(?:(?:[ \u00a0\u202f]\d{3})+|(?:,\d{3}){2,}|(?:,\d{3})+(?=\.\d))(?![^\W\u00b2\u00b3])")
_GLUED = re.compile(r"([^\W\d_]{2}|(?<!\w)[vVx])(?=\d)")  # « classe1 », « IC95 », « v2 », « x3,4 »

SPELLED = {"0": ("zéro", "zero", "nul"), "1": ("un", "one", "first", "single", "premier", "première"),
           "2": ("deux", "two", "second", "seconde", "deuxième"), "3": ("trois", "three", "third", "troisième"),
           "4": ("quatre", "four", "fourth", "quatrième"), "5": ("cinq", "five", "fifth"), "6": ("six", "sixth"),
           "7": ("sept", "seven"), "8": ("huit", "eight"), "9": ("neuf", "nine"), "10": ("dix", "ten")}
ARTICLES = ("un", "nul")  # trop courants pour justifier un nombre dans une ligne imprimée
_MONTHS = ("January", "February", "March", "April", "May", "June", "July", "August", "September", "October", "November",
           "December")
_ROMAN = ((10, "X"), (9, "IX"), (5, "V"), (4, "IV"), (1, "I"))


def numbers(text: str) -> list[str]:
    """Nombres d'un texte : virgule décimale ramenée au point, milliers recollés, « classe1 » lu « classe 1 »."""
    text = _FINE.sub(lambda m: "".join(m[0].split()), _THIN.sub(" ", _COMMA.sub(".", text)))
    text = _HOUR.sub(" ", text)
    text = _LIST.sub(lambda m: m[0] if _GROUPS.fullmatch(m[0]) else m[0].replace(",", " , "), _GLUED.sub(r"\1 ", text))
    text = _THOUSANDS.sub(lambda m: re.sub(r"\D", "", m[0]), text)
    return [n.replace(",", ".") for n in _NUMBER.findall(text)]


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


def roman(n: int) -> str:
    """Un siècle en chiffres romains, de I à XXXIX."""
    out = ""
    for value, sign in _ROMAN:
        while n >= value:
            out, n = out + sign, n - value
    return out


def _dated(before: str, after: str, left: Counter, right: Counter) -> None:
    """Retire des écarts les décennies, les siècles et les mois : « les années 90 », « XIIe siècle », « le 19/12 »."""
    for n in list(left):
        if n.isdigit() and 0 < int(n) < 13 and re.search(rf"\b\d{{1,2}}/0?{int(n)}\b", before) and _MONTHS[int(n) - 1] in after:
            del left[n]
    for n in list(right):
        if re.fullmatch(r"(?:1[5-9]|20)\d0", n) and re.search(rf"\b{n}s\b", after) and left[n[2:]]:
            del left[n[2:]], right[n]
        elif n.isdigit() and int(n) < 40 and re.search(rf"\b{n}(?:st|nd|rd|th)\b", after) and "centur" in after \
                and re.search(rf"\b{roman(int(n))}(?:e|er|ème|ᵉ)?\b", before):
            del right[n]


def number_gaps(before: str, after: str) -> tuple[list[str], list[str]]:
    """Nombres perdus, puis ajoutés, par la traduction d'un texte suivi.

    Trois cas ne sont pas des écarts : un petit nombre que l'autre côté écrit en
    lettres (« privés de 0 », « nonzero ») ; une date dite autrement ; un nombre
    que l'un des deux textes répète, quand rien ne manque en face.
    """
    left, right = number_diff(before.replace("4e de couverture", ""), after)  # « back cover »
    _dated(before, after, left, right)
    lost = sorted(n for n in left if not any(w in after.lower() for w in SPELLED.get(n, ())))
    added = sorted(n for n in right if not any(w in before.lower() for w in SPELLED.get(n, ())))
    if not (left and right):
        there = set(numbers(before)) & set(numbers(after))
        lost, added = [n for n in lost if n not in there], [n for n in added if n not in there]
    return lost, added


def string_gaps(before: str, after: str) -> bool:
    """Vrai si un texte affiché change de nombres ; « ordre 2 » peut s'y dire « second-order », chaque fois."""
    left, right = number_diff(before, after)
    return any(count > sum(len(re.findall(rf"(?<![^\W_]){w}(?![^\W_])", other.lower()))
                           for w in SPELLED.get(n, ()) if w not in ARTICLES)
               for found, other in ((left, after), (right, before)) for n, count in found.items())


def prints_other_numbers(before: str, after: str) -> tuple[str, str] | None:
    """Premières lignes de deux sorties qui n'ont pas les mêmes nombres ; les sorties entières si leur nombre diffère."""
    rows = before.splitlines(), after.splitlines()
    pairs = zip(*rows) if len(rows[0]) == len(rows[1]) else [(before, after)]
    return next(((a, b) for a, b in pairs if string_gaps(a, b)), None)
