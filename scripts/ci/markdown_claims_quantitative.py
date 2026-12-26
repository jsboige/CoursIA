#!/usr/bin/env python3
"""La PREUVE des valeurs quantitatives -- module PUR et testé.

Ce module porte la couche de PREUVE du garde `scripts/check_markdown_claims_output.py` :
répondre à la question "la valeur annoncée dans la prose est-elle réellement
PREUVÉE par la sortie du carnet ?". Il sort du carnet, parce que la question
est elle-même pure.

Ce qui est ici
--------------
* la recherche d'une valeur dans une sortie (`_fuzzy_present`, et ses
  clauses : préfixe de magnitude, arrondi, conflit de troncature) ;
* les ANCRES de sortie (`_anchored_output_cells`) : la cellule de code qu'un
  paragraphe nomme explicitement ;
* les VALEURS DÉRIVÉES (`_prose_derived_value`, `_derived_value_proven`) :
  une opération écrite en clair, un taux ou un écart nommés, dont les
  opérandes sont déclarés par le carnet ;
* les VALEURS MONÉTAIRES (`_is_monetary_value`) : un prix est un fait externe
  documenté, jamais la mesure d'une sortie.

Ce qui n'est PAS ici
--------------------
Le module ne lit aucun fichier, n'appelle aucun réseau, n'écrit rien, ne
rend aucun code de sortie et ne prend aucun verdict : il reçoit du TEXTE ou
des structures déjà lues, et rend des structures. La décision (la valeur est
elle prouvée ? la prose est-elle une fabrication ?) reste dans l'organe.

La flèche est à sens unique : ce module ne connaît pas l'organe, et l'organe
relit les mêmes noms ici -- une seule définition, deux consommateurs, jamais
deux copies qui divergeraient.
"""
from __future__ import annotations

import re
from decimal import Decimal


def _output_text(outputs: list) -> str:
    """Flatten an `outputs` array (cell.output) into a single searchable string."""
    if not outputs:
        return ""
    chunks: list[str] = []
    for out in outputs:
        if not isinstance(out, dict):
            continue
        ot = out.get("output_type") or out.get("type")
        if ot == "stream":
            value = out.get("text", "")
            if isinstance(value, list):
                chunks.append("".join(str(item) for item in value))
            else:
                chunks.append(str(value))
        elif ot in ("execute_result", "display_data"):
            data = out.get("data", {}) or {}
            for k in ("text/plain", "text/html", "application/vnd.jupyter.widget-view+json"):
                v = data.get(k)
                if isinstance(v, list):
                    chunks.append("".join(str(x) for x in v))
                elif v is not None:
                    chunks.append(str(v))
    return "\n".join(chunks)


def _nearest_math_span(prose: str, pos: int) -> str | None:
    """Walk `$` delimiters around `pos` to find the enclosing inline math
    span; return its content or None (same walk as
    `_nearest_inline_code_span`, for `$`)."""
    WIN = 200
    lo = max(0, pos - WIN)
    hi = min(len(prose), pos + WIN)
    window = prose[lo:hi]
    dollars = [lo + i for i, c in enumerate(window) if c == "$"]
    pos_idx = -1
    for i, d in enumerate(dollars):
        if d <= pos:
            pos_idx = i
        else:
            break
    if pos_idx < 0 or pos_idx + 1 >= len(dollars):
        return None
    open_pos = dollars[pos_idx]
    close_pos = dollars[pos_idx + 1]
    if open_pos >= pos or close_pos <= pos:
        return None
    return prose[open_pos + 1:close_pos]


_DERIVED_CONTEXT_RE = re.compile(
    r"(?i)\b(?:\u00e9cart\s+entre|diff[eé]rence\s+entre|delta\s+entre|"
    r"variation\s+entre|(?:ratio|proportion|pourcentage|taux|moyenne|"
    r"m[eé]diane|arrondi|conversion)\w*.{0,40}\b(?:calcul[eé]|d[eé]riv[eé]|"
    r"obtenu[eé]?|issu[eé]?|produit[eé]?)|d[eé]riv[eé]\w*\s+(?:de|du|des|"
    r"[àa]\s+partir\s+de))\b"
)


_OUTPUT_NUMBER_RE = re.compile(r"(?<![\d.,])\d{1,3}(?:,\d{3})+(?:\.\d+)?|\d+(?:[.,]\d+)?(?![\d])")


_DERIVED_RATE_OPERANDS_RE = re.compile(
    r"(?i)(?:\bde\s+)?(?P<n>\d+(?:[.,]\d+)?)\s+"
    r"(?:(?:succ[eè]s|r[eé]ussites?|cas|[\w-]+)\s+)?"
    r"(?:sur|/)\s*(?P<d>\d+(?:[.,]\d+)?)"
)


_DERIVED_DIFFERENCE_OPERANDS_RE = re.compile(
    r"(?i)\b(?:\u00e9cart|diff[eé]rence|delta|variation)\s+entre\s+"
    r"(?P<a>\d+(?:[.,]\d+)?)\s+(?:et|à)\s+(?P<b>\d+(?:[.,]\d+)?)"
)


def _parse_decimal(token: str) -> Decimal | None:
    """Parse one numeric token using the organ's French decimal convention."""
    if "," in token and "." in token:
        token = token.replace(",", "")
    elif token.count(",") > 1 and all(len(part) == 3 for part in token.split(",")[1:]):
        token = token.replace(",", "")
    else:
        token = token.replace(",", ".")
    try:
        return Decimal(token)
    except Exception:
        return None


def _output_line_numbers(out_text: str) -> list[list[Decimal]]:
    """Return finite numeric values grouped by output line for bounded proofs."""
    rows: list[list[Decimal]] = []
    for line in out_text.splitlines():
        values: list[Decimal] = []
        for match in _OUTPUT_NUMBER_RE.finditer(line):
            value = _parse_decimal(match.group(0))
            if value is not None:
                values.append(value)
        if len(values) >= 2:
            rows.append(values[:20])
    return rows


def _derived_value_proven(norm: str, prose: str, match_pos: int, match_end: int, out_text: str) -> bool:
    """Prove a simple rate or difference from numbers on the same output row.

    The relation must be named in the same markdown line. Candidate operands
    are limited to one output line, and only a named percentage/rate or
    difference is evaluated; arbitrary arithmetic combinations are not tried.
    """
    line_start = prose.rfind("\n", 0, match_pos) + 1
    line_end = prose.find("\n", match_end)
    line = prose[line_start:line_end if line_end >= 0 else len(prose)]
    if not _DERIVED_CONTEXT_RE.search(line):
        return False
    try:
        claimed = Decimal(norm)
    except Exception:
        return False
    places = len(norm.partition(".")[2]) if "." in norm else 0
    tolerance = Decimal("0.5") * (Decimal(10) ** -places)
    is_rate = bool(re.search(r"(?i)%|\b(?:ratio|proportion|pourcentage|taux)\w*\b", line))
    rate_operands = _DERIVED_RATE_OPERANDS_RE.search(line) if is_rate else None
    difference_operands = _DERIVED_DIFFERENCE_OPERANDS_RE.search(line)
    rate_pair = (
        (_parse_decimal(rate_operands.group("n")), _parse_decimal(rate_operands.group("d")))
        if rate_operands else None
    )
    difference_pair = (
        (_parse_decimal(difference_operands.group("a")), _parse_decimal(difference_operands.group("b")))
        if difference_operands else None
    )
    # An output from one source cell is a provenance unit. Values can be
    # printed on separate lines (for example a total and its class counts),
    # but combining operands across unrelated cells would be an unanchored
    # coincidence. The caller passes one cell's text at a time.
    rows = _output_line_numbers(out_text)
    values = [
        value
        for match in _OUTPUT_NUMBER_RE.finditer(out_text)
        if (value := _parse_decimal(match.group(0))) is not None
    ]
    for row in rows:
        for left, right in zip(row, row[1:]):
            candidates: list[Decimal] = []
            if rate_pair == (left, right) and right != 0:
                candidates.append(left / right * Decimal(100))
            if difference_pair == (left, right):
                candidates.append(abs(left - right))
            if any(abs(value - claimed) <= tolerance for value in candidates):
                return True
    # Explicit ``n sur d = p %`` claims are also provable when both operands
    # are printed by the same output cell, even if the output formats them on
    # separate lines. Require the exact pair to occur in the claim itself.
    if rate_pair and rate_pair[1] != 0 and all(value in values for value in rate_pair):
        if abs(rate_pair[0] / rate_pair[1] * Decimal(100) - claimed) <= tolerance:
            return True
    return False


_CELL_ANCHOR_RE = re.compile(r"(?i)\bcell(?:ule)?\s*\[\s*(\d+)(?:\s*[-–]\s*(\d+))?\s*\]")


_SECTION_ANCHOR_RE = re.compile(r"(?i)(?:§|section\s+)(\d+(?:\.\d+)?)(?![\d.])")


def _anchored_output_cells(
    prose: str,
    cells: list[dict],
    markdown_cell: int,
) -> list[tuple[int, str]]:
    """Return distant code outputs explicitly anchored by this markdown cell.

    Cell references bind directly. A unique preceding Markdown section heading
    anchors code cells until the next heading of the same or a higher level.
    Existing unique source-declared section anchors remain supported. Ambiguous
    or missing declarations leave the distant output unproven.
    """
    anchors: set[int] = set()
    for match in _CELL_ANCHOR_RE.finditer(prose):
        first = int(match.group(1))
        last = int(match.group(2) or first)
        # Clamp before constructing the range: prose is untrusted input and a
        # huge cell reference must not allocate an unbounded range/set.
        bounded_first = max(0, first)
        bounded_last = min(last, markdown_cell - 1, len(cells) - 1)
        if bounded_first <= bounded_last:
            anchors.update(range(bounded_first, bounded_last + 1))

    sections = {match.group(1) for match in _SECTION_ANCHOR_RE.finditer(prose)}
    for section in sections:
        headings: list[tuple[int, int]] = []
        heading_re = re.compile(r"(?im)^\s{0,3}(#+)\s+(.+?)\s*#*\s*$")
        section_number_re = re.compile(
            rf"(?i)(?:§\s*|\bsection\s+){re.escape(section)}(?![\d.])"
        )
        for idx, cell in enumerate(cells[:markdown_cell]):
            if cell.get("cell_type") != "markdown":
                continue
            source = "".join(
                cell.get("source", [])
                if isinstance(cell.get("source"), list)
                else [str(cell.get("source", ""))]
            )
            for heading in heading_re.finditer(source):
                text = heading.group(2)
                match = section_number_re.search(text)
                if not match:
                    # Accept conventional numbered headings such as "4.2 Title".
                    match = re.match(r"^\s*" + re.escape(section) + r"(?:\s*[.):-]|\s+)", text)
                if match:
                    headings.append((idx, len(heading.group(1))))
        if not headings:
            # Keep the established source-declared form as a compatibility
            # path; markdown headings take precedence when present.
            declared_cells = []
            for idx, cell in enumerate(cells[:markdown_cell]):
                if cell.get("cell_type") != "code":
                    continue
                source = "".join(
                    cell.get("source", [])
                    if isinstance(cell.get("source"), list)
                    else [str(cell.get("source", ""))]
                )
                if re.search(
                    rf"(?i)\bsection\s+{re.escape(section)}(?![\d.])",
                    source,
                ):
                    declared_cells.append(idx)
            if len(declared_cells) == 1:
                anchors.add(declared_cells[0])
            continue
        if len(headings) != 1:
            continue

        heading_cell, heading_level = headings[0]
        section_end = markdown_cell
        for idx in range(heading_cell + 1, markdown_cell):
            cell = cells[idx]
            if cell.get("cell_type") != "markdown":
                continue
            source = "".join(
                cell.get("source", [])
                if isinstance(cell.get("source"), list)
                else [str(cell.get("source", ""))]
            )
            next_heading = re.search(r"(?m)^\s{0,3}(#+)\s+", source)
            if next_heading and len(next_heading.group(1)) <= heading_level:
                section_end = idx
                break

        anchors.update(
            idx for idx in range(heading_cell + 1, section_end)
            if cells[idx].get("cell_type") == "code"
        )

    result = []
    for idx in sorted(anchors):
        if idx >= markdown_cell or cells[idx].get("cell_type") != "code":
            continue
        output = _output_text(cells[idx].get("outputs") or [])
        if output:
            result.append((idx, output))
    return result


# ---------------------------------------------------------------------------
# #30367 -- famille 2 : EXPRESSIONS DERIVEES EN PROSE
#
# La prose d'un carnet pedagogique calcule : « la demande `328` divisee par
# la capacite `60` donne `5,47` », « le rapport `328/360 = 0,91` », « le
# 2-opt recupere `3,00` unites, soit `0,72 %` du total ». La valeur annoncee
# est le RESULTAT d'une operation que le lecteur recalcule a l'oeil : elle
# n'est pas fabriquee, et l'organe ne doit pas la traiter comme telle.
#
# Deux voies, de la plus forte a la plus faible :
#
# * E -- l'operation est ECRITE dans le meme paragraphe (« 328/360 = 0,91 »).
#   Aucune donnee exterieure n'est necessaire pour verifier l'egalite : le
#   paragraphe se controle lui-meme. C'est la voie la plus forte, et elle
#   est donc sans condition de provenance.
# * N -- la RELATION est nommee sans ecriture complete (« le rapport `0,31` »,
#   « `0,72 %` du total »). Les operandes sont alors des valeurs que le
#   carnet DECLARE (imprimees par une sortie) : sans cette condition, un
#   nombre fabrique trouverait toujours un couple plausible dans le
#   paragraphe, et l'organe perdrait son pouvoir de confrontation.
# ---------------------------------------------------------------------------

# Un operande en prose : un nombre francais (virgule decimale) ou groupe
# par espaces ('2 071'). Le separateur decimal est la virgule ; le point
# reste le point (notation anglo-saxonne des sorties).
_PROSE_OPERAND_RE = re.compile(
    r"(?<![\w.,])(\d{1,3}(?:[   ]\d{3})+(?:[.,]\d+)?|\d+(?:[.,]\d+)?)(?![\d])"
)


# Une operation ecrite entre deux nombres. L'operateur doit avoir un chiffre
# AVANT lui : '-0,7 %' est un nombre negatif, pas une soustraction.
_PROSE_OPERATOR_RE = re.compile(
    r"(?<![\d.,])(\d+(?:[.,]\d+)?)\s*(?P<op>/|\*|×|·|\+|-|−)\s*(\d+(?:[.,]\d+)?)(?![\d])"
)


_PROSE_RATIO_RELATION_RE = re.compile(
    r"(?i)\b(?:rapports?|ratios?|quotients?|fractions?|proportions?|"
    r"divis[eé]es?\s+par|divis[ée]s?\s+par|divisent)\b"
)


_PROSE_DIFFERENCE_RELATION_RE = re.compile(
    r"(?i)\b(?:[ée]carts?|diff[eé]rences?|deltas?|variations?|"
    r"s[ée]parent|s[ée]pare)\b"
)


def _prose_paragraph(prose: str, match_pos: int, match_end: int) -> tuple[int, int]:
    """Bornes du paragraphe (bloc de lignes non vides) qui porte le claim."""
    start = prose.rfind("\n\n", 0, match_pos)
    start = 0 if start < 0 else start + 2
    end = prose.find("\n\n", match_end)
    end = len(prose) if end < 0 else end
    return start, end


def _apply_operator(op: str, left: Decimal, right: Decimal) -> Decimal | None:
    """Evalue une operation binaire ecrite dans la prose."""
    if op == "/":
        if right == 0:
            return None
        return left / right
    if op in ("*", "×", "·"):
        return left * right
    if op == "+":
        return left + right
    if op in ("-", "−"):
        return left - right
    return None


def _prose_derived_value(
    norm: str,
    raw: str,
    prose: str,
    match_pos: int,
    match_end: int,
    printed: set[Decimal],
) -> bool:
    """VRAI si la valeur annoncee est le resultat d'une operation ecrite
    dans le meme paragraphe (voie E) ou d'une relation nommee dont les
    operandes sont declares (voie N).

    La tolerance est celle du calcul de l'organe : la MOITIE d'une unite du
    dernier chiffre affiche ('5,47' tolere 5,4667 ; '21,9' tolere 21,87).
    """
    try:
        claimed = Decimal(norm)
    except Exception:
        return False
    places = len(norm.partition(".")[2]) if "." in norm else 0
    tolerance = Decimal("0.5") * (Decimal(10) ** -places)
    is_rate = raw.rstrip().endswith("%")

    def matches(value: Decimal) -> bool:
        return abs(value - claimed) <= tolerance

    p_start, p_end = _prose_paragraph(prose, match_pos, match_end)
    paragraph = prose[p_start:p_end]

    # --- voie E : l'operation est ecrite dans le paragraphe ----------------
    for match in _PROSE_OPERATOR_RE.finditer(paragraph):
        left = _parse_decimal(_ungroup_number(match.group(1)))
        right = _parse_decimal(_ungroup_number(match.group(3)))
        if left is None or right is None:
            continue
        value = _apply_operator(match.group("op"), left, right)
        if value is None:
            continue
        if matches(value) or (is_rate and matches(value * 100)):
            return True

    # --- voie N : la relation est nommee, les operandes sont declares ------
    relations: set[str] = set()
    if is_rate:
        relations.add("rate")
    if _PROSE_RATIO_RELATION_RE.search(paragraph):
        relations.add("ratio")
    if _PROSE_DIFFERENCE_RELATION_RE.search(paragraph):
        relations.add("difference")
    if not relations:
        return False
    operands: list[Decimal] = []
    for match in _PROSE_OPERAND_RE.finditer(paragraph):
        start = p_start + match.start()
        end = p_start + match.end()
        if start < match_end and end > match_pos:
            continue  # le token du claim lui-meme
        value = _parse_decimal(_ungroup_number(match.group(1)))
        if value is not None:
            operands.append(value)
    if len(operands) < 2:
        return False
    seen = set()
    for index, left in enumerate(operands):
        for right in operands[index + 1:]:
            # Les deux orientations sont essayees : la prose ecrit
            # « recupere `3,00` unites, soit `0,72 %` » (petit sur grand)
            # comme « `417,49` puis `414,49` » (grand sur petit).
            for first, second in ((left, right), (right, left)):
                if (first, second) in seen:
                    continue
                seen.add((first, second))
                if first not in printed or second not in printed:
                    continue
                if "ratio" in relations and second != 0 and matches(first / second):
                    return True
                if "rate" in relations and second != 0 and matches(
                    first / second * 100
                ):
                    return True
                if "difference" in relations and matches(abs(first - second)):
                    return True
    return False


# ---------------------------------------------------------------------------
# #15430 -- monetary / external-fact provenance: a price is a documented
# external fact, never a value the previous code cell measured. Measured
# baseline on GenAI/SemanticKernel + ML (21 notebooks): 14 of 33 findings
# were tariffs ($0.04/image, $0.006/min, $15/1M chars, $2.00/1M tokens,
# ~0.00038$, 0,04 $...), against 1 true positive. Lookahead on the token
# only -- no backtracking (user caution on scan cost).
# ---------------------------------------------------------------------------

# Tariff units that follow the number: '/image', '/min', '/1M', '/mois'...
# Bounded alternation. No '^' anchor: the pattern is applied via
# .match(prose, match_end), which already anchors at that position (a '^'
# would re-assert start-of-string and never fire mid-line).
_TARIFF_UNIT_RE = re.compile(
    r"\s*/\s*(?:"
    r"image|images|min|minute|minutes|mois|month|months|"
    r"1\s?[MmKk]|million|request|appel|call|"
    r"token|tokens|char|chars|mot|mots|word|words|heure|hour"
    r")\b"
)


# Review #15435 (reserve NanoClaw 2026-09-10T03:21:32Z): a bare '/unit'
# proves NOTHING by itself -- '0,7 conflits/min' and '15 tokens/min' are
# derived METRICS, exactly the class-(b) values this organ exists to
# confront with the committed outputs. The unit-direction exemption
# survives ONLY when a bounded lexical context in the surrounding window
# actually establishes price/cost. Closed alternation, deliberately free
# of generic 'par <unit>' phrasings (a metric can be 'par minute' too)
# and of the bare word 'cent' (a French number, not a money word).
_TARIFF_CONTEXT_RE = re.compile(
    r"\b(?:tarifs?|prix|co[uû]ts?|couts?|costs?|price|prices|pricing|"
    r"factur\w*|billing|billed|gratuit\w*|payant\w*|abordable\w*|"
    r"centimes?\b|cents\b|free\s+tier)\b",
    re.IGNORECASE,
)


# Bounded look-around window for the tariff context (fixed offsets: the
# file-wide caution on scan cost applies -- no unbounded search).
_TARIFF_CONTEXT_WINDOW = 120


# A REAL inline-math span carries formula content (a TeX macro, a
# superscript/subscript, an equals sign). A span delimited by two
# currency '$' contains plain prose -- price lists phantom-pair into
# "math" that never was (measured: SK-05 md[17], SK-07 md[22]).
_MATH_CONTENT_RE = re.compile(r"[\\^_={}]")


_CURRENCY_CHARS = "$€£"


# Upper bound of a monetary range: '~$0.08-0.12' -- the second number has
# no '$' of its own; it inherits the provenance of the bound before it.
_MONETARY_RANGE_RE = re.compile(r"\$\s?\d[\d.,]*\s*[-–à]\s*$")


def _is_monetary_value(prose: str, match_pos: int, match_end: int) -> bool:
    """#15430: the numeric match is a PRICE -- a documented external fact
    (currency immediately before it, currency or a tariff unit right after
    it). Never a measurement of the previous code cell's output.

    Both francophone and anglophone layouts are measured in the wild:
    '$0.04/image' and '~0.00038$' / '0,04 $'.

    The BEFORE direction (currency glued to the number, no space) is
    deliberately NOT gated on the math-span walk: a price list
    '(DALL-E: $0.04, Whisper: $0.006, TTS: $15)' carries several '$' that
    the pairwise delimiter walk mispairs into phantom math spans, which
    would un-exempt exactly the cells with the most prices. What separates
    a math delimiter from a currency '$' is the closing one: a '$'
    IMMEDIATELY after the numeric token makes the pair the delimiters of a
    bare inline-math span ('$0.5$', review 2026-09-10) -- sandwiched
    numbers are math and stay checked. The AFTER direction keeps the math
    guard, content-checked (`_MATH_CONTENT_RE`): '$\\times 60 = 52.7$'
    closes a real math span on a digit (DecInfer-01 md[24] collateral)
    and stays guarded; a phantom span of plain prose between two currency
    '$' does not.
    """
    # Currency BEFORE, glued ('$0.04') or spaced ('$ 15'): no math guard
    # (see docstring -- inline math never opens on a bare decimal digit).
    pre = prose[max(0, match_pos - 2):match_pos]
    # Math sandwich '$0.5$' (review 2026-09-10): a '$' immediately before
    # AND right after the numeric token are the delimiters of a bare
    # inline-math span. The opening '$' must not fire the BEFORE shortcut,
    # and without this early return the closing '$' would fire the AFTER
    # one two checks below -- the span itself carries no formula signal
    # (`_MATH_CONTENT_RE`), so no other guard catches it. A real price is
    # never written with a '$' glued after the number: '$0.5$' is math.
    if pre and pre[-1] == "$" and prose[match_end:match_end + 1] == "$":
        return False
    if pre and pre[-1] in _CURRENCY_CHARS:
        return True
    if len(pre) >= 2 and pre[-1] in " \xa0" and pre[-2] in _CURRENCY_CHARS:
        return True
    # Monetary-range upper bound: '~$0.08-0.12 par exécution'.
    if _MONETARY_RANGE_RE.search(prose, max(0, match_pos - 14), match_pos):
        return True
    # AFTER directions stay math-guarded ('$52.7$' is math, not money) --
    # but only for spans that actually look like math. A price pair
    # '(DALL-E: $0.04, ... TTS: $15)' phantom-pairs the '$' delimiters and
    # encloses '0,04 $'-style numbers in a span of plain prose; prose
    # between two currency '$' must not block the currency-after check.
    span = _nearest_math_span(prose, match_pos)
    if span is not None and _MATH_CONTENT_RE.search(span):
        return False
    post = prose[match_end:match_end + 2]
    if post and post[0] in _CURRENCY_CHARS:
        return True
    if len(post) >= 2 and post[0] in " \xa0" and post[1] in _CURRENCY_CHARS:
        return True
    # Review #15435: the unit direction alone is NOT monetary proof (a
    # derived metric like '0,7 conflits/min' must stay checked); it only
    # completes a provenance that the bounded tariff context establishes.
    if _TARIFF_UNIT_RE.match(prose, match_end):
        ctx_start = max(0, match_pos - _TARIFF_CONTEXT_WINDOW)
        ctx_end = min(len(prose), match_end + _TARIFF_CONTEXT_WINDOW)
        return bool(_TARIFF_CONTEXT_RE.search(prose, ctx_start, ctx_end))
    return False


def _ungroup_number(token: str) -> str:
    """Collapse francophone digit grouping ("4 683" -> "4683") so a prose
    operand can be compared to the flat tokens an output prints."""
    t = token.replace(" ", "").replace(" ", "").replace("\xa0", "")
    if t.count(",") == 1 and "." not in t:
        t = t.replace(",", ".")
    return t


_DECIMAL_TOKEN_RE = re.compile(r"(?<![\d.,])\d+[.,]\d+(?![\d,])")


# A number that carries BOTH a comma group and a decimal point uses the comma
# as a thousands separator: French decimals never take a second separator
# after a three-digit group ('19,798.0862' is 19798.0862, not 19.7980862).
# The bare three-digit group ('1,798') stays a decimal -- without a decimal
# point to disambiguate, both readings are legitimate and the francophone
# decimal reading is the dominant one.
_THOUSANDS_WITH_DECIMAL_RE = re.compile(r"(\d{1,3}(?:,\d{3})+)(\.\d+)")


# A grouped integer with SEVERAL comma groups ('3,145,728') is a magnitude
# context, not a precision conflict. A single comma followed by one group
# ('1,7565', '1,756') is NOT one: this repository reads it as the
# francophone DECIMAL (the convention `_normalize_num` documents), so it is
# examined as a decimal and never skipped. Two groups of exactly three
# digits are the only unambiguous thousands grouping.
_THOUSANDS_GROUPED_INT_RE = re.compile(r"^\d{1,3}(?:,\d{3}){2,}$")


# A number of the output, with its own notation preserved:
#   '1750000'      plain integer
#   '3,145,728'    grouped integer (several groups of exactly three digits)
#   '19,798.0862'  grouped integer with a decimal part
#   '1.7565'       english decimal
#   '1,7565'       francophone decimal
# The grouped form is tried first; the trailing negative lookahead keeps
# '1,7565' out of the grouped reading ('1,756' would be followed by a
# digit).
_NUM_TOKEN_RE = re.compile(
    r"(?<![\d.,])(\d{1,3}(?:,\d{3})+(?:\.\d+)?|\d+(?:[.,]\d+)?)(?![\d])"
)


def _rounds_to_claim(norm: str, out_text: str) -> bool:
    """True when an output number rounds to the claimed value.

    The claim carries d decimals, so it is a rounding of an output number
    iff ``|out - claim| <= 0.5 * 10**-d``. Both directions are load
    bearing: a genuine rounding ('1.75' vs '1.7465') must match, and a
    neighbouring value that rounds elsewhere ('1.75' vs '1.7565', nearest
    2-decimal '1.76') must not -- the truncated-prefix test this replaces
    answered 'no' then 'yes', i.e. exactly backwards.
    """
    if "." not in norm:
        return False
    decimals = len(norm.split(".", 1)[1])
    try:
        claim = float(norm)
    except ValueError:
        return False
    half_ulp = 0.5 * 10 ** -decimals
    out_text = _THOUSANDS_WITH_DECIMAL_RE.sub(
        lambda m: m.group(1).replace(",", "") + m.group(2), out_text
    )
    for match in _DECIMAL_TOKEN_RE.finditer(out_text):
        token = match.group(0).replace(",", ".")
        # An output coarser than the claim cannot round UP to it: '1.7'
        # never satisfies '1.75'.
        if len(token.split(".", 1)[1]) < decimals:
            continue
        try:
            value = float(token)
        except ValueError:
            continue
        if abs(value - claim) <= half_ulp + 1e-12:
            return True
    return False


def _fuzzy_present(norm: str, out_text: str) -> bool:
    """A numeric claim may match output via several patterns:
      (a) prefix-of-output: '1.3' matches '1.3B' for magnitude (followed by
          non-digit). A prefix followed by a digit is NOT matched here --
          '1.32 Go' is reached through clause (b), as a rounding, not as a
          magnitude prefix. A prefix SHORTER than the claim ('1.7' for the
          claim '1.75') is matched only for a zero-padded claim ('2.40'
          against '2.4' is the same number).
      (b) rounded value: '0.24' matches '0.2385' (the claim is the output
          number rounded to the claim's own precision), anywhere in the
          output -- not only at its start.
      (c) magnitude-prefix against comma-stripped output: '3.1' matches
          '3,145,728' (output has 3,145,728 = 3.1M, claim is the magnitude
          prefix when thousand separators are stripped). A claim that
          TRUNCATES an output number ('1.75' against '1.7565', which rounds
          to 1.76) is REFUSED here -- see `_has_truncation_conflict` and
          CoursIA #22910.
    The minimum norm length is 3 chars (so '7' / '5' are skipped).
    """
    if len(norm) < 3:
        return False
    # Clause (a): prefix is present in the output, followed by non-digit.
    # A prefix SHORTER than the claim means the output carries a COARSER
    # number than the claim ('1.7' for the claim '1.75'): the claim then
    # asserts a precision the output does not have, and the coarser output
    # cannot support it -- clause (b) refuses it for the same reason
    # ('1.7' never satisfies '1.75'). The one legitimate case is a claim
    # padded with zeros ('2.40' against '2.4' is the same number), so a
    # partial prefix is accepted only when the dropped tail is all zeros.
    for cut in range(len(norm), 2, -1):
        if cut < len(norm) and norm[cut:].strip("0"):
            continue
        prefix = norm[:cut]
        pos = 0
        while True:
            i = out_text.find(prefix, pos)
            if i < 0:
                break
            after = out_text[i + len(prefix):i + len(prefix) + 1]
            if not after or not after.isdigit():
                return True
            pos = i + 1
    # Clause (b): an output number ROUNDS to the norm at the norm's own
    # precision ('0.24' vs '0.2385'). Position-independent: the previous
    # form only inspected the START of the output, so a value cited from a
    # multi-row results table was never matched, and it accepted a
    # neighbouring value that rounds elsewhere ('1.75' vs '1.7565' -> 1.76).
    # Both directions are defects; measured on CoursIA #22769 == #11435.
    if _rounds_to_claim(norm, out_text):
        return True
    # Clause (c): norm is a MAGNITUDE prefix of a large number printed by
    # the output ('3.1' against '3,145,728' = 3.1M, '1.75' against
    # '1750000' = 1.75M).
    #
    # #22910 -- the former form stripped every non-digit of the output into
    # ONE digit run and looked for the claim's digits anywhere inside it.
    # Two defects came with it. (1) The claim's digits could SPAN the
    # decimal point of the output ('1.75' in '1.7565': the run '17565'
    # starts with '175'), which is a TRUNCATION -- a precision the output
    # contradicts -- and not a magnitude. (2) The digits could also span
    # TWO different numbers ('1.75' in '17.2632': the run '172632'
    # contains '17'... '175'), which is a coincidence of digits.
    #
    # #22910 (revue NanoClaw) -- gating the clause on the mere PRESENCE of
    # a comma was itself the defect in francophone notation: a decimal
    # comma ('1,7565') is a comma, so every notebook of this repository
    # re-opened the digit run, while the truncation veto -- which used to
    # skip every comma token -- could not see the very decimal it had to
    # judge.
    #
    # The rule now: the claim's digits must be a PREFIX of the INTEGER PART
    # of one number of the output. That is what makes the two readings
    # separable without consulting the notation at all -- a magnitude has
    # all its significant digits in the integer part ('1750000'), a
    # truncation straddles the point ('1.7565' has integer part '1').
    # The veto below then refuses the claim when the output ALSO prints a
    # decimal that contradicts it.
    if "." in norm and len(norm) >= 3:
        head, tail = norm.split(".", 1)
        combined = head + tail  # e.g. "3.1" -> "31"
        if combined.isdigit():
            for match in _NUM_TOKEN_RE.finditer(out_text):
                token = match.group(1)
                if not _is_magnitude_host(token):
                    continue
                int_digits = token.split(".", 1)[0].replace(",", "")
                if not int_digits.startswith(combined):
                    continue
                tail_len = len(int_digits) - len(combined)
                # Tolerance: a 7-digit "3,145,728" has 5 trailing digits
                # after the magnitude "31". Cap at 12 trailing digits so the
                # magnitude stays bounded.
                if tail_len > 12:
                    continue
                if _has_truncation_conflict(norm, out_text):
                    return False
                return True
    return False


def _is_magnitude_host(token: str) -> bool:
    """True when the token is a LARGE number -- the context clause (c)
    exists to serve ('3,145,728' is 3.1M).

    A plain integer ('1750000') is one. A grouped integer is one when the
    grouping is unambiguous: several groups of exactly three digits
    ('3,145,728'), or a group arbitrated by a decimal point ('19,798.0862'
    -- the point settles the comma as a separator). A SINGLE bare group
    ('1,756', '1,024') stays a francophone DECIMAL: with no point to
    arbitrate, the decimal reading is the dominant one -- and a decimal is
    a precision context, never a magnitude.
    """
    int_part = token.split(".", 1)[0]
    if "," not in int_part:
        return True
    if int_part.count(",") >= 2:
        return True
    return "." in token


def _has_truncation_conflict(norm: str, out_text: str) -> bool:
    """True when an output number carries the claim's digits as a STRICT
    prefix without the claim rounding to it ('1.75' against '1.7565').

    The magnitude clause (c) matches the claim's digits anywhere in the
    output's digit run, so a value the prose has TRUNCATED is silently
    accepted: the output prints 1.7565 (which rounds to 1.76) and the prose
    asserts 1.75. The claim is then a precision the output contradicts, and
    the organ must not treat it as supported (CoursIA #22910).

    Only decimal tokens are examined, in BOTH notations: an anglophone
    '1.7565' and a francophone '1,7565' are the same number, and this
    repository's notebooks use the francophone one predominantly. A grouped
    integer ('3,145,728' -- several comma groups of exactly three digits) is
    a magnitude context, not a precision conflict -- it is the very case
    clause (c) exists to serve, and it carries no decimal part to
    contradict. The integer part must have the same number of digits as the
    claim's, so that '17.56' is not read as a truncation of '1.75'.
    """
    if "." not in norm:
        return False
    claim_int, _, claim_frac = norm.partition(".")
    claim_digits = claim_int + claim_frac
    if not claim_digits.isdigit():
        return False
    for match in _DECIMAL_TOKEN_RE.finditer(out_text):
        token = match.group(0)
        if "," in token:
            # A grouped integer is a magnitude, not a precision: '3,145,728'
            # has no decimal part. A francophone decimal ('1,7565') DOES.
            if _THOUSANDS_GROUPED_INT_RE.match(token):
                continue
            int_part, _, frac_part = token.partition(",")
        else:
            int_part, _, frac_part = token.partition(".")
        if len(int_part) != len(claim_int):
            continue
        digits = int_part + frac_part
        if len(digits) <= len(claim_digits) or not digits.startswith(claim_digits):
            continue
        # A truncation candidate -- unless the claim rounds to that number
        # ('2.40' against '2.400' is the same number, '1.75' against
        # '1.7465' is the genuine rounding handled by clause (b)).
        if not _rounds_to_claim(norm, token):
            return True
    return False
