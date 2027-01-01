#!/usr/bin/env python3
"""Durable anti-regression guard for the "markdown prose quant cites
fabricated values that contradict the previous code cell output" hazard
(c.290 ★★ / c.331 / PR #11435 pathologie FT-02 c10/c20).

Why this tool exists
--------------------

Audit cross-cycle: two open PRs in the same week (c.290 M15 LSTM-vol +
c.331 FT-02 c10/c20) had MARKDOWN prose that cites quantitative values
which contradict the output of the previous code cell.

Example c.331 -- PR #11435 on FT-02-QLoRA-Quantization.ipynb:

* Cell 11 output (real run):
    trainable params: 3,145,728 || all params: 1,318,903,808 || trainable%: 0.2385
    Params entrainables : 3,145,728 (0.44%)
* Cell 10 markdown (PR-diff vs main):
    "...on attend ~3,1 M de parametres entrainnables sur 1,3 Md au total = ~0,24 %"
    -> CORRECT (the value is in the output)
  vs
    "...on attend ~1,2 M de parametres entrainnables sur 1,3 Md au total = ~0,09 %"
    -> INCORRECT (1.2M / 0.09% never appears in the output; the run printed 3,145,728 / 0.2385)

The C.5 rule (prose quantitative anchored on outputs) is unenforceable by
lint alone: a regex cannot tell whether 0.09% is "right" or "wrong" without
reading the code cell. So this script does the JOIN:

  Cell[code] with output -> Cell[markdown] framework -> extract numbers ->
  cross-reference (markdown claim in output?) -> fabrication flag.

Scope: only checks cells of the form

    ... -- ... -- cell[k] : code (with output) -- cell[k+1] : markdown

The script does NOT touch:
  - pure markdown without a previous code cell (literature cells, framed-less)
  - cells where the markdown is a long literature block (it skips markdown
    cells whose source exceeds 800 chars -- the "literature" tell from c.290)
  - cells in ipynb that are not Python (Lean, .NET, Scala, etc. -- the
    output format is opaque to a regex)

The script is read-only on the notebook: it does NOT edit, only classifies.
Notebook verdicts: CLEAN / FABRICATION_DETECTED / CONTRADICTION_DETECTED /
CLAIM_UNPROVEN / ERROR. Individual relational claims are classified as
SUPPORTED / CONTRADICTED / UNPROVEN.
"""

from __future__ import annotations

import argparse
import json
import math
import re
from decimal import Decimal
import sys
from pathlib import Path

# La PREUVE quantitative des valeurs annoncées vit dans un module PUR
# et testé : `scripts/ci/markdown_claims_quantitative.py`. L'organe relit
# les mêmes noms depuis ce module -- une seule définition, deux
# consommateurs, jamais deux copies qui divergeraient.
_CI_DIR = str(Path(__file__).resolve().parent / "ci")
if _CI_DIR not in sys.path:
    sys.path.insert(0, _CI_DIR)
from markdown_claims_quantitative import (  # noqa: E402,F401
    _CELL_ANCHOR_RE,
    _CURRENCY_CHARS,
    _DECIMAL_TOKEN_RE,
    _DERIVED_CONTEXT_RE,
    _DERIVED_DIFFERENCE_OPERANDS_RE,
    _DERIVED_RATE_OPERANDS_RE,
    _MATH_CONTENT_RE,
    _MONETARY_RANGE_RE,
    _NUM_TOKEN_RE,
    _OUTPUT_NUMBER_RE,
    _PROSE_DIFFERENCE_RELATION_RE,
    _PROSE_OPERAND_RE,
    _PROSE_OPERATOR_RE,
    _PROSE_RATIO_RELATION_RE,
    _SECTION_ANCHOR_RE,
    _TARIFF_CONTEXT_RE,
    _TARIFF_CONTEXT_WINDOW,
    _TARIFF_UNIT_RE,
    _THOUSANDS_GROUPED_INT_RE,
    _THOUSANDS_WITH_DECIMAL_RE,
    _anchored_output_cells,
    _apply_operator,
    _derived_value_proven,
    _fuzzy_present,
    _has_truncation_conflict,
    _is_magnitude_host,
    _is_monetary_value,
    _nearest_math_span,
    _output_line_numbers,
    _output_text,
    _parse_decimal,
    _prose_derived_value,
    _prose_paragraph,
    _rounds_to_claim,
    _ungroup_number,
)

# How many previous code cells to scan when a markdown cites a number.
# 3 covers the canonical "interp immediately after code" pattern (c.290) plus
# the common 1-2 cell skip where the prose refers to a slightly earlier output
# (e.g. section 5's chart quoted in section 7's markdown).
WINDOW = 3

# Regex for "numeric claim" in markdown prose. Catches:
#   "0,09 %" / "0.09%" / "0.2385" / "3,1 M" / "3.1B" / "1.42 Go"
#   "75 steps" / "15 epochs" / "69.5s" / "256 tokens"
# Anchored tolerant: comma OR dot, optional SI suffix, optional %/s/epochs/tokens.
#
# #24289 famille A : les tailles s'ecrivent en MAJUSCULES ("3.1B", "1.42 Go",
# "24 ko") ; le suffixe en minuscule d'un nom de carnet ("24b", corpus
# GT-24b) n'est pas une unite d'octets. `(?-i:B)` rend l'octet
# sensible a la casse : "24B" reste une mesure, "24b" cesse d'en etre
# une -- le jeton ne matche plus du tout, la reference de carnet sort
# du champ du detecteur au lieu d'y entrer comme une mesure.
NUMERIC_RE = re.compile(
    r"""
    (?<![A-Za-z0-9])                       # left boundary: not alnum
    \d{1,3}(?:[.,]\d{1,3})?                # integer or 1-decimal or 3-decimal
    (?:[.,]\d+)?                            # optional extended decimals
    \s*
    (?:%|pct|percent|epochs?|steps?|s|sec|seconds?|min|minutes?|h|hours?|ms|Md|(?-i:B)|M|G|K|Go|To|tokens?|params?|bits?)?
    (?![A-Za-z0-9])                       # right boundary
    """,
    re.VERBOSE | re.IGNORECASE,
)

# Optional machine-readable contract for claims that cannot be checked by
# numeric presence alone. Code outputs expose named scalar metrics and the
# adjacent markdown states an explicit relation. JSON is parsed as data only;
# no expression is evaluated.
METRICS_RE = re.compile(r"(?m)^\s*CLAIM_METRICS\s+(\{[^\r\n]*\})\s*$")
CLAIM_CHECK_RE = re.compile(
    r"<!--\s*claim-check\s*:\s*(.*?)\s*-->",
    re.IGNORECASE | re.DOTALL,
)
RELATIONAL_OPERATORS = {"<", "<=", ">", ">=", "==", "!="}

# #24289 famille 2 -- identifiers: "anthropic/claude-haiku-4.5" extracts
# "4.5", which is a model-version component, never a measurement. The tell
# is a word character glued to the number by a slug separator (-, /, _).
_IDENTIFIER_TELL_RE = re.compile(r"[\w][-/_]$")

# #24289 famille 2, suite : un identifiant bibliographique est un
# identifiant comme un slug de modele -- "doi:10.1007/s10288-018-0380-8"
# extrait "10.1007" (et "12.001" dans "2013.12.001") ; "arXiv:1512.06808"
# extrait "1512.06808". Aucun de ces nombres n'est une mesure, et leur
# forme normalisee ne peut figurer dans une sortie. Le motif est etroit :
# un DOI ou un identifiant arXiv entier, pas un nombre qui les avoisine.
_DOI_ID_RE = re.compile(r"(?i)\b10\.\d{4,9}[-/][^\s`'\"<>)\]]+")
_ARXIV_ID_RE = re.compile(r"(?i)\barxiv\s*:\s*\d{4}\.\d{4,5}(?:v\d+)?")

# #24289 famille E -- jetons COMPOSES : le tokeniseur NUMERIC_RE accepte
# plusieurs groupes separes par un point ou une virgule (« 1,2,3 »,
# « 3.1.0 », « 45,22.5 »). La normalisation produit alors « 1.2.3 » ou
# « 3.1.0 » -- une chaine qui n'est PAS un nombre, et qui ne peut donc
# jamais etre presente dans une sortie. Le jeton designe soit une LISTE
# de labels ou de poids (« {1,2,3} », « $[10;5,3,2,1]$ »), soit un
# numero de VERSION (« pythonnet 3.1.0 », « QuikGraph 2.5.0 »), soit un
# couple de valeurs (« (45,22.5) »). Aucun de ces usages n'est une mesure.
#
# Le tell est STRUCTUREL : un nombre unique s'ecrit soit « 12 », soit
# « 1,5 » / « 1.5 », soit « 3,145,728 » (groupement par milliers). Un jeton
# qui porte PLUSIEURS separateurs sans etre un groupement par milliers est
# un composite. Le groupement par milliers est reconnu explicitement pour
# ne pas confondre « 3,145,728 » (une mesure) et « 1,2,3 » (une liste).
_NUMERIC_SUFFIX_RE = re.compile(
    r"\s*(?:%|pct|percent|epochs?|steps?|s|sec|seconds?|min|minutes?|h|hours?|ms|"
    r"Md|B|M|G|K|Go|To|tokens?|params?|bits?)\s*$",
    re.IGNORECASE,
)
_SINGLE_NUMBER_RE = re.compile(r"^\d+(?:[.,]\d+)?$")
_THOUSANDS_GROUPED_RE = re.compile(r"^\d{1,3}(?:,\d{3})+$")
_THOUSANDS_GROUPED_DECIMAL_RE = re.compile(r"^\d{1,3}(?:,\d{3})+[.,]\d+$")
_DOT_GROUPED_RE = re.compile(r"^\d{1,3}(?:\.\d{3})+$")

# #24289 famille 3 -- derivation written in plain sight: the prose carries
# BOTH the operand and the formula that produce the claimed value
# ("4 683² ≈ 21,9 millions de sommets", GT-20c c.16). When the operand is
# printed by the notebook's outputs, the claim is auditable by the reader
# and is not a fabrication finding.
_DERIVATION_SQUARE_RE = re.compile(
    r"(?P<base>\d{1,3}(?:[   ]\d{3})+|\d+(?:[.,]\d+)?)"
    r"\s*(?:²|\^2|\*\*2)\s*(?:≈|=|→)\s*"
    r"(?P<val>\d+(?:[.,]\d+)?)"
)
_DERIVATION_SQUARE_INV_RE = re.compile(
    r"(?P<val>\d+(?:[.,]\d+)?)\s*(?:≈|=|→)\s*"
    r"(?P<base>\d{1,3}(?:[   ]\d{3})+|\d+(?:[.,]\d+)?)"
    r"\s*(?:²|\^2|\*\*2)"
)


def _normalize_num(token: str) -> str:
    """Strip SI suffix, normalize comma->dot, drop trailing dots/zeros.

    Used to expose a comparable form across markdown and output.
    """
    t = token.strip()
    # Strip trailing "% s Md Go etc"
    t = _NUMERIC_SUFFIX_RE.sub("", t)
    # Strip whitespace
    t = t.replace(" ", "").replace("\xa0", "")
    # Normalize commas. The "1,2 M" decimal-comma case (last group = 1-3 digits,
    # decimal) is the dominant francophone case; the "3,145,728" thousands case
    # is rarer. Test fixture pins: "3,145,728" -> "3145.728" (last comma = decimal,
    # not thousands -- ambiguous, but matches c.290 output text). Strategy:
    # join all but last segment with no separator, last segment prefixed with ".".
    if t.count(",") >= 1:
        comma_parts = t.split(",")
        # Drop thousand separators in middle (3-digit groups), then treat the
        # LAST comma as decimal point (francophone convention):
        # "3,145,728" -> "3" + ".145" + ".728" -> we keep "3.145.728" as
        # an artifact of our flattening. But the test pins "3145.728" --
        # meaning the FIRST comma is thousands, the LAST is decimal.
        # Resolve by: if there are >1 commas and middle groups are 3 digits,
        # drop those middle commas; keep last as decimal.
        if len(comma_parts) >= 3 and all(len(p) == 3 and p.isdigit() for p in comma_parts[1:-1]):
            # Drop middle thousand-separator commas; last becomes decimal.
            # "3,145,728" -> "3" + "145" + ".728" = "3145.728".
            head = "".join(comma_parts[:-1])
            tail = "." + comma_parts[-1]
            t = head + tail
        else:
            # Decimal comma (single or last is decimal)
            t = ".".join(comma_parts)
    return t


def _substantive(norm: str) -> bool:
    """A 'substantive' numeric claim is one whose magnitude is not ambiguous
    with section markers, footnotes, or list indices. Empirical floor:
    - len >= 4 (so '7' / '01' / '5' are skipped: section markers, FT-01 identifier)
    - OR len == 3 with a non-trivial decimal form (e.g. '3.1', '0.9', '1.3')
      -- these are real magnitudes: 'OPT-1.3B', 'LoRA r=3.1', etc.
    - not just '0' / '0.0' / '0.00' (zero is rarely a substantive claim)
    """
    if norm in {"0", "0.0", "0.00", "0.000", "0.0000"}:
        return False
    if len(norm) >= 4:
        return True
    if len(norm) == 3 and "." in norm:
        # Short decimal like '3.1' / '0.9' / '1.3' are real magnitudes.
        return True
    return False


def _unit_bearing(raw: str, prose: str, match_end: int) -> bool:
    """Review #15435: only a DERIVED RATE ('15 tokens/min', '75 steps/s')
    lifts the ``_substantive`` floor -- a rate is computed, never directly
    observed, which is exactly the class-(b) metric the organ exists to
    confront. The floor stays for simple quantities ('16 tokens', '400ms')
    and for single-letter SI suffixes ('3 M' -- French elision collisions).
    The rate is recognised by a multi-character unit on the number itself
    followed by '/<unit>' right after the match."""
    tail = re.sub(r"^\d[\d.,]*\s*", "", raw.strip(), count=1)
    if not tail or (len(tail) == 1 and tail.isalpha()):
        return False
    return bool(re.match(r"\s*/\s*[A-Za-z]", prose[match_end:]))


def _normalize_output_text(out_text: str) -> str:
    """Rewrite comma-formatted numbers in an output text to their _normalize_num
    form (#12076): francophone decimal commas ('1,8260' -> '1.8260') and
    anglophone thousands ('3,145,728' -> '3145.728') -- the same heuristic the
    CITED token already goes through. Used for the direct search only: a claim
    normalized to '1.8260' used to be searched against the RAW output ('1,8260')
    and only survived through the fuzzy fallback, whose clause (c) caps the
    magnitude run at 12 digits -- making the verdict depend on how many digits
    happen to follow in the same output."""
    return re.sub(
        r"(?<![A-Za-z0-9])\d+(?:,\d+)+(?![A-Za-z0-9])",
        lambda m: _normalize_num(m.group(0)),
        out_text,
    )


_LIT_MARKERS = (
    "## bibliographie", "## references", "## pour aller plus loin",
    "## further reading", "## sources", "## liens",
    "## webographie", "## ressources complementaires",
)


def _lit_marker_pos(source: str) -> int:
    """Return the byte offset of the FIRST literature header in source, or -1.

    The header must sit on its own line (preceded by start-of-string or newline).
    This avoids false positives like a Markdown link whose anchor happens to read
    '...see sources for...' mid-sentence.
    """
    titles = "|".join(re.escape(marker[3:]) for marker in _LIT_MARKERS)
    heading = re.search(rf"^#{{1,6}}[ \t]+(?:{titles})", source, re.IGNORECASE | re.MULTILINE)
    return heading.start() if heading else -1


def _lit_skip(source: str) -> bool:
    """Tell: is THIS markdown cell purely a literature block?

    The literature exemption only applies when the bibliography header opens the
    cell (#17830). If a pedagogical cell ends with a `## Sources` tail, the
    pedagogical portion must still be scanned -- c.290-style false negatives
    hide there. Cells under 200 chars whose header sits within the first 80
    chars of content (after leading whitespace) qualify as lit-only.
    """
    pos = _lit_marker_pos(source)
    if pos < 0:
        return False
    head = source[:pos].strip()
    return len(head) < 200


def _is_md_heading_line(line: str) -> bool:
    """A markdown heading line starts with #. Numbering like '## 7. Comparaison'
    is structural, not a quantitative claim."""
    return line.lstrip().startswith("#")


def _strip_fenced_blocks(src: str) -> str:
    """Drop fenced examples while preserving ordinary markdown prose."""
    kept: list[str] = []
    in_fence = False
    for line in src.splitlines():
        if line.strip().startswith("```"):
            in_fence = not in_fence
            continue
        if not in_fence:
            kept.append(line)
    return "\n".join(kept)


def _strip_md_structure(src: str) -> str:
    """Drop headings, fenced examples, and table rows before scanning prose."""
    return "\n".join(
        line
        for line in _strip_fenced_blocks(src).splitlines()
        if not _is_md_heading_line(line) and not line.lstrip().startswith("|")
    )


# Tokens that, when appearing immediately before a number, mark the
# number as a version reference (not a quantitative claim). Case
# insensitive, word-boundary anchored. The list is OPEN: c.366 FP
# manifest opened on SMT-LIB 2.6, Python 3.10, .NET 9.0, PEP 8,
# Mathlib 4, CUDA 12.x, pandas 2.x, Version=10.0.0, v2.5, Lean 4.
# #15430: extended to 'Semantic Kernel' / 'SK' (11 measured FPs:
# 'SK 1.39+', 'Semantic Kernel 1.30+', 'Microsoft.SemanticKernel 1.60.0').
# c.415 (#11873): extended to cover LLM model names where the trailing
# digit is a version suffix, not a measurement (GPT-3.5, LLaMA-2, Mistral-7B,
# Claude-3, Gemini-1.5, Mixtral-8x7B, Phi-3, Llama-3.1, Gemma-2, etc.).
_VERSION_PREFIX_RE = re.compile(
    r"(?i)\b(?:"
    r"smt[-\s]?lib|sm[-\s]?lib|smlib|pep\b|python\b|\.?net\b|mathlib\b|"
    r"cuda\b|pandas\b|pytorch\b|numpy\b|scipy\b|transformers\b|peft\b|"
    r"bitsandbytes\b|huggingface\b|onnx\b|tensorflow\b|opencv\b|rust\b|"
    r"cargo\b|java\b|scala\b|kotlin\b|haskell\b|fsharp\b|f#|lean\b|"
    r"pypy\b|node\.?js?|golang\b|swift\b|angular\b|react\b|next\.?js?|"
    r"nuxt\b|svelte\b|spark\b|jupyter\b|latex\b|tex\b|miktex\b|"
    r"matlab\b|simulink\b|qt\b|kde\b|gnome\b|wayland\b|x11\b|"
    r"semantic\s*kernel(?:\.\w+)+\b|semantic\s*kernel\b|\bsk\b|"
    r"sqlite\b|mysql\b|postgres\b|redis\b|kafka\b|nginx\b|apache\b|"
    r"tomcat\b|maven\b|gradle\b|eslint\b|prettier\b|webpack\b|vite\b|"
    r"rollup\b|v\b|version\b|ver\b|release\b|rel\b|"
    # LLM / model name families (c.415 #11873). Names end right before the
    # trailing version digit: GPT-3.5 / GPT-4 / Claude-3 / Mistral-7B /
    # LLaMA-2 / Llama-3.1 / Mixtral-8x7B / Phi-3 / Gemma-2 / Qwen-1.5 etc.
    r"gpt\b|chatgpt\b|claude\b|mistral\b|mixtral\b|llama\b|llama\b|"
    r"qwen\b|gemini\b|gemma\b|phi\b|deepseek\b|command\b|sonar\b|"
    r"falcon\b|bert\b|roberta\b|t5\b|bloom\b|opt\b|starcoder\b|"
    r"codellama\b|vicuna\b|wizardlm\b|orca\b|yi\b|zephyr\b|"
    # #35704 D : versions de standards/outils/distributions citees en
    # prose (SPARQL 1.1, RDF 1.1, Tweety 1.28, Claude Fable 5.2,
    # Ubuntu 22.04). Verifie sur le corpus 2026-12-29 : chaque
    # occurrence est une version, jamais une valeur mesuree.
    r"sparql\b|rdf\b|tweety\b|fable\b|ubuntu\b"
    r")`?\s*[=:=]?\s*[-]?\s*$"
)


# Tokens that mark a number as a SECTION reference ("La section 4.5",
# "(§3.2)") rather than a quantitative claim. A section pointer is
# structural -- it names another part of the document -- and must not
# be cross-referenced against the previous code cell's output.
# c.421 / #12093: GT-16 4/4 FPs were all of this form. A short decimal
# like '4.5' passes the _substantive short-decimal test and used to be
# reported as fabricated.
_SECTION_REF_PREFIX_RE = re.compile(
    r"(?i)(?:\b(?:section|sous[- ]?section|chapitre|chapter|annexe|appendix|"
    r"partie|part|module|unite|unit|etape|legon|lesson|titre|semaine|week|"
    r"tranche|volet|"
    # #24289 : bibliographic pointers. A theorem, definition, remark,
    # proposition, corollary, lemma, figure, equation, exercise, algorithm
    # or table number names a PLACE in the document, never a measured value
    # -- same structural status as a section. Measured on GameTheory/**
    # (2026-12-03): every such finding in the corpus was a false positive
    # ("Th. 12.1", "Definition 10.2", "Rem. 11.1", "Fig. 10.9",
    # "lemme 3.6", "exercice 7.5"). The abbreviated forms are real, hence
    # the short tokens and the optional dot.
    # "exemple"/"example" is deliberately ABSENT: "par exemple 0,5" is an
    # everyday French way to state a VALUE, not a pointer to "Example 0.5"
    # (measured on Coalitions-03: the token swallowed a real quota claim).
    # #24289 famille F : les formes AU PLURIEL ont ete ajoutees le
    # 2026-12-07 -- la regle ne reconnaissait que le singulier, alors que la
    # prose citait couramment « les theoremes 3.4 et 3.7 », « les propositions
    # 3.1, 3.2 et 5.1 », « les exos 11.1 et 11.2 », « remarques 5.5-5.6 »,
    # « exercices 5.12-5.14 ». Meme statut structurel que le singulier : un
    # renvoi a un endroit du document, jamais une valeur mesuree (les 15
    # findings concernes sur GameTheory/** etaient des faux positifs).
    # « figures » et « tables » restent ABSENTS au pluriel : en francais
    # « les figures 3,4 » peut vouloir dire « les nombres 3,4 ».
    r"th[eé]or[eè]me|theorem|thm|th|"
    r"d[ée]finition|definition|def|d[ée]f|"
    r"remarque|remark|rem|"
    r"proposition|prop|"
    r"corollaire|corollary|cor|"
    r"lemme|lemma|lem|"
    r"figure|fig|"
    r"[ée]quation|equation|eq|"
    r"exercice|exercise|"
    r"algorithme|algorithm|algo|"
    r"tableau|table|"
    r"th[eé]or[èe]mes|theorems|thms|"
    r"d[ée]finitions|definitions|defs|"
    r"remarques|remarks|"
    r"propositions|props|"
    r"corollaires|corollaries|cors|"
    r"lemmes|lemmas|lems|"
    r"[ée]quations|equations|eqs|"
    r"exercices|exercises|exos|"
    r"algorithmes|algorithms|algos|"
    r"tableaux|"
    # #35704 B : renvois a un endroit du document (cellule, notebook,
    # carnet, code, probleme, serie), pas des valeurs mesurees. Verifie
    # sur le corpus 2026-12-29 : chaque occurrence de ces mots suivis
    # immediatement d'un entier ou d'un numero a point decimal de partie
    # entiere >= 1 est un renvoi (cellule 4.1, notebook 3.4, du code 5.3,
    # probleme 13.1, serie 2.9-ML...). Un decimal de partie entiere 0
    # (« La cellule 0.72 est significative ») ou a virgule reste une
    # valeur a controler : `_is_section_reference` le refuse (secretary
    # c0471). « code » seul n'epouse pas un decimal suivi d'une unite :
    # seule l'adjacence compte.
    r"cellule|cellules|notebook|notebooks|carnet|carnets|code|codes|"
    r"probl[eè]me|probl[eè]mes|problem|problems|"
    r"s[eé]rie|s[eé]ries|serie|series|"
    # #35704 C : renvois a un texte exterieur (ch. 5.4 du manuel,
    # e.q. 5.26, AIMA 19.3). Meme statut structurel : un endroit cite,
    # jamais une valeur mesuree.
    r"ch|aima|"
    r"[ée]q|"
    # #35704 A : « l'identite (15.6) » etait signale deux fois -- le mot
    # manquait du vocabulaire. Renvoi bibliographique comme l'equation.
    # La forme parenthesee (« identite (15.6) ») est la charge de
    # `_is_structural_pointer` (#35701) : son segment exige la
    # parenthese fermee juste apres le numero, une unite (« (3.1 %) »)
    # laisse donc la valeur a controler. Le motif commun ne traite que
    # la forme immediate, sans parenthese ouvrante.
    r"identit[eé]|identite"
    r")\b\.?\s*|§)\s*$"
)


# Un horodatage `hh:mm:ss` (duree, time-code, timestamp de source) porte
# TROIS jetons numeriques qui ne sont pas des mesures. La classe « nombre
# a deux chiffres » de `00:53:55` produisait un faux positif de derivation
# non prouvee sur chaque carnet citant un horodatage (#30598, carnet
# Drake-01). On ignore tout jeton situe DANS un horodatage complet ; un
# nombre isole reste un nombre.
#
# La forme retenue est volontairement etroite (deux groupes de deux
# chiffres) : un ratio « 3:45 » isole reste detectable.
_TIMESTAMP_RE = re.compile(r"(?<![\d:])\d{1,2}:\d{2}:\d{2}(?![\d:])")


def _is_timestamp_token(prose: str, match_pos: int, match_end: int) -> bool:
    """Return True if the numeric match at [match_pos, match_end) is one of
    the components of an `hh:mm:ss` timestamp.

    Such a token is a POSITION in a time, never a measurement: it must not
    be confronted with the previous code cell's output. #30598."""
    for m in _TIMESTAMP_RE.finditer(prose):
        if m.start() <= match_pos and match_end <= m.end():
            return True
    return False


def _is_version_token(prose: str, match_pos: int) -> bool:
    """Return True if the numeric match at `match_pos` follows a version
    prefix token (SMT-LIB, Python, .NET, v, Version=).

    Looks at the 30 chars BEFORE the match, looking for the deepest
    version-prefix token that ends right before the match. Used to skip
    false positives where the markdown prose names a software version,
    not a measurement. c.366 / #11694."""
    prefix_start = max(0, match_pos - 30)
    prefix = prose[prefix_start:match_pos]
    # rstrip only trailing whitespace -- the regex anchors on 'end of
    # stripped prefix' so the literal token must be the LAST thing in
    # the prefix.
    stripped = prefix.rstrip()
    if not stripped:
        return False
    # Haiku model identifiers often omit "Claude" in prose ("LLM
    # haiku-4.5"). Require that model context so the ordinary word "haiku"
    # does not exempt an unrelated number.
    haiku_suffix = re.search(r"(?i)\b(?:claude[-/])?haiku\s*-?\s*$", stripped)
    if haiku_suffix and (
        re.search(r"(?i)\b(?:LLM|mod[eè]le|model)\b", prefix)
        or re.search(r"(?i)\bclaude[-/]haiku\s*-?\s*$", stripped)
    ):
        return True
    return bool(_VERSION_PREFIX_RE.search(stripped))


def _is_section_reference(
    prose: str, match_pos: int, match_end: int | None = None
) -> bool:
    """Return True if the numeric match at `match_pos` is a section reference
    ("La section 4.5", "(§3.2)") -- a pointer to another part of the document,
    not a quantitative claim. c.421 / #12093 (GT-16 4/4 FP).

    Looks at the 40 chars BEFORE the match; if the deepest section-marker
    token ends right before the number, the number names a section, not a
    measurement. The marker may be a word ("section", "annexe") or the §
    glyph directly abutting the number ("§3.2").

    Scope, when `match_end` is given: the exemption covers only an INTEGER
    (no separator) or a DOT-decimal whose integer part is >= 1. A decimal
    with integer part 0 ("La cellule 0.72 est significative") or a
    comma-decimal ("0,72") is a measured value, never a pointer -- the
    numbering of sections, cells and theorems starts at 1. This is the
    negative control demanded by secretary c0471 (#35724).
    """
    if match_end is not None:
        token = prose[match_pos:match_end]
        if re.match(r"^\d*,\d", token) or re.match(r"^0\.\d", token):
            return False
    prefix_start = max(0, match_pos - 40)
    prefix = prose[prefix_start:match_pos]
    stripped = prefix.rstrip()
    if not stripped:
        return False
    return bool(_SECTION_REF_PREFIX_RE.search(stripped))


# Hints that mark an inline-code span as QUOTED text (exception message,
# version string, file path) rather than a measurement. The detector MUST
# skip these: the notebook reports a literal text, not a number it
# measured. c.366 / #11694.
_EXCEPTION_HINT_RE = re.compile(
    r"(?:" r"Exception|Error|Version=|FileNotFound|PermissionError|"
    r"ModuleNotFound|ImportError|OSError|RuntimeError|TypeError|"
    r"ValueError|KeyError|ServerError|ClientError|CudaError|"
    r"NaN|Inf|\.dll|\.so|\.jar|\.exe|\.pdb|\.lib|"
    r":[\\\\/]|\\\\Users\\\\|/Users/|:\\\\|/home/|Traceback|"
    r"assembly|Framework|version|FATAL"
    r")",
    re.IGNORECASE,
)

# Tightened hint set used ONLY for the LINE-scoped fallback. We restrict
# it to strongly-quoted-text signals so a line that happens to say
# "kernel" or "error" doesn't suppress unrelated legitimate numerics on
# the same line.
_EXCEPTION_LINE_HINT_RE = re.compile(
    r"(?:Exception|Version=|FileNotFound|Traceback|assembly)\b",
    re.IGNORECASE,
)


def _in_exception_code_span(prose: str, match_pos: int, match_end: int) -> bool:
    """Return True if the numeric match sits inside an inline code span
    (between two backticks) whose text carries an exception/version/path
    hint. The span is then QUOTED text, not a measurement.

    NOTE: the first argument MUST be `prose` (the markdown source with
    structural lines stripped by `_strip_md_structure`), not the raw
    cell source. The match positions `match_pos` / `match_end` are
    computed against `prose` (see c.415-L1 ★★). Passing the raw cell
    source under the misleading name `src` was a c.366 latent bug --
    offsets in the prose-stripped text don't match the raw source when
    headings / table headers / fences were removed, and the line
    fallback (`line_start = src.rfind("\\n", 0, match_pos) + 1`) would
    point to the wrong line. The productive call site (l. below) has
    always passed `prose` correctly; this rename pins the contract.

    Detection: trace the inline code span containing `match_pos` by
    counting backticks from the START of the cell (markdown inline
    spans are toggled by pairs of backticks; unescaped single backticks
    delimit span boundaries). If the matched span text carries a hint,
    the number is quoted. c.366 / #11694.

    Fallback: if the SPAN check misses (e.g. quoted assembly string
    "FSharp.Core.dll 10.x, assembly 10.0.0.0" outside any backtick pair),
    look at the surrounding LINE -- if the same line carries a hint,
    the line is reporting a literal text it saw, not measuring. We bound
    the hint-fallback to a single line so legitimate prose numbers on
    unrelated lines stay detected.
    """
    span_text = _nearest_inline_code_span(prose, match_pos)
    if span_text is not None and _EXCEPTION_HINT_RE.search(span_text):
        return True
    # #15430: a code span whose ENTIRE content is a dotted version number
    # ('`1.60.0`' pinned for a NuGet package) is a quoted pin, not a
    # measurement. At least TWO dot groups are required: a one-dot span
    # ('`0.21`', '`6.5`') is overwhelmingly a cited RESULT value (ML-2.12
    # 'seuil optimal `0.21`', 'coût attendu minimal `153.0`' -- measured
    # false negatives of the lax {1,3} form) and stays checked;
    # 'version 1.60.0' in plain prose keeps the version-prefix path; a
    # mixed span ('audio 1.2 s') stays checked.
    if span_text is not None and re.fullmatch(
            r"v?\d+(?:\.\d+){2,3}[+-]?", span_text.strip()):
        return True
    # Line-scoped fallback: same-line carries a strongly-quoted-text
    # signal (Exception / Version= / FileNotFound / Traceback / "assembly
    # 10.0.0.0" pattern). Distinguishes "talking about a 4.5 in prose"
    # from "quoting a file that says Version=10.0.0".
    line_start = prose.rfind("\n", 0, match_pos) + 1
    line_end = prose.find("\n", match_end)
    if line_end < 0:
        line_end = len(prose)
    line = prose[line_start:line_end]
    return bool(_EXCEPTION_LINE_HINT_RE.search(line))


def _nearest_inline_code_span(prose: str, pos: int) -> str | None:
    """Walk backticks inside a 200-char window around `pos` to find the
    enclosing inline code span (single-backtick convention); return its
    text or None if the position is not inside a span.

    Algorithm: collect backtick positions in [pos-200, pos+200). Find
    a PAIR (open, close) such that open < pos < close and no other
    opening between open and pos. Return prose[open+1:close].
    """
    WIN = 200
    lo = max(0, pos - WIN)
    hi = min(len(prose), pos + WIN)
    window = prose[lo:hi]
    # Find all backtick positions within the window (offset back to
    # absolute by adding lo).
    ticks = [lo + i for i, c in enumerate(window) if c == "`"]
    # Locate pos within the global list
    pos_idx = -1
    for i, t in enumerate(ticks):
        if t <= pos:
            pos_idx = i
        else:
            break
    if pos_idx < 0:
        return None
    # pos sits AFTER ticks[pos_idx]. If that tick is the OPENING of a
    # span, find the NEXT tick in ticks (the closing one). The span
    # contains pos iff ticks[pos_idx] < pos < ticks[pos_idx + 1].
    if pos_idx + 1 >= len(ticks):
        return None
    open_pos = ticks[pos_idx]
    close_pos = ticks[pos_idx + 1]
    if open_pos >= pos or close_pos <= pos:
        return None
    # If there is a tick between open_pos and pos with no matching
    # closing on the same side, the span structure is ambiguous;
    # still take the immediately enclosing pair -- it's what
    # markdown renderers do for adjacent spans.
    return prose[open_pos + 1:close_pos]


# c.415 (#11873): three additional pedagogical-prose FP families identified
# in the 72%-FP-rate measurement. Each filter is line-scoped (looks at the
# same line that contains the numeric match) so it cannot suppress
# legitimate numerics on adjacent lines.
#
# Family A: imperative value lists. The prose gives the student a list of
# values to try ("remplacez X par 0.5, 1.0, 2.0", "tester avec 0, 1, 2",
# "choisir parmi 0.1, 0.5, 1.0"). These are not measurements of the
# previous code cell's output; they're exercise parameters.
_IMPERATIVE_LIST_HINT_RE = re.compile(
    r"(?i)\b(?:"
    r"remplacez|remplacer|testez|tester|essayer|essai[ez]?|"
    r"choisir|choisissez|utilisez|utiliser|entrez|entrer|saisir|saisissez|"
    r"fixer|fixez|r[ée]gler|param[ée]tre|valeur[s]?|compris[e]?s?|"
    r"intervalle|plage|bornes?|"
    r"entre|parmi|list[ée]e?s?|"
    r"option[s]?|possibilit[ée]s?|"
    r"multipliez|multiplier|ajustez|ajuster|faites|faire|"
    r"variez|varier|modifiez|modifier|changez|changer"
    r")\b"
)

# Family B: legend / scale definitions. The prose defines a numeric
# anchor for the reader ("1.0 = parfaitement cohérente", "0.0 = hors-sujet",
# "score 0 = aucun, 5 = excellent"). These are axis labels, not claims
# about the previous code cell's output.
_LEGEND_DEFINITION_RE = re.compile(
    r"[=:]\s*(?:parfait|absent|aucun|excellent|moyen|bon|mauvais|"
    r"faible|[ée]lev[ée]|n[ée]gligeable|maximum|minimum|"
    r"hors[- ]sujet|"
    r"\d+\s*=\s*\d+)"
    r"|(?:coh[ée]rent|risque|impact|qualit[ée]|pertinence)"
    r"\s*\(?\s*\d",
    re.IGNORECASE,
)

# Family C: threshold / bound expressions. The prose qualifies a number
# with a comparison operator ("confiance >= 0.8", "score <= 0.5",
# "valeur > 1.0", "< 0.1"). These are decision thresholds, not measurements.
_THRESHOLD_OP_RE = re.compile(
    r"[<>≤≥]=?\s*\d|\d\s*[<>≤≥]=?",
)

# Family D (#14905): grid coordinates inside parentheses, like
# '(2,2)' / '(1,1)', are TUPLES (cell positions), not francophone decimals.
# _normalize_num collapses '(2,2)' -> '2.2', so the detector searches for a
# '2.2' that never exists in the 3x3-grid code output and flags a legitimate
# prose coordinate as fabricated (DecPyMC-07 md[67]: 'un but en (2,2) et un
# obstacle en (1,1)'). Criterion (acceptance #14905): a SINGLE digit on each
# side of a comma, wrapped in a parenthesized pair. '(0,75)' -- two digits
# after the comma -- is a genuine decimal and stays eligible.
_COORD_TUPLE_RE = re.compile(r"\(\s*\d\s*,\s*\d\s*\)")


def _line_around(src: str, match_pos: int, match_end: int) -> str:
    """Return the source line containing the [match_pos, match_end) span.

    Line boundaries are LF (markdown source is LF on disk for this repo).
    Trailing CR is stripped from the returned line so Windows checkouts
    don't carry \r into the regex search.
    """
    line_start = src.rfind("\n", 0, match_pos) + 1
    line_end = src.find("\n", match_end)
    if line_end < 0:
        line_end = len(src)
    return src[line_start:line_end].rstrip("\r")


def _is_imperative_list_value(src: str, match_pos: int, match_end: int) -> bool:
    """Family A (c.415 #11873): the numeric match sits inside an imperative
    list of values given as exercise parameters. We require BOTH:
      1. The same line carries an imperative verb hint (Family A list).
      2. The numeric match is preceded within ~30 chars by a `par` /
         `parmi` / `entre` / comma that signals a list position (so we
         don't suppress a legitimate measurement on a line that ALSO
         happens to say "remplacez" elsewhere).

    Returns True only when both signals are on the same line.
    """
    line = _line_around(src, match_pos, match_end)
    if not _IMPERATIVE_LIST_HINT_RE.search(line):
        return False
    # The list signal: 'par 0.5, 1.0, 2.0' / 'parmi 0, 1, 2' /
    # 'between 0.1 and 1.0'. Look in the 30 chars BEFORE the match for
    # a list-position marker (preceded by comma / 'par' / 'parmi' /
    # 'entre' / 'or' / 'et').
    pre_start = max(0, match_pos - 30)
    pre = src[pre_start:match_pos]
    if re.search(r"[,;]\s*$", pre):
        return True
    if re.search(
        r"(?i)\b(?:par|parmi|entre|or|et|ou|and|or)\s*$",
        pre,
    ):
        return True
    # The numeric might be the FIRST item in the list: 'remplacez X par 0.5, 1.0, 2.0'.
    # The line hint check above already covers this -- 'remplacez' + line
    # + numeric == exercise parameter.
    return False


def _is_legend_equation(src: str, match_pos: int, match_end: int) -> bool:
    """Family B (c.415 #11873): the numeric match is part of a legend or
    scale definition (`X = ...` / `X: ...` / `score (0/5)`).

    Returns True when the line matches `_LEGEND_DEFINITION_RE` AND the
    numeric sits within ~20 chars of the colon/equals delimiter.
    """
    line = _line_around(src, match_pos, match_end)
    if not _LEGEND_DEFINITION_RE.search(line):
        return False
    # Bounded by proximity: the numeric sits within 20 chars of the `=`
    # or `:` (the legend delimiter) EITHER before OR after. This avoids
    # suppressing legitimate prose numbers on a line that ALSO has a
    # legend elsewhere. The legend pattern is `1.0 = parfaitement ...`
    # (delimiter AFTER numeric) or `score (0.5 = ...)` -- check both
    # directions on the same line.
    pre_start = max(0, match_pos - 20)
    post_end = min(len(src), match_end + 20)
    window = src[pre_start:post_end]
    # Case A: numeric precedes the delimiter: `1.0 = ...`
    if re.search(r"\d\s*[=:]\s*\D", window) or re.search(r"\d\s*[=:]\s*\d", window):
        return True
    # Case B: numeric follows the delimiter: `coherent: 0.5`
    if re.search(r"[=:]\s*\d", window):
        return True
    return False


def _is_threshold_expression(src: str, match_pos: int, match_end: int) -> bool:
    """Family C (c.415 #11873): the numeric match sits adjacent to a
    comparison operator (>=, >, <=, <, >=, ≤, ≥), forming a threshold
    specification rather than a measurement.

    Returns True when `_THRESHOLD_OP_RE` matches within +/- 5 chars
    of the numeric match.
    """
    pre_start = max(0, match_pos - 5)
    post_end = min(len(src), match_end + 5)
    span = src[pre_start:post_end]
    return bool(_THRESHOLD_OP_RE.search(span))


# ---------------------------------------------------------------------------
# #14905 Family D -- input numbers: legitimately absent from the output
# because they are inputs (hyperparameters, problem specifications). A class
# distinct from the coordinate fix (different cause, separate filter -- the
# issue pins this separation). Measured instances on DecPyMC-07:
#   md[15]/md[19]  '$\gamma = 0.9$' / '$V_1 = \gamma(0.8 + 0.2\,V_1)$'
#   md[36]         '`[0.2, 0.4, 0.6, 0.8, 0.5]`' (arm means = problem spec)
#   md[38]         'Bras 1=0.3, Bras 2=0.5' (enumerated environment spec)
# ---------------------------------------------------------------------------

# Greek macros name parameters (gamma, lambda, ...), not cited metrics.
_GREEK_MACRO_RE = re.compile(
    r"\\(?:alpha|beta|gamma|delta|epsilon|varepsilon|zeta|eta|theta|"
    r"vartheta|iota|kappa|lambda|mu|nu|xi|rho|varrho|sigma|varsigma|"
    r"tau|upsilon|phi|varphi|chi|psi|omega)\b"
)


# Definition-introduction context for D1. A greek assignment is an INPUT only
# when the prose introduces it as such; the same form carries a CITED
# posterior elsewhere (fleet collateral, PyMC-08 md[11] '(perdant,
# $\mu = 20.8$)' -- an estimated TrueSkill mean, absent from the output
# window: flagging it is the organ's job, not a FP). Gate on the line.
_MATH_DEF_HINT_RE = re.compile(
    r"(?i)\b(?:avec|soit|posons|fixons|fix\w*|choisis\w*|"
    r"param\w*|hyperparam\w*|valeur\s+de|d[ée]fini\w*)\b"
)


def _is_math_parameter_definition(prose: str, match_pos: int, match_end: int) -> bool:
    """Family D1 (#14905): the match sits inside a `$...$` span that is a
    parameter DEFINITION -- an `=` whose LHS is a greek macro
    (`$\\gamma = 0.9$`) or a subscripted symbol (`$V_1 = ...$`), introduced
    by a definition verb on the line ('avec', 'soit', 'fixe', 'parametre').

    Two measured discriminators, both from fleet collateral:
    - a latin unsubscripted metric (`$R^2 = 0.85$`) is a citation -- no
      symbol LHS, stays checked;
    - a greek symbol holding an ESTIMATED value (`$\\mu = 20.8$` read off a
      plot) is a citation too -- no definition verb on the line, stays
      checked. The verb gate separates 'Avec $\\gamma = 0.9$' (founding
      instance, DecPyMC-07 md[15]/md[19]) from it.
    """
    span = _nearest_math_span(prose, match_pos)
    if span is None or "=" not in span:
        return False
    lhs = span.partition("=")[0]
    if not (_GREEK_MACRO_RE.search(lhs) or re.search(r"\w_\{?\w", lhs)):
        return False
    line = _line_around(prose, match_pos, match_end)
    return bool(_MATH_DEF_HINT_RE.search(line))


def _is_numeric_list_literal(prose: str, match_pos: int, match_end: int) -> bool:
    """Family D2 (#14905): the match sits inside a `[...]` group whose whole
    content is a comma-separated list of numerics ('[0.2, 0.4, 0.6, 0.8,
    0.5]') -- a specification vector echoed in prose, not a citation from
    the output. A single-element bracket is not a list: require >= 1 comma.
    """
    open_pos = prose.rfind("[", 0, match_pos)
    if open_pos < 0:
        return False
    if prose.find("]", open_pos + 1, match_pos) >= 0:
        return False
    close_pos = prose.find("]", match_end)
    if close_pos < 0:
        return False
    inner = prose[open_pos + 1:close_pos]
    return bool(re.fullmatch(r"\s*[\d.]+(?:\s*,\s*[\d.]+)+\s*", inner))


def _is_labeled_enumeration_value(prose: str, match_pos: int, match_end: int) -> bool:
    """Family D3 (#14905): the match is the value side of a labeled
    enumeration in prose -- 'Bras 1=0.3', 'Couche 2=0.5' (a word, a numeral,
    then `=`). The founding instance is DecPyMC-07 md[38] 'Bras 1=0.3, Bras
    2=0.5': the environment's arm means, given as spec, never printed.

    The word+numeral LHS is the discriminator: 'accuracy=0.9' (no numeral in
    the label) and 'l'accuracy est de 0.9' (prose citation) stay checked.

    Fleet collateral (DecInfer-01 md[24]): inside a math span,
    '\\times 60 = 52.7' wears the same shape ('word numeral ='). Numbers
    inside `$...$` are formula content, never prose enumerations -- excluded
    -- and the label must be >= 2 chars so a LaTeX macro fragment ('s' from
    '\\times') cannot pose as one.
    """
    if _nearest_math_span(prose, match_pos) is not None:
        return False
    pre = prose[max(0, match_pos - 30):match_pos]
    if "\n" in pre:
        pre = pre.rsplit("\n", 1)[-1]
    return bool(re.search(r"[A-Za-zÀ-ÿ]{2,}\s+\d+\s*=\s*$", pre))


def _is_input_specification(prose: str, match_pos: int, match_end: int) -> bool:
    """Family D umbrella (#14905): the number is an INPUT (hyperparameter,
    specification, enumerated environment value) -- legitimately absent from
    the previous code cell's output because nothing measured it.

    A fourth candidate form was measured and REJECTED: the bare paren
    apposition ('(moyenne 0.8)' spec vs '(ecart-type 74.93)' cited
    statistic -- Lab1 fleet collateral) is indistinguishable by form, so it
    stays flagged.

    Two more INPUT forms were measured on #30367 (App-02, 4 findings) and
    added below: a parameterized object notation ($G(50,0{,}4)$) and a
    statistical level (the quantiles 2,5 % / 97,5 %).
    """
    return (
        _is_math_parameter_definition(prose, match_pos, match_end)
        or _is_numeric_list_literal(prose, match_pos, match_end)
        or _is_labeled_enumeration_value(prose, match_pos, match_end)
        or _is_prose_input_specification(prose, match_pos, match_end)
        or _is_math_parameter_tuple(prose, match_pos, match_end)
        or _is_statistical_level_specification(prose, match_pos, match_end)
    )


# ---------------------------------------------------------------------------
# #30367 -- famille 1 : PARAMETRES D'INSTANCE ET NIVEAUX STATISTIQUES
# (des entrees declarees, que rien ne mesure)
# ---------------------------------------------------------------------------

# Un objet applique a un tuple numerique -- `$G(50,0{,}4)$` -- est la
# NOTATION d'un parametre d'instance, pas une mesure. La virgule '{,}' est
# la typographie francaise de l'espace fine insécable : le tokenizer la lit
# comme un separateur decimal et en extrait '50,0' -- le faux positif
# mesure sur App-02 md[6].
_MATH_PARAMETER_TUPLE_RE = re.compile(
    r"^[A-Za-z\\][A-Za-z0-9_^\\{}\\.]*\((?P<args>[^()]*)\)$"
)


def _is_math_parameter_tuple(prose: str, match_pos: int, match_end: int) -> bool:
    """Family D5 (#30367) : le match est un ARGUMENT d'un objet applique a
    un tuple numerique -- `$G(50,0{,}4)$`, la notation de l'instance de
    graphe d'App-02.

    Le discriminant est la FORME : un symbole suivi d'une parenthese fermee
    sur un contenu numerique. Une equation (`$\\chi(G) = 12$`) en est
    exclue : elle porte un `=` et reste un claim controle (cf. le rappel de
    `_is_math_parameter_definition` sur `$R^2 = 0.85$`, qui cite une
    mesure et non une entree).
    """
    span = _nearest_math_span(prose, match_pos)
    if span is None or "=" in span:
        return False
    match = _MATH_PARAMETER_TUPLE_RE.match(span.strip())
    if not match:
        return False
    args = match.group("args")
    if not re.search(r"\d", args):
        return False
    # Un contenu alphabetique est une formule ($f(x)$), pas un tuple.
    return not re.search(r"[A-Za-z]{2,}", args.replace("\\", ""))


# Un NIVEAU statistique (quantile, percentile, seuil, intervalle de
# confiance) est une valeur CHOISIE : la cellule de code qui suit ne la
# mesure pas, elle l'applique.
_STATISTICAL_LEVEL_RE = re.compile(
    r"(?i)\b(?:quantiles?|percentiles?|seuils?|niveaux?\s+de\s+confiance|"
    r"intervalles?\s+de\s+confiance)\b"
)

# Un connecteur de RESULTAT entre le mot de niveau et la valeur : la valeur
# n'est plus le niveau, c'est ce que le niveau a produit.
_LEVEL_RESULT_LINK_RE = re.compile(
    r"(?i)(?:=|:|→|->|\b(?:est|vaut|donn(?:e|[ée]))\b)"
)


def _is_statistical_level_specification(
    prose: str, match_pos: int, match_end: int,
) -> bool:
    """Family D6 (#30367) : le match est un NIVEAU statistique annonce dans
    la prose -- « les quantiles 2,5 % et 97,5 % des moyennes » (App-02
    md[15]).

    Le mot de niveau doit preceder la valeur sur la meme ligne, et AUCUN
    connecteur de resultat ne doit s'intercaler : « le quantile 0,75 observe »
    reste un claim, car c'est une MESURE de quantile, pas un niveau choisi.

    Le NIVEAU est une fraction : un pourcentage (« 97,5 % ») ou une valeur
    dans ]0, 1[ (« le quantile de 0,75 »). Un entier brut (« le quantile a
    99 % des latences est de 12 ms ») n'est pas un niveau -- c'est une
    mesure, et la regle doit le laisser au controle.
    """
    line_start = prose.rfind("\n", 0, match_pos) + 1
    prefix = prose[line_start:match_pos]
    levels = list(_STATISTICAL_LEVEL_RE.finditer(prefix))
    if not levels:
        return False
    level = levels[-1]
    between = prefix[level.end():]
    if _RESULT_CONTEXT_RE.search(between):
        return False
    if _LEVEL_RESULT_LINK_RE.search(between):
        return False
    # Le niveau doit qualifier la valeur : pas plus de 80 caracteres de
    # prose entre le mot et la valeur (une ligne de lecture longue ne
    # rattache pas un niveau a une valeur-loin de lui).
    if len(between) > 80:
        return False
    # Un pourcentage est un niveau ; sinon la valeur doit etre une fraction.
    # Le match NUMERIC porte deja le '%' ('97,5 %') : c'est le TOKEN qu'il
    # faut lire, pas ce qui suit.
    raw = prose[match_pos:match_end].strip()
    if raw.endswith("%"):
        return True
    parsed = _parse_decimal(_ungroup_number(raw))
    return parsed is not None and 0 < parsed < 1


_INPUT_LABEL_RE = re.compile(
    r"(?i)\b(?:param[eè]tre(?:s)?(?:\s+de\s+configuration)?|"
    r"hyperparam[eè]tre(?:s)?|taille\s+(?:de\s+grille|du\s+batch|de\s+lot)|"
    r"valeur\s+(?:par\s+d[eé]faut|initiale)|seuil(?:\s+de\s+[\w-]+)?|"
    r"taux\s+d['’]apprentissage|learning\s+rate|graine|seed|pas\s+de\s+temps)\b"
)
_INPUT_ASSIGNMENT_RE = re.compile(
    r"(?i)(?:\b(?:fix[eé]e?s?|choisi[eé]s?|d[eé]fini[eé]s?|initialis[eé]s?|"
    r"configur[eé]s?|vaut|est|sera|utilis[eé]s?)\s+(?:[àa]\s+|de\s+)?|"
    r"\s*(?:=|:)\s*|\s+de\s+)\s*$"
)
_RESULT_CONTEXT_RE = re.compile(
    r"(?i)\b(?:observ[eé]|mesur[eé]|calcul[eé]|obtenu[eé]s?|atteint[eé]s?|"
    r"r[eé]sultat|sortie|essai|exp[eé]rience)\w*\b"
)


def _is_prose_input_specification(prose: str, match_pos: int, match_end: int) -> bool:
    """Recognize a narrowly stated configuration value in ordinary prose.

    Both a configuration label and an assignment/declaration immediately
    before the number are required. This leaves measurements such as
    « le taux d'apprentissage observé est 0.8 » eligible unless explicitly
    described as a configured input.
    """
    # A configuration label must belong to the value's own clause. Bound the
    # search at a semicolon, line break, or sentence boundary so a prior input
    # cannot exempt a later measurement in the same paragraph.
    boundaries = list(re.finditer(
        r";|,\s+(?:(?:et|mais)\s+)?(?:la|le|les|un|une|ce|cette|ces|"
        r"son|sa|ses|il|elle|on)\b|\n|[.!?](?=\s+[A-ZÀ-Þ])",
        prose[:match_pos],
    ))
    clause_start = boundaries[-1].end() if boundaries else 0
    prefix = prose[clause_start:match_pos]
    if not _INPUT_LABEL_RE.search(prefix):
        return False
    if _RESULT_CONTEXT_RE.search(prefix):
        return False
    return bool(_INPUT_ASSIGNMENT_RE.search(prefix))


def _is_output_row_ratio(
    norm: str,
    prose: str,
    match_pos: int,
    match_end: int,
    output_texts: list[tuple[int, str]],
) -> bool:
    """VRAI si la valeur est le RAPPORT de deux colonnes d'une meme ligne de
    sortie, et que la prose nomme le rapport.

    Mesure sur #30367 : « Le rapport A*/BFS reste dans une fourchette
    etroite -- `3,29` a `4,33` selon l'instance » (App-25 md[29]). La
    cellule 28 imprime le tableau ; le rapport 481/146 = 3,29 se lit ligne
    par ligne, sans jamais etre imprime tel quel. La provenance reste
    stricte : les deux operandes viennent de la MEME ligne de sortie.
    """
    line = _line_around(prose, match_pos, match_end)
    if not _PROSE_RATIO_RELATION_RE.search(line):
        return False
    try:
        claimed = Decimal(norm)
    except Exception:
        return False
    places = len(norm.partition(".")[2]) if "." in norm else 0
    tolerance = Decimal("0.5") * (Decimal(10) ** -places)
    for _, text in output_texts:
        for row in _output_line_numbers(text):
            for left, right in zip(row, row[1:]):
                if right == 0:
                    continue
                if abs(left / right - claimed) <= tolerance:
                    return True
    return False


# --- famille 3 : RENVOIS VERS L'AVANT ---------------

# Une source annoncee PLUS BAS dans le carnet : la valeur est mesuree plus
# loin, la prose l'annonce en avance.
_FORWARD_HINT_RE = re.compile(
    r"(?i)\b(?:sections?\s+suivantes?|section\s+qui\s+suit|"
    r"plus\s+loin|ci[- ]dessous|plus\s+bas|en\s+aval|"
    r"tableaux?\s+suivants?|chapitres?\s+suivants?|plus\s+tard)\b"
)

_HEADING_RE = re.compile(r"(?im)^\s{0,3}(#+)\s+(.+?)\s*#*\s*$")


def _forward_section_cells(
    cells: list[dict], markdown_cell: int, section: str,
) -> list[int]:
    """Cellules de code de la section `section`, SI cette section est
    POSTERIEURE a la cellule markdown (une reference vers l'arriere est deja
    resolue par `_anchored_output_cells`).

    Le titre doit etre UNIQUE : une reference ambigue ne prouve rien.
    """
    section_number_re = re.compile(
        rf"(?i)(?:§\s*|\bsection\s+){re.escape(section)}(?![\d.])"
    )
    headings: list[tuple[int, int]] = []
    for idx, cell in enumerate(cells):
        if cell.get("cell_type") != "markdown":
            continue
        source = "".join(
            cell.get("source", [])
            if isinstance(cell.get("source"), list)
            else [str(cell.get("source", ""))]
        )
        for heading in _HEADING_RE.finditer(source):
            text = heading.group(2)
            match = section_number_re.search(text)
            if not match:
                match = re.match(
                    r"^\s*" + re.escape(section) + r"(?:\s*[.):-]|\s+)", text
                )
            if match:
                headings.append((idx, len(heading.group(1))))
    if len(headings) != 1:
        return []
    heading_cell, heading_level = headings[0]
    if heading_cell <= markdown_cell:
        return []
    section_end = len(cells)
    for idx in range(heading_cell + 1, len(cells)):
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
    return [
        idx for idx in range(heading_cell + 1, section_end)
        if cells[idx].get("cell_type") == "code"
    ]


def _is_forward_referenced_value(
    norm: str,
    prose: str,
    match_pos: int,
    match_end: int,
    cells: list[dict],
    markdown_cell: int,
) -> bool:
    """VRAI si la valeur est annoncee comme mesuree PLUS BAS dans le carnet
    et que le carnet l'y imprime reellement.

    Mesure sur #30367 : « l'objectif mesure a la section suivante
    (`417,49`) » (App-17 md[9], valeur imprimee par la cellule 26) et « le
    `-0,7 %` du 2-opt face au `-3,4 %` d'OR-Tools (section 7) » (App-17
    md[27], valeurs imprimees par la cellule 31). Sans cela, une valeur
    verifiee par le carnet lui-meme est traitee comme une fabrication.
    """
    # Le renvoi est cherche dans le PARAGRAPHE du claim, pas dans sa seule
    # ligne : mesure sur App-17 md[9], la mention « a la section suivante »
    # termine la ligne precedente et la valeur `417,49` ouvre la suivante.
    p_start, p_end = _prose_paragraph(prose, match_pos, match_end)
    paragraph = prose[p_start:p_end]
    scopes: list[int] = []
    if _FORWARD_HINT_RE.search(paragraph):
        scopes = [
            idx for idx in range(markdown_cell + 1, len(cells))
            if cells[idx].get("cell_type") == "code"
        ]
    for match in _SECTION_ANCHOR_RE.finditer(paragraph):
        scopes.extend(_forward_section_cells(cells, markdown_cell, match.group(1)))
    if not scopes:
        return False
    for idx in scopes:
        text = _output_text(cells[idx].get("outputs") or [])
        if not text:
            continue
        if norm in _normalize_output_text(text) or _fuzzy_present(norm, text):
            return True
    return False


# ---------------------------------------------------------------------------
# #14905 -- coordinate pairs: (2,2) is a grid position, not a decimal
# ---------------------------------------------------------------------------


def _is_coordinate_tuple(prose: str, match_pos: int, match_end: int) -> bool:
    """#14905: a numeric match wrapped in parentheses with a SINGLE digit on
    each side of the comma ('(2,2)', '(1,1)', '(1,2,3)') is a coordinate /
    tuple element, not a francophone decimal.

    The founding FP: DecPyMC-07 md[67] 'un but en (2,2) et un obstacle en
    (1,1)' -- cells of a 3x3 grid, flattened by `_normalize_num` into the
    '2.2' / '1.1' decimals, then reported as fabricated because no output
    contains them. The discriminator is deliberately tight: every integer
    group inside the parentheses must be ONE digit. '(0,75)' (two-digit
    group) stays a francophone decimal, '(10,25)' stays out of scope until
    a measured instance demands it -- extend on evidence, not anticipation.
    """
    open_pos = prose.rfind("(", 0, match_pos)
    if open_pos < 0:
        return False
    # A ')' between the '(' and the match means the match sits outside that
    # group ('(voir section 3) place le but en 2,2' must not be filtered).
    if prose.find(")", open_pos + 1, match_pos) >= 0:
        return False
    close_pos = prose.find(")", match_end)
    if close_pos < 0:
        return False
    inner = prose[open_pos + 1:close_pos]
    return bool(re.fullmatch(r"\d\s*(?:,\s*\d)+", inner))


# ---------------------------------------------------------------------------
# #31378 -- ensembles d'indices: {1,2} est une coalition, pas le decimal 1.2
# ---------------------------------------------------------------------------

# Le contenu d'une accolade, s'il est une liste de nombres a UN chiffre
# separes par des virgules ('{1,2}', '{1, 2, 3}'), est un ENSEMBLE d'indices.
# Un seul chiffre par groupe, comme `_is_coordinate_tuple` : '{0,01}' garde
# ainsi la lecture du decimal 0,01, et '{64,256,1024}' celle d'un entier
# groupe par milliers.
_BRACE_INTEGER_LIST_RE = re.compile(r"\d(?:\s*,\s*\d)+")

# Une etiquette de pluriel devant une liste de nombres a un chiffre, suivie
# d'un signe egal ('Joueurs 0,1 = ...'). C'est la tete de chaine d'une
# affectation d'etiquette : le pluriel nomme une collection de joueurs, et la
# ligne enchaine ensuite d'autres paires ('joueurs 0,1 = gauches, 2,3 =
# droits') qui n'ont plus d'etiquette devant elles.
_INDEX_LIST_ASSIGNMENT_RE = re.compile(r"[A-Za-zÀ-ÿ][A-Za-zÀ-ÿ']*s\s+\d\s*,\s*\d\s*=")


def _is_brace_set_of_integers(prose: str, match_pos: int, match_end: int) -> bool:
    """#31378: a numeric match inside a brace group whose whole content is a
    comma-separated list of INTEGERS ('{1,2}', '{1,2,3}') denotes a SET of
    indices (players, coalitions, cells), not a francophone decimal.

    The founding FP: GameTheory-15c md[16] 'le joueur 1 est critique dans
    {1,2} et {1,3}' -- the winning coalitions are flattened by `_normalize_num`
    into the '1.2' / '1.3' decimals, then reported as fabricated because no
    output prints them. The nine findings of that notebook were all of this
    family.

    The discriminator mirrors `_is_coordinate_tuple`'s: every group of the
    list must be ONE digit, so a decimal written inside braces ('{0,01}')
    or a thousands group ('{64,256,1024}') keeps its own reading and stays
    checked. A LaTeX exponent group ('D^{0,563}') is not a set literal and
    is excluded as well.

    The three-element form ('{1,2,3}') was already handled by famille E
    (composite token); the two-element form is what reaches this filter.
    """
    open_pos = prose.rfind("{", 0, match_pos)
    if open_pos < 0:
        return False
    # A LaTeX exponent group ('D^{0,563}') groups a value, it does not
    # denote a set.
    if open_pos > 0 and prose[open_pos - 1] == "^":
        return False
    # A '}' between the '{' and the match means the match sits outside that
    # group ('{1,2} puis 3,4' must not filter the second pair).
    if prose.find("}", open_pos + 1, match_pos) >= 0:
        return False
    close_pos = prose.find("}", match_end)
    if close_pos < 0:
        return False
    # LaTeX escapes the braces ('\\{2,3\\}'): the backslashes are delimiters,
    # not content, so they are removed before the group is read.
    inner = prose[open_pos + 1:close_pos].replace("\\", "").strip()
    return bool(_BRACE_INTEGER_LIST_RE.fullmatch(inner))


def _is_labeled_index_list(prose: str, match_pos: int, match_end: int) -> bool:
    """#31378: a comma-separated pair of ONE-DIGIT integers, immediately
    followed by an equal sign, on a line that assigns a label to a
    collection of indices ('Joueurs 0,1 = gants gauches, joueurs 2,3 =
    gants droits') is an enumeration of players, not a measurement.

    The founding FP: GameTheory-15c md[10] (Python twin) and md[11] (C#
    twin) -- the player pairs are flattened by `_normalize_num` into the
    '0.1' / '2.3' decimals, then reported as fabricated.

    Three conditions, all required:
      - every group of the list is a SINGLE digit, so a decimal group
        ('0,85') and a thousands group ('2,801') keep their own reading;
      - the list is immediately followed by '=', so it sits on the left of
        an assignment -- it names something rather than measures it;
      - the line carries the head of the chain, a plural label attached to
        such a pair ('Joueurs 0,1 = ...'). The second pair of the chain
        ('..., 2,3 = droits') has no label of its own and is caught by the
        same line-level evidence.

    A measurement introduced by a singular label ('la precision 2,5 = une
    mesure annoncee') carries no such chain head and stays checked.
    """
    if not re.match(r"\s*=", prose[match_end:match_end + 4]):
        return False
    raw = prose[match_pos:match_end].strip()
    groups = [group.strip() for group in raw.split(",")]
    if len(groups) < 2:
        return False
    if not all(group.isdigit() and len(group) == 1 for group in groups):
        return False
    line_start = prose.rfind("\n", 0, match_pos) + 1
    line_end = prose.find("\n", match_end)
    if line_end < 0:
        line_end = len(prose)
    return bool(_INDEX_LIST_ASSIGNMENT_RE.search(prose[line_start:line_end]))


def _is_scalar(value: object) -> bool:
    """Return whether value is a finite JSON scalar supported by claims."""
    if isinstance(value, bool):
        return True
    if isinstance(value, int):
        return True
    return isinstance(value, float) and math.isfinite(value)


def _extract_claim_metrics(
    output_texts: list[tuple[int, str]],
) -> tuple[dict[str, object], dict[str, int]]:
    """Extract nearest named metrics and their code-cell provenance."""
    metrics: dict[str, object] = {}
    sources: dict[str, int] = {}
    for code_idx, text in output_texts:
        for match in METRICS_RE.finditer(text):
            try:
                payload = json.loads(match.group(1))
            except json.JSONDecodeError:
                continue
            if not isinstance(payload, dict):
                continue
            for name, value in payload.items():
                if (
                    isinstance(name, str)
                    and name
                    and _is_scalar(value)
                    and name not in metrics
                ):
                    metrics[name] = value
                    sources[name] = code_idx
    return metrics, sources


def _resolve_operand(
    operand: object,
    metrics: dict[str, object],
) -> tuple[object | None, str | None]:
    """Resolve a metric-name operand or accept a scalar constant."""
    if isinstance(operand, str):
        if operand not in metrics:
            return None, f"metric {operand!r} is absent from the local output window"
        return metrics[operand], None
    if _is_scalar(operand):
        return operand, None
    return None, "operand must be a metric name or a finite numeric/boolean constant"


def _compare_relation(
    left: object,
    op: str,
    right: object,
    tolerance: int | float,
) -> bool:
    """Evaluate one closed relation without evaluating arbitrary code."""
    if op in {"<", "<=", ">", ">="}:
        if (
            isinstance(left, bool)
            or isinstance(right, bool)
            or not isinstance(left, (int, float))
            or not isinstance(right, (int, float))
        ):
            raise TypeError("ordered comparisons require numeric operands")
        return {
            "<": left < right,
            "<=": left <= right,
            ">": left > right,
            ">=": left >= right,
        }[op]

    left_numeric = isinstance(left, (int, float)) and not isinstance(left, bool)
    right_numeric = isinstance(right, (int, float)) and not isinstance(right, bool)
    if left_numeric and right_numeric:
        equal = abs(Decimal(str(left)) - Decimal(str(right))) <= Decimal(str(tolerance))
    elif left_numeric != right_numeric:
        raise TypeError("equality requires operands of compatible types")
    else:
        equal = type(left) is type(right) and left == right
    return equal if op == "==" else not equal


def _check_relational_claims(
    source: str,
    markdown_cell: int,
    metrics: dict[str, object],
    metric_sources: dict[str, int],
    window: list[int],
) -> list[dict]:
    """Classify explicit claim-check contracts as supported/contradicted/unproven."""
    results: list[dict] = []
    for ordinal, match in enumerate(CLAIM_CHECK_RE.finditer(source), start=1):
        raw_contract = match.group(1)
        claim: object
        try:
            claim = json.loads(raw_contract)
        except json.JSONDecodeError as exc:
            results.append({
                "id": f"markdown-{markdown_cell}-{ordinal}",
                "status": "UNPROVEN",
                "reason": f"invalid claim-check JSON: {exc.msg}",
                "markdown_cell": markdown_cell,
                "window": window,
            })
            continue

        generated_id = f"markdown-{markdown_cell}-{ordinal}"
        supplied_id = claim.get("id") if isinstance(claim, dict) else None
        claim_id = supplied_id if isinstance(supplied_id, str) and supplied_id else generated_id
        if not isinstance(claim, dict):
            results.append({
                "id": claim_id,
                "status": "UNPROVEN",
                "reason": "claim-check must be a JSON object",
                "markdown_cell": markdown_cell,
                "window": window,
            })
            continue

        allowed = {"id", "left", "op", "right", "tolerance"}
        unknown = sorted(set(claim) - allowed)
        op = claim.get("op")
        tolerance = claim.get("tolerance", 0.0)
        reason = None
        if unknown:
            reason = f"unknown claim-check fields: {', '.join(unknown)}"
        elif not isinstance(supplied_id, str) or not supplied_id:
            reason = "claim-check id must be a non-empty string"
        elif "left" not in claim or "right" not in claim:
            reason = "claim-check requires left and right operands"
        elif op not in RELATIONAL_OPERATORS:
            reason = f"unsupported operator: {op!r}"
        elif (
            isinstance(tolerance, bool)
            or not isinstance(tolerance, (int, float))
            or (isinstance(tolerance, float) and not math.isfinite(tolerance))
            or tolerance < 0
        ):
            reason = "tolerance must be a finite non-negative number"
        elif op in {"<", "<=", ">", ">="} and tolerance != 0:
            reason = "tolerance is supported only for equality comparisons"

        left = right = None
        if reason is None:
            left, reason = _resolve_operand(claim["left"], metrics)
        if reason is None:
            right, reason = _resolve_operand(claim["right"], metrics)

        if reason is not None:
            results.append({
                "id": claim_id,
                "status": "UNPROVEN",
                "reason": reason,
                "markdown_cell": markdown_cell,
                "window": window,
            })
            continue

        try:
            supported = _compare_relation(left, op, right, tolerance)
        except TypeError as exc:
            results.append({
                "id": claim_id,
                "status": "UNPROVEN",
                "reason": str(exc),
                "markdown_cell": markdown_cell,
                "window": window,
            })
            continue

        metric_names = [
            operand
            for operand in (claim["left"], claim["right"])
            if isinstance(operand, str)
        ]
        results.append({
            "id": claim_id,
            "status": "SUPPORTED" if supported else "CONTRADICTED",
            "left": claim["left"],
            "left_value": left,
            "op": op,
            "right": claim["right"],
            "right_value": right,
            "tolerance": tolerance,
            "markdown_cell": markdown_cell,
            "code_cells": sorted({metric_sources[name] for name in metric_names}),
            "window": window,
        })
    return results


def _is_identifier_component(prose: str, match_pos: int, match_end: int) -> bool:
    """#24289 famille 2: the match is a component of an adjacent identifier.

    Measured on GT-18c (8 findings): `anthropic/claude-haiku-4.5` extracts
    "4.5" -- a model slug, not a measurement. The tell is a word character
    glued to the number by a slug separator BEFORE it. A genuine
    measurement never carries one: French prose writes "4,5", keeps its
    sign spaced ("- 4,5") and its relations symbolic ("P=0,40" keeps the
    "=", which is not a slug separator).

    The AFTER side deliberately carries NO symmetric check: "15
    tokens/min" (#15435) is a compound-unit RATE, and "/min" would ride a
    trailing-separator tell -- a measured regression, not a hypothetical.
    """
    before = prose[max(0, match_pos - 2):match_pos]
    if _IDENTIFIER_TELL_RE.search(before):
        return True
    for rx in (_DOI_ID_RE, _ARXIV_ID_RE):
        for m in rx.finditer(prose):
            if m.start() <= match_pos and match_end <= m.end():
                return True
    return False


def _is_composite_numeric_token(raw: str) -> bool:
    """#24289 famille E : le jeton n'est PAS un nombre unique.

    Le tokeniseur NUMERIC_RE accepte un nombre suivi de groupes
    supplementaires ("1,2,3", "3.1.0", "45,22.5"). Apres normalisation,
    ces jetons deviennent "1.2.3" / "3.1.0" / "45.22.5" -- des chaines
    qui ne sont pas des nombres et qui ne peuvent donc JAMAIS figurer dans
    une sortie. La confrontation prose/sortie est alors vide de sens : le
    verdict "fabrication" est decide d'avance.

    Ces jetons designent dans le corpus GameTheory :

    * une LISTE de labels ou de poids -- le discret {1,2,3,4}, le jeu
      [10;5,3,2,1], les rangs 1,2,3,4 ;
    * un numero de VERSION -- pythonnet 3.1.0, QuikGraph 2.5.0,
      MSI officiel 16.7.0 ;
    * un COUPLE de valeurs -- de Cournot (30,30) vers Stackelberg (45,22.5).

    Aucun de ces usages n'est une mesure : les nombres y designent des
    POSITIONS ou des IDENTIFIANTS, pas une grandeur annoncee.

    Le groupement par milliers ("3,145,728", "19,798.0862") reste une
    mesure et reste donc controle : les formes exclusives ci-dessous
    distinguent les deux lectures.
    """
    core = _NUMERIC_SUFFIX_RE.sub("", raw.strip()).strip()
    if not core:
        return False
    if (
        _SINGLE_NUMBER_RE.match(core)
        or _THOUSANDS_GROUPED_RE.match(core)
        or _THOUSANDS_GROUPED_DECIMAL_RE.match(core)
        or _DOT_GROUPED_RE.match(core)
    ):
        return False
    # Un composite porte au moins deux separateurs. Un nombre unique n'en
    # porte qu'un.
    return core.count(",") + core.count(".") >= 2


def _is_cell_index_reference(prose: str, match_pos: int, match_end: int) -> bool:
    """#24289 famille B : le match est l'INDEX d'une ancre de cellule.

    Mesure sur GT-18c (carnet sain, 25/11) : « La section circularite
    (cell[43-45]) » et « la reserve structurelle est posee en cell[45] »
    produisaient des faux positifs -- 43 et 45 designent des POSITIONS
    dans le carnet, pas des valeurs mesurees.

    Le predicat ne s'applique qu'aux chiffres sites ENTRE crochets : une
    valeur ecrite a cote de l'ancre (« cell[45] : le F1=1,000 ») reste un
    claim controle.
    """
    for m in _CELL_ANCHOR_RE.finditer(prose):
        lb = m.group(0).find("[")
        if lb < 0:
            continue
        start = m.start() + lb + 1
        end = m.end() - 1
        if start <= match_pos and match_end <= end:
            return True
    return False


# Frontiere de phrase : ponctuation doublee, espace, puis majuscule.
# Le lookahead evite de couper sur une decimale (« 0.455 ») et le
# character set evite de couper sur « ... » ou « ; ».
_SENTENCE_BOUNDARY_RE = re.compile(r"[.!?][ \t]+(?=[A-ZÀ-ÖØ-Þ«\"'(])")


def _sentence_around(src: str, match_pos: int, match_end: int) -> str:
    """La phrase qui porte le claim, dans sa propre ligne.

    #24289 famille C : une ancre de source (`cell[45]`) ne gouverne que
    la PHRASE qui la porte. Mesure sur GT-18c (25/11) : la derniere
    ligne de la cellule 49 enchaine deux reserves distinctes -- l'ancre
    `cell[45]` (la reserve structurelle) puis « L'ecart avec le LLM
    epingle (haiku-4.5, F1 = 0,455) ». La ligne entiere portait l'ancre,
    donc la recherche ascendante etait desactivee pour 0,455 -- une
    valeur imprimee par la cellule de code 42, sept cellules plus haut.
    Le claim sans ancre doit pouvoir etre prouve par une sortie plus
    haute ; une ancre reste une ancre pour la phrase qui la cite.
    """
    line_start = src.rfind("\n", 0, match_pos) + 1
    line_end = src.find("\n", match_end)
    if line_end < 0:
        line_end = len(src)
    line = src[line_start:line_end]
    pos = match_pos - line_start
    start = 0
    for m in _SENTENCE_BOUNDARY_RE.finditer(line, 0, pos):
        start = m.end()
    end = len(line)
    m = _SENTENCE_BOUNDARY_RE.search(line, pos)
    if m:
        end = m.start()
    return line[start:end]


def _ratio_supported_percent(raw: str, norm: str, int_values: frozenset[int]) -> bool:
    """#24289 famille 3, variante ratio : « 40 % » annoncé, les sorties
    impriment les deux entiers du ratio (48 et 120 : 48/120 = 40 %).

    Prescrit par l'issue (« résoudre les fractions a/b = x % contre les
    entiers présents dans la fenêtre »), mesuré sur GT-18c c.34 : la
    cellule de code 33 rend `humour_reussi : 48` et `total : 120
    instances`, la prose annonce 40 % -- exact, jamais imprimé tel quel.
    Restricted to PERCENT claims with integer operands only, so a plain
    numeric coincidence on non-percent prose cannot ride the exemption.
    """
    if not raw.strip().endswith("%"):
        return False
    try:
        pct = float(norm)
    except ValueError:
        return False
    if not (0 < pct < 100) or not int_values:
        return False
    decimals = len(norm.split(".", 1)[1]) if "." in norm else 0
    tol = 0.5 * 10 ** -decimals + 1e-9
    for a in int_values:
        for b in int_values:
            if b <= a:
                continue
            if abs(100.0 * a / b - pct) <= tol:
                return True
    return False


def _complement_supported_percent(
    raw: str,
    norm: str,
    prose: str,
    earlier_outputs: list[tuple[int, str]],
) -> bool:
    """#24289 famille 3, variante complement : « 85,0 % » annonce, le
    complement 15,0 % est imprime par les sorties et ecrit avec son % dans
    la MEME cellule -- 85 = 100 - 15,0.

    Mesure sur GT-20c (carnet sain, c.14) : la cellule de prose ecrit
    « 15,0 % des paires raccourcissent ; 85 % ne raccourcissent pas » et
    la sortie imprime « 15.0 % ». Le claim 85 est exact et sa derivation
    est lisible ; le signaler serait un faux positif de la famille 3.

    Bornes etroites : claim en POURCENTAGE strictement entre 0 et 100, le
    complement doit être ecrit avec son signe % dans la cellule ET imprime
    par une sortie anterieure. Une derive non ecrite en clair (pas de
    complement porte par la prose) reste un finding.
    """
    if not raw.strip().endswith("%"):
        return False
    try:
        pct = float(norm)
    except ValueError:
        return False
    if not (0 < pct < 100):
        return False
    complement = round(100.0 - pct, 6)
    variants: set[str] = {f"{complement:g}", repr(complement)}
    if complement == int(complement):
        variants.add(str(int(complement)))
    forms: set[str] = set()
    for variant in variants:
        forms.add(variant)
        forms.add(variant.replace(".", ","))
    if not any(
        re.search(r"(?<![\d.,])" + re.escape(form) + r"\s*%", prose)
        for form in forms
    ):
        return False
    for _, text in earlier_outputs:
        for tok in _NUM_TOKEN_RE.findall(text):
            parsed = _parse_decimal(_ungroup_number(tok))
            if parsed is not None and abs(float(parsed) - complement) <= 1e-6:
                return True
    return False


# ---------------------------------------------------------------------------
# #33843 -- de-noisement de l'organe markdown
#
# Quatre familles de bruit mesurees sur l'echantillon #24289 (artefact
# scripts/results/prose_claims_fp_rate_2026-12-22.json : 187 findings
# markdown, dont 176 faux positifs et 11 vrais positifs) :
#
#   1. equivalence de format et d'arrondi -- la prose annonce « 37,5 % »,
#      la sortie imprime « 0.375 » ; « 20.0 » contre « 20 » ; « 4,06 »
#      contre « 4.0581 » ;
#   2. nombres coupes par une espace -- « 32 104,37 » : le tokenizer ne
#      lit que « 104,37 » ;
#   3. sortie d'une cellule situee PLUS BAS -- la prose annonce une valeur
#      que la cellule de code qui suit (ou une cellule plus loin) imprime ;
#   4. versions d'outils et numeros de section -- « g++ 16.2 », « vLLM 0.6+ »,
#      « leanprover/lean4:v4.33.0 », « section 3.2 », « Open 18.5-18.6 ».
#
# Chaque famille a son test unitaire dans
# scripts/tests/test_check_markdown_claims_output.py.
# ---------------------------------------------------------------------------

# (1) et (2) -- lectures numeriques ----------------------------------------------------

# Un nombre groupe par une espace (« 32 104,37 ») est coupe par le
# tokenizer : seule la derniere groupe survit. La tete du nombre se lit
# dans les caracteres qui precedent le match.
_SPACED_GROUP_RE = re.compile(r"(?P<head>\d{1,3})[   ]$")

# Les nombres imprimes par une sortie : groupe par une espace, forme
# francaise ou anglo-sonne, et forme a point decimal initial (« .95 »).
_OUTPUT_READING_RE = re.compile(
    r"(?<![\w.,])(?P<num>"
    r"\d{1,3}(?:[   ]\d{3})+(?:[.,]\d+)?"
    r"|\d+(?:[.,]\d+)?"
    r"|\.\d+"
    r")(?![\d])"
)


def _spaced_group_head(prose: str, match_pos: int) -> str | None:
    """Tete d'un nombre coupe par une espace ('32 104,37' -> '32').

    La tete doit suivre un mot : « 32 104 » est un groupe de milliers,
    « 1234 567 » ne l'est pas (le premier groupe n'a pas trois chiffres).
    """
    head = prose[:match_pos]
    match = _SPACED_GROUP_RE.search(head)
    if match is None:
        return None
    if match.start() > 0 and head[match.start() - 1].isdigit():
        return None
    return match.group("head")


def _token_readings(token: str) -> list[tuple[Decimal, int]]:
    """Lectures numeriques d'un jeton, avec la precision de chacune.

    L'identite est la lecture francophone (« 0,503 » -> 0.503). Un groupe
    a virgule de trois chiffres se lit aussi « a milliers » (« 25,000 » ->
    25 000) : cette lecture n'est proposee qu'au-dela de 10 000, ou elle ne
    peut pas confondre un decimal francais (« 0,503 », « 1,512 »).
    """
    normalized = (
        token.replace(" ", "").replace(" ", "").replace(" ", "")
    )
    value = _parse_decimal(normalized)
    if value is None:
        return []
    exponent = value.as_tuple().exponent
    decimals = -exponent if isinstance(exponent, int) and exponent < 0 else 0
    readings: list[tuple[Decimal, int]] = [(value, decimals)]
    if re.fullmatch(r"\d{1,3}(?:,\d{3})+", normalized):
        digits = normalized.replace(",", "")
        if int(digits) >= 10000:
            readings.append((Decimal(digits), 0))
    return readings


def _claim_readings(raw: str, prose: str = "", match_pos: int = 0) -> list[tuple[Decimal, int]]:
    """Lectures numeriques d'un claim de prose.

    S'ajoutent a l'identite :
    - la lecture ratio d'un pourcentage (« 37,5 % » -> 0.375) ;
    - la lecture du nombre groupe coupe par une espace (« 32 104,37 » ->
      32104,37).
    """
    normalized = _normalize_num(raw)
    readings = _token_readings(normalized)
    if not readings:
        return readings
    if raw.strip().endswith("%"):
        readings.extend(
            (value / 100, decimals + 2) for value, decimals in list(readings)
        )
    head = _spaced_group_head(prose, match_pos) if prose else None
    if head:
        readings.extend(_token_readings(head + normalized))
    return readings


def _output_readings(text: str) -> list[tuple[Decimal, int]]:
    """Lectures numeriques des nombres imprimes par une sortie.

    Un jeton suivi de « % » ajoute sa lecture ratio : c'est ce qui rend
    equivalentes « 37,5 % » (prose) et « 0.375 » (sortie).
    """
    readings: list[tuple[Decimal, int]] = []
    for match in _OUTPUT_READING_RE.finditer(text):
        token_readings = _token_readings(match.group("num"))
        readings.extend(token_readings)
        if text[match.end():match.end() + 1].strip() == "%":
            readings.extend(
                (value / 100, decimals + 2) for value, decimals in token_readings
            )
    return readings


def _readings_equivalent(
    claim_readings: list[tuple[Decimal, int]],
    output_readings: list[tuple[Decimal, int]],
) -> bool:
    """Egalite numerique, avec tolerance d'ARRONDI.

    L'egalite stricte porte les equivalents de format (0.95 contre .95,
    20.0 contre 20, 37.5 % contre 0.375). L'arrondi porte le claim plus
    grossier que la sortie (« 4,06 » annonce, « 4.0581 » imprime) --
    jamais l'inverse : un claim plus precis que la sortie affirme une
    precision que la sortie ne porte pas.
    """
    for claim_value, claim_decimals in claim_readings:
        for output_value, output_decimals in output_readings:
            if claim_value == output_value:
                return True
            if claim_decimals <= output_decimals:
                tolerance = Decimal("0.5") * (Decimal(10) ** -claim_decimals)
                if abs(claim_value - output_value) <= tolerance:
                    return True
    return False


def _value_present(
    norm: str,
    raw: str,
    text: str,
    claim_readings: list[tuple[Decimal, int]],
    normalized: str | None = None,
) -> bool:
    """Le claim est-il porte par la sortie ?

    Trois lectures, de la plus litterale a la plus tolerante : la forme
    exacte (recherche de sous-chaine sur la sortie normalisee), la lecture
    floue existante (prefixe, arrondi, magnitude) et la lecture numerique
    de #33843 (equivalence de format et d'arrondi).
    """
    if not text:
        return False
    if normalized is None:
        normalized = _normalize_output_text(text)
    if norm in normalized:
        return True
    if _fuzzy_present(norm, text):
        return True
    if claim_readings and _readings_equivalent(claim_readings, _output_readings(text)):
        return True
    return False


# (4) -- versions d'outils et numeros de section / de resultat ----------------

_TOOL_NAMES = (
    r"g\+\+|gcc|clang|llvm|glibc|libc|vllm|sglang|ollama|gym|gymnasium|"
    r"torch|pytorch|tensorflow|keras|jax|docker|kubernetes|k8s|node|npm|pip|"
    r"conda|cuda|cudnn|numpy|scipy|pandas|polars|sklearn|scikit[- ]?learn|"
    r"xgboost|lightgbm|catboost|fastapi|flask|django|react|vue|angular|svelte|"
    r"vite|webpack|rollup|esbuild|llama\.cpp|ggml|gguf|onnx|onnxruntime|"
    r"openblas|mkl|ffmpeg|imagemagick|ghostscript|poppler|latex|tikz|rust|"
    r"cargo|java|kotlin|scala|haskell|swift|golang|php|ruby|perl|deno|bun|"
    r"openai|anthropic|qwen|mistral"
)

# Un nom d'outil suivi du numero est une VERSION, pas une mesure. Les deux
# autres formes couvrent les versions prefixees (« v4.33.0 » -> « 33.0 »)
# et les etiquettes de conteneur (« leanprover/lean4:v4.33.0 »).
_TOOL_VERSION_PREFIX_RE = re.compile(
    r"(?i)(?:"
    rf"(?:{_TOOL_NAMES})(?:[ :=]+|v)?$"
    r"|v\d+(?:\.\d+)*\.?$"
    r"|[A-Za-z][\w.+-]*/[\w.+-]+(?::[A-Za-z][\w.+-]*)?:v?\d*\.?$"
    r")"
)

# Un renvoi structurel (« Open 18.5-18.6 », « les theoremes 65.1 et 65.2 »,
# « les resultats ouverts 18.5, 18.6 ») : le nombre nomme un resultat du
# document, jamais une valeur mesuree. Meme statut que la section, que
# `_SECTION_REF_PREFIX_RE` traite deja lorsqu'elle precede immediatement le
# nombre ; ici le renvoi peut etre suivi d'un qualificatif (« les theoremes
# conditionnels 18.1 ») et porter une LISTE de nombres.
# #35359 : « les definitions 2.2, 3.1 et 4.1 » (Complexity-03j) -- le mot
# de renvoi manquait au vocabulaire, alors que `_SECTION_REF_PREFIX_RE`
# (forme immediate) reconnait deja « definition 10.2 ». Le vocabulaire reste
# volontairement etroit : « les figures 3,4 » peut vouloir dire les nombres
# 3 et 4 (cf. le meme avertissement dans `_SECTION_REF_PREFIX_RE`).
# #35359 : la forme feminine « premices ouvertes 18.5, 18.6 » (Chaines-03)
# n'etait pas reconnue non plus -- seul le masculin l'etait.
_STRUCTURAL_POINTER_RE = re.compile(
    r"(?i)\b(?:"
    r"th[eé]or[eè]mes?|thm[s]?|lemmes?|lemmas?|propositions?|props?|"
    r"corollaires?|cor[s]?|remarques?|rem[s]?|r[eé]sultats?\s+ouverts?|"
    r"ouverts?|ouvertes?|opens?|sections?|sous[- ]?sections?|chapitres?|"
    r"annexes?|appendices?|d[eé]finitions?"
    # #35704 : mots neufs de la PR #35724, rattaches a la forme
    # parenthesee de ce predicat (la forme immediate reste a
    # `_SECTION_REF_PREFIX_RE`). Le segment exige la parenthese
    # fermee juste apres le numero : une unite (« (3.1 %) ») ne
    # passe pas.
    r"|[ée]quations?|equations?|eqs?|identit[eé]s?|identites?|"
    r"cellules?|carnets?|ch|aima"
    r")\b"
)

# Le segment entre le mot de renvoi et le nombre : qualificatifs eventuels
# puis une liste de nombres a point decimal (« 18.1-18.4, 28.1-28.2 »).
# Le point decimal est exige : « 0,5 » reste un decimal francophone.
_POINTER_LIST_RE = re.compile(
    r"^[\s(]*(?:[A-Za-zÀ-ÿ'’]{2,20}[\s]+){0,2}"
    r"\d{1,3}\.\d+"
    r"(?:[\s]*(?:et|ou|à|aux|a|-|–|—|,)[ ]*\d{1,3}\.\d+)*[\s)]*$"
)

# Un titre de section du carnet (« ### 3.2 Controle du sens de propagation »).
_HEADING_NUMBER_RE = re.compile(r"(?m)^[ \t]{0,3}#{1,6}[ \t]+(\d+(?:\.\d+)*)\b")


def _is_tool_version_token(prose: str, match_pos: int) -> bool:
    """Le nombre annonce est-il la VERSION d'un outil ?

    « g++ 16.2 », « vLLM 0.6+ », « glibc 2.34 », « leanprover/lean4:v4.33.0 »
    : la version d'un outil est un fait de l'environnement, jamais une
    mesure que la cellule de code qui suit pourrait mesurer.
    """
    prefix = prose[max(0, match_pos - 40):match_pos].rstrip()
    if not prefix:
        return False
    return bool(_TOOL_VERSION_PREFIX_RE.search(prefix))


def _is_structural_pointer(prose: str, match_pos: int, match_end: int) -> bool:
    """Le nombre est-il un renvoi a un resultat du document ?

    Le mot de renvoi (« theoremes », « Open », « resultats ouverts »,
    « sections ») doit precede le nombre dans le meme paragraphe, et le
    segment qui les separe ne peut etre qu'un qualificatif et une liste de
    nombres.
    """
    # #35359 : controle negatif. La numerotation des objets d'un document
    # commence a 1 : un decimal de partie entiere nulle (« la probabilite de
    # la branche ouverte 0.72 ») ou un decimal a virgule (« 0,72 ») est une
    # valeur mesuree, jamais un renvoi. Meme regle que celle du predicat
    # `_is_section_reference` (#35704, PR #35724) : les deux predicats
    # partagent la meme frontiere.
    token = prose[match_pos:match_end]
    if re.match(r"^\d*,\d", token) or re.match(r"^0\.\d", token):
        return False
    p_start, p_end = _prose_paragraph(prose, match_pos, match_end)
    paragraph = prose[p_start:p_end]
    if not paragraph:
        return False
    keyword = None
    for match in _STRUCTURAL_POINTER_RE.finditer(paragraph):
        if match.end() <= match_pos - p_start:
            keyword = match
    if keyword is None:
        return False
    segment = paragraph[keyword.end():match_end - p_start]
    return bool(_POINTER_LIST_RE.match(segment))


def _is_heading_number_reference(
    norm: str,
    raw: str,
    prose: str,
    match_pos: int,
    match_end: int,
    heading_numbers: set[str],
) -> bool:
    """Le nombre nomme-t-il une section du carnet ?

    Deux formes : un titre repris en ligne (« ### 3.2 Controle ... ») et un
    renvoi a une section dont le numero est un titre du carnet (« utilise
    en 3.2 »). Le point decimal est exige : « 3,2 » reste un decimal
    francophone, « 3.2 » un numero de section.
    """
    prefix = prose[:match_pos].rstrip()
    if prefix.endswith("#"):
        return True
    if "." not in raw:
        return False
    return norm in heading_numbers


# #35359 : un nombre qui est l'etiquette ENTIERE d'un lien vers un carnet du
# depot (« [2.9](<chemin relatif vers le carnet>) ») designe le carnet vise :
# un numero de chapitre, jamais une valeur mesuree. Cible de l'exemple mesure
# dans le corpus :
# MyIA.AI.Notebooks/ML/DataScienceWithAgents/02-ML-Cours/MLC-09-Grokking-Generalisation-Python.ipynb
# Etroite par construction : l'etiquette doit etre le nombre seul (une
# etiquette plus longue, « [precision de 0.85](carnet.ipynb) », reste un
# signalement) et la cible un chemin RELATIF vers un carnet (un lien image,
# un chemin absolu ou une URL ne qualifient pas).
_DOC_LINK_LABEL_RE = re.compile(
    r"\[[ \t]*[*_]{0,2}[ \t]*(\d{1,3}\.\d+)[ \t]*[*_]{0,2}[ \t]*\]"  # etiquette : le nombre seul
    r"\([ \t]*"
    r"(?!/|[A-Za-z][A-Za-z0-9+.-]*:)"                                # chemin relatif, sans protocole
    r"[^)\s#?]+\.ipynb"                                              # ... vers un carnet du depot
    r"(?:#[^)\s]*)?"                                                 # ancre eventuelle
    r'(?:[ \t]+"[^"]*")?'                                            # titre eventuel
    r"[ \t]*\)",
    re.IGNORECASE,
)


def _is_document_link_label(prose: str, match_pos: int, match_end: int) -> bool:
    """Le nombre examine est-il l'etiquette entiere d'un lien vers un carnet ?

    « [2.9](<chemin relatif vers le carnet>) » :
    la plage du nombre doit tomber ENTIERE dans l'etiquette d'un lien qui
    qualifie ; un jeton plus large qu'une etiquette n'est pas un renvoi.
    Mesure sur le corpus du depot (3 148 carnets, 2026-12-29) : toute
    etiquette de cette forme est un renvoi vers un autre carnet de la serie.
    """
    window_end = min(len(prose), match_end + 600)
    for link in _DOC_LINK_LABEL_RE.finditer(prose, max(0, match_pos - 8), window_end):
        if link.start(1) >= match_pos and link.end(1) <= match_end:
            return True
    return False


def _downstream_scope(
    claim_scope: str,
    cells: list[dict],
    markdown_cell: int,
    all_code_outputs: list[tuple[int, str]],
) -> list[tuple[int, str]]:
    """Les cellules SITUEES PLUS BAS dont la sortie peut porter le claim.

    - une ancre de cellule vers le BAS (« cell[29] ») nomme la cellule a
      prover ;
    - une ancre de cellule vers le HAUT gouverne la preuve : on ne cherche
      pas ailleurs (le renvoi dit ou lire) ;
    - une ancre de SECTION gouverne egalement : un renvoi « en section 2 »
      ne peut pas autoriser une valeur mesuree apres coup (#24289
      famille 3) ;
    - sans ancre, toutes les cellules de code en aval sont candidates --
      symetrique du repli large vers le haut.
    """
    if _SECTION_ANCHOR_RE.search(claim_scope):
        return []
    anchored: list[int] = []
    upward_anchor = False
    for match in _CELL_ANCHOR_RE.finditer(claim_scope):
        first = int(match.group(1))
        last = int(match.group(2) or first)
        if first > markdown_cell:
            anchored.extend(range(first, last + 1))
        else:
            upward_anchor = True
    if upward_anchor:
        return []
    if anchored:
        wanted = set(anchored)
        return [
            (cell_idx, text) for cell_idx, text in all_code_outputs
            if cell_idx in wanted
        ]
    return [
        (cell_idx, text) for cell_idx, text in all_code_outputs
        if cell_idx > markdown_cell
    ]


def check_notebook(path: Path, window: int = WINDOW) -> dict:
    """Scan a single notebook. Returns a structured dict compatible with
    JSON serialization (so the script can be consumed by CI gates)."""
    try:
        nb = json.loads(path.read_text(encoding="utf-8"))
    except Exception as e:
        return {
            "path": str(path),
            "verdict": "ERROR",
            "errors": [f"json.loads failed: {e}"],
            "findings": [],
            "relational_claims": [],
        }

    if window < 1:
        return {
            "path": str(path),
            "verdict": "ERROR",
            "errors": ["window must be a positive integer"],
            "findings": [],
            "relational_claims": [],
        }

    cells = nb.get("cells", []) or []
    findings: list[dict] = []
    derived_claims: list[dict] = []
    relational_claims: list[dict] = []
    skipped_lit = 0
    skipped_no_prev = 0
    skipped_no_output = 0
    # #24289 famille 1: outputs of EVERY code cell above the current one,
    # not just the WINDOW's -- a synthesis cell legitimately recalls a
    # value measured much earlier (GT-20c: 15,0 % printed by cell 13,
    # cited by cell 31 whose window is [29, 27, 25]).
    earlier_outputs: list[tuple[int, str]] = []
    # Numeric tokens printed by ANY code cell of the notebook -- the
    # operand gate of the famille-3 registry below ("4 683² ≈ 21,9" is
    # auditable because 4683 is printed).
    all_output_numbers: set[str] = set()
    # #24289 famille 3: values whose DERIVATION is written in the prose of
    # the current cell or a cell above, operand printed by the outputs.
    derived_shown: set[str] = set()
    # Integer values printed by any code cell -- the operand pool of the
    # famille-3 ratio resolver below (48 and 120 resolve "40 %").
    all_output_ints: set[int] = set()
    # Decimal values printed by any code cell -- the provenance condition of
    # the #30367 prose-derivation prover (voie N) : un operande annonce en
    # prose doit etre une valeur que le carnet DECLARE.
    all_output_decimals: set[Decimal] = set()
    # #33843 : les numeros de section du carnet (« ### 3.2 Controle ... »)
    # -- un renvoi a une section n'est pas une mesure.
    heading_numbers: set[str] = set()
    # #33843 : toutes les sorties du carnet, pour la recherche AVAL (la
    # prose annonce une valeur que la cellule de code qui suit imprime).
    all_code_outputs: list[tuple[int, str]] = []
    for cell_idx, cell in enumerate(cells):
        if cell.get("cell_type") == "code":
            text = _output_text(cell.get("outputs") or [])
            if text:
                all_code_outputs.append((cell_idx, text))
        elif cell.get("cell_type") == "markdown":
            source = "".join(
                cell.get("source", [])
                if isinstance(cell.get("source"), list)
                else [str(cell.get("source", ""))]
            )
            for heading in _HEADING_NUMBER_RE.finditer(source):
                heading_numbers.add(heading.group(1))

    for idx, cell in enumerate(cells):
        if cell.get("cell_type") != "markdown":
            if cell.get("cell_type") == "code":
                text = _output_text(cell.get("outputs") or [])
                if text:
                    earlier_outputs.append((idx, text))
                    tokens = _NUM_TOKEN_RE.findall(text) + _NUM_TOKEN_RE.findall(
                        _normalize_output_text(text)
                    )
                    all_output_numbers.update(tokens)
                    for tok in tokens:
                        parsed = _parse_decimal(_ungroup_number(tok))
                        if parsed is not None:
                            all_output_decimals.add(parsed)
                    for tok in tokens:
                        try:
                            v = float(tok)
                        except ValueError:
                            continue
                        # float("7"*400) = inf ; is_integer() rend False sur
                        # inf/nan, ce qui evite le int(inf) OverflowError.
                        if v > 0 and v.is_integer():
                            all_output_ints.add(int(v))
            continue
        src = "".join(cell.get("source", []) if isinstance(cell.get("source"), list) else [str(cell.get("source", ""))])
        if not src:
            skipped_lit += 1
            continue
        # Find the previous code cells (within window) with output.
        prev_code_idxs: list[int] = []
        for j in range(idx - 1, -1, -1):
            if cells[j].get("cell_type") == "code":
                prev_code_idxs.append(j)
                if len(prev_code_idxs) >= window:
                    break

        output_texts: list[tuple[int, str]] = []
        for j in prev_code_idxs:
            outputs = cells[j].get("outputs") or []
            output_texts.append((j, _output_text(outputs)))

        metrics, metric_sources = _extract_claim_metrics(output_texts)
        relational_claims.extend(
            _check_relational_claims(
                _strip_fenced_blocks(src),
                idx,
                metrics,
                metric_sources,
                prev_code_idxs,
            )
        )

        # Exclure la section bibliographique, pas la prose qui l'entoure :
        # une affirmation courte avant les références ou une section sœur après
        # celles-ci doit rester vérifiable (#17830).
        # Retirer d'abord les blocs de code : leurs faux titres ne doivent pas
        # masquer la prose qui les suit ni terminer une bibliographie.
        remaining = _strip_fenced_blocks(src)
        parts = []
        found_literature = False
        while (lit_pos := _lit_marker_pos(remaining)) >= 0:
            found_literature = True
            parts.append(remaining[:lit_pos])
            level = len(re.match(r"#+", remaining[lit_pos:]).group())
            following = re.search(
                rf"^#{{1,{level}}}[ \t]+", remaining[lit_pos + level:], re.MULTILINE
            )
            if following is None:
                remaining = ""
                break
            remaining = remaining[lit_pos + level + following.start():]
        parts.append(remaining)
        scan_src = "\n".join(parts)
        if found_literature and not scan_src.strip():
            skipped_lit += 1
            continue
        # Drop heading lines + table-headers + code fences from the prose
        # we scan (structurals are not quantitative claims).
        prose = CLAIM_CHECK_RE.sub("", _strip_md_structure(scan_src))
        # #24289 famille 3: register the values this cell DERIVES in plain
        # sight (formula written next to the value, operand printed by the
        # outputs). Values registered here and by the cells above stay
        # auditable by the reader -- not fabrication findings.
        for m in _DERIVATION_SQUARE_RE.finditer(scan_src):
            if _ungroup_number(m.group("base")) in all_output_numbers:
                derived_shown.add(_normalize_num(m.group("val")))
        for m in _DERIVATION_SQUARE_INV_RE.finditer(scan_src):
            if _ungroup_number(m.group("base")) in all_output_numbers:
                derived_shown.add(_normalize_num(m.group("val")))
        if not prev_code_idxs:
            skipped_no_prev += 1
            continue
        if not any(text for _, text in output_texts):
            skipped_no_output += 1
            continue
        raw_out_text = "\n".join(text for _, text in output_texts)
        # #12076: the direct search compares normalized claim vs normalized
        # output; the fuzzy fallback keeps the RAW text (its comma-gate, clause
        # (c), reads large-number signals from the commas themselves).
        out_text = _normalize_output_text(raw_out_text)
        # Extract numeric claims from the markdown prose. We iterate via
        # finditer so we get (span_start, span_end, raw) for each match
        # -- this is needed for the version-token and inline-code-span
        # filters added in c.366 / #11694.
        for m in NUMERIC_RE.finditer(prose):
            raw = m.group(0)
            match_pos = m.start()
            match_end = m.end()
            norm = _normalize_num(raw)
            # #24289 famille E : un jeton composite (liste de labels, numero
            # de version, couple de valeurs) n'est pas une mesure -- sa
            # forme normalisee ne peut figurer dans aucune sortie. Le
            # verdict de fabrication y serait decide d'avance.
            if _is_composite_numeric_token(raw):
                continue
            derived_context = bool(_DERIVED_CONTEXT_RE.search(
                _line_around(prose, match_pos, match_end)
            ))
            if (
                not _substantive(norm)
                and not _unit_bearing(raw, prose, match_end)
                and not derived_context
            ):
                continue
            # FP filters (c.366): skip version-number citations and
            # numbers inside quoted exception/version/path spans.
            if _is_section_reference(prose, match_pos, match_end):
                continue
            if _is_version_token(prose, match_pos):
                continue
            # #33843 : version d'un outil (« g++ 16.2 », « vLLM 0.6+ »,
            # « leanprover/lean4:v4.33.0 ») -- un fait d'environnement,
            # jamais une mesure de la cellule qui suit.
            if _is_tool_version_token(prose, match_pos):
                continue
            # #33843 : renvoi structurel (« Open 18.5-18.6 », « les
            # theoremes 65.1 et 65.2 », « les sections 1.2 et 1.3 »).
            if _is_structural_pointer(prose, match_pos, match_end):
                continue
            # #33843 : numero de section du carnet (« utilise en 3.2 »).
            if _is_heading_number_reference(
                norm, raw, prose, match_pos, match_end, heading_numbers
            ):
                continue
            # #35359 : etiquette entiere d'un lien vers un carnet du depot
            # (« [2.9](<chemin relatif vers le carnet>) »).
            if _is_document_link_label(prose, match_pos, match_end):
                continue
            # #24289 famille 2: a number glued to a word by a slug
            # separator is a component of an identifier, not a measurement.
            if _is_identifier_component(prose, match_pos, match_end):
                continue
            # #24289 famille B: a number between the brackets of a cell
            # anchor is a POSITION in the notebook, not a measurement.
            if _is_cell_index_reference(prose, match_pos, match_end):
                continue
            if _in_exception_code_span(prose, match_pos, match_end):
                continue
            # #30598 : un jeton numerique situe DANS un horodatage
            # `hh:mm:ss` est une position dans le temps, pas une mesure.
            if _is_timestamp_token(prose, match_pos, match_end):
                continue
            # c.415 (#11873): three additional pedagogical-prose FP families
            # measured at 72% baseline (216/300). Line-scoped filters that
            # only suppress when the SAME line carries a list/legend/
            # threshold signal, so unrelated legitimate prose numerics on
            # adjacent lines stay detected.
            #
            # NB: match_pos/match_end are computed against `prose`
            # (the markdown source with structural lines stripped), so the
            # filter functions MUST also be called against `prose` to
            # keep line offsets aligned. Calling them with `src` returns
            # the wrong slice because line offsets in `src` don't match
            # the offsets in `prose` (cf. c.415 #11873 verification).
            if _is_imperative_list_value(prose, match_pos, match_end):
                continue
            if _is_legend_equation(prose, match_pos, match_end):
                continue
            if _is_threshold_expression(prose, match_pos, match_end):
                continue
            # #14905 (two distinct causes, two distinct filters):
            # (2,2) is a grid coordinate, not the decimal 2.2.
            if _is_coordinate_tuple(prose, match_pos, match_end):
                continue
            # #31378: {1,2} is a coalition, 'Joueurs 2,3 = ...' an
            # enumeration of players -- neither is the decimal 1.2 / 2.3.
            if _is_brace_set_of_integers(prose, match_pos, match_end):
                continue
            if _is_labeled_index_list(prose, match_pos, match_end):
                continue
            # Family D: hyperparameters / specifications are inputs, never
            # printed by the code cell that follows them.
            if _is_input_specification(prose, match_pos, match_end):
                continue
            # #15430: prices are documented external facts (provenance, not
            # form): currency around the number or a tariff unit after it.
            if _is_monetary_value(prose, match_pos, match_end):
                continue
            # #30367 famille 2 : la valeur annoncee est le resultat d'une
            # operation ecrite dans le meme paragraphe, ou le rapport de deux
            # colonnes d'une meme ligne de sortie.
            if _prose_derived_value(
                norm, raw, prose, match_pos, match_end, all_output_decimals
            ):
                continue
            if _is_output_row_ratio(
                norm, prose, match_pos, match_end, output_texts
            ):
                continue
            # #30367 famille 3 : la valeur est annoncee comme mesuree plus
            # bas dans le carnet, et le carnet l'y imprime reellement.
            if _is_forward_referenced_value(
                norm, prose, match_pos, match_end, cells, idx
            ):
                continue
            # #24289 famille C: an anchor governs the SENTENCE that cites
            # it, not every claim of the line.
            claim_scope = _sentence_around(prose, match_pos, match_end)
            # The PROOF sources keep the paragraph scope (the line): a
            # paragraph may name the source of a claim in a NEIGHBOURING
            # sentence -- measured on ICT-19 (25/11) : the values
            # `repair_gain(S4) = +0.8217` are printed by cell 23, named by
            # "(ICT-19b §8, §13)" in the sentence that FOLLOWS the one that
            # states them, while "(section 5.1)" of that first sentence
            # resolves to no cell at all.
            claim_line = _line_around(prose, match_pos, match_end)
            anchored_outputs = [
                item for item in _anchored_output_cells(claim_line, cells, idx)
                if item[0] not in prev_code_idxs
            ]
            # Keep the historical local window. A more distant output is
            # considered only when the claim's own line names a source cell or
            # a uniquely declared section, and that anchor identifies one
            # output containing the value. An ambiguous anchor is not proof.
            # #33843 : lectures numeriques du claim (equivalence de format
            # et d'arrondi, groupe coupe par une espace).
            claim_readings = _claim_readings(raw, prose, match_pos)
            local_match = _value_present(
                norm, raw, raw_out_text, claim_readings, normalized=out_text
            )
            distant_matches = [
                text for _, text in anchored_outputs
                if _value_present(norm, raw, text, claim_readings)
            ]
            if local_match or len(distant_matches) == 1:
                continue
            # #24289 famille 1: the value may live in a code cell above
            # the window -- a synthesis cell recalling an earlier
            # measurement is supported prose, not fabrication. When the
            # claim names a source cell or a section, that anchor governs
            # instead: an ambiguous anchor is not proof.
            anchor_named = bool(
                _CELL_ANCHOR_RE.search(claim_scope)
                or _SECTION_ANCHOR_RE.search(claim_scope)
            )
            fallback_outputs = earlier_outputs
            if window != WINDOW:
                allowed_cells = set(prev_code_idxs)
                fallback_outputs = [
                    (cell_idx, text) for cell_idx, text in earlier_outputs
                    if cell_idx in allowed_cells
                ]
            if not anchor_named and any(
                _value_present(norm, raw, text, claim_readings)
                for _, text in fallback_outputs
            ):
                continue
            # #33843 : la valeur annoncee peut etre imprimee par une
            # cellule SITUEE PLUS BAS (la cellule de code qui suit la
            # prose, ou une cellule plus loin) -- symetrique du repli
            # large vers le haut du #24289 famille 1. Une ancre nommant
            # une cellule du dessus continue de gouverner : la preuve ne
            # se cherche pas ailleurs.
            downstream_scope = _downstream_scope(
                claim_scope, cells, idx, all_code_outputs
            )
            if downstream_scope and any(
                _value_present(norm, raw, text, claim_readings)
                for _, text in downstream_scope
            ):
                continue
            # #24289 famille 3: the value is DERIVED in plain sight
            # (formula written in the prose, operand printed) -- a proof
            # whatever the context, so it is tested before the
            # derived-context category below.
            if norm in derived_shown:
                continue
            # #24289 famille 3, variante complement : « 85,0 % » dont le
            # complement (15,0 %) est ecrit avec son % dans la cellule et
            # imprime par une sortie -- 85 = 100 - 15,0.
            if _complement_supported_percent(
                raw, norm, prose, earlier_outputs
            ):
                continue
            # #24289 famille 3, variante ratio : « x % » dont les deux
            # entiers du ratio sont imprimés par les sorties. La spec
            # amont l'arbitre NON PREUVE (operands non nommés dans la
            # prose) : la variante ne blanchit plus le claim, elle
            # l'achemine vers le suivi derived_claims -- verdict
            # CLAIM_UNPROVEN -- même quand la prose ne porte pas de mot
            # de contexte de dérivation (sinon il tomberait en finding
            # FABRICATION).
            ratio_solvable = _ratio_supported_percent(
                raw, norm, frozenset(all_output_ints)
            )
            if derived_context or ratio_solvable:
                proof_outputs = [(cell_idx, text) for cell_idx, text in output_texts if text]
                proof_outputs.extend(anchored_outputs)
                proof_outputs = list({cell_idx: text for cell_idx, text in proof_outputs}.items())
                proved = sum(
                    _derived_value_proven(norm, prose, match_pos, match_end, text)
                    for _, text in proof_outputs
                )
                if proved == 1:
                    continue
                derived_claims.append({
                    "markdown_cell": idx,
                    "code_cell": prev_code_idxs[0],
                    "window": prev_code_idxs,
                    "raw": raw,
                    "normalized": norm,
                    "context": _excerpt(src, raw),
                    "status": "UNPROVEN_DERIVATION",
                })
                continue
            findings.append({
                "markdown_cell": idx,
                "code_cell": prev_code_idxs[0],
                "window": prev_code_idxs,
                "raw": raw,
                "normalized": norm,
                "context": _excerpt(src, raw),
            })

    relational_counts = {
        status: sum(1 for claim in relational_claims if claim["status"] == status)
        for status in ("SUPPORTED", "CONTRADICTED", "UNPROVEN")
    }
    if findings:
        verdict = "FABRICATION_DETECTED"
    elif relational_counts["CONTRADICTED"]:
        verdict = "CONTRADICTION_DETECTED"
    elif relational_counts["UNPROVEN"] or derived_claims:
        verdict = "CLAIM_UNPROVEN"
    else:
        verdict = "CLEAN"
    return {
        "path": str(path),
        "verdict": verdict,
        "window_size": window,
        "findings": findings,
        "derived_claims": derived_claims,
        "relational_claims": relational_claims,
        "stats": {
            "skipped_literature": skipped_lit,
            "skipped_no_prev_code": skipped_no_prev,
            "skipped_no_output": skipped_no_output,
            "relational_claims": relational_counts,
            "derived_claims_unproven": len(derived_claims),
        },
    }


def _excerpt(src: str, raw: str) -> str:
    """Return a 70-char excerpt around the raw claim, for diagnostics."""
    pos = src.find(raw)
    if pos < 0:
        return raw[:70]
    start = max(0, pos - 30)
    end = min(len(src), pos + len(raw) + 40)
    return src[start:end].replace("\n", " ")[:120]


def render(result: dict) -> str:
    lines: list[str] = []
    p = result["path"]
    v = result["verdict"]
    head = f"NOTEBOOK {p} -- verdict: {v}"
    lines.append(head)
    lines.append("=" * len(head))
    if result.get("errors"):
        for e in result["errors"]:
            lines.append(f"  ! {e}")
    s = result.get("stats", {})
    if s:
        lines.append(
            f"  scanned: lit-skip={s.get('skipped_literature', 0)}, "
            f"no-prev={s.get('skipped_no_prev_code', 0)}, "
            f"no-output={s.get('skipped_no_output', 0)}"
        )
    if result["findings"]:
        lines.append(f"  findings: {len(result['findings'])} potential fabrication(s)")
        for f in result["findings"]:
            lines.append(
                f"    md[{f['markdown_cell']}] (after code[{f['code_cell']}]) "
                f"raw={f['raw']!r} normalized={f['normalized']!r}"
            )
            lines.append(f"      context: ...{f['context']}...")
    for claim in result.get("relational_claims", []):
        relation = ""
        if "op" in claim:
            relation = (
                f" {claim['left']!r}={claim['left_value']!r} "
                f"{claim['op']} {claim['right']!r}={claim['right_value']!r}"
            )
        lines.append(
            f"  claim {claim['id']!r}: {claim['status']} at "
            f"md[{claim['markdown_cell']}]{relation}"
        )
        if claim.get("reason"):
            lines.append(f"    reason: {claim['reason']}")
    return "\n".join(lines)


def main() -> int:
    ap = argparse.ArgumentParser(
        description=(
            "Detect markdown cells that cite numeric values absent from the "
            "previous code cell's output (c.290 pathologie, C.5 violation)."
        ),
        epilog=(
            "Exit: 0 CLEAN, 1 advisory finding (numeric, contradicted, or "
            "unproven), 2 ERROR. Use --json for CI consumption."
        ),
    )
    ap.add_argument("notebooks", nargs="+", help="paths to .ipynb files")
    ap.add_argument("--window", type=int, default=WINDOW,
                    help=f"number of previous code cells to scan (default {WINDOW})")
    ap.add_argument("--json", action="store_true", dest="as_json",
                    help="JSON output (one result per notebook)")
    args = ap.parse_args()
    if args.window < 1:
        ap.error("--window must be a positive integer")

    results: list[dict] = []
    for nb_path in args.notebooks:
        p = Path(nb_path)
        if not p.exists():
            results.append({
                "path": str(p),
                "verdict": "ERROR",
                "errors": [f"file not found: {p}"],
                "findings": [],
                "relational_claims": [],
            })
            continue
        results.append(check_notebook(p, window=args.window))

    if args.as_json:
        print(json.dumps(results, ensure_ascii=False, indent=2))
    else:
        for r in results:
            print(render(r))
            print()

    advisory = sum(
        1
        for result in results
        if result["verdict"] in {
            "FABRICATION_DETECTED",
            "CONTRADICTION_DETECTED",
            "CLAIM_UNPROVEN",
        }
    )
    errored = sum(1 for result in results if result["verdict"] == "ERROR")
    if errored:
        return 2
    return 1 if advisory else 0


if __name__ == "__main__":
    sys.exit(main())
