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
    s_lower = source.lower()
    best = -1
    for marker in _LIT_MARKERS:
        i = 0
        while True:
            j = s_lower.find(marker, i)
            if j < 0:
                break
            at_line_start = (j == 0) or s_lower[j - 1] == "\n"
            if at_line_start and (best < 0 or j < best):
                best = j
            i = j + 1
    return best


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
    r"codellama\b|vicuna\b|wizardlm\b|orca\b|yi\b|zephyr\b"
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
    r"tableaux"
    r")\b\.?|§)\s*$"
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


def _is_section_reference(prose: str, match_pos: int) -> bool:
    """Return True if the numeric match at `match_pos` is a section reference
    ("La section 4.5", "(§3.2)") -- a pointer to another part of the document,
    not a quantitative claim. c.421 / #12093 (GT-16 4/4 FP).

    Looks at the 40 chars BEFORE the match; if the deepest section-marker
    token ends right before the number, the number names a section, not a
    measurement. The marker may be a word ("section", "annexe") or the §
    glyph directly abutting the number ("§3.2").
    """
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
    return bool(_IDENTIFIER_TELL_RE.search(before))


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


def _ungroup_number(token: str) -> str:
    """Collapse francophone digit grouping ("4 683" -> "4683") so a prose
    operand can be compared to the flat tokens an output prints."""
    t = token.replace(" ", "").replace(" ", "").replace("\xa0", "")
    if t.count(",") == 1 and "." not in t:
        t = t.replace(",", ".")
    return t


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

        # The literature heuristic suppresses only NOISY numeric extraction in
        # cells that ARE bibliography blocks. A pedagogical cell that ends with
        # a `## Sources` tail (#17830) still needs its prose scanned -- c.290-
        # style false negatives hide there. We scan only the pre-bibliography
        # region and skip the cell only when the marker opens it within the
        # first 200 chars of stripped content.
        scan_src = src
        lit_pos = _lit_marker_pos(src)
        if lit_pos >= 0:
            head = src[:lit_pos].strip()
            if len(head) < 200:
                skipped_lit += 1
                continue
            scan_src = src[:lit_pos]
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
            if _is_section_reference(prose, match_pos):
                continue
            if _is_version_token(prose, match_pos):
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
            local_match = norm in out_text or _fuzzy_present(norm, raw_out_text)
            distant_matches = [
                text for _, text in anchored_outputs
                if norm in _normalize_output_text(text) or _fuzzy_present(norm, text)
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
                norm in _normalize_output_text(text)
                or _fuzzy_present(norm, text)
                for _, text in fallback_outputs
            ):
                continue
            # #24289 famille 3: the value is DERIVED in plain sight
            # (formula written in the prose, operand printed) -- a proof
            # whatever the context, so it is tested before the
            # derived-context category below.
            if norm in derived_shown:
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
