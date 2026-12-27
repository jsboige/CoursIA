#!/usr/bin/env python
# -*- coding: utf-8 -*-


# Copy of `argumentation_analysis/reporting/restitution/quote_fidelity.py` from
# the 2025-Epita-Intelligence-Symbolique project
# (https://github.com/jsboigeEpita/2025-Epita-Intelligence-Symbolique),
# Copyright (c) 2025 jsboigeEpita, MIT License.
# Source commit: 9a7cb6b2d (2026-12-22, #16457 lot 5).
# Upstream git blob: 8bc1ffc00bbff863ff5a24f1f05fefe3254015b1.
# Import rationale: the literal `argumentation_analysis.*` imports resolve
# through `_epita_vendor_shim.py` -- see NOTICE-EPITA in this directory.
#
# Verbatim integrity: file content below this header is identical to the
# upstream source at the cited commit (LF line ends). No CoursIA modification.
"""#3389 — a « … » span in the reader's prose is checked against the document.

The v1 panel's cycle 0 measured three facts the report could not see about
itself. Act III printed an invitation between « » that the document does not
carry (one pronoun changed), Act II printed a French translation of an
English document as if it were the document's words while Act III of the same
fiche quoted the English original, and the non-French documents' exact quotes
stayed untranslated inside the French prose.

Nothing compared those spans with the text. ``reader_vocabulary_check``
(#3319) catches a pre-computed verdict printed between « », and the
readability gate treats every « … » as quoted data and skips it
(``_QUOTED_SPAN_RE``) — both assume a span IS the document's words. This
module stops assuming.

**One producer.** The judge's ``document_quote`` check (#3375 tranche 3) and
this render check are the SAME rule: a quote is located when it occurs in the
document after normalising case, whitespace, typographic apostrophes and
quotation marks, with ``[…]`` read as an elision gap. ``normalise_for_citation``
and ``occurs_in_document`` are that one rule; ``judge_panel.is_cited``
delegates to them instead of carrying a second copy.

**Three labels, at write time.** Every span is one of

* ``verbatim`` — a substring of the document (gap-aware);
* ``translation`` — not in the document, and the document's language differs
  from the report's, so the span can only be a rendering of the original;
* ``unverified`` — neither: same-language prose that the document does not
  carry.

The acts run while the text is in memory (``state.raw_text``), so the
classification happens where the prose is produced, not in a later audit.

**The degradation, never the silence.** An ``unverified`` span loses its
guillemets: it reads as the paraphrase it is. A ``translation`` span loses
them too — the policy says the ORIGINAL goes between « », followed by its
French rendering marked ``(trad. : …)``, so a translation is never printed
between « » on its own, and the original is not mechanically recoverable from
it. A ``verbatim`` span is never touched: an exact quote passes byte-identical.

Nothing here is fuzzy (#3385's rule): an approximate match is a guess. The
check never forbids quoting and asks the writer nothing — the writer prompt is
not told to be careful.

**Privacy.** The event carries the act name and counts, never a span: the
audit object holds no text of the document's words, and ``motif`` prints
numbers only.
"""

from __future__ import annotations

import re
from dataclasses import dataclass
from typing import Any, List, Optional, Tuple

#: The report's own language. The three acts and the deep synthesis are
#: written in French, so a span can only be a TRANSLATION when the document
#: is in another language.
REPORT_LANGUAGE = "fr"

#: One quotation span. Non-greedy by construction (the class excludes both
#: guillemets), bounded so a malformed pair cannot swallow a whole act.
_SPAN_RE = re.compile(r"«([^«»]{1,4000})»")

#: An elision gap inside a quotation: ``[…]``, ``[...]``, ``[ … ]``. This is
#: the one marker the project already prints when a producer bounds a quote
#: (``cited_units.CUT_MARKER``).
_GAP_RE = re.compile(r"\[\s*(?:…|\.\.\.)\s*\]")

#: A French rendering printed right after the closing guillemet — the form
#: ask 3 of #3389 asks for: ``« original » (trad. : …)``.
_RENDERING_RE = re.compile(r"^[ \t]*\((?:trad|traduction)[^)]{0,400}\)", re.I)

#: Typographic variants folded to their ASCII form before matching. An
#: apostrophe the writer types as ’ and the document carries as ' is the
#: same word; folding it is not fuzzy matching, it is one alphabet.
_FOLD = str.maketrans(
    {
        "’": "'",
        "‘": "'",
        "ʼ": "'",
        "´": "'",
        "“": '"',
        "”": '"',
        " ": " ",
        " ": " ",
        "­": "",
    }
)

_WS_RE = re.compile(r"\s+")

# #3465 — markdown markup is FORM, not content. The third-family judge
# quotes the RENDERED text of a markdown answer (emphasis markers dropped,
# lines re-flowed) and 6 of its 7 quotes were dropped for formatting alone.
# Only the markup folds, on BOTH sides: no fuzzy matching, no edit
# distance — a changed word still misses, and a span that only exists by
# joining two separate emphasised fragments still misses (the prose
# between the fragments stays).
#: Emphasis/code delimiters and guillemets-as-prose-quotes, dropped anywhere.
#: Mid-word characters survive: an apostrophe (l'impôt), a hyphen, a digit.
#: An isolated ``*`` (a multiplication sign) folds too — markup is form.
_MD_CHARS_RE = re.compile(r"[*_`«»]")
#: Structural markers, only at the start of a line (possibly indented):
#: ATX headings (``## Titre``), blockquotes (``> citation``), list bullets
#: (``- item``, ``* item``, ``+ item``, ``1. item``). A ``>`` mid-sentence
#: (a comparison, ``n > 3``) is content and stays.
_MD_LINE_RE = re.compile(
    r"(?m)^[ \t]*(?:#{1,6}[ \t]+|>[ \t]?|[-*+][ \t]+|\d{1,3}\.[ \t]+)"
)

#: Labels an audit can count. ``verbatim`` and ``translation`` and
#: ``unverified`` are the issue's three; ``untranslated`` is a verbatim span
#: of a foreign document printed with no ``(trad. : …)`` rendering beside it —
#: exact, but unreadable for the report's reader, and named so the panel can
#: count it.
VERBATIM = "verbatim"
TRANSLATION = "translation"
UNVERIFIED = "unverified"


def normalise_for_citation(text: Any) -> str:
    """The comparison form of ``text``: case, whitespace, quotes folded —
    and markdown markup (#3465).

    Case folding is deliberate (#3389 ask 1): capitalisation is typography,
    not wording. Whitespace runs collapse so a line-wrapped quote still
    matches; typographic apostrophes and quotation marks fold to ASCII.
    Markdown markup is the same class of form: a judge that quotes the
    rendered text has still quoted the text. Markup folds, CONTENT never
    does — no fuzzy matching, and the length floor of the caller stays.

    Delegates to :func:`folded_with_offsets` — the fold is ONE
    implementation, and the reading-window locator (#3517) reads the same
    characters through the offsets it keeps.
    """
    return folded_with_offsets(text)[0]


def _drop_matches(
    pattern: "re.Pattern[str]", s: str, offsets: List[int]
) -> Tuple[str, List[int]]:
    """``pattern.sub("", s)`` with each surviving character's offset kept."""
    out_chars: List[str] = []
    out_offsets: List[int] = []
    pos = 0
    for match in pattern.finditer(s):
        out_chars.append(s[pos : match.start()])
        out_offsets.extend(offsets[pos : match.start()])
        pos = match.end()
    out_chars.append(s[pos:])
    out_offsets.extend(offsets[pos:])
    return "".join(out_chars), out_offsets


def folded_with_offsets(text: Any) -> Tuple[str, List[int]]:
    """``(folded, offsets)`` — the fold of :func:`normalise_for_citation`
    where ``offsets[i]`` is the position ``folded[i]`` came from.

    #3517 — the rule decides whether a quote "occurs"; the reading-window
    locator must decide WHERE, on the same acceptance, so the fold here is
    the rule's own (same order, same regexes) and additionally remembers
    each surviving character's original index. A match found in ``folded``
    then names the document's position it sits at, and "the rule accepts"
    and "the locator finds" cannot drift apart: both read this one string.

    The steps mirror :func:`normalise_for_citation` exactly — markup
    characters dropped anywhere, structural markers dropped at line starts,
    typographic fold, whitespace runs collapsed to one space, stripped,
    casefolded — with offsets carried through each step. ``casefold`` runs
    per character (it can expand, e.g. ``ß`` → ``ss``; every expansion
    carries its source's offset).
    """
    if not text:
        return "", []
    raw = str(text)
    offsets = list(range(len(raw)))
    # markup characters dropped anywhere, THEN structural markers at line
    # starts — the order normalise_for_citation applies them in.
    folded, offsets = _drop_matches(_MD_CHARS_RE, raw, offsets)
    folded, offsets = _drop_matches(_MD_LINE_RE, folded, offsets)
    out_chars: List[str] = []
    out_offsets: List[int] = []
    space_pending = False
    for char, offset in zip(folded, offsets):
        for piece in char.translate(_FOLD):
            if piece.isspace():
                # one whitespace run → one space, emitted only when a
                # non-space follows it (leading runs strip for free,
                # trailing runs never emit)
                space_pending = True
            else:
                if space_pending and out_chars:
                    out_chars.append(" ")
                    out_offsets.append(offset)
                space_pending = False
                for folded_char in piece.casefold():
                    out_chars.append(folded_char)
                    out_offsets.append(offset)
    return "".join(out_chars), out_offsets


def split_on_elision_gaps(span: Any) -> List[str]:
    """The span's pieces between its elision gaps ``[…]``, raw and in order.

    #3517 — ONE splitter for the rule and its users: :func:`_fragments`
    normalises the pieces for comparison, and the reading-window locator
    folds each piece itself because it needs the DOCUMENT's offsets, not the
    folded copy's. A span without a gap is the span.
    """
    return [p for p in _GAP_RE.split(str(span or "")) if p and p.strip()]


def citation_fragments(span: Any) -> List[str]:
    """The span's comparison fragments — ONE producer for the rule and its users.

    #3517 — :func:`occurs_in_document` searches these fragments in the folded
    document; the reading-window locator searches the SAME fragments in the
    SAME folded document (:func:`folded_with_offsets`), so "the rule accepts"
    and "the locator finds" are one predicate, not two that can drift.
    """
    return _fragments(str(span or ""))


def _fragments(span: str) -> List[str]:
    """The span split on its elision gaps, each fragment normalised."""
    parts = [normalise_for_citation(p) for p in split_on_elision_gaps(span)]
    return [p for p in parts if p]


def occurs_in_document(span: Any, document: Any) -> bool:
    """True when ``span`` occurs in ``document`` after normalisation.

    ``[…]`` is a GAP, not a literal: the fragments must occur IN ORDER,
    each after the previous one's end. A span whose fragments are empty
    (nothing but a gap) is not a citation.
    """
    fragments = _fragments(span)
    if not fragments:
        return False
    haystack = normalise_for_citation(document)
    if not haystack:
        return False
    cursor = 0
    for fragment in fragments:
        found = haystack.find(fragment, cursor)
        if found < 0:
            return False
        cursor = found + len(fragment)
    return True


def normalised_quote_in(text: Any, quote: Any) -> bool:
    """The judge's check (#3375) expressed on this module's rule.

    Same floor as before — a word or two is a keyword, not a citation — and
    the same matcher as the render's, gap included, from ONE implementation.
    A judge that elides the middle of its quote with ``[…]`` has still quoted
    the text; without the gap rule its item was dropped by a technicality.
    """
    needle = normalise_for_citation(quote)
    if len(needle) < 8:
        return False
    return occurs_in_document(quote, text)


def document_language(document: Any) -> str:
    """``"fr"``/``"en"``/``"de"``/``"unknown"``/``"unlisted"`` — the one detector.

    #3425 — ``unlisted`` is a real answer, not a fourth language: the probe is
    long enough and no list the heuristic carries covers it. It is the answer
    that licenses :data:`TRANSLATION` below; ``unknown`` never does.

    Lazy on purpose: the import pulls the conversational orchestrator, and
    the common case (a French document, every span verbatim) never asks this
    function at all. A detector that cannot answer returns ``"unknown"``,
    which never licenses the ``translation`` label — an unproven language is
    not a proven translation (anti-#1019).

    No memoisation (R1141): the first cut cached the verdict under the
    document's first 2 000 characters, and the corpus holds documents cut
    from one source — the second twin inherited the first's language. The
    call runs once per act (``sanitize_document_quotes`` resolves the
    language once and passes it to every span), so the cache bought three
    heuristic probes per document and cost the label's ownership.
    """
    text = str(document or "")
    if not text:
        return "unknown"
    try:
        from argumentation_analysis.agents.core.text_scoring import detect_language

        lang = str(detect_language(text) or "unknown")
    except Exception:  # noqa: BLE001 — a probe that cannot run proves nothing
        lang = "unknown"
    return lang


def classify_span(
    span: str,
    document: str,
    lang: Optional[str] = None,
    report_language: str = REPORT_LANGUAGE,
) -> str:
    """``verbatim`` / ``translation`` / ``unverified`` for one span."""
    if occurs_in_document(span, document):
        return VERBATIM
    doc_lang = document_language(document) if lang is None else lang
    # #3425 — the two "no listed language" answers are NOT interchangeable:
    # ``unknown`` (too thin a probe) proves nothing about the document, so the
    # span stays ``unverified`` (anti-#1019); ``unlisted`` (a long probe that
    # no listed language covers) proves the document is NOT in the report's
    # language, which is exactly what licenses a ``translation``. Both are
    # excluded from the named case, only the second falls through to it.
    if doc_lang not in ("unknown", report_language):
        return TRANSLATION
    return UNVERIFIED


@dataclass(frozen=True)
class QuoteAudit:
    """What the check did to one act's prose — counts and the degraded text.

    No span is kept: the record may travel to the appendix, and the document's
    words must not (#3249's rule, #3389's privacy paragraph).
    """

    text: str
    spans: int = 0
    verbatim: int = 0
    untranslated: int = 0
    translation: int = 0
    unverified: int = 0

    @property
    def degraded(self) -> int:
        return self.translation + self.unverified

    def motif(self, act_label: str) -> str:
        """The state's record of the gesture, or ``""`` when nothing moved.

        Wording is counts only. ``untranslated`` is reported even though the
        prose is exact: an exact quote a French reader cannot read is the
        other half of #3389 ask 3, and the panel needs to count it.
        """
        if not self.spans:
            return ""
        parts: List[str] = []
        if self.degraded:
            parts.append(
                f"{self.degraded} citation(s) retirée(s) des guillemets "
                f"({self.translation} traduction(s) de la langue source, "
                f"{self.unverified} non retrouvée(s) dans le document) — "
                "elles se lisent désormais comme des paraphrases"
            )
        if self.untranslated:
            parts.append(
                f"{self.untranslated} citation(s) fidèle(s) restée(s) dans la "
                "langue du document sans rendering français"
            )
        if not parts:
            return ""
        return (
            f"{act_label} : « … » comparés au document à l'écriture — "
            f"{self.verbatim}/{self.spans} fidèle(s) ; "
            + " ; ".join(parts)
            + " (#3389)."
        )


def sanitize_document_quotes(
    text: Any,
    document: Any,
    *,
    report_language: str = REPORT_LANGUAGE,
) -> QuoteAudit:
    """Classify every « … » span of ``text`` and degrade the unproven ones.

    ``verbatim`` spans are left BYTE-IDENTICAL — the render of a document
    quoted exactly is not touched at all. ``translation`` and ``unverified``
    spans keep their words and lose their guillemets, so they read as the
    paraphrase they are.

    No document means no check: an empty ``raw_text`` cannot prove anything,
    and stripping every span against an empty corpus would degrade correct
    prose. The prose is returned unchanged, with zero counts.
    """
    source = str(text or "")
    corpus = str(document or "")
    if not source or not corpus:
        return QuoteAudit(text=source)

    lang: Optional[str] = None
    spans = verbatim = untranslated = translation = unverified = 0
    out: List[str] = []
    cursor = 0
    for match in _SPAN_RE.finditer(source):
        inner = match.group(1)
        spans += 1
        if lang is None:
            lang = document_language(corpus)
        label = classify_span(inner, corpus, lang, report_language)
        out.append(source[cursor : match.start()])
        if label == VERBATIM:
            verbatim += 1
            out.append(match.group(0))
            if lang not in ("unknown", report_language):
                tail = source[match.end() : match.end() + 400]
                if not _RENDERING_RE.match(tail):
                    untranslated += 1
        else:
            if label == TRANSLATION:
                translation += 1
            else:
                unverified += 1
            # The words stay, the guillemets go — and the tight boundary is
            # trimmed so the sentence does not keep a double space where the
            # opening guillemet used to sit.
            out.append(inner.strip())
        cursor = match.end()
    out.append(source[cursor:])
    return QuoteAudit(
        text="".join(out),
        spans=spans,
        verbatim=verbatim,
        untranslated=untranslated,
        translation=translation,
        unverified=unverified,
    )


def sanitize_act_quotes(
    narrative: Any,
    state: Any,
    act_label: str,
    *,
    report_language: str = REPORT_LANGUAGE,
) -> Tuple[str, str]:
    """``(prose, motif)`` for one act — the call the three acts make.

    Reads the document off the state (``raw_text``), the same field the acts
    already bound their reader lines to. ``motif`` is empty when the act
    carries no span, or when every span is an exact quote.
    """
    document = getattr(state, "raw_text", "") or ""
    audit = sanitize_document_quotes(
        narrative, document, report_language=report_language
    )
    return audit.text, audit.motif(act_label)
