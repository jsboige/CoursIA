# =============================================================================
# Verbatim port from EPITA-IS (2025-Epita-Intelligence-Symbolique)
# Source file: argumentation_analysis/core/fallacy_attribution.py
# Upstream commit: 9805fc4d (2026-12-07, re-vendor #31047)
# Source LICENSE: MIT (Copyright (c) 2025 jsboigeEpita)
# Verbatim integrity: body SHA1=525f6491f06aaa5b41be93a683852c211eb51004
#
# CoursIA NOTICE: see NOTICE-EPITA, section "Re-vendor #31047".
#
# Dependency notice: the file imports nothing at module level beyond the
# standard library (`re`, `typing`); its only upstream import
# (`argumentation_analysis.utils.taxonomy_loader.taxonomy_definition`) is
# call-time and resolved by the `_taxonomy_loader` shim.
# =============================================================================

# -*- coding: utf-8 -*-
"""#3180 — whose move a fallacy detection or an argument unit is.

The record carries ``move_author``: ``speaker`` (the analysed text's own
speaker commits the move — including a view he ASCRIBES to an adversary or a
group in order to attack it, #3429), ``reported`` (the text quotes or relays
words or positions actually held by another party, named by
``move_author_label``), ``character`` (a
fiction's character commits it — #3390), ``audience`` (an audience
interjection — #3390) or ``editorial`` (the text's own apparatus — an
editor's or translator's note — states it, and no participant of the debate
commits it; #3741). Absent or invalid = not stated: every reader keeps the
historical speaker attribution and invents no third party (#1019). On an
EDITORIAL frame the unstated author is the note's, never the speaker's —
``move_author_on_editorial_frame`` is that one rule.

``is_speaker_move`` is the ONE predicate attribution count sites read. It
accepts the stored dict record and the synthesised ``FallacyDiagnosis`` object
alike, so no reader can drift into its own reading (a reported detection must
never be counted as the speaker's, nor contest the unit that reports it).

``confidence_of`` reads the detector's own confidence off the same record with
#3029's guard (a measurement is a number; anything else — absent, a string, a
bool — is UNMEASURED, never a default value), and
``detector_confidence_note`` renders the standing the evidence lines print
(#3231).
"""

from __future__ import annotations

import re
from typing import Any, Optional, Tuple

MOVE_AUTHOR_SPEAKER = "speaker"
MOVE_AUTHOR_REPORTED = "reported"
MOVE_AUTHOR_CHARACTER = "character"
MOVE_AUTHOR_AUDIENCE = "audience"
#: #3741 — the text's OWN APPARATUS states the move: an editor's or
#: translator's bracketed note, the voice the document frame names
#: (``editorial_annotation``, #3742). Added because the closed vocabulary
#: could not carry what #3742's instruction already asked the model to say
#: (« judge it as a note, and name it as one »): silence read as ``speaker``,
#: and the note became the speaker's own move — measured on the panel.
MOVE_AUTHOR_EDITORIAL = "editorial"
#: The closed vocabulary, exported — the writers that gate a stored
#: ``move_author`` (``add_argument``, ``add_fallacy``, the plugins) read THIS
#: tuple, never a literal copy: #3390 extends it (``character``, ``audience``)
#: and seven copies of the two-value tuple would have drifted into seven
#: gates, five of them still dropping the new values (#1019's family).
#: #3741 extends it once more (``editorial``) — the same designed path.
MOVE_AUTHORS = (
    MOVE_AUTHOR_SPEAKER,
    MOVE_AUTHOR_REPORTED,
    MOVE_AUTHOR_CHARACTER,
    MOVE_AUTHOR_AUDIENCE,
    MOVE_AUTHOR_EDITORIAL,
)


#: #3429 — the ONE French definition of each value, in the place the vocabulary
#: lives. Both tool descriptions (``phase_scoped_state`` and
#: ``state_manager_plugin``) build their sentence from this table, and the
#: state's own docstring names it, so a producer cannot read one meaning while
#: the goldens read another.
#:
#: The panel measured what a one-sided definition costs: it said only « le
#: texte rapporte ou dénonce le geste d'un tiers », so a view the speaker
#: ASCRIBES to a group in order to attack it was labelled ``reported``, left
#: the speaker's own faults, and the render attributed it to « the quoted
#: voices » — voices the document never carries. #3180's fix (an opponent's
#: quoted move is not charged to the speaker) still holds: this narrows what
#: ``reported`` covers, it does not merge the two values.
MOVE_AUTHOR_DEFINITIONS_FR = {
    MOVE_AUTHOR_SPEAKER: (
        "le locuteur du texte COMMET le geste — y compris quand il attribue "
        "lui-même une vue à un adversaire, à un groupe ou à « ils » pour la "
        "mieux attaquer, de front, par ironie ou par caricature : "
        "l'attribution est son geste, pas une parole rapportée"
    ),
    MOVE_AUTHOR_REPORTED: (
        "le texte CITE ou RELAIE des paroles ou des positions réellement "
        "tenues par un tiers — une citation, un discours rapporté, une "
        "position que le texte nomme comme celle d'un autre ; une vue que le "
        "locuteur prête à un adversaire pour la combattre n'est PAS rapportée"
    ),
    MOVE_AUTHOR_CHARACTER: (
        "un personnage de fiction commet le geste — pas une assertion de "
        "l'auteur du texte"
    ),
    MOVE_AUTHOR_AUDIENCE: ("une interjection du public, pas le fait du locuteur"),
    MOVE_AUTHOR_EDITORIAL: (
        "une note de l'appareil du texte — de l'éditeur ou du traducteur — "
        "énonce le geste : aucun participant du débat ne le tient, et le "
        "texte le donne comme une glose sur lui-même"
    ),
}


def move_author_value_definitions_fr() -> str:
    """The values' sentences of the clause, for an ask whose door holds no label.

    #3754 — the fact extractor produces a UNIT's author
    (``argument_provenance``), and the unit's door (``add_argument``) holds no
    ``move_author_label``: the clause's label rule is not its text. The
    extractor reads THIS — the same sentences, from the same table, and
    nothing else.
    """
    # The loop variable is named ``definition``, not ``text``: these are the
    # constant sentences of MOVE_AUTHOR_DEFINITIONS_FR, and the #2908 census
    # guard is right to treat a bare ``text`` interpolation as document text
    # unless it can see otherwise. A misleading name is the defect — the guard
    # gets the name, not a triage row.
    parts = [
        f"'{value}' si {definition}"
        for value, definition in MOVE_AUTHOR_DEFINITIONS_FR.items()
    ]
    return "move_author dit À QUI est le geste : " + " ; ".join(parts) + "."


def move_author_label_rule_fr() -> str:
    """The label's sentences of the clause, for a description of the label alone.

    #3754 — a ``Field`` description of ``move_author_label`` reads THIS: the
    whole clause would go on to define the other field inside it.
    """
    return (
        "move_author_label nomme le tiers quand il est nommé — sans label, "
        "aucun tiers ne doit être nommé. Omettre les deux si le texte ne "
        "permet pas de le dire."
    )


def move_author_definitions_fr() -> str:
    """The ONE clause that defines the field, for every surface that asks.

    #3747 — #3429 built the sentence for the two Kernel tool descriptions
    whose omission the panel had measured (``move_author_guidance_fr``), and
    every other asker kept a hand-written copy. The per-unit fallacy walk —
    the producer that writes most of the records — kept the very wording
    #3429 retired (« the text reports or denounces another party's move »),
    and its one-shot offered « "opponent" » as the label example, the
    ascription-to-attack #3429 assigns to the speaker. The recorded states
    measured the cost: fallacy records stored ``reported`` over a unit the
    extractor stated ``speaker``. The walk's four asks now read THIS clause,
    so a producer has one text to read, and a census guard forbids the copy
    from coming back.

    #3754 — the clause is the two sentence-sets joined by one space: the
    values' (:func:`move_author_value_definitions_fr`) and the label's
    (:func:`move_author_label_rule_fr`). An ask, or a description, that
    carries only one of the two fields reads its own set from here too.
    """
    return move_author_value_definitions_fr() + " " + move_author_label_rule_fr()


def move_author_guidance_fr() -> str:
    """The ``move_author`` sentence of both tool descriptions, from one table.

    #3429 — the two Kernel functions described the field in two hand-written
    sentences, and neither discriminated an ascription-to-attack from reported
    speech. Building the sentence here means the definition cannot drift from
    ``MOVE_AUTHOR_DEFINITIONS_FR``, and a producer reading either tool reads
    the same rule. #3747 — the body IS ``move_author_definitions_fr()`` behind
    its opening words, so the tools and the walk cannot read two sentences.
    """
    return "Ajoute un sophisme identifié à l'état. " + move_author_definitions_fr()


def move_author_values() -> str:
    """The closed vocabulary as the pipe-joined menu a call shape spells.

    #3747 — before this, four call shapes spelled ``'speaker|reported'`` by
    hand, so a caller reading them was told the vocabulary has two values
    after #3390 made it four. Derived from ``MOVE_AUTHORS``, the tuple every
    writer gates on, never from a literal.
    """
    return "|".join(MOVE_AUTHORS)


def _field(entry: Any, name: str) -> Any:
    """Read ``name`` off a mapping record or an attribute-carrying object."""
    if isinstance(entry, dict):
        return entry.get(name)
    return getattr(entry, name, None)


def move_author_of(entry: Any) -> str:
    """The stated author, or ``speaker`` when the record is silent/invalid."""
    value = _field(entry, "move_author")
    if isinstance(value, str):
        value = value.strip()
        if value in MOVE_AUTHORS:
            return value
    return MOVE_AUTHOR_SPEAKER


def is_speaker_move(entry: Any) -> bool:
    """True when the move belongs to the analysed text's own speaker.

    The shared predicate every attribution count site reads. An absent or
    unknown ``move_author`` reads as the speaker (legacy attribution), never
    as a third party.
    """
    return move_author_of(entry) == MOVE_AUTHOR_SPEAKER


def is_reported_move(entry: Any) -> bool:
    """True when the record's stated author is ``reported``.

    The predicate reads the field and nothing else: what ``reported`` covers
    is ``MOVE_AUTHOR_DEFINITIONS_FR``'s to say (#3754), not this docstring's.
    """
    return move_author_of(entry) == MOVE_AUTHOR_REPORTED


def move_author_on_editorial_frame(author: Any, label: Any) -> Tuple[str, str]:
    """#3741 — the author pair a detection carries on an EDITORIAL frame.

    The document frame (#3742) says the unit sits inside a bracketed note of
    the document, in the editor's or translator's voice, and its instruction
    says no speaker tag of the debate governs it. On that frame ``speaker``
    is never a storable answer: the note is not a participant's utterance, so
    a record filed as the speaker's move charges a participant for the
    apparatus's sentence — measured on the panel's kept states (c23a, doc_D:
    two records, ``move_author='speaker'``, quotes verbatim inside a
    354-character note).

    * A STATED ``reported``, ``character`` or ``audience`` travels unchanged,
      label included: a party's words QUOTED inside the note are that
      party's (the measured states file the note's quoted slogans as
      ``character`` / ``reported`` with the party's label, and that reading
      is right — the note reports them, the party holds them).
    * ``speaker`` is coerced to ``editorial``, label dropped: a label names a
      third party and none was stated.
    * SILENCE is the note's: ``("", "")`` reads as the speaker's on an
      ordinary frame because the analysed text's own voice IS the speaker's;
      inside a note the text's own voice is the note's. Keeping the
      historical default here is the defect, not the rule.

    Never a veto on the detection: the confirmation stands (the frame's
    instruction is a question, #3742's witness); only the AUTHOR is read from
    the frame the detection was confirmed on.
    """
    stated = author.strip() if isinstance(author, str) else ""
    if stated in MOVE_AUTHORS and stated != MOVE_AUTHOR_SPEAKER:
        return stated, str(label or "")
    return MOVE_AUTHOR_EDITORIAL, ""


def move_author_label_of(entry: Any) -> str:
    """The opaque third-party label, empty when none was stated."""
    value = _field(entry, "move_author_label")
    if isinstance(value, str):
        return value.strip()
    return ""


#: #3513 — the qualifier a verdict line carries when the unit it names is a
#: position another party actually holds and the text relays (#3429). One
#: constant beside the vocabulary it renders, so the Dung, ABA and SETAF
#: surfaces print the same words.
REPORTED_POSITION_QUALIFIER = "(position rapportée)"


def reported_position_qualifier(state: Any, unit: str) -> str:
    """#3513 — the verdict-line qualifier for ``unit``, or nothing.

    Reads ``argument_provenance[unit]["move_author"]`` **raw**, never through
    :func:`move_author_of`: that predicate's ``speaker`` default is the
    fallacy reader's historical attribution, and a unit's provenance carries
    no such history — an absent field means "not stated" and must render as
    no qualifier at all (#1019). Only ``reported`` changes the line. Every
    verdict surface that names a unit (Dung rejections, ABA contraries,
    SETAF targets) reads THIS function, so a defeat of a reported position
    reads the same whichever frame computed it.
    """
    provenance = getattr(state, "argument_provenance", None)
    if not isinstance(provenance, dict):
        return ""
    entry = provenance.get(unit)
    if not isinstance(entry, dict):
        return ""
    value = entry.get("move_author")
    if isinstance(value, str) and value.strip() == MOVE_AUTHOR_REPORTED:
        return f" {REPORTED_POSITION_QUALIFIER}"
    return ""


def move_author_note(entry: Any) -> str:
    """The ONE French clause a briefing prints for a non-speaker move (#3390).

    A fallacy or unit whose author is not the speaker carries this sentence
    on its briefing line, so no writer can read it as the speaker's own move:
    the Act II / synthesis contradiction of the v1 panel's cycle 0 (one act
    attributed a passage to third parties, the synthesis listed the same
    passage among the speaker's structural vulnerabilities) was two readers
    with no shared wording. The speaker case prints nothing — it is the
    historical default every line already carries, and a note on every line
    would bury the ones that matter. An absent or invalid record prints
    nothing either: not stated is not speaker-stated (#1019).
    """
    author = move_author_of(entry)
    if author == MOVE_AUTHOR_REPORTED:
        note = "RAPPORTÉ : le locuteur rapporte ce geste, il ne le commet pas"
        label = move_author_label_of(entry)
        return f"{note} (tiers : {label})" if label else note
    if author == MOVE_AUTHOR_CHARACTER:
        return (
            "PERSONNAGE : geste commis par un personnage de la fiction — "
            "pas une assertion de l'auteur"
        )
    if author == MOVE_AUTHOR_AUDIENCE:
        return "PUBLIC : interjection du public, pas le fait du locuteur"
    if author == MOVE_AUTHOR_EDITORIAL:
        return (
            "NOTE : geste de l'appareil du texte (note de l'éditeur ou du "
            "traducteur) — aucun participant du débat ne le commet"
        )
    return ""


# --- #3391 — the register test (proportionality of an emotional appeal) ------

#: The two outcomes of the test the emotion / loyalty / flag family carries.
#: The taxonomy's own conditions for these nodes ARE the test: is the emotion,
#: and the call it drives, proportionate to what the text itself states — its
#: facts and its stakes? ``proportionate`` = legitimate in its register (the
#: move is NOT a fallacy; the verdict is recorded, not dropped);
#: ``disproportionate`` = the appeal drives past what the text states, and the
#: flag stands (anti-pendulum: the same map for every side).
REGISTER_TEST_PROPORTIONATE = "proportionate"
REGISTER_TEST_DISPROPORTIONATE = "disproportionate"
REGISTER_TESTS = (REGISTER_TEST_PROPORTIONATE, REGISTER_TEST_DISPROPORTIONATE)

#: #3391 — the marker vocabulary of the register family, matched on a
#: detection's NAME (the taxonomy splits the register across ``Influence`` and
#: ``Insuffisance``, so the CSV ``Famille`` cannot carry the predicate: the
#: twenty-seven nodes measured on the shipped taxonomy — appeals to emotion,
#: loyalty, the flag, pride, pity, fear, terror, moral panic, pathos and the
#: emotional-reasoning biases). Word boundaries on both sides, ``_`` and ``-``
#: in the word class: "peur" must not fire inside another word, and the
#: apostrophe forms (``l'émotion`` / ``l’émotion``) are reached because the
#: marker is the noun itself (#3390/R1141's boundary lesson).
_REGISTER_FAMILY_MARKERS = (
    "émotion",
    "émotionnel",
    "affectif",
    "pathétique",
    "pathos",
    "loyauté",
    "drapeau",
    "fierté",
    "pitié",
    "peur",
    "terreur",
    "crainte",
    "panique",
    "emotion",
    "emotional",
    "affective",
    "pathetic",
    "loyalty",
    "flag",
    "pride",
    "pity",
    "fear",
    "terror",
)

_REGISTER_FAMILY_PATTERNS = tuple(
    re.compile(r"(?<![\w-])" + re.escape(marker) + r"(?![\w-])")
    for marker in _REGISTER_FAMILY_MARKERS
)

#: #3416 — the two families whose confirmation presupposes that the document
#: says nothing more about the claim: circular reasoning (the premise is said
#: to presuppose the conclusion) and hasty generalisation (the scope is said
#: to exceed what the text states). The names are the shipped taxonomy's own
#: ``text_fr``, and the closed set is the predicate — a node outside it is
#: never asked the question, so the guard cannot spread to the whole tree
#: (anti-pendulum).
_DOCUMENT_GUARDED_NAMES = frozenset(
    {
        "argument circulaire",
        "définition circulaire",
        "référencement circulaire",
        "généralisation hâtive",
        "généralisation abusive",
        "généralisation excessive",
        "conclusion hâtive",
    }
)


def is_document_guarded_family(name: Any) -> bool:
    """#3416 — True when a node's name is one of the two guarded families.

    The family is the NAME, never the CSV ``Famille``: the taxonomy spreads
    circularity across several branches (definition, reference, argument) and
    the hasty-generalisation vocabulary across ``Insuffisance`` and
    ``Causalité``, so matching a family would sweep in nodes that make no
    claim about what the document leaves unsaid.
    """
    value = str(name or "").strip().lower()
    return value in _DOCUMENT_GUARDED_NAMES


def normalize_document_statement(value: Any) -> str:
    """The citation a guarded confirmation carries, ``""`` when absent.

    Only a non-empty string is a citation: a model that omits the field, or
    passes a placeholder, has cited nothing, and an invented citation would
    be worse than none (the #3029 rule applied to this field)."""
    if isinstance(value, str):
        return value.strip()
    return ""


def is_register_family_detection(name: str) -> bool:
    """#3391 — True when a detection's name belongs to the register family.

    The predicate reads the NAME, never the CSV ``Famille``: the register is
    split across ``Influence`` (appeal to emotion, pride, pity, fear) and
    ``Insuffisance`` (loyalty, the flag, pathetic fallacy), and matching the
    whole ``Influence`` family would sweep in four hundred nodes that carry no
    such test.
    """
    value = str(name or "").lower()
    if not value:
        return False
    return any(pattern.search(value) for pattern in _REGISTER_FAMILY_PATTERNS)


def normalize_register_test(value: Any) -> str:
    """The closed-vocabulary verdict from a raw value, ``""`` when unknown.

    The tool receives the value from the model (free text until this gate);
    the state door receives it from a writer. Both normalize HERE, so a
    stray ``"Disproportionate"`` reaches the record the same way and a
    non-vocabulary string is absence, never a measurement (#3029).
    """
    if isinstance(value, str):
        candidate = value.strip().lower()
        if candidate in REGISTER_TESTS:
            return candidate
    return ""


def register_test_of(entry: Any) -> str:
    """The register test the detector recorded, or ``""`` when unstated.

    Only the closed vocabulary travels: anything else is not a measurement
    (#3029's rule, applied to this field).
    """
    return normalize_register_test(_field(entry, "register_test"))


def register_test_note(entry: Any) -> str:
    """The ONE French clause a briefing prints for a register-family detection.

    Three states, each printed as what it is (#1019/#3029):

    * ``disproportionate`` — the flag stands, and the line carries the reason
      it stands: the appeal was tested against what the text itself states.
    * in the family, no test recorded — the line says the test is ABSENT, so
      no writer reads a bare flag as a strategy anchor (#3391 ask 3).
    * not in the family, or not a detection name at all — nothing is printed;
      the test is not owed there.
    """
    test = register_test_of(entry)
    name = str(_field(entry, "type") or _field(entry, "fallacy_type") or "")
    if test == REGISTER_TEST_DISPROPORTIONATE:
        return (
            "REGISTRE : l'appel dépasse ce que le texte énonce (faits et "
            "enjeux) — test de proportionnalité enregistré"
        )
    if test == REGISTER_TEST_PROPORTIONATE:
        # Defensive: a proportionate verdict is not a fallacy, and the descent
        # never confirms one. If a record ever carries it, the line says what
        # it measured rather than hiding it.
        return (
            "REGISTRE : appel proportionné à ce que le texte énonce — "
            "cas légitime, enregistré"
        )
    if is_register_family_detection(name):
        return "REGISTRE : test de proportionnalité non enregistré"
    return ""


# --- #3784 — the proposition test (does the passage state a proposition?) ----

#: The two answers of the abstention contract the per-argument one-shot
#: offers (#3584). ``present`` = the passage carries a claim or a reasoning,
#: so the free label is read as a detection. ``none`` = the passage holds no
#: proposition at all: a VERDICT, recorded as its own outcome, never filed as
#: a detection. The field is read BEFORE the free label, as #3391 and #3416
#: read theirs: a reply that states there is nothing to judge no longer files
#: a detection whose label is a paraphrase of abstention (measured: five such
#: records in c21, three of which moved their target to « hors taxonomie »).
PROPOSITION_TEST_PRESENT = "present"
PROPOSITION_TEST_NONE = "none"
PROPOSITION_TESTS = (PROPOSITION_TEST_PRESENT, PROPOSITION_TEST_NONE)


def normalize_proposition_test(value: Any) -> str:
    """The closed-vocabulary answer from a raw value, ``""`` when unstated.

    Only the two words travel; anything else (a paraphrase, a number, an
    object) is absence, so the reading falls back to the free label exactly
    as before this field existed (#3029's rule, applied here). No list of
    further wordings: a lexical list of a free answer is the shape #1019
    keeps refusing (#3784's State).
    """
    if isinstance(value, str):
        candidate = value.strip().lower()
        if candidate in PROPOSITION_TESTS:
            return candidate
    return ""


def proposition_test_of(entry: Any) -> str:
    """The proposition test a reply stated, or ``""`` when it stated none."""
    return normalize_proposition_test(_field(entry, "proposition_test"))


# --- #3394 — the taxonomy's own definition for a printed label ---------------

# The taxonomy speaks to whoever commits the fallacy: its definitions are
# overwhelmingly second person (« Vous … »). The census that grounded the
# R1142 fix measured 1 403 of 1 408 cells matching this test.
_SECOND_PERSON_DEFINITION = re.compile(r"\b(vous|votre|vos)\b", re.IGNORECASE)


def taxonomy_definition_note(entry: Any) -> str:
    """The ONE French clause that carries a label's definition (#3394).

    Cycle 0 printed taxonomy labels bare — « sophisme métonymique » reached
    the reader with nothing to read it against, and the machinery words the
    labels ride on (« test modal », « cardinalité minimale ») did the rest.
    The note resolves the detection's node in the vendored taxonomy (stored
    dotted path first, exact name second) and carries that node's one-line
    ``desc_fr`` on the briefing line, so no writer has to know what the label
    means for the reader to learn it.

    #3394 R1143 — when the definition addresses the arguer (the same
    ``\\b(vous|votre|vos)\\b`` test as the census), the note SAYS so: a
    writer whose reader is not the speaker was carrying « vous » into the
    report's prose with nothing telling it who « vous » is. The register is
    stated here, by the ONE producer — upstream definitions are not
    rewritten (an impersonal definition stays impersonal and prints the
    bare form).

    The note is a definition, not a verdict: it prints in lowercase, it never
    restates the detection, and an unresolvable label prints NOTHING — a
    definition borrowed from a sibling node would be invention, not lookup
    (anti-#1019, :func:`taxonomy_definition`'s contract).
    """
    from argumentation_analysis.utils.taxonomy_loader import taxonomy_definition

    ftype = str(_field(entry, "type") or _field(entry, "fallacy_type") or "")
    path = _field(entry, "taxonomy_path")
    definition = taxonomy_definition(ftype, str(path) if path else None)
    if not definition:
        return ""
    if _SECOND_PERSON_DEFINITION.search(definition):
        return (
            "définition (la taxonomie s'adresse à qui commet le sophisme) : "
            f"{definition}"
        )
    return f"définition : {definition}"


# --- #3231 — how firmly the detector itself holds the detection --------------


def confidence_of(entry: Any) -> Optional[float]:
    """The detector's own confidence, or ``None`` when unmeasured (#3029).

    A measurement is a number the producer wrote; a bool is a flag, not a
    measure, and a string ("high") carries no number to print. Anything but
    a real number reads as UNMEASURED — never as a default value the
    producer never stated.
    """
    value = _field(entry, "confidence")
    if isinstance(value, bool) or not isinstance(value, (int, float)):
        return None
    return float(value)


def _confidence_fr(value: float) -> str:
    """A measured confidence in French prose: comma, no padding zero."""
    text = f"{value:.2f}".rstrip("0").rstrip(".")
    return (text or "0").replace(".", ",")


def detector_confidence_note(confidence: Optional[float]) -> str:
    """The standing every fallacy line prints next to its verdict (#3231).

    « confiance du détecteur : 0,4 — lecture provisoire » — the decimal
    keeps its place (evidence is where the figure belongs, #3231) and the
    ladder word stands BESIDE it (#3369): one scale printed once, so the
    writer copies the word instead of tracing its own bands. Or « non
    mesurée » when the producer stated no number — unmeasured is PRINTED as
    unmeasured, never filled in with a default (#3029's contract, on the
    surfaces the acts read), and carries no word: a scale needs a number.
    """
    if confidence is None:
        return "confiance du détecteur : non mesurée"
    note = f"confiance du détecteur : {_confidence_fr(confidence)}"
    word = detection_standing_word(confidence)
    return f"{note} — {word}" if word else note


#: #3369 — the scale under the ladder words. #3248 wrote the WORDS
#: (« provisoire, moyenne, ferme ») and the ban on the figure, but never
#: the line between the words: each act re-derived its own bands, and the
#: R1136a render read the same 0.70-0.72 detections « fermes » in Act II
#: and « confiance moyenne » in Act III. The boundaries are calibrated on
#: the measured confidences (the PR census): « ferme » from 0.70 — the top
#: band of what the detector actually emits (18 % of the stored values, all
#: of the R1136a highs); « moyenne » from 0.50 — the measured median of the
#: stored distribution; below 0.50 the reading is not yet posed, it is
#: « provisoire ».
_STANDING_FERME_MIN = 0.70
_STANDING_MOYENNE_MIN = 0.50


def detection_standing_word(confidence: Optional[float]) -> str:
    """The ONE ladder word for a detector confidence (#3369).

    « lecture ferme » from 0.70, « lecture moyenne » from 0.50 to below
    0.70, « lecture provisoire » below 0.50 — the same number gives the
    same word on every surface that prints it. An UNMEASURED confidence
    has no word (empty string): the evidence line says « non mesurée » and
    nothing is filled in (#3029). The justification's written reserve can
    only LOWER the word, never raise it (#3231) — that reserve stays the
    writer's judgement; this function is only the scale.
    """
    if confidence is None:
        return ""
    if confidence >= _STANDING_FERME_MIN:
        return "lecture ferme"
    if confidence >= _STANDING_MOYENNE_MIN:
        return "lecture moyenne"
    return "lecture provisoire"


# #3248 — the ONE reader-facing ladder for a detection's standing, and the
# ban on the figure above. The fallacy evidence lines print the detector's
# own number (``detector_confidence_note``); the R1113a writer copied that
# figure into the narrative (« avec une confiance de détection de 0,6 à
# 0,7 ») while the same render said the standing in words three pages
# earlier — both vocabularies live in one render and the reader cannot
# weigh a « 0,6 ». One constant, grafted into BOTH acts' consignes (the
# #3237 gesture); the check-side class lives in reader_vocabulary_check.
# #3369 — the rule now also points at the printed word: the evidence line
# carries the ladder word beside the measure, the writer takes THAT word
# and does not trace its own scale; a written reserve lowers it only.
DETECTION_STANDING_RULE = (
    "Le standing d'une détection se dit en mots — lecture provisoire, "
    "moyenne ou ferme — jamais en chiffre : la confiance chiffrée du "
    "détecteur ne paraît jamais dans le récit. La ligne de preuve imprime "
    "le mot du standing à côté de sa mesure : reprends CE mot, ne trace pas "
    "ta propre échelle. Une réserve écrite dans la justification peut "
    "abaisser le mot d'un cran, jamais l'élever."
)
