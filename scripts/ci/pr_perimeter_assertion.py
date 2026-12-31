#!/usr/bin/env python3
"""La couche de DECISION de la confrontation d'assertion de perimetre (#26364, tranche T7).

`scripts/check_pr_perimeter.py` parle au reseau (les lectures `gh`) et au
journal (stdout, stderr). Sa fonction `check_assertion` -- la confrontation
d'une revendication de perimetre avec la liste effective des fichiers -- y
melangeait ce qui se LIT (les masques, les predicats de negation, d'autre
PR, de variante de langue, d'incidentiel) et ce qui se DECIDE (le compte
revendique, la somme additive, la voie en mots, la frontiere d'exclusivite,
la forme des messages). Ce module ne parle a PERSONNE : il calcule des
DECISIONS a partir de donnees recues en parametre et rend la liste des
problemes -- la meme liste, au meme octet, qu'avant l'extraction.

Deux couches, une seule fleche
------------------------------
Le LEXIQUE -- le vocabulaire ferme du compte et les predicats qui lisent la
PROSE SEULE (citation, plage de noms, annotation hors scope, qualificatif
incidentiel, compte nie, compte d'une autre PR, provenance relayee, prose
descriptive) -- vit dans le module jumeau
`scripts/ci/pr_perimeter_assertion_lexique.py`. Ce qui regarde la LISTE
EFFECTIVE des fichiers -- le filtre de variante de langue, la voie en mots,
la somme additive -- reste ici, avec la decision : c'est la frontiere entre
ce que le corps DECRIT et ce que le diff TOUCHE.

Ce qui est decide ici
---------------------
* le COMPTE revendique : le premier compte non nul qui survit aux memes
  filtres que la somme additive (citation, plage, annotation hors scope,
  negation, autre PR, variante de langue), et le repli « touche N (...) »
  (#13946) ;
* la SOMME additive d'une enumeration (#12103) et son repli sur le BLOC
  (#13791) ;
* la VOIE EN MOTS (« trois fichiers ») et ses six filtres (#13610, #13791,
  #16085, #16162) ;
* la FRONTIERE d'EXCLUSIVITE : un workflow touche doit etre NOMMÉ ;
* la FORME des messages : les deux confrontations de compte et le garde-fou
  « formulation non verifiable » ;
* la NOTE D'ATTESTATION : quand le seul ecart entre le compte revendique et la
  liste effective est une ATTESTATION DE PARITE, le message nomme ce fichier
  et propose la phrase a ecrire (l'ecart est REFUSE quand meme -- la note
  explique, elle n'assouplit pas).

Un organe propose, il ne fait pas autorite : ce module ne rend AUCUN code
de sortie et AUCUN verdict de PR. `check_pr_perimeter.check_assertion` reste
le seul a dire ce que l'organe en fait, et le seul a parler au reseau et au
journal.
"""
from __future__ import annotations

import re

# Le LEXIQUE du compte revendique : le module jumeau
# `scripts/ci/pr_perimeter_assertion_lexique.py`, charge comme ce module
# (top-level, `scripts/ci` sur sys.path -- meme convention que
# `check_pr_perimeter.py` et son shim). Les predicats de lecture y vivent ;
# ici on ne fait que les composer. Les noms re-existes sont ceux que
# l'organe relit depuis ce module : une seule definition, deux
# consommateurs -- jamais deux copies qui divergeraient.
from pr_perimeter_assertion_lexique import (  # noqa: F401
    COMPARISON_PREFIX,
    COUNT_CLAIM,
    WORD_FORM_TRIGGERS,
    _NUMBER,
    _count_value,
    _count_has_incidental_qualifier,
    _count_in_citation,
    _count_is_exempt,
    _count_is_negated,
    _count_is_other_pr,
    _count_is_out_of_scope_annotation,
    _count_is_provenance_sha,
    _count_is_range_enum,
    _count_is_separated_measurement,
    _EDIT_VERB,
    _has_strong_scope,
    _INDEF_ARTICLE,
    _NAMED_FILE_BODY,
)


# --- le vocabulaire du perimetre ---------------------------------------------


WORKFLOW_PREFIX = ".github/workflows/"


# --- la surface scannee : le masque des fences ------------------------------


def _fence_mask(text: str) -> str:
    """Blank every line inside a ``` or ~~~ fence (spaces, length preserved).

    Same exemption motif as _fence_line_indices (#11670/#11675, extraction
    level): a fence is a transcription, never the author's own claim. This
    mask covers the --assert path, where a reviewer confronts a WHOLE body
    against the file list: a fenced L898 proof containing "0 fichiers en
    commun" must not be misread as the author claiming a 0-file perimeter.
    When the fence PRECEDES the prose claim, search() stops at the fenced
    zero and the coincidence that let the #11675 founder body pass
    disappears (#11695).
    """
    masked_lines: list[str] = []
    in_fence = False
    for raw in text.splitlines(keepends=True):
        stripped = raw.strip()
        newline = "\n" if raw.endswith("\n") else ""
        if in_fence:
            masked_lines.append(" " * (len(raw) - len(newline)) + newline)
            if stripped.startswith("```") or stripped.startswith("~~~"):
                in_fence = False
        elif stripped.startswith("```") or stripped.startswith("~~~"):
            masked_lines.append(" " * (len(raw) - len(newline)) + newline)
            in_fence = True
        else:
            masked_lines.append(raw)
    return "".join(masked_lines)


# --- le bootstrap : le body du garde lui-meme -------------------------------


# #12201 bootstrap : le body d'une PR qui modifie le garde lui-meme est un
# corpus diagnostique -- il cite obligatoirement des comptes d'exemple, des
# controles FN et les perimetres des PRs fondatrices. La confrontation
# d'egalite y est ECARTEE (pas assouplie) : l'exclusivite et les masques
# restent actifs, seul le test d'egalite compte/fichiers est saute.
GUARD_SELF_PATHS = frozenset({"scripts/check_pr_perimeter.py"})


# --- le filtre de variante de langue ----------------------------------------


_LANGUAGE_VARIANT_CUE = re.compile(
    r"\b(?:fr|en|français|francaise|francais|anglais|anglaise|french|english)\b",
    re.IGNORECASE,
)
_BOTH_FILE_VARIANTS = re.compile(
    r"\b(?:dans\s+les\s+(?:deux|2)|in\s+both)\s+fichiers?\b",
    re.IGNORECASE,
)


def _files_contain_fr_en_pair(files: list[dict]) -> bool:
    """True when the changed-file list contains a canonical/`_en` pair."""
    paths = {str(item.get("path", "")) for item in files}
    for path in paths:
        stem, dot, suffix = path.rpartition(".")
        if dot and stem.endswith("_en") and f"{stem[:-3]}.{suffix}" in paths:
            return True
    return False


def _count_is_language_variant_reference(
    line: str, m: re.Match, files: list[dict] | None = None
) -> bool:
    """#25091: skip a count that describes FR/EN variants of one file.

    The language cue must be local to the count and tied either to an explicit
    variant/twin term or to a phrase such as « anglais dans les deux fichiers ».
    This keeps an unrelated FR/EN mention elsewhere from laundering a real
    perimeter assertion.
    """
    start = max(line.rfind("\n", 0, m.start()), line.rfind(";", 0, m.start()),
                line.rfind("!", 0, m.start()), line.rfind("?", 0, m.start())) + 1
    ends = [pos for token in ("\n", ";", "!", "?")
            if (pos := line.find(token, m.end())) >= 0]
    end = min(ends, default=len(line))
    context_start = max(start, m.start() - 120)
    context_end = min(end, m.end() + 120)
    context = line[context_start:context_end]
    if files is not None and not _files_contain_fr_en_pair(files):
        return False
    if _has_strong_scope(context.lower()):
        return False
    if not _LANGUAGE_VARIANT_CUE.search(context):
        return False
    return bool(
        re.search(r"\b(?:jumeaux?|twins?|variantes?|variants?)\b", context, re.I)
        or _BOTH_FILE_VARIANTS.search(context)
    )


# --- les attestations de parite ---------------------------------------------

# Une ATTESTATION DE PARITE (`scripts/notebook_tools/twin_pairs.d/<paire>/NNNN-*.yaml`)
# atteste l'empreinte d'un jumeau a un instant donne ; elle est commitee AVEC
# le carnet, donc elle fait partie du perimetre de la PR qui la porte. Le
# message de confrontation nomme desormais ce fichier et propose la phrase a
# ecrire : quatre PR de po-2028:CoursIA-2 (#35409, #35413, #35397, #35511) ont
# ete refusees parce que leur corps comptait les carnets mais pas
# l'attestation -- sans que le message dise de quoi il s'agissait.
#
# La note est une EXPLICATION, jamais un assouplissement : une PR qui ne
# compte pas son attestation reste REFUSEE, au meme code de sortie.
_PARITY_ATTESTATION_RE = re.compile(
    r"^scripts/notebook_tools/twin_pairs\.d/[^/]+/\d{4}-[^/]*\.yaml$"
)


def _is_parity_attestation(path: str) -> bool:
    """True iff `path` is a parity attestation of the twin registry."""
    return bool(_PARITY_ATTESTATION_RE.match(path))


def _attestation_note(files: list[dict], claimed: int) -> str:
    """La note d'explication quand le seul ecart est une attestation de parite.

    Rend une chaine VIDE si l'ecart ne se resumes pas aux attestations (le
    message generique reste alors seul). La note propose la phrase a ecrire ;
    cette phrase est elle-meme confrontable (elle compte les attestations, elle
    passe donc le garde).
    """
    attestations = [f["path"] for f in files if _is_parity_attestation(f["path"])]
    if not attestations:
        return ""
    if claimed != len(files) - len(attestations):
        return ""
    n = len(attestations)
    chemins = ", ".join(attestations)
    return (
        "\n     -> le(s) fichier(s) non compte(s) sont des ATTESTATIONS DE PARITE "
        f"({chemins}) : elles font partie du perimetre de la PR, comptez-les."
        "\n     -> phrase a ecrire : « Perimetre : "
        f"{len(files)} fichier(s) - dont {n} attestation(s) de parite : {chemins} »"
    )


# --- l'exclusivite ----------------------------------------------------------


# "only" as an exclusivity marker must be a STANDALONE word. Technical
# compounds -- "read-only", "append-only", "metadata-only" -- carry "only"
# as a compound modifier (lecture seule), not a perimeter quantifier, and a
# plain substring match trips criterion #11268-2 on prose about permissions.
# Measured on #11654: the Hermes line "Sinon LGTM sur le périmètre — aucun
# secret, permissions read-only inchangées." was flagged as an exclusivity
# assertion because "only" sat inside "read-only" while "périmètre" supplied
# the strong scope word. The French markers need no such guard: no hyphenated
# compound carries "seulement"/"uniquement".
_ONLY_STANDALONE = re.compile(r"(?<![-\w])only\b", re.IGNORECASE)
_SUBSTRING_MARKERS = ("uniquement", "seulement", "aucune autre",
                      "nothing else", "no other")


# A marker under NEGATION asserts the opposite of exclusivity. "pas seulement
# les requis" / "not only the required ones" claims UNIVERSALITY -- it widens
# the set, it does not restrict it. A plain substring match reads the marker
# and fires criterion #11268-2 on prose that says the reverse. Measured on
# #12547: the body line "Le gate attend tous les checks non-advisory, pas
# seulement les requis" -- an explicit universality claim about CI semantics,
# nothing to do with the PR perimeter -- was flagged as an exclusivity
# assertion and turned the required PR gate red. Same failure shape as the
# "read-only" compound (#11654) above: the marker is present, its force is
# not. Negators are matched as whole words immediately before the marker
# (optionally through "pas" in "non pas uniquement").
_NEGATORS = ("pas", "non", "ni", "not", "never", "jamais")
_NEG_PREFIX = re.compile(
    r"(?:" + "|".join(_NEGATORS) + r")(?:\s+(?:pas|plus))?\s+$",
    re.IGNORECASE,
)


def _marker_is_negated(low: str, start: int) -> bool:
    """True when the marker at `start` is preceded by a negator word."""
    return bool(_NEG_PREFIX.search(low[:start]))


def _has_exclusivity(low: str) -> bool:
    """Exclusivity check shared by extraction and assertion checking.

    `low` is the lowercased line. French/phrase markers are substring-matched;
    "only" requires word boundaries AND no hyphen/word char before it. A
    marker carrying a negator ("pas seulement", "not only") is skipped: it
    asserts universality, which is the opposite of a perimeter restriction.
    """
    for m in _SUBSTRING_MARKERS:
        pos = low.find(m)
        while pos != -1:
            if not _marker_is_negated(low, pos):
                return True
            pos = low.find(m, pos + 1)
    for hit in _ONLY_STANDALONE.finditer(low):
        if not _marker_is_negated(low, hit.start()):
            return True
    return False


# --- les formes en mots -----------------------------------------------------


def _word_form_is_language_variant_reference(
    line: str, files: list[dict] | None = None
) -> bool:
    """Word-form counterpart of the #25091 per-occurrence digit filter."""
    low = line.lower()
    return any(
        (m := trig.search(low)) is not None
        and _count_is_language_variant_reference(line, m, files)
        for _word, _n, trig in WORD_FORM_TRIGGERS
    )


def _word_form_is_indef_non_pr_subject(text: str, files: list[dict]) -> bool:
    """#13610: True when a word-form count in `text` is an indefinite
    article (« un/une/des fichier(s) ») opened by an edit-verb whose NAMED
    referent is NOT in `files`. The phrase describes an OTHER file (a
    routing target, a dependency, a candidate not chosen) and is not the
    PR's perimeter.

    FN safety: when the referent is anonymous (« editer un fichier » with
    no named file), the function returns False -- the ambiguous shape
    stays blocking, coherent with the script's founder pattern (default
    fails loud; new vocabulary is gated by a measurement, not an
    intuition). Founder case PR #13539 l.43 :
    « generaliser demanderait d'editer un fichier deja porteur de deux PRs
    ouvertes de la meme lane (#13496, #13499) » -- here "un fichier"
    designates `pick_idle_grain.py` (a file the PR does not touch), and
    the guard drew 1 vs 3, blocking a healthy PR.

    Hook: called from `check_assertion` on the `word_count` branch only.
    The digit branch (COUNT_CLAIM) cannot produce the indefinite-article
    shape and so does not need this guard.
    """
    low = text.lower()
    m = _INDEF_ARTICLE.search(low)
    if m is None:
        return False
    start = m.start()
    window_before = text[max(0, start - 80):start]
    if not _EDIT_VERB.search(window_before):
        return False
    paths_in_files = {f["path"] for f in files}
    paths_in_files_basenames = {p.rsplit("/", 1)[-1] for p in paths_in_files}
    named = _NAMED_FILE_BODY.findall(text)
    named_flat = [n[0] or n[1] for n in named if n[0] or n[1]]
    if not named_flat:
        return False
    return any(
        n not in paths_in_files and n not in paths_in_files_basenames
        for n in named_flat
    )


# #13791 -- indefinite word-form count opened by a DISCRIMINATION verb. The
# founder line (#13736 l.26): "le script echoue sur un faux positif
# (l'instrument ne peut pas distinguer un fichier corrompu d'un fichier
# offensif)" -- the word-form trigger read "un fichier" as a 1-file perimeter
# claim against a 2-file list, while the phrase names the OBJECTS OF A
# COMPARISON the body is making about the instrument. Same family as
# #11985 forme 4b (bad surface, not bad count) and #13610 (indefinite
# article + governing verb). Closed verb list; FN-safety mirrors
# _word_form_is_indef_non_pr_subject: same 80-char window before the article,
# and a genuine word-form perimeter claim ("un seul fichier modifie : X.py")
# never follows a discrimination verb -- the residual risk ("on distingue un
# fichier modifie") is the deliberate closed-list trade, measured against
# the #13791 control PRs (none of #11956/#12065/#13557/#13685 carries a
# discrimination verb before a word-form count). #14438 : seule la forme
# restrictive « un seul fichiers? » reste un cardinal FR-1.
_DISCRIMINATION_VERB = re.compile(
    r"\b(?:distinguer|diff[ée]rencier|discriminer|contraster|opposer|"
    r"s[ée]parer|comparer)\b",
    re.IGNORECASE,
)



# #16085 cas A, cardinal anaphorique delimite : "dans ces deux fichiers" ou
# l'antecedent -- des fichiers NOMMES -- siege au paragraphe precedent. La
# deixse anaphorique porte la reference (les modules dont on parle), pas le
# perimetre du diff. Founder #16075 : "Les occurrences des mots sorry /
# native_decide dans ces deux fichiers sont de la prose" sur une PR a 7
# fichiers, phrase vraie, rouge bloquant. Distinct de #14384 (connecteur
# additif en prose) : ici c'est la deixse qui porte la reference. Trois
# gardes FN : demonstratif adjacent au cardinal, antecedent nomme REQUIS au
# paragraphe precedent (forme anonyme -> fail-loud), et ligne sans mot de
# scope fort ("Perimetre : dans ces deux fichiers" reste bloquant).
_ANAPHORIC_DEM_CARD = re.compile(
    r"\bces\s+(?:deux|trois|quatre|cinq|six|sept|huit|neuf|dix)\s+fichiers?\b"
    r"|\bthese\s+(?:two|three|four|five|six|seven|eight|nine|ten)\s+files?\b",
    re.IGNORECASE,
)


def _word_form_is_anaphoric_reference(text: str) -> bool:
    """#16085: True when a word-form count is a demonstrative anaphor
    ("ces deux fichiers" / "these two files") whose antecedent -- NAMED
    files -- sits in the preceding paragraph. The phrase is about those
    named modules, not the diff's perimeter.

    FN safety mirrors _word_form_is_indef_non_pr_subject's default-fail-
    loud: an anonymous antecedent ("ces deux fichiers" naming nothing)
    keeps the rouge, and a line carrying a strong scope word stays
    blocking. Hook: called from `check_assertion` on the `word_count`
    branch only -- the digit branch ("ces 2 fichiers") is a distinct
    shape, out of the issue's corpus, deliberately uncovered."""
    low = text.lower()
    m = _ANAPHORIC_DEM_CARD.search(low)
    if m is None:
        return False
    line_start = text.rfind("\n", 0, m.start()) + 1
    line_end = text.find("\n", m.end())
    if line_end < 0:
        line_end = len(text)
    if _has_strong_scope(text[line_start:line_end].lower()):
        return False
    # Bounded lookback ONLY: the antecedent paragraph sits ABOVE the blank
    # line (the corpus names its files one paragraph before the anaphor),
    # so cutting at "\n\n" would amputate the window of the very thing it
    # looks for -- the 500-char bound is the sole horizon.
    window = text[:m.start()][-500:]
    named = _NAMED_FILE_BODY.findall(window)
    return any(a or b for a, b in named)


def _word_form_is_measurement_object(text: str) -> bool:
    """#13791: True when a word-form count's indefinite article ("un fichier")
    sits within 80 chars AFTER a discrimination verb -- the phrase names the
    objects of a comparison (diagnostic prose about what an instrument
    distinguishes), not the PR's perimeter."""
    m = _INDEF_ARTICLE.search(text.lower())
    if m is None:
        return False
    return bool(_DISCRIMINATION_VERB.search(text[max(0, m.start() - 80):m.start()]))


_MEASUREMENT_RESULT = re.compile(
    r"\b(?:\d+|aucun(?:e)?)\s+(?:occurrences?|hits?|r[ée]sultats?|matches?)\b",
    re.IGNORECASE,
)
_DEFINITE_WORD_FORM = re.compile(
    r"\b(?:sur|dans)\s+(?:les|ces)\s+[*_]*"
    r"(?:deux|trois|quatre|cinq|six|sept|huit|neuf|dix)\s+fichiers?\b",
    re.IGNORECASE,
)


def _word_form_is_measurement_result(text: str, block: str = "") -> bool:
    """True when a definite word-form count is the corpus of a measured result.

    The result may sit on the same line or immediately above it in the same
    paragraph block (soft-wrap invariant). A strong scope word keeps genuine
    perimeter assertions blocking even when they also mention zero results.
    """
    surface = block or text
    if _has_strong_scope(surface.lower()):
        return False
    count = _DEFINITE_WORD_FORM.search(surface)
    if count is None:
        return False
    result = list(_MEASUREMENT_RESULT.finditer(surface, 0, count.start()))
    return bool(result)


def _word_form_is_negated(line: str) -> bool:
    """#16162 word-path twin of _count_is_negated: _word_form_count returns
    an int and loses the trigger's position, so this guard re-finds each
    word-form trigger and reuses the positional predicate. Founder #16147 :
    « Ne convertit pas le notebook en deux fichiers » -- the word-form
    count of a REJECTED option."""
    for _word, _n, trig in WORD_FORM_TRIGGERS:
        for m in trig.finditer(line):
            if _count_is_negated(line, m):
                return True
    return False


def _word_form_is_other_pr(line: str) -> bool:
    """#16162 word-path twin of _count_is_other_pr (same re-find pattern):
    a spelled-out cardinal inside the parenthetical of another PR's
    reference (« le diff de #16125 (deux fichiers, ...) ») measures that
    other PR, not this one."""
    for _word, _n, trig in WORD_FORM_TRIGGERS:
        for m in trig.finditer(line):
            if _count_is_other_pr(line, m):
                return True
    return False


def _word_form_count(text: str) -> int | None:
    """#12092: first spelled-out cardinal followed by its language-agreeing
    noun (closed list COUNT_WORDS, FR/EN 1-10 ; #13535 : FR cardinal +
    fichiers?, EN cardinal + files?). None when the line carries no word-form
    count -- mirror of COUNT_CLAIM for the word shape. Reuses the exact
    trigger list of extract_perimeter_assertions so both halves
    of the organ agree on what a word count is."""
    low = text.lower()
    for _word, n, trig in WORD_FORM_TRIGGERS:
        if trig.search(low):
            return n
    return None


# --- l'enumeration « touche N » ---------------------------------------------


# #13946 fallback : enumeration verb « touche N » / « toucher N » /
# « touches N » (FR + EN) followed by an optional space + opening paren or
# end-of-line. Matches the FIRST occurrence; subsequent occurrences on later
# lines are irrelevant (the body has one perimeter). A faux-match on
# compound « re-touche » / « retouche » is avoided by requiring a word
# boundary before the verb.
_TOUCHE_N = re.compile(
    rf"\b(?:touche|to[uû]che|toucher|touchez|touched|touches|touch)\s+({_NUMBER})",
    re.IGNORECASE,
)


def _first_touche_n(body: str):
    """#13946 fallback : return a fake re.Match whose group(1) is the digit
    and whose start/end wrap the digit, when the body declares its
    perimeter via « touche N (...) ». Returns None when no such form
    exists. Used by ``check_assertion`` only when COUNT_CLAIM falls through
    after the hors-scope filter -- founder #13856 makes this the single
    case where the perimeter is asserted in prose, not via "N fichiers".
    """
    mm = _TOUCHE_N.search(body)
    if mm is None:
        return None
    digit_start = mm.start(1)
    digit_end = mm.end(1)

    class _DigitMatch:
        def __init__(self, s: int, e: int, n: str) -> None:
            self._s = s
            self._e = e
            self._n = n

        def group(self, idx: int = 0) -> str:
            if idx == 0:
                return self._n
            if idx == 1:
                return self._n
            raise IndexError(idx)

        def start(self, idx: int = 0) -> int:  # noqa: ARG002 -- mirror re.Match
            return self._s

        def end(self, idx: int = 0) -> int:  # noqa: ARG002 -- mirror re.Match
            return self._e

    return _DigitMatch(digit_start, digit_end, mm.group(1))


# --- la somme additive ------------------------------------------------------


def _additive_line_sum(line: str, files: list[dict] | None = None) -> int:
    """#12103: sum of the line's COUNT_CLAIM values that survive the per-count
    filters. An additive enumeration -- "1 fichier modifie, 1 fichier ajoute" --
    declares N + M files; the guard must confront the SUM, not the first
    non-zero count. A count exempted by the filters (zero, negated-diff tail,
    locative scope, ...) never joins the sum. #12201: a count inside a
    citation span or followed by a name range is reported speech, not an
    additive term -- same skip as the claim selection, so the two paths
    read the same body the same way.
    #14384 (B): the word-form cardinal joins the sum, reusing the exact
    WORD_FORM_TRIGGERS of _word_form_count -- the two halves of the organ
    now agree on what a word count is at LINE scope too, closing the
    docstring/extraction divergence ("1 fichier modifie, plus deux fichiers
    de tests" = 1 + 2 = 3, not 1). Post-#14438 vocabulary: deux..dix and
    "un seul"; the bare article "un/une" never sums."""
    total = sum(
        _count_value(m.group(1))
        for m in COUNT_CLAIM.finditer(line)
        if not _count_is_exempt(line, m)
        and not _count_in_citation(line, m)
        and not _count_is_range_enum(line, m)
        and not _count_is_out_of_scope_annotation(line, m)
        and not _count_is_negated(line, m)
        and not _count_is_other_pr(line, m)
        and not _count_is_language_variant_reference(line, m, files)
    )
    low = line.lower()
    for _word, n, trig in WORD_FORM_TRIGGERS:
        m = trig.search(low)
        if m and not _count_is_language_variant_reference(line, m, files):
            return total + n
    return total


# --- la decision : le verdict de la confrontation ---------------------------


def evaluate_assertion(
    files: list[dict], assertion: str, block: str = "", body_hint: str = ""
) -> list[str]:
    """Confront a perimeter assertion with the effective file list.

    Fence blocks (transcribed commands, L898 proof) are masked out of the
    scan (#11695). The final "non verifiable" guard therefore fires for a
    body composed only of fence transcriptions: no claim OUTSIDE fences
    means no verifiable author assertion, and such a body must not pass
    in silence.

    #12201: the claim is the first non-zero count that survives the SAME
    per-count filters as the candidates and the additive sum (exemptions,
    citations, ranges) -- selecting a count the filters exempt downstream
    confronts a number the guard itself declares non-authorial. And the
    body of a PR that modifies the guard itself is diagnostic corpus
    (bootstrap): its counts describe other PRs and the forms being fixed,
    so the equality confrontation is skipped entirely there.

    #13791: `block` is the assertion's enclosing paragraph BLOCK (prefix +
    line + contiguous lines below, see _paragraph_block). The additive
    enumeration (#12103) confronts the sum over the BLOCK when the
    single-line sum mismatches -- an enumeration spanning two bullets
    ("- 1 fichier modifie (...)" / "- 1 fichier de test modifie (...)",
    founder #13736) declares 1 + 1 = 2, and the verdict must not depend on
    where the author pressed Enter. Safe by the same #12103 construction: a
    FAIL becomes a PASS only when the block sum is exactly len(files).

    #26364 (tranche T7) : cette fonction est la COUCHE DE DECISION du
    perimetre. Elle vit dans `scripts/ci/pr_perimeter_assertion.py` --
    `scripts/check_pr_perimeter.py` n'en est plus que le point d'entree.
    Elle ne parle a PERSONNE : ni reseau, ni disque, ni horloge, ni journal.
    """
    problems: list[str] = []
    guard_self = any(f["path"] in GUARD_SELF_PATHS for f in files)
    # A zero count is never the perimeter. On a mixed line -- "0 fichier
    # catalogue, 2 fichiers touches" -- the claim under test is the non-zero
    # one; reading the first match confronts "0" with a file list that cannot
    # be empty, so the line could never pass whatever the PR contained. This
    # is the FINDING raised in review of #11730 (#11735): the fence mask fixed
    # WHERE we scan, this fixes WHICH count we scan for. Both are needed.
    # #12201: per-count EXEMPTIONS deliberately stay OUT of this selection
    # (#11985 rule 1: an exempt count like "1 fichier test adapte" is still
    # confronted, its mismatch downgraded at the ROUTING level). Only the
    # citation/range masks sit here -- a count inside « » or ` `, or followed
    # by a name range, is reported speech, not a claim at all.
    scan_target = _fence_mask(assertion)
    word_count = None if guard_self else _word_form_count(scan_target)
    if (
        word_count is not None
        and _word_form_is_language_variant_reference(scan_target, files)
    ):
        word_count = None
    count_claim = None
    if not guard_self:
        count_claim = next(
            (
                mm
                for mm in COUNT_CLAIM.finditer(scan_target)
                if _count_value(mm.group(1)) != 0
                and not _count_in_citation(scan_target, mm)
                and not _count_is_range_enum(scan_target, mm)
                and not _count_is_out_of_scope_annotation(scan_target, mm)
                and not _count_is_negated(scan_target, mm)
                and not _count_is_other_pr(scan_target, mm)
                and not _count_is_language_variant_reference(scan_target, mm, files)
                # #11268 (reprise, 20/12, revue Hermes) : le COMPTE DE
                # MESURE a separateur de milliers n'est pas une
                # revendication de perimetre. Ce filtre etait pose dans
                # `_count_is_exempt`, que ce chemin ne consulte JAMAIS : la
                # selection du compte revendique ne lisait que les masques
                # (citation, plage, annotation, negation, autre PR,
                # variante). Un body qui portait la mesure AVANT la
                # declaration rougissait alors sur un compte qui ne
                # designe rien. Le filtre est pose ICI, sur le chemin qui
                # bloque, et il reste pose dans `_count_is_exempt`
                # (consommateur `Candidate`).
                and not _count_is_separated_measurement(scan_target, mm)
            ),
            None,
        )
        # #13946 fallback : when no "N fichiers" form survives the
        # per-count filters (typically because the body disambiguates by
        # naming the forecast counts explicitly as hors-scope PR), look for
        # the enumeration pattern « touche N (...) » / « toucher N (...) »
        # / « touches N (...) » -- the author's positive assertion that
        # THIS PR touches N files, often followed by the file list in
        # parens. Founder #13856 body wrote « ... pas le périmètre livré
        # par cette PR qui en touche 2 (CLAUDE.md + _archive-convention.md). »
        # ; without this fallback the script reports "no count" after
        # filtering the hors-scope 28-fichiers forecast, but the body DID
        # declare its perimeter. Search order: ``block`` (the candidate's
        # enclosing paragraph -- usually sufficient), then ``body_hint``
        # (the whole PR body, used by ``--scan-thread`` when the perimeter
        # verb is in a different paragraph from the hors-scope forecast --
        # founder #13856). The verb shape is anchored enough that body-
        # wide search is safe (no overlap with the COUNT_CLAIM vocabulary).
        if count_claim is None:
            if block:
                count_claim = _first_touche_n(block)
            if count_claim is None and body_hint:
                count_claim = _first_touche_n(body_hint)
    if count_claim:
        claimed = _count_value(count_claim.group(1))
        if claimed != len(files):
            # #12103: additive enumeration -- "1 fichier modifie, 1 fichier
            # ajoute" declares 1 + 1 = 2 files. The first non-zero count (1)
            # can never equal a 2-file PR; confront the SUM of the counts
            # that survive the per-count filters instead. Safe by
            # construction: a FAIL becomes a PASS only when the sum is
            # exactly len(files) -- never a new failure.
            # #13791: the sum spans the enclosing paragraph BLOCK when one
            # is given -- an additive enumeration lists downward as often as
            # sideways ("_additive_line_sum est line-scope, la somme additive
            # meurt au retour a la ligne", founder #13736). Per-count filters
            # stay per-LINE (each line is classified on its own surface).
            additive = _additive_line_sum(scan_target, files)
            if additive != len(files) and block:
                # the block already contains the candidate line -- replace,
                # never add (no double count).
                additive = sum(
                    _additive_line_sum(ln, files)
                    for ln in _fence_mask(block).splitlines()
                    if ln.strip()
                )
            if additive != len(files):
                problems.append(
                    f"l'assertion pretend {claimed} fichier(s), la liste effective en compte {len(files)} : "
                    + ", ".join(f["path"] for f in files)
                    + _attestation_note(files, claimed)
                )
    elif word_count is not None and word_count != len(files):
        # #12092: word-form cardinal ("trois fichiers"). COUNT_WORDS exists
        # since #12024 and gates extract (the word form enters candidates)
        # but check_assertion only read COUNT_CLAIM (digits): the word line
        # reached the terminal "unverifiable" branch despite being a true
        # perimeter claim. Read the same closed list, same first-non-zero
        # rule. FR cardinals are unique 1-10 (no false twin like EN "six").
        # #14438 : « un/une » ne sont plus des cardinaux FR (articles, pas
        # des comptes) ; seule la forme restrictive « un seul fichier »
        # reste un cardinal 1 (cf COUNT_WORDS_FR rationale, reproducteur
        # #14430).
        # #13610: an indefinite-article word count whose edit-verb referent is
        # a NAMED file not in this PR is a descriptive mention of another
        # file (routing target, dependency, candidate not chosen) -- not the
        # PR's perimeter. Skip the red; the digit branch never produces this
        # shape so the guard sits here only.
        # #13791: an indefinite word-form opened by a discrimination verb
        # ("distinguer un fichier corrompu d'un fichier offensif") names the
        # objects of a comparison, not the perimeter (founder #13736 l.26).
        if _word_form_is_indef_non_pr_subject(scan_target, files):
            pass
        elif _word_form_is_negated(scan_target):
            pass
        elif _word_form_is_other_pr(scan_target):
            pass
        elif _word_form_is_measurement_object(scan_target):
            pass
        elif _word_form_is_measurement_result(scan_target, block):
            pass
        elif _word_form_is_anaphoric_reference(scan_target):
            pass
        else:
            problems.append(
                f"l'assertion pretend {word_count} fichier(s), la liste effective en compte {len(files)} : "
                + ", ".join(f["path"] for f in files)
                + _attestation_note(files, word_count)
            )
    exclusive = _has_exclusivity(scan_target.lower())
    if exclusive:
        for f in files:
            if f["path"].startswith(WORKFLOW_PREFIX):
                base = f["path"].rsplit("/", 1)[-1]
                if base not in scan_target:
                    problems.append(
                        f"assertion d'exclusivite sans nommer le workflow touche {f['path']} "
                        "(critere #11268-2 : tout .github/workflows/** doit etre enumere nommement)"
                    )
    # #16162 : une ligne dont TOUS les comptes chiffres ont ete eteints
    # comme non-claims (negation, autre PR) n'est pas une « formulation non
    # verifiable » -- l'auteur n'a rien revendique sur son perimetre. Sans
    # ce garde, la sonde --assert de l'issue resterait rouge avec un second
    # message apres la disparition du mismatch.
    non_claim_count = any(
        _count_is_negated(scan_target, mm)
        or _count_is_other_pr(scan_target, mm)
        or _count_is_language_variant_reference(scan_target, mm, files)
        for mm in COUNT_CLAIM.finditer(scan_target)
    ) or _word_form_is_language_variant_reference(scan_target, files)
    if (
        not count_claim and word_count is None and not exclusive
        and not guard_self and not non_claim_count
    ):
        problems.append(
            "assertion sans compte de fichiers ni marqueur d'exclusivite reconnaissable -- "
            "formulation non verifiable (ecrire par ex. 'N fichiers : a, b, c')"
        )
    return problems
