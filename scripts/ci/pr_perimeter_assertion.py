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
  « formulation non verifiable ».

Un organe propose, il ne fait pas autorite : ce module ne rend AUCUN code
de sortie et AUCUN verdict de PR. `check_pr_perimeter.check_assertion` reste
le seul a dire ce que l'organe en fait, et le seul a parler au reseau et au
journal.
"""
from __future__ import annotations

import re
import unicodedata


# --- le vocabulaire des comptes ---------------------------------------------


WORKFLOW_PREFIX = ".github/workflows/"


# Assertion vocabulary: file-count claims and exclusivity markers.
COUNT_CLAIM = re.compile(r"\b(\d+)\s*(?:fichiers?|files?)\b", re.IGNORECASE)
# #13440: the boundary `\b` stops the match at "fichier" when the body writes
# the plural parenthetically ("25 fichier(s) verifies") -- without skipping
# the "(s)" hump, every downstream tail window (incidental qualifier,
# negated-diff tail, reference verb) is blind on this form.
PLURAL_PAREN = re.compile(r"^\s*\(s\)\s*")


# #11985 rule 1 extension (CLOSED LIST -- never expand to unknown vocabulary):
# a body can declare its perimeter in words ("trois fichiers", "five files").
# The authorial declaration is the same shape; we just spell-check the
# spelled-out number too. French and English cardinals 1-10. Beyond that
# range we fail loud (false-negative default -- the next body with "onze
# fichiers" / "eleven files" will be caught by a reviewer and the mapping
# expanded). Closed list = false-negative cost is bounded and visible.
#
# #13535 accord de langue : le cardinal et le nom doivent concorder. Le
# singulier anglais "file" est aussi un mot francais courant (« file
# d'attente ») : sans accord, un corps francais qui parle d'une file de CI
# produisait le bigramme « une file », lu comme <cardinal> <noun> = 1 fichier,
# et le garde bloquant sur-accusait une phrase sans rapport (#13499 : « le
# meme verdict sur une file qui avance et sur une file figee » -> FAIL
# pretendu 1 fichier, liste effective 2). Croisement FR-cardinal + EN-nom
# n'a aucune forme legitime : on exige la meme langue des deux cotes. Le
# chiffre (COUNT_CLAIM) reste langue-neutre. Residu assume : « six » est
# cardinal des deux langues, donc « six files d'attente » (FR) matche quand
# meme la lecture EN -- borne par la rarece de la forme.
# #14438 (2026-09-03) : « un »/« une » sont des ARTICLES, pas des
# cardinaux. La prose « ... la casse qu'un fichier change provoque dans un
# fichier inchange ... » est de la description, pas un perimetre
# (reproducteur #14430 : FAIL pretendu 1 fichier, liste effective 3).
# Seul le quantificateur RESTRICTIF « un seul fichier » denombre
# reellement un perimetre et reste un cardinal 1. La voie officielle pour
# declarer un perimetre d'un fichier reste la forme chiffree
# « 1 fichier : <chemin> » (COUNT_CLAIM, langue-neutre).
COUNT_WORDS_FR = {
    "un seul": 1, "deux": 2, "trois": 3, "quatre": 4, "cinq": 5,
    "six": 6, "sept": 7, "huit": 8, "neuf": 9, "dix": 10,
}
COUNT_WORDS_EN = {
    "one": 1, "two": 2, "three": 3, "four": 4, "five": 5,
    "six": 6, "seven": 7, "eight": 8, "nine": 9, "ten": 10,
}
COUNT_WORDS = {**COUNT_WORDS_FR, **COUNT_WORDS_EN}
# Triggers pre-compiles : (mot, valeur, regex) -- FR cardinal + fichiers?,
# EN cardinal + files?. Les trois sites consommateurs (_word_form_count,
# extraction, body_declares_effective_count) partagent cette meme definition.
WORD_FORM_TRIGGERS = tuple(
    (word, n, re.compile(rf"\b{re.escape(word)}\s+fichiers?\b", re.IGNORECASE))
    for word, n in COUNT_WORDS_FR.items()
) + tuple(
    (word, n, re.compile(rf"\b{re.escape(word)}\s+files?\b", re.IGNORECASE))
    for word, n in COUNT_WORDS_EN.items()
)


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


# --- les masques de citation et la portee du garde --------------------------


# #12201 self-hosting : trois masques de citation pour la selection du claim.
# Un compte situe DANS une citation (« ... » guillemets, `...` inline code)
# est du discours rapporte -- le body cite la forme qu'il repare ou celle
# d'une autre PR, il ne la revendique pas. Un compte suivi d'un intervalle
# compact de noms ("12 fichiers `70.png`-`81.png`") designe une plage
# d'artefacts rendus, jamais le format revue "N fichiers : a, b, c" (un
# perimetre ne se declare jamais par borne d'intervalle). Apparies sur la
# meme ligne : un delimiteur non ferme ne masque rien (FN par defaut).
_GUILLEMET_SPAN = re.compile(r"«[^«»\n]*»")
_INLINE_CODE_SPAN = re.compile(r"(?<!`)`[^`\n]+`(?!`)")
_RANGE_ENUM_TAIL = re.compile(r"^\s*`[^`\n]+`\s*[-–—]\s*`[^`\n]+`")
# #13946 : un compte annote `(hors scope PR)` ou `(hors scope)` /
# `(hors perimetre)` sur la meme ligne est un constat empirique pour une
# tranche ulterieure, PAS le perimetre livre par la PR courante. Pattern
# documente dans le founder #13856 (« Tranche 3 (hors scope PR) : ... (28
# fichiers constatés) ») : l'auteur marque explicitement le compte comme
# hors scope PR et le predicat COUNT_CLAIM le selectionne quand meme comme
# le perimetre. On eteint la selection pour eviter le faux positif sans
# toucher au scope "fichiers touches" -- qui est la revendication
# perimetrique reelle (cf. test_out_of_scope_annotation_does_not_mask_real_perimeter).
_OUT_OF_SCOPE_LINE = re.compile(
    r"\(\s*(?:HORS|hors)\s+scope(?:\s+PR)?\s*\)|\(\s*(?:HORS|hors)\s+perimetre\s*\)|"
    r"\bprevisionnels?\b|\btranche\s+ulterieure\b",
    re.IGNORECASE,
)
# #12201 bootstrap : le body d'une PR qui modifie le garde lui-meme est un
# corpus diagnostique -- il cite obligatoirement des comptes d'exemple, des
# controles FN et les perimetres des PRs fondatrices. La confrontation
# d'egalite y est ECARTEE (pas assouplie) : l'exclusivite et les masques
# restent actifs, seul le test d'egalite compte/fichiers est saute.
GUARD_SELF_PATHS = frozenset({"scripts/check_pr_perimeter.py"})


def _count_in_citation(line: str, m: re.Match) -> bool:
    """True when the count match `m` sits inside a same-line citation span
    (guillemets or inline code). Reported speech, not the author's claim."""
    return any(
        sp.start() <= m.start() and m.end() <= sp.end()
        for rx in (_GUILLEMET_SPAN, _INLINE_CODE_SPAN)
        for sp in rx.finditer(line)
    )


def _count_is_range_enum(line: str, m: re.Match) -> bool:
    """True when the count is immediately followed by a compact name range
    (`a.png`-`b.png`): an interval of rendered artifacts, not the review
    enumeration format (#12273 founder). The tail is clamped to the match's
    line -- the range shape is a same-line notation."""
    tail = line[m.end():]
    nl = tail.find("\n")
    return bool(_RANGE_ENUM_TAIL.match(tail if nl < 0 else tail[:nl]))


def _count_is_out_of_scope_annotation(body: str, m: re.Match) -> bool:
    """#13946 : True when the line containing the count also carries an
    explicit hors-scope annotation -- the count is a forecast for a later
    tranche, not this PR's perimeter. Founder: PR #13856 body wrote
    `Tranche 3 (hors scope PR) : ... (28 fichiers constatés, ...)`, marking
    the scope explicitly; the predictor still picked `28` as the perimeter
    and FAIL'd the PR even though the body also said `Fichiers touchés : 2`.
    Accepts the full body (not just the line) -- locate the line first, then
    pattern-match within it. Same shape as ``_count_in_citation``.
    """
    line_start = body.rfind("\n", 0, m.start()) + 1
    line_end = body.find("\n", m.end())
    if line_end < 0:
        line_end = len(body)
    line = body[line_start:line_end]
    return bool(_OUT_OF_SCOPE_LINE.search(line))


# --- les filtres incidentiels -----------------------------------------------


# A file-count claim alone marks a perimeter assertion (the review template's
# ``**Fichiers:** N fichiers modifiés``). For the exclusivity-only branch, the
# line must ALSO carry a strong scope word: incidental prose like "pas
# seulement les PR" / "uniquement à la prochaine ---" / "aucune `---`
# ultérieure" (measured on #11632) must not be scanned, while a bare "Aucune
# autre modification." is a genuine perimeter assertion.
STRONG_SCOPE_WORDS = (
    "modification", "modif", "changement", "change", "périmètre",
    "perimetre", "perimeter", "scope",
)


# A count whose referent is a KIND of artifact or a REMAINDER, not "the files
# this PR changes". Closed list measured on the 120-PR corpus; unknown
# qualifiers stay authorial (a false negative does not signal itself, so the
# default must fail loud).
#
# #13471 : les chaines accentuees sont NFD-strippees avant match (voir
# `_count_has_incidental_qualifier`). Les entrees canoniques sont stockees
# telles quelles pour la lisibilite de la liste (un mainteneur voit 'vérifié'
# et comprend), mais le predicat compare les deux cotes apres strip --
# donc 'verifié' (hybride 1er e nu / dernier accentué), 'vérifié', 'verifie',
# 'verifies' collapsent sur la meme cle 'verifie'.
INCIDENTAL_QUALIFIERS = frozenset({
    "mp3", "wav", "mathlib", "machine-path", "fr", "en", "scratch",
    "restants", "restant", "reste", "restants,", "nouveau", "nouveaux",
    "nouvelle", "nouvelles", "varies", "variés", "synthetiques",
    "synthétiques", "scripts", "cache", "generes", "générés", "produits",
    "produites", "sources", "source",
    # #11985 formes 3-4: artifact kinds and scan inventories.
    "audio", "distinct", "distincts", "distinctes", "non-notebook",
    # #13440 -- participes de RESULTAT DE CONTROLE : ce qu'un controle a
    # couvert, jamais ce que le diff touche (un claim de perimetre s'ecrit
    # avec des verbes de modification, qui restent bloquants via
    # _has_strong_scope et hors liste). Formes mesurees sur main :
    # "25 fichier(s) verifies sans BOM", "18 fichiers testes sans erreur",
    # "Controle encodage : 25 fichier(s) conformes".
    # FN DELIBERE : "restaures"/"restaurés" (campagne accents #2876) et
    # "re-executes"/"re-exécutés" (tranches MGS) restent HORS liste -- dans
    # ce depot ces formes SONT des perimetres.
    "verifies", "vérifiés", "verifie", "vérifié",
    "testes", "testés", "teste", "testé",
    "conformes", "conforme",
    "scannes", "scannés", "scanne", "scanné",
    "analyses", "analysés", "analyse", "analysé",
    "audites", "audités", "audite", "audité",
    "examines", "examinés", "examine", "examiné",    # #12718 (classe #11985 forme 4): "N fichiers neufs/neuve/neuf" -- the
    # French "new" adjective in its noun-collocated form -- is a NEW-FILES
    # descriptor, never the whole-PR perimeter. The equality confrontation
    # would read "2 fichiers neufs : file1 + file2" as "the PR changes 2
    # files" when it actually adds 2 new ones among 5 changed. Same family
    # as "nouveau/nouveaux/nouvelle/nouvelles" above; the masculine/feminine
    # singular/plural variants were missing.
    "neuf", "neuve", "neufs",})


# ---------------------------------------------------------------------------
# #13610 -- article indefini en position d'objet d'un verbe d'action dont le
# sujet N'est PAS la PR. Founder case PR #13539 l.43 :
# « generaliser demanderait d'editer un fichier deja porteur de deux PRs
# ouvertes de la meme lane (#13496, #13499) » -- « un fichier » y designe
# `pick_idle_grain.py` (un fichier que la PR ne touche pas, cite pour
# justifier un non-geste de routage), et le guard tirait 1 fichier(s) face a
# une liste de 3, rougissant un check requis sur une PR saine. Meme classe
# symetrique que les fondateurs #11985 forme 5/6 : un referent descriptif,
# pas une assertion de perimetre.
#
# Discriminant : « (un|une|des) (fichier|files)(s) » OUVERT par un verbe
# d'action EDIT + un nom de FICHIER NOMMÉ sur la meme ligne ET ce nom n'est
# PAS dans `files`. Si le referent reste anonyme (« editer un fichier »),
# le cas est ambigu et le garde CONSERVE le rouge (FN safety par defaut,
# coherent avec le pattern fondateur du script).
# #14438 : la seule forme conservee comme cardinal FR-1 est « un seul
# fichier » (quantificateur restrictif, cf COUNT_WORDS_FR rationale) -- ce
# predicat couvre aussi cette forme etendue.
# ---------------------------------------------------------------------------
_INDEF_ARTICLE = re.compile(
    r"\b(?:un\s+seul|une\s+seule|un|une|des)\s+(?:fichiers?|files?)\b",
    re.IGNORECASE,
)
_EDIT_VERB = re.compile(
    r"\b(?:editer|modifier|toucher|ouvrir|créer|creer|ajouter|changer|mettre\s+à\s+jour|mettre\s+a\s+jour|update|edit|modify|touch|open|create|add|change)\b",
    re.IGNORECASE,
)
# A named referent as it would appear in a body: backticked path, backticked
# DOTTED SYMBOL (`pick_idle_grain.upsert_orphans_comment`), bare basename
# (.py/.cs/.yml/.json/.md/.ipynb/.sh), or a known scripts/<x>.py shape.
#
# #13610 residual (measured 2026-09-02, po-2024): the tail class was
# `[A-Za-z0-9]+`, which excludes the underscore. A dotted symbol -- the most
# common way a French technical body points at code -- was therefore NOT a
# named referent, and the FN-safety branch kept the rouge on the FOUNDING
# sentence of #13539, whose referent was named but named as a SYMBOL:
#   « L'upsert vit dans `pick_idle_grain.upsert_orphans_comment` ; le
#     generaliser demanderait d'editer un fichier deja porteur de deux PRs »
# The boundary this drew was arbitrary AND invisible: `pick_idle_grain.upsert`
# passed while `pick_idle_grain.upsert_orphans` rouged, on the sole strength
# of one underscore -- two spellings of the same code reference, opposite
# verdicts. Widening the tail to `\w+` removes the inversion. It does NOT
# touch the deliberate FN-safety choice of #13612: an ANONYMOUS referent
# ("editer un fichier", nothing named on the line) still keeps the rouge.
_NAMED_FILE_BODY = re.compile(
    r"(?:`([^`]+\.\w+)`|"  # backticked: `pick_idle_grain.py`, `mod.fn_name`
    r"\b([\w./-]+\.(?:py|cs|yml|yaml|json|md|ipynb|ts|js|sh|toml|cfg|ini))\b)"  # bare basename
)


# A cited threshold ("< 15 fichiers", ">= 10 fichiers") quotes a rule, it does
# not claim a perimeter.
COMPARISON_PREFIX = re.compile(r"[<>=≤≥]\s*$")
# A count governed by a locative/scan preposition ("sur les 2 fichiers",
# "across N files") is the SCOPE of a check or a tool run, not the perimeter
# -- unless the same line carries a diffstat, where "sur 2 fichiers" names
# what the diffstat measured (a true assertion: "+307 lignes / −0 sur 2
# fichiers").
LOCATIVE_PREP = re.compile(
    r"\b(?:sur|dans|across|on)\s+(?:les\s+|le\s+|la\s+|the\s+)?\d+\s*"
    r"(?:fichiers?|files?|touches)\b",
    re.IGNORECASE,
)
# A count qualifying files as NOT changed ("91 fichiers inchanges", "2 fichiers
# non modifies", "73 files unchanged") is the NEGATION of a diff -- the author
# is reporting what the diff does NOT touch, which the guard cannot confront
# with the effective file list (which lists what the diff DOES touch). Issue
# #11800: the founder body of #11775 l.31 ("91 fichiers inchanges sur 2
# touches -- scope delta confirme") was blocked by the COUNT_CLAIM regex
# matching "91 fichiers" before the negation word was parsed. Fix: exempt the
# negated-diff shape syntactically. The negated-diff attestation is a property
# of the specific count that carries the negation word, NOT of the whole line
# -- otherwise a "5 fichiers modifies, 91 fichiers inchanges" line would have
# its blocking 5-files count swept under the negated-diff umbrella of 91.
NEGATED_DIFF_TAIL = re.compile(
    r"^\s*(?:inchang[eé]s?|non[\s-]+modifi[eé]s?|non[\s-]+touch[eé]s?"
    r"|intacts?|untouched|unchanged|unmodified)\b",
    re.IGNORECASE,
)


# Forme 4, scan result: a "N hits" antecedent before the count ("Apres : 1
# hit / 1 fichier") counts what the detector FOUND, not what the PR modifies
# (#11966 l.42).
HIT_ANTECEDENT = re.compile(r"\b\d+\s*hits?\b", re.IGNORECASE)
# Forme 4b, measurement antecedent: a "lake 70 fichiers" / "corpus 12 fichiers"
# / "count_code_sorry.py ... 70 fichiers" / "scan ... N fichiers" shape --
# the count is the OUTPUT of an EXTERNAL measurement tool, not the PR
# perimeter (#12184, founder case #12181 l.26 "lake de 70 modules, 1 sorry
# reel distinct"). Same family as HIT_ANTECEDENT / LOCATIVE_PREP: bad
# surface, not bad count -- the body reports what the tool measured on some
# corpus (a Lean lake, a registry, a scan target), never what the diff
# touches.
#
# Closed-list antecedent vocabulary: external measurement tools named in the
# corpus (lake, corpus, registry, count_code_sorry.py, scan, mesure,
# mesures, count_code_sorry, check_*). Extension is gated by the FN-control
# of #11985: a new vocabulary term needs to be measured against #11956 /
# #12065 (real perimeter assertions that must remain blocking). A bare
# antecedent is intentionally WEAK: it must sit within a small window before
# the count AND the count must remain excluded by the FN-safety guards in
# _count_is_incidental (no scope word, no diffstat neighborhood). The
# founder case is the asphalt.
#
# #13791: grep / git grep / rg added to the closed list -- grep is THE most
# common measurement verb in this repo's PR bodies ("2.9 est le seul
# notebook torch de 02-ML-Cours (grep : 1 fichier)", founder #13782), and
# without it the guard read a corpus count as a perimeter declaration.
# FN-control measured on the six verdict PRs of #13791: #11956/#12065/
# #13557/#13685 carry no grep-antecedent line that flips (their blocking
# counts sit on diffstat/scope-word lines, which stay blocking before this
# exemption is even consulted).
#
# The pattern matches the antecedent ALONE (no count baked in); the count
# exemption is per-match and uses line[:m.end()] to allow the antecedent to
# sit anywhere in the run-up to the count (the per-match exemption already
# anchors the count at m.start/end).
MEASUREMENT_ANTECEDENT = re.compile(
    r"\b(?:lake\s+(?:de\s+|of\s+)?|"
    r"corpus(?:\s+(?:de|of))?|"
    r"count_code_sorry(?:\.py)?|"
    r"scan(?:\s+(?:sur|of|on))?|"
    r"mesures?(?:\s+(?:sur|of|on))?|"
    r"(?:git\s+)?grep(?:\s+(?:sur|of|on|:|--?rn?))?|"
    r"rg(?:\s+(?:sur|of|on|:))?|"
    r"registry|registre(?:\s+(?:de|of))?|"
    r"check_(?:unaddressed_nits|pr_perimeter|perimeter))\b",
    re.IGNORECASE,
)
# Forme 4c, snapshot avant/apres: "avant (main) : <composant> — N fichiers" /
# "apres (branche) : N fichiers" -- a before/after baseline of a MEASURED
# quantity (a Lean lake's SIZE), never the PR's perimeter (#12718). Same family
# as MEASUREMENT_ANTECEDENT: bad surface, not bad count. The signal is the
# snapshot keyword adjacent to a branch-state label -- "avant (main)", "apres
# (branche)" -- which appears only in baseline-comparison prose. FN-safety is
# structural: a line carrying a strong scope word or a diffstat neighborhood
# returns blocking in _count_is_incidental BEFORE this exemption is consulted,
# so "Perimetre : avant 2 fichiers, apres 5 fichiers" stays blocking.
SNAPSHOT_ANTECEDENT = re.compile(
    r"\b(?:avant|après|apres|before|after|baseline)\b"
    r"[^a-z0-9_]*\(?\b(?:main|branche|branch|master)\b\)?",
    re.IGNORECASE,
)
# Forme 5, compte-antecedent parenthetique: "<N> <unites> (<M> fichiers)" --
# le compte entre parentheses qualifie la PROVENANCE du nombre qui precede
# ("32 prescriptions avant (2 fichiers) -> 32 apres"), jamais le perimetre de
# la PR (#12057). Meme famille que HIT_ANTECEDENT: mauvaise surface, pas
# mauvais compte.
#
# L'antecedent NUMERIQUE est ce qui borne l'exemption. Sans lui, la simple
# presence de parentheses suffirait et "Perimetre (2 fichiers)" -- une vraie
# assertion -- passerait. C'est le controle positif de #12057.
PAREN_ANTECEDENT_NUM = re.compile(r"\d")
# Forme 6, verbe de reference: "N fichiers pointent ici / referencent / citent"
# -- le compte porte sur des REFERENTS ENTRANTS, qui par construction ne sont
# pas dans le diff. Compter les liens entrants est EXIGE par le protocole de
# fusion arrete en #12051; le garde ne peut pas punir la mesure que le
# protocole rend obligatoire (#12057).
REFERENCE_VERB_TAIL = re.compile(
    r"^\s*(?:pointent|pointe|r[ée]f[ée]rencent|r[ée]f[ée]rence|citent|cite|"
    r"renvoient|renvoie|mentionnent|mentionne|link|links|reference|references)\b",
    re.IGNORECASE,
)
# #16085 cas B, population relayee en provenance : "N fichiers de `<sha>`"
# attribue le compte a une REVISION PASSEE (backticked, 7-40 hex) -- le body
# relaye la mesure d'un autre commit, il ne revendique pas son perimetre.
# Founder #15983 (PR body, run 34758737057) : "8 fichiers de `fe04e1f37`"
# confronte 8 vs 1 et a rougi une PR saine. Meme famille que PAST_REFERENCE
# et REFERENCE_VERB_TAIL : mauvaise surface, pas mauvais compte. Controles
# FN : suffixe < 7 hex ou non-hex n'est pas un sha, et la forme d'enumeration
# de perimetre ("N fichiers : a.py, ...") ne porte jamais ce suffixe.
_PROVENANCE_SHA_TAIL = re.compile(r"^\s*de\s+`[0-9a-f]{7,40}`")
# Formes 2-4, two-word qualifier window: artifact kinds and enumeration tails
# are often compound ("fichiers audio generes", "fichiers de tests", "fichier
# test adapte") -- the closed list matches the first OR second word after the
# count, or their pair.
# "de tests"/"de test" deliberately ABSENT: the enumeration form 1 requires
# the "+ N fichiers de tests" tail AND a named file on the line
# (ENUMERATION_TAIL + NAMED_FILE below). A bare pair would make
# "2 fichiers de tests modifies" incidental with no named-file guard (#11985
# FN control).
INCIDENTAL_QUALIFIER_PAIRS = frozenset({
    "audio generes", "audio générés",
    "test adapte", "test adapté",
})


def _has_strong_scope(low: str) -> bool:
    # Whole-word match -- "change" must not fire on "inchanges" (#11800 FN
    # vector: the negated-diff count's tail is "inchanges" / "non modifies"
    # etc., which carries "change" as a substring of "inchanges" via the
    # plain `in` test, blocking the per-match NEGATED_DIFF_TAIL exemption).
    # The 8 STRONG_SCOPE_WORDS are all standalone vocabulary in French/English;
    # a regex boundary costs nothing and removes a class of false positives.
    # #12718: "scope" as a hyphenated compound ("in-scope", "out-of-scope") is
    # an adjective describing scope-inclusion, never a perimeter-count label --
    # a hyphen-negative lookbehind keeps such a line incidental while
    # "scope = perimetre PR" and "Périmètre : N fichiers modifiés" still block.
    # All non-"scope" words keep the plain \b...\b boundary ("modif" must not
    # misfire; "périmètre" is a standalone label).
    for w in STRONG_SCOPE_WORDS:
        if w == "scope":
            if re.search(r"(?<![-\w])scope(?![-\w])", low):
                return True
        elif re.search(rf"\b{re.escape(w)}\b", low, re.IGNORECASE):
            return True
    return False


def _strip_accents(s: str) -> str:
    """#13471: NFD decompose + drop combining marks. Both sides of the
    incidental-qualifier match are run through this so accent variants
    ('verifié' hybride, 'vérifié', 'verifie') collapse to the same key.
    Couvre les variantes futures sans nouvelle tranche de liste -- c'est
    precisement la serie de tranches que ce depot cherche a eviter."""
    return "".join(
        ch for ch in unicodedata.normalize("NFD", s)
        if unicodedata.category(ch) != "Mn"
    )


# #13471: pre-normalized lookup set for incidental qualifier match. We normalize
# INCIDENTAL_QUALIFIERS once at module load (frozen set of NFD-stripped lower
# tokens) rather than normalizing per-call -- the set is small (~80 entries)
# and the predicate runs O(matches_per_line).
_INCIDENTAL_QUALIFIERS_NFD = frozenset(_strip_accents(w).lower() for w in INCIDENTAL_QUALIFIERS)
_INCIDENTAL_QUALIFIER_PAIRS_NFD = frozenset(
    _strip_accents(p).lower() for p in INCIDENTAL_QUALIFIER_PAIRS
)


def _count_has_incidental_qualifier(line: str, m: re.Match) -> bool:
    """#12718: true when the COUNT match `m` is immediately followed by an
    `INCIDENTAL_QUALIFIERS` word (or a qualified two-word pair). A count so
    qualified is a sub-claim ("N fichiers neufs : ... (330 lignes)"), not the
    whole-PR perimeter -- and, unlike an antecedent exemption, it overrides a
    diffstat neighbor on the same line. Extracted from _count_is_exempt so the
    two callers (per-count exemption, incidental override) share one predicate.

    #13471 (2 residus) :
      - Accent variants : les deux cotes du match passent par NFD-strip, donc
        'verifié' (hybride, premier e nu / dernier accentue) est reconnu au
        meme titre que 'vérifié' / 'verifie' / 'verifies' (formes deja
        listees). Une nouvelle variante accidentee future sera couverte sans
        nouvelle tranche.
      - 2 mots en OR : le predicat matche si le PREMIER OU le SECOND des deux
        premiers mots est dans `INCIDENTAL_QUALIFIERS`. La condition pre-
        existante (1er mot OU paire exacte `INCIDENTAL_QUALIFIER_PAIRS`)
        attrapait 'audio generes' mais pas 'puis conformes' -- le 2eme mot
        'conformes' est dans `INCIDENTAL_QUALIFIERS` mais le 1er ('puis')
        ne l'est pas, donc le predicat rendait False. Apres le fix, le
        second mot incident est lu comme un standalone."""
    # #13440: le pluriel parenthetique "(s)" est neutralise avant lecture du
    # qualificatif ("fichier(s) verifies" doit lire "verifies").
    after = PLURAL_PAREN.sub(" ", line[m.end():], count=1)
    # Le pattern lit **au plus** les 2 premiers mots ; au-dela, les
    # separateurs (parentheses ouvrantes, backticks, slash) ferment le
    # token. C'est le pattern d'origine (conservé) -- le predicat ne doit
    # **pas** traverser les delimiteurs vers des mots eloignes
    # (anti-regression : '- 1 fichier modifie (`scripts/.../foo.py`, +1/-1)'
    # matchait 'modifie' puis voyait 'scripts' comme 2eme mot, mais 'scripts'
    # EST dans la liste ; il faut rester aveugle derriere la parenthese).
    _WORD_RE = re.compile(
        r"\s+([\wàâäéèêëîïôöùûüçÀÂÄÉÈÊËÎÏÔÖÙÛÜÇ-]+)"
        r"(?:\s+([\wàâäéèêëîïôöùûüçÀÂÄÉÈÊËÎÏÔÖÙÛÜÇ-]+))?"
    )
    mw = _WORD_RE.match(after)
    if not mw:
        return False
    first_nfd = _strip_accents(mw.group(1)).lower()
    if first_nfd in _INCIDENTAL_QUALIFIERS_NFD:
        return True
    if mw.group(2):
        # Paire exacte (close-list, formes specifiques type 'audio generes').
        pair_nfd = f"{first_nfd} {_strip_accents(mw.group(2)).lower()}"
        if pair_nfd in _INCIDENTAL_QUALIFIER_PAIRS_NFD:
            return True
        # #13471 Résidu 2 : 2 mots en OR. Le 2eme mot seul est incident
        # ('puis conformes' -- 'conformes' est dans la liste single-word mais
        # 'puis' ne l'est pas).
        second_nfd = _strip_accents(mw.group(2)).lower()
        if second_nfd in _INCIDENTAL_QUALIFIERS_NFD:
            return True
    return False


def _count_is_provenance_sha(line: str, m: re.Match) -> bool:
    """#16085 cas B: the count relays a PROVENANCE -- "8 fichiers de
    `fe04e1f37`" -- a measurement borrowed from another seat (an earlier
    review's tally, pinned to the tree it measured by its commit sha).
    Relayee, non re-mesuree: the guard's EQUALITY confrontation can never
    validate a borrowed count against this PR's own diff, and blocking on
    it reds a healthy body. The sha needs >= 7 hex chars -- "de `fe04e`"
    or "de `main.yml`" do not fingerprint a commit and stay blocking."""
    after = PLURAL_PAREN.sub(" ", line[m.end():], count=1)
    return bool(_PROVENANCE_SHA_TAIL.match(after))


# #20086 -- prose descriptive chiffree : un compte OUVERT par un verbe de
# CONSTATATION sur la meme ligne decrit ce que l'auteur a LU ou ATTESTE, pas
# le perimetre de la PR. Founder #20076 (body avant correction) : deux
# phrases -- « `life-lean-stats` (exec 12) atteste 4 fichiers (`Life.lean`
# 253, ...) » (les sources que la cellule lit) et « `phase1-files-list`
# (exec 18) atteste ~80 fichiers `.lean` » (idem) -- confrontees aux 7
# fichiers reels de la PR, le garde rougissait une PR saine. Le contournement
# applique alors (« sources » / « modules ») a rendu rc=0 : c'est ce qui
# mesure que la classe etait ouverte.
#
# Liste FERMEE -- jamais elargie a du vocabulaire inconnu (cout FN borne et
# visible, meme doctrine que COUNT_WORDS). Le VERBE est ce qui borne
# l'exemption : sans lui la forme fondatrice reste bloquante.
# Review #20125 : `couvre|couvrent|covers?|lists?` retires -- ce sont des
# verbes de PERIMETRE, et « Cette PR couvre N fichiers » est la phrase la plus
# courante d'un body qui annonce son perimetre : l'exemption la blanchissait.
# Le fondateur #20076 n'utilise que « atteste ».
#
# Verbes de denombrement a l'IMPARFAIT (founder #21154, body avant
# reformulation : « le bandeau du 02/09 comptait 11 fichiers `_REPORT...` a
# trier ») : l'imparfait decrit un etat ANTERIEUR (un inventaire, un bandeau,
# une mesure d'une autre date), jamais le diff courant -- une PR n'annonce pas
# son perimetre au passe. Le present « compte » reste HORS liste : « Cette PR
# compte 3 fichiers » est une annonce de perimetre (meme raison que le retrait
# de `couvre` en review #20125). Asymetrie assumee : le passe anglais
# (`counted`, `listed`) n'est PAS exempte, faute d'instance mesuree ; si la
# classe reparait cote EN, l'ajouter ici avec son fondateur (liste fermee, le
# faux negatif reste du cote bloquant).
DESCRIPTIVE_VERB = re.compile(
    r"\b(?:atteste|attestent|constate|constatent|lit|lisent|"
    r"[ée]num[èe]re|[ée]num[èe]rent|r[ée]cense|r[ée]censent|"
    r"d[ée]nombre|d[ée]nombrent|"
    r"comptait|comptaient|r[ée]censait|r[ée]censaient|"
    r"d[ée]nombrait|d[ée]nombraient|[ée]num[ée]rait|[ée]num[ée]raient|"
    r"listait|listaient|"
    r"attests?|reads?|counts?|enumerates?)\b",
    re.IGNORECASE,
)
# Controle positif exige par l'issue : la forme CANONIQUE de declaration de
# perimetre -- « N fichiers : a, b, c » -- n'est ouverte par aucun verbe et
# reste bloquante. Le deux-points immediat est la garde qui empeche un verbe
# de constatation de blanchir une vraie assertion (« j'atteste 7 fichiers :
# a.py, b.py »), et c'est ce qui separe l'exemption du blanc-seing.
_DESCRIPTIVE_VERB_WINDOW = 80
_PERIMETER_COLON_TAIL = re.compile(r"^\s*:")


def _count_is_descriptive_attestation(line: str, m: re.Match) -> bool:
    """#20086: True when the COUNT match `m` is opened by a CONSTATATION verb
    within the 80 chars before it, and is not the canonical colon-declared
    perimeter form. See DESCRIPTIVE_VERB for the founder measurement."""
    before = line[max(0, m.start() - _DESCRIPTIVE_VERB_WINDOW):m.start()]
    if not DESCRIPTIVE_VERB.search(before):
        return False
    after = PLURAL_PAREN.sub(" ", line[m.end():], count=1)
    return not _PERIMETER_COLON_TAIL.match(after)


def _count_is_exempt(line: str, m: re.Match, ante_context: str = "") -> bool:
    """True when the specific COUNT match `m` on `line` is exempted by the
    per-count filters (zero, threshold citation, locative scan scope,
    negated-diff tail, scan antecedent, reference verb, parenthesized
    antecedent, incidental qualifier). Shared by _count_is_incidental and
    _additive_line_sum (#12103).

    #13335: `ante_context` is the enclosing markdown paragraph above `line`
    (contiguous non-empty lines, blank line = boundary). ONLY the
    MEASUREMENT_ANTECEDENT branch consults it: a soft-wrapped body puts the
    tool antecedent ("Un scan recursif rendait 54 / en accusant 5 fichiers")
    on the line above the count, and a same-line window would amputate the
    exemption of the very thing it looks for -- the verdict would depend on
    where the author pressed Enter, not on what the body asserts. Every other
    branch stays line-scoped: the issue's controls C/D (founder perimeter
    assertion, bare authorial count) carry no measurement antecedent anywhere
    in their paragraph and remain blocking."""
    claimed = int(m.group(1))
    if claimed == 0:
        return True
    before = line[: m.start()].rstrip()
    if COMPARISON_PREFIX.search(before):
        return True
    if LOCATIVE_PREP.search(line):
        return True
    after = PLURAL_PAREN.sub(" ", line[m.end():], count=1)
    if NEGATED_DIFF_TAIL.match(after):
        return True
    if HIT_ANTECEDENT.search(line[: m.start()]):
        return True
    ante_scope = f"{ante_context}\n{line[: m.end()]}" if ante_context else line[: m.end()]
    if MEASUREMENT_ANTECEDENT.search(ante_scope):
        return True
    if SNAPSHOT_ANTECEDENT.search(line[: m.start()]):
        return True
    if REFERENCE_VERB_TAIL.match(after):
        return True
    if _count_is_provenance_sha(line, m):
        return True  # provenance relayee: "8 fichiers de `fe04e1f37`" (#16085)
    if (before.endswith("(") and after.lstrip().startswith(")")
            and PAREN_ANTECEDENT_NUM.search(before[:-1])):
        return True
    if _count_has_incidental_qualifier(line, m):
        return True
    if _count_is_descriptive_attestation(line, m):
        return True  # prose descriptive ouverte par un verbe de constatation (#20086)
    return False


# --- la negation, l'autre PR, la variante de langue -------------------------


# #16162 : deux familles de comptes qui ne sont PAS des pretentions sur le
# perimetre de CETTE PR, mais que COUNT_CLAIM lit comme telles. Fondateurs
# mesures par ai-01 sur deux PRs ouvertes simultanement :
#   - PR #16147 : « Ne convertit pas le notebook en deux fichiers (...) » --
#     une option ECARTEE, lue comme un perimetre de 2 contre une liste de 1.
#   - PR #16157 : « le diff de #16125 (2 fichiers, tests hermetiques ...) »
#     -- le compte decrit le diff d'UNE AUTRE PR, confronte a la liste de 4
#     de #16157.
# Meme famille d'echec que _ONLY_STANDALONE (#11654) et _NEG_PREFIX (#12547)
# sur la branche des marqueurs d'exclusivite : le nombre est present, sa
# force ne l'est pas. Ces predicats ferment la branche voisine des comptes.
_NEG_COUNT_CLOSER = re.compile(r"\b(?:pas|plus|jamais|not|never)\b", re.IGNORECASE)
_NEG_COUNT_OPENER_FR = re.compile(r"\b(?:ne|n')\b", re.IGNORECASE)
# « pas seulement N » / « pas juste N » / « not only N » elargissent
# l'ensemble, ils ne nient pas le compte : pas une negation au sens de ce
# filtre (le compte garde son comportement d'avant #16162, non mesure).
_NEG_COUNT_UNIVERSALITY = re.compile(r"^\s*(?:seulement|juste|que|only)\b", re.IGNORECASE)
# Un separateur de clause entre le closer et le compte rouvre l'assertion :
# « Ce n'est pas le cas : 2 fichiers touches » porte un vrai compte (controle
# FN du fondateur -- le closer nie « le cas », pas le compte qui suit).
_NEG_COUNT_CLAUSE_BREAK = re.compile(r"[:;]")
_PR_NUM_REF = re.compile(r"#\d+")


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


def _count_is_negated(line: str, m: re.Match) -> bool:
    """#16162 : True when the count match `m` sits after a closed negation
    bracket on the same line (« Ne convertit pas le notebook en deux
    fichiers », founder #16147) -- the count names a REJECTED option, the
    opposite of a perimeter claim. FR closers (pas/plus/jamais) need their
    « ne » opener earlier on the line; EN closers (not/never) self-certify.
    Universality phrases (« pas seulement N ») are skipped and a clause
    break (':' ';') between the closer and the count reopens the assertion
    (FN control « Ce n'est pas le cas : 2 fichiers » stays red)."""
    before = line[: m.start()].rsplit("\n", 1)[-1]
    for cm in _NEG_COUNT_CLOSER.finditer(before):
        if _NEG_COUNT_UNIVERSALITY.match(before, cm.end()):
            continue
        if cm.group(0).lower() in ("pas", "plus", "jamais"):
            if not _NEG_COUNT_OPENER_FR.search(before[: cm.start()]):
                continue
        run_up = before[cm.end():]
        if _NEG_COUNT_CLAUSE_BREAK.search(run_up):
            continue
        if len(run_up) <= 60:
            return True
    return False


def _count_is_other_pr(line: str, m: re.Match) -> bool:
    """#16162 : True when the count sits inside a parenthetical span whose
    opening '(' follows a #PR reference within ~20 chars (« le diff de
    #16125 (2 fichiers, ...) », founder #16157) -- the count measures
    ANOTHER PR's diff, not this one. Parenthetical shape only: « 1 fichier
    (cf. #16062) » or « Merge de #N : 2 fichiers » carry their count OUTSIDE
    the parens and stay confrontable (FN controls). The imparfait variant
    (« la PR precedente touchait 3 fichiers ») is already Forme 5
    (PAST_REFERENCE, #11790) at the routing level."""
    depth = 0
    open_pos = -1
    for i in range(m.start() - 1, -1, -1):
        ch = line[i]
        if ch == "\n":
            break  # the parenthetical shape is a same-line notation
        if ch == ")":
            depth += 1
        elif ch == "(":
            if depth == 0:
                open_pos = i
                break
            depth -= 1
    if open_pos < 0:
        return False
    refs = list(_PR_NUM_REF.finditer(line[:open_pos].rsplit("\n", 1)[-1]))
    if not refs:
        return False
    return open_pos - refs[-1].end() <= 20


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
    r"\b(?:touche|to[uû]che|toucher|touchez|touched|touches|touch)\s+(\d+)",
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
        int(m.group(1))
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
                if int(mm.group(1)) != 0
                and not _count_in_citation(scan_target, mm)
                and not _count_is_range_enum(scan_target, mm)
                and not _count_is_out_of_scope_annotation(scan_target, mm)
                and not _count_is_negated(scan_target, mm)
                and not _count_is_other_pr(scan_target, mm)
                and not _count_is_language_variant_reference(scan_target, mm, files)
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
        claimed = int(count_claim.group(1))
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
