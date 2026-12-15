#!/usr/bin/env python3
"""La COUCHE DE BALAYAGE d'une cellule markdown, en fonctions PURES.

`scripts/notebook_tools/detect_markdown_rendering.py` (l'organe) garde ce qui
parle au monde : la lecture des carnets, le parcours du dépôt, le registre de
la baseline, les messages de réparation et la ligne de commande.

Ce module garde ce qui se DÉCIDE : ce qu'une cellule markdown REND, et ce
qu'elle rend MAL. Trois fonctions de surface :

* `scan_cell` -- le balayage complet d'une cellule : la liste des constats
  (règle, sévérité, message, preuve, hash de contenu) ;
* `_is_yaml_block_open_no_close` -- la cellule ouvre-t-elle un bloc YAML sans
  jamais le refermer ;
* `_unclosed_bold_cell` -- le premier paragraphe au nombre impair de `**`.

Le module est PUR : ni réseau, ni disque, ni horloge, ni journal, ni import de
l'organe -- il reçoit du texte ou des structures déjà lues et rend des
structures. Un test le vérifie sur son ARBRE SYNTAXTIQUE (liste blanche
d'imports, témoin négatif).

Aucun import de l'organe : les primitives dont le balayage a besoin (les
motifs, la table des sévérités, le hash de cellule) vivent ici, dans la
couche pure. L'organe les RÉ-EXPORTE -- `scan_cell`,
`_is_yaml_block_open_no_close`, `_unclosed_bold_cell` et quelques aides --
pour que les scripts du dépôt qui importent l'organe (`fix_hint_headings`,
`fix_math_delims`, les suites de test) retrouvent les mêmes noms dans son
espace de noms, comme avant.

Le module propose, il ne fait pas autorité : il ne rend AUCUN code de sortie,
ne lit AUCUN carnet et ne dépend d'aucun état du dépôt.
"""
from __future__ import annotations

import hashlib
import re


# --------------------------------------------------------------------------
# Les sévérités des règles
# --------------------------------------------------------------------------
ERROR = "error"


WARN = "warn"


RULE_SEVERITY = {
    "frontmatter_supersize": ERROR,
    "frontmatter_rawyaml": ERROR,
    "yaml_block_open_no_close": ERROR,
    "setext_oversized": ERROR,
    # Reste WARN : la regle matche aussi des titres de section LEGITIMES.
    # `### Indices` dans QC-Py-02-Platform-Fundamentals-Python est une vraie section
    # (Principe / Objectif / Indices), pas un commentaire fuite -- la promouvoir
    # rougirait du contenu sain. Mesure du 2026-08-21 : 3 des 9 hits hors
    # baseline sont de cette forme.
    "oversized_hint": WARN,
    # #12109 : ERROR (bloquant). Un titre ATX imbrique dans une puce ou une
    # citation (`- # Indice : ...`) n'a aucun usage legitime -- il rend un <h1>
    # A L'INTERIEUR d'une puce. Mesure du 2026-08-21 sur le rendu GitHub de
    # QC-Py-26 (getComputedStyle, iframe notebooks.githubusercontent.com) :
    # 6 titres a `29.0304px`, la plus grosse police de la page, pour des
    # commentaires Python d'exercice -- alors que le meme notebook ecrit
    # ailleurs la forme saine `- \`# Indice\` : ...`.
    #
    # Cout de la promotion, mesure avant de la faire : 298 hits corpus dont
    # 289 deja baselines ; 6 vivants sur 2 notebooks, reparees dans la meme PR.
    # Le cliquet est delta (ligne ~1009 : `new_findings`), donc la dette
    # historique reste grandfathered.
    #
    # La promotion etait deja identifiee comme necessaire dans l'en-tete de
    # `.github/workflows/markdown-rendering-guard.yml` ("tracked follow-up on
    # #3966") -- et #3966 a ete FERMEE sans que le suivi soit fait. C'est ce
    # trou qui a laisse passer #12009.
    "heading_in_list": ERROR,
    # #23306: ERROR (bloquant). Un titre de marqueur d'exercice NU (`# Indice :
    # ...`, hors de tout conteneur) n'a pas plus d'usage legitime que sa forme
    # imbriquee promue par #12109 : il rend un <h1> a la plus grosse police de
    # la page pour un commentaire Python recopie.
    #
    # C'est la classe que le fixer `fix_hint_headings.py` repare depuis #22477
    # (forme nue). `oversized_hint` en couvre une PARTIE seulement, et ne peut
    # pas etre elargie : sa liste de mots est `indice|astuce|hint`, et il tire
    # des h1-h3 -- or les marqueurs `Etape`/`Step`/`Solution`/`Note`/`TODO`
    # apparaissent legitimement en h3 comme titres de section (`### Solution :
    # Plugins`). Le discriminant qui les separe est celui du fixer : **h1** ET
    # un **deux-points**. Une regle qui encode ce discriminant existe donc pour
    # ce qu'`oversized_hint` ne peut pas dire, pas pour doubler son compte.
    #
    # Mesure du 2026-10-29 sur `main` -- et le piege qu'elle portait. Le compte
    # brut du fixer (`--scan`, 1701 carnets) rend 141 titres nus dans 17
    # carnets ; **130 de ces 141 sont DANS un bloc de code** (`# Etape 1 :` en
    # commentaire Python d'un squelette d'exercice), donc du code legitime. Le
    # vrai compte hors fence est de **11 occurrences dans 4 cellules / 2
    # carnets**, et 3 de ces 4 cellules sont deja routees vers le meme fixer par
    # `oversized_hint` (elles portent une ligne `# Indice` que `_HINT_RE` voit).
    # La « croissance 49 -> 141 » qui motivait la regle etait donc de la
    # croissance de COMMENTAIRES DANS LES FENCES : la classe mesurable ne croit
    # pas de la facon qu'on croyait. Voir aussi le defaut jumeau corrige dans le
    # fixer (il n'etait pas fence-aware : `--apply` sur le corpus reecrivait ces
    # 130 commentaires de code en prose backtickee).
    "naked_marker_heading": ERROR,
    # #12112: WARN-first -- the class is measured at 16 cells corpus-wide; the
    # drift gate on new hits is the issue's acceptance. A stray '**' is a
    # cosmetic rendering defect, not a page-breaking one (unlike the ERRORs).
    "unclosed_bold": WARN,
    "source_list_missing_newlines": ERROR,
    # #12363: ERROR (bloquant) -- the corpus measure is 0 hits repo-wide on
    # 2026-08-25 (903 total findings across the other 4 rules, none of them
    # broken-words). A pure ratchet: the rule is the INVERSE of
    # source_list_missing_newlines (a repair that re-splits a list may cut a
    # word mid-word, invisible on render but breaking segment-by-segment
    # consumers). Count 0 + delta-vs-baseline --check = only NEW violations
    # block, which is exactly the cliquet the issue asks for ("la prochaine
    # tranche ne puisse pas l'introduire sans rougir").
    "source_list_broken_words": ERROR,
    # #16221: ERROR (bloquant) -- a markdown cell whose source
    # line starts with 4-space + JSON-quote opener and ends with the JSON-quote
    # closer + optional comma + optional newline is a repr-quoted Python-list
    # entry (a string from a JSON-dumped nbformat `source`). Such a line is a
    # SINGLE-LINE representation of what should be NORMAL MARKDOWN PROSE: pasted
    # verbatim into a markdown cell, the line renders as a literal escaped
    # JSON-encoded string ("# 4.2e -- section heading\\n") instead of an H2
    # heading + a paragraph. (the guard was a faux
    # negatif on this class -- the cell LOOKS fine structurally).
    "repr_quoted_source_entries": ERROR,
    # #17005: ERROR (bloquant) -- ligne de continuation de puce/blockquote
    # (indentee 2+ espaces) commencant par "#" + non-espace : le renderer
    # Jupyter la traite comme un atx heading (Jupyter / VSCode / nbviewer
    # sont NON-CommonMark-strict sur ce point : CommonMark refuse ce format,
    # les renderers l'acceptent et le rendent comme heading). Fondeur :
    # PR #16888 cell-015 (avant-fix commit c34d5e88d, apres-fix la cellule
    # a ete rewrap, base e17f600a). Le pattern est disjoint de _HEADING_RE
    # (qui exige un espace apres le "#", donc catch deja les "  ## Heading"
    # indente ou pas) et de _CONTAINER_HEADING_RE (qui exige un marqueur
    # de conteneur "-"/"*"/"+"/"1."/">" sur la MEME ligne que le "#",
    # donc catch deja les "- # Indice", "1. # Heading" etc.). Classe de
    # pattern : ligne de CONTINUATION de puce (2+ espaces d'indentation
    # sans marqueur de conteneur) qui commence par "#" + non-espace
    # (reference d'issue "#15520", mot "#libelle" etc.). ERROR parce que
    # le rendu est incoherent avec la prose que la ligne veut dire.
    "heading_continuation": ERROR,
    # #17874: ERROR (bloquant) -- prose line glued to a table row: a pipe-free
    # prose line with no block marker directly following a `|...|` row is
    # absorbed into the table by the GFM renderer (the note stops rendering as
    # a paragraph). Positive control: #17812 intermediate commit 5b4bab9981
    # cell 11 (l.10 table / l.11 note), verified firing. Corpus FP pass
    # 2026-09-26: 9 raw hits -> 0 after two spec-grounded refinements (block
    # openers break the table per GFM; pipe-free rows continue it; a
    # leading-AND-trailing pipe row is required as anchor, killing the
    # `|a_eff|^T` math-notation FP of ICT-Dissociation cell 19). Count 0 +
    # delta-vs-baseline = pure ratchet, only NEW violations block -- the exact
    # #12363 promotion precedent (source_list_broken_words, 0 hits -> ERROR).
    "table_adjacent_prose": ERROR,
    # #12064: ERROR (bloquant) -- the corpus measure is 1 hit / 20,576 markdown
    # cells (the true positive (A) PT_11 cell 5), reproduced by this lane. That
    # precision is what buys blocking status; a wider pattern set would need
    # its own FP re-measure first ([[handrolled-pattern-set-undercounts-silently]]
    # cuts both ways: widening silently under- AND over-counts).
    "code_stmt_in_markdown": ERROR,
    # #12110: WARN-first -- 14 occurrences mesurées sur 7 notebooks avant la
    # vague de réparation (4 PRs mergées par po-2023/po-2024/po-2025), 3 cas (B)
    # légitimement marqués (terme technique "蒸馏" / nom produit "海螺3"). Le
    # WARN d'abord suit la discipline #12107 (heading_in_list) et #12112
    # (unclosed_bold): promouvoir ERROR seulement après mesure du taux de FP
    # sur le corpus, jamais a priori.
    "cjk_in_prose": WARN,
    # #17380: ERROR (bloquant) -- un delimiteur inline \( ... \) hors code span
    # ne rend NULLE PART par defaut : le tex2jax de MathJax 2 (export nbconvert
    # classique) ne le typesette pas (mesure Playwright sur IIT-06 avant fix :
    # seul le $$ central rendait), et les configs MathJax 3 de JupyterLab/VS
    # Code ne declarent que $ et $$. Le LaTeX inline reste du texte brut dans
    # les DEUX familles de visionneuses. Hors code (fence/span), \( n'a AUCUNE
    # signification markdown legitime -- le precedent de promotion est
    # heading_continuation (#17005) : "ERROR parce que le rendu est incoherent
    # avec la prose que la ligne veut dire". Mesure corpus 2026-09-22 : 10 hits
    # sur 4 notebooks (IIT-01 7, GameTheory-15e 1, MGS-07d 1, Sudoku-05 1) --
    # tranche reparee dans la meme PR par fix_math_delims.py (controle
    # differentiel sur IIT-06 : 118 conversions, byte-identique au commit
    # manuel 5242d81907 au texte joint). La borne est l'OUVREUR : un \( hors
    # code est un defaut ferme ou non, un \) isole ne l'est pas. Un bornage
    # PAIRE avait d'abord ete pose apres le faux positif Sudoku-05
    # (« (/ ou \\) selon l'OS », prose Windows, aucun \( ouvrant) -- il fermait
    # le faux positif en ouvrant un faux NEGATIF sur les \( non fermes, que
    # seul l'ouvreur ferme (detail et delta corpus en tete de _MATH_PAREN_RE).
    # \[ ... \] (display) EST typesette par les deux defauts : hors classe de
    # defaut, volontairement non detecte.
    "math_paren_delims": ERROR,
    # #17380: WARN-first -- une macro LaTeX nue (backslash + lettres) hors
    # tout span math rend en texte brut partout. Mesure corpus 2026-09-22 :
    # 40 hits sur 30 notebooks a l'ouverture, 32 sur 28 apres la tranche ERROR
    # -- les 3 macros d'IIT-01 sont passees DANS un span $...$ avec la forme
    # echappee, confirmation independante que la conversion est juste.
    # FP mesures dans l'echantillon : sequences
    # code-like en prose nue (xt1\n xt2\n, \dev\...\scripts). Discipline
    # #12107/#12110/#12112 : promouvoir ERROR seulement apres mesure du taux
    # de FP, jamais a priori.
    "math_bare_macro": WARN,
    # #17380: WARN-first -- compte de $ impair par cellule apres retrait des
    # paires $$, des spans $...$ et des echappements \$ : au moins un
    # delimiteur inline ne se ferme pas et le LaTeX suivant fuit hors span.
    # Mesure corpus 2026-09-22 : 239 hits sur 95 notebooks, domines par de
    # VRAIS math non fermes (\min(2,3) - r = 0 ... (2,2) r > 1$) ; FP assumes :
    # la monnaie en prose ("~100 $", "$1,139,577.97"). WARN, jamais bloquant,
    # pour cette raison.
    "math_odd_dollars": WARN,
}


# --------------------------------------------------------------------------
# Les motifs du balayage
# --------------------------------------------------------------------------
# a line that is *only* dashes/equals of length >= 3 (setext underline / thematic break)
_SETEXT_RE = re.compile(r"^\s{0,3}(-{3,}|={3,})\s*$")


# a thematic-break line (*, -, _) -- a BLOCK boundary in CommonMark, so it is
# never part of a paragraph and its stars must not count toward emphasis.
# Used by the unclosed_bold rule (#12112); the spaced forms (- - -, * * *)
# fall through to _LIST_ITEM_RE, which is also a block boundary.
_THEMATIC_BREAK_RE = re.compile(r"^\s{0,3}(?:\*{3,}|-{3,}|_{3,})\s*$")


# a list-item start (CommonMark: 1-9 digits + . or ) + space, or a bullet).
# Each item is its own paragraph, so a stray '**' cannot be balanced away by
# the next item's stars (#12112).
_LIST_ITEM_RE = re.compile(r"^\s{0,3}(?:[-*+]|\d{1,9}[.)])\s+")


# a fenced-code marker: >=3 backticks OR tildes, optionally indented up to 3 spaces.
# A ``` / ~~~ block renders its content VERBATIM, so a `---`/`===` line inside it is
# literal text (ASCII art, a cryptarithme divider, a box-drawing rule) — NOT a setext
# underline. Without fence-awareness the setext rules flagged ~11 such cells as
# `setext_oversized` false positives (CSP cryptarithmes, Sudoku grids, Mermaid-ish
# boxes). See PR follow-up to #8392 (same precision vein, different FP family).
_FENCE_RE = re.compile(r"^\s{0,3}(`{3,}|~{3,})")


# blockquote prefix (up to 3 nestings, optional space after '>'): a fence can
# live INSIDE a blockquote (`> ```bash` ... `> ````) and its content still
# renders verbatim -- CommonMark keeps the fenced block within the quote.
# _FENCE_RE alone is blind to the prefix, so `_inside_fence_lines` strips it
# before matching (Search-10-SymbolicAutomata-Python c23: `> # Windows` bash comments
# inside a blockquoted fence were flagged heading_in_list, a scanner FP).
_BQ_PREFIX_RE = re.compile(r"^\s{0,3}(?:>\s?){1,3}")


_YAML_KV_RE = re.compile(r"^\s*[A-Za-z_][\w .\-]*:\s?(\S.*)?$")


# exercise-hint keywords, word-boundary. Deliberately NOT "note"/"remarque"
# (those are legitimate section headings, not the oversized-hint defect).
_HINT_RE = re.compile(r"\b(indice|indices|astuce|astuces|hint|hints)\b", re.IGNORECASE)


_HEADING_RE = re.compile(r"^\s{0,3}(#{1,6})\s+(.*)$")


# Heading nested in a list item / blockquote (`- # Indice : ...`, `> # Note`,
# `1. # Astuce`, up to 3 container markers, each optionally indented). Same
# in-list blind spot as scan_md_hierarchy.py's `^`-anchored HEADING_RE: CommonMark
# renders these as real H1-H6 (giant font) while the anchored regex never sees
# them -- 1325 pre-existing hits corpus-wide, incl. the 6 unflagged ones of PR
# #11823. WARN (parity with oversized_hint): the class pre-dates the rule, the
# drift gate on new hits is #11829 sous-issue #2. See #11829.
_CONTAINER_HEADING_RE = re.compile(
    r"^(?:[ \t]*(?:[-*+]|\d+[.)]|>)[ \t]+){1,3}(#{1,6})\s+(.*\S)\s*$")


# #17005: continuation line of a list item / blockquote (2+ spaces indent, NO
# container marker on the same line) starting with "#" + non-space character.
# CommonMark refuses this as a heading (the indent is too deep, no container
# opener), but Jupyter / VSCode / nbviewer all render it as a giant H1-H6 --
# the same renderer gap as `_CONTAINER_HEADING_RE` (#11829), on a continuation
# line instead of an opener line. Disjoint of both `_HEADING_RE` (which
# requires a space after the "#") and `_CONTAINER_HEADING_RE` (which requires
# a `-`/`*`/`+`/`1.`/`>` on the same line). Fondeur: PR #16888 cell-015
# (base e17f600a, fix c34d5e88d rewrapped the cell to drop the indent).
_CONTINUATION_HEADING_RE = re.compile(r"^\s{2,}(#{1,6})[^\s#]")


# #23306 -- a NAKED exercise-marker heading: `# Indice : ...`, `# Etape 2 : ...`,
# `# TODO: ...` at column 0, outside any container. CommonMark renders it as a
# real <h1> (the largest font of the page) for what is a Python comment pasted
# into a markdown cell -- the same defect as `heading_in_list` (#12109), one
# level up: the container is not a bullet, it is absent.
#
# The predicate is DELIBERATELY the fixer's (`fix_hint_headings._fix_naked`),
# character for character -- three discriminants, and each was measured:
#
#  1. `^#\s+` -- h1 ONLY, at column 0. `### Indices` and `## Etape 2` are
#     legitimate sections: measure of 2026-10-25 on the corpus, all 20 h2-h4
#     candidates are real sections, and backticking one turns a section into a
#     code line -- a rendering regression, not a repair.
#  2. the marker whitelist -- the colon alone is not enough (`# Introduction :
#     vue d'ensemble` is a section). The list is the fixer's, so the rule can
#     never fire where the repair command cannot act.
#  3. `:` after the marker (and an optional number) -- separates `# Indice : X`
#     (marker + body) from a bare marker heading.
#
# A rule broader than its fixer is the anti-pattern this pairing avoids: it
# would signal cells no command can repair (cf RULE_REPAIR's doctrine).
_NAKED_MARKER_HEADING_RE = re.compile(
    r"^#\s+(Indice|Indices|Astuce|Hint|TODO|Note|Etape|Étape|Step|Solution)"
    r"(?:\s+\d+)?\s*:",
    re.IGNORECASE,
)


# #12110 -- a CJK (Chinese-Japanese-Korean) character in a markdown cell whose
# source is otherwise French prose. The defect pattern: a model-generated cell
# wrote a word in CJK in the middle of a French sentence, e.g.
# ``plus均匀isée`` (= "plus uniforme") or ``est刻意ée`` (= "est construite").
# These are prose defects, not data: the CJK word is meant to be French but the
# model slipped, leaving a token that no francophone reader can decode.
#
# Pattern covers the four CJK blocks observed in the inventory of #12110:
# hiragana (U+3040-309F), katakana (U+30A0-30FF), CJK Unified Ideographs
# (U+4E00-9FFF), Hangul Syllables (U+AC00-D7A3). CJK Compatibility Ideographs
# (U+F900-FAFF), Extension A (U+3400-4DBF), and the kana supplement
# (U+1B00-1BFF / U+1F200-1F2FF) are deliberately OMITTED -- the corpus has not
# produced a defect in those blocks, and a pattern set that grows past its
# observed forms is the second-order FN risk
# ([[handrolled-pattern-set-undercounts-silently]] cuts both ways).
_CJK_RE = re.compile(r"[぀-ゟ゠-ヿ㐀-䶿一-鿿가-힯]")


# #12064 -- a bare code-statement line in a markdown cell. A stub MOVED from a
# code cell into markdown renders as prose (not code), is invisible to
# count_exercises.py (it counts code cells), and to the H.3 pre-commit (a
# markdown cell has neither execution_count nor outputs to fail on) -- the
# move doesn't satisfy H.3, it makes H.3 inapplicable. Observed on PR #11952
# cells 15/17/19 (Console.WriteLine exercise stubs) and on main as PT_11
# cell 5 (a Papermill `parameters` anchor that never executes, contradicting
# the executed cell 4). The leading `(?: {0,3})` is load-bearing: a block
# indented 4+ spaces is a legitimate markdown indented-code block and must
# NOT match (measured: excluding it drops corpus noise by ~3x -- 3 hits
# become 1). Pattern set deliberately narrow (8 forms, the observed class);
# widening requires re-measuring FPs with new positive controls.
_STMT_LINE_RE = re.compile(
    r"^(?: {0,3})("
    r"Console\.WriteLine\(|print\(|return\s+\S|import\s+\w|"
    r"using\s+\w+;|def\s+\w+\(|var\s+\w+\s*=|#r\s+\"nuget)"
)


# #17380 -- delimiteur inline math \( ... \) dans une cellule markdown. Mesure
# Playwright avant/apres sur IIT-06 (commit 5242d81907) : le tex2jax par defaut
# de MathJax 2 (export HTML nbconvert classique) ne typesette PAS \( \), et les
# configs MathJax 3 de JupyterLab / VS Code ne declarent que $ et $$ -- le
# LaTeX inline rend en texte brut dans les deux familles. \[ ... \] (display)
# EST typesette par les deux defauts et n'est volontairement PAS detecte.
# La borne est l'OUVREUR, pas la paire -- et c'est le resultat de trois etats
# successifs, tous mesures le 2026-09-22 sur cette PR :
#
#   1. `\\[()]` (forme d'origine) : flaguait tout `\(` **et** tout `\)`. Faux
#      POSITIF fondeur : « les separateurs (/ ou \\) selon l'OS » (Sudoku-05
#      cell 5) porte un backslash litteral + une VRAIE parenthese de prose, et
#      etait bloque a vie par une regle que le fixer ne pouvait pas convertir.
#   2. la PAIRE `\\\([^\n$]*?\\\)` : ferme le faux positif, mais introduit un
#      faux NEGATIF -- un `\(` **non ferme** ne rend pas moins en texte brut
#      qu'une paire, et devenait invisible a la seule regle ERROR des maths
#      (delta corpus mesure : 0 cellule aujourd'hui, donc latent, jamais
#      silencieusement faux le jour ou il apparait).
#   3. l'OUVREUR seul, ci-dessous : un `\(` hors code n'a aucune signification
#      markdown legitime, ferme ou non -- c'est l'argument meme qui fonde la
#      severite ERROR. Un `\)` isole reste ignore, donc le faux positif
#      fondateur reste ferme : la classe `\(` est un SURENSEMBLE de la paire,
#      et l'ecart entre les deux est mesure a 0 sur le corpus.
# Le backslash de tete est litteral : `\\\(` matche `\(` et la forme ECHAPPEE
# `\\(` (le match demarre au second backslash).
_MATH_PAREN_RE = re.compile(r"\\\(")


# Une macro LaTeX nue (backslash + lettres) hors de tout span math : rien ne
# typesette la prose hors delimiteurs, elle rend en texte brut. Le motif
# exige au moins une lettre apres l'antislash : `\\` (saut de table) et
# `\$` (dollar echappe) ne sont pas des macros et ne tirent pas.
_MATH_MACRO_RE = re.compile(r"\\[A-Za-z]+")


# Decomposition du texte de prose pour les regles math : on retire d'abord les
# echappements \$, puis les blocs display $$...$$ (ils peuvent s'etendre sur
# plusieurs lignes -- d'ou re.S), puis les spans inline $...$ (bornes sur une
# seule ligne : `[^$\n]` empeche un $ orphelin d'avaler la cellule entiere).
_DISPLAY_MATH_RE = re.compile(r"\$\$.*?\$\$", re.S)


_INLINE_MATH_RE = re.compile(r"\$[^$\n]+\$")


_ESCAPED_DOLLAR_RE = re.compile(r"\\\$")


# single-element newline-stripping artifact: a markdown cell whose `source` is a
# one-element list whose string has 0 '\n', starts with an ATX heading, and is long.
# A real ATX heading is a short single line; 80+ chars / no '\n' / heading-start =
# heading + body content glued (all newlines lost into one string). See #10397
# single-element case, exemplar PR #10399.
_COLLAPSED_HEADING_START_RE = re.compile(r"^\s{0,3}#{1,6}\s+\S")


_COLLAPSED_SINGLE_MIN_LEN = 80


# #16221: a repr-quoted source entry -- a single source-list
# element of the JSON-dumped nbformat form `    "content\\n",`. Cell-renders
# literally as escaped JSON (`"# 4.2e -- section heading\n",`) instead of as
# proper markdown heading + paragraph. The signature is:
#   4-space indent + SINGLE JSON-quote opener (not """ triple-quote)
#   + content (with optional JSON-escapes like \\n, \\", \\\\)
#   + last-char-or-escape (non-quote, non-backslash, non-sentence-end char,
#     OR a 2-char escape pair like \\n)
#   + JSON-quote closer
#   + optional comma (list separator)
#   + optional newline
#   + END-OF-LINE.
# Length floor: 20 chars (real repr-quoted entries are typically 30-200 chars;
# a 5-char "string" entry is too short to be reliable). Excludes legitimate
# config lines / blockquotes ending with sentence-end punctuation (. ! ?),
# Python triple-quotes, JSON-like dict literals, and prose containing
# quoted phrases mid-line.
_REPR_QUOTED_ENTRY_RE = re.compile(
    r'^    "'                                  # 4-space + SINGLE JSON opener
    r'(?:[^"\\]|\\.)*'                          # content body with optional JSON-escapes
    r'(?:[^"\\.!?]|\\.)'                        # last char or escape pair: non-sentence-end
    r'",?\n?$'                                  # JSON closer + optional , + optional newline + end
)


_REPR_QUOTED_ENTRY_MIN_LEN = 20


# --------------------------------------------------------------------------
# Les aides de balayage
# --------------------------------------------------------------------------
def _math_prose_text(lines, fenced: set[int]) -> str:
    r"""Texte hors fences et hors code spans, pour les regles math (#17380).

    Les fences rendent verbatim (exclusion commune aux autres regles
    fence-aware) ; les code spans inline portent leur propre contenu literal
    (`\(` dans un backtick est un exemple affiche, pas un defaut -- la
    separation exacte du cas fondateur IIT-06, ou les cellules saines
    montraient le delimiteur entre backticks pour l'EXPLIQUER).
    """
    return "\n".join(
        _strip_inline_code(ln) for idx, ln in enumerate(lines) if idx not in fenced
    )


def _is_repr_quoted_entry(line: str) -> bool:
    """True if `line` is a repr-quoted JSON-encoded source-list entry (#16221).

    A line is repr-quoted when it appears as the literal JSON-dumped
    representation of a string-list element (the kind produced by
    `python -c "import json; print(json.dumps(['...']))"` or by reading the
    nbformat `source` field of a notebook cell into Python's `repr`). Such
    lines render as **literal escaped text** ("\\n", "\\"", etc.) instead of
    as markdown -- a paragraph that should be an H2 + body comes out as a
    one-line JSON-encoded blob.

    Legitimate markdown that starts with 4-space + quote -- Python
    triple-quoted docstrings, JSON-like config lines in narrative markdown,
    short model identifiers -- is excluded by the combination of:
      - single quote opener (not a Python triple-quoted string opener)
      - structural closer (quote + comma, or quote + newline, at end-of-line)
      - non-sentence-punctuation char just before the closer
      - minimum length 20
    """
    if len(line) < _REPR_QUOTED_ENTRY_MIN_LEN:
        return False
    return bool(_REPR_QUOTED_ENTRY_RE.match(line))


def _repr_quoted_entries(lines, fenced: set[int]) -> list[tuple[int, str]]:
    """Return [(line_index, line)] for each repr-quoted entry in non-fenced lines.

    `fenced` is the set of line indices belonging to a fenced code block (which
    render verbatim -- a `    "..."` line inside a ```python fence is a
    legitimate example, not a defect). Returns the list in document order.
    """
    hits = []
    for idx, ln in enumerate(lines):
        if idx in fenced:
            continue
        if _is_repr_quoted_entry(ln):
            hits.append((idx, ln.rstrip("\n")))
    return hits


def _as_text(source) -> str:
    if isinstance(source, list):
        return "".join(source)
    return source or ""


def _nonblank(lines):
    return [ln for ln in lines if ln.strip() != ""]


def _broken_words_in_list(src: list[str]) -> str | None:
    """First consecutive pair whose join splits a word mid-word (#12363).

    The INVERSE of the missing-newlines artifact: a repair that re-splits a
    markdown list may cut a word in half, leaving the two halves on adjacent
    segments. GitHub re-joins them on render (so it looks correct) but any
    segment-by-segment consumer (diff, translation, twin-parity content-SHA,
    pedagogical grep) sees the word broken. Detected when a segment does NOT
    end with '\\n', ends with a letter, and the next segment starts with a
    letter -- the boundary recreates the word with nothing between.

    Returns a quote of the offending pair, or None. A segment ending with '\\n'
    is a normal line break and is never flagged; a segment ending with space
    followed by a letter is a legit join (space preserved) and is not flagged.
    """
    for a, b in zip(src, src[1:]):
        if not a or not b:
            continue
        if a.endswith("\n"):
            continue
        if a[-1].isalpha() and b[0].isalpha():
            return f"{a!r} + {b!r}"
    return None


def _cell_hash(rule: str, text: str) -> str:
    """Content-stable key: (rule, normalized-source) so it survives cell reordering."""
    norm = "\n".join(ln.rstrip() for ln in text.strip().splitlines())
    return hashlib.sha1(f"{rule}\0{norm}".encode("utf-8")).hexdigest()[:16]


def _is_frontmatter_block(lines) -> bool:
    """True if the cell is a `---\\n ... \\n---` YAML frontmatter block.

    Requires (a) the leading non-blank line is ``---``, (b) a later non-blank line
    is also ``---``, and (c) the line *immediately* after the opening fence is
    non-blank. Condition (c) distinguishes real YAML frontmatter (content starts
    right after ``---``) from a thematic-break section divider (``---\\n\\n### H``),
    which is legitimate markdown and must NOT be flagged. Without (c), any prose
    section sandwiched between two ``---`` hr lines with two colon-bearing phrases
    (e.g. FR prose ``affiche :``) was misclassified as ``frontmatter_rawyaml``.
    """
    nz = _nonblank(lines)
    if not nz:
        return False
    if nz[0].strip() != "---":
        return False
    if not any(ln.strip() == "---" for ln in nz[1:]):
        return False
    # Locate the opening fence in the raw lines; the very next raw line must carry
    # content (YAML frontmatter never has a blank line right after the opening ---).
    for i, ln in enumerate(lines):
        if ln.strip() == "---":
            if i + 1 >= len(lines) or lines[i + 1].strip() == "":
                return False
            break
    return True


def _inside_fence_lines(lines) -> set[int]:
    """Indices of lines that fall INSIDE a fenced-code block (verbatim, non-rendered).

    CommonMark fenced code: a marker line of >=3 backticks or tildes (indent <=3)
    opens a block; a later marker line of the SAME fence char with length >= the
    opening closes it. Lines strictly between the two markers (exclusive of both) are
    "inside" and render verbatim — so any ``---``/``===`` there is literal text, never a
    setext underline. Backtick and tilde fences are independent: a tilde line never
    closes a backtick block (and vice-versa). An unclosed fence leaves every subsequent
    line inside (defensive: prefer a false-negative on setext over a false-positive).
    Fence markers may carry a blockquote prefix (``> ```bash``): the prefix is
    stripped before matching, so blockquoted fences bound their verbatim content
    exactly like plain ones.
    """
    inside: set[int] = set()
    in_fence = False
    fence_char = None
    fence_len = 0
    for i, ln in enumerate(lines):
        m = _FENCE_RE.match(_BQ_PREFIX_RE.sub("", ln, count=1))
        if m:
            marker = m.group(1)
            ch, ln_len = marker[0], len(marker)
            if not in_fence:
                in_fence, fence_char, fence_len = True, ch, ln_len
                continue  # opening marker line itself is NOT inside
            elif ch == fence_char and ln_len >= fence_len:
                in_fence, fence_char, fence_len = False, None, 0
                continue  # closing marker line is NOT inside
            # a fence marker of the *other* char inside an open block is literal text
        if in_fence:
            inside.add(i)
    return inside


def _frontmatter_supersizes(lines, fenced: set[int] | None = None) -> bool:
    """A setext underline whose IMMEDIATELY-preceding line is text -> oversized H2.

    CommonMark: a setext heading underline must be on the line directly after the
    paragraph. A blank line before ``---`` makes it a thematic break (``<hr>``), which
    renders fine — so we require ``lines[j-1]`` to be non-blank, no blank-skipping.
    ``fenced`` carries the code-fence line indices (see ``_inside_fence_lines``): a
    ``---``/``===`` line inside a verbatim code block is literal text, not a setext
    underline, so it is skipped.
    """
    fenced = fenced or set()
    for j in range(1, len(lines)):
        if j in fenced:
            continue
        if _SETEXT_RE.match(lines[j]):
            prev = lines[j - 1].strip()
            if prev and prev != "---" and not prev.startswith("#") and not _SETEXT_RE.match(lines[j - 1]):
                return True
    return False


def _looks_like_prose(text: str) -> bool:
    """Heuristic: multi-line, or long, or sentence-punctuated — not a legit short title."""
    t = text.strip()
    if "\n" in t:
        return True
    if len(t) > 60:
        return True
    # a real title rarely ends with a period / contains multiple sentences
    return t.count(".") >= 1 and len(t.split()) >= 8


def _strip_inline_code(text: str) -> str:
    """Drop inline code spans (paired backtick runs) so their content is not counted.

    CommonMark: an inline code span is a run of N backticks, matching content, and a
    closing run of N backticks; an UNCLOSED run extends to the end of the paragraph.
    The toggle mirrors that: a backtick run flips in/out of code, and an odd number of
    runs leaves the tail in code (its '**' are literal, never emphasis delimiters).
    """
    out: list[str] = []
    in_code = False
    i, n = 0, len(text)
    while i < n:
        if text[i] == "`":
            j = i
            while j < n and text[j] == "`":
                j += 1
            in_code = not in_code
            i = j
        else:
            if not in_code:
                out.append(text[i])
            i += 1
    return "".join(out)


# --------------------------------------------------------------------------
# Les trois fonctions de surface
# --------------------------------------------------------------------------
def _is_yaml_block_open_no_close(lines, fenced: set[int]) -> bool:
    """True if the cell opens a YAML frontmatter block but never closes it.

    A markdown cell whose first non-blank line is exactly ``---`` (and there is
    NO later ``---`` to close the block) opens a YAML metadata block in Pandoc
    -- regardless of whether the line AFTER the opener is blank. The block then
    extends until end-of-document or until the next ``---`` line *anywhere in
    the rendered output*, turning the page into a YAML error or a single
    oversized setext heading. Reproduced 2026-08-18 on
    ``MyIA.AI.Notebooks/GenAI/FallacyDetection/Fallacy-02-fallacy-datasets-landscape-Python.ipynb`` (descended into GenAI/ via tranche 1 of #13581; was ``MyIA.AI.Notebooks/FallacyDetection/`` pre-2026-08-30)
    pre-#11629 (8 cells ``---\\n### Dataset N -- ...``) AND on
    ``SymbolicAI/SymbolicLearning/SL-08-KnowledgeGraphs-ILP-Python.ipynb`` (15 cells
    ``---\\n\\n## Titre`` -- the SECOND outage, 20:27Z, after #11629).

    The earlier claim that a blank line after the opening ``---`` made it a
    "thematic break, not a YAML opener" was empirically refuted: Pandoc opens
    the ``yaml_metadata_block`` either way (oracle js-yaml on the SL-8 form:
    ``scanned=1 bad=1``, *bad indentation of a mapping entry*). The ONLY safe
    head-``---`` is a BARE divider -- a cell containing nothing but the
    ``---`` line -- which renders as ``<hr>`` (Pandoc needs a following line
    to start a YAML block). The fenced set lets us ignore ``---`` lines that
    live inside verbatim code blocks (those are literal text, not YAML markers).

    Returns True when the cell opens a YAML block with no closing ``---``
    anywhere in the rest of the cell.
    """
    # First non-blank line must be exactly ``---``.
    nz = _nonblank(lines)
    if not nz:
        return False
    if nz[0].strip() != "---":
        return False
    # A cell that is ONLY the ``---`` line is a thematic break (``<hr>``), not
    # an opener: Pandoc needs a following non-blank line to start YAML parsing.
    if len(nz) == 1:
        return False
    # Locate the opening fence in the raw lines.
    for i, ln in enumerate(lines):
        if ln.strip() == "---":
            break
    # Now: NO later ``---`` anywhere in the rest of the cell closes the block.
    # Skip fence-internal lines so a verbatim ``---`` ASCII divider doesn't
    # count as a closer.
    for j in range(i + 1, len(lines)):
        if j in fenced:
            continue
        if lines[j].strip() == "---":
            return False  # has a closer -> handled by _is_frontmatter_block
    return True  # opener with no closer in this cell


def _unclosed_bold_cell(lines, fenced: set[int]) -> str | None:
    """Return the first paragraph with an odd '**' count, else None (#12112).

    Paragraph = contiguous non-blank, non-fence, non-thematic-break lines; ATX
    headings and list-item starts begin their own paragraph (CommonMark). Odd
    '**' count per paragraph -> at least one '**' renders literally or overflows
    into bold (emphasis cannot cross a blank line, so an opener cannot close in
    the next paragraph). Code spans are stripped before counting. The return
    value is the offending paragraph (single-line, for evidence); the caller
    emits one finding per cell.
    """
    para: list[str] = []

    def flush() -> str | None:
        if not para:
            return None
        txt = _strip_inline_code("\n".join(para))
        if txt.count("**") % 2 == 1:
            return " ".join(ln.strip() for ln in para)
        return None

    for idx, ln in enumerate(lines):
        if idx in fenced:
            hit = flush()
            if hit:
                return hit
            para = []
            continue
        stripped = ln.strip()
        if not stripped or _THEMATIC_BREAK_RE.match(ln):
            hit = flush()
            if hit:
                return hit
            para = []
            continue
        if _HEADING_RE.match(ln) or _LIST_ITEM_RE.match(ln):
            hit = flush()
            if hit:
                return hit
            para = [ln]
            continue
        para.append(ln)
    return flush()


def scan_cell(cell) -> list[dict]:
    """Return a list of findings (dicts without file/index) for one markdown cell."""
    if cell.get("cell_type") != "markdown":
        return []
    text = _as_text(cell.get("source"))
    if not text.strip():
        return []
    # ---- list-source without newlines (#10397) -----------------------------------
    # A markdown cell whose `source` is a list of N>=2 elements but carries fewer
    # '\n' than the element count implies collapses to one giant line when joined:
    # all structure (headings, paragraphs, frontmatter) is lost, the cell renders
    # as a single malformed block, and every downstream line-based rule sees one
    # line -> silent 0-violation pass. Catch the structural loss BEFORE the
    # line-based rules reason on the collapsed text.
    src = cell.get("source")
    if isinstance(src, list) and len(src) >= 2:
        nonblank_elems = [s for s in src if s.strip()]
        expected_breaks = max(0, len(nonblank_elems) - 1)
        actual_breaks = text.count("\n")
        if actual_breaks < expected_breaks and len(text.strip()) >= 40:
            rule = "source_list_missing_newlines"
            return [{
                "rule": rule,
                "severity": RULE_SEVERITY[rule],
                "message": (f"markdown cell source is a list of {len(src)} elements with "
                            f"{actual_breaks} '\\n' (renders as {actual_breaks + 1} line(s) "
                            f"instead of ~{expected_breaks + 1}); line structure lost on join"),
                "evidence": text.strip()[:100],
                "hash": _cell_hash(rule, text),
            }]
    elif isinstance(src, list) and len(src) == 1:
        # single-element newline-stripping artifact: the whole cell is one string whose
        # '\n' were all lost. A legit single-line ATX heading is short; >=80 chars with
        # 0 '\n' and a heading-start = heading + body glued -> renders as one giant
        # heading. Heading-start scoping avoids FP on legit single-line `>`/`**` cells.
        single = src[0]
        if ("\n" not in single and len(single.strip()) >= _COLLAPSED_SINGLE_MIN_LEN
                and _COLLAPSED_HEADING_START_RE.match(single)):
            rule = "source_list_missing_newlines"
            return [{
                "rule": rule,
                "severity": RULE_SEVERITY[rule],
                "message": (f"markdown cell source is a single-element list of {len(single)} "
                            f"chars with no '\\n' (heading + body collapsed into one string, "
                            f"renders as a giant heading); line structure lost"),
                "evidence": single.strip()[:100],
                "hash": _cell_hash(rule, text),
            }]
    # ---- source-list broken-words (#12363) -----------------------------------
    # INVERSE of the missing-newlines rule above: a repair that re-splits a
    # markdown list may cut a word mid-word. Placed AFTER the missing-newlines
    # early-returns because the ratchet targets a cell that HAS proper '\n'
    # (the fix was applied) but was re-split at a wrong spot -- so it does not
    # trigger the missing-newlines rule but DOES break a word. Runs before the
    # line-based rules (which reason on the JOINED text, hiding the split).
    if isinstance(src, list) and len(src) >= 2:
        broken = _broken_words_in_list(src)
        if broken:
            rule = "source_list_broken_words"
            return [{
                "rule": rule,
                "severity": RULE_SEVERITY[rule],
                "message": (f"markdown cell source list splits a word mid-word at "
                            f"boundary {broken}: segment does not end with '\\n' and "
                            f"both neighbors start/end with a letter, so the render "
                            f"join glues two word-halves (invisible on render, breaks "
                            f"segment-by-segment consumers)"),
                "evidence": text.strip()[:100],
                "hash": _cell_hash(rule, text),
            }]
    # ---- repr-quoted source entries (#16221) -------------------
    # A markdown cell whose `source` line(s) carry JSON-dumped list entries
    # (repr-quoted form `    "content\\n",`) renders those lines as literal
    # escaped JSON, not as markdown prose. Concrete failure mode (the founding
    # incident on c.1158-L1): a paste of nbformat `cell.source` (as a Python list
    # of strings, which is the canonical on-disk representation) into a markdown
    # cell produced lines like `    "# 4.2e -- section heading\\n",` -- the
    # rendered cell shows `    "# 4.2e -- section heading\n",` instead of an H2
    # heading + paragraph. The guard described in #1158 is a faux negatif on this
    # class: the cell's structure LOOKS fine (a list of multi-element strings,
    # adequate newlines) but content is wrong on render.
    #
    # Detection runs AFTER the source-list-structural rules (which target list-
    # integrity defects) and BEFORE the line-based rules (which don't have a way
    # to see the JSON-encoded nature of an individual line). Fence-aware: a line
    # inside a fenced code block renders verbatim and is NOT a defect.
    #
    # Returns ONE finding per offending cell (the hash is per-cell, multi-finding
    # on the same cell would inflate the baseline with redundant entries);
    # evidence names the first repr-quoted line so the editor can locate it.
    lines = text.split("\n")
    fenced = _inside_fence_lines(lines)
    repr_hits = _repr_quoted_entries(lines, fenced)
    if repr_hits:
        first_idx, first_line = repr_hits[0]
        rule = "repr_quoted_source_entries"
        return [{
            "rule": rule,
            "severity": RULE_SEVERITY[rule],
            "message": (f"{len(repr_hits)} repr-quoted JSON-encoded source entry(ies) found in "
                        f"this markdown cell (lines {first_idx}+): each line is the literal "
                        f"JSON-dumped representation of a string-list element (e.g. "
                        f"`\"# 4.2e -- section heading\\\\n\",`), which renders as escaped "
                        f"text instead of as markdown prose. Decode the JSON and replace "
                        f"each such line with its actual content split back into the "
                        f"source list"),
            "evidence": first_line[:100],
            "hash": _cell_hash(rule, text),
        }]
    # Lines inside a fenced-code block render verbatim: a `---`/`===` there is literal
    # text, not a setext underline. `fenced` already computed above for the
    # repr-quoted-source-entries rule.
    findings: list[dict] = []

    # ---- yaml-block-open-no-close (#11630) --------------------------------------
    # Catches the angle left by `_is_frontmatter_block`: a cell whose first non-blank
    # line is exactly `---` but with NO closing `---` in the same cell still opens a
    # YAML metadata block in Pandoc -- the block extends until end-of-document or
    # until the next `---` line anywhere in the rendered output, corrupting the page.
    # Must run BEFORE `_is_frontmatter_block` (the latter early-returns on a complete
    # frontmatter cell, so a `---` opener without closer would never be checked for
    # the no-close shape). The 8 cells in 02_fallacy_datasets_landscape.ipynb pre-#11629
    # were exactly this shape: `---<NL>### Dataset N -- ...`, no closer.
    if _is_yaml_block_open_no_close(lines, fenced):
        findings.append({
            "rule": "yaml_block_open_no_close",
            "severity": RULE_SEVERITY["yaml_block_open_no_close"],
            "message": ("cell opens a YAML frontmatter block with `---` as the first line "
                        "but no closing `---` in the same cell; Pandoc extends the block "
                        "until end-of-document or the next `---` in the rendered output, "
                        "corrupting the page. Fix: replace the leading `---` with `***` "
                        "(CommonMark thematic break, identical render, no YAML opener)"),
            "evidence": lines[0].strip(),
            "hash": _cell_hash("yaml_block_open_no_close", text),
        })
        # #12338: no early return here. The YAML-opener finding describes the
        # cell's head, not its body: a `- # Indice` line further down is a
        # separate rendering defect (heading_in_list) that this return was
        # silencing -- on the 8 QC-Py notebooks of #12332, all 18 cells with
        # heading_in_list were yaml cells, and the detector reported 0. The
        # finding hashes are per-rule, so both can coexist in the baseline.

    # ---- frontmatter-in-markdown ------------------------------------------------
    if _is_frontmatter_block(lines):
        nz = _nonblank(lines)
        yamlish = sum(1 for ln in nz[1:] if ln.strip() != "---" and _YAML_KV_RE.match(ln))
        if yamlish >= 2:
            if _frontmatter_supersizes(lines, fenced):
                rule = "frontmatter_supersize"
                msg = "YAML frontmatter in a markdown cell renders as one oversized H2 block (setext)"
            else:
                rule = "frontmatter_rawyaml"
                msg = "YAML frontmatter dumped as raw text in a markdown cell (unformatted)"
            findings.append({
                "rule": rule,
                "severity": RULE_SEVERITY[rule],
                "message": msg,
                "evidence": nz[1].strip()[:100] if len(nz) > 1 else "---",
                "hash": _cell_hash(rule, text),
            })
            return findings  # a frontmatter cell is fully described; don't double-report setext

    # ---- accidental setext oversize (non-frontmatter prose underlined by ---) ----
    # A setext heading forms ONLY when the text line is IMMEDIATELY before the '---'
    # (no blank line between). `paragraph.\n\n---` is a thematic break and renders fine.
    for j in range(1, len(lines)):
        if j in fenced:
            continue  # `---`/`===` inside a verbatim code block is literal text
        if _SETEXT_RE.match(lines[j]):
            k = j - 1
            if k < 0:
                continue
            prev = lines[k].strip()
            if not prev or prev.startswith("#") or _SETEXT_RE.match(lines[k]):
                continue
            # gather the paragraph promoted to heading (contiguous text lines above)
            p = k
            while p - 1 >= 0 and lines[p - 1].strip() != "" and not _SETEXT_RE.match(lines[p - 1]):
                p -= 1
            para = "\n".join(l.strip() for l in lines[p:k + 1])
            if _looks_like_prose(para):
                rule = "setext_oversized"
                findings.append({
                    "rule": rule,
                    "severity": RULE_SEVERITY[rule],
                    "message": "prose paragraph underlined by '---'/'===' renders as an oversized heading",
                    "evidence": para.replace("\n", " ")[:100],
                    "hash": _cell_hash(rule, text),
                })
                break  # one per cell is enough

    # ---- oversized hint (hint keyword as a heading) ------------------------------
    # Fence-aware (parity with setext_oversized above): a hint keyword inside a
    # verbatim code block (e.g. a `# Indice :` Python comment in an exercise
    # scaffold) renders as literal code, NOT as an oversized heading -- skip it.
    for idx, ln in enumerate(lines):
        if idx in fenced:
            continue
        m = _HEADING_RE.match(ln)
        if not m:
            continue
        level = len(m.group(1))
        head_text = m.group(2)
        if level <= 3 and _HINT_RE.search(head_text):
            rule = "oversized_hint"
            findings.append({
                "rule": rule,
                "severity": RULE_SEVERITY[rule],
                "message": f"hint/aside written as an H{level} heading (renders larger than body text)",
                "evidence": ln.strip()[:100],
                "hash": _cell_hash(rule, text),
            })
            break

    # ---- heading nested in a list item / blockquote (#11829) ---------------------
    # Fence-aware (parity with oversized_hint above): a `# comment` inside a code
    # block is literal code, not a heading. One finding per cell (the hash is
    # per-cell anyway); the evidence names the first offending line.
    for idx, ln in enumerate(lines):
        if idx in fenced:
            continue
        m = _CONTAINER_HEADING_RE.match(ln)
        if not m:
            continue
        rule = "heading_in_list"
        level = len(m.group(1))
        findings.append({
            "rule": rule,
            "severity": RULE_SEVERITY[rule],
            "message": f"heading nested in a list/blockquote (renders as giant H{level})",
            "evidence": ln.strip()[:100],
            "hash": _cell_hash(rule, text),
        })
        break

    # ---- NAKED exercise-marker heading (#23306) ---------------------------------
    # Sibling of the heading_in_list loop above, one level up: the container is
    # not a bullet, it is ABSENT. `# Indice : ...` at column 0 renders an <h1>
    # at the largest font of the page, for a Python comment pasted into a
    # markdown cell. Same fence-awareness (a `# comment` inside a code block is
    # literal code), same one-finding-per-cell discipline.
    #
    # Disjoint of the three sibling patterns by construction: `_HEADING_RE` sees
    # the line but has no marker predicate, `_CONTAINER_HEADING_RE` requires a
    # container marker on the same line, `_CONTINUATION_HEADING_RE` requires 2+
    # spaces of indent. The predicate here is the FIXER's (see the constant).
    for idx, ln in enumerate(lines):
        if idx in fenced:
            continue
        if not _NAKED_MARKER_HEADING_RE.match(ln):
            continue
        rule = "naked_marker_heading"
        findings.append({
            "rule": rule,
            "severity": RULE_SEVERITY[rule],
            "message": ("exercise marker written as a bare H1 (renders larger "
                        "than body text); backtick the marker"),
            "evidence": ln.strip()[:100],
            "hash": _cell_hash(rule, text),
        })
        break

    # ---- continuation line starting with '#' (#17005) ----------------------------
    # Sibling of the heading_in_list loop above: a list-item / blockquote
    # CONTINUATION line (2+ spaces indent, NO container marker on the same
    # line) that begins with `#` + non-space is rendered as a giant H1-H6 by
    # Jupyter / VSCode / nbviewer (CommonMark refuses it; the renderers do
    # not). Same fence-awareness / one-finding-per-cell discipline.
    for idx, ln in enumerate(lines):
        if idx in fenced:
            continue
        m = _CONTINUATION_HEADING_RE.match(ln)
        if not m:
            continue
        rule = "heading_continuation"
        level = len(m.group(1))
        findings.append({
            "rule": rule,
            "severity": RULE_SEVERITY[rule],
            "message": (f"list/blockquote continuation line starts with '#' "
                        f"(renders as giant H{level}); drop the leading indent or "
                        f"escape the '#' so the line stays prose"),
            "evidence": ln.strip()[:100],
            "hash": _cell_hash(rule, text),
        })
        break

    # ---- prose line glued to a table row (#17874) --------------------------------
    # A non-empty PLAIN PROSE line that DIRECTLY follows a line starting with
    # `|` (data or separator row) is absorbed into the table by the GFM
    # renderer: the note no longer renders as a paragraph. Founding incident:
    # #17812 intermediate commit 5b4bab9981, cell 11 -- the PSR note under the
    # metrics table vanished into the last table row (seen in review, fixed by
    # hand in f8fb4cbbb6 while this guard stayed green at every commit: the
    # class did not exist in its pattern set).
    #
    # Scope refined by the GFM table spec (corpus FP pass 2026-09-26: 9 raw
    # hits, ~2/3 false): the table BREAKS at the first empty line OR the start
    # of another block-level structure -- a following heading / blockquote /
    # list / fence / HR line renders normally and is NOT a defect. And a table
    # row WITHOUT a leading pipe is legal GFM: a following line that itself
    # contains a pipe continues the table, it is not absorbed prose. Only the
    # remaining case -- pipe-free prose with no block marker, glued to a `|`
    # row -- is the absorbed-note defect. Fence-aware (a `|` row inside a
    # fenced block is literal code, not a table); one finding per cell,
    # evidence names the glued prose line.
    for idx in range(1, len(lines)):
        if idx in fenced:
            continue
        ln = lines[idx]
        if not ln.strip() or ln.startswith("|") or "|" in ln:
            continue  # table continuation (leading pipe or pipe-free row)
        if (_HEADING_RE.match(ln) or _LIST_ITEM_RE.match(ln) or _FENCE_RE.match(ln)
                or _THEMATIC_BREAK_RE.match(ln) or ln.lstrip().startswith(">")):
            continue  # block-level opener: breaks the table per GFM, renders fine
        prev = lines[idx - 1]
        # The previous line must be an actual pipe-delimited row: leading AND
        # trailing `|`. A prose line that merely STARTS with math notation
        # (`|a_eff|^T avec ...`, corpus FP ICT-Dissociation cell 19) is not a
        # table row -- its last cell-less line does not absorb the next one.
        if ((idx - 1) in fenced or not prev.strip()
                or not prev.startswith("|") or not prev.rstrip().endswith("|")):
            continue
        rule = "table_adjacent_prose"
        findings.append({
            "rule": rule,
            "severity": RULE_SEVERITY[rule],
            "message": ("plain prose line directly follows a table row without a "
                        "blank line separator (the renderer absorbs it into the table; "
                        "insert a blank line so the note renders as a paragraph)"),
            "evidence": ln.strip()[:100],
            "hash": _cell_hash(rule, text),
        })
        break

    # ---- bare code statement in markdown (#12064) --------------------------------
    # Fence-aware AND indent-aware: a statement inside a ``` fence renders as
    # code (legit), and a block indented 4+ spaces is an indented-code block
    # (legit). The `_STMT_LINE_RE` leading `(?: {0,3})` carries the indent
    # exclusion; the `idx in fenced` skip carries the fence exclusion.
    for idx, ln in enumerate(lines):
        if idx in fenced:
            continue
        if _STMT_LINE_RE.match(ln):
            rule = "code_stmt_in_markdown"
            findings.append({
                "rule": rule,
                "severity": RULE_SEVERITY[rule],
                "message": ("bare code statement in a markdown cell renders as prose, is "
                            "invisible to count_exercises.py, and escapes the H.3 pre-commit "
                            "(a markdown cell has no execution_count to be null). Either "
                            "restore it as a code cell or wrap it in a ``` fence"),
                "evidence": ln.strip()[:100],
                "hash": _cell_hash(rule, text),
            })
            break  # one per cell is enough

    # ---- unclosed bold (#12112) -------------------------------------------------
    # Count '**' per paragraph (CommonMark: emphasis cannot cross a blank line,
    # so an odd count = at least one literal or overflowing '**'). Code spans
    # are stripped (their '**' is literal); thematic-break lines are paragraph
    # boundaries; list items / headings start their own paragraph so a stray
    # '**' cannot be balanced by the next item's stars.
    hit = _unclosed_bold_cell(lines, fenced)
    if hit:
        rule = "unclosed_bold"
        findings.append({
            "rule": rule,
            "severity": RULE_SEVERITY[rule],
            "message": ("odd number of '**' delimiters in a paragraph (CommonMark "
                        "cannot close emphasis across a blank line): at least one "
                        "'**' renders literally or overflows into bold. Match every "
                        "opener with a closer inside the same paragraph, or remove "
                        "the stray '**'"),
            "evidence": hit[:100],
            "hash": _cell_hash(rule, text),
        })

    # ---- CJK in French prose (#12110) -------------------------------------------
    # A CJK token glued to a French suffix (e.g. ``plus均匀isée``) renders as
    # garbled prose for a francophone reader -- the model wrote the word in
    # CJK and kept going in French. Per-line scan, fence-aware: a CJK token
    # inside a ``` / ~~~ block is verbatim code, not prose (same exclusion
    # rationale as the other fence-aware rules). Hits are NOT filtered by the
    # allowlist here -- ``scan_notebook`` consults ``_CJK_ALLOWLIST`` to drop
    # the 3 corpus-measured legitimate cells (terme technique / nom produit).
    # Without that allowlist, this rule would systematically over-fire on
    # PT_11 (蒸馏) and Video/02-6 (海螺3). Why per-line: a single-line evidence
    # is more readable than the full text snippet in the report, and the regex
    # does not span lines in 100% of observed cases (#12110 inventory).
    for idx, ln in enumerate(lines):
        if idx in fenced:
            continue
        m = _CJK_RE.search(ln)
        if not m:
            continue
        rule = "cjk_in_prose"
        findings.append({
            "rule": rule,
            "severity": RULE_SEVERITY[rule],
            "message": ("CJK character in French prose -- likely a model that wrote "
                        "a word in CJK mid-sentence (e.g. ``plus均匀isée`` -> "
                        "``plus uniforme``). Either rewrite the cell in French, "
                        "or add the (file, cell) pair to ``_CJK_ALLOWLIST`` with "
                        "an explicit justification if the token is legitimate "
                        "(nom produit, terme technique assumé)"),
            "evidence": f"U+{ord(m.group(0)):04X} ({m.group(0)!r}) in: {ln.strip()[:80]}",
            "hash": _cell_hash(rule, text),
        })
        break  # one finding per cell is enough

    # ---- inline math \( \) delimiters (#17380) -----------------------------------
    # Seule classe ERROR des regles math : \( hors code n'a aucune signification
    # markdown legitime et ne rend nulle part par defaut (regex en tete de
    # _MATH_PAREN_RE -- la borne est l'OUVREUR, donc un \( non ferme tire aussi).
    # Fence-aware + code-span-aware : les deux exclusions sont celles de la
    # cellule saine qui EXPLIQUE le delimiteur entre backticks, et celle de la
    # prose a backslash litteral (`(/ ou \)`), qui ne porte aucun \(.
    for idx, ln in enumerate(lines):
        if idx in fenced:
            continue
        if _MATH_PAREN_RE.search(_strip_inline_code(ln)):
            rule = "math_paren_delims"
            findings.append({
                "rule": rule,
                "severity": RULE_SEVERITY[rule],
                "message": ("inline math opener \\( outside a code span: MathJax 2 "
                            "(nbconvert) tex2jax and the MathJax 3 configs of "
                            "JupyterLab/VS Code do not typeset it, so the inline "
                            "LaTeX renders as raw source text -- whether or not a "
                            "\\) closes it. Convert to $ ... $ (the only inline "
                            "delimiter rendered everywhere)"),
                "evidence": ln.strip()[:100],
                "hash": _cell_hash(rule, text),
            })
            break  # one finding per cell is enough

    # ---- bare LaTeX macro / odd $ count (#17380) ---------------------------------
    # Les deux regles WARN raisonnent sur le meme residu de prose (hors fences,
    # hors code spans, hors $$ display, hors $...$ inline, hors \$ echappes) :
    # ce qui reste n'est configure nulle part comme math, donc une macro ou un
    # dollar orphelin y rend en texte brut.
    prose = _math_prose_text(lines, fenced)
    if prose:
        residue = _INLINE_MATH_RE.sub(
            " ", _DISPLAY_MATH_RE.sub(" ", _ESCAPED_DOLLAR_RE.sub(" ", prose))
        )
        m_macro = _MATH_MACRO_RE.search(residue)
        if m_macro:
            rule = "math_bare_macro"
            findings.append({
                "rule": rule,
                "severity": RULE_SEVERITY[rule],
                "message": (f"bare LaTeX macro {m_macro.group(0)!r} outside any "
                            f"$ / $$ math span: nothing typesets prose outside "
                            f"math delimiters, so the macro renders as raw text. "
                            f"Wrap the expression in $ ... $ (or move the macro "
                            f"inside an existing math span)"),
                "evidence": m_macro.group(0)[:100],
                "hash": _cell_hash(rule, text),
            })
        if residue.count("$") % 2 == 1:
            rule = "math_odd_dollars"
            dollars = [m.start() for m in re.finditer(r"\$", residue)]
            pos = dollars[-1]
            findings.append({
                "rule": rule,
                "severity": RULE_SEVERITY[rule],
                "message": ("odd number of '$' delimiters in this cell after "
                            "removing $$ pairs, $...$ spans and \\$ escapes: at "
                            "least one inline math delimiter never closes, and "
                            "the LaTeX after it leaks outside the span (or the "
                            "'$' is literal currency, which the WARN severity "
                            "assumes)"),
                "evidence": residue[max(0, pos - 60):pos + 60].replace("\n", " ").strip()[:100],
                "hash": _cell_hash(rule, text),
            })

    return findings
