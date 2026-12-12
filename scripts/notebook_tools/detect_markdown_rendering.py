#!/usr/bin/env python3
"""Detect markdown-rendering defects in Jupyter notebooks.

Motivation
----------
Agents reviewing or creating notebooks cannot render markdown in their heads, so a
whole class of *rendering* regressions slips through review unseen. Two concrete
families have repeatedly shipped to `main`:

1. **YAML frontmatter dumped into a rendered markdown cell** (the "cost frontmatter"
   / `cell-header` pattern, epic #8056). A markdown cell whose source is::

       ---
       title: "..."
       cost:
         api_usd_est: 0.00   # ...
       ---

   renders *badly*: markdown-it (VSCode / JupyterLab / nbviewer) treats the leading
   `---` as an `<hr>`, joins every `key: value` line into one run-on paragraph, and —
   because the **closing `---` directly follows a text line with no blank line** — parses
   `<paragraph>\n---` as a **setext H2 heading**, promoting the entire YAML block to one
   oversized title-sized text block. Ugly on first open.

2. **Oversized hints / asides**: exercise hints ("Indice", "Astuce", "Hint") that
   should be among the *smallest* text in a notebook, written as an H1/H2/H3 header
   (`# Indice`) so they render larger than the notebook title.

This script combs every notebook deterministically so the whole 800+ corpus is checked
at once instead of one notebook at a time.

Rules
-----
- ``frontmatter_supersize``  (ERROR): markdown cell = YAML frontmatter block whose closing
  ``---``/``===`` is a setext underline (no blank line before it) -> oversized H2 block.
- ``frontmatter_rawyaml``    (ERROR): markdown cell = YAML frontmatter block that does not
  supersize but still dumps raw ``key: value`` metadata as body text (unformatted).
- ``setext_oversized``       (ERROR): NON-frontmatter markdown cell where a long paragraph
  (>60 chars or multi-line, containing prose punctuation) is underlined by ``---``/``===``,
  accidentally promoted to an oversized heading.
- ``oversized_hint``         (WARN):  a hint/indice/astuce/note line written as an
  ``#``/``##``/``###`` header (renders larger than surrounding text).
- ``unclosed_bold``          (WARN):  a paragraph with an ODD number of ``**``
  delimiters. CommonMark cannot close emphasis across a blank line, so an odd
  count guarantees at least one ``**`` that renders literally or overflows into
  bold (stray closer, mid-word ``**``, opener whose closer fell in another
  paragraph). Count excludes code spans (paired backticks) and thematic-break
  lines (``***``/``---`` alone on a line are block boundaries); list items and
  ATX headings start their own paragraph so a stray cannot be balanced by the
  next item. WARN-first discipline (parity with ``oversized_hint``): the class
  is measured at 16 cells corpus-wide (issue #12112), to be burned down.
- ``source_list_missing_newlines`` (ERROR): markdown cell whose ``source`` lost the
  ``\n`` that its structure implies. Two manifestations of the same newline-stripping
  artifact, both caught here BEFORE ``_as_text`` joins the list verbatim (which would
  collapse the cell to one giant line and leave every downstream line-based rule with no
  structure to inspect -> silent 0-violation pass on a cell that renders as a single
  malformed block):
  - **multi-element** (N>=2 elements, fewer ``\n`` than the element count implies — e.g.
    N elements, 0 ``\n``). The original #10397 case (#10423).
  - **single-element** (``len(src) == 1`` string of >= 80 chars with 0 ``\n`` that starts
    with an ATX heading ``#{1,6}\\s+``). All line breaks were lost into one string, so
    the heading + body + list items are glued (``"## RésuméCe notebook"``,
    ``"profondeur**Objectif**"``) and the cell renders as one giant heading. A real ATX
    heading is a short single line, so 80+ chars / no ``\n`` / heading-start = heading
    with body glued. Exemplar: PR #10399 Argumentum_Cards cells 12/15/18 (876/1161/1085
    chars). Scoped to heading-start on purpose: legit single-line ``> blockquote`` /
    ``**bold**`` paragraphs are common and must NOT be flagged. A corpus sweep found ~43
    pre-existing single-element instances (Tweety-10, CSP-9, Planners, Lean-8) in addition
    to the multi-element ones — all baselined for burn-down.
- ``source_list_broken_words`` (ERROR): markdown cell whose ``source`` list splits a
  word mid-word — the INVERSE of ``source_list_missing_newlines`` (#12363). A repair
  that re-splits a list can cut a word in half across two segments; the GitHub render
  re-joins them so the defect is INVISIBLE on render, but every segment-by-segment
  consumer (diff, translation, twin-parity content-SHA, pedagogical grep) sees the
  word broken. Detected when a segment does not end with ``\n``, ends with a letter,
  and the next segment starts with a letter (the boundary glues two word-halves with
  nothing between). Runs AFTER the missing-newlines early-returns: the ratchet targets
  the post-repair shape ('\n' adequate everywhere, ONE mid-word boundary), where the
  missing-newlines rule is silent and only this rule sees the split. Corpus measure
  2026-08-25: 0 hits repo-wide — a pure cliquet, ERROR is safe because ``--check``
  only blocks NEW violations.
- ``repr_quoted_source_entries`` (ERROR, #16221): a markdown cell whose source
  contains lines that are themselves JSON-encoded list elements (the literal
  output of ``json.dumps(["..."])`` or the canonical nbformat ``repr`` of
  ``cell.source``). Such a line starts with a 4-space indent, a single quote
  char (NOT a Python triple-quoted string opening), ends with the JSON-quote
  closer followed by optional comma/newline, and the last content character
  (before the closer) is not a sentence-ending punctuation mark. The founding
  incident: the 4.2e Focal-Loss notebook had cells 19/20
  whose ``source`` was JSON-dumped list entries pasted verbatim, rendering as
  literal escaped JSON (e.g. ``"# 4.2e -- section heading\\n"``) instead of
  as proper markdown. The earlier ``markdown-rendering guard`` was a faux
  negatif on this class (the source-list structure was intact; only the
  content is wrong on render). Fence-aware: a repr-quoted line inside a
  Python/markdown fenced code block is a legitimate example, not a defect.

The correct fix for frontmatter cells is to move the metadata into the notebook
``metadata`` (invisible, machine-readable) OR render it inside a fenced ```yaml block
OR as a small formatted markdown table. This script does NOT auto-fix — the target
formatting is a per-family editorial choice.

Baseline
--------
The corpus already carries ~520 pre-existing frontmatter violations. To introduce the
guard without blocking every unrelated PR, ``--check`` compares against a committed
baseline (``--baseline``) and fails only on **new** violations (keyed by a content hash
that is stable across cell reordering). Run ``--update-baseline`` after a remediation
batch to burn down the baseline.

Usage
-----
    python scripts/notebook_tools/detect_markdown_rendering.py --report
    python scripts/notebook_tools/detect_markdown_rendering.py --json
    python scripts/notebook_tools/detect_markdown_rendering.py --check --baseline scripts/notebook_tools/markdown_rendering_baseline.json
    python scripts/notebook_tools/detect_markdown_rendering.py --update-baseline --baseline scripts/notebook_tools/markdown_rendering_baseline.json
    python scripts/notebook_tools/detect_markdown_rendering.py --check path/to/one.ipynb   # ad-hoc, no baseline
    python scripts/notebook_tools/detect_markdown_rendering.py --selfcheck  # embedded controls, both #11630 forms
"""
from __future__ import annotations

import argparse
import hashlib
import json
import os
import re
import sys
from pathlib import Path

# Marcheur + SKIP_DIRS canonique centralises dans notebook_walk (#8650).
from notebook_walk import iter_notebooks  # noqa: E402

# ------------------------------------------------------------------ severities
ERROR = "error"
WARN = "warn"

RULE_SEVERITY = {
    "frontmatter_supersize": ERROR,
    "frontmatter_rawyaml": ERROR,
    "yaml_block_open_no_close": ERROR,
    "setext_oversized": ERROR,
    # Reste WARN : la regle matche aussi des titres de section LEGITIMES.
    # `### Indices` dans QC-Py-02-Platform-Fundamentals est une vraie section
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

# #12110 -- allowlist (fichier, cellule) des cas CJK LEGITIMES (classe B du
# corps de l'issue). 3 entrées mesurées sur main 2026-08-22 :
#   - PT_11b cell 5 et 19 : "蒸馏" (distillation) -- terme technique assumé
#     cité à côté de "DeepSeek-R1", à confirmer avec l'auteur
#   - Video/02-6-MiniMax-H3 cell 1 : "海螺3" (Hailuo 3.0) -- nom chinois réel
#     du produit
# Clé = path POSIX (slashes forward, comme émis par scan_notebook). Si une
# nouvelle entrée s'ajoute, elle DOIT figurer dans le selfcheck pour valider
# que la règle ne tire pas dessus. Inversement, si la liste grossit sans
# selfcheck, c'est le pattern d'une règle qui sous-compte en silence.
_CJK_ALLOWLIST: set[tuple[str, int]] = {
    ("MyIA.AI.Notebooks/GenAI/PostTraining/PT_11d_multiseed_qwen35_4x100.ipynb", 5),
    ("MyIA.AI.Notebooks/GenAI/PostTraining/PT_11d_multiseed_qwen35_4x100.ipynb", 19),
    ("MyIA.AI.Notebooks/GenAI/Video/02-Advanced/02-6-Video-Architecture-Licensing.ipynb", 1),
}

# #12110 -- fichiers dont le scope est multilingue assumé (pas de la prose FR).
# L'exclusion au PATHNAME est plus sûre qu'au contenu : on ne lit pas la
# cellule pour décider de la scanner, on s'appuie sur la convention de nommage
# déjà portée par le pipeline translation-sync. Pas de risque de faux négatif
# par false positive sur la convention : un notebook FR nommé foo.ipynb qui
# contiendrait "你好" sera détecté (le défaut); un notebook "multilingue"
# nommé foo_zh.ipynb ne le sera pas (l'intention).
_CJK_LANG_SUFFIXES = ("_zh", "_ja", "_ko")

# Reparation outillee, PAR REGLE (#12089). Le garde rougissait sans jamais nommer
# la commande qui repare : `grep -rn fix_hr_separator .github/workflows/` rendait
# zero, et chaque auteur qui tombait dessus devait la redecouvrir. Mesure du
# 2026-08-21 : 14 PRs sur 5 lanes le matin, puis 11 PRs sur 3 lanes l'apres-midi,
# toutes sur `yaml_block_open_no_close`, toutes reparees par la meme commande.
#
# La table est volontairement PARTIELLE : `fix_hr_separator.py` ne traite QUE le
# separateur `---` en tete de cellule. Les six autres regles n'ont pas de fixer
# outille, et leur absence ici EST le message — annoncer une reparation
# automatique pour une regle qui n'en a pas couterait plus cher que le silence.
RULE_REPAIR = {
    "yaml_block_open_no_close": (
        "python scripts/notebook_tools/fix_hr_separator.py --apply <notebook>"
    ),
    # #12109 : promue ERROR dans la meme PR que son fixer -- une regle bloquante
    # sans commande de reparation nommee fait redecouvrir le remede a chaque
    # auteur qui tombe dessus (c'est le constat qui a fonde cette table).
    "heading_in_list": (
        "python scripts/notebook_tools/fix_hint_headings.py --apply <notebook>"
    ),
    # #23306 : meme fixer, autre forme. Le script couvre les DEUX depuis #22477
    # (`--scan` les liste, `--apply` les repare dans le meme passage), et le
    # predicat de la regle est le sien -- signaler une cellule qu'aucune
    # commande ne repare serait le defaut que cette table existe pour eviter.
    "naked_marker_heading": (
        "python scripts/notebook_tools/fix_hint_headings.py --apply <notebook>"
    ),
    # #17380 : promue ERROR dans la meme PR que son fixer (precedent #12109) --
    # la conversion \( -> $ / \) -> $ est deterministe sur les cellules
    # markdown, et le fixer porte l'invariant de round-trip qui la prouve.
    # La regle borne sur l'OUVREUR, le fixer sur la PAIRE : la regle nomme la
    # CLASSE (tout \( hors code, ferme ou non), le fixer repare le sous-ensemble
    # deterministe. Un \( non ferme reste donc signale pour reparation humaine
    # -- il n'existe aucune instance dans le corpus (delta mesure 2026-09-22),
    # et il n'y a pas d'intention a deviner sur un span dont on ignore la fin.
    "math_paren_delims": (
        "python scripts/notebook_tools/fix_math_delims.py --apply <notebook>"
    ),
    # #16221 : un entry JSON-dumped (forme
    # `    "# 4.2e -- section heading\\n",`) doit etre decode puis reinsere
    # comme entree(s) de liste markdown distinctes (chaque '\n' du contenu
    # redevient une ligne, chaque '","' redevient une entree separee). Voir
    # c1158_focal_repair.py si present, sinon l'edition directe du
    # source-list via scripts/notebook_tools/json_source_render.py.
    "repr_quoted_source_entries": (
        # Pas de fixer outille specifique pour cette regle : la reparation
        # exige de decoder le contenu JSON et de re-decouper la liste
        # manuellement (chaque cellule peut avoir 1+ repr-quoted entries
        # intercalees avec des entries normales, le decoupage automatique
        # perdrait la structure). Voir c1158_focal_repair.py si developpe
        # ulterieurement ; en attendant, edition manuelle des cellules
        # signalees par le detector.
        "(no automated fixer -- edit the affected cells directly)"
    ),
}

# Le gating par hash de baseline rend ce rappel necessaire : le garde ne rougit
# que sur les violations NOUVELLES, mais editer une cellule deja en violation
# change son hash et la fait resurgir comme neuve. Reparer la seule tranche
# touchee laisse donc le garde rouge.
_REPAIR_SCOPE_NOTE = (
    "Lancer la reparation sur le notebook ENTIER, pas sur les seules cellules "
    "modifiees : le gating par baseline fait resurgir toute cellule en "
    "violation dont le hash a change."
)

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
# before matching (Search-10-SymbolicAutomata c23: `> # Windows` bash comments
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


def _selfcheck() -> int:
    """Embedded positive/negative controls for ``yaml_block_open_no_close``.

    #11630 postmortem (ai-01 arbitration, 2026-08-18): BOTH implementations
    calibrated their positive control on the FIRST outage form
    (``---\\n### Dataset N``, GenAI/FallacyDetection/02 pre-#11629, formerly under ``MyIA.AI.Notebooks/FallacyDetection/``) and let the
    SECOND form pass -- ``---\\n\\n## Titre`` (SL-8, the notebook that took
    the site down at 20:27Z AFTER #11629). The exemption claiming a blank
    line after ``---`` made it a "thematic break" was the blind spot; the
    oracle js-yaml and the outage both refute it. A detection pattern
    validates on its false negatives, not its hits (anti-regression), so the
    embedded control game carries BOTH observed forms plus the negatives
    (bare divider, complete frontmatter, plain prose). Exit 1 on any miss --
    a rule that silently stops seeing a defect form must fail loudly.

    Wired as ``--selfcheck``; the guard workflow runs it so a future
    refactor of this rule that loses a form breaks CI instead of rendering
    a cleaner-looking violation count.
    """
    fixtures: list[tuple[str, str, bool]] = [
        # (name, cell source, expected: rule fires?)
        ("FallacyDetection/02 pre-#11629 (--- + immediate content)",
         "---\n### Dataset N -- biased language in news\n\nIntroduction text.",
         True),
        ("SL-8 (--- + blank line + title)",
         "---\n\n## Knowledge graphs and ILP\n\nBody text of the section.",
         True),
        ("bare --- divider (nothing after)",
         "---\n",
         False),
        ("complete frontmatter (has closer)",
         "---\ntitle: Foo\n---\n",
         False),
        ("plain prose cell (no --- head)",
         "# Heading\n\nPlain paragraph, no dashes.\n",
         False),
    ]
    failed: list[str] = []
    for name, src, expected in fixtures:
        lines = src.split("\n")
        fenced = _inside_fence_lines(lines)
        got = _is_yaml_block_open_no_close(lines, fenced)
        if got != expected:
            failed.append(f"{name}: rule fired={got}, expected={expected}")
    if failed:
        print("selfcheck FAIL:", file=sys.stderr)
        for f in failed:
            print(f"  !! {f}", file=sys.stderr)
        return 1
    # fence fixtures (#11947 residual): validates the fence oracle itself on its
    # false negatives. A detection pattern validates on what it must NOT flag:
    # here, bash comments (`> # Windows`) inside a BLOCKQUOTED fenced block were
    # the last heading_in_list corpus FP (Search-10-SymbolicAutomata c23) -- the
    # prefix-blind _FENCE_RE let them reach the prose rules.
    fence_fixtures: list[tuple[str, list[str], set[int]]] = [
        # (name, lines, expected inside-set)
        ("blockquote fence: bash comments are verbatim",
         ["> ```bash", "> # Windows", "> choco install graphviz", "> ```"],
         {1, 2}),
        ("plain fence: content verbatim",
         ["```bash", "# Windows", "choco install graphviz", "```"],
         {1, 2}),
        ("blockquote prose OUTSIDE any fence stays scannable",
         ["> # Windows", "text"],
         set()),
        ("tilde fence inside blockquote",
         ["> ~~~", "> # note", "> ~~~"],
         {1}),
    ]
    for name, flines, expected in fence_fixtures:
        got = _inside_fence_lines(flines)
        if got != expected:
            failed.append(f"{name}: inside={sorted(got)}, expected={sorted(expected)}")
    if failed:
        print("selfcheck FAIL:", file=sys.stderr)
        for f in failed:
            print(f"  !! {f}", file=sys.stderr)
        return 1
    print("selfcheck OK: yaml_block_open_no_close fires on both observed forms "
          "(FallacyDetection/02 + SL-8), silent on bare divider / complete "
          "frontmatter / prose")

    # ---- code_stmt_in_markdown (#12064) ----------------------------------------
    # Positive control = the cell-15 fixture of PR #11952 verbatim; negatives =
    # the two LEGITIMATE renderings of the same code (indented-4 block, fenced
    # block) plus plain prose. Validates through scan_cell (the real entry
    # point), not just the regex.
    stmt_fixtures: list[tuple[str, str, bool]] = [
        ("PR #11952 cell 15 (Console.WriteLine stub, bare)",
         'Exercice 5 -- affichez la valeur.\nConsole.WriteLine("Exercice 5 a completer");\n',
         True),
        ("PT_11 cell 5 (parameters anchor, print())",
         '# Set True for real training on GPU.\n'
         'LOAD_MODEL_AND_TRAIN = False\n'
         'print(f"LOAD_MODEL_AND_TRAIN = {LOAD_MODEL_AND_TRAIN}")\n',
         True),
        ("same stub, indented 4 spaces (legit code block)",
         "Exercice 5 -- affichez la valeur.\n\n    Console.WriteLine(\"Exercice 5 a completer\");\n",
         False),
        ("same stub, inside a fence (legit code block)",
         "Exercice 5 -- affichez la valeur.\n\n```csharp\nConsole.WriteLine(\"Exercice 5 a completer\");\n```\n",
         False),
        ("plain prose (no statement line)",
         "# Titre\n\nUn paragraphe qui explique l'exercice, sans code nu.\n",
         False),
    ]
    for name, src, expected in stmt_fixtures:
        fired = any(f["rule"] == "code_stmt_in_markdown"
                    for f in scan_cell({"cell_type": "markdown", "source": src}))
        if fired != expected:
            failed.append(f"{name}: code_stmt_in_markdown fired={fired}, expected={expected}")
    if failed:
        print("selfcheck FAIL:", file=sys.stderr)
        for f in failed:
            print(f"  !! {f}", file=sys.stderr)
        return 1
    print("selfcheck OK: code_stmt_in_markdown fires on both observed forms "
          "(#11952 stub + PT_11 parameters anchor), silent on indented block / "
          "fence / prose")

    # ---- unclosed_bold (#12112) ------------------------------------------------
    # The six controls that validated the corpus scan: fires on the two
    # CONFIRMED defect shapes of #12112 (mid-word stray balancing an earlier
    # opener, bold opener with no closer); silent on the four legit renderings
    # (valid bold, SOFT line break = valid CommonMark, thematic break, code
    # span); fires again when a filet and a defect COEXIST in the same cell
    # (the filet exclusion must not silence a real defect next to it).
    bold_fixtures: list[tuple[str, str, bool]] = [
        ("unclosed bold, mid-word stray (rl_6b cell 19 shape)",
         "Le **bootstrap** est annule sur `terminated`. La valeur future reste "
         "une estim**ee valide.",
         True),
        ("unclosed bold opener, no closer (QC-Py-10 cell 31 shape)",
         "**Methode `CanEnterPosition()` : validation multi-niveaux.",
         True),
        ("valid bold",
         "Texte avec **gras valide** bien ferme.",
         False),
        ("soft line break (valid CommonMark)",
         "**gras sur\ndeux lignes** sans ligne vide.",
         False),
        ("thematic break line",
         "Paragraphe un.\n\n---\n\nParagraphe deux.",
         False),
        ("code span (literal stars)",
         "Texte avec `**pas du gras**` dedans.",
         False),
        ("filet + defect coexist in the same cell",
         "**gras valide** ici.\n\n---\n\nTexte avec **defaut",
         True),
    ]
    for name, src, expected in bold_fixtures:
        fired = any(f["rule"] == "unclosed_bold"
                    for f in scan_cell({"cell_type": "markdown", "source": src}))
        if fired != expected:
            failed.append(f"{name}: unclosed_bold fired={fired}, expected={expected}")
    if failed:
        print("selfcheck FAIL:", file=sys.stderr)
        for f in failed:
            print(f"  !! {f}", file=sys.stderr)
        return 1
    print("selfcheck OK: unclosed_bold fires on both confirmed #12112 shapes "
          "and on filet+defect coexistence; silent on valid bold / soft break / "
          "thematic break / code span")

    # ---- cjk_in_prose (#12110) --------------------------------------------------
    # Six controls that validate the corpus scan: fires on the THREE observed
    # defect shapes from #12110 (QC-Py-21 CJK glued to FR suffix, ICT-15e
    # morphological morpheme mid-word, Video-Operations-Basics arbitrary token),
    # silent on the THREE legitimate renderings (CJK inside a ``` fence = code
    # data, TTS cell with Japanese demo data, multilingual notebook stem).
    # Validates through scan_cell (the real entry point), not just the regex,
    # so a future refactor that drops the fence exclusion or the allowlist
    # break loudly on the corpus ground truth.
    #
    # The Audio/02-8 #12110 case (B) -- Japanese in a TTS test cell -- lives
    # in a CODE cell (cell#35), not markdown. scan_cell never sees it: the
    # markdown-only filter is itself the implicit exclusion. We test the
    # explicit fence + per-cell allowlist paths here; the code-cell exclusion
    # is the markdown filter that scan_cell already applies at line 638 (the
    # `if cell.get("cell_type") != "markdown": return []` early-return).
    cjk_fixtures: list[tuple[str, str, bool]] = [
        # ---- positives: defect shapes from #12110 inventory ----
        ("QC-Py-21 cell 9 (est刻意ée -- mid-FR-suffix CJK)",
         "La structure en **3 blocs** visible est刻意ée dans la simulation.",
         True),
        ("QC-Py-21 cell 51 (allocation plus均匀isée -- CJK glued to -isée)",
         "Présente une allocation beaucoup plus均匀isée que Mean-Variance.",
         True),
        ("Video-Operations-Basics cell 27 (chemin vidéo任意 -- mid-prose)",
         "Pour saisir un chemin vidéo任意, on appelle la fonction `pick()`.",
         True),
        # ---- negatives: legitimate CJK contexts (NOT prose defects) ----
        ("CJK inside ``` fence (legit code data)",
         "Voici la démo japonaise :\n\n```\nこんにちは、世界\n```\n",
         False),
        # Multilingual-stem exclusion is tested via scan_notebook (file
        # level), not scan_cell (cell level) -- the regex would otherwise fire
        # on the multilingual cell, by design (the file path is what excludes).
    ]
    for name, src, expected in cjk_fixtures:
        fired = any(f["rule"] == "cjk_in_prose"
                    for f in scan_cell({"cell_type": "markdown", "source": src}))
        if fired != expected:
            failed.append(f"{name}: cjk_in_prose fired={fired}, expected={expected}")
    if failed:
        print("selfcheck FAIL:", file=sys.stderr)
        for f in failed:
            print(f"  !! {f}", file=sys.stderr)
        return 1
    print("selfcheck OK: cjk_in_prose fires on the 3 #12110 defect shapes "
          "(QC-Py-21 mid-suffix, Video mid-prose) and is silent on fenced CJK; "
          "multilingual-stem exclusion tested via scan_notebook; code-cell "
          "exclusion is the markdown-only filter in scan_cell itself")

    # ---- source_list_broken_words (#12363) ------------------------------------
    # The ratchet for the INVERSE of the missing-newlines artifact: a repair
    # that re-splits a list may cut a word mid-word. Two positive controls:
    # (a) the realistic post-repair shape -- '\n' everywhere EXCEPT one
    # boundary that cuts a word, so missing-newlines is silent (breaks ==
    # expected) and ONLY this rule sees the split; (b) the verbatim issue
    # witness ["une phrase cou", "pee au milieu"], checked on the helper --
    # through scan_cell that shape also trips the co-occurring missing-
    # newlines collapse (0 breaks < expected), which claims the diagnosis
    # first; the organ detects the cell either way. Negatives: newline-
    # terminated segments, space-preserved join.
    broken_fixtures: list[tuple[str, list[str], bool]] = [
        ("post-repair shape: \\n adequate, ONE mid-word boundary",
         ["ligne un\n", "une phrase cou", "pee au milieu\n", "ligne trois\n"],
         True),
        ("newline-terminated segments (legit)",
         ["ligne complete\n", "suivante\n"],
         False),
        ("space-preserved join (legit)",
         ["foo ", "bar"],
         False),
    ]
    for name, src, expected in broken_fixtures:
        fired = any(f["rule"] == "source_list_broken_words"
                    for f in scan_cell({"cell_type": "markdown", "source": src}))
        if fired != expected:
            failed.append(f"{name}: source_list_broken_words fired={fired}, expected={expected}")
    if _broken_words_in_list(["une phrase cou", "pee au milieu"]) is None:
        failed.append("verbatim #12363 witness ['une phrase cou', 'pee au milieu'] "
                      "not seen by _broken_words_in_list")
    if failed:
        print("selfcheck FAIL:", file=sys.stderr)
        for f in failed:
            print(f"  !! {f}", file=sys.stderr)
        return 1
    print("selfcheck OK: source_list_broken_words fires on the post-repair "
          "mid-word boundary and the verbatim #12363 witness (helper level); "
          "silent on newline-terminated and space-preserved joins")
    # ---- repr_quoted_source_entries (#16221) -----------------
    # Positive: the canonical founding-incident line shape (JSON-dumped list
    # entry pasted into a markdown cell -- renders as escaped JSON, not
    # markdown). Negatives: (a) the same line inside a ```python fenced code
    # block (legit example, MUST be silent); (b) short narrative markdown that
    # incidentally starts with 4-space + " (legit config line / prose, MUST be
    # silent). Without these controls, the rule would over-fire on the corpus
    # of 25+ markdown cells containing `    "..."`,` config-style lines.
    repr_fixtures: list[tuple[str, str, bool]] = [
        ("c.1158-L1 canonical: heading + escape + closer",
         '    "# 4.2e -- section heading\\n",\n',
         True),
        ("plain ASCII repr-quoted entry",
         '    "no escape at all still quoted"\n',
         True),
        ("fenced Python example (legit)",
         "Voici l'exemple :\n\n```python\n"
         '    "# 4.2e -- section heading\\n",\n'
         "```\n",
         False),
        ("narrative with config-style line (legit)",
         '    "seed": -1,  # aleatoire, valeur fixe\n',
         False),
        ("short line below 20-char floor (silent)",
         '    "x",\n',
         False),
    ]
    for name, src, expected in repr_fixtures:
        lines = src.split("\n")
        fired = any(f["rule"] == "repr_quoted_source_entries"
                    for f in scan_cell({
                        "cell_type": "markdown",
                        "source": [ln + "\n" for ln in lines if ln != ""],
                    }))
        if fired != expected:
            failed.append(f"{name}: repr_quoted_source_entries fired={fired}, expected={expected}")
    if failed:
        print("selfcheck FAIL:", file=sys.stderr)
        for f in failed:
            print(f"  !! {f}", file=sys.stderr)
        return 1
    print("selfcheck OK: repr_quoted_source_entries fires on the canonical "
          "c.1158-L1 shape (heading + JSON-escape + list-separator) and on "
          "plain-ASCII entries; silent on fenced code block examples, narrative "
          "config-style lines, and short non-repr-quoted lines")

    # ---- math delimiters (#17380) -----------------------------------------------
    # Positives = la forme fondateure IIT-06 (avant commit 5242d81907) et les
    # deux classes WARN ; negatives = la forme CONVERTIE saine ($...$), le
    # delimiteur explique entre backticks, le bloc $$ multi-lignes, la macro
    # DANS un span math, le chemin Windows entre backticks, et les dollars
    # pairs. Valide a travers scan_cell (le vrai point d'entree).
    def _fired(rule: str, src: str) -> bool:
        return any(f["rule"] == rule
                   for f in scan_cell({"cell_type": "markdown", "source": src}))

    math_fixtures: list[tuple[str, str, str, bool]] = [
        # (name, rule, cell source, expected)
        ("IIT-06 founding form \\(S = \\mathbb{F}_p^n\\)",
         "math_paren_delims",
         "Soit $S$ l'ensemble défini par \\(S = \\mathbb{F}_p^n\\) dans le corps fini.\n",
         True),
        ("converted form $...$ is silent",
         "math_paren_delims",
         "Soit $S = \\mathbb{F}_p^n$ l'ensemble du corps fini.\n",
         False),
        ("delimiter explained inside backticks is silent",
         "math_paren_delims",
         "La syntaxe `\\(x\\)` n'est pas rendue par MathJax 3.\n",
         False),
        ("delimiter inside a fenced block is silent",
         "math_paren_delims",
         "Exemple :\n\n```latex\n\\(S = \\mathbb{F}_p^n\\)\n```\n",
         False),
        ("Sudoku-05 false positive: prose backslash + real paren is silent",
         "math_paren_delims",
         "Elle gere automatiquement les separateurs (/ ou \\\\) selon l'OS.\n",
         False),
        ("lone closer with no opener is silent (same FP class as Sudoku-05)",
         "math_paren_delims",
         "Le resultat \\) est affiche brut.\n",
         False),
        ("UNCLOSED opener fires (the pair bound lost it -- residual of 65c3f8a4)",
         "math_paren_delims",
         "Soit \\(S = \\mathbb{F}_p^n fini.\n",
         True),
        ("UNCLOSED ESCAPED opener fires too",
         "math_paren_delims",
         "On calcule \\\\(\\Phi ici.\n",
         True),
        ("bare macro in prose",
         "math_bare_macro",
         "La norme du vecteur v se note \\|v\\| et le saut \\Delta t.\n",
         True),
        ("macro inside $$ display span is silent (multi-line)",
         "math_bare_macro",
         "Le modèle :\n\n$$\n\\alpha + \\beta x = y\n$$\n\ndonne la droite.\n",
         False),
        ("macro inside $ inline span is silent",
         "math_bare_macro",
         "Le gain $\\alpha_i$ par acteur est sommé.\n",
         False),
        ("Windows path inside backticks is silent",
         "math_bare_macro",
         "Le log pointe `C:\\Users\\jsboi\\dev` comme racine.\n",
         False),
        ("odd dollar count (3 currency $)",
         "math_odd_dollars",
         "Les paliers sont $5, $10 et $20 selon la formule.\n",
         True),
        ("odd dollar count (unclosed inline math)",
         "math_odd_dollars",
         "La volatilité vaut $\\sigma_t ici, non fermée.\n",
         True),
        ("even dollar count is silent",
         "math_odd_dollars",
         "Comparer $x$ et $y$ puis conclure.\n",
         False),
        ("$$ display pair + inline pair is silent",
         "math_odd_dollars",
         "$$\na + b\n$$\n\net l'inline $c$ ferme la parite.\n",
         False),
    ]
    for name, rule, src, expected in math_fixtures:
        got = _fired(rule, src)
        if got != expected:
            failed.append(f"{name}: {rule} fired={got}, expected={expected}")
    if failed:
        print("selfcheck FAIL:", file=sys.stderr)
        for f in failed:
            print(f"  !! {f}", file=sys.stderr)
        return 1
    print("selfcheck OK: math rules fire on the IIT-06 \\(...\\) form, the bare "
          "macro and the odd-$ cell; silent on the converted $...$ form, "
          "backtick-quoted delimiters, fenced latex, $$-span macros and even-$ "
          "cells")

    # #17874 -- table-adjacent prose: the positive control is the EXACT two
    # lines of the founding incident (#17812 intermediate commit 5b4bab9981,
    # cell 11 l.10->l.11), not a paraphrase: a detection pattern validates on
    # its false negatives, not its hits (cf the #11630 postmortem above -- both
    # implementations calibrated on the first observed form and let the second
    # pass). Negatives: blank line separator, table continuation, fenced
    # adjacency, no-pipe predecessor.
    failed = []
    table_fixtures = [
        ("table-adjacent prose (5b4bab9981 cell 11 control)",
         "table_adjacent_prose",
         "| Equity finale | - | - | **169 273,80 $** (net 69.274 %) |\n"
         "Notation de la ligne `Probabilistic Sharpe` : le rapport QC porte le PSR en\n",
         True),
        ("prose after separator row also fires",
         "table_adjacent_prose",
         "| A | B |\n|---|---|\nlegende colle\n",
         True),
        ("blank line between table and note is silent",
         "table_adjacent_prose",
         "| A | B |\n|---|---|\n| 1 | 2 |\n\nNote apres la table.\n",
         False),
        ("table continuation row is silent",
         "table_adjacent_prose",
         "| A | B |\n|---|---|\n| 1 | 2 |\n| 3 | 4 |\n",
         False),
        ("fenced adjacency is silent",
         "table_adjacent_prose",
         "```\n| A | B |\nprose dans le fence\n```\n",
         False),
        ("prose after non-table line is silent",
         "table_adjacent_prose",
         "Un paragraphe.\nSuite du paragraphe.\n",
         False),
        ("math-notation line starting with | is not a table row (ICT-Dissociation FP)",
         "table_adjacent_prose",
         "lineaire : facteur ~2.7 entre 50 et 200 -- signature d'une amplification\n"
         "|a_eff|^T avec a_eff = 1.007 a peine au-dessus de 1. (3) C'est la\n"
         "preuve de non-trivialite annoncee : un test degenere serait insensible.\n",
         False),
        ("row without trailing pipe is not a table anchor",
         "table_adjacent_prose",
         "| a | b\nprose colle a une rangee sans pipe final.\n",
         False),
    ]
    for name, rule, src, expected in table_fixtures:
        got = _fired(rule, src)
        if got != expected:
            failed.append(f"{name}: {rule} fired={got}, expected={expected}")
    if failed:
        print("selfcheck FAIL:", file=sys.stderr)
        for f in failed:
            print(f"  !! {f}", file=sys.stderr)
        return 1
    print("selfcheck OK: table_adjacent_prose fires on the 5b4bab9981 cell-11 "
          "control (data row + separator row); silent on the blank-line "
          "separator, table continuation, fenced adjacency and non-table "
          "predecessors")

    # ---- naked_marker_heading (#23306) ------------------------------------------
    # The predicate is the FIXER's (`fix_hint_headings.py`), so the controls of
    # the two organs must agree or the detector sends a notebook to a fixer that
    # will not touch it. Three positives = the three observed shapes on the
    # corpus (with counter, bare marker, TODO). Negatives = the four shapes the
    # fixer deliberately leaves alone: `###` (legit section), `##` (level 2 is
    # not the giant one), an already-backticked marker, and a marker-word
    # heading with no colon (`# Note sur ...` is prose, not a marker line).
    # Plus a fenced control: `# Indice` inside a code block is literal code.
    naked_fixtures: list[tuple[str, str, bool]] = [
        ("bare marker with counter and colon",
         "# Etape 1 : ouvrir le fichier de donnees\n\nPuis lire la colonne.\n",
         True),
        ("bare marker without counter",
         "# Indice : la formule se simplifie en divisant par deux.\n",
         True),
        ("bare TODO with colon",
         "# TODO: completer la fonction ci-dessous.\n",
         True),
        ("h3 section (legit)",
         "### Indices\n\nCorps de la section.\n",
         False),
        ("h2 section (legit level, not the giant one)",
         "## Etape 2\n\nCorps de la section.\n",
         False),
        ("already backticked marker",
         "`# Indice` : la formule se simplifie.\n",
         False),
        ("marker word but no colon (prose heading)",
         "# Note sur les indices de la colonne\n\nCorps.\n",
         False),
        ("marker inside a fence is literal code",
         "Exemple de commentaire :\n\n```python\n# Indice : ceci est du code\n```\n",
         False),
    ]
    for name, src, expected in naked_fixtures:
        got = _fired("naked_marker_heading", src)
        if got != expected:
            failed.append(f"{name}: naked_marker_heading fired={got}, expected={expected}")
    if failed:
        print("selfcheck FAIL:", file=sys.stderr)
        for f in failed:
            print(f"  !! {f}", file=sys.stderr)
        return 1
    print("selfcheck OK: naked_marker_heading fires on the 3 observed shapes "
          "(counter / bare marker / TODO) and is silent on h3, h2, backticked "
          "markers, colon-less prose headings and fenced code")

    return 0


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


def scan_notebook(path: Path) -> list[dict]:
    try:
        nb = json.loads(path.read_text(encoding="utf-8"))
    except Exception as exc:  # noqa: BLE001 - report unreadable, don't crash the sweep
        return [{
            "file": str(path), "cell": -1, "rule": "unreadable",
            "severity": WARN, "message": f"cannot parse notebook: {exc}",
            "evidence": "", "hash": "",
        }]
    # #12110 -- multilingual notebooks (filename suffix _zh / _ja / _ko) are
    # ASSUMED to contain CJK legitimately. Skipping at the file level avoids
    # the per-cell allowlist having to enumerate every cell of every
    # translation target. Convention already enforced by translation-sync.yml.
    posix_path = str(path).replace("\\", "/")
    stem_lower = path.stem.lower()
    if any(stem_lower.endswith(suffix) for suffix in _CJK_LANG_SUFFIXES):
        return []
    out: list[dict] = []
    for i, cell in enumerate(nb.get("cells", [])):
        # #12110 -- per-(file, cell) allowlist for corpus-measured legitimate
        # cells (3 entries on main 2026-08-22: PT_11b 蒸馏 and 02-6-MiniMax 海螺3).
        # The allowlist is consulted AFTER scan_cell emits the finding (so the
        # cell is still scanned for OTHER rules like unclosed_bold), and only
        # filters out the cjk_in_prose finding, never the rest of the report.
        cell_findings = scan_cell(cell)
        cell_findings = [
            f for f in cell_findings
            if not (f["rule"] == "cjk_in_prose"
                    and (posix_path, i) in _CJK_ALLOWLIST)
        ]
        for f in cell_findings:
            f = dict(f)
            f["file"] = posix_path
            f["cell"] = i
            out.append(f)
    return out


def gather(root: Path) -> list[dict]:
    if root.is_file() and root.suffix == ".ipynb":
        return scan_notebook(root)
    findings: list[dict] = []
    # Delegue au marcheur canonique ``notebook_walk.iter_notebooks`` (#8650) :
    # SKIP_DIRS canonique + filtre git tracked_only + filtre sur le chemin
    # RELATIF a la racine. Immunise contre la classe #8858 (l'ancien filtre
    # ``".ipynb_checkpoints" in p.parts`` sur les composants ABSOLUS faisait
    # matcher le parent du depot sous un dossier nomme ``_archive/`` /
    # ``archive/`` et reduisait le scan au silence). Single-file pass-through
    # preserved above.
    for p in iter_notebooks(root):
        findings.extend(scan_notebook(p))
    return findings


def _quarto_render_list(quarto_yml: Path) -> list[Path]:
    """Files Quarto renders explicitly listed under ``project.render``.

    Returns relative paths (as they appear in the YAML). Empty list on a
    missing file, invalid YAML or missing key -- the caller falls back to the
    full repo scan. A missing PyYAML dependency is NOT an empty-list case:
    it raises RuntimeError naming the dependency, so a dead closure scan can
    never masquerade as "nothing to render" (#11850 -- pre-fix, a runner
    without pyyaml silently scanned 0 of 792 render-list entries while the
    error accused _quarto.yml of being empty/invalid).
    """
    if not quarto_yml.exists():
        return []
    try:
        import yaml  # local import: the script otherwise stays yaml-free
    except ImportError as exc:
        raise RuntimeError(
            "pyyaml is not installed -- the Quarto render-list cannot be read. "
            "This is a missing dependency (fix: pip install pyyaml), NOT an "
            "empty or invalid quarto-yml."
        ) from exc
    try:
        data = yaml.safe_load(quarto_yml.read_text(encoding="utf-8"))
    except yaml.YAMLError:
        return []
    render = (((data or {}).get("project") or {}).get("render") or [])
    out: list[Path] = []
    for entry in render:
        if not isinstance(entry, str):
            continue
        # Skip globs -- the scanner needs concrete paths. Globs like
        # ``*.qmd`` / ``README.md`` don't expand under safe_load anyway, but
        # leave them as-is to let the caller decide what to do.
        if any(c in entry for c in "*?["):
            continue
        out.append(Path(entry))
    return out


_NOTEBOOK_LINK_RE_CACHE: dict[str, re.Pattern[str]] = {}


def _notebook_link_pattern() -> re.Pattern[str]:
    """Regex that catches a relative link to a ``.ipynb`` file from markdown text.

    Three flavors covered by alternation: (a) markdown ](URL) · (b) href="URL" ·
    (c) bare URL preceded by space/quote. The match captures the WHOLE branch
    (prefix + URL); callers pass the result through ``_strip_branch_prefix``
    to extract just the URL. Char class ``[A-Za-z0-9_./-]`` covers relative
    paths + ``../``.

    Why not "one shared capture group" ? Python's regex engine numbers groups
    by POSITION across alternation branches -- three ``(url)`` groups means
    3 capture groups, NOT one. So the pattern uses a single outer named
    group ``url`` wrapping the alternation, and we strip the branch prefix
    post-match.

    The trailing lookahead ``(?=[\\s'"<>)]|[.,;:!?]|$)`` accepts EITHER a
    closing delimiter (``'``, ``"``, ``<``, ``>``, ``(``, ``)``, whitespace,
    end-of-text) OR a single terminal-punctuation character (``.``, ``,``,
    ``;``, ``:``, ``!``, ``?``). Without the punctuation
    class, a sentence-final bare link like ``voir foo.ipynb.`` would NOT
    match: the ``.`` is not in the original character class, so the regex
    stops short and the link falls out of the closure entirely. The
    post-match ``rstrip`` only fires AFTER the regex captures, so a missing
    capture is invisible to it -- exactly the silent-FN class that #11643
    reserves (cf. ``[[handrolled-pattern-set-undercounts-silently]]``).

    Note: the parenthesis-and-quote branches in the alternation (``](``
    and ``href="'") are markdown delimiters, not part of the URL;
    these already terminate at the closing ``)`` or ``"`` and need no
    punctuation extension. The punctuation class is for the bare-URL
    branch (``(?:^|[\\s\"'])+URL``) where a link ends in mid-prose.
    """
    if "main" not in _NOTEBOOK_LINK_RE_CACHE:
        url_nc = r"[A-Za-z0-9_./-]+\.ipynb"  # char class only, NO capture
        _NOTEBOOK_LINK_RE_CACHE["main"] = re.compile(
            r"(?P<url>" +
            r"\]\(" + url_nc +
            r"|href=['\"]" + url_nc +
            r"|(?:^|[\s\"'])" + url_nc +
            r")" +
            # Trailing context: closing delimiter (whitespace, quote, bracket,
            # end-of-text) OR a single terminal punctuation character (``.``,
            # ``,``, ``;``, ``:``, ``!``, ``?``). The punctuation class is
            # necessary for bare sentence-final links like ``... voir foo.ipynb.``
            # to match at all -- without it, the regex stops on ``.`` and the
            # post-match ``rstrip`` never sees the URL (#11643 FN reserve).
            r"(?=[\s'\"\)<>]|[.,;:!?]|$)",
            re.IGNORECASE,
        )
    return _NOTEBOOK_LINK_RE_CACHE["main"]


# Pre-built post-processor -- after a regex match, extract the trailing
# ``.ipynb`` URL from the branch prefix. Used by ``_notebook_targets_from_render_list``.
_NOTEBOOK_URL_TAIL = re.compile(r".*?([A-Za-z0-9_./-]+\.ipynb)\s*$")


def _strip_branch_prefix(matched: str) -> str:
    """Return the trailing ``.ipynb`` URL from a regex branch match.

    The regex captures one of ``](foo.ipynb)``, ``href="foo.ipynb"`` or
    ``[space]foo.ipynb``. We keep only the URL (``foo.ipynb``) by anchoring
    the suffix char class via ``_NOTEBOOK_URL_TAIL``.
    """
    m = _NOTEBOOK_URL_TAIL.match(matched)
    return m.group(1) if m else matched


def _notebook_targets_from_render_list(repo_root: Path, render_paths: list[Path]) -> set[Path]:
    """Compute the *closure* : notebooks reachable from a rendered page.

    Starts from the explicit render-list (ipynb/md/qmd files) and follows
    ``.ipynb`` links one hop out of the rendered .md/.qmd/.ipynb files. The
    result is the set of notebooks that Quarto will *transitively* render --
    which is precisely the set whose frontmatter defects corrupt the page
    (cf. #11630 : the PR that broke main didn't touch the broken notebook, it
    only added a link to it from a rendered README). Single-hop by design:
    Quarto's link rewriting is one-step (rendered file -> linked file -> its
    own .html), and the empirical incident on 2026-08-17 was one-hop.
    """
    targets: set[Path] = set()
    # Seed: explicit render-list entries that ARE notebooks.
    for p in render_paths:
        if p.suffix == ".ipynb":
            targets.add(p)
    # Follow links from rendered pages (.md / .qmd / .ipynb) to .ipynb targets.
    pattern = _notebook_link_pattern()
    for p in render_paths:
        if p.suffix not in (".md", ".qmd", ".ipynb"):
            continue
        abs_p = repo_root / p
        if not abs_p.exists():
            continue
        try:
            text = abs_p.read_text(encoding="utf-8")
        except Exception:
            continue
        # For notebooks, links live in markdown cell sources -- extract them
        # by scanning the raw JSON. Simpler: scan the whole file as text, the
        # regex tolerates either context (markdown link syntax or HTML href).
        for m in pattern.finditer(text):
            link = m.group("url") if "url" in m.groupdict() else m.group(0)
            link = _strip_branch_prefix(link)
            if not link:
                continue
            link = link.strip().rstrip(".,;:!?)")
            # Drop fragment / query.
            link = link.split("#", 1)[0].split("?", 1)[0]
            if not link:
                continue
            # Resolve relative to the rendered file's directory.
            try:
                target = (abs_p.parent / link).resolve()
            except Exception:
                continue
            try:
                rel = target.relative_to(repo_root.resolve())
            except ValueError:
                continue
            if rel.suffix == ".ipynb":
                targets.add(Path(rel))
    return targets


def gather_closure(repo_root: Path, quarto_yml: Path) -> list[dict]:
    """Scan only the Quarto closure (render-list + linked notebooks).

    See ``_notebook_targets_from_render_list`` for the definition. Returns the
    same finding shape as ``gather``. Empty list on YAML parse failure (the
    caller decides whether to fail or fall back -- the CLI exits 2 with a
    clear message). Raises RuntimeError when pyyaml is missing -- never
    report an empty closure for an unreadable dependency (#11850).
    """
    render_paths = _quarto_render_list(quarto_yml)
    if not render_paths:
        return []
    targets = _notebook_targets_from_render_list(repo_root, render_paths)
    findings: list[dict] = []
    for rel in sorted(targets):
        abs_p = repo_root / rel
        if not abs_p.exists():
            continue
        findings.extend(scan_notebook(abs_p))
    return findings


def load_baseline(path: Path) -> set[str]:
    if not path.exists():
        return set()
    data = json.loads(path.read_text(encoding="utf-8"))
    return set(data.get("hashes", []))



def _print_repair_hints(blocking: list) -> None:
    """Nomme la commande de reparation des regles qui en ont une (#12089).

    Ne dit RIEN pour les regles absentes de `RULE_REPAIR` : un garde qui
    suggererait une commande inoperante ferait perdre plus de temps qu'il n'en
    fait gagner. Les regles sans fixer sont listees a part, explicitement, pour
    que l'auteur sache que le silence est mesure et non un oubli.
    """
    rules = {f["rule"] for f in blocking}
    fixable = sorted(r for r in rules if r in RULE_REPAIR)
    manual = sorted(r for r in rules if r not in RULE_REPAIR)
    if fixable:
        print("\nReparation outillee :", file=sys.stderr)
        for rule in fixable:
            print(f"  [{rule}] {RULE_REPAIR[rule]}", file=sys.stderr)
        print(f"  {_REPAIR_SCOPE_NOTE}", file=sys.stderr)
    if manual:
        print("\nSans reparation outillee (edition manuelle de la cellule) : "
              + ", ".join(manual), file=sys.stderr)


def main(argv=None) -> int:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("root", nargs="?", default="MyIA.AI.Notebooks",
                    help="notebook file or directory to scan (default: MyIA.AI.Notebooks)")
    ap.add_argument("--check", action="store_true", help="exit 1 if any (new) ERROR is found")
    ap.add_argument("--report", action="store_true", help="human-readable listing")
    ap.add_argument("--json", action="store_true", help="machine-readable JSON output")
    ap.add_argument("--baseline", type=Path, default=None,
                    help="baseline JSON of known violations; --check fails only on NEW ones")
    ap.add_argument("--update-baseline", action="store_true",
                    help="write the current violation set to --baseline and exit")
    ap.add_argument("--severity", choices=[ERROR, WARN], default=None,
                    help="restrict output to this severity")
    ap.add_argument("--closure", action="store_true",
                    help="restrict scan to the Quarto closure: render-list + "
                         "notebooks reachable by .ipynb links from rendered "
                         "pages. The pre-#11630 main-line breakage happened "
                         "because the offending notebook was NOT in the "
                         "render-list -- it was only referenced as a link from "
                         "a rendered README. Repository-wide scan flags 351 "
                         "false-positive cells; the closure scan flags only "
                         "the ones that actually break a rendered page. See "
                         "#11630 for the rationale.")
    ap.add_argument("--quarto-yml", type=Path, default=Path("_quarto.yml"),
                    help="path to the Quarto project YAML (default: ./_quarto.yml)")
    ap.add_argument("--max-findings", type=int, default=200, metavar="N",
                    help="cap the human-readable findings listing (default: 200)")
    ap.add_argument("--selfcheck", action="store_true",
                    help="run the embedded positive/negative controls of the "
                         "yaml_block_open_no_close rule (BOTH observed forms: "
                         "FallacyDetection/02 `---` + content AND SL-8 "
                         "`---` + blank + title) and exit 1 on any miss "
                         "(#11630). No scan root required.")
    args = ap.parse_args(argv)

    if args.selfcheck:
        return _selfcheck()

    root = Path(args.root)
    if not root.exists():
        print(f"error: path not found: {root}", file=sys.stderr)
        return 2

    if args.closure:
        # Closure scan: Quarto render-list + notebooks reachable by .ipynb links
        # from any rendered page. See #11630. Repo-root = the directory holding
        # _quarto.yml (we resolve relative to the cwd, same as the YAML path).
        repo_root = args.quarto_yml.resolve().parent
        try:
            render_paths = _quarto_render_list(args.quarto_yml)
        except RuntimeError as exc:
            # Missing pyyaml -- name the dependency, never the YAML file
            # (#11850: this used to exit as "empty/invalid _quarto.yml").
            print(f"error: {exc}", file=sys.stderr)
            return 2
        if not render_paths:
            print(f"error: --closure requires a parseable {args.quarto_yml} "
                  f"with a project.render list; got empty/invalid", file=sys.stderr)
            return 2
        targets = _notebook_targets_from_render_list(repo_root, render_paths)
        print(f"--closure: render-list={len(render_paths)} closure-targets={len(targets)}", file=sys.stderr)
        findings = []
        for rel in sorted(targets):
            abs_p = repo_root / rel
            if abs_p.exists():
                findings.extend(scan_notebook(abs_p))
    else:
        findings = gather(root)
    if args.severity:
        findings = [f for f in findings if f["severity"] == args.severity]

    # ---- update baseline --------------------------------------------------------
    if args.update_baseline:
        if not args.baseline:
            print("error: --update-baseline requires --baseline PATH", file=sys.stderr)
            return 2
        hashes = sorted({f["hash"] for f in findings if f["hash"]})
        payload = {
            "_comment": "Baseline of known markdown-rendering violations. Burn down, do not grow. "
                        "Regenerate with: python scripts/notebook_tools/detect_markdown_rendering.py "
                        "--update-baseline --baseline <this file>",
            "count": len(hashes),
            "hashes": hashes,
        }
        args.baseline.write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8")
        print(f"baseline written: {len(hashes)} violations -> {args.baseline}")
        return 0

    baseline = load_baseline(args.baseline) if args.baseline else set()
    new_findings = [f for f in findings if f["hash"] not in baseline] if baseline else findings

    # ---- output -----------------------------------------------------------------
    if args.json:
        print(json.dumps({
            "total": len(findings),
            "new": len(new_findings),
            "baseline_size": len(baseline),
            "findings": findings,
        }, indent=2))
    elif args.report or not args.check:
        by_rule: dict[str, int] = {}
        for f in findings:
            by_rule[f["rule"]] = by_rule.get(f["rule"], 0) + 1
        print(f"scanned: {root}")
        print(f"violations: {len(findings)} total"
              + (f" ({len(new_findings)} new vs baseline of {len(baseline)})" if baseline else ""))
        for rule in sorted(by_rule):
            print(f"  {RULE_SEVERITY.get(rule, '?'):>5} {rule}: {by_rule[rule]}")
        shown = new_findings if baseline else findings
        max_findings = max(0, args.max_findings)
        print()
        for f in shown[:max_findings]:
            flag = "NEW " if (baseline and f["hash"] not in baseline) else ""
            print(f"  {flag}{f['severity'].upper():>5} {f['file']} cell#{f['cell']} [{f['rule']}]")
            print(f"        {f['evidence']}")
        if len(shown) > max_findings:
            print(f"  ... {len(shown) - max_findings} more")

    # ---- exit code --------------------------------------------------------------
    if args.check:
        blocking = [f for f in new_findings if f["severity"] == ERROR]
        if blocking:
            print(f"\nFAIL: {len(blocking)} new ERROR-level markdown-rendering violation(s).",
                  file=sys.stderr)
            for f in blocking[:50]:
                print(f"  {f['file']} cell#{f['cell']} [{f['rule']}] {f['evidence']}", file=sys.stderr)
            _print_repair_hints(blocking)
            return 1
        print("OK: no new ERROR-level markdown-rendering violations.")
    return 0


if __name__ == "__main__":
    # SIGPIPE-safe exit (#14590): when the consumer (head, less, |) closes the
    # pipe mid-listing, that is not a scan error. Redirect stdout to devnull so
    # the interpreter's final flush does not re-raise BrokenPipeError
    # ("Exception ignored in: <_io.TextIOWrapper ...>"), then exit 141
    # (128 + SIGPIPE), the shell convention.
    try:
        rc = main()
    except BrokenPipeError:
        devnull = os.open(os.devnull, os.O_WRONLY)
        os.dup2(devnull, sys.stdout.fileno())
        rc = 141
    raise SystemExit(rc)
