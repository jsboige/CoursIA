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
import json
import os
import re
import sys
from pathlib import Path

# Marcheur + SKIP_DIRS canonique centralises dans notebook_walk (#8650).
from notebook_walk import iter_notebooks  # noqa: E402

# La COUCHE DE BALAYAGE d'une cellule est un module PUR :
# `markdown_rendering_scan`. Il ne parle à PERSONNE (ni disque, ni réseau,
# ni horloge, ni journal) : il reçoit du texte ou des structures déjà lues
# et rend des structures. L'organe RÉ-EXPORTE les noms qu'il expose depuis
# le début -- les trois fonctions de surface (`scan_cell`,
# `_is_yaml_block_open_no_close`, `_unclosed_bold_cell`) et les aides que
# les scripts du dépôt importent (`_inside_fence_lines` pour
# `fix_hint_headings` et `fix_math_delims`, `_is_frontmatter_block` et
# `_is_repr_quoted_entry` pour les suites de test).
from prose.markdown_rendering_scan import (  # noqa: E402
    ERROR,
    RULE_SEVERITY,
    WARN,
    _broken_words_in_list,
    _inside_fence_lines,
    _is_frontmatter_block,
    _is_repr_quoted_entry,
    _is_yaml_block_open_no_close,
    _unclosed_bold_cell,
    scan_cell,
)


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
    ("MyIA.AI.Notebooks/GenAI/PostTraining/PT-11d-rlvr_multiseed-Python.ipynb", 5),
    ("MyIA.AI.Notebooks/GenAI/PostTraining/PT-11d-rlvr_multiseed-Python.ipynb", 19),
    ("MyIA.AI.Notebooks/GenAI/Video/02-Advanced/Video-02-6-Video-Architecture-Licensing-Python.ipynb", 1),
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
# La table est volontairement PARTIELLE : `reparation/fix_hr_separator.py` ne traite QUE le
# separateur `---` en tete de cellule. Les six autres regles n'ont pas de fixer
# outille, et leur absence ici EST le message — annoncer une reparation
# automatique pour une regle qui n'en a pas couterait plus cher que le silence.
RULE_REPAIR = {
    "yaml_block_open_no_close": (
        "python scripts/notebook_tools/reparation/fix_hr_separator.py --apply <notebook>"
    ),
    # #12109 : promue ERROR dans la meme PR que son fixer -- une regle bloquante
    # sans commande de reparation nommee fait redecouvrir le remede a chaque
    # auteur qui tombe dessus (c'est le constat qui a fonde cette table).
    "heading_in_list": (
        "python scripts/notebook_tools/reparation/fix_hint_headings.py --apply <notebook>"
    ),
    # #23306 : meme fixer, autre forme. Le script couvre les DEUX depuis #22477
    # (`--scan` les liste, `--apply` les repare dans le meme passage), et le
    # predicat de la regle est le sien -- signaler une cellule qu'aucune
    # commande ne repare serait le defaut que cette table existe pour eviter.
    "naked_marker_heading": (
        "python scripts/notebook_tools/reparation/fix_hint_headings.py --apply <notebook>"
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
        "python scripts/notebook_tools/reparation/fix_math_delims.py --apply <notebook>"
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
    # the last heading_in_list corpus FP (Search-10-SymbolicAutomata-Python c23) -- the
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
    # The predicate is the FIXER's (`reparation/fix_hint_headings.py`), so the controls of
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
