#!/usr/bin/env python3
"""Cure canonique des accents francais (registre #2876) — markdown-CELL-SOURCE STRICT.

Pourquoi cet outil existe
-------------------------
Le registre #2876 (restauration des accents francais) a accumule ~60 PRs manuelles,
chacune faite avec un **script ad-hoc non-committe**. Ces scripts ad-hoc sont la
source racine des regressions repetees qui ont mine le registre :

  - #7094/#7143/#7154/#7162/#7167/#7179 : scripts ad-hoc on accentue des
    **identifiants de code** (variables/parametres/proprietes) — HORS scope.
  - #7135/#7145 : scripts ad-hoc accentuent les **cibles de liens markdown**
    `](...ipynb)` -> lien casse (le fichier reel sur disque reste sans accent).
  - #7105/#7124/#7132 : scripts ad-hoc re-executent / regenerent les **outputs**
    et **execution_count** -> diff non-accents-only, re-execute des cellules.

Chaque regression = un script ad-hoc qui n'appliquait PAS les 4 bright-lines du
registre. Cet outil les applique PAR CONSTRUCTION :

  1. **markdown-cell-source ONLY** : `if cell_type != 'markdown': continue`.
     Les cellules code sont integres (ni identifiants, ni commentaires, ni stdout
     touches). C'est le contrat #2876 "markdown-only STRICT" (adjudication ai-01
     17/07).
  2. **skip link targets** : les spans `]( ... )` sont proteges (masques avant la
     cure, restaures apres). Accentuer une cible de lien la decoit du fichier reel
     sur disque (bright-line raffine ai-01 18/07).
  3. **skip code** : consequence de (1) — aucune cellule code n'est touchee.
  4. **skip outputs / execution_count** : seule la cle `source` de chaque cellule
     markdown est re-ecrite ; `outputs`, `execution_count`, `metadata` sont
     intacts. Diff = accents-only, jamais un delta de re-execution.

Comment ca marche
-----------------
Reutilise le dictionnaire CONSERVATEUR `ACCENT_PAIRS` + la regex de
`detect_accent_stripping.py` (source unique de la PAIRE stripped->accentue).
Ce dictionnaire n'inclut QUE les paires ou la forme *stripped* n'est PAS un mot
francais valide (ex. "parametre"->"parametre") : la restauration est donc non-
ambigue ("a"/"ou"/"la"/"tres" exclus car mots FR valides sans accent).

La restauration preserve la casse : le match reutilise `m.group(0)` tel quel pour
remplacer la sous-chaine matchee, et la suggestion est case-ajustee (capitalisee
si le match commence par une majuscule).

Usage
-----
    # dry-run : liste les cures prevues sans ecrire
    python restore_accents_canonical.py NB.ipynb --dry-run
    # applique en place (re-ecrit NB.ipynb)
    python restore_accents_canonical.py NB.ipynb
    # --check : exit 1 si des cures sont disponibles (CI-ready, n'ecrit rien)
    python restore_accents_canonical.py NB.ipynb --check
    # --check --scope : exit 1 aussi si le notebook contient deja des cures dans
    #                   des cellules CODE (signe qu'un script ad-hoc a precede)
    python restore_accents_canonical.py NB.ipynb --check --scope

Exit codes
----------
    0 -- rien a curer (ou mode non --check)
    1 -- cures disponibles (--check seulement)
    2 -- erreur (notebook illisible)

Voir aussi
----------
- detect_accent_stripping.py : la moitie DETECTION (dictionnaire + regex source).
- check_identifier_regression.py : le GATE anti-regression-identifiant (vet les
  PRs accents pour le over-reach code, complementaire de cette cure defensive).
- Memoires : issue-2876-scope-boundary-markdown-vs-code-pending-adjudication
"""
from __future__ import annotations

import argparse
import json
import re
import sys
import unicodedata
from pathlib import Path

# Reutilisation de la source unique de verite : dictionnaire + regex de detection.
sys.path.insert(0, str(Path(__file__).resolve().parent))
import detect_accent_stripping as das  # noqa: E402

ACCENT_PAIRS = das.ACCENT_PAIRS
# La regex matche les formes *stripped* (frontieres de mot, insensible casse).
_CURE_RE = das._build_regex()

# Regex protegeant les spans de cible de lien markdown : ]( ... ). On MASQUE ces
# spans avant la cure (remplace par un placeholder sans lettres accentuables) et
# on les restaure apres, pour ne JAMAIS accentuer une cible de lien/chemin/URL.
# Couvre [display](target), ![alt](src), et les refs de type ](url "title").
# On matche depuis le `](` jusqu'a la parenthese fermante (greedy minimal sur la
# meme ligne ; les liens markdown ne contiennent pas de ")" nu dans la cible).
_LINK_TARGET_RE = re.compile(r"\]\([^)]*\)")
# #14613 point 4 (porte de la cure #14139 dans l'organe canonique) : les spans
# de code inline `...` et les URLs NUES (hors cible de lien) sont masques au
# meme titre que les cibles de lien. Un mot du dictionnaire dans un span de code
# (nom de variable, argument CLI) ou dans le chemin d'une URL n'est pas de la
# prose -- l'accentuer casse le code ou le lien. Ces masques vivent dans le
# COEUR `_cure_line` (pas seulement l'adaptateur decks) : le chemin notebook en
# beneficie aussi, uniformement.
_INLINE_SPAN_RE = re.compile(r"`[^`\n]*`")
_BARE_URL_RE = re.compile(r"\bhttps?://\S+")
# #21277 (suite) : une CITATION -- blockquote `>` ou guillemets «...» / "..." --
# n'est curee que si elle porte sa PROPRE preuve de contexte francais. Sans cette
# garde, une citation anglaise dans une cellule francaise herite du contexte FR de
# la cellule (`cell_fr`, ≥2 marqueurs sur la cellule entiere) et y est "corrigee" :
# `element` -> `element` (signal c.6757419949, Riemann200/13-bernoulli cellule 15).
# La preuve se mesure sur le TEXTE DE LA CITATION, jamais sur la cellule : une
# phrase anglaise n'y porte aucun mot-outil FR, donc elle traverse la cure intacte.
_BLOCKQUOTE_RE = re.compile(r"^\s{0,3}>\s?(.*)$")
# guillemets : francais «...» et doubles "..." (les deux sont des citations)
_INLINE_QUOTE_RE = re.compile(r"«[^»\n]*»|\"[^\"]*\"")

# #17222 : un libelle de lien qui NOMME le fichier cible porte le meme defaut
# qu'une cible accentuee (#7135/#7145) -- l'accentuer le decouple du fichier
# reel. Cas mesure sur la serie PyMC : [PyMC-09-Model-Selection] rendait
# [PyMC-09-Model-Sélection](PyMC-09-Model-Selection.ipynb), un libelle qui
# nomme un carnet qui n'existe pas. Regle : le libelle est masque quand son
# texte (casse et espaces normalises) est contenu dans la cible du meme lien.
# Le test est volontairement conservateur -- laisser une prose non curee est
# benin, corrompre une reference de fichier ne l'est pas.
_LABELLED_LINK_RE = re.compile(r"\[([^\]\n]*)\](\([^)\n]*\))")

# #30354 -- trois guards mesures sur la tranche QuantConnect/Python, ou la cure a
# accentue 24 occurrences qui doivent rester ASCII. Chacune est une FAMILLE, pas
# un cas isole : les corriger par une liste d'exceptions aurait laisse la famille
# ouverte a la tranche suivante.
#
# G1 -- IDENTIFIANTS. `Resolution.Daily`, `UniverseSettings.Resolution`,
# `sklearn.decomposition.PCA`, `Resolution/Expiry`, `nouvelles_donnees`,
# `Prix_il_y_a_N_periodes`, `z_credit`. Un identifiant accentue ne compile pas et
# ne resout pas : ces formes vivent souvent HORS span de code (gras, tableau,
# puce), donc `_INLINE_SPAN_RE` ne les couvre pas. Le masque est volontairement
# LARGE (tout token pointe / a slash unique / a underscore) : sous-curer une
# puce est benin, accentuer un identifiant ne l'est pas.
_DOTTED_RE = re.compile(r"(?<![\w.])\w+(?:\.\w+)+")
_SLASH_PAIR_RE = re.compile(r"(?<![\w/])\w+/\w+(?![\w/])")
_UNDERSCORE_RE = re.compile(r"(?<!\w)\w*_\w+(?!\w)")
_IDENTIFIER_RE = re.compile(
    "(?:{}|{}|{})".format(_DOTTED_RE.pattern, _SLASH_PAIR_RE.pattern,
                          _UNDERSCORE_RE.pattern))

# G2 -- TITRES. `*A New Interpretation of Information Rate*`,
# `*The Evaluation and Optimization of Trading Strategies*`,
# `*An Empirical Evaluation of Accounting Income Numbers*`, `"Portfolio
# Selection"`. Un titre anglais est un NOM : ses mots sont aussi des mots de la
# table (`Evaluation` -> `Evaluation` accentue) et la cellule francaise qui le
# porte fournit la preuve FR qui autorise la cure. Le span italique n'etait
# masque par RIEN, et la citation ne l'etait que sur le signal `_is_english_quote`
# -- absent de « Portfolio Selection » (aucun mot-outil anglais).
_ITALIC_SPAN_RE = re.compile(r"\*\*[^*\n]+\*\*|\*[^*\n]+\*")
_CAP_WORD_RE = re.compile(r"[A-Za-zÀ-ɏ][\w'’-]*")


def _deaccent(text: str) -> str:
    """Forme sans diacritique (comparaison libelle <-> cible de lien, G1)."""
    decomposed = unicodedata.normalize("NFKD", text)
    return "".join(c for c in decomposed if not unicodedata.combining(c))


def _is_name_span(text: str) -> bool:
    """True si le span ressemble a un NOM/TITRE plutot qu'a de la prose FR (G2).

    Deux caps au moins (un titre anglais en porte toujours) ET aucun mot-outil
    francais : `*Precision*` (1 cap) ou `*Boucle temporelle*` (0 cap) restent
    cures normalement, `*Portfolio Selection*` et `*A New Interpretation of
    Information Rate*` sont masques.
    """
    if _is_english_quote(text):
        return True
    caps = [w for w in _CAP_WORD_RE.findall(text) if w[:1].isupper()]
    return len(caps) >= 2 and not _fr_markers(text.lower())


# G1bis -- un libelle qui NOMME le fichier cible peut porter de la prose autour
# du nom (`[Precedent : QC-Py-05-Universe-Selection <<](./QC-Py-05-Universe-
# Selection.ipynb)`, les 8 breadcrumbs de la tranche). L'ancien test exigeait que
# le libelle ENTIER soit contenu dans la cible : faux des qu'un prefixe ou un
# chevron l'entoure, et le nom accentue se decouplait du fichier reel. Test
# retenu : au moins un MOT (4 lettres et plus, diacritiques retires) du libelle
# figure dans la cible.
_LABEL_WORD_RE = re.compile(r"[A-Za-zÀ-ɏ][\w-]{3,}")

# G3 -- TITRE EN PROSE NUE. `- Markowitz, H. (1952). Portfolio Selection. The
# Journal of Finance ...` n'a ni italique ni guillemets : aucune garde de span ne
# le voit, et la cellule francaise fournit la preuve FR qui autorise la cure.
# Discriminant typographique : une forme CAPITALISEE appartenant a une suite de
# mots capitalises non francais, elle-meme ouverte par un separateur de segment
# (`. ! ? , ;`), est un NOM. Deux contre-exemples figes : `Le Parametre general`
# (le mot precedent est un mot-outil FR, la cure passe) et `title: "Web
# Semantique"` (titre en casse de titre, ouvert par un guillemet, pas par un
# separateur -- la cure passe).
_PRECEDING_WORD_RE = re.compile(r"([A-Za-zÀ-ɏ][\w'’-]*)[ \t]+$")
_SEGMENT_END = ".!?,;"

# G4 -- LIBELLE DE LIEN EN TITRE ANGLAIS. Mesure sur la tranche QC/Python
# (#30354) : `[QCAlgorithm API Reference](...)`, `[History API Reference]`,
# `[Greeks Reference]`, `[QuantBook API Reference]`. Le libelle est le TITRE
# d'une page de documentation anglaise ; `_mask_filename_label` ne le voit pas
# (il ne nomme aucun fichier) et la preuve FR de la cellule autorise la cure ->
# `API Reference` devenait `API Référence`. Discriminant : celui de G2
# (`_is_name_span` : >= 2 capitalises, aucun mot-outil FR), qui laisse
# `[le modele de selection]` curable.

# G5 -- GLOSE DE TRADUCTION `mot (Mot)`. `crypto (Crypto)`, `forex (Forex)` : une
# forme capitalisee entre parentheses IMMEDIATEMENT apres son equivalent francais
# nomme le terme anglais, ce n'est pas de la prose. Mesure : 2 occurrences dans
# la tranche QC/Python, les deux sur-curees. Test : les deux formes sont egales
# une fois deaccentuees, la premiere minuscule, la seconde capitalisee -- une
# parenthese de prose (`le modele (nouveau)`) ne peut pas le satisfaire.
_GLOSS_RE = re.compile(r"(\b[A-Za-zÀ-ɏ][\w'’-]*)(\s*)\(([A-Za-zÀ-ɏ][\w'’-]*)\)")

# G6 -- TETE DE TITRE. `### Piège classique : Resolution mismatch` : dans un
# TITRE markdown, une forme ASCII capitalisee de la table CONTEXTUELLE qui suit
# un separateur `:` est le TERME nomme par le titre, pas la prose francaise.
# Hors titre, la meme forme reste curee (`> **Reference** : Voir ...` garde sa
# cure) : c'est le seul endroit ou la casse et la preuve FR de cellule se
# contredisent. Le titre entier n'est pas gele -- `### Proprietes de
# CoarseFundamental` garde ses deux cures.
_HEADING_PREFIX_RE = re.compile(r"^\s{0,3}#{1,6}\s")
_CAP_WORD_ASCII_RE = re.compile(r"\b[A-Z][a-z]{2,}\b")


def _in_name_run(masked: str, start: int, match: str) -> bool:
    """True si `match` (capitalise) prolonge une suite de mots capitalises (G3)."""
    if not match[:1].isupper():
        return False
    pos = start
    run_start = None
    while True:
        prev = _PRECEDING_WORD_RE.search(masked[:pos])
        if prev is None or not prev.group(1)[:1].isupper():
            break
        if _FR_MARKER_RE.fullmatch(prev.group(1).lower()) is not None:
            break
        pos = prev.start()
        run_start = pos
    if run_start is None:
        return False
    head = masked[:run_start].rstrip()
    return bool(head) and head[-1] in _SEGMENT_END


def _preserve_case(match_str: str, suggestion: str) -> str:
    """Ajuste la casse de la suggestion a celle du match.

    Le dictionnaire est en minuscules ; si le match original commence par une
    majuscule (ex. 'Parametre' en debut de phrase), on capitalise la suggestion.
    Le tout-majuscule (rare en prose FR) est aussi preserve.
    """
    if match_str.isupper() and len(match_str) > 1:
        return suggestion.upper()
    if match_str[0].isupper():
        return suggestion[0].upper() + suggestion[1:]
    return suggestion


def _cure_line(line: str, fr_context: bool = False) -> tuple[str, int]:
    """Cure une ligne de markdown : accentue les formes stripped dans la PROSE,
    en protegeant les cibles de liens ]( ... ), les spans de code inline et les
    URLs nues (#14613 point 4).

    `fr_context` porte la preuve de contexte francais quand l'appelant la
    connait a un grain plus large que la ligne (cellule de carnet, #21277) :
    une puce `- Representation : PDDL 2.1+` n'a aucun mot-outil et serait sinon
    laissee non curee dans une cellule francaise.

    #21277 (suite) : les citations (blockquote `>`, guillemets «...» / "..."
    inline) sont curees sur leur PROPRE preuve FR ; une citation anglaise
    traverse la cure intacte, meme dans une cellule francaise.

    Retourne (ligne_curee, n_cures).
    """
    # 1. extraire + masquer les zones non-prose. Chaque span protege est remplace
    # par un placeholder indexe qui ne peut matcher aucun mot du dictionnaire
    # (lettres uniquement). Le contenu original est preserve tel quel dans la
    # liste masked_spans, restaure byte-identique a l'etape 3.
    masked_spans: list[str] = []

    def _mask(m):
        masked_spans.append(m.group(0))
        return "\x00MS{}\x00".format(len(masked_spans) - 1)

    # 1bis. #21277 (suite) : les citations. Un blockquote `>` n'est cure que sur
    # sa PROPRE preuve FR ; un blockquote anglais (aucun mot-outil FR dans son
    # texte) est retourne tel quel -- c'est le FP fondeur (Riemann200/13-bernoulli
    # cellule 15, signal c.6757419949 : `element` -> `element` dans une citation
    # anglaise d'une cellule francaise).
    bq = _BLOCKQUOTE_RE.match(line)
    if bq:
        if _is_english_quote(bq.group(1)):
            return line, 0  # citation anglaise : non curee, masquee en bloc
        fr_context = True  # citation francaise : curee sur sa propre preuve
    # (les guillemets inline sont masques plus bas, APRES les spans de
    #  lien/code/URL -- voir #25613 : un titre de lien entre guillemets masque
    #  en premier creait un placeholder imbrique que la restauration ne levait
    #  pas -> fuite \x00MS0\x00 dans la cible du lien)

    def _mask_filename_label(m):
        label, target = m.group(1), m.group(2)
        flat_target = _deaccent(target).lower()
        stripped = _deaccent(label.strip().lower())
        # (a) ancien test : le libelle entier est contenu dans la cible.
        whole = bool(stripped) and stripped in flat_target
        # (b) G1bis (#30354) : un mot en forme de NOM DE FICHIER (chiffre ou
        # tiret) du libelle figure dans la cible -- couvre les breadcrumbs
        # `[Precedent : QC-Py-05-Universe-Selection <<](...)`. Le garde de forme
        # laisse la prose (« le modele de selection ») curable.
        filelike = any(
            any(c.isdigit() or c == "-" for c in w) and w.lower() in flat_target
            for w in _LABEL_WORD_RE.findall(_deaccent(label)))
        # (c) G4 (#30354) : le libelle est le TITRE d'une page anglaise
        # (`[QCAlgorithm API Reference](https://...)`).
        title = _is_name_span(label)
        if whole or filelike or title:
            masked_spans.append("[" + label + "]")
            ph_label = "\x00MS{}\x00".format(len(masked_spans) - 1)
            # La cible est masquee dans TOUS les cas (#31363). Rendre
            # `ph_label + target` consommait le `](` que `_LINK_TARGET_RE`
            # exige, donc la cible sortait de la protection de cette garde :
            # `[Version C#](...-Reseau-...ipynb)` (libelle en forme de NOM,
            # branche `title`) rendait un href accentue, qui ne resout plus.
            masked_spans.append(target)
            ph_target = "\x00MS{}\x00".format(len(masked_spans) - 1)
            return ph_label + ph_target
        return m.group(0)

    labelled = _LABELLED_LINK_RE.sub(_mask_filename_label, line)
    masked = _LINK_TARGET_RE.sub(_mask, labelled)
    masked = _INLINE_SPAN_RE.sub(_mask, masked)
    masked = _BARE_URL_RE.sub(_mask, masked)
    masked = _PROTECTED_TERMS_RE.sub(_mask, masked)
    # G1 (#30354) : identifiants pointes / a slash / a underscore, hors span de
    # code (gras, tableau, puce). Masques AVANT les citations : ces tokens ne
    # portent pas de prose.
    masked = _IDENTIFIER_RE.sub(_mask, masked)

    # G5 (#30354) : glose de traduction `mot (Mot)` -- seul le terme entre
    # parentheses est masque, l'equivalent francais garde sa cure.
    def _mask_gloss(m):
        fr, gap, en = m.group(1), m.group(2), m.group(3)
        if not fr[:1].islower() or not en[:1].isupper():
            return m.group(0)
        if _deaccent(fr).lower() != _deaccent(en).lower():
            return m.group(0)
        masked_spans.append("(" + en + ")")
        return fr + gap + "\x00MS{}\x00".format(len(masked_spans) - 1)

    masked = _GLOSS_RE.sub(_mask_gloss, masked)

    # G6 (#30354) : dans un TITRE, l'element capitalise qui suit le dernier
    # separateur `:` est le TERME nomme, pas de la prose.
    if _HEADING_PREFIX_RE.match(masked):
        colon = masked.rfind(":")
        if colon != -1:
            head, tail = masked[:colon + 1], masked[colon + 1:]

            def _mask_title_term(m):
                word = m.group(0)
                if (_deaccent(word) == word
                        and word.lower() in CONTEXTUAL_PAIRS):
                    masked_spans.append(word)
                    return "\x00MS{}\x00".format(len(masked_spans) - 1)
                return word

            masked = head + _CAP_WORD_ASCII_RE.sub(_mask_title_term, tail)

    # G2 (#30354) : span italique ou gras qui est un NOM/TITRE anglais.
    def _mask_name_span(m):
        if _is_name_span(m.group(0)):
            masked_spans.append(m.group(0))
            return "\x00MS{}\x00".format(len(masked_spans) - 1)
        return m.group(0)

    masked = _ITALIC_SPAN_RE.sub(_mask_name_span, masked)
    # guillemets inline «...» / "..." : masques s'ils ne portent PAS de preuve
    # FR, UNIQUEMENT dans un contexte deja francais (fr_context), et APRES les
    # spans de lien/code/URL ci-dessus -- une citation en PROSE seule. Un titre
    # de lien entre guillemets est deja masquee en bloc par `_LINK_TARGET_RE` ;
    # le masquer en premier (l'ordre ancien) creait un placeholder imbrique que
    # la restauration n'aurait pas levé -> fuite \x00MS0\x00 (#25613).
    if fr_context:
        def _mask_quote(m):
            # G2 (#30354) : `_is_name_span` elargit `_is_english_quote` aux
            # titres sans mot-outil anglais (« Portfolio Selection »).
            if _is_name_span(m.group(0)):
                masked_spans.append(m.group(0))
                return "\x00MS{}\x00".format(len(masked_spans) - 1)
            return m.group(0)  # citation FR : reste curee
        masked = _INLINE_QUOTE_RE.sub(_mask_quote, masked)
    # Zone grise FR/EN : sans preuve de contexte francais, les formes en
    # collision sont masquees (elles traverseront la cure intactes).
    masked = _mask_en_colliding(masked, masked_spans, fr_context)

    # 2. curer la prose (hors spans masques)
    n = [0]

    def _repl(m):
        key = m.group(0).lower()
        suggestion = ACCENT_PAIRS.get(key)
        if suggestion is None:
            return m.group(0)
        if _in_name_run(masked, m.start(), m.group(0)):
            return m.group(0)  # G3 : maillon d'un NOM/TITRE anglais
        n[0] += 1
        return _preserve_case(m.group(0), suggestion)

    # #21277 : formes hors table canonique -- curees UNIQUEMENT sur preuve de
    # contexte francais (ce sont aussi des mots anglais valides). Sans preuve,
    # elles traversent la ligne intactes.
    if fr_context:
        def _repl_ctx(m):
            suggestion = CONTEXTUAL_PAIRS.get(m.group(0).lower())
            if suggestion is None:
                return m.group(0)
            if _in_name_run(masked, m.start(), m.group(0)):
                return m.group(0)  # G3 : maillon d'un NOM/TITRE anglais
            n[0] += 1
            return _preserve_case(m.group(0), suggestion)

        masked = _CONTEXT_RE.sub(_repl_ctx, masked)

    cured = _CURE_RE.sub(_repl, masked)

    # 3. restaurer les spans proteges (byte-identiques a l'original)
    # Restaurer les contenants avant leurs spans internes déjà masqués.
    for i in reversed(range(len(masked_spans))):
        cured = cured.replace("\x00MS{}\x00".format(i), masked_spans[i], 1)
    return cured, n[0]


def _cure_source(source) -> tuple[object, int]:
    """Cure le `source` d'une cellule (list[str] nbformat ou str).

    Retourne (nouveau_source, n_cures) en PRESERVANT le type original
    (list reste list, str reste str) et la structure nbformat (chaque element
    de la liste garde son saut de ligne final eventuel).
    """
    if isinstance(source, str):
        lines = source.split("\n")
        cured_lines = []
        total = 0
        in_fence = False
        # #21277 : preuve de contexte FR au grain CELLULE (deux marqueurs
        # distincts), heritee par chaque ligne -- une puce `- Representation :`
        # n'a aucun mot-outil propre.
        cell_fr = _fr_context_cell(source)
        for ln in lines:
            # #14613 point 4 : une fence reproduit souvent une sortie LITTERALE
            # de programme (« Entrainement PPO ... : eval deterministe finale =
            # 418.9 », fences 22/24 de #14139). Accentuer une transcription
            # d'execution la falsifie (Stop & Repair, secrets-hygiene regle 6) :
            # les lignes de fence (delimiteurs inclus) ne sont JAMAIS curees.
            if _FENCE_RE.match(ln):
                cured_lines.append(ln)
                in_fence = not in_fence
                continue
            if in_fence:
                cured_lines.append(ln)
                continue
            cl, n = _cure_line(ln, fr_context=cell_fr)
            cured_lines.append(cl)
            total += n
        return "\n".join(cured_lines), total
    # list nbformat : chaque chunk peut porter son \n final. On cure CHAQUE CHUNK
    # IN-PLACE (split le chunk en lignes, cure chaque ligne, rejoinde), SANS JAMAIS
    # concatener les chunks entre eux. Pourquoi : un join global -> split -> re-chunk
    # perd l'alignement quand un chunk est un separateur de paragraphe nu ("\n") — le
    # re-decoupage l'absorbe et COLLAPSE les paragraph breaks markdown ("\n\n" -> "\n").
    # Bug firsthand sur Infer-14 (28/33 cellules avec paragraph breaks collapsees,
    # po-2024 c.634) : le chunk standalone "\n" disparait. La cure per-chunk preserve
    # byte-pour-byte la structure de liste (boundaries chunk + trailing \n + blank-line
    # separators) ET applique les accents ligne-par-ligne dans chaque chunk.
    original = list(source)
    new_chunks = []
    total = 0
    # #21277 : contexte FR de la CELLULE, calcule sur la source entiere (les
    # chunks sont joints pour la mesure seulement, jamais pour la reecriture).
    cell_fr = _fr_context_cell("".join(original))
    in_fence = False  # l'etat persiste d'un chunk a l'autre de la MEME cellule
    for chunk in original:
        lines = chunk.split("\n")
        cured_lines = []
        for ln in lines:
            if _FENCE_RE.match(ln):
                cured_lines.append(ln)
                in_fence = not in_fence
                continue
            if in_fence:
                cured_lines.append(ln)
                continue
            cl, n = _cure_line(ln, fr_context=cell_fr)
            cured_lines.append(cl)
            total += n
        new_chunks.append("\n".join(cured_lines))
    if new_chunks == original:
        return original, 0  # rien change -> retourner l'original byte-identique
    return new_chunks, total


# --------------------------------------------------------------------------
# Adaptateur markdown pur (.md) — decks Slidev, Epic #11508 lot L1.
#
# Pourquoi un adaptateur et pas un second outil : `accent-cure-defense-in-depth.md`
# interdit la cure ad-hoc, qui est la cause racine de chaque regression #2876.
# Le coeur (`_cure_line`, masquage des cibles de liens, preservation de casse) est
# reutilise tel quel ; seules les ZONES A PROTEGER changent entre un notebook et
# un deck.
#
# Mesure qui a motive ces masques, prise en lecture seule sur les 18 decks de
# `slides/` le 2026-08-17 (detail sur l'issue #11508) : la cure notebook appliquee
# telle quelle proposait 979 cures, dont 146 STRUCTURELLEMENT fausses. La plus
# grave etait unanime :
#
#     theme: ../theme-ia101      ->      theme: ../theme-ia101   (accentue)
#
# `theme:` est la cle de configuration Slidev, ligne 2, presente dans 18 decks
# sur 18. La cure cassait donc CHAQUE deck. Ce n'est pas un defaut du coeur : il
# a ete ecrit pour la `source` de cellules nbformat, ou aucun frontmatter YAML
# n'apparait.
#
# Quatre zones protegees, chacune adossee a un faux positif mesure :
#   - frontmatter YAML (document + par-slide)  : 46 occurrences
#   - blocs de code ``` / ~~~                  : 64 occurrences
#   - code inline `...`                        : 30 occurrences
#   - attributs HTML src=/href=/style=         :  6 occurrences
#
# `alt=` est DELIBEREMENT laisse curable : l'inventaire de #11508 demande
# explicitement de curer le texte alternatif (lu par les lecteurs d'ecran et
# l'indexation), et les commentaires HTML le sont aussi — verifie sur
# `S1-argumentation:144`.

_FENCE_RE = re.compile(r"^\s{0,3}(?:```|~~~)")
_SEPARATOR_RE = re.compile(r"^-{3,}\s*$")
# Une ligne de frontmatter : `cle:` eventuellement indentee, ou une continuation
# indentee / un item de liste sous une cle.
_YAML_KEY_RE = re.compile(r"^\s*[A-Za-z_][\w.-]*\s*:")
_YAML_CONT_RE = re.compile(r"^(?:\s+\S|\s*-\s)")
_INLINE_CODE_RE = re.compile(r"`[^`\n]*`")
# Cles de frontmatter dont la VALEUR est du texte AFFICHE par Slidev : `title`
# alimente l'onglet du navigateur et les metadonnees du PDF exporte, `info` le
# panneau d'information. Les laisser sous le masque global protegeait donc de la
# prose visible — mesure le 2026-08-18 sur les 18 decks : 8 lignes, dont
# `title: "Intelligence Artificielle - Theorie des jeux"` et
# `title: "Web Semantique - dotNetRDF & Python"`. Le deck exportait « Theorie »
# dans ses propres metadonnees PDF.
#
# Toutes les AUTRES cles restent protegees en bloc, sans exception : `theme:`,
# `layout:`, `class:`, `src:`, `transition:` sont de la configuration, et une
# seule d'entre elles accentuee casse le deck (c'est le faux positif fondateur).
# La liste est donc une whitelist de prose, jamais une blacklist de config.
_YAML_PROSE_RE = re.compile(r"^(\s*(?:title|info)\s*:\s*)(\S.*)$")
# src / href / style / class / id : jamais de prose. `alt` en est ABSENT a dessein.
_HTML_ATTR_RE = re.compile(
    r"""\b(?:src|href|style|class|id|width|height|data-[\w-]+)\s*=\s*(?:"[^"]*"|'[^']*')""",
    re.IGNORECASE,
)

# Zone grise FR/EN : formes du dictionnaire qui sont AUSSI des mots anglais valides
# (`strategies`, `execution`, `role`, `iteration`...). Mesure #11508 (commentaire
# de l'inventaire) : ~15 formes, dont les FP reels ASPIC *Structured Preferences*,
# Boole *Mathematical Theories*, **Value/Policy Iteration**. Une cure sans garde
# accentue une ligne entierement anglaise (« The strategies of execution and the
# role of the model » -> « The stratégies of exécution and the rôle of the model »,
# mesure firsthand sur l'adaptateur #11548). La detection NEGATIVE (chercher des
# mots-outils anglais) sous-detecte : « - **Value Iteration** » n'en porte aucun.
# On exige donc la PREUVE POSITIVE d'un contexte francais (mot-outil univoquement
# FR sur la ligne) pour curer une forme en collision — doctrine
# accent-cure-defense-in-depth : ne pas toucher vaut mieux que risquer.
_EN_COLLIDING_FORMS = {
    "strategies", "execution", "executions", "experience", "experiences",
    "preferences", "preference", "role", "roles", "selection",
    "iteration", "iterations", "theories", "theorie", "scenarios",
    "element", "elements", "difference", "differences",
    "operations", "operation", "categories", "categorie",
    "theme", "themes", "different", "generation", "generations",
    "scenario", "resultat", "resultats",
    # Famille RL #14613 : mots anglais valides ajoutes a ACCENT_PAIRS -- la
    # garde a preuve positive de contexte FR s'applique a eux aussi. NB
    # « evaluation » reste hors table (exclusion EN-valide délibérée,
    # cf das.ACCENT_PAIRS).
    "equivalent", "creation", "episode", "episodes",
}
_EN_COLLIDING = {k for k in ACCENT_PAIRS if k in _EN_COLLIDING_FORMS}

# Termes techniques dont un mot est aussi une forme du dictionnaire. La preuve
# positive de contexte FR ne suffit pas ici : la ligne est bien francaise, mais
# le mot y est le nom standard anglais d'une contrainte, pas de la prose.
# Mesure #16638 (Sudoku-15-Infer-CSharp, signalement myia-po-2027:CoursIA le
# 2026-11-24) : `contraintes all-different` est devenu `all-différent`.
# Liste fermee, un terme par mesure ; ils traversent la cure tels quels.
_PROTECTED_TERMS_RE = re.compile(r"\ball-different\b", re.IGNORECASE)

# #21277 -- formes FR hors table canonique. Elles sont AUSSI des mots anglais
# valides, donc elles n'entrent PAS dans `das.ACCENT_PAIRS` (source de la
# DETECTION : les y mettre ferait signaler tout carnet anglais comme
# « accents retires »). Elles vivent ici, et ne sont curees que sur PREUVE de
# contexte francais -- la meme doctrine que `_EN_COLLIDING`, prise par l'autre
# bout : au lieu de masquer une forme du dictionnaire, on n'applique une forme
# hors dictionnaire que dans un contexte identifie comme francais.
CONTEXTUAL_PAIRS = {
    "representation": "représentation",
    "representations": "représentations",
    "decomposition": "décomposition",
    "decompositions": "décompositions",
    "precedence": "précédence",
    "evaluation": "évaluation",
    "evaluations": "évaluations",
    # #21277, deuxieme fournee : residu mesure sur la serie temoin
    # (`SymbolicAI/Planners`, 891 occurrences hors table sur `main`). Ces formes
    # ne sont PAS des mots anglais -- elles restent neanmoins hors de
    # `ACCENT_PAIRS` parce que la detection s'en servirait pour signaler des
    # carnets anglais qu'elles traversent occasionnellement (noms propres,
    # citations, `std::cout`). Cure seulement sur preuve de contexte FR.
    # Critere d'entree ici : la graphie desaccentuee n'est PAS un mot francais
    # valide (sinon la cure fabrique un homographe : `trouve`, `calcule`,
    # `charge`, `passe`, `fixe`, `donne`, `ferme`, `vise`, `assemble`,
    # `execute`, `explore`, `instancie`, `simplifie`, `tranche` sont EXCLUS pour
    # cette raison) et la forme accentuee est unique (`degenere`, `pondere`
    # hesitent entre participe et present : exclus aussi).
    "etat": "état",
    "etats": "états",
    "cout": "coût",
    "couts": "coûts",
    "predicat": "prédicat",
    "predicats": "prédicats",
    "problemes": "problèmes",
    "optimalite": "optimalité",
    "precondition": "précondition",
    "preconditions": "préconditions",
    "deplacer": "déplacer",
    "admissibilite": "admissibilité",
    "complexite": "complexité",
    "pedagogique": "pédagogique",
    "modelisation": "modélisation",
    "modeliser": "modéliser",
    "qualite": "qualité",
    "duree": "durée",
    "resoudre": "résoudre",
    "decomposer": "décomposer",
    "depot": "dépôt",
    "hypothese": "hypothèse",
    "depart": "départ",
    "litterature": "littérature",
    "necessaire": "nécessaire",
    "eviter": "éviter",
    "simultanement": "simultanément",
    "tetes": "têtes",
    "negatifs": "négatifs",
    "cooperatifs": "coopératifs",
    "competitifs": "compétitifs",
    "capacite": "capacité",
    "naif": "naïf",
    "reel": "réel",
    "verifier": "vérifier",
    "independamment": "indépendamment",
    "parallelisme": "parallélisme",
    "reduit": "réduit",
    "booleennes": "booléennes",
    # #16638, tranche Search/Part1-Foundations (quatrieme fournee, 22/11) :
    # anglicismes -tion/-ence et cognats du residu mesure (145 occurrences
    # markdown). Ils ne sont PAS des mots anglais valides au sens strict pour
    # certains (equilibre, serie), mais ils traversent la prose EN et les
    # noms propres assez souvent pour exiger la preuve de contexte FR
    # (cellule : >= 2 marqueurs FR distincts, #21277). Cure contextuelle
    # seulement -- jamais globale.
    "interpretation": "interprétation",
    "interpretations": "interprétations",
    "verification": "vérification",
    "verifications": "vérifications",
    "resolution": "résolution",
    "generations": "générations",
    "temperature": "température",
    "temperatures": "températures",
    "equilibre": "équilibre",
    "equilibres": "équilibres",
    "unite": "unité",
    "unites": "unités",
    "serie": "série",
    "region": "région",
    "regions": "régions",
    # #29162, tranche SemanticWeb/SW-11c (cinquieme fournee, meme doctrine que
    # les fournees precedentes) : cognats anglais du residu mesure sur la
    # serie (`SW-11c`, 16 formes auto / 57 occurrences). Ces formes SONT des
    # mots anglais valides (`coherence`, `interpretable`, `reference`) -- elles
    # n'entrent donc pas dans `das.ACCENT_PAIRS` (la detection s'en servirait
    # pour signaler des carnets anglais). Cure contextuelle seulement, sur
    # preuve de contexte FR (>= 2 marqueurs distincts, #21277).
    # Formes a participe/present hesitants (`detecte`, `pense`) : EXCLUSES --
    # la forme accentuee n'est pas unique, elles se cure a la main.
    "coherence": "cohérence",
    "coherente": "cohérente",
    "coherents": "cohérents",
    "incoherent": "incohérent",
    "incoherente": "incohérente",
    "interpretable": "interprétable",
    "reference": "référence",
}


def _build_context_re(pairs):
    """Regex des formes contextuelles (memes frontieres que le coeur)."""
    forms = sorted(pairs.keys(), key=len, reverse=True)
    return re.compile(r"\b(?:" + "|".join(re.escape(f) for f in forms) + r")\b",
                      re.IGNORECASE)


_CONTEXT_RE = _build_context_re(CONTEXTUAL_PAIRS)
_FR_MARKER_RE = re.compile(
    r"\b(le|la|les|des|du|de|une|et|ou|dans|pour|sur|avec|par|au|aux|ce|cet|"
    r"cette|ces|sont|nous|vous|il|elle|ils|elles|qui|que|quoi|dont|mais|donc|"
    r"puis|en)\b")


def _fr_markers(text: str) -> set[str]:
    """Marqueurs FR distincts presents dans `text` (minuscules)."""
    return {m.group(0).lower() for m in _FR_MARKER_RE.finditer(text)}


# #25613 : une citation se juge ANGLAISE par un signal POSITIF -- la presence
# d'un mot fonctionnel anglais (the, by, of, is, ...). Compter les marqueurs FR
# ne distingue PAS les deux contre-exemples adjoints : « the element defined by
# de Finetti » (anglais, mais porte "de") et « Un probleme de methode »
# (francais non accentue, "de" est son SEUL marqueur FR) sont a l'identique sur
# ce critere. Un mot-outil anglais ne figure jamais dans une phrase francaise :
# c'est le discriminateur fiable.
# COMPROMIS CONSERVATEUR : or, in, as, at, by, it, is sont AUSSI des mots
# francais legitimes. Une citation FR qui en porte un est classee ANGLAISE par
# le discriminateur ci-dessus et retournee telle quelle (non curee) -- temoin
# « Un probleme en or » (or = le metal) conserve "probleme". On prefere
# SOUS-curer ce cas rare (citation FR courte sans autre marqueur) a risquer de
# curer une citation EN genuine portant le meme mot. Le temoin de test le fige
# comme comportement ATTENDU, pas un defaut.
_EN_QUOTE_MARKER_RE = re.compile(
    r"\b(the|by|of|to|in|and|for|with|that|this|it|is|are|was|were|been|"
    r"from|as|at|we|you|or)\b")


def _is_english_quote(text: str) -> bool:
    """True si la citation porte un mot fonctionnel anglais (-> non curee)."""
    return bool(_EN_QUOTE_MARKER_RE.search(text.lower()))


def _fr_context_line(text: str) -> bool:
    """Preuve de contexte FR au niveau LIGNE : un seul mot-outil suffit (regle
    #14613 inchangee pour les `.md`)."""
    return bool(_FR_MARKER_RE.search(text))


def _fr_context_cell(text: str, min_markers: int = 2) -> bool:
    """Preuve de contexte FR au niveau CELLULE (#21277).

    Un seul mot-outil suffit sur une ligne, mais pas sur une cellule entiere :
    une cellule anglaise de plusieurs lignes contient presque toujours un
    marqueur isole, et les noms propres francais en portent un sans que la
    phrase soit francaise (« de Broglie », « de Finetti »). Deux marqueurs
    DISTINCTS sont donc exiges -- `le` + `de` ne suffisent pas.
    """
    # `_FR_MARKER_RE` est sensible a la casse : sans `lower()`, « La » et
    # « Le » (debut de phrase) ne comptent pas et une cellule francaise tombe
    # sous le seuil (mesure sur le temoin #14613 « La recompense par episode »).
    return len(_fr_markers(text.lower())) >= min_markers


def _mask_en_colliding(masked: str, spans: list[str], fr_ok: bool,
                       placeholder: str = "MS") -> str:
    """Masque les formes EN/FR en collision quand aucune preuve FR n'existe.

    Un span masque est invisible pour le coeur de cure (`_CURE_RE` ne matche
    aucun de ses caracteres) : la forme traversera la cure intacte, puis sera
    restauree byte-identique par l'appelant. Doctrine
    accent-cure-defense-in-depth : ne pas toucher vaut mieux que risquer.
    """
    if not _EN_COLLIDING or fr_ok:
        return masked

    def _mask_form(m):
        spans.append(m.group(0))
        return "\x00{}{}\x00".format(placeholder, len(spans) - 1)

    return _CURE_RE.sub(
        lambda m: _mask_form(m) if m.group(0).lower() in _EN_COLLIDING
        else m.group(0),
        masked)


def _fence_mask(lines: list[str]) -> list[bool]:
    """True pour chaque ligne d'un bloc de code, delimiteurs inclus.

    Isole du masque global parce que la distinction porte une decision : dans un
    frontmatter, la valeur d'une cle de prose est curable (cf `_YAML_PROSE_RE`) ;
    dans une fence, `title: ...` peut etre un exemple de YAML montre au lecteur,
    et rien n'y est curable.
    """
    protected = [False] * len(lines)
    in_fence = False
    for i, ln in enumerate(lines):
        if _FENCE_RE.match(ln):
            protected[i] = True
            in_fence = not in_fence
            continue
        protected[i] = in_fence
    return protected


def _frontmatter_and_fence_mask(lines: list[str]) -> list[bool]:
    """Retourne, pour chaque ligne, True si elle est PROTEGEE (frontmatter ou fence).

    Le fence est suivi en premier : un `---` a l'interieur d'un bloc de code n'est
    pas un separateur de slide.

    Un segment (entre deux `---`) est reconnu comme frontmatter quand sa premiere
    ligne non vide est une cle YAML et que toutes les suivantes sont cles ou
    continuations indentees. Un segment qui porte la moindre ligne de prose n'en
    est pas un — la direction sure : dans le doute, on ne protege pas plus large
    que necessaire, mais on ne cure jamais un segment dont chaque ligne ressemble
    a de la configuration.

    L'exigence sur la PREMIERE ligne non vide est le correctif d'un faux negatif
    mesure (po-2024, 2026-08-18) : `_YAML_CONT_RE` matche aussi les items de
    liste (`^\\s*-\\s`), donc un segment fait uniquement de puces — une slide
    sans phrase, cas frequent — satisfaisait "toutes lignes = cles ou
    continuations" et etait protege en bloc : 0 cure la ou la prose etait
    accentuable. Un frontmatter reel de Slidev commence TOUJOURS par une cle.
    """
    n = len(lines)
    # 1. fences
    protected = _fence_mask(lines)
    # 2. segments delimites par `---` hors fence
    seps = [i for i, ln in enumerate(lines)
            if _SEPARATOR_RE.match(ln) and not protected[i]]
    bounds = [-1] + seps + [n]
    for a, b in zip(bounds, bounds[1:]):
        seg = range(a + 1, b)
        body = [lines[i] for i in seg if lines[i].strip()]
        if not body:
            continue
        if not _YAML_KEY_RE.match(body[0]):
            continue
        if all(_YAML_KEY_RE.match(ln) or _YAML_CONT_RE.match(ln) for ln in body[1:]):
            for i in seg:
                protected[i] = True
    return protected


def _cure_markdown_line(line: str) -> tuple[str, int]:
    """Cure une ligne de markdown pur : masque code inline + attributs HTML,
    applique la zone grise FR/EN (preuve positive de contexte francais pour les
    formes en collision), puis delegue au coeur `_cure_line` (qui protege deja
    les cibles de liens).
    """
    spans: list[str] = []

    def _mask(m):
        spans.append(m.group(0))
        return "\x00MD{}\x00".format(len(spans) - 1)

    masked = _INLINE_CODE_RE.sub(_mask, line)
    masked = _HTML_ATTR_RE.sub(_mask, masked)
    # Preuve de contexte FR au grain LIGNE (regle #14613, inchangee pour les
    # `.md` : les decks n'ont pas de notion de cellule).
    fr_ok = _fr_context_line(masked)
    if not fr_ok:
        # Pas de preuve : neutraliser les formes en collision en les masquant
        # (le coeur ne les verra pas).
        masked = _mask_en_colliding(masked, spans, fr_ok=False, placeholder="MD")
    # Transmettre la preuve au coeur : sinon `_cure_line` re-masque avec son
    # defaut (False) et une ligne francaise perdrait ses cures (#21277).
    cured, n = _cure_line(masked, fr_context=fr_ok)
    for i, original in enumerate(spans):
        cured = cured.replace("\x00MD{}\x00".format(i), original, 1)
    return cured, n


def cure_markdown(path: Path, write: bool):
    """Cure un fichier markdown pur (.md). Retourne dict {cures, lines_touched, lines}."""
    try:
        text = path.read_bytes().decode("utf-8")
    except (OSError, UnicodeDecodeError) as exc:
        return {"error": str(exc)}

    ends_with_newline = text.endswith("\n")
    raw_lines = text.split("\n")
    if ends_with_newline:
        raw_lines = raw_lines[:-1]

    # Fin de ligne PRESERVEE, par ligne. Les decks du depot sont incoherents :
    # mesure du 2026-08-18, `slides/02-resolution-problemes/slides.md` est
    # committe en CRLF quand `slides/01-introduction/slides.md` l'est en LF, et
    # `.gitattributes` ne couvre pas `slides/**/*.md`. Ecrire LF sans regarder
    # renormalisait donc le deck 02 en entier : 1605 lignes de diff pour 25
    # cures — un diff qui n'est plus accents-only, exactement la classe de
    # defaut #7105/#7124/#7132 du registre #2876 dans un autre habit. Un `\r`
    # n'est retire que lorsqu'un `\n` le suivait ; le residu d'une derniere
    # ligne non terminee reste du contenu.
    n_lines = len(raw_lines)
    crlf: list[bool] = []
    lines: list[str] = []
    for idx, ln in enumerate(raw_lines):
        followed_by_nl = ends_with_newline or idx < n_lines - 1
        if followed_by_nl and ln.endswith("\r"):
            crlf.append(True)
            lines.append(ln[:-1])
        else:
            crlf.append(False)
            lines.append(ln)

    protected = _frontmatter_and_fence_mask(lines)
    in_fence = _fence_mask(lines)
    total = 0
    touched = 0
    out = []
    for ln, is_protected, is_fence in zip(lines, protected, in_fence):
        if is_protected:
            # Seule exception au masque : la VALEUR d'une cle de prose dans un
            # frontmatter (jamais dans une fence, ou `title:` peut etre un
            # exemple de YAML montre au lecteur). La cle elle-meme n'est jamais
            # touchee — c'est le groupe 1, reinjecte tel quel.
            if not is_fence:
                m = _YAML_PROSE_RE.match(ln)
                if m:
                    cured_value, n = _cure_markdown_line(m.group(2))
                    if n:
                        total += n
                        touched += 1
                        out.append(m.group(1) + cured_value)
                        continue
            out.append(ln)
            continue
        cured, n = _cure_markdown_line(ln)
        if n:
            total += n
            touched += 1
        out.append(cured)

    if write and total > 0:
        parts: list[str] = []
        for idx, (ln, is_crlf) in enumerate(zip(out, crlf)):
            parts.append(ln)
            if idx < len(out) - 1 or ends_with_newline:
                parts.append("\r\n" if is_crlf else "\n")
        path.write_bytes("".join(parts).encode("utf-8"))
    return {"cures": total, "lines_touched": touched, "lines": len(lines)}


def cure_notebook(path: Path, write: bool, check_scope: bool = False):
    """Cure un notebook. Retourne dict {cures, cells_touched, md_cells, code_hits}.

    code_hits > 0 (mode --check --scope) = le notebook contient des formes
    accentuables dans des cellules CODE -> signe qu'un script ad-hoc precedent
    a peut-etre laisse du code a curer (HORS scope #2876) -> flag.
    """
    try:
        with open(path, encoding="utf-8") as f:
            nb = json.load(f)
    except (OSError, json.JSONDecodeError) as exc:
        return {"error": str(exc)}

    total_cures = 0
    cells_touched = 0
    md_cells = 0
    code_hits = 0
    shadow_cells: list[dict] = []

    for cell in nb.get("cells", []):
        ctype = cell.get("cell_type", "")
        source = cell.get("source", "")
        if ctype == "markdown":
            md_cells += 1
            new_source, n = _cure_source(source)
            # copie ombre avec la source CUREE (ecrite ou simulee) pour le
            # rapport hors-table ci-dessous -- jamais ecrite sur disque
            shadow_cells.append({**cell, "source": new_source})
            if n > 0:
                total_cures += n
                cells_touched += 1
                if write:
                    cell["source"] = new_source
                    # outputs/execution_count/metadata intacts (jamais touches)
        else:
            shadow_cells.append(cell)
        if ctype == "code" and check_scope:
            # mode scope : detecter les formes accentuables residuelles en code
            code_text = "".join(source) if isinstance(source, list) else (source or "")
            code_hits += sum(1 for _ in _CURE_RE.finditer(code_text))

    if write and total_cures > 0:
        with open(path, "w", encoding="utf-8", newline="\n") as f:
            json.dump(nb, f, ensure_ascii=False, indent=1)
            f.write("\n")
    result = {
        "cures": total_cures,
        "cells_touched": cells_touched,
        "md_cells": md_cells,
        "code_hits": code_hits,
    }
    # #14613 point 1 : un cureur qui ne peut pas atteindre le critere du
    # detecteur doit le DIRE. Apres la passe (ecrite ou simulee), on rejoue
    # l'heuristique OUVERTE du detecteur sur le notebook cure et on rapporte
    # les formes qu'elle voit encore et que la table fermee ne sait pas curer
    # -- l'ecart qui coutait un aller-retour complet sur #14139 : « CURED (written)
    # N accents » en succes muet alors que le compte detecteur restait au-dessus
    # du seuil. Import paresseux (le module n'est utile que pour ce rapport).
    try:
        import detect_markdown_deaccent as dmd
        shadow = {"cells": shadow_cells}
        auto = dmd.find_candidates(shadow).get("auto") or {}
        # #21277 : une forme de `CONTEXTUAL_PAIRS` restee non curee ne dit PAS
        # « la table ne sait pas la curer » -- elle dit « le contexte FR de
        # cette cellule n'a pas ete etabli » (titre, ligne de tableau). Les deux
        # cas sont donc rapportes separement : sans cette distinction, la
        # deuxieme fournee se serait annoncee « incomplete » sur des formes
        # qu'elle cure des qu'une preuve FR existe.
        hors_table = {w: c for w, c in auto.items()
                      if w.lower() not in ACCENT_PAIRS
                      and w.lower() not in CONTEXTUAL_PAIRS}
        contextual_uncured = {w: c for w, c in auto.items()
                              if w.lower() in CONTEXTUAL_PAIRS}
        if hors_table:
            result["hors_table"] = hors_table
            result["hors_table_total"] = sum(hors_table.values())
        if contextual_uncured:
            result["contextual_uncured"] = contextual_uncured
            result["contextual_uncured_total"] = sum(contextual_uncured.values())
    except Exception:
        pass  # le rapport est un service, jamais un bloqueur de cure
    return result


def main(argv=None) -> int:
    p = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    p.add_argument("notebook", help="Chemin du notebook (.ipynb) ou du markdown (.md)")
    p.add_argument("--dry-run", action="store_true",
                   help="Liste les cures prevues sans ecrire (defaut)")
    p.add_argument("--apply", action="store_true",
                   help="Applique les cures en place (re-ecrit le notebook)")
    p.add_argument("--check", action="store_true",
                   help="Exit 1 si des cures sont disponibles (CI-ready, n'ecrit rien)")
    p.add_argument("--scope", action="store_true",
                   help="Avec --check : exit 1 aussi si du code contient des formes "
                        "accentuables residuelles (signe de script ad-hoc precedent)")
    p.add_argument("--json", action="store_true", help="Sortie machine JSON")
    args = p.parse_args(argv)

    if args.apply and args.check:
        print("--apply et --check sont mutuellement exclusifs", file=sys.stderr)
        return 2
    write = args.apply

    nb_path = Path(args.notebook)
    if not nb_path.exists():
        print(f"Notebook introuvable: {nb_path}", file=sys.stderr)
        return 2

    is_md = nb_path.suffix.lower() in {".md", ".markdown"}
    if is_md:
        if args.scope:
            print("--scope n'a pas de sens sur un .md (pas de cellules code)",
                  file=sys.stderr)
            return 2
        res = cure_markdown(nb_path, write=write)
    else:
        res = cure_notebook(nb_path, write=write, check_scope=args.scope)
    if "error" in res:
        msg = f"Fichier illisible: {res['error']}"
        if args.json:
            print(json.dumps({"error": msg}, ensure_ascii=False))
        else:
            print(msg, file=sys.stderr)
        return 2

    if args.json:
        out = {
            "notebook": str(nb_path),
            "mode": "apply" if write else "dry-run",
            **res,
        }
        print(json.dumps(out, ensure_ascii=False, indent=2))
    else:
        verb = "CURED (written)" if write else "would cure"
        if is_md:
            print(f"{nb_path}: {verb} {res['cures']} accent(s) on "
                  f"{res['lines_touched']}/{res['lines']} lines")
        else:
            print(f"{nb_path}: {verb} {res['cures']} accent(s) in "
                  f"{res['cells_touched']}/{res['md_cells']} markdown cells")
        if args.scope and res.get("code_hits"):
            print(f"  WARNING: {res['code_hits']} accentable form(s) found in CODE cells "
                  f"(HORS scope #2876 — possible ad-hoc script residue)")
        if res.get("hors_table"):
            detail = ", ".join(f"{w} (x{c})" for w, c
                               in sorted(res["hors_table"].items(),
                                         key=lambda kv: -kv[1]))
            print(f"  ATTENTION: {res['hors_table_total']} forme(s) hors table — "
                  f"le detecteur les voit encore, la table ne les cure pas "
                  f"(cures incompletes, pas un succes) : {detail}")
        if res.get("contextual_uncured"):
            detail = ", ".join(f"{w} (x{c})" for w, c
                               in sorted(res["contextual_uncured"].items(),
                                         key=lambda kv: -kv[1]))
            print(f"  INFO: {res['contextual_uncured_total']} forme(s) en cure "
                  f"contextuelle, contexte FR non etabli sur cette cellule "
                  f"(titre, ligne de tableau) : {detail}")

    if args.check:
        if res["cures"] > 0 or (args.scope and res.get("code_hits", 0) > 0):
            return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
