#!/usr/bin/env python3
"""Correction canonique des accents francais (#26364, tranche T7) — couche PURE.

`scripts/notebook_tools/prose/restore_accents_canonical.py` (l'organe) lit et ecrit
les fichiers, parcourt carnets et decks, produit le rapport et les codes de
sortie. Ce module ne lit AUCUN fichier, n'ecrit RIEN, ne parle a AUCUN reseau,
ne lit AUCUNE horloge, ne journalise rien et ne rend AUCUN code de sortie : il
recoit du texte ou des structures deja lues et rend des structures.

Ce que ce module decide
-----------------------
* la cure d'une LIGNE de markdown (`_cure_line`, `_cure_markdown_line`) ;
* la cure du `source` d'une cellule nbformat (`_cure_source`) ;
* les MASQUES de zones non-prose : cibles de liens, spans de code inline, URLs
  nues, identifiants, titres, gloses, citations (`_mask_en_colliding`,
  `_fence_mask`, `_frontmatter_and_fence_mask`) ;
* la PREUVE de contexte francais (`_fr_context_line`, `_fr_context_cell`,
  `_fr_markers`, `_is_english_quote`, `_is_name_span`) ;
* les TABLES et leur construction : `ACCENT_PAIRS` (source unique
  `detect_accent_stripping`), `CONTEXTUAL_PAIRS`, `_build_context_re` ;
* la conservation de la casse (`_preserve_case`) et la normalisation des
  diacritiques (`_deaccent`), la detention d'un nom de suite (`_in_name_run`).

Ce qui reste dans l'organe
--------------------------
La lecture et l'ecriture des fichiers, le parcours des cellules et des lignes
de deck, la whitelist de prose du frontmatter (`_YAML_PROSE_RE`), le rapport
JSON, la sortie terminal et les codes de sortie. La fleche est a sens unique :
l'organe importe ce module, ce module n'importe jamais l'organe.
"""
from __future__ import annotations

import re
import unicodedata

# Reutilisation de la source unique de verite : dictionnaire + regex de detection.
import detect_accent_stripping as das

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
# reel. Cas mesure sur la serie PyMC : [PyMC-09-Model-Selection-Python] rendait
# [PyMC-09-Model-Sélection](PyMC-09-Model-Selection-Python.ipynb), un libelle qui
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


# Zones protegees de l'adaptateur markdown (.md) : la raison de chacune
# est documentee sur `cure_markdown` dans l'organe.
_FENCE_RE = re.compile(r"^\s{0,3}(?:```|~~~)")
_SEPARATOR_RE = re.compile(r"^-{3,}\s*$")
# Une ligne de frontmatter : `cle:` eventuellement indentee, ou une continuation
# indentee / un item de liste sous une cle.
_YAML_KEY_RE = re.compile(r"^\s*[A-Za-z_][\w.-]*\s*:")
_YAML_CONT_RE = re.compile(r"^(?:\s+\S|\s*-\s)")
_INLINE_CODE_RE = re.compile(r"`[^`\n]*`")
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
