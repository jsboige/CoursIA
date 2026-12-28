"""Tests for scripts/notebook_tools/detect_md_content_loss.py (issue #8655).

Couvre les 4 scenarios d'acceptation + le comportement de normalisation :
  - cellule tronquee (signal)
  - cellules fusionnees (PAS de signal -- FP interdit, design #1)
  - scission de cellule (PAS de signal -- FP interdit, design #1)
  - reformulation neutre (PAS de signal -- design #4)
  - demotion legitime titre -> callout (PAS de signal -- c'est la transformation
    #3966 saine, doit etre invisible apres normalisation)
  - perte de motif structurant (signal independant du seuil de caracteres)
"""
import json
import sys
from pathlib import Path
from unittest import mock

import pytest

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
import detect_md_content_loss as dml  # noqa: E402


# ---------------------------------------------------------------------------
# Helpers
# ---------------------------------------------------------------------------
def _md(src, cell_id=None):
    """Cellule markdown avec source (str ou list) et id nbformat optionnel."""
    cell = {"cell_type": "markdown", "source": src, "metadata": {}}
    if cell_id is not None:
        cell["id"] = cell_id
    return cell


def _nb(*cells):
    return {"cells": list(cells), "metadata": {}, "nbformat": 4, "nbformat_minor": 5}


# Une cellule pedagogique substantielle (~700c normalises, au-dessus de MIN_ORIG_CHARS).
EXERCISE_BODY = (
    "## Exercice : Verifier qu'une grille est valide\n\n"
    "### Enonce\n\n"
    "Apres avoir resolu un Sudoku avec le backtracking, il est essentiel de "
    "verifier que la solution obtenue est bien valide. Implementez une fonction "
    "qui verifie les contraintes suivantes :\n\n"
    "1. Chaque ligne contient les chiffres 1 a 9 sans repetition.\n"
    "2. Chaque colonne contient les chiffres 1 a 9 sans repetition.\n"
    "3. Chaque bloc 3x3 contient les chiffres 1 a 9 sans repetition.\n\n"
    "**Indices gradues** :\n\n"
    "- Indice 1 : pensez a utiliser des ensembles pour detecter les doublons.\n"
    "- Indice 2 : decoupez la verification en trois sous-fonctions.\n"
    "- Indice 3 : la contrainte de bloc utilise des coordonnees en blocs de 3.\n"
)


# ---------------------------------------------------------------------------
# 1. Normalisation -- la demotion legitime (titre -> callout) est invisible
# ---------------------------------------------------------------------------
class TestNormalize:
    def test_heading_stripped(self):
        # "## Foo" et "Foo" normalisent identiquement.
        assert dml._normalize("## Foo bar") == dml._normalize("Foo bar")

    def test_callout_stripped(self):
        # Une LIGNE entiere qui n'est qu'un callout #3966 `> **X :**` disparait
        # a la normalisation (c'est la transformation legitime titre->callout).
        # NB : une ligne avec du contenu APRES le callout n'est pas un callout
        # pur et n'est pas retiree (le contenu reste).
        pure_callout = "> **Navigation :**"
        assert dml._normalize(pure_callout) == ""

    def test_legit_demotion_is_invisible(self):
        # La transformation SAINE du rollout #3966 : titre H1 -> callout blockquote.
        # Apres normalisation, le VOLUME de contenu doit etre identique -> pas de
        # signal de perte (c'est le coeur de l'anti-FP).
        before = "# 11. Quantization des LLMs\n\n" + ("Objectif general. " * 20)
        after = "## 11. Quantization des LLMs\n\n" + ("Objectif general. " * 20)
        assert dml._norm_len(before) == dml._norm_len(after)

    def test_whitespace_collapsed(self):
        assert dml._normalize("a  b\n\n  c") == dml._normalize("abc")


# ---------------------------------------------------------------------------
# 2. Cellule tronquee (signal) -- le defaut reel de #8654/#8630
# ---------------------------------------------------------------------------
class TestTruncatedCell:
    def test_massive_truncation_signals(self):
        # Cas reel #8654 cell 9 : 941c -> 16c (seul le callout d'indices reste).
        base = _nb(_md(EXERCISE_BODY))
        head = _nb(_md("> **Indices :**"))
        findings = dml._compare_cells(dml.extract_md_cells(base), dml.extract_md_cells(head))
        assert len(findings) == 1
        f = findings[0]
        assert f["kind"] == "TRUNCATED_CELL"
        assert f["ratio"] < dml.DROP_THRESHOLD
        assert f["before_chars"] >= dml.MIN_ORIG_CHARS

    def test_tiny_original_not_flagged(self):
        # Une cellule d'origine trop courte (< MIN_ORIG_CHARS) n'est pas signalee
        # meme si elle est tronquee -> evite le bruit sur les cellules triviales.
        short = "## Titre court\n"  # ~10c normalises < 100
        base = _nb(_md(short))
        head = _nb(_md("> **Titre :**"))
        findings = dml._compare_cells(dml.extract_md_cells(base), dml.extract_md_cells(head))
        assert findings == []


# ---------------------------------------------------------------------------
# 3. Cellules fusionnees (FAUX POSITIF a NE PAS lever, design #1)
# ---------------------------------------------------------------------------
class TestMergedCellsNoFalsePositive:
    def test_merge_preserves_content_no_signal(self):
        # Deux cellules base fusionnees en une seule head : le compte change
        # (2 -> 1), la comparaison cellule-par-cellule est court-circuitee, et le
        # contenu total est preserve -> 0 signal.
        part1 = "## Section A\n\n" + ("Contenu A. " * 20)
        part2 = "## Section B\n\n" + ("Contenu B. " * 20)
        merged = part1 + "\n\n" + part2  # tout est la, juste fusionne
        base = _nb(_md(part1), _md(part2))
        head = _nb(_md(merged))
        findings = dml._compare_cells(dml.extract_md_cells(base), dml.extract_md_cells(head))
        assert findings == [], "une fusion qui preserve le contenu ne doit PAS etre signalee"


# ---------------------------------------------------------------------------
# 4. Scission de cellule (FAUX POSITIF a NE PAS lever, design #1)
# ---------------------------------------------------------------------------
class TestSplitCellNoFalsePositive:
    def test_split_preserves_content_no_signal(self):
        # Une cellule base scindee en deux head : le compte change (1 -> 2),
        # court-circuit, contenu total preserve -> 0 signal.
        whole = "## Section\n\n" + ("Contenu. " * 40)
        base = _nb(_md(whole))
        head = _nb(_md("## Section\n"), _md(("Contenu. " * 40)))
        findings = dml._compare_cells(dml.extract_md_cells(base), dml.extract_md_cells(head))
        assert findings == [], "une scission qui preserve le contenu ne doit PAS etre signalee"


# ---------------------------------------------------------------------------
# 4b. Reorder SAFE par ID (c.8254, anti-FP detecteur)
# ---------------------------------------------------------------------------
class TestReorderSafeByCellID:
    """Bug fondateur (c.8254) : un reorder pur qui preserve le count et le multiset
    d'IDs nbformat 4.5+ etait confondu avec une perte de contenu (l'appariement
    par index croisait des cellules differentes apres decalage). Le multiset
    d'IDs identique est un signal fort "reorder sans modif de contenu" et
    merite appariement par ID, pas par index.

    Fix #10873 : l'appariement par ID porte sur le **sous-ensemble id-e stable**
    (cellules exposant un ``id``) ; les cellules sans id (residu) restent
    appariees par index. L'ancienne politique all-or-nothing basculait le
    notebook entier en mode index des qu'une cellule md etait sans id
    (150/1017 notebooks exposes, FP #10725).
    """

    def test_reorder_with_stable_ids_no_signal(self):
        # 3 cellules substantielles, reorder pur (memes contenus, ordre
        # different), multiset d'IDs preserve. L'ancienne politique par index
        # aurait signale la cellule 1 comme "tronquee de 100% a 0%" (elle
        # n'existait plus a la position 1, donc zip ramenait le contenu de la
        # cellule 0 a comparer). Avec l'appariement par ID, 0 signal.
        body_long_a = "## Section A\n\n" + ("Phrase A substantielle. " * 25)
        body_long_b = "## Section B\n\n" + ("Phrase B substantielle. " * 25)
        body_long_c = "## Section C\n\n" + ("Phrase C substantielle. " * 25)
        base = _nb(_md(body_long_a, cell_id="alpha"),
                   _md(body_long_b, cell_id="bravo"),
                   _md(body_long_c, cell_id="charlie"))
        head = _nb(_md(body_long_a, cell_id="alpha"),
                   _md(body_long_c, cell_id="charlie"),  # deplace de la fin au milieu
                   _md(body_long_b, cell_id="bravo"))    # deplace du milieu a la fin
        findings = dml._compare_cells(dml.extract_md_cells(base),
                                      dml.extract_md_cells(head))
        assert findings == [], (
            "un reorder pur preservant les IDs ne doit PAS signaler de perte "
            f"(trouve: {findings!r})"
        )

    def test_truncation_with_stable_ids_still_signals(self):
        # Le multiset d'IDs est preserve MAIS une cellule est reellement
        # tronquee -- le garde doit continuer a signaler (ID matching n'est
        # pas un blanc-seing).
        body_long = "## Section\n\n" + ("Phrase substantielle. " * 30)
        base = _nb(_md(body_long, cell_id="alpha"),
                   _md(body_long, cell_id="bravo"))
        head = _nb(_md(body_long, cell_id="alpha"),
                   _md("> **Titre :**", cell_id="bravo"))  # cellule bravo reellement tronquee
        findings = dml._compare_cells(dml.extract_md_cells(base),
                                      dml.extract_md_cells(head))
        assert len(findings) == 1
        assert findings[0]["kind"] == "TRUNCATED_CELL"
        assert findings[0]["cell_idx"] == 1  # position dans le head

    def test_reorder_with_single_missing_id_no_signal(self):
        # #10873 : une SEULE cellule md sans id (residu) ne doit plus basculer
        # le notebook entier en mode index. L'ancienne politique all-or-nothing
        # (`ids_available` exigeait que TOUTES les cellules aient un id)
        # retombait en index : la position 0 pairerait la LONGUE cellule A
        # (base) avec la COURTE cellule B (head, remontee en tete par le
        # reorder) -> faux positif TRUNCATED_CELL. Le fix apparie le
        # sous-ensemble id-e (alpha, charlie) par id et le residu (b, sans
        # id) par index -> 0 finding.
        a = "## Section A\n\n" + ("Phrase A substantielle. " * 30)   # ~730c normalises
        b = "## Bref rappel\n\n" + ("Rappel bref. " * 6)             # ~90c, sans id
        c = "## Section C\n\n" + ("Phrase C substantielle. " * 30)   # ~730c
        base = _nb(_md(a, cell_id="alpha"),
                   _md(b),                     # residu sans id
                   _md(c, cell_id="charlie"))
        head = _nb(_md(b),                     # reorder pur : B remonte en tete
                   _md(a, cell_id="alpha"),
                   _md(c, cell_id="charlie"))
        findings = dml._compare_cells(dml.extract_md_cells(base),
                                      dml.extract_md_cells(head))
        assert findings == [], (
            "un reorder pur avec 1 cellule md sans id ne doit PAS signaler "
            f"(trouve: {findings!r})"
        )

    def test_partial_id_truncation_still_signals(self):
        # #10873 : le sous-ensemble id-e est apparie par id, mais une vraie
        # troncature sur une cellule id-e doit continuer a signaler (le fix
        # n'est pas un blanc-seing pour la cellule id-e elle-meme).
        body_long = "## Section\n\n" + ("Phrase substantielle. " * 30)
        base = _nb(_md(body_long, cell_id="alpha"),
                   _md(body_long))                # residu sans id
        head = _nb(_md("> **Titre :**", cell_id="alpha"),  # alpha reellement tronquee
                   _md(body_long))
        findings = dml._compare_cells(dml.extract_md_cells(base),
                                      dml.extract_md_cells(head))
        assert len(findings) == 1
        assert findings[0]["kind"] == "TRUNCATED_CELL"
        assert findings[0]["cell_idx"] == 0  # position dans le head

    def test_zero_id_pure_reorder_no_signal(self):
        # #10873 court-circuit multiset : un notebook AUCUNE cellule md id-ee
        # (classe QC-Py-07/08/10, 0/52 et 0/50 ids) + reorder pur doit rendre
        # 0 finding. Les longuetres tres differentes garantissent que le code
        # PRE-court-circuit produisait bien un FP index (long base[0] paire
        # avec court head[0]) -- ce test echoue contre le code post-#10885
        # sans le court-circuit.
        body_long = "## Section A\n\n" + ("Phrase A substantielle. " * 30)   # ~730c
        body_short = "## Section B\n\n" + ("Phrase B plus courte. " * 12)     # ~280c
        base = _nb(_md(body_long), _md(body_short))
        head = _nb(_md(body_short), _md(body_long))  # reorder pur sans ids
        findings = dml._compare_cells(dml.extract_md_cells(base),
                                      dml.extract_md_cells(head))
        assert findings == [], (
            "un reorder pur sur un notebook zero-id ne doit PAS signaler "
            f"(court-circuit multiset, trouve: {findings!r})"
        )

    def test_zero_id_real_truncation_still_signals(self):
        # #10873 non-blanc-seing : le court-circuit multiset ne desarme pas le
        # gate sur une VRAIE troncature en notebook zero-id -- la chaine
        # tronquee differe, le multiset differe, le court-circuit ne s'arme
        # pas et l'appariement index legacy signale.
        body_long = "## Section\n\n" + ("Phrase substantielle. " * 30)
        base = _nb(_md(body_long), _md(body_long))
        head = _nb(_md(body_long), _md("> **Titre :**"))  # vraie troncature
        findings = dml._compare_cells(dml.extract_md_cells(base),
                                      dml.extract_md_cells(head))
        assert len(findings) == 1
        assert findings[0]["kind"] == "TRUNCATED_CELL"
        assert findings[0]["cell_idx"] == 1

    def test_zero_id_same_length_substitution_preserved_no_signal(self):
        # #19870 : substitution meme-longueur + reorder, substance preservee.
        # base = [X (L), Y (S)], head = [Y (S), X' (L)] ou X' est DISTINCT de
        # X mais de MEME longueur normalisee (mots de meme longueur).
        # L'appariement par intersection multiset des contenus normalises
        # retire Y (present des deux cotes), apparie X <-> X' par contenu ;
        # longueurs normalisees egales -> ratio 1.0 -> 0 finding. C'est le
        # **comportement desire** : la substance est preservee au caractere
        # pres, le garde n'a pas vocation a juger la qualite d'une
        # reformulation.
        #
        # #10873 (reprise review #19893) : ce test n'epingle PLUS le critere
        # multiset-contre-totaux -- son assertion est desormais ``== []``.
        # Le critere MULTISET DES CHAINES (pas les TOTAUX de caracteres)
        # est desormais epingle par
        # ``test_zero_id_equal_totals_truncation_compensated_signals``
        # ci-dessous : le cas totaux egaux + vraie troncature compensee par
        # l'expansion d'une autre cellule, ou un critere de totaux
        # rendrait 0 finding (blanc-seing).
        #
        # Pour verifier qu'une **vraie** perte est toujours signalee dans
        # ce regime, voir `test_substitution_with_real_truncation_signals`
        # ci-dessous (la cellule `X_prime` est plus courte que `X` et
        # signale un TRUNCATED_CELL).
        x = "## Analyse technique\n\n" + ("Regarder la volatilite. " * 20)
        x_prime = "## Analyse technique\n\n" + ("Analyser la volatilite. " * 20)
        y = "## Section breve\n\n" + ("Rappel court. " * 12)
        assert len(dml._normalize(x)) == len(dml._normalize(x_prime)), (
            "fixtures: X et X' doivent totaliser la meme longueur normalisee "
            "(substitution preservee au caractere pres)"
        )
        base = _nb(_md(x), _md(y))
        head = _nb(_md(y), _md(x_prime))  # X substitue par X' + reorder
        findings = dml._compare_cells(dml.extract_md_cells(base),
                                      dml.extract_md_cells(head))
        # L'appariement par intersection retire Y (present des deux cotes),
        # apparie X <-> X' par contenu. Longueurs normalisees egales -> 0
        # finding. C'est correct : on a preserve la substance.
        assert findings == [], (
            "une substitution meme-longueur preservee au caractere pres ne "
            "doit PAS signaler (appariement par intersection, contenu "
            f"preserve). Trouve: {findings!r}"
        )

    def test_zero_id_equal_totals_truncation_compensated_signals(self):
        # #10873 / review #19893 -- CE test epingle le critere multiset
        # contre le critere des TOTAUX de caracteres. Cas exact de la
        # review : base = [A (~700c), B (~150c)], head = [A tronquee
        # (~150c), B etendue (~700c)]. Les TOTAUX normalises sont egaux au
        # caractere pres -- un court-circuit sur les totaux rendrait 0
        # finding (blanc-seing : une vraie troncature masquee par
        # l'expansion d'une AUTRE cellule). Le MULTISET des chaines
        # different (4 chaines deux a deux distinctes) : le court-circuit
        # ne s'arme pas, l'intersection ne retire rien, l'appariement index
        # residual apparie A <-> A_trunc (ratio ~0.2) et signale, pendant
        # que B <-> B_ext (expansion, ratio > 1) ne signale pas.
        a = "## Section A\n\n" + ("Regarder la volatilite. " * 30)
        b = "## Section B\n\n" + ("Rappel court. " * 9)
        a_trunc = "## Section A\n\n" + ("Analyse breve. " * 9)
        # B_ext : extension de B jusqu'a egaliser les TOTAUX normalises au
        # caractere pres (remplissage deterministe -- la normalisation
        # retire les espaces, chaque mot ajoute sa longueur en lettres).
        b_ext = "## Section B\n\n"
        deficit = (dml._norm_len(a) + dml._norm_len(b)
                   - dml._norm_len(a_trunc) - dml._norm_len(b_ext))
        filler = "developpement"
        while deficit >= len(filler):
            b_ext += filler + " "
            deficit -= len(filler)
        b_ext += "d" * deficit
        assert (dml._norm_len(a) + dml._norm_len(b)
                == dml._norm_len(a_trunc) + dml._norm_len(b_ext)), (
            "fixtures: les TOTAUX normalises doivent etre egaux pour que ce "
            "test prouve multiset != totaux"
        )
        assert len({dml._normalize(a), dml._normalize(b),
                    dml._normalize(a_trunc), dml._normalize(b_ext)}) == 4, (
            "fixtures: les 4 chaines normalisees doivent etre distinctes "
            "(sinon l'intersection pourrait retirer le signal)"
        )
        base = _nb(_md(a), _md(b))
        head = _nb(_md(a_trunc), _md(b_ext))
        findings = dml._compare_cells(dml.extract_md_cells(base),
                                      dml.extract_md_cells(head))
        assert len(findings) == 1
        assert findings[0]["kind"] == "TRUNCATED_CELL"
        assert findings[0]["cell_idx"] == 0  # A tronquee, position head
        assert findings[0]["ratio"] < 0.5

    def test_substitution_with_real_truncation_signals(self):
        # #19870 garde anti-blanc-seing du fix : une substitution pure (IDs
        # distincts, compte constant) avec une VRAIE perte de substance
        # (X_prime est beaucoup plus court que X) doit toujours signaler.
        # C'est l'equivalent du `test_zero_id_real_truncation_still_signals`
        # pour le regime substitution-a-IDs-differents : l'appariement par
        # intersection ne peut pas blanchir une reduction reelle.
        long_x = "## Section\n\n" + ("Phrase pedagogique substantielle. " * 30)  # ~700c
        short_x_prime = "## Section\n\n"  # ~14c (frontmatter H2 + newline)
        y = "## Section breve\n\n" + ("Rappel court. " * 12)  # ~150c
        base = _nb(_md(long_x), _md(y))
        head = _nb(_md(y), _md(short_x_prime))  # X reduit a 2% + reorder
        findings = dml._compare_cells(dml.extract_md_cells(base),
                                      dml.extract_md_cells(head))
        # Y apparie en intersection (present des deux cotes) -> retire.
        # Residu [long_x] vs [short_x_prime] : longueur 700 -> 14, ratio 0.02
        # -> 1 finding TRUNCATED_CELL.
        assert len(findings) == 1
        assert findings[0]["kind"] == "TRUNCATED_CELL"
        assert findings[0]["ratio"] < 0.1

    def test_substitution_keeps_unchanged_cells_no_false_positive(self):
        # #19870 cas fondateur (PR #19831 PyMC-04) : sur 36 cellules md,
        # 6 byte-identiques, 8 reellement reduites, 1 creee. La PR supprime
        # la cellule campagne `fuse-16` et cree `lecture-marginales`. Le
        # multiset des contenus normalises differe (la nouvelle cellule a
        # un contenu distinct), les IDs different (cellule creee, pas
        # d'ancien ID) : on tombe dans la branche `else` de
        # `_compare_cells`. AVANT #19870, l'index-legacy croisait les
        # cellules et produisait 15 faux positifs TRUNCATED_CELL. APRES
        # #19870, l'intersection multiset retire les 6 cellules
        # byte-identiques avant l'appariement, le residu est trivial, et
        # seules les VRAIES reductions apparaissent.
        body_long = "## Section pedagogique\n\n" + ("Contenu substantiel. " * 30)  # ~700c
        body_intact_a = "## Cellule intacte A\n\n" + ("Detail pedagogique. " * 30)  # ~700c
        body_intact_b = "## Cellule intacte B\n\n" + ("Autre detail. " * 30)  # ~700c
        body_intact_c = "## Cellule intacte C\n\n" + ("Encore un detail. " * 30)  # ~700c
        body_intact_d = "## Cellule intacte D\n\n" + ("Suite. " * 30)  # ~700c
        body_intact_e = "## Cellule intacte E\n\n" + ("Plus. " * 30)  # ~700c
        body_intact_f = "## Cellule intacte F\n\n" + ("Encore. " * 30)  # ~700c
        body_truncated = "## Cellule reduite\n\n" + ("Tronquee. " * 5)  # ~80c
        body_new = "## Cellule creee\n\n" + ("Substance nouvelle. " * 20)  # ~400c
        # base : 6 cellules intactes, 1 reduite, 1 longue (substituee en head)
        base = _nb(
            _md(body_intact_a), _md(body_intact_b), _md(body_intact_c),
            _md(body_intact_d), _md(body_intact_e), _md(body_intact_f),
            _md(body_long),        # X : longue, sera substituee en head
            _md(body_truncated),   # Y : tronquee dans la PR (idx reel)
        )
        # head : 6 intactes (meme ordre), 1 nouvelle (au lieu de X), 1 tronquee
        head = _nb(
            _md(body_intact_a), _md(body_intact_b), _md(body_intact_c),
            _md(body_intact_d), _md(body_intact_e), _md(body_intact_f),
            _md(body_new),        # X' : substituee a la place de X
            _md(body_truncated),
        )
        findings = dml._compare_cells(dml.extract_md_cells(base),
                                      dml.extract_md_cells(head))
        # Les 6 cellules intactes sont retirees par l'intersection multiset.
        # body_truncated est present des deux cotes (meme contenu) -> retire.
        # Residu [body_long] vs [body_new] : 700c -> 400c, ratio ~0.57 < 0.75
        # -> 1 finding TRUNCATED_CELL.
        assert len(findings) == 1, (
            "6 cellules intactes retirees, 1 vraie reduction signalee. "
            f"Trouve: {findings!r}"
        )
        assert findings[0]["kind"] == "TRUNCATED_CELL"

    def test_partial_ids_use_subset_matching(self):
        # #10873 : si seulement certaines cellules ont un id (cas mixte),
        # l'appariement par ID porte sur le sous-ensemble id-e (alpha),
        # l'index sur le residu sans id. Notebooks identiques -> 0 finding
        # (l'ancienne politique all-or-nothing retombait en mode index).
        body_long = "## Section\n\n" + ("Phrase. " * 25)
        base = _nb(_md(body_long, cell_id="alpha"), _md(body_long))
        head = _nb(_md(body_long, cell_id="alpha"), _md(body_long))
        # IDs partiels : alpha en base[0] et head[0], mais base[1]/head[1] = None.
        findings = dml._compare_cells(dml.extract_md_cells(base),
                                      dml.extract_md_cells(head))
        assert findings == [], (
            "un notebook mixte identique ne doit PAS signaler avec le subset "
            f"matching (trouve: {findings!r})"
        )


# ---------------------------------------------------------------------------
# 5. Reformulation neutre (PAS de signal, design #4)
# ---------------------------------------------------------------------------
class TestNeutralRephraseNoSignal:
    def test_minor_tightening_below_threshold(self):
        # Une reformulation qui resserre le texte de ~15 % reste au-dessus du
        # seuil de 75 % -> pas de signal. (Seul un effondrement est signale.)
        long_body = ("Phrase pedagogique assez longue pour rester substantielle. " * 12)
        base = _nb(_md("## Titre\n\n" + long_body))
        # On retire ~10 % du contenu (une phrase sur dix), reste > 75 %.
        trimmed = "## Titre\n\n" + ("Phrase pedagogique assez longue pour rester substantielle. " * 11)
        head = _nb(_md(trimmed))
        findings = dml._compare_cells(dml.extract_md_cells(base), dml.extract_md_cells(head))
        assert findings == []


# ---------------------------------------------------------------------------
# 6. Motifs structurants (signal independant du seuil de caracteres)
# ---------------------------------------------------------------------------
class TestLostMotifs:
    def test_lost_navigation_motif_signals(self):
        # La disparition du bloc **Navigation** est signalee meme si la chute de
        # caracteres est borderline. NB : le mot-cle est matche case-insensitive,
        # donc le head ne doit PAS contenir "navigation" pour que la perte soit vue.
        base = _nb(_md("**Navigation** : [Index](README.md) | [Suivant](11.ipynb)"))
        head = _nb(_md("Titre simple."))
        findings = dml._compare_motifs(dml._collect_motifs(base), dml._collect_motifs(head))
        labels = [f["motif"] for f in findings]
        assert "Navigation" in labels

    def test_partial_nav_link_loss_signals(self):
        # Perte PARTIELLE de liens de navigation (4 -> 2) -> LOST_NAV_LINKS.
        base = _nb(_md("[a](1.ipynb) [b](2.ipynb) [c](3.ipynb) [d](4.ipynb)"))
        head = _nb(_md("[a](1.ipynb) [b](2.ipynb)"))
        findings = dml._compare_motifs(dml._collect_motifs(base), dml._collect_motifs(head))
        kinds = [(f["kind"], f["delta"]) for f in findings]
        assert ("LOST_NAV_LINKS", 2) in kinds

    def test_nav_link_retarget_to_readme_is_not_a_loss(self):
        # RE-CIBLE legitime : le lien de navigation passe d'une cible notebook au
        # `README.md` de serie (convention du sommaire haut du meme fichier, et
        # majoritaire sur les autres barres de navigation de la serie). Le lien
        # n'a pas disparu, sa cible a change -> aucun LOST_NAV_LINKS.
        # Regression d'origine : la regex ne comptait que les cibles `*.ipynb`,
        # donc cette re-cible faisait chuter le compte (4 -> 3) et etait
        # rapportee comme une perte de contenu, bloquant une PR dont l'objet
        # meme etait de reparer la couche de renvois.
        base = _nb(_md("[<- 17-MultiAgent-RL](17.ipynb) [Index](01-Setup.ipynb) [04b ->](04b.ipynb)"))
        head = _nb(_md("[<- 02-NormalForm](02.ipynb) [Index](README.md) [04b ->](04b.ipynb)"))
        findings = dml._compare_motifs(dml._collect_motifs(base), dml._collect_motifs(head))
        assert all(f["kind"] != "LOST_NAV_LINKS" for f in findings)

    def test_nav_link_real_removal_still_signals(self):
        # Contre-epreuve : un lien REELLEMENT supprime decremente toujours le
        # compte apres l'elargissement aux cibles `README.md`. Sans ce test,
        # elargir la regex pourrait masquer une vraie perte.
        base = _nb(_md("[a](1.ipynb) [Index](README.md) [b](2.ipynb)"))
        head = _nb(_md("[a](1.ipynb) [Index](README.md)"))
        findings = dml._compare_motifs(dml._collect_motifs(base), dml._collect_motifs(head))
        kinds = [(f["kind"], f["delta"]) for f in findings]
        assert ("LOST_NAV_LINKS", 1) in kinds

    def test_motif_preserved_no_signal(self):
        # Le motif survit -> pas de signal.
        base = _nb(_md("**Navigation** : [Index](README.md)"))
        head = _nb(_md("**Navigation** : [Index](README.md) | [Suivant](2.ipynb)"))
        findings = dml._compare_motifs(dml._collect_motifs(base), dml._collect_motifs(head))
        assert all(f["kind"] != "LOST_MOTIF" for f in findings)


# ---------------------------------------------------------------------------
# 6b. Liens de navigation : cibles distinctes vivantes (#17392)
# ---------------------------------------------------------------------------
class TestNavLinkDistinctLiveTargets:
    """#17392 : l'identite d'un lien de navigation est sa CIBLE normalisee
    (ancre ignoree), pas son occurrence. Une cible de base absente de la tete
    n'est PERDUE que si trois excuses ecrites ne s'appliquent aucune :
    (e1) cible MORTE en base (reparation), (e2) libelle REELLEMENT deplace
    (appariement libelle->cible change ; un libelle generique qui survit
    sur une cible deja pointee en base n'excuse pas -- decision ai-01
    2026-09-24, option a), (e3) cibles nouvelles compensant les perdues a
    1:1 (reconstruction bornee). Cas fondateur : PR dedoublonnant un bloc
    de nav legacy -- 7 instances -> 4, 4 cibles -> 3 ; la cible perdue
    (README de serie, VIVANT depuis 7e69518092) garde un libelle Index
    en tete, mais SUR UNE CIBLE DEJA POINTEE EN BASE -> ROUGE : la perte
    est visible, a justifier dans le body de la PR qui la fait."""

    def _lab6_fixture(self, tmp_path):
        # Reproduit la geometrie reelle de Lab6-First-Agent : dossier du
        # notebook a 5 niveaux ; ../../README.md = README du Day3 (VIVANT,
        # cree) ; ../../../../README.md = README de serie DataScienceWithAgents
        # (VIVANT aussi : existe depuis 7e69518092, 2026-07-21 -- verifie
        # `git cat-file -e` origin/main et merge-base #17392 ; re-audite par
        # l'adjoint 2026-09-23, corrige ici).
        lab6 = tmp_path / "06-Agents-de-Donnees" / "Day3-Data-Agents" / "Labs" / "Lab6-First-Agent"
        lab6.mkdir(parents=True)
        (tmp_path / "06-Agents-de-Donnees" / "Day3-Data-Agents" / "README.md").write_text(
            "day3", encoding="utf-8")
        (tmp_path / "README.md").write_text("serie", encoding="utf-8")
        nb = lab6 / "AgD-06-First-Agent-Python.ipynb"
        nb.write_text(json.dumps(_nb(_md("# Lab6"))), encoding="utf-8")
        return nb

    _LAB6_BASE = _nb(
        _md("[Index](../../../../README.md)\n"
            "[<< Lab5](../Lab5-Viz-ML/AgD-05-Viz-ML-Python.ipynb)\n"
            "[Lab7 >>](../Lab7-Data-Analysis-Agent/AgD-07-Data-Analysis-Agent-Python.ipynb)"),
        _md("[Lab 5 <<](../Lab5-Viz-ML/AgD-05-Viz-ML-Python.ipynb)\n"
            "[Index](../../README.md)\n"
            "[>> Lab 7](../Lab7-Data-Analysis-Agent/AgD-07-Data-Analysis-Agent-Python.ipynb)"),
        _md("Corps pedagogique substantiel du lab. " * 8),
        _md("[Index ML](../../../../README.md)"),
    )
    _LAB6_HEAD = _nb(
        _md("[Lab 5 <<](../Lab5-Viz-ML/AgD-05-Viz-ML-Python.ipynb)\n"
            "[Index](../../README.md)\n"
            "[>> Lab 7](../Lab7-Data-Analysis-Agent/AgD-07-Data-Analysis-Agent-Python.ipynb)"),
        _md("Corps pedagogique substantiel du lab. " * 8),
        _md("[Journee 3](../../README.md)"),
    )

    def test_lab6_dedup_generic_surviving_label_still_signals(self, tmp_path):
        # FIGE le cas reel #17392 (decision ai-01 2026-09-24, option a) :
        # base 7 instances / 4 cibles, tete 4 instances / 3 cibles. La cible
        # disparue (README de serie) est VIVANTE en base -- e1 ne s'applique
        # PAS. Le libelle Index survit bien en tete, mais sur ../../README.md
        # qu'il pointait DEJA en base (cellule 2) : l'appariement n'a pas
        # change, ce n'est pas un deplacement -> e2 ne l'excuse PAS. La perte
        # est SIGNALEE : la PR qui deplace vraiment ce lien le justifie dans
        # son body.
        nb = self._lab6_fixture(tmp_path)
        findings = dml._compare_motifs(
            dml._collect_motifs(self._LAB6_BASE), dml._collect_motifs(self._LAB6_HEAD),
            nav_base_path=nb, nav_base_ref=None,
        )
        nav = [f for f in findings if f["kind"] == "LOST_NAV_LINKS"]
        assert len(nav) == 1, findings
        assert nav[0]["lost_targets"] == ["../../../../README.md"]
        assert nav[0]["repaired_dead_targets"] == []

    def test_lab6_case_end_to_end_scan(self, tmp_path):
        # Meme cas, via scan_notebook complet : la liveness passe par
        # path_exists_at_ref (ref git). Toutes les cibles sont vivantes
        # (le README de serie est cree dans la fixture) ; le verdict ROUGE
        # repose sur e2 restreinte (libelle non deplace), pas sur une
        # mortalite de cible.
        nb = self._lab6_fixture(tmp_path)
        nb.write_text(json.dumps(self._LAB6_HEAD), encoding="utf-8")
        with mock.patch.object(dml, "read_notebook_at_ref",
                               return_value=self._LAB6_BASE), \
             mock.patch.object(dml, "ref_resolves", return_value=True), \
             mock.patch.object(dml, "path_exists_at_ref",
                               return_value=True):
            r = dml.scan_notebook(nb, base_ref="MOCK_BASE", head_ref=None)
        nav = [f for f in r["findings"] if f["kind"] == "LOST_NAV_LINKS"]
        assert len(nav) == 1, r["findings"]
        assert nav[0]["lost_targets"] == ["../../../../README.md"]

    def test_live_target_loss_still_signals(self, tmp_path):
        # CONTROLE POSITIF : une cible VIVANTE en base, absente de la tete,
        # sans libelle survivant ni cible gagnee -> LOST_NAV_LINKS. La tete
        # garde un lien (perte PARTIELLE : le regime LOST_NAV_LINKS, pas le
        # LOST_MOTIF de la disparition totale).
        nb = self._lab6_fixture(tmp_path)
        extras = tmp_path / "06-Agents-de-Donnees" / "Day3-Data-Agents" / "Extras"
        extras.mkdir()
        (extras / "Extras.ipynb").write_text("{}", encoding="utf-8")
        base = _nb(_md("[Extras](../../Extras/Extras.ipynb) [Index](../../README.md)"))
        head = _nb(_md("[Index](../../README.md)"))
        findings = dml._compare_motifs(
            dml._collect_motifs(base), dml._collect_motifs(head),
            nav_base_path=nb, nav_base_ref=None,
        )
        nav = [f for f in findings if f["kind"] == "LOST_NAV_LINKS"]
        assert len(nav) == 1, findings
        assert nav[0]["lost_targets"] == ["../../Extras/Extras.ipynb"]

    def test_dead_repair_does_not_mask_live_loss(self, tmp_path):
        # Transparence : un meme diff qui repare une cible morte ET perd une
        # cible vivante -> seule la vivante compte, la morte est listee comme
        # reparee (audit) dans le finding.
        nb = self._lab6_fixture(tmp_path)
        extras = tmp_path / "06-Agents-de-Donnees" / "Day3-Data-Agents" / "Extras"
        extras.mkdir()
        (extras / "Extras.ipynb").write_text("{}", encoding="utf-8")
        base = _nb(_md("[Mort](../../Old/README.md) [Vivant](../../Extras/Extras.ipynb) [Index](../../README.md)"))
        head = _nb(_md("[Index](../../README.md)"))
        findings = dml._compare_motifs(
            dml._collect_motifs(base), dml._collect_motifs(head),
            nav_base_path=nb, nav_base_ref=None,
        )
        nav = [f for f in findings if f["kind"] == "LOST_NAV_LINKS"]
        assert len(nav) == 1, findings
        assert nav[0]["lost_targets"] == ["../../Extras/Extras.ipynb"]
        assert nav[0]["repaired_dead_targets"] == ["../../Old/README.md"]

    def test_retarget_same_label_excused(self, tmp_path):
        # (e2) RETARGET, regle ecrite : le libelle du lien survit en tete en
        # pointant ailleurs -> l'affleurement de navigation garde son
        # etiquette, ce n'est pas une perte (cf. note NAV_LINK_RE : re-cible
        # notebook -> README de serie, convention majoritaire).
        nb = self._lab6_fixture(tmp_path)
        extras = tmp_path / "06-Agents-de-Donnees" / "Day3-Data-Agents" / "Extras"
        extras.mkdir()
        (extras / "Extras.ipynb").write_text("{}", encoding="utf-8")
        base = _nb(_md("[Index](../../README.md) [Notes](../../Extras/Extras.ipynb)"))
        head = _nb(_md("[Index](../../README.md) [Notes](../../README.md)"))
        findings = dml._compare_motifs(
            dml._collect_motifs(base), dml._collect_motifs(head),
            nav_base_path=nb, nav_base_ref=None,
        )
        assert all(f["kind"] != "LOST_NAV_LINKS" for f in findings), findings

    def test_e2_generic_label_on_kept_target_does_not_excuse(self, tmp_path):
        # Le piege Lab6 en isole : le libelle Index survit en tete, mais sur
        # une cible qu'il pointait DEJA en base -- l'appariement libelle->
        # cible n'a pas change, ce n'est pas un deplacement. La perte de la
        # cible vivante reste signalee (frontiere option a, ai-01 2026-09-24).
        nb = self._lab6_fixture(tmp_path)
        extras = tmp_path / "06-Agents-de-Donnees" / "Day3-Data-Agents" / "Extras"
        extras.mkdir()
        (extras / "Extras.ipynb").write_text("{}", encoding="utf-8")
        base = _nb(_md("[Index](../../Extras/Extras.ipynb) [Index](../../README.md)"))
        head = _nb(_md("[Index](../../README.md)"))
        findings = dml._compare_motifs(
            dml._collect_motifs(base), dml._collect_motifs(head),
            nav_base_path=nb, nav_base_ref=None,
        )
        nav = [f for f in findings if f["kind"] == "LOST_NAV_LINKS"]
        assert len(nav) == 1, findings
        assert nav[0]["lost_targets"] == ["../../Extras/Extras.ipynb"]

    def test_e2_label_repointed_to_new_target_excused(self, tmp_path):
        # L'autre cote de la frontiere : le libelle du lien perdu pointe en
        # tete une cible NOUVELLE pour lui (appariement change) -> deplacement
        # REEL, excuse e2.
        nb = self._lab6_fixture(tmp_path)
        extras = tmp_path / "06-Agents-de-Donnees" / "Day3-Data-Agents" / "Extras"
        extras.mkdir()
        (extras / "Extras.ipynb").write_text("{}", encoding="utf-8")
        base = _nb(_md("[Index](../../Extras/Extras.ipynb)"))
        head = _nb(_md("[Index](../../README.md)"))
        findings = dml._compare_motifs(
            dml._collect_motifs(base), dml._collect_motifs(head),
            nav_base_path=nb, nav_base_ref=None,
        )
        assert all(f["kind"] != "LOST_NAV_LINKS" for f in findings), findings

    def test_unresolvable_context_stays_conservative(self, tmp_path):
        # Sans contexte de resolution (nav_base_path=None, fixtures sans
        # depot), la liveness est reputee VIVE : une cible absente de la
        # tete reste signalee. Le garde ne se desarme pas faute de contexte.
        base = _nb(_md("[a](1.ipynb) [b](2.ipynb)"))
        head = _nb(_md("[a](1.ipynb)"))
        findings = dml._compare_motifs(
            dml._collect_motifs(base), dml._collect_motifs(head),
            nav_base_path=None, nav_base_ref=None,
        )
        assert any(f["kind"] == "LOST_NAV_LINKS" for f in findings)

    def test_e3_bounded_one_gain_cannot_excuse_three_losses(self, tmp_path):
        # (e3) BORNEE 1:1, probe P2 de l'audit : 3 cibles vivantes perdues,
        # 1 gagnee -> ROUGE. L'ancien `if gained: continue` non borne
        # laissait ce cas propre (moins detecteur que le garde d'origine).
        nb = self._lab6_fixture(tmp_path)
        day3 = tmp_path / "06-Agents-de-Donnees" / "Day3-Data-Agents"
        extras = day3 / "Extras"
        extras.mkdir()
        (extras / "E.ipynb").write_text("{}", encoding="utf-8")
        lab5 = tmp_path / "06-Agents-de-Donnees" / "Day3-Data-Agents" / "Labs" / "Lab5-Viz-ML"
        lab5.mkdir()
        (lab5 / "AgD-05-Viz-ML-Python.ipynb").write_text("{}", encoding="utf-8")
        base = _nb(_md("[Prev](../../README.md) [Next](../../Extras/E.ipynb) "
                       "[Sommaire](../../../../README.md)"))
        head = _nb(_md("[Voir aussi](../Lab5-Viz-ML/AgD-05-Viz-ML-Python.ipynb)"))
        findings = dml._compare_motifs(
            dml._collect_motifs(base), dml._collect_motifs(head),
            nav_base_path=nb, nav_base_ref=None,
        )
        nav = [f for f in findings if f["kind"] == "LOST_NAV_LINKS"]
        assert len(nav) == 1, findings
        assert set(nav[0]["lost_targets"]) == {
            "../../README.md", "../../Extras/E.ipynb", "../../../../README.md"}
        assert nav[0]["delta"] == 3

    def test_e3_one_for_one_still_excused(self, tmp_path):
        # (e3) au pair : 1 cible vivante perdue, 1 cible nouvelle gagnee ->
        # la barre est reconstruite a l'identique -> vert.
        nb = self._lab6_fixture(tmp_path)
        day3 = tmp_path / "06-Agents-de-Donnees" / "Day3-Data-Agents"
        extras = day3 / "Extras"
        extras.mkdir()
        (extras / "E.ipynb").write_text("{}", encoding="utf-8")
        base = _nb(_md("[Prev](../../README.md)"))
        head = _nb(_md("[Voir aussi](../../Extras/E.ipynb)"))
        findings = dml._compare_motifs(
            dml._collect_motifs(base), dml._collect_motifs(head),
            nav_base_path=nb, nav_base_ref=None,
        )
        assert all(f["kind"] != "LOST_NAV_LINKS" for f in findings), findings


# ---------------------------------------------------------------------------
# 7. scan_notebook end-to-end (base via mock, head = working tree tmp file)
# ---------------------------------------------------------------------------
class TestScanNotebook:
    def _scan(self, tmp_path, base_nb, head_nb, nb_name="x.ipynb"):
        p = tmp_path / nb_name
        p.write_text(json.dumps(head_nb), encoding="utf-8")
        # Mock aussi ref_resolves (True) et path_exists_at_ref (True) : un
        # notebook EXISTANT a la base atteint la comparaison (follow-up #8662).
        with mock.patch.object(dml, "read_notebook_at_ref", return_value=base_nb), \
             mock.patch.object(dml, "ref_resolves", return_value=True), \
             mock.patch.object(dml, "path_exists_at_ref", return_value=True):
            return dml.scan_notebook(p, base_ref="MOCK_BASE", head_ref=None)

    def test_truncation_end_to_end(self, tmp_path):
        r = self._scan(tmp_path, _nb(_md(EXERCISE_BODY)), _nb(_md("> **Indices :**")))
        assert r["stats"]["findings_count"] >= 1
        assert any(f["kind"] == "TRUNCATED_CELL" for f in r["findings"])

    def test_clean_demotion_end_to_end(self, tmp_path):
        # Demotion legitime (titre -> callout, contenu preserve) -> 0 finding.
        before = "# Titre\n\n" + ("Contenu pedagogique substantiel. " * 15)
        after = "## Titre\n\n" + ("Contenu pedagogique substantiel. " * 15)
        r = self._scan(tmp_path, _nb(_md(before)), _nb(_md(after)))
        assert r["stats"]["findings_count"] == 0


# ---------------------------------------------------------------------------
# 8. main() exit codes
# ---------------------------------------------------------------------------
class TestMainExitCodes:
    def _run(self, tmp_path, base_nb, head_nb):
        p = tmp_path / "x.ipynb"
        p.write_text(json.dumps(head_nb), encoding="utf-8")
        # Mock ref_resolves (True) et path_exists_at_ref (True) : notebook
        # EXISTANT a la base -> la comparaison s'execute (follow-up #8662).
        with mock.patch.object(dml, "read_notebook_at_ref", return_value=base_nb), \
             mock.patch.object(dml, "ref_resolves", return_value=True), \
             mock.patch.object(dml, "path_exists_at_ref", return_value=True):
            return dml.main([str(p), "--base", "MOCK", "--check"])

    def test_exit_1_on_truncation(self, tmp_path):
        assert self._run(tmp_path, _nb(_md(EXERCISE_BODY)), _nb(_md("> **Indices :**"))) == 1

    def test_exit_0_on_clean(self, tmp_path):
        before = "# Titre\n\n" + ("Contenu. " * 20)
        after = "## Titre\n\n" + ("Contenu. " * 20)
        assert self._run(tmp_path, _nb(_md(before)), _nb(_md(after))) == 0

    def test_exit_2_on_missing_base_ref(self, tmp_path):
        # Notebook EXISTANT mais illisible (ref valide, path presente, contenu
        # illisible) -> erreur -> exit 2 (garde anti-auto-desarmement preserve).
        p = tmp_path / "x.ipynb"
        p.write_text(json.dumps(_nb(_md("ok"))), encoding="utf-8")
        with mock.patch.object(dml, "ref_resolves", return_value=True), \
             mock.patch.object(dml, "path_exists_at_ref", return_value=True), \
             mock.patch.object(dml, "read_notebook_at_ref", return_value=None):
            assert dml.main([str(p), "--base", "BAD_REF", "--check"]) == 2


# ---------------------------------------------------------------------------
# 9. New-file exemption + invalid-ref guard (follow-up #8655/#8662)
# ---------------------------------------------------------------------------
class TestNewFileExemptionAndRefGuard:
    """Un notebook NOUVEAU (absent a la base) est exempt de content-loss ; un
    ref de base invalide reste rc=2 (garde anti-auto-desarmement preserve)."""

    def test_new_file_exempt_no_findings(self, tmp_path):
        # Notebook absent a la base (nouveau) -> exempt, 0 findings, new_file=True.
        p = tmp_path / "x.ipynb"
        p.write_text(json.dumps(_nb(_md(EXERCISE_BODY))), encoding="utf-8")
        with mock.patch.object(dml, "ref_resolves", return_value=True), \
             mock.patch.object(dml, "path_exists_at_ref", return_value=False), \
             mock.patch.object(dml, "read_notebook_at_ref", return_value=None):
            r = dml.scan_notebook(p, base_ref="MOCK_BASE", head_ref=None)
        assert r.get("new_file") is True
        assert r["stats"]["findings_count"] == 0
        assert "error" not in r

    def test_new_file_main_exits_0(self, tmp_path):
        # main() renvoie 0 pour un nouveau fichier (rien a perdre, tout est ajoute).
        p = tmp_path / "x.ipynb"
        p.write_text(json.dumps(_nb(_md(EXERCISE_BODY))), encoding="utf-8")
        with mock.patch.object(dml, "ref_resolves", return_value=True), \
             mock.patch.object(dml, "path_exists_at_ref", return_value=False), \
             mock.patch.object(dml, "read_notebook_at_ref", return_value=None):
            assert dml.main([str(p), "--base", "MOCK", "--check"]) == 0

    def test_invalid_ref_exits_2_disarm_preserved(self, tmp_path):
        # Ref de base invalide -> rc=2 : le garde anti-auto-desarmement (#8662)
        # reste arme. Sans ref_resolves, un BASE casse ferait passer tous les
        # chemins pour "nouveaux" (path_exists_at_ref False) -> desarmement silencieux.
        p = tmp_path / "x.ipynb"
        p.write_text(json.dumps(_nb(_md("ok"))), encoding="utf-8")
        with mock.patch.object(dml, "ref_resolves", return_value=False):
            assert dml.main([str(p), "--base", "BAD_REF", "--check"]) == 2


# ---------------------------------------------------------------------------
# 9b. Artefact de run genere exempte (#15349)
# ---------------------------------------------------------------------------
class TestGeneratedArtifact:
    """Un notebook dont le markdown est une sortie de run LLM non deterministe
    (nom d'artefact canonique + trace papermill) est exempte de content-loss :
    base-vs-head mesure la variance de la generation, pas une perte de contenu
    (#15349). La dispense n'est pas path-based aveugle : sans trace papermill,
    ou sous un nom hors ``GENERATED_ARTIFACT_NAMES``, le notebook reste verifie.
    """

    @staticmethod
    def _head_with_papermill(body="> **Indices :**"):
        """Tete dont la cellule markdown s'est effondree (ratio << 0.75)."""
        head = _nb(_md(body))
        head["metadata"]["papermill"] = {
            "input_path": "SemanticKernel-99-Notebook-Generated-Python.ipynb",
            "output_path": "SemanticKernel-99-Notebook-Generated-Python.ipynb",
        }
        return head

    def _scan_gen(self, tmp_path, head_nb, nb_name="SemanticKernel-99-Notebook-Generated-Python.ipynb"):
        p = tmp_path / nb_name
        p.write_text(json.dumps(head_nb), encoding="utf-8")
        with mock.patch.object(dml, "read_notebook_at_ref",
                               return_value=_nb(_md(EXERCISE_BODY))), \
             mock.patch.object(dml, "ref_resolves", return_value=True), \
             mock.patch.object(dml, "path_exists_at_ref", return_value=True):
            return dml.scan_notebook(p, base_ref="MOCK_BASE", head_ref=None)

    def test_generated_artifact_exempted(self, tmp_path):
        # Artefact de run (nom canonique + papermill) -> exempt, 0 finding.
        r = self._scan_gen(tmp_path, self._head_with_papermill())
        assert r.get("generated_artifact") is True
        assert r["stats"]["findings_count"] == 0
        assert "error" not in r

    def test_generated_artifact_main_exits_0(self, tmp_path):
        # main() --check renvoie 0 pour l'artefact (le garde ne le rougit pas).
        p = tmp_path / "SemanticKernel-99-Notebook-Generated-Python.ipynb"
        p.write_text(json.dumps(self._head_with_papermill()), encoding="utf-8")
        with mock.patch.object(dml, "read_notebook_at_ref",
                               return_value=_nb(_md(EXERCISE_BODY))), \
             mock.patch.object(dml, "ref_resolves", return_value=True), \
             mock.patch.object(dml, "path_exists_at_ref", return_value=True):
            assert dml.main([str(p), "--base", "MOCK", "--check"]) == 0

    def test_generated_artifact_needs_papermill_trace(self, tmp_path):
        # Meme nom d'artefact mais AUCUNE trace papermill -> verifie (non
        # path-based aveugle) -> la troncature est signalee.
        r = self._scan_gen(tmp_path, _nb(_md("> **Indices :**")))
        assert r.get("generated_artifact") is not True
        assert r["stats"]["findings_count"] >= 1
        assert any(f["kind"] == "TRUNCATED_CELL" for f in r["findings"])

    def test_non_generated_name_not_exempt(self, tmp_path):
        # Trace papermill mais nom hors GENERATED_ARTIFACT_NAMES -> pas exempte.
        r = self._scan_gen(tmp_path, self._head_with_papermill(),
                           nb_name="ordinary.ipynb")
        assert r.get("generated_artifact") is not True
        assert r["stats"]["findings_count"] >= 1

    def test_predicate_unit(self):
        # Predicat pur : nom canonique + papermill -> True ; sans papermill
        # -> False ; nom hors liste -> False (avant meme de lire la metadata).
        assert dml._is_generated_artifact(
            Path("SemanticKernel-99-Notebook-Generated-Python.ipynb"), self._head_with_papermill()) is True
        assert dml._is_generated_artifact(
            Path("SemanticKernel-99-Notebook-Generated-Python.ipynb"), _nb(_md("x"))) is False
        assert dml._is_generated_artifact(
            Path("ordinary.ipynb"), self._head_with_papermill()) is False


# ---------------------------------------------------------------------------
# 10. Frontmatter cost -> metadata.cost migration (#8919)
# ---------------------------------------------------------------------------
# Un bloc frontmatter YAML `cost:` retire d'une cellule alors que ses champs
# sont migres dans nb['metadata']['cost'] est une transformation LEGITIME (cas
# #8916) : le gate ne doit PAS la signaler. Mais une suppression seche, ou une
# migration laissant un metadata.cost DIVERGENT (cpu_min 0 au lieu de 20/45,
# reduced_pedagogical None au lieu d'un chemin -- piege #8908/#8912/#8914), doit
# rester ROUGE. Le detecteur reste mordant sur cette classe.
FRONTMATTER_COST_BLOCK = """---
title: Foo/quantbook
cost:
  api_usd_est: 0.0
  api_provider: none
  cpu_min: 15
  gpu_required: false
  network: true
  external_account: quantconnect-organization
  free_alternative: null
  reduced_pedagogical: path/to/free-nb.ipynb
  reproducibility: HIGH
  metadata_written: 2026-07-23T08:00Z
  validator: qc_cloud
---
"""
FAITHFUL_COST = {
    "api_usd_est": 0.0, "api_provider": "none", "cpu_min": 15,
    "gpu_required": False, "network": True,
    "external_account": "quantconnect-organization", "free_alternative": None,
    "reduced_pedagogical": "path/to/free-nb.ipynb", "reproducibility": "HIGH",
    "metadata_written": "2026-07-23T08:00Z", "validator": "qc_cloud",
}


def _nb_with_cost(cost, *cells):
    nb = _nb(*cells)
    nb["metadata"]["cost"] = cost
    return nb


class TestFrontmatterCostMigration:
    """La migration frontmatter cost -> metadata.cost equivalente est invisible ;
    une migration divergente ou absente reste signaler (#8919)."""

    def _scan(self, tmp_path, base_nb, head_nb, nb_name="x.ipynb"):
        p = tmp_path / nb_name
        p.write_text(json.dumps(head_nb), encoding="utf-8")
        with mock.patch.object(dml, "read_notebook_at_ref", return_value=base_nb), \
             mock.patch.object(dml, "ref_resolves", return_value=True), \
             mock.patch.object(dml, "path_exists_at_ref", return_value=True):
            return dml.scan_notebook(p, base_ref="MOCK_BASE", head_ref=None)

    # --- unit : parsing + equivalence ---
    def test_parse_frontmatter_cost_extracts_keys(self):
        cost = dml._parse_frontmatter_cost(FRONTMATTER_COST_BLOCK + "# H1\n")
        assert cost is not None
        assert set(cost) == set(FAITHFUL_COST)
        assert cost["cpu_min"] == "15"
        assert cost["free_alternative"] == "null"

    def test_parse_returns_none_without_frontmatter(self):
        assert dml._parse_frontmatter_cost("# Plain H1\n\nprose") is None
        assert dml._parse_frontmatter_cost("---\ntitle: x\n---\n# no cost block") is None

    def test_cost_equivalent_faithful(self):
        equiv, div = dml._cost_equivalent(
            dml._parse_frontmatter_cost(FRONTMATTER_COST_BLOCK), FAITHFUL_COST)
        assert equiv is True and div == []

    def test_cost_equivalent_flags_divergent_field(self):
        # cpu_min 15 -> 0, reduced_pedagogical path -> None (le piege #8908).
        base_cost = dml._parse_frontmatter_cost(FRONTMATTER_COST_BLOCK)
        divergent = dict(FAITHFUL_COST, cpu_min=0, reduced_pedagogical=None)
        equiv, div = dml._cost_equivalent(base_cost, divergent)
        assert equiv is False
        assert "cpu_min" in div and "reduced_pedagogical" in div

    def test_normalize_cost_value_yaml_json_parity(self):
        # YAML str "null" == JSON None ; "true"==True ; "0.0"==0.0 ; "HIGH"=="high"
        assert dml._normalize_cost_value("null") == dml._normalize_cost_value(None)
        assert dml._normalize_cost_value("true") == dml._normalize_cost_value(True)
        assert dml._normalize_cost_value("0.0") == dml._normalize_cost_value(0.0)
        assert dml._normalize_cost_value("HIGH") == dml._normalize_cost_value("high")

    # --- end-to-end : le gate dit VERT/ROUGE correctement ---
    def test_faithful_migration_no_finding(self, tmp_path):
        # #8916 : frontmatter migre verbatim dans metadata.cost -> VERT.
        body = "# Research QuantBook: Foo\n\n" + ("Substantive prose. " * 15)
        base = _nb(_md(FRONTMATTER_COST_BLOCK + body))
        head = _nb_with_cost(FAITHFUL_COST, _md(body))
        r = self._scan(tmp_path, base, head)
        assert r["stats"]["findings_count"] == 0, r["findings"]

    def test_divergent_cost_migration_signals(self, tmp_path):
        # #8908 skeleton : frontmatter retire mais metadata.cost diverge
        # (cpu_min 0 au lieu de 15) -> ROUGE + nomme le champ divergent.
        body = "# Research QuantBook: Foo\n\n" + ("Substantive prose. " * 15)
        base = _nb(_md(FRONTMATTER_COST_BLOCK + body))
        divergent = dict(FAITHFUL_COST, cpu_min=0, reduced_pedagogical=None)
        head = _nb_with_cost(divergent, _md(body))
        r = self._scan(tmp_path, base, head)
        kinds = {f["kind"] for f in r["findings"]}
        assert "FRONTMATTER_COST_DIVERGENCE" in kinds, r["findings"]
        div = [f for f in r["findings"] if f["kind"] == "FRONTMATTER_COST_DIVERGENCE"][0]
        assert "cpu_min" in div["divergent_fields"]
        assert "reduced_pedagogical" in div["divergent_fields"]

    def test_frontmatter_stripped_no_head_cost_signals(self, tmp_path):
        # Suppression seche : frontmatter retire, AUCUN metadata.cost -> ROUGE.
        body = "# Research QuantBook: Foo\n\n" + ("Substantive prose. " * 15)
        base = _nb(_md(FRONTMATTER_COST_BLOCK + body))
        head = _nb(_md(body))  # metadata.cost absent
        r = self._scan(tmp_path, base, head)
        assert any(f["kind"] == "FRONTMATTER_COST_DIVERGENCE" for f in r["findings"])

    def test_migration_plus_prose_truncation_still_signals(self, tmp_path):
        # Le strip du frontmatter ne doit PAS devenir un permis de tronquer la
        # prose : migration equivalente MAIS prose massivement coupee -> ROUGE.
        body = "# Research QuantBook: Foo\n\n" + ("Substantive prose. " * 15)
        base = _nb(_md(FRONTMATTER_COST_BLOCK + body))
        truncated = "# Research QuantBook: Foo\n"  # toute la prose perdue
        head = _nb_with_cost(FAITHFUL_COST, _md(truncated))
        r = self._scan(tmp_path, base, head)
        assert any(f["kind"] == "TRUNCATED_CELL" for f in r["findings"])


# ---------------------------------------------------------------------------
# 11. Review #8921 : cas REELS (SK-1 commente, Claudish notes non migrees)
# ---------------------------------------------------------------------------
# Les frontmatters reels portent leur justification en commentaire YAML inline et
# colocquent parfois une cle informative (notes:). La fonction d'equivalence doit
# (1) ignorer les commentaires, (2) comparer numeriquement (0.10 == 0.1),
# (3) accepter none -> valeur et metadata_written rafraichi comme des progres,
# (4) signaler une cle colocataire (notes:) perdue faute de migration.
SK1_FRONTMATTER = """---
title: GenAI/SemanticKernel-Intro
notes: |
  Raisonnement sur le cout (migre vers metadata.cost.notes, c.945).
cost:
  api_usd_est: 0.10           # ~5 appels kernel.invoke gpt-4o (~800 tokens/call)
  api_provider: openai        # openai_api_key + openai_chat_model_id=gpt-4o
  cpu_min: 1                  # cpu-only (pure api client, pas de gpu)
  gpu_required: false         # inference cote serveur openai
  network: true               # appels api openai obligatoires
  external_account: openai    # cle openai_api_key requise
  reproducibility: HIGH
  validator: openai_key
  free_alternative: null
  metadata_written: 2026-07-24
---
"""
# Head : valeurs PROPRES (sans commentaires) + free_alternative enrichi (null ->
# chemin reel = gain) + metadata_written rafraichi + notes migrees (c.945).
SK1_HEAD_COST = {
    "api_usd_est": 0.1, "api_provider": "openai", "cpu_min": 1,
    "gpu_required": False, "network": True, "external_account": "openai",
    "reproducibility": "HIGH", "validator": "openai_key",
    "free_alternative": "MyIA.AI.Notebooks/GenAI/Texte/Texte-10-Inference-LLM-Locale-Python.ipynb",
    "metadata_written": "2026-07-28",
    "notes": "Raisonnement sur le cout migre (c.945).",
}

# Claudish : 5 lignes de notes (routage 3 tiers, alternative gratuite) NON migrees.
CLAUDISH_FRONTMATTER = """---
title: GenAI/Vibe-Coding/Claudish/notebooks/01-Intro
notes: |
  Routage 3 tiers (Claude/GPT/Gemini) selon le contexte.
  CE notebook EST l'alternative gratuite (endpoint public communal).
  Raisonnement humain sur le cout : 0 USD cote serveur.
cost:
  api_usd_est: 0.0
  cpu_min: 1
---
"""


class TestFrontmatterCostReviewFixes:
    """Review #8921 : equivalence robuste aux commentaires, numerique, aux progres
    (none -> valeur, date) et aux cles colocataires (notes:) non migrees."""

    def _scan(self, tmp_path, base_nb, head_nb, nb_name="x.ipynb"):
        p = tmp_path / nb_name
        p.write_text(json.dumps(head_nb), encoding="utf-8")
        with mock.patch.object(dml, "read_notebook_at_ref", return_value=base_nb), \
             mock.patch.object(dml, "ref_resolves", return_value=True), \
             mock.patch.object(dml, "path_exists_at_ref", return_value=True):
            return dml.scan_notebook(p, base_ref="MOCK_BASE", head_ref=None)

    # --- #8921-1 : commentaires YAML inline ignores ---
    def test_inline_comment_stripped(self):
        # `1  # cpu-only` == `1` ; `openai  # cle requise` == `openai`.
        assert dml._normalize_cost_value("1                  # cpu-only") == "1.0"
        assert dml._normalize_cost_value("openai        # openai_api_key") == "openai"
        # Un `#` colle a un caractere (URL) n'est PAS un commentaire -> preserve.
        assert "h#frag" in dml._normalize_cost_value("http://h#frag")

    # --- #8921-2 : comparaison numerique (0.10 == 0.1) ---
    def test_numeric_comparison(self):
        assert dml._normalize_cost_value("0.10") == dml._normalize_cost_value(0.1)
        assert dml._normalize_cost_value("0.10") == dml._normalize_cost_value("0.1")
        assert dml._normalize_cost_value(1) == dml._normalize_cost_value("1.0")

    # --- #8921-3 : none -> valeur = gain ; metadata_written exclu ---
    def test_none_to_value_is_gain_not_divergence(self):
        # free_alternative null -> chemin reel : ne doit PAS etre divergent.
        equiv, div = dml._cost_equivalent(
            {"free_alternative": "null"}, {"free_alternative": "path/to/nb.ipynb"})
        assert equiv is True and div == []

    def test_metadata_written_excluded(self):
        # Une date rafraichie a la migration n'est pas une divergence.
        equiv, div = dml._cost_equivalent(
            {"metadata_written": "2026-07-24"}, {"metadata_written": "2026-07-28"})
        assert equiv is True and div == []

    def test_value_to_none_is_loss_still_divergent(self):
        # Symetrie : valeur -> none EST une perte (reduced_pedagogical path -> None).
        equiv, div = dml._cost_equivalent(
            {"reduced_pedagogical": "path/to/nb.ipynb"}, {"reduced_pedagogical": None})
        assert equiv is False and "reduced_pedagogical" in div

    # --- #8921-4 : cle colocataire (notes:) non migree ---
    def test_frontmatter_non_cost_keys_detected(self):
        # SK-1 porte une cle notes: hors cost: -> detectee.
        assert "notes" in dml._frontmatter_non_cost_keys(SK1_FRONTMATTER)
        # Le bloc QC de reference n'a que title + cost -> aucune cle extra.
        assert dml._frontmatter_non_cost_keys(FRONTMATTER_COST_BLOCK) == []

    # --- end-to-end : SK-1 VERT (commentaires + head plus riche + notes migrees) ---
    def test_sk1_commented_frontmatter_richer_head_is_green(self, tmp_path):
        body = "# SemanticKernel Intro\n\n" + ("Substantive prose. " * 15)
        base = _nb(_md(SK1_FRONTMATTER + body))
        head = _nb_with_cost(SK1_HEAD_COST, _md(body))  # frontmatter migre, notes aussi
        r = self._scan(tmp_path, base, head)
        assert r["stats"]["findings_count"] == 0, r["findings"]

    # --- end-to-end : Claudish ROUGE (notes non migrees -> perte signalee) ---
    def test_claudish_unmigrated_notes_signals(self, tmp_path):
        body = "# Claudish Intro\n\n" + ("Substantive prose. " * 15)
        base = _nb(_md(CLAUDISH_FRONTMATTER + body))
        # cost migre mais metadata.cost SANS notes -> notes perdues -> ROUGE.
        head = _nb_with_cost({"api_usd_est": 0.0, "cpu_min": 1}, _md(body))
        r = self._scan(tmp_path, base, head)
        kinds = {f["kind"] for f in r["findings"]}
        assert "FRONTMATTER_COST_DIVERGENCE" in kinds, r["findings"]
        div = [f for f in r["findings"] if f["kind"] == "FRONTMATTER_COST_DIVERGENCE"][0]
        assert "notes" in div["divergent_fields"]  # la cle perdue est nommee

    def test_claudish_no_metadata_cost_at_all_signals(self, tmp_path):
        # metadata.cost = null (rien migre, ni cost ni notes) -> ROUGE.
        body = "# Claudish Intro\n\n" + ("Substantive prose. " * 15)
        base = _nb(_md(CLAUDISH_FRONTMATTER + body))
        head = _nb(_md(body))  # aucun metadata.cost
        r = self._scan(tmp_path, base, head)
        assert any(f["kind"] == "FRONTMATTER_COST_DIVERGENCE" for f in r["findings"])


# ---------------------------------------------------------------------------
# Fenced-block remplacement (vocabulaire #11998 : ASCII -> Mermaid, EPIC
# #11962 / Prong-A #3801). Un bloc fenced remplace par un bloc fenced
# equivalent conserve les MOTS (labels) mais debarrasse le padding
# box-drawing : le volume BRUT chute mecaniquement sous le seuil alors que
# l'information est intacte. La normalisation ne retient des blocs fenced
# que leurs caracteres de mots (meme slot design que #8904/#8919).
# ---------------------------------------------------------------------------
ASCII_FLOWCHART = (
    "### Architecture du pipeline\n\n"
    "```\n"
    "    +------------------+\n"
    "    | Universe Filter  |     Coarse: Vol > $10M, Price > $10\n"
    "    | (Coarse + Fine)  | --> Fine: Market Cap > $5B\n"
    "    +--------+---------+     -> 30 stocks\n"
    "             |\n"
    "             v\n"
    "    +------------------+\n"
    "    |  Alpha Model     |     Momentum 60 jours\n"
    "    | (Momentum)       | --> Direction, Magnitude, Confidence\n"
    "    +--------+---------+     -> Insights\n"
    "             |\n"
    "             v\n"
    "    +------------------+\n"
    "    | Risk Management  |     Max DD 5%, Max Sector 25%\n"
    "    | (Composite)      | --> Ajuste les targets\n"
    "    +------------------+     -> Targets ajustes\n"
    "```\n"
)

MERMAID_FLOWCHART = (
    "### Architecture du pipeline\n\n"
    "```mermaid\n"
    'flowchart TD\n'
    '    UF["Universe Filter (Coarse + Fine)<br/>Coarse: Vol > $10M, Price > $10<br/>Fine: Market Cap > $5B -> 30 stocks"] --> AM["Alpha Model (Momentum)<br/>Momentum 60 jours -> Direction, Magnitude, Confidence"]\n'
    '    AM --> RM["Risk Management (Composite)<br/>Max DD 5%, Max Sector 25% -> Targets ajustes"]\n'
    "```\n"
)

# Forme reelle mesuree sur PR #11998 QC-Py-14 cell 80 (ratio brut 0.656 < 0.75).
class TestFencedBlockReplacement:
    def test_ascii_to_mermaid_no_signal(self):
        # La conversion EPIC #11962 : labels conserves, padding ASCII debarrasse.
        base = _nb(_md(ASCII_FLOWCHART))
        head = _nb(_md(MERMAID_FLOWCHART))
        findings = dml._compare_cells(dml.extract_md_cells(base), dml.extract_md_cells(head))
        assert findings == []

    def test_mermaid_to_ascii_no_signal(self):
        # Symetrie : la conversion inverse ne doit pas signaler non plus.
        base = _nb(_md(MERMAID_FLOWCHART))
        head = _nb(_md(ASCII_FLOWCHART))
        findings = dml._compare_cells(dml.extract_md_cells(base), dml.extract_md_cells(head))
        assert findings == []

    def test_fenced_labels_deleted_still_signals(self):
        # Controle positif : un bloc fenced dont les LABELS sont effaces
        # (padding seul reste) est une vraie troncature -> signal conserve.
        gutted = (
            "### Architecture du pipeline\n\n"
            "```\n"
            "+--------+\n"
            "|        | -->\n"
            "+--------+\n"
            "```\n"
        )
        base = _nb(_md(ASCII_FLOWCHART))
        head = _nb(_md(gutted))
        findings = dml._compare_cells(dml.extract_md_cells(base), dml.extract_md_cells(head))
        assert len(findings) == 1 and findings[0]["kind"] == "TRUNCATED_CELL"
        assert findings[0]["ratio"] < dml.DROP_THRESHOLD

    def test_prose_truncated_beside_intact_fence_still_signals(self):
        # Prose tronquee autour d'un bloc fenced intact : le signal reste
        # (la normalisation fenced ne desarme pas la detection de prose).
        before = (
            "## Objectif\n\n" + ("Contenu pedagogique substantiel autour du schema. " * 12)
            + "\n\n" + ASCII_FLOWCHART
        )
        after = "## Objectif\n\nCourt.\n\n" + ASCII_FLOWCHART
        base = _nb(_md(before))
        head = _nb(_md(after))
        findings = dml._compare_cells(dml.extract_md_cells(base), dml.extract_md_cells(head))
        assert any(f["kind"] == "TRUNCATED_CELL" for f in findings)

    def test_normalize_keeps_fence_words_drops_padding(self):
        # Unite : le contenu fenced normalise ne retient que les mots.
        n = dml._normalize("```\n+---+-->|\n| A | B |\n+---+\n```")
        # les caracteres box-drawing sont retires, les labels gardes
        assert "+" not in n and "-" not in n
        assert "A" in n and "B" in n


# ---------------------------------------------------------------------------
# 12. Mode traduction (#13548) : artefact _<lang> compare au sibling FR
# ---------------------------------------------------------------------------
EXERCISE_BODY_EN = (
    "## Exercise: Verifying that a grid is valid\n\n"
    "### Statement\n\n"
    "After solving a Sudoku puzzle with backtracking, it is essential to "
    "verify that the solution is actually valid. Implement a function "
    "that checks the following constraints:\n\n"
    "1. Each row contains the digits 1 to 9 without repetition.\n"
    "2. Each column contains the digits 1 to 9 without repetition.\n"
    "3. Each 3x3 block contains the digits 1 to 9 without repetition.\n\n"
    "**Graded hints**:\n\n"
    "- Hint 1: consider using sets to detect duplicates.\n"
    "- Hint 2: split the verification into three sub-functions.\n"
    "- Hint 3: the block constraint uses block coordinates of 3.\n"
)


class TestTranslationAwareMode:
    """Issue #13548 : un artefact X_<lang>.ipynb dont le sibling FR X.ipynb
    existe a la meme revision est compare AU SIBLING (pas a sa base git),
    au seuil TRANSLATION_DROP_THRESHOLD=0.5, motifs comptes bilingues."""

    def _write_pair(self, tmp_path, fr_nb, en_nb, name="nb"):
        fr = tmp_path / f"{name}.ipynb"
        en = tmp_path / f"{name}_en.ipynb"
        fr.write_text(json.dumps(fr_nb), encoding="utf-8")
        en.write_text(json.dumps(en_nb), encoding="utf-8")
        return en

    def _scan_en(self, tmp_path, fr_nb, en_nb, name="nb"):
        # head = working tree (head_ref=None) -> sibling lu depuis le disque.
        en = self._write_pair(tmp_path, fr_nb, en_nb, name)
        with mock.patch.object(dml, "ref_resolves", return_value=True), \
             mock.patch.object(dml, "path_exists_at_ref", return_value=True):
            return dml.scan_notebook(en, base_ref="MOCK_BASE", head_ref=None)

    def test_faithful_translation_no_finding(self, tmp_path):
        # Ratio EN/FR ~0.73 (mesure reelle #13542) : au-dessus du seuil 0.5
        # -> PAS de signal. C'est le critere d'acceptation (1) de #13548.
        fr = _nb(_md(EXERCISE_BODY, cell_id="c1"))
        en = _nb(_md(EXERCISE_BODY_EN, cell_id="c1"))
        r = self._scan_en(tmp_path, fr, en)
        assert r["mode"] == "translation"
        assert r["stats"]["findings_count"] == 0

    def test_truncated_title_only_flagged_at_half_threshold(self, tmp_path):
        # Traduction "au titre seul" (defaut reel #12850) : EN garde le titre
        # mais perd le corps (ratio ~0.05 << 0.5) -> signal. Critere (2) :
        # le controle positif reste detecte EN mode traduction.
        fr = _nb(_md(EXERCISE_BODY, cell_id="c1"))
        en = _nb(_md("## Exercise: Verifying that a grid is valid", cell_id="c1"))
        r = self._scan_en(tmp_path, fr, en)
        assert r["mode"] == "translation"
        assert any(f["kind"] == "TRUNCATED_CELL" for f in r["findings"])
        assert all(f.get("threshold") == dml.TRANSLATION_DROP_THRESHOLD
                   for f in r["findings"] if f["kind"] == "TRUNCATED_CELL")

    def test_translated_motif_not_lost(self, tmp_path):
        # "Objectif(s)" FR -> "Objectives" EN : l'alias bilingue fait compter
        # le motif des deux cotes -> PAS de LOST_MOTIF.
        fr = _nb(_md("## Objectif(s)\n\n" + ("Contenu pedagogique substantiel. " * 20), cell_id="c1"))
        en = _nb(_md("## Objectives\n\n" + ("Substantial pedagogical content. " * 20), cell_id="c1"))
        r = self._scan_en(tmp_path, fr, en)
        assert r["mode"] == "translation"
        assert not any(f["kind"] == "LOST_MOTIF" for f in r["findings"])

    def test_motif_genuinely_lost_still_signals(self, tmp_path):
        # Le motif disparait aussi en EN (aucun alias ne matche) -> LOST_MOTIF.
        fr = _nb(_md("## Objectif(s)\n\n" + ("Contenu pedagogique substantiel. " * 20), cell_id="c1"))
        en = _nb(_md("## Overview\n\n" + ("Substantial pedagogical content. " * 20), cell_id="c1"))
        r = self._scan_en(tmp_path, fr, en)
        assert any(f["kind"] == "LOST_MOTIF" and f.get("motif") == "Objectif(s)"
                   for f in r["findings"])

    def test_orphan_artifact_falls_back_to_mono_mode(self, tmp_path):
        # Artefact _en SANS sibling FR sur le disque -> retombee sur la
        # comparaison mono-langue standard (mode != translation).
        en = tmp_path / "nb_en.ipynb"
        en.write_text(json.dumps(_nb(_md(EXERCISE_BODY_EN, cell_id="c1"))), encoding="utf-8")
        with mock.patch.object(dml, "read_notebook_at_ref", return_value=_nb(_md(EXERCISE_BODY_EN, cell_id="c1"))), \
             mock.patch.object(dml, "ref_resolves", return_value=True), \
             mock.patch.object(dml, "path_exists_at_ref", return_value=True):
            r = dml.scan_notebook(en, base_ref="MOCK_BASE", head_ref=None)
        assert r.get("mode") != "translation"
        assert r["stats"]["findings_count"] == 0

    def test_new_artifact_truncated_caught_at_creation(self, tmp_path):
        # Cas #12850 : creation d'un _en tronque "au titre seul". Le fichier
        # est NOUVEAU (absent a la base) mais le mode traduction s'applique
        # AVANT l'exemption new_file -> detecte des la creation.
        fr = _nb(_md(EXERCISE_BODY, cell_id="c1"))
        en = _nb(_md("## Exercise: Verifying that a grid is valid", cell_id="c1"))
        pair = self._write_pair(tmp_path, fr, en)
        with mock.patch.object(dml, "ref_resolves", return_value=True), \
             mock.patch.object(dml, "path_exists_at_ref", return_value=False):
            r = dml.scan_notebook(pair, base_ref="MOCK_BASE", head_ref=None)
        assert r["mode"] == "translation"
        assert r.get("new_file") is not True
        assert any(f["kind"] == "TRUNCATED_CELL" for f in r["findings"])

    def test_split_cell_emits_structure_drift_not_truncations(self, tmp_path):
        # #13552 : une cellule markdown SCINDIEE en deux dans l'artefact
        # traduit doit sortir comme UN drift de structure, jamais comme une
        # volee de TRUNCATED_CELL (comparaison desalignee par construction).
        fr = _nb(_md(EXERCISE_BODY, cell_id="c1"))
        half = len(EXERCISE_BODY) // 2
        en = _nb(
            _md(EXERCISE_BODY[:half], cell_id="c1"),
            _md(EXERCISE_BODY[half:], cell_id="c1b"),
        )
        r = self._scan_en(tmp_path, fr, en)
        assert r["mode"] == "translation"
        assert r["stats"]["cell_count_stable"] is False
        kinds = [f["kind"] for f in r["findings"]]
        assert kinds.count("STRUCTURE_DRIFT") == 1
        assert "TRUNCATED_CELL" not in kinds

    def test_merged_cell_emits_structure_drift(self, tmp_path):
        # Cas dual : deux cellules FR fusionnees en une dans l'artefact.
        fr = _nb(
            _md(EXERCISE_BODY[:len(EXERCISE_BODY) // 2], cell_id="c1"),
            _md(EXERCISE_BODY[len(EXERCISE_BODY) // 2:], cell_id="c2"),
        )
        en = _nb(_md(EXERCISE_BODY_EN, cell_id="c1"))
        r = self._scan_en(tmp_path, fr, en)
        kinds = [f["kind"] for f in r["findings"]]
        assert kinds.count("STRUCTURE_DRIFT") == 1
        assert "TRUNCATED_CELL" not in kinds

    def test_structure_drift_is_blocking(self, tmp_path):
        # Le finding de structure est bloquant : main() --check renvoie 1.
        fr = _nb(_md(EXERCISE_BODY, cell_id="c1"))
        half = len(EXERCISE_BODY) // 2
        en = _nb(
            _md(EXERCISE_BODY[:half], cell_id="c1"),
            _md(EXERCISE_BODY[half:], cell_id="c1b"),
        )
        pair = self._write_pair(tmp_path, fr, en)
        with mock.patch.object(dml, "ref_resolves", return_value=True), \
             mock.patch.object(dml, "path_exists_at_ref", return_value=True):
            assert dml.main([str(pair), "--base", "MOCK", "--check"]) == 1


# ---------------------------------------------------------------------------
# 6b. Motifs ancres aux formes de section, jamais a la prose (#17473)
# ---------------------------------------------------------------------------
class TestAnchoredMotifs:
    def test_real_section_lost_while_prose_mentions_word_signals(self):
        # Faux negatif d'avant #17473 : la vraie section disparait pendant qu'une
        # phrase ajoutee ailleurs contient le mot. L'ancien compte restait a 1
        # des deux cotes et la perte passait inapercue.
        base = _nb(_md("## Prérequis\n\n- Python 3.10\n- numpy"), _md("Texte."))
        head = _nb(_md("Texte. L'installation sert de prérequis au reste."))
        findings = dml._compare_motifs(dml._collect_motifs(base), dml._collect_motifs(head))
        assert any(f["kind"] == "LOST_MOTIF" and f["motif"] == "Prerequis" for f in findings)

    def test_prose_cell_removed_is_not_a_lost_motif(self):
        # Faux positif mesure sur #17460 (SemanticKernel-10a-NotebookMaker-Batch-Python) :
        # la seule occurrence etait un nom commun dans une lecture retiree.
        base = _nb(_md("Titre."), _md("L'installation sert alors de prérequis aux réutilisations."))
        head = _nb(_md("Titre."))
        findings = dml._compare_motifs(dml._collect_motifs(base), dml._collect_motifs(head))
        assert all(f["kind"] != "LOST_MOTIF" for f in findings)

    def test_objective_word_in_prose_removed_is_not_a_lost_motif(self):
        # Seconde instance mesuree sur #17463 (Serre100/08) : « L'objectif imprime : ... ».
        base = _nb(_md("Titre."), _md("L'objectif imprimé : `ssc_iff_coprime` compile."))
        head = _nb(_md("Titre."))
        findings = dml._compare_motifs(dml._collect_motifs(base), dml._collect_motifs(head))
        assert all(f["kind"] != "LOST_MOTIF" for f in findings)

    @pytest.mark.parametrize(
        "src",
        [
            "## Objectifs pédagogiques\n\nComprendre la mesure.",
            "### 1. Prérequis",
            "**Navigation** : [Index](README.md)",
            "> **Prérequis :** Python 3.10",
            "> Prerequis conseilles : [ICT-0](ICT-0-Framing.md)",
            "Objectif : mesurer la derive.",
        ],
    )
    def test_structural_forms_are_counted(self, src):
        counts = dml._collect_motifs(_nb(_md(src)))
        assert sum(counts[k] for k in ("Navigation", "Objectif(s)", "Prerequis")) == 1


# ---------------------------------------------------------------------------
# 6c. Deplacement de frontiere (#22307)
# ---------------------------------------------------------------------------
# Forme mesuree sur #22187 (GenAI/Video/Video-01-1-Video-Operations-Basics-Python.ipynb) :
# la cellule d'interpretation et l'en-tete de section cohabitaient dans UNE
# cellule markdown ; la PR #17040 remonte l'interpretation dans la cellule de
# lecture voisine et ne laisse que l'en-tete. Compte de cellules inchange,
# contenu intact, mais l'appariement par index voit une cellule qui tombe de
# 887c a 184c.
READING_15 = (
    "### Lecture de l'exemple guide 1\n\n"
    "L'appel a `VideoFileClip` ouvre le fichier sans le decoder entierement : "
    "seules les metadonnees sont lues, ce qui rend l'operation quasi "
    "instantannee sur un fichier de quelques dizaines de megaoctets.\n\n"
    "Le decoupage `subclip(2, 4)` materialise une seconde entite video qui "
    "reference le meme fichier source : il n'y a pas de copie sur disque, et "
    "fermer le sous-clip ne ferme pas le lecteur parent.\n\n"
    "**Points cles**\n\n"
    "- l'ouverture est paresseuse (lazy) ;\n"
    "- le sous-clip partage le lecteur du parent ;\n"
    "- `.close()` libere le descripteur de fichier.\n"
)

INTERP_16 = (
    "### Interpretation : Manipulations moviepy\n\n"
    "| Operation | Effet observe |\n"
    "|---|---|\n"
    "| `subclip` | nouvelle entite, aucune copie disque |\n"
    "| `concatenate_videoclips` | recollage en memoire, ordre conserve |\n"
    "| `CompositeVideoClip` | superposition, logo en incrustation |\n"
    "| `write_videofile` | seul point d'ecriture reel |\n\n"
    "**Points cles**\n\n"
    "- la paresse (lazy) explique le cout quasi nul des trois premieres "
    "operations de montage ;\n"
    "- le fichier de police TTF doit exister pour le texte incruste ;\n"
    "- `.close()` est obligatoire, sinon le descripteur reste ouvert.\n"
)

SECTION_3 = "## Section 3 : Analyse des metadonnees avec ffmpeg-python"


class TestRelocatedCell:
    """Un bloc qui change de cellule n'est pas un bloc perdu (#22307)."""

    def test_block_moved_to_neighbour_is_relocated_not_lost(self):
        # Base : lecture seule / interpretation + en-tete de section.
        # Tete : lecture + interpretation fusionnees / en-tete de section seul.
        base = _nb(_md(READING_15, cell_id="read"),
                   _md(INTERP_16 + "\n\n" + SECTION_3, cell_id="interp"))
        head = _nb(_md(READING_15 + "\n\n" + INTERP_16, cell_id="read"),
                   _md(SECTION_3, cell_id="interp"))
        findings = dml._compare_cells(dml.extract_md_cells(base),
                                      dml.extract_md_cells(head))
        assert len(findings) == 1, findings
        f = findings[0]
        assert f["kind"] == "RELOCATED_CELL"
        assert f["cell_idx"] == 1               # la cellule qui parait tronquee
        assert f["relocated_to"] == [0]         # le texte est alle en cellule 0
        assert f["relocated_chars"] > 0
        assert f["relocated_chars"] <= f["removed_chars"]
        # Informatif : le verdict --check ne doit PAS mordre dessus.
        assert dml._is_blocking_finding(f) is False

    def test_real_truncation_absent_everywhere_still_blocks(self):
        # Controle negatif 1 (acceptance #22307) : le texte retire n'existe
        # nulle part dans la tete -> TRUNCATED_CELL bloquant.
        base = _nb(_md(READING_15, cell_id="read"),
                   _md(INTERP_16 + "\n\n" + SECTION_3, cell_id="interp"))
        head = _nb(_md(READING_15, cell_id="read"),
                   _md(SECTION_3, cell_id="interp"))
        findings = dml._compare_cells(dml.extract_md_cells(base),
                                      dml.extract_md_cells(head))
        assert len(findings) == 1, findings
        assert findings[0]["kind"] == "TRUNCATED_CELL"
        assert dml._is_blocking_finding(findings[0]) is True

    def test_text_still_present_in_own_cell_still_blocks(self):
        # Controle negatif 2 : le texte survit DANS sa propre cellule
        # (duplication interne). Se deplacer dans soi-meme n'est pas un
        # deplacement -- une copie perdue reste une perte.
        base = _nb(_md(READING_15, cell_id="read"),
                   _md(READING_15 + "\n\n" + READING_15, cell_id="dup"))
        head = _nb(_md(READING_15, cell_id="read"),
                   _md(READING_15, cell_id="dup"))
        findings = dml._compare_cells(dml.extract_md_cells(base),
                                      dml.extract_md_cells(head))
        assert findings, "une copie doublee qui disparait est une perte"
        assert all(f["kind"] == "TRUNCATED_CELL" for f in findings)

    def test_verbatim_copy_in_a_cell_that_did_not_grow_still_blocks(self):
        # Controle negatif 3 (le piege du blanc-seing) : deux cellules de meme
        # corps en base, l'une tronquee a la tete. Le texte existe bien
        # ailleurs -- mais la cellule voisine n'a pas grossi : elle le portait
        # deja. Sans le budget de croissance, cette perte serait absoute.
        long_body = "## Section\n\n" + ("Phrase substantielle. " * 30)
        base = _nb(_md(long_body, cell_id="alpha"),
                   _md(long_body, cell_id="bravo"))
        head = _nb(_md(long_body, cell_id="alpha"),
                   _md("> **Titre :**", cell_id="bravo"))
        findings = dml._compare_cells(dml.extract_md_cells(base),
                                      dml.extract_md_cells(head))
        assert len(findings) == 1, findings
        assert findings[0]["kind"] == "TRUNCATED_CELL"
        assert dml._is_blocking_finding(findings[0]) is True

    def test_short_segments_never_buy_the_excuse(self):
        # Une cellule qui perd un long paragraphe ET une foule de fragments
        # courts ne doit pas voir la perte absorbee par le paragraphe retrouve :
        # les fragments pesent au denominateur. Ici la cellule cible n'a
        # absorbe QUE le paragraphe long ; le reste n'existe nulle part.
        kept = "## Section A\n\n" + ("Paragraphe de section A. " * 12)
        moved = "## Bloc deplace\n\n" + ("Paragraphe deplace integralement. " * 8)
        vanished = "## Bloc disparu\n\n" + ("Contenu disparu sans trace. " * 20)
        base = _nb(_md(kept, cell_id="a"),
                   _md(moved + "\n\n" + vanished, cell_id="b"))
        head = _nb(_md(kept + "\n\n" + moved, cell_id="a"),
                   _md("## Rien", cell_id="b"))
        findings = dml._compare_cells(dml.extract_md_cells(base),
                                      dml.extract_md_cells(head))
        assert len(findings) == 1, findings
        assert findings[0]["kind"] == "TRUNCATED_CELL"

    def test_host_growth_measures_migrated_frontmatter_base(self):
        # Review NanoClaw #22308, reserve 1 : la cellule d'ACCUEIL portait un
        # frontmatter cost migre vers metadata (#8919) dans sa propre base. La
        # croissance doit se mesurer sur le texte SANS frontmatter -- sinon le
        # volume du frontmatter absorbe masque l'arrivee du texte deplace et
        # la garde comptable refuse le deplacement (TRUNCATED_CELL a tort).
        kept = "## Section A\n\n" + ("Paragraphe de section A. " * 12)
        moved = "## Bloc deplace\n\n" + ("Paragraphe deplace integralement. " * 4)
        base_md = dml.extract_md_cells(_nb(
            _md(FRONTMATTER_COST_BLOCK + kept, cell_id="host"),
            _md(moved, cell_id="src")))
        head_nb = _nb(_md(kept + "\n\n" + moved, cell_id="host"),
                      _md("## Section B", cell_id="src"))
        head_nb["metadata"]["cost"] = FAITHFUL_COST
        head_md = dml.extract_md_cells(head_nb)
        findings = dml._compare_cells(base_md, head_md, FAITHFUL_COST)
        assert len(findings) == 1, findings
        f = findings[0]
        assert f["kind"] == "RELOCATED_CELL", f
        assert f["relocated_to"] == [0]
        assert dml._is_blocking_finding(f) is False

    def test_no_head_cells_keeps_legacy_behaviour(self):
        # Sans la vue des cellules de tete, l'emission reste historique : les
        # appelants qui ne la fournissent pas ne changent pas de verdict.
        findings: list[dict] = []
        dml._emit_cell_finding(0, INTERP_16, 0, SECTION_3, None, findings)
        assert [f["kind"] for f in findings] == ["TRUNCATED_CELL"]

    def test_body_marker_does_not_downgrade_relocated(self):
        # La voie declarative (#13491) n'est pas retiree par #22307 : un marker
        # de body sur la meme cellule convertit toujours un TRUNCATED_CELL.
        # Mais il ne degrade PAS un RELOCATED_CELL -- le deplacement est une
        # mesure mecanique, plus informative que « reecriture assumee », et le
        # finding est deja hors du verdict. La conversion ne s'applique donc
        # qu'a la forme bloquante.
        relocated = {"kind": "RELOCATED_CELL", "cell_idx": 16}
        truncated = {"kind": "TRUNCATED_CELL", "cell_idx": 17}
        out = dml._apply_body_justifications([relocated, truncated], {16, 17}, set())
        assert out[0]["kind"] == "RELOCATED_CELL"
        assert out[1]["kind"] == "TRUNCATED_CELL_JUSTIFIED_BY_BODY"


# ---------------------------------------------------------------------------
# 12. Motif « Énoncé » : l'accent de tete ne doit pas lire comme une perte
#     (#31203)
# ---------------------------------------------------------------------------
class TestAccentedEnonceMotif:
    """`re.I` replie la casse, PAS la lettre accentuee : `E` ne matche pas `É`.

    Le motif `Enonc[eé]` ne reconnaissait donc pas « ### Énoncé » (E accentue en
    tete) : la base « ### Enonce » comptait 1 motif et la tete « ### Énoncé »
    comptait 0 -- une perte de motif FABRIQUEE, qui poussait la lane a
    desaccentuer sa prose pour faire taire le garde (regle
    `readme-french-first` : la prose francaise garde ses accents).
    """

    def test_accented_heading_in_head_is_not_a_lost_motif(self):
        # Sens 1 : base « Enonce », tete « Énoncé » -> aucun LOST_MOTIF.
        base = _nb(_md("### Enonce\n\nEnonce de l'exercice."))
        head = _nb(_md("### Énoncé\n\nÉnoncé de l'exercice."))
        findings = dml._compare_motifs(dml._collect_motifs(base),
                                       dml._collect_motifs(head))
        assert all(f["kind"] != "LOST_MOTIF" for f in findings), findings

    def test_accented_heading_in_base_is_not_a_lost_motif(self):
        # Sens 2 (symetrique) : base « Énoncé », tete « Enonce » -> rien non plus.
        base = _nb(_md("### Énoncé\n\nÉnoncé de l'exercice."))
        head = _nb(_md("### Enonce\n\nEnonce de l'exercice."))
        findings = dml._compare_motifs(dml._collect_motifs(base),
                                       dml._collect_motifs(head))
        assert all(f["kind"] != "LOST_MOTIF" for f in findings), findings

    def test_real_loss_of_the_motif_still_signals(self):
        # Contre-epreuve : elargir le motif ne doit pas masquer une VRAIE perte.
        # La base porte « ### Énoncé », la tete ne porte plus aucun titre de
        # section : le motif disparait, il doit etre signale.
        base = _nb(_md("### Énoncé\n\nÉnoncé de l'exercice."))
        head = _nb(_md("Un simple paragraphe sans titre de section."))
        findings = dml._compare_motifs(dml._collect_motifs(base),
                                       dml._collect_motifs(head))
        assert ("Enonce" in [f["motif"] for f in findings
                             if f["kind"] == "LOST_MOTIF"]), findings

    def test_other_structuring_motifs_have_no_accent_blind_spot(self):
        # Temoin de l'inventaire demande par #31203 : les AUTRES motifs
        # structurants sont insensibles a l'accent de tete. `Pr[eé]requis`
        # matchait deja « PRÉREQUIS » (re.I replie `é` sur `É`, et le `Pr`
        # initial se replie sur `PR`) : l'angle mort etait UNIQUE, sur le `E`
        # initial de « Énoncé ».
        assert dml._collect_motifs(_nb(_md("### PRÉREQUIS")))["Prerequis"] == 1
        assert dml._collect_motifs(_nb(_md("### Prérequis")))["Prerequis"] == 1
        assert dml._collect_motifs(_nb(_md("### Prerequis")))["Prerequis"] == 1
        assert dml._collect_motifs(_nb(_md("### Objectifs")))["Objectif(s)"] == 1
        assert dml._collect_motifs(_nb(_md("**Navigation** : x")))["Navigation"] == 1
        # Et la forme accentuee du motif corrige est bien comptee.
        assert dml._collect_motifs(_nb(_md("### Énoncé")))["Enonce"] == 1
