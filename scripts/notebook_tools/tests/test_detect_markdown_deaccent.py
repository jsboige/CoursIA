"""Acceptance tests for scripts/notebook_tools/detect_markdown_deaccent.py

The #14064 hardening is validated by FALSE NEGATIVES, never by hits (the
issue's explicit rule: "le durcissement se valide par ses faux négatifs ...
jamais par ses hits"). So the suite pins the forms the instrument MUST catch
and the homographs it MUST NOT auto-flag, plus the FR/EN prose gate.

#16638 adds the two false-negative guards of the 30/12 visit: a hesitant form
(participle spelled like a present or a noun) stays `auto` only under an
auxiliary, and a mandated form is still caught inside link targets, bare
URLs and HTML tags, which are masked before counting on both sides.
Link labels and the `alt`/`title` text of a tag stay prose.

Pure functions with tmp_path fixtures -- no I/O on the real repo.
"""

import json
import sys
from pathlib import Path

import pytest

_tools_dir = str(Path(__file__).resolve().parent.parent)
if _tools_dir not in sys.path:
    sys.path.insert(0, _tools_dir)

import detect_markdown_deaccent as dmd
from detect_markdown_deaccent import (
    EN_COGNAT_EXCLUSIONS,
    FR_STOPWORDS,
    EN_STOPWORDS,
    HOMOGRAPH_EXCLUSIONS,
    find_candidates,
)


def _write_nb(path: Path, cells: list[dict]) -> Path:
    """Write a minimal nbformat-4 notebook with the given cells to path."""
    path.parent.mkdir(parents=True, exist_ok=True)
    nb = {
        "cells": cells,
        "metadata": {},
        "nbformat": 4,
        "nbformat_minor": 5,
    }
    path.write_text(json.dumps(nb, ensure_ascii=False), encoding="utf-8")
    return path


def _md(source: str) -> dict:
    return {"cell_type": "markdown", "metadata": {}, "source": [source]}


def _notebook(cells: list[dict]) -> dict:
    return {"cells": cells, "metadata": {}, "nbformat": 4, "nbformat_minor": 5}


# --- False negatives: the forms the instrument MUST catch (issue §acceptance) --

ACCEPTANCE_FORMS = ["theoreme", "etat", "donnees", "equilibre", "entrainement"]


def test_acceptance_forms_not_excluded():
    """The 5 mandated forms must never be silently excluded by a list."""
    for form in ACCEPTANCE_FORMS:
        assert form not in HOMOGRAPH_EXCLUSIONS, (
            f"{form} should be auto-flagged, but it is in HOMOGRAPH_EXCLUSIONS"
        )
        assert form not in EN_COGNAT_EXCLUSIONS, (
            f"{form} should be auto-flagged, but it is in EN_COGNAT_EXCLUSIONS"
        )


def test_false_negatives_caught():
    """A French notebook with the 5 forms (accented twin present) → auto-flagged."""
    accented = "Le théorème de Sen, l'état stable, les données, un équilibre et l'entraînement."
    unaccented = "Le theoreme est faux; l'etat change; les donnees manquent; un equilibre existe; l'entrainement dure."
    nb = _notebook([_md(accented), _md(unaccented)])
    result = find_candidates(nb)
    assert result["language"] == "fr", "this notebook must classify as French prose"
    for form in ACCEPTANCE_FORMS:
        assert form in result["auto"], (
            f"false negative: {form} must be auto-flagged, got auto={sorted(result['auto'])}"
        )


def test_homographs_never_auto_flagged():
    """des/sur/mesure/mesures are legitimately-different words → homograph bucket,
    never auto-flagged, even when the accented twin (dès/sûr/mesuré/mesurés) appears."""
    accented = "Dès le départ il est sûr, un résultat mesuré; des mesures précises."
    unaccented = "le des partitif, sur la table, une mesure exacte, ces mesures."
    nb = _notebook([_md(accented), _md(unaccented)])
    result = find_candidates(nb)
    assert result["language"] == "fr"
    for form in ("des", "sur", "mesure", "mesures"):
        assert form not in result["auto"], (
            f"homograph {form} must NOT be auto-flagged"
        )
    # They ARE reported, but only as homographs (transparency, not defects).
    assert "mesure" in result["homograph"] or "mesures" in result["homograph"]


def test_english_notebook_gate_skips():
    """English-dominant prose → language=en, desaccented word with accented twin
    present is NOT flagged (the FR/EN gate prevents false positives on EN prose)."""
    en_prose = "The state is stable and the theorem is true. The etat here."
    accented_twin = "état"
    nb = _notebook([_md(en_prose), _md(accented_twin)])
    result = find_candidates(nb)
    assert result["language"] == "en", (
        f"expected en, got {result['language']}"
    )
    assert "etat" not in result["auto"], (
        "an English-dominant notebook must not flag a desaccented word"
    )
    assert result["auto"] == {}


def test_inline_code_not_flagged():
    """A desaccented word inside an inline-code span is not prose → ignored."""
    accented = "le théorème de Sen"
    code = "use `theoreme` as an identifier here"
    nb = _notebook([_md(accented), _md(code)])
    result = find_candidates(nb)
    assert "theoreme" not in result["auto"]


def test_english_cognat_excluded():
    """An English technical cognat (e.g. detection) with an accented French twin
    (détection) is NOT auto-flagged -- it is a legitimately unaccented EN term."""
    accented = "la détection d'anomalies est l'objectif"
    unaccented = "l'etape de detection est cruciale"
    nb = _notebook([_md(accented), _md(unaccented)])
    result = find_candidates(nb)
    assert "detection" not in result["auto"]


# --- Language gate: the stopword sets are non-empty and disjoint enough to be
# --- a real signal (guards against a later accidental emptying of the lists). --


def test_language_stopwords_nonempty():
    assert len(FR_STOPWORDS) > 20
    assert len(EN_STOPWORDS) > 20


# --- #17623 route 1: lexicon fallback (the entirely-desaccented notebook) ---

def test_fully_desaccented_french_notebook_signaled_via_lexicon():
    """The structural false negative of #17623: French prose with NO accented
    twin anywhere (the worst offender reported 0 before the fallback) is now
    signaled through the conservative cure dictionary (bucket `lexicon`)."""
    prose = ("Le probleme est que l'entrainement remplacee de donnees utilise "
             "un meme modele pour chaque serie.")
    nb = _notebook([_md(prose)])
    result = find_candidates(nb)
    assert result["language"] == "fr", "this notebook must classify as French prose"
    for form in ("probleme", "entrainement", "donnees", "meme", "modele", "remplacee"):
        assert form in result["lexicon"], (
            f"false negative: {form} must be lexicon-flagged, "
            f"got lexicon={sorted(result['lexicon'])}"
        )
    assert result["auto"] == {}


def test_lexicon_words_with_internal_twin_stay_auto():
    """A word whose accented twin exists stays in `auto` (positive control
    unchanged); the lexicon bucket never duplicates it."""
    accented = "le problème de l'entraînement"
    unaccented = "le probleme et l'entrainement"
    nb = _notebook([_md(accented), _md(unaccented)])
    result = find_candidates(nb)
    assert "probleme" in result["auto"]
    assert "entrainement" in result["auto"]
    assert result["lexicon"] == {}


def test_homographs_not_signaled_by_lexicon():
    """Acceptance #17623: `des`/`sur`/`mesure`/`cote` are not in the dictionary
    (stripped forms that ARE valid French words); `tache` IS in the dictionary
    but the local HOMOGRAPH_EXCLUSIONS must take precedence -- none of the five
    may be lexicon-signaled, twin or no twin."""
    prose = "le des partitif, sur la table, une mesure exacte, le cote et la tache"
    nb = _notebook([_md(prose)])
    result = find_candidates(nb)
    for form in ("des", "sur", "mesure", "cote", "tache"):
        assert form not in result["lexicon"], (
            f"homograph {form} must NOT be lexicon-signaled"
        )
        assert form not in result["auto"]


def test_english_notebook_gate_skips_lexicon():
    """English-dominant prose → language=en → no lexicon signal either: the
    FR/EN gate protects the fallback exactly as it protects the twin control."""
    en_prose = ("The probleme with this entrainement is that the donnees are "
                "noisy across the board.")
    nb = _notebook([_md(en_prose)])
    result = find_candidates(nb)
    assert result["language"] == "en"
    assert result["lexicon"] == {}
    assert result["auto"] == {}


def test_french_stopword_shared_word_not_in_both_notably():
    """A word used as an FR stopword should not be double-qualifying as EN. This is
    a soft guard: `sur` is an FR preposition and happens to be `sur` as a verb; the
    gate only needs *relative* dominance, but a single word dominating both sets
    would mute the signal."""
    overlap = FR_STOPWORDS & EN_STOPWORDS
    # `on`, `sur`, `des` are legitimate in both; allow a tiny overlap but not a
    # large one that would let a single word decide both directions.
    assert len(overlap) < 5, f"FR/EN stopword overlap too large: {sorted(overlap)}"


# --- #16638: hesitant participle/present forms -----------------------------------
#
# `montre`, `donne`, `borne`... are a legitimate present tense or a noun; only
# their accented twin is a participle. The twin control used to auto-flag every
# occurrence (13 forms, 13 146 `auto` occurrences on `main` at `7e774310047f0`).
# The fault can exist only under an auxiliary, so the rule is CONDITIONAL, never
# a blanket exclusion: a blanket one would hide « il a montre », « est calcule ».

GOVERNED_CASES = [
    ("Gauss a montre que les classes forment un groupe.", "montre",
     "Cela a déjà été montré sur un exemple."),
    ("L'ordre topologique est calcule une fois.", "calcule",
     "Le même ordre a été calculé à la main."),
    ("Le bras B n'a pas montre de gain.", "montre", "Le gain a été montré."),
    ("Le mel a ete calcule par fenetrage.", "calcule", "Le maximum est calculé."),
    ("Qu'a-t-il donne comme domaine ?", "donne", "Le domaine a été donné."),
    ("Que s'est-il passe au premier tour ?", "passe", "Rien ne s'est passé."),
    ("Le modèle est déjà charge dans le conteneur.", "charge",
     "Le modèle a été chargé une fois."),
    ("Le score est donc calcule modulo deux.", "calcule",
     "Le score a été calculé."),
    ("Ce notebook a explore le paradigme.", "explore",
     "Le paradigme a été exploré."),
    ("Le problème peut maintenant etre passe a un autre plan.", "passe",
     "Le problème a été passé à un autre plan."),
    ("La stratégie est optimale etant donne les croyances.", "donne",
     "Le domaine a été donné."),
]

NOT_GOVERNED_CASES = [
    ("Le notebook montre la méthode.", "montre", "Cela a été montré."),
    ("La table affiche la vérité terrain.", "affiche", "Le résultat a été affiché."),
    ("C'est la borne de l'algorithme.", "borne", "L'algorithme est borné."),
    ("C'est ce qui borne l'algorithme.", "borne", "L'algorithme est borné."),
    ("Une écoute à 85 % porte l'espérance à 110.", "porte",
     "Le défaut a été porté à la cellule suivante."),
    ("Le quantile à 5 % passe de 0,38 à −0,67.", "passe", "Rien ne s'est passé."),
    ("À charge nulle, le service répond.", "charge", "Le modèle a été chargé."),
    ("La cellule 5a compte les mots.", "compte", "Chaque mot a été compté."),
    ("Le cas (a) porte sur la variante.", "porte",
     "Le défaut a été porté à la cellule suivante."),
    ("A donne à A et AB.", "donne", "Le domaine a été donné."),
    ("CMA-ES ajoute un pas au rang.", "ajoute", "Un pas a été ajouté."),
    ("Le jeu a 3 joueurs montre le défaut.", "montre", "Le défaut a été montré."),
]


def test_hesitant_forms_stay_out_of_the_exclusion_lists():
    """The rule is conditional: the forms never enter a blanket exclusion, and
    the five mandated forms are not hesitant."""
    assert dmd.PARTICIPLE_HESITANT, "the hesitant set must not be emptied"
    assert not (dmd.PARTICIPLE_HESITANT & HOMOGRAPH_EXCLUSIONS), (
        "a hesitant form must stay a candidate under an auxiliary"
    )
    assert not (dmd.PARTICIPLE_HESITANT & EN_COGNAT_EXCLUSIONS)
    for form in ACCEPTANCE_FORMS:
        assert form not in dmd.PARTICIPLE_HESITANT


@pytest.mark.parametrize("sentence,form,twin", GOVERNED_CASES)
def test_hesitant_form_under_auxiliary_is_auto_flagged(sentence, form, twin):
    """FALSE NEGATIVE guard: « il a montre », « est calcule » are real missing
    accents and must stay auto-flagged, twin or no twin."""
    nb = _notebook([_md(twin), _md(sentence)])
    result = find_candidates(nb)
    assert result["language"] == "fr", f"fixture must be French: {sentence}"
    assert result["auto"].get(form) == 1, (
        f"false negative: « {sentence} » must auto-flag `{form}`, "
        f"got auto={result['auto']}"
    )
    assert form not in result["homograph"]


@pytest.mark.parametrize("sentence,form,twin", NOT_GOVERNED_CASES)
def test_hesitant_form_present_or_noun_is_homograph(sentence, form, twin):
    """The legitimate present and the noun are not faults: `homograph`, never
    `auto`, even with the accented twin in the same notebook."""
    nb = _notebook([_md(twin), _md(sentence)])
    result = find_candidates(nb)
    assert result["language"] == "fr", f"fixture must be French: {sentence}"
    assert form not in result["auto"], (
        f"false positive: « {sentence} » must not auto-flag `{form}`"
    )
    assert result["homograph"].get(form) == 1, (
        f"`{form}` must be reported as a homograph, got {result['homograph']}"
    )


def test_hesitant_rule_reaches_the_lexicon_branch(monkeypatch):
    """Should the cure dictionary ever admit a hesitant form, the lexicon
    fallback obeys the same rule: silent for a present, signaled under an
    auxiliary (no accented twin anywhere)."""
    monkeypatch.setattr(dmd, "LEXICON_DEACCENTED",
                        dmd.LEXICON_DEACCENTED | {"montre"})
    present = find_candidates(_notebook([_md("Le notebook montre la méthode.")]))
    assert "montre" not in present["lexicon"]
    assert present["auto"] == {}
    participle = find_candidates(
        _notebook([_md("Gauss a montre que les classes forment un groupe.")]))
    assert participle["lexicon"].get("montre") == 1


def test_cli_exit_code_follows_the_hesitant_rule(tmp_path, capsys):
    """The advisory wiring reads the CLI rc: a notebook whose only unaccented
    forms are hesitant presents is clean (0); one governed form makes it 2."""
    twin = "Cela a été montré, calculé et donné."
    clean = _write_nb(tmp_path / "clean.ipynb",
                      [_md(twin), _md("Le notebook montre et calcule la valeur "
                                      "qu'il donne ensuite.")])
    assert dmd.main([str(clean), "--json", "--fail-on-findings"]) == 0
    fault = _write_nb(tmp_path / "fault.ipynb",
                      [_md(twin), _md("Gauss a montre que les classes forment "
                                      "un groupe.")])
    capsys.readouterr()
    assert dmd.main([str(fault), "--json", "--fail-on-findings"]) == 2


# --- #16638: non-prose spans ------------------------------------------------------

def test_link_target_is_counted_neither_as_fault_nor_as_twin():
    """A link target is not prose, on both sides: its unaccented form is no
    fault, its accented form is no positive control."""
    nb = _notebook([
        _md("Voir [les détails techniques](#details-techniques)."),
        _md("Voir [le document](Probas-01-Théorème-Central-Limite.ipynb) et "
            "le theoreme qui suit."),
    ])
    result = find_candidates(nb)
    assert result["language"] == "fr"
    assert "details" not in result["auto"]
    # The accented twin lived only in a link target: `theoreme` falls back to
    # the lexicon bucket -- still a finding, never a silence.
    assert "theoreme" not in result["auto"]
    assert result["lexicon"].get("theoreme") == 1


def test_link_label_stays_prose():
    """Only the target is masked: the label of a link is prose."""
    nb = _notebook([
        _md("le théorème central"),
        _md("Voir [le theoreme central](probas.md) pour la suite."),
    ])
    result = find_candidates(nb)
    assert result["auto"].get("theoreme") == 1


def test_bare_url_is_not_prose():
    nb = _notebook([
        _md("Voir https://example.org/details-techniques : peu de détails ici."),
        _md("Voir https://example.org/theoreme-de-bayes et le théorème."),
        _md("le theoreme est faux"),
    ])
    result = find_candidates(nb)
    assert "details" not in result["auto"]
    assert result["auto"].get("theoreme") == 1  # la seule occurrence en prose


def test_html_tag_name_is_masked_its_alt_text_is_not():
    """A tag name and its technical attributes are not prose; `alt` (and
    `title`) is -- the cure's own doctrine keeps `alt` out of its mask."""
    nb = _notebook([
        _md("<details><summary>Solution</summary>Peu de détails ici."
            "</details>"),
        _md('<img src="details-techniques.png" alt="details de la figure" '
            'width="300">'),
        _md('<span title="theoreme a relire">note</span> et le théorème.'),
        _md('<img src="theoreme-central.png" alt="une figure">'),
    ])
    result = find_candidates(nb)
    assert result["language"] == "fr"
    assert result["auto"].get("details") == 1, (
        "the `alt` text is prose and the `src` value is not: exactly one "
        f"`details` must be flagged, got auto={result['auto']}"
    )
    assert result["auto"].get("theoreme") == 1, (
        "the `title` text is prose and the `src` value is not: exactly one "
        f"`theoreme` must be flagged, got auto={result['auto']}"
    )
    assert result["lexicon"] == {}


def test_angle_bracket_that_opens_no_tag_masks_nothing():
    """A `<` in prose never swallows what follows: the candidates of the rest
    of the line are still counted (two QC notebooks lost a whole paragraph to
    an open pattern, measure of 30/12/2026)."""
    nb = _notebook([
        _md("la tête, la théorie, le théorème, montré"),
        _md("Si SMA200 <SMA50) : Sharpe **1.233** en tete du classement, la "
            "theorie tient et le theoreme est montre par Gauss."),
        _md("La liste est du type <int> et la theorie tient encore."),
    ])
    result = find_candidates(nb)
    assert result["language"] == "fr"
    assert result["auto"] == {"tete": 1, "theorie": 2, "theoreme": 1, "montre": 1}
