"""Tests unitaires de ``check_exercise_numbering.py`` (G7 de #31402).

L'organe repond a la question G7 de la grille d'audit pedagogique :

    « La numerotation des exercices est-elle continue (repart a 1, pas de
    trou) et un exemple guide precede-t-il l'exercice ? »

Ces tests pinnent les trois regles produites et leur echelle de severite :

* ``G7-a`` -- la numerotation des exercices est continue : un TROU au
  milieu de la suite (ERROR) et un numero DECLARE deux fois (ERROR) sont
  des faits ; une suite qui COMMENCE a N > 1 (ADVISORY) est legitime dans
  une serie qui continue la numerotation d'un carnet precedent ;
* ``G7-b`` (ADVISORY) -- un exemple guide precede le premier exercice ;
* ``G7-c`` (ADVISORY) -- le stub et son en-tete n'annoncent pas le meme
  exercice.

Chaque fixture est un carnet complet ecrit sur disque. L'organe lit les
ENONCES que le lecteur voit (un titre markdown, un commentaire de code qui
COMMENCE par le mot d'exercice) ; le compteur canonique
(``count_exercises``) reste le COMPTE, et n'account un exercice que si son
stub EST un stub -- une solution complete sous un titre « Exercice » n'est
PAS un exercice (cf. ``test_count_exercises_stub_gate.py``).

Run from repo root::

    python -m pytest scripts/tests/test_check_exercise_numbering.py -q
"""

from __future__ import annotations

import json
import sys
from pathlib import Path

_SCRIPTS = Path(__file__).resolve().parent.parent
if str(_SCRIPTS) not in sys.path:
    sys.path.insert(0, str(_SCRIPTS))

_NOTEBOOK_TOOLS_DIR = _SCRIPTS / "notebook_tools"
if str(_NOTEBOOK_TOOLS_DIR) not in sys.path:
    sys.path.insert(0, str(_NOTEBOOK_TOOLS_DIR))

from check_exercise_numbering import analyse_notebook  # noqa: E402


def _md(source: str) -> dict:
    return {"cell_type": "markdown", "source": [source], "metadata": {}}


def _stub(label: str) -> dict:
    """Une cellule de code qui est un STUB (donc un exercice pour le detecteur)."""
    return {
        "cell_type": "code",
        "source": [
            f"# Exercice {label}\n",
            "# TODO etudiant\n",
            "print(\"Exercice a completer\")\n",
        ],
        "metadata": {},
        "outputs": [],
        "execution_count": 1,
    }


def _write(tmp_path: Path, name: str, cells: list[dict]) -> Path:
    nb = {
        "cells": cells,
        "metadata": {"kernelspec": {"name": "python3", "display_name": "Python 3"}},
        "nbformat": 4,
        "nbformat_minor": 5,
    }
    path = tmp_path / name
    path.write_text(json.dumps(nb, ensure_ascii=False, indent=1), encoding="utf-8")
    return path


def _rules(report) -> list[str]:
    return [f.rule for f in report.findings]


def _errors(report) -> list[str]:
    return [f.rule for f in report.errors]


# --- G7-a : continuite de la numerotation -----------------------------------


def test_continuous_numbering_has_no_finding(tmp_path):
    cells = [
        _md("# Titre"),
        _md("### Exemple guide 1 : un exemple"),
        _md("## 1. Premier concept"),
        _md("### Exercice 1 : premier"),
        _stub("1"),
        _md("### Exercice 2 : second"),
        _stub("2"),
        _md("### Exercice 3 : troisieme"),
        _stub("3"),
    ]
    report = analyse_notebook(_write(tmp_path, "ok.ipynb", cells))
    assert report.exercises == 3
    assert report.findings == []


def test_numbering_gap_is_an_error(tmp_path):
    cells = [
        _md("# Titre"),
        _md("### Exemple guide 1 : un exemple"),
        _md("## 1. Premier concept"),
        _md("### Exercice 1 : premier"),
        _stub("1"),
        _md("### Exercice 3 : troisieme"),
        _stub("3"),
        _md("### Exercice 4 : quatrieme"),
        _stub("4"),
    ]
    report = analyse_notebook(_write(tmp_path, "gap.ipynb", cells))
    assert _errors(report) == ["G7-a"]
    assert "trou de numerotation" in report.errors[0].message
    assert "attendu 2" in report.errors[0].message


def test_numbering_not_starting_at_one_is_an_advisory(tmp_path):
    """Une suite qui commence a N > 1 est un ADVISORY : c'est legitime dans
    une serie qui poursuit la numerotation d'un carnet precedent. Le
    numero 1 n'est porte par AUCUN exemple guide ici : il est reellement
    absent."""
    cells = [
        _md("# Titre"),
        _md("## 1. Premier concept"),
        _md("### Exercice 2 : second"),
        _stub("2"),
    ]
    report = analyse_notebook(_write(tmp_path, "start.ipynb", cells))
    assert _errors(report) == []
    assert _rules(report) == ["G7-a"]
    assert "ne repart pas a 1" in report.findings[0].message


def test_guided_example_carrying_first_number_excuses_start(tmp_path):
    """Un « Exemple guide 1 » rend le numero 1 present mais consomme :
    une numerotation dont le premier exercice numerote est 2 n'est PAS
    un faux « numero(s) absent(s) : 1 » (mesure : Z3-01b, exemples
    guides 1, 2, 3 puis exercice 4)."""
    cells = [
        _md("# Titre"),
        _md("### Exemple guide 1 : un exemple"),
        _md("### Exemple guide 2 : un exemple"),
        _md("### Exemple guide 3 : un exemple"),
        _md("## 1. Premier concept"),
        _md("### Exercice 4 : quatrieme"),
        _stub("4"),
    ]
    report = analyse_notebook(_write(tmp_path, "guided_start.ipynb", cells))
    assert report.findings == []


def test_number_existing_later_is_not_absent(tmp_path):
    """Un numero qui apparait PLUS LOIIN dans le carnet n'est jamais
    « absent » : premier exercice numerote 4, exercice 1 en cellule
    suivante (mesure : CSP-07-Soft-CSharp, exercice 4 en cellule 34,
    exercice 1 en cellule 36)."""
    cells = [
        _md("# Titre"),
        _md("## 1. Premier concept"),
        _md("### Exercice 4 : quatrieme"),
        _stub("4"),
        _md("### Exercice 1 : premier"),
        _stub("1"),
    ]
    report = analyse_notebook(_write(tmp_path, "later.ipynb", cells))
    for finding in report.findings:
        assert "numero(s) absent(s) : 1" not in finding.message
        assert "1, 2, 3" not in finding.message


def test_guided_example_excuses_cross_group_gap(tmp_path):
    """Un « Exemple guide 2 » porte le numero 2 : le trou ENTRE concepts
    (exercice 1 puis exercice 3) n'est pas un faux « numero(s)
    absent(s) : 2 »."""
    cells = [
        _md("# Titre"),
        _md("### Exemple guide 1 : un exemple"),
        _md("## 1. Premier concept"),
        _md("### Exercice 1 : premier"),
        _stub("1"),
        _md("## 2. Second concept"),
        _md("### Exemple guide 2 : un exemple"),
        _md("### Exercice 3 : troisieme"),
        _stub("3"),
    ]
    report = analyse_notebook(_write(tmp_path, "cross_group.ipynb", cells))
    assert report.findings == []


def test_restart_at_one_in_another_concept_is_accepted(tmp_path):
    cells = [
        _md("# Titre"),
        _md("### Exemple guide 1 : un exemple"),
        _md("## 1. Premier concept"),
        _md("### Exercice 1 : premier"),
        _stub("1"),
        _md("## 2. Second concept"),
        _md("### Exemple guide 2 : un autre exemple"),
        _md("### Exercice 1 : premier du second concept"),
        _stub("1"),
    ]
    report = analyse_notebook(_write(tmp_path, "restart.ipynb", cells))
    assert report.findings == []


def test_lettered_variant_does_not_break_the_sequence(tmp_path):
    cells = [
        _md("# Titre"),
        _md("### Exemple guide 1 : un exemple"),
        _md("## 1. Premier concept"),
        _md("### Exercice 1 : premier"),
        _stub("1"),
        _md("### Exercice 2 : second"),
        _stub("2"),
        _md("### Exercice 2b : variante"),
        _stub("2b"),
        _md("### Exercice 3 : troisieme"),
        _stub("3"),
    ]
    report = analyse_notebook(_write(tmp_path, "variant.ipynb", cells))
    assert _errors(report) == []
    assert report.variants == ["2b"]


def test_summary_heading_does_not_open_a_concept(tmp_path):
    """Un titre « Resume » clot un groupe : les exercices qui suivent gardent
    le groupe precedent, donc le redemarrage a 1 reste un trou mesure."""
    cells = [
        _md("# Titre"),
        _md("### Exemple guide 1 : un exemple"),
        _md("## 1. Premier concept"),
        _md("### Exercice 1 : premier"),
        _stub("1"),
        _md("## 2. Resume"),
        _md("## 3. Exercices"),
        _md("### Exercice 3 : troisieme"),
        _stub("3"),
    ]
    report = analyse_notebook(_write(tmp_path, "resume.ipynb", cells))
    assert _errors(report) == ["G7-a"]


# --- G7-b / G7-c : l'exemple guide -------------------------------------------


def test_example_after_the_first_exercise_is_an_advisory(tmp_path):
    cells = [
        _md("# Titre"),
        _md("## 1. Premier concept"),
        _md("### Exercice 1 : premier"),
        _stub("1"),
        _md("### Exemple guide 1 : un exemple, plus tard"),
    ]
    report = analyse_notebook(_write(tmp_path, "late.ipynb", cells))
    assert _errors(report) == []
    assert _rules(report) == ["G7-b"]
    assert report.examples == 1


def test_notebook_without_any_example_is_not_a_finding(tmp_path):
    """L'absence totale d'exemple titre n'est PAS un finding par carnet :
    72 % du corpus pedagogique est dans ce cas (constat porte au niveau du
    corpus, pas par carnet)."""
    cells = [
        _md("# Titre"),
        _md("## 1. Premier concept"),
        _md("### Exercice 1 : premier"),
        _stub("1"),
    ]
    report = analyse_notebook(_write(tmp_path, "noexample.ipynb", cells))
    assert _errors(report) == []
    assert report.findings == []
    assert report.examples == 0


def test_unnumbered_exercise_before_the_first_numbered_one_is_not_an_error(tmp_path):
    """Un exercice sans numero (l'en-tete « Exercice : ») precede l'exercice
    numerote : la numerotation peut legitimement commencer a 2."""
    cells = [
        _md("# Titre"),
        _md("### Exemple guide 1 : un exemple"),
        _md("## 1. Premier concept"),
        _md("### Exercice : non numerote"),
        _stub("sans numero"),
        _md("### Exercice 2 : second"),
        _stub("2"),
    ]
    report = analyse_notebook(_write(tmp_path, "unnumbered.ipynb", cells))
    assert _errors(report) == []


def test_header_and_stub_of_the_same_exercise_are_one_exercise(tmp_path):
    """L'en-tete et son stub portent le meme numero : un seul exercice, donc
    pas de « trou » (1 suivi de 1)."""
    cells = [
        _md("# Titre"),
        _md("### Exemple guide 1 : un exemple"),
        _md("## 1. Premier concept"),
        _md("### Exercice 1 : premier"),
        _stub("1"),
        _md("### Exercice 2 : second"),
        _stub("2"),
    ]
    report = analyse_notebook(_write(tmp_path, "stub.ipynb", cells))
    assert report.exercises == 2
    assert _errors(report) == []


def test_digested_example_explains_the_missing_number(tmp_path):
    """La convention de labelling digere un exercice resolu en « Exemple guide »
    et conserve l'en-tete d'origine dans le code (« # Exercice 1 ») : la
    numerotation visible repart alors a 2, legitimement."""
    cells = [
        _md("# Titre"),
        _md("## 7. Exercices"),
        _md("### Exemple guide 1 — Missionnaires et cannibales"),
        {
            "cell_type": "code",
            "source": [
                "// Exercice 1 : Missionnaires et Cannibales\n",
                "// TODO etudiant\n",
                "print(\"Exercice a completer\")\n",
            ],
            "metadata": {},
            "outputs": [],
            "execution_count": 1,
        },
        _md("### Exercice 2 : Taille de l'espace d'etats"),
        _stub("2"),
    ]
    report = analyse_notebook(_write(tmp_path, "digested.ipynb", cells))
    assert _errors(report) == []


def test_duplicated_number_in_the_same_concept_is_an_error(tmp_path):
    cells = [
        _md("# Titre"),
        _md("### Exemple guide 1 : un exemple"),
        _md("## 1. Premier concept"),
        _md("### Exercice 1 : premier"),
        _stub("1"),
        _md("### Exercice 1 : bis, meme numero"),
        _stub("1 bis"),
    ]
    report = analyse_notebook(_write(tmp_path, "dup.ipynb", cells))
    assert _errors(report) == ["G7-a"]
    assert "duplique" in report.errors[0].message


def test_bold_example_title_counts_as_an_example(tmp_path):
    cells = [
        _md("# Titre"),
        _md("**Exemple guide 1 : un exemple**"),
        _md("## 1. Premier concept"),
        _md("### Exercice 1 : premier"),
        _stub("1"),
    ]
    report = analyse_notebook(_write(tmp_path, "bold.ipynb", cells))
    assert report.examples == 1
    assert report.findings == []


def test_solution_under_exercise_title_is_not_an_exercise(tmp_path):
    """Le detecteur canonique refuse de compter une solution complete comme
    un exercice : l'organe ne doit donc pas fabriquer de trou de numerotation
    sur un carnet dont les exercices sont des solutions (le cas « leak »)."""
    cells = [
        _md("# Titre"),
        _md("### Exemple guide 1 : un exemple"),
        _md("## 1. Premier concept"),
        _md("### Exercice 1 : premier"),
        {
            "cell_type": "code",
            "source": [
                "def solve():\n",
                "    x = 5\n",
                "    y = 10\n",
                "    z = x + y\n",
                "    return z * 2\n",
                "\n",
                "result = solve()\n",
                "assert result == 30\n",
                "print(result)\n",
            ],
            "metadata": {},
            "outputs": [],
            "execution_count": 1,
        },
    ]
    report = analyse_notebook(_write(tmp_path, "solution.ipynb", cells))
    assert report.exercises == 0
    assert report.findings == []


# --- G7-c : le stub et son en-tete -------------------------------------------


def test_stub_contradicting_its_header_is_an_advisory(tmp_path):
    """Un stub qui annonce un autre exercice que son en-tete est signale, mais
    en ADVISORY : le commentaire peut legitimer desiguer un autre exercice
    (mesure : GameTheory-03e, GameTheory-06)."""
    cells = [
        _md("# Titre"),
        _md("### Exemple guide 1 : un exemple"),
        _md("## 1. Premier concept"),
        _md("### Exercice 1 : premier"),
        _stub("1"),
        _md("### Exercice 2 : second"),
        _stub("2"),
        _md("### Exercice 3 : troisieme"),
        _stub("3"),
        _md("### Exercice 4 : le mur du pas"),
        {
            "cell_type": "code",
            "source": [
                "# Exercice 1 -- le mur du pas, dans l'autre sens\n",
                "# TODO etudiant\n",
                "print(\"Exercice a completer\")\n",
            ],
            "metadata": {},
            "outputs": [],
            "execution_count": 1,
        },
    ]
    report = analyse_notebook(_write(tmp_path, "contradiction.ipynb", cells))
    assert _errors(report) == []
    assert _rules(report) == ["G7-c"]
    assert "annonce l'exercice 1" in report.findings[0].message


def test_supplementary_stub_is_not_a_contradiction(tmp_path):
    """Un stub qui porte une mention de supplement est un ENCORE : il reste
    dans la suite, et c'est la continuite qui signale le numero repete."""
    cells = [
        _md("# Titre"),
        _md("### Exemple guide 1 : un exemple"),
        _md("## 1. Premier concept"),
        _md("### Exercice 1 : premier"),
        _stub("1"),
        {
            "cell_type": "code",
            "source": [
                "# Exercice 1 (supplementaire) : un encore\n",
                "# TODO etudiant\n",
                "print(\"Exercice a completer\")\n",
            ],
            "metadata": {},
            "outputs": [],
            "execution_count": 1,
        },
    ]
    report = analyse_notebook(_write(tmp_path, "supplement.ipynb", cells))
    assert "G7-c" not in _rules(report)


# --- la detection au niveau du LECTEUR --------------------------------------


def test_exercise_announced_by_a_comment_below_a_code_line_is_detected(tmp_path):
    """L'enonce peut venir apres une ligne de code (mesure : Dynamics-06,
    cellule 26, ou `using System;` precede l'en-tete de l'exercice)."""
    cells = [
        _md("# Titre"),
        _md("### Exemple guide 1 : un exemple"),
        _md("## 1. Premier concept"),
        {
            "cell_type": "code",
            "source": [
                "using System;\n",
                "// Exercice 1 : Etendre la strategie\n",
                "// TODO etudiant\n",
                "Console.WriteLine(\"Exercice a completer\");\n",
            ],
            "metadata": {},
            "outputs": [],
            "execution_count": 1,
        },
        _md("### Exercice 2 : second"),
        _stub("2"),
    ]
    report = analyse_notebook(_write(tmp_path, "aftercode.ipynb", cells))
    assert report.statements == 2
    assert _errors(report) == []


def test_consecutive_code_comment_exercises_are_detected(tmp_path):
    """Les exercices enchaines dans les commentaires de code sont des enonces
    comme les autres (mesure : RL-06-DQN, cellules 32, 33 et 34, que le
    detecteur canonique rate)."""
    cells = [
        _md("# Titre"),
        _md("### Exemple guide 1 : un exemple"),
        _md("## 1. Premier concept"),
        _stub("1"),
        _stub("2"),
        _stub("3"),
    ]
    report = analyse_notebook(_write(tmp_path, "consecutive.ipynb", cells))
    assert report.statements == 3
    assert _errors(report) == []


def test_comment_mentioning_an_exercise_in_passing_is_not_a_statement(tmp_path):
    """Un commentaire qui mentionne un exercice sans COMMENCER par le mot
    d'exercice est une reference, pas une declaration."""
    cells = [
        _md("# Titre"),
        _md("### Exemple guide 1 : un exemple"),
        _md("## 1. Premier concept"),
        _md("### Exercice 1 : premier"),
        {
            "cell_type": "code",
            "source": [
                "# cf. l'exercice 1 ci-dessus pour le detail\n",
                "# TODO etudiant\n",
                "print(\"Exercice a completer\")\n",
            ],
            "metadata": {},
            "outputs": [],
            "execution_count": 1,
        },
    ]
    report = analyse_notebook(_write(tmp_path, "passing.ipynb", cells))
    assert report.statements == 1
    assert report.findings == []


def test_decorated_code_comment_is_a_declaration(tmp_path):
    """Un commentaire de tete peut etre decoratif (« # --- Exercice 2 : ... »)
    : l'enonce reste declare. Les declarations en commentaire de code sont
    placees sous une section SANS numero (« ## 7. Exercices »), sinon le
    stub contredit l'en-tete (regle G7-c)."""
    cells = [
        _md("# Titre"),
        _md("### Exemple guide 1 : un exemple"),
        _md("## 1. Premier concept"),
        _md("## 2. Exercices"),
        {
            "cell_type": "code",
            "source": [
                "# --- Exercice 1 : le premier\n",
                "# TODO etudiant\n",
                "print(\"Exercice a completer\")\n",
            ],
            "metadata": {},
            "outputs": [],
            "execution_count": 1,
        },
        {
            "cell_type": "code",
            "source": [
                "# --- Exercice 2 : le second\n",
                "# TODO etudiant\n",
                "print(\"Exercice a completer\")\n",
            ],
            "metadata": {},
            "outputs": [],
            "execution_count": 1,
        },
    ]
    report = analyse_notebook(_write(tmp_path, "decorated.ipynb", cells))
    assert report.statements == 2
    assert _errors(report) == []


def test_exercise_title_mentioning_examples_is_not_an_example_title(tmp_path):
    """Un titre d'EXERCICE qui MENTIONNE des exemples reste un enonce : seul
    un titre qui COMMENCE par « Exemple » est un titre d'exemple (mesure :
    SL-01)."""
    cells = [
        _md("# Titre"),
        _md("### Exemple guide 1 : un exemple"),
        _md("## 1. Premier concept"),
        _md("### Exercice 1 : premier"),
        _stub("1"),
        _md("### Exercice 2 : comparer deux exemples de code"),
        _stub("2"),
        _md("### Exercice 3 : troisieme"),
        _stub("3"),
    ]
    report = analyse_notebook(_write(tmp_path, "mention.ipynb", cells))
    assert report.exercises == 3
    assert _errors(report) == []


def test_forward_pointer_title_does_not_declare_an_exercise(tmp_path):
    """Un titre qui RENVOIE a l'exercice enonce plus bas ne le declare pas
    (mesure : QC-Py-22, cellules 33 et 34)."""
    cells = [
        _md("# Titre"),
        _md("### Exemple guide 1 : un exemple"),
        _md("## 1. Premier concept"),
        _md("### Exercice 1 : premier"),
        _stub("1"),
        _md("### Exercice 2 (place plus bas dans cette Partie 4)"),
        _md("### Exercice 2 : Architecture LSTM"),
        _stub("2"),
    ]
    report = analyse_notebook(_write(tmp_path, "pointer.ipynb", cells))
    assert _errors(report) == []


def test_resolved_exercise_in_example_body_excuses_number(tmp_path):
    """Un exemple guide SANS numero dans le titre porte celui de l'exercice
    resolu dans le CORPS de la cellule (« Exercice N resolu ... repris ici
    comme exemple guide ») : le numero est present, mais consomme
    (mesure : Search-01-StateSpace, cellules 37, 42, 45)."""
    cells = [
        _md("# Titre"),
        _md(
            "### Exemple guide — Missionnaires et cannibales\n\n"
            "*Exercice 1 resolu dans la PR #22688 et repris ici comme "
            "exemple guide.*"
        ),
        _md(
            "### Exemple guide — Taquins\n\n"
            "*Exercice 2, resolu dans la PR #22645 ; repris ici comme "
            "exemple guide.*"
        ),
        _md("## 1. Premier concept"),
        _md("### Exercice 3 : troisieme"),
        _stub("3"),
        _md("### Exercice 4 : quatrieme"),
        _stub("4"),
    ]
    report = analyse_notebook(_write(tmp_path, "resolved-body.ipynb", cells))
    assert report.findings == []


def test_example_title_carrying_exercice_number_excuses_number(tmp_path):
    """Un titre « Exemple guide — Exercice N » porte le numero N de
    l'ancien exercice digere : il excuse le trou (mesure : PyMC-04,
    exemples guides 2 et 3 sous cette forme)."""
    cells = [
        _md("# Titre"),
        _md("## 1. Premier concept"),
        _md("### Exemple guide — Exercice 1 : ancien exercice digere"),
        _md("### Exemple guide — Exercice 2 : ancien exercice digere"),
        _md("### Exercice 3 : troisieme"),
        _stub("3"),
        _md("### Exercice 4 : quatrieme"),
        _stub("4"),
    ]
    report = analyse_notebook(_write(tmp_path, "example-exercice.ipynb", cells))
    assert report.findings == []


def test_letter_suffixed_number_counts_as_base_number(tmp_path):
    """« Exercice 1b » compte comme le numero 1 pour la continuite : la
    variante a suffixe lettre est la suite du numero de base, pas une
    serie a part (mesure : App-05-Timetabling-Python)."""
    cells = [
        _md("# Titre"),
        _md("### Exemple guide : un exemple"),
        _md("## 1. Premier concept"),
        _md("### Exercice 1b : variante du premier"),
        _stub("1b"),
        _md("### Exercice 2 : second"),
        _stub("2"),
        _md("### Exercice 3 : troisieme"),
        _stub("3"),
    ]
    report = analyse_notebook(_write(tmp_path, "letter-suffix.ipynb", cells))
    assert report.findings == []


def test_stub_under_a_multi_exercise_header_is_not_a_contradiction(tmp_path):
    """Une cellule d'en-tete peut regrouper PLUSIEURS enonces (mesure :
    MGS-07b, ou la section « Exercices » enonce les trois exercices) : le
    stub qui suit appartient a l'un d'eux et ne contredit pas l'en-tete."""
    cells = [
        _md("# Titre"),
        _md("### Exemple guide 1 : un exemple"),
        _md("## 1. Premier concept"),
        _md("## 2. Exercices\n\n### Exercice 1 : premier\n\n### Exercice 2 : second\n"),
        _stub("1"),
        _stub("2"),
    ]
    report = analyse_notebook(_write(tmp_path, "grouped.ipynb", cells))
    assert _errors(report) == []
    assert "G7-c" not in _rules(report)


def test_two_code_cells_with_the_same_number_are_one_exercise(tmp_path):
    """Deux cellules de CODE de meme numero sont un seul exercice : une cellule
    de code n'est pas une declaration, c'est une implementation -- le stub et
    la « demonstration attendue » qui suit portent le meme numero (mesure :
    Argumentation-02b, cellules 16 et 17)."""
    cells = [
        _md("# Titre"),
        _md("### Exemple guide 1 : un exemple"),
        _md("## 1. Premier concept"),
        _md("### Exercice 1 : premier"),
        _stub("1"),
        _md("## 7.1. Exercice — compter les cartes par profondeur"),
        {
            "cell_type": "code",
            "source": [
                "// Exercice 2 : CompterCartesParProfondeur (a implementer)\n",
                "// TODO etudiant\n",
                "print(\"Exercice a completer\")\n",
            ],
            "metadata": {},
            "outputs": [],
            "execution_count": 1,
        },
        {
            "cell_type": "code",
            "source": [
                "// Exercice 2 : Demonstration attendue (a decommenter apres votre implementation)\n",
                "print(\"Exercice a completer\")\n",
            ],
            "metadata": {},
            "outputs": [],
            "execution_count": 1,
        },
    ]
    report = analyse_notebook(_write(tmp_path, "twocode.ipynb", cells))
    assert _errors(report) == []
    assert report.findings == []
