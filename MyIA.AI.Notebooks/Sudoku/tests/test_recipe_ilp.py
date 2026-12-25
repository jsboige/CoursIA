"""Scellement de la confrontation ILP (#30417, point 1 restant).

Meme discipline que les tests voisins : les proprietes de l'outil sont
verifiees **avant** toute mesure, et la mesure publiee est rejouee quand le
moteur est present, **sautee** quand il est absent -- jamais remplacee par
une valeur supposee.

Ce que ces tests prouvent, dans l'ordre :

1. la lecture de la sortie d'Aleph isole les **regles** et ne compte pas les
   exemples couverts comme des regles, et lit le compteur de clauses
   construites ;
2. la transcription d'une clause induite redonne la **cle canonique** de la
   regle publiee pour les trois regles que le moteur retrouve a l'identique,
   et un **ecart nomme** (la borne) pour celle dont la cle differe par la
   borne haute, qui est equivalente sous ``IN`` ;
3. un litteral hors du vocabulaire du noyau est **refuse avec un motif**,
   jamais approche en silence ;
4. la connaissance de fond est bien la semantique du noyau : le nombre de
   faits ``card_1_1`` egale le nombre de cases a un seul candidat, compte par
   le noyau ;
5. les exemples positifs sont exactement les liaisons ou la regle publiee
   declenche, les negatifs le reste du domaine ;
6. le programme Aleph est deterministe et declare ses modes, ses
   determinations, sa connaissance de fond et ses exemples ;
7. la regle ``naked_pair`` est **hors perimetre** et le module le dit ;
8. sans moteur, la confrontation reste ``not_run`` ; avec le moteur, elle
   rejoue la mesure publiee (clause, compteur, verdict de sonde) ;
9. la mesure publiee n'est ecrite qu'une seule fois : le tableau du module
   se corrobore avec ses sorties d'Aleph et ses rangs mesures, et le rapport
   du pilote rend exactement ce tableau ;
10. la ligne de commande rend la mesure publiee et dit l'etat du rejeu ;
11. le module n'importe aucun client reseau (controle AST) : il appelle un
   executeur local, il ne joint personne.

Le corpus de test est un sous-ensemble borne (huit premieres grilles, celles
de la mesure publiee) ; les autres tailles de corpus appartiennent au
rapport de la tranche.
"""
from __future__ import annotations

import ast
import dataclasses
import json
import sys
from pathlib import Path

import pytest

SUDOKU = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(SUDOKU))
sys.path.insert(0, str(SUDOKU / "scripts"))

import recipe_compare as rc                                      # noqa: E402
import recipe_ilp as ri                                          # noqa: E402
import recipe_kernel as rk                                       # noqa: E402
import recipe_search as rs                                       # noqa: E402

MODULE_PATH = SUDOKU / "scripts" / "recipe_ilp.py"
PUZZLES_DIR = SUDOKU / "Puzzles"

#: Extraits fideles de la sortie reelle d'Aleph 5 (SWI-Prolog 9.2.9) pour
#: les quatre taches de la confrontation, sur huit grilles du corpus. La
#: trace de recherche est elidee ; la section ``[theory]``, les compteurs
#: d'exemples et le total de clauses construites sont verbatim.
ALEPH_OUTPUTS: dict[str, str] = {
    "naked_single": """
[theory]

[Rule 1] [Pos cover = 8 Neg cover = 0]
naked_single(A,B) :-
   card_1_1(A,B).
[positive examples covered]
naked_single(1,63).
naked_single(2,20).
naked_single(3,47).
naked_single(4,17).
naked_single(4,34).
naked_single(4,62).
naked_single(5,43).
naked_single(6,72).
[negative examples covered]

[Training set performance]
           Actual
        +          -
     +  8          0          8
Pred
     -  0         440        440

        8         440        448

Accuracy = 1
[Training set summary] [[8,0,0,440]]
[time taken] [0.030201021999999994]
[total clauses constructed] [2]
""",
    "hidden_single": """
[theory]

[Rule 1] [Pos cover = 75 Neg cover = 0]
hidden_single(A,B,C) :-
   spots_1_1(A,B,C).
[positive examples covered]
hidden_single(0,2,5).
hidden_single(0,5,5).
hidden_single(0,6,2).
hidden_single(0,7,8).
[negative examples covered]

[Training set performance]
           Actual
        +          -
     +  75          0          75
Pred
     -  0        1869        1869

        75        1869        1944

Accuracy = 1
[Training set summary] [[75,0,0,1869]]
[total clauses constructed] [2]
""",
    "pointing_pair": """
[theory]

[Rule 1] [Pos cover = 32 Neg cover = 0]
pointing_pair(A,B,C,D) :-
   spots_2_3(A,B,C), in(A,B,C,D).
[positive examples covered]
pointing_pair(5,19,7,0).
pointing_pair(6,26,2,8).
[negative examples covered]

[Training set performance]
           Actual
        +          -
     +  32          0          32
Pred
     -  0        5800        5800

        32        5800        5832

Accuracy = 1
[Training set summary] [[32,0,0,5800]]
[total clauses constructed] [10]
""",
    "x_wing": """
[theory]

[Rule 1] [Pos cover = 2 Neg cover = 0]
x_wing(A,B,C,D) :-
   spots2_2_2(A,C,B,D), eq_aligned(A,C,B,D).
[positive examples covered]
x_wing(0,2,4,8).
x_wing(0,4,2,8).
[negative examples covered]

[Training set performance]
           Actual
        +          -
     +  2          0          2
Pred
     -  0        5830        5830

        2        5830        5832

Accuracy = 1
[Training set summary] [[2,0,0,5830]]
[total clauses constructed] [27]
""",
}

#: Nombre de clauses candidates construites par Aleph, tache par tache
#: (mesure publiee de la confrontation).
PUBLISHED_CLAUSES_CONSTRUCTED = {
    "naked_single": 2,
    "hidden_single": 2,
    "pointing_pair": 10,
    "x_wing": 27,
}

#: Regles que le moteur retrouve a l'identique (cle canonique egale).
PUBLISHED_SAME_AS_PUBLISHED = ("naked_single", "hidden_single", "x_wing")


def _spec(name: str) -> ri.TaskSpec:
    return next(spec for spec in ri.TASKS if spec.name == name)


@pytest.fixture(scope="module")
def corpus() -> tuple[list[str], dict[str, list[int]]]:
    """Les huit premieres grilles distinctes du pilote et leur solution unique.

    Meme organe que la mesure publiee (``recipe_compare.load_corpus``) : la
    deduplication et la certification viennent de la serie, l'ordre est donc
    celui de la confrontation.
    """
    return rc.load_corpus(PUZZLES_DIR, limit=8)


@pytest.fixture(scope="module")
def puzzles(corpus: tuple[list[str], dict[str, list[int]]]) -> list[str]:
    return corpus[0]


@pytest.fixture(scope="module")
def solutions(corpus: tuple[list[str], dict[str, list[int]]]
              ) -> dict[str, list[int]]:
    return corpus[1]


# --------------------------------------------------------------------------- #
# 1. Lecture de la sortie d'Aleph
# --------------------------------------------------------------------------- #

def test_output_parsing_keeps_rules_and_ignores_covered_examples() -> None:
    """Les exemples couverts ne sont pas des regles : une seule regle est lue."""
    clauses, total = ri.parse_aleph_output(ALEPH_OUTPUTS["naked_single"])
    assert len(clauses) == 1
    assert clauses[0].text == "naked_single(A,B) :- card_1_1(A,B)."
    assert clauses[0].positives == 8
    assert clauses[0].negatives == 0
    assert total == 2


def test_output_parsing_reads_the_constructed_clause_counter() -> None:
    """Le compteur de clauses construites est lu dans toute la sortie."""
    for name, expected in PUBLISHED_CLAUSES_CONSTRUCTED.items():
        _clauses, total = ri.parse_aleph_output(ALEPH_OUTPUTS[name])
        assert total == expected, name


def test_output_parsing_ignores_a_theory_without_rule() -> None:
    """Une section ``[theory]`` vide ne rend aucune regle."""
    output = "[theory]\n\n[Training set performance]\nAccuracy = 0\n"
    clauses, total = ri.parse_aleph_output(output)
    assert clauses == []
    assert total == 0


def _fake_proc(returncode: int, stdout: str, stderr: str = "") -> object:
    """Remplit le role de ``CompletedProcess`` pour ``run_aleph``."""
    class _Proc:
        pass
    proc = _Proc()
    proc.returncode = returncode
    proc.stdout = stdout
    proc.stderr = stderr
    return proc


def test_run_aleph_raises_on_an_unreadable_output(
        monkeypatch: pytest.MonkeyPatch) -> None:
    """Sortie sans section [theory] : erreur, jamais un succes a zero clause."""
    monkeypatch.setattr(
        ri.subprocess, "run",
        lambda *a, **k: _fake_proc(0, "Unknown procedure aleph:induce/0\n"))
    with pytest.raises(RuntimeError, match="illisible"):
        ri.run_aleph("p.", swipl="swipl-factice")


def test_run_aleph_raises_when_the_counter_is_missing(
        monkeypatch: pytest.MonkeyPatch) -> None:
    """Sortie sans compteur de clauses construites : illisible aussi."""
    output = "[theory]\n\n[Training set performance]\nAccuracy = 0\n"
    monkeypatch.setattr(ri.subprocess, "run",
                        lambda *a, **k: _fake_proc(0, output))
    with pytest.raises(RuntimeError, match="illisible"):
        ri.run_aleph("p.", swipl="swipl-factice")


def test_run_aleph_accepts_a_well_formed_output(
        monkeypatch: pytest.MonkeyPatch) -> None:
    """Controle positif : une sortie complete rend clauses et compteur."""
    monkeypatch.setattr(
        ri.subprocess, "run",
        lambda *a, **k: _fake_proc(0, ALEPH_OUTPUTS["naked_single"]))
    clauses, total, raw = ri.run_aleph("p.", swipl="swipl-factice")
    assert len(clauses) == 1
    assert total == 2
    assert "[theory]" in raw


# --------------------------------------------------------------------------- #
# 2. Transcription d'une clause en recette du noyau
# --------------------------------------------------------------------------- #

def test_transcription_gives_the_published_canonical_key() -> None:
    """La regle induite se transcrit en recette de meme cle canonique."""
    for name in PUBLISHED_SAME_AS_PUBLISHED:
        spec = _spec(name)
        clauses, _total = ri.parse_aleph_output(ALEPH_OUTPUTS[name])
        assert len(clauses) == 1, name
        recipe, reason = ri.transcribe_clause(clauses[0], spec)
        assert recipe is not None, reason
        assert rs.canonical_key(recipe) == rs.canonical_key(spec.published), name
        assert recipe.source.startswith("Aleph : ")


def test_transcription_names_the_bound_that_differs() -> None:
    """La regle des points croises : seule la borne haute differe dans la cle.

    Le moteur trouve ``SPOTS[2,3]`` la ou la regle publiee porte
    ``SPOTS[2,9]``. Sous le premisse ``IN(b, v, l)``, les spots de v du bloc
    b sont dans la ligne l, et un bloc croise une ligne en exactement trois
    cases : la borne 9 est inatteignable et les deux regles sont equivalentes
    sur toute grille. L'ecart est donc dans la borne, visible sur la cle
    canonique, et non une regle plus etroite.
    """
    spec = _spec("pointing_pair")
    clauses, _total = ri.parse_aleph_output(ALEPH_OUTPUTS["pointing_pair"])
    recipe, reason = ri.transcribe_clause(clauses[0], spec)
    assert recipe is not None, reason
    induced = rs.canonical_key(recipe)
    published = rs.canonical_key(spec.published)
    assert induced != published
    assert "SPOTS[2,3]" in induced
    assert "SPOTS[2,9]" in published
    assert induced.replace("SPOTS[2,3]", "SPOTS[2,9]") == published


def test_bound_three_and_nine_are_equivalent_under_in(puzzles: list[str]) -> None:
    """Sous IN, ``SPOTS[2,3]`` et ``SPOTS[2,9]`` reconnaissent les memes liaisons.

    IN(b, v, l) place tous les spots de v du bloc b dans la ligne l ; un
    bloc et une ligne se croisent en exactement trois cases, le comptage ne
    depasse donc jamais 3. L'equivalence est verifiee en comparant les
    liaisons des deux motifs sur les huit grilles du corpus : le motif
    elargi a la borne 9 et le motif induit a la borne 3 rendent le meme
    ensemble de liaisons.
    """
    spec = _spec("pointing_pair")
    motif = tuple(
        rk.Atom(term.pred, term.args, 2, 3)
        if isinstance(term, rk.Atom) and term.pred == "SPOTS" and term.hi == 9
        else term
        for term in spec.published.motif)
    narrower = dataclasses.replace(spec.published, motif=motif)
    assert narrower != spec.published
    total_wide = 0
    for puzzle in puzzles[:8]:
        state = rk.State.from_puzzle(puzzle)
        wide = {tuple(sorted(b.items()))
                for b in rk.match(spec.published, state)}
        narrow = {tuple(sorted(b.items()))
                  for b in rk.match(narrower, state)}
        assert narrow == wide
        total_wide += len(wide)
    assert total_wide > 0


def test_transcription_refuses_a_predicate_outside_the_kernel() -> None:
    """Un litteral hors vocabulaire est refuse avec un motif, pas ignore."""
    spec = _spec("naked_single")
    clause = ri.InducedClause("naked_single(A,B) :- unit_cell(A,B,C).", 1, 0)
    recipe, reason = ri.transcribe_clause(clause, spec)
    assert recipe is None
    assert "hors vocabulaire" in reason


def test_transcription_refuses_a_head_that_is_not_the_target() -> None:
    """Une tete etrangere a la tache est refusee avec un motif."""
    spec = _spec("naked_single")
    clause = ri.InducedClause("x_wing(A,B) :- card_1_1(A,B).", 1, 0)
    recipe, reason = ri.transcribe_clause(clause, spec)
    assert recipe is None
    assert "tete inattendue" in reason


def test_transcription_keeps_the_published_conclusion() -> None:
    """Ce que le moteur induit est le premisse ; l'action est la publiee."""
    spec = _spec("naked_single")
    clauses, _total = ri.parse_aleph_output(ALEPH_OUTPUTS["naked_single"])
    recipe, _reason = ri.transcribe_clause(clauses[0], spec)
    assert recipe is not None
    assert recipe.conclusion.kind == spec.published.conclusion.kind
    assert recipe.conclusion.target == ("sole", "v1")


# --------------------------------------------------------------------------- #
# 3. Connaissance de fond et exemples
# --------------------------------------------------------------------------- #

def test_background_facts_are_the_kernel_semantics(puzzles: list[str]) -> None:
    """Le nombre de faits ``card_1_1`` est celui des cases a un candidat."""
    spec = _spec("naked_single")
    program = ri.build_aleph_program(spec, puzzles, max_grids=8)
    facts = [line for line in program.splitlines() if line.startswith("card_1_1(")]
    expected = 0
    for puzzle in puzzles[:8]:
        state = rk.State.from_puzzle(puzzle)
        expected += sum(
            1 for cell in range(81)
            if state.values[cell] == 0 and len(rk.digits_of(state.cands[cell])) == 1
        )
    assert len(facts) == expected


def test_examples_are_the_published_bindings_and_the_rest(puzzles: list[str]) -> None:
    """Positifs : les liaisons ou la regle publiee declenche. Negatifs : le reste."""
    spec = _spec("hidden_single")
    program = ri.build_aleph_program(spec, puzzles, max_grids=8)
    positives = program.split(":- begin_in_pos.")[1].split(":- end_in_pos.")[0]
    negatives = program.split(":- begin_in_neg.")[1].split(":- end_in_neg.")[0]
    pos_lines = [line for line in positives.splitlines() if line.startswith("hidden_single(")]
    neg_lines = [line for line in negatives.splitlines() if line.startswith("hidden_single(")]
    assert pos_lines
    assert neg_lines
    order = spec.published_vars_order()
    published = set()
    for grid, puzzle in enumerate(puzzles[:8]):
        state = rk.State.from_puzzle(puzzle)
        for binding in rk.match(spec.published, state):
            published.add((grid,) + tuple(binding[name] for name in order))
    assert len(pos_lines) == len(published)
    assert set(pos_lines) & set(neg_lines) == set()


def test_program_declares_modes_determinations_and_sections(
        puzzles: list[str]) -> None:
    """Le programme declare ses modes, ses determinations et ses sections."""
    spec = _spec("x_wing")
    program = ri.build_aleph_program(spec, puzzles, max_grids=8)
    assert ":- modeh(1, x_wing(+grid, +row, +row, +value))." in program
    assert ":- modeb(1, spots2_2_2(+grid, +row, +row, +value))." in program
    assert ":- determination(x_wing/4, spots2_2_2/4)." in program
    assert ":- begin_bg." in program and ":- end_bg." in program
    assert ":- begin_in_pos." in program and ":- end_in_pos." in program
    assert ":- begin_in_neg." in program and ":- end_in_neg." in program
    assert ":- aleph_set(noise, 0)." in program


def test_program_is_deterministic(puzzles: list[str]) -> None:
    """Deux constructions du meme programme sont identiques."""
    spec = _spec("pointing_pair")
    first = ri.build_aleph_program(spec, puzzles, max_grids=8)
    second = ri.build_aleph_program(spec, puzzles, max_grids=8)
    assert first == second


def test_a_task_without_grids_is_refused() -> None:
    """Une tache sans grille d'entrainement est refusee, pas videe."""
    spec = _spec("naked_single")
    with pytest.raises(ValueError):
        ri.build_aleph_program(spec, [], max_grids=8)


# --------------------------------------------------------------------------- #
# 4. Perimetre et limites declarees
# --------------------------------------------------------------------------- #

def test_naked_pair_is_out_of_scope_and_declared() -> None:
    """``naked_pair`` est hors perimetre : son liant ``XS`` n'est pas un atome."""
    names = {spec.name for spec in ri.TASKS}
    assert "naked_pair" not in names
    doc = MODULE_PATH.read_text(encoding="utf-8")
    assert "naked_pair" in doc
    assert "XS" in doc


def test_every_task_targets_a_published_transcription() -> None:
    """Chaque tache vise une transcription publiee du noyau."""
    published = set(rs.canonical_key(recipe) for recipe in rk.TRANSCRIPTIONS)
    for spec in ri.TASKS:
        assert rs.canonical_key(spec.published) in published, spec.name
        assert spec.target_arity() == len(spec.arg_kinds) + 1
        for background in spec.background:
            assert background.slots
            assert max(background.slots) < len(spec.arg_kinds), spec.name


def test_module_imports_no_network_client() -> None:
    """Aucun client reseau : le module appelle un executeur local."""
    tree = ast.parse(MODULE_PATH.read_text(encoding="utf-8"))
    imported: set[str] = set()
    for node in ast.walk(tree):
        if isinstance(node, ast.Import):
            imported.update(alias.name.split(".")[0] for alias in node.names)
        elif isinstance(node, ast.ImportFrom) and node.module:
            imported.add(node.module.split(".")[0])
    assert not (imported & {"socket", "urllib", "http", "requests", "ftplib",
                             "smtplib", "telnetlib", "xmlrpc"}), sorted(imported)
    assert "subprocess" in imported       # l'appel a l'executeur local
    assert not (imported & {"random", "secrets"})


# --------------------------------------------------------------------------- #
# 5. Execution : absente, ou rejouant la mesure publiee
# --------------------------------------------------------------------------- #

def test_without_engine_the_confrontation_is_not_run(
        puzzles: list[str], monkeypatch: pytest.MonkeyPatch) -> None:
    """Pas d'executeur Prolog : la confrontation reste ``not_run`` et le dit."""
    monkeypatch.setattr(ri, "find_swipl", lambda: None)
    result = ri.confront_ilp(puzzles, {}, specs=())
    assert result.status == "not_run"
    assert result.engine
    assert result.tasks == []


def test_an_executor_without_the_aleph_pack_is_not_run(
        puzzles: list[str], monkeypatch: pytest.MonkeyPatch) -> None:
    """Un executeur Prolog sans le pack ``aleph`` n'est pas un moteur.

    Sans ce seuil, chaque tache echouerait une par une et la confrontation
    se dirait quand meme ``run`` : le statut doit dire que le rejeu n'a pas
    eu lieu.
    """
    monkeypatch.setattr(ri, "find_swipl", lambda: "/usr/bin/swipl")
    monkeypatch.setattr(ri, "aleph_available", lambda *args, **kwargs: False)
    result = ri.confront_ilp(puzzles, {}, specs=())
    assert result.status == "not_run"
    assert result.tasks == []


def test_engine_detection_is_measured_not_assumed() -> None:
    """La presence du moteur est mesuree, jamais supposee."""
    assert ri.find_swipl() is None or Path(ri.find_swipl()).exists()
    if ri.find_swipl() is None:
        assert ri.aleph_available() is False


def test_published_measurement_agrees_with_the_module_and_the_pilot() -> None:
    """Une seule source : le pilote rend la mesure du module, qui se corroboore.

    Chaque ligne de la mesure publiee est relue contre un objet du module :
    la clause induite contre la sortie d'Aleph, le compteur contre la meme
    sortie, le rang contre les rangs mesures. Une derive d'un cote (edition
    manuelle du tableau, changement de grammaire) casse ce test.
    """
    assert rc.ILP_CONFRONTATION == ri.PUBLISHED_MEASUREMENT
    measurement = ri.PUBLISHED_MEASUREMENT
    tasks = measurement["tasks"]
    assert isinstance(tasks, list)
    assert [entry["task"] for entry in tasks] == [spec.name for spec in ri.TASKS]
    for entry in tasks:
        name = entry["task"]
        spec = _spec(name)
        clauses, total = ri.parse_aleph_output(ALEPH_OUTPUTS[name])
        assert entry["induced"] == clauses[0].text, name
        assert entry["clauses_constructed"] == total == PUBLISHED_CLAUSES_CONSTRUCTED[name]
        assert entry["enumeration_rank"] == ri.PUBLISHED_ENUMERATION_RANKS[
            rs.canonical_key(spec.published)], name
        assert entry["same_as_published"] == (name in PUBLISHED_SAME_AS_PUBLISHED)
        assert entry["screen"]["status"] == "sound_useful", name
    assert set(measurement["out_of_scope"]) == {"naked_pair"}
    assert "FAITE" in rc.LIMITS["ilp"]


@pytest.fixture(scope="module")
def live_result(puzzles: list[str],
                solutions: dict[str, list[int]]) -> ri.ConfrontationResult:
    """Rejeu de la mesure publiee, une seule fois par module.

    Sans moteur, la fixture saute : les tests qui en dependent sont **sautes**,
    jamais remplaces par une valeur supposee.
    """
    if not ri.aleph_available():
        pytest.skip("SWI-Prolog et le pack aleph ne sont pas installes")
    return ri.confront_ilp(
        puzzles, solutions, specs=ri.TASKS, max_grids=8,
        enumeration_ranks=dict(ri.PUBLISHED_ENUMERATION_RANKS))


def test_live_run_reproduces_the_published_measurement(
        live_result: ri.ConfrontationResult) -> None:
    """Avec le moteur, la confrontation rejoue la mesure publiee."""
    result = live_result
    assert result.status == "run"
    assert len(result.tasks) == len(ri.TASKS)
    published = {entry["task"]: entry
                 for entry in ri.PUBLISHED_MEASUREMENT["tasks"]}   # type: ignore[index]
    for task in result.tasks:
        expected = published[task.spec.name]
        assert task.error == "", task.spec.name
        assert len(task.clauses) == 1, task.spec.name
        assert task.clauses[0].text == expected["induced"], task.spec.name
        assert task.clauses_constructed == expected["clauses_constructed"], task.spec.name
        assert task.same_as_published == expected["same_as_published"], task.spec.name
        assert len(task.recipes) == 1, task.spec.name
        assert len(task.screen) == 1
        assert task.screen[0].status == expected["screen"]["status"], task.spec.name
        assert task.screen[0].eliminations == expected["screen"]["eliminations"], task.spec.name
        assert task.screen[0].placements == expected["screen"]["placements"], task.spec.name
    payload = result.as_dict()
    assert payload["status"] == "run"
    for entry in payload["comparison"]:
        expected = published[entry["task"]]
        assert entry["enumeration_rank"] == expected["enumeration_rank"], entry["task"]
        assert entry["aleph_clauses_constructed"] == expected["clauses_constructed"]


def test_live_induced_rules_match_the_published_screen(
        live_result: ri.ConfrontationResult, puzzles: list[str],
        solutions: dict[str, list[int]]) -> None:
    """Les regles induites ont le verdict de sonde des regles publiees.

    Meme statut, memes eliminations et memes placements sur l'echantillon de
    fitness : la regle induite est behavioralement la regle publiee sur le
    corpus, y compris celle des points croises, dont la borne haute declaree
    differe mais est equivalente sous ``IN``.
    """
    for task in live_result.tasks:
        reference = rs.screen([task.spec.published], puzzles, solutions,
                              grids_per_recipe=8)
        assert len(reference) == 1 and len(task.screen) == 1
        assert task.screen[0].status == reference[0].status, task.spec.name
        assert task.screen[0].eliminations == reference[0].eliminations, task.spec.name
        assert task.screen[0].placements == reference[0].placements, task.spec.name


def test_cli_prints_the_measurement_and_replays_or_says_it_cannot(
        tmp_path: Path, capsys: pytest.CaptureFixture[str]) -> None:
    """La ligne de commande rend la mesure publiee et dit l'etat du rejeu.

    Le code de retour est l'etat mesure du rejeu : 0 s'il a eu lieu, 3 si le
    moteur est absent. Dans les deux cas le fichier JSON porte la mesure
    publiee et le resultat du rejeu, jamais une valeur fabriquee.
    """
    available = ri.aleph_available()
    output = tmp_path / "replay.json"
    code = ri.main(["--corpus-dir", str(PUZZLES_DIR), "--grids", "8",
                    "--json", str(output), "--markdown"])
    assert code == (0 if available else 3)
    payload = json.loads(output.read_text(encoding="utf-8"))
    assert payload["measurement"] == ri.PUBLISHED_MEASUREMENT
    assert payload["replay"]["status"] == ("run" if available else "not_run")
    text = capsys.readouterr().out
    assert ri.render_markdown(ri.PUBLISHED_MEASUREMENT) in text
    assert f"rejeu : {'run' if available else 'not_run'}" in text
