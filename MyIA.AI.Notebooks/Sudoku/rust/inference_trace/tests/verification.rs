use inference_trace::{
    replay_trace, solve_oracle, verify_trace, Effect, Oracle, State, Step, Trace,
};

const FACILE: &str = include_str!("../../../Puzzles/Sudoku_gen_facile.txt");
const MOYEN: &str = include_str!("../../../Puzzles/Sudoku_gen_moyen.txt");
const DIFFICILE: &str = include_str!("../../../Puzzles/Sudoku_gen_difficile.txt");

fn first_puzzle() -> &'static str {
    FACILE.lines().next().expect("fichier non vide")
}

fn solution_of(puzzle: &str) -> [[u8; 9]; 9] {
    match solve_oracle(puzzle).expect("grille lisible") {
        Oracle::Unique(solution) => solution,
        other => panic!("solution unique attendue, obtenu {other:?}"),
    }
}

fn cell(puzzle: &str, filled: bool) -> (usize, usize) {
    let state = State::parse(puzzle).expect("grille lisible");
    (0..81)
        .map(|i| (i / 9, i % 9))
        .find(|&(r, c)| (state.grid[r][c] != 0) == filled)
        .expect("case presente")
}

/// Trace d'un seul pas fabriqué, dont les effets sont choisis par le test.
fn forged(puzzle: &str, placements: Vec<Effect>, eliminations: Vec<Effect>) -> Trace {
    Trace {
        puzzle: puzzle.to_string(),
        steps: vec![Step {
            index: 0,
            rule: "naked_single",
            premises: String::new(),
            placements,
            eliminations,
            grid_after: puzzle.replace('.', "0"),
        }],
        solved: false,
        stalled: false,
    }
}

/// Les quatre cas où le contrat Python accepte ce que le rejeu strict refuse.
fn assert_diverges(trace: &Trace, expected: &str) {
    let verdict = verify_trace(trace).expect("grille lisible");
    assert!(verdict.accepted, "oracle : {}", verdict.reason);
    let error = replay_trace(trace).expect_err("rejeu strict");
    assert_eq!(error.step, Some(0));
    assert!(error.reason.contains(expected), "motif : {error}");
}

#[test]
fn thirty_grids_are_verified_and_replayed() {
    // Références : sortie de l'organe Python `inference_trace.py` à 32 règles.
    // Les comptes faciles et moyens sont ceux de l'issue #32274 (30 règles) ;
    // `aic` puis `als_xz` ajoutent chacune trois pas à la grille difficile bloquée.
    for (name, file, solved, steps) in [
        ("facile", FACILE, 10, 560),
        ("moyen", MOYEN, 10, 573),
        ("difficile", DIFFICILE, 9, 581),
    ] {
        let mut solved_count = 0;
        let mut step_count = 0;
        for puzzle in file.lines().filter(|line| !line.trim().is_empty()) {
            let trace = Trace::solve(puzzle).expect("grille lisible");
            let verdict = verify_trace(&trace).expect("grille lisible");
            assert!(verdict.accepted, "{name} : {}", verdict.reason);
            assert_eq!(verdict.n_bad(), 0);
            assert_eq!(verdict.step_verdicts.len(), trace.steps.len());
            let end = replay_trace(&trace).unwrap_or_else(|e| panic!("{name} : {e}"));
            assert_ne!(trace.solved, trace.stalled);
            if trace.solved {
                solved_count += 1;
                assert_eq!(end.grid, solution_of(puzzle));
            }
            step_count += trace.steps.len();
        }
        assert_eq!((solved_count, step_count), (solved, steps), "{name}");
    }
}

#[test]
fn oracle_counts_up_to_two_solutions() {
    let empty = ".".repeat(81);
    assert_eq!(solve_oracle(&empty), Ok(Oracle::MultipleSolutions));
    let contradiction = format!("55{}", ".".repeat(79));
    assert_eq!(solve_oracle(&contradiction), Ok(Oracle::NoSolution));
    assert!(solve_oracle("123").is_err());
}

#[test]
fn a_trace_without_a_unique_solution_is_refused() {
    for (puzzle, expected) in [
        (".".repeat(81), "non unique"),
        (format!("55{}", ".".repeat(79)), "aucune solution"),
    ] {
        let verdict = verify_trace(&forged(&puzzle, vec![], vec![])).expect("grille lisible");
        assert!(!verdict.accepted);
        assert!(verdict.step_verdicts.is_empty());
        assert!(verdict.reason.contains(expected), "{}", verdict.reason);
    }
}

#[test]
fn eliminating_the_solution_value_is_named_by_the_oracle() {
    let puzzle = first_puzzle();
    let (r, c) = cell(puzzle, false);
    let value = solution_of(puzzle)[r][c];
    let verdict =
        verify_trace(&forged(puzzle, vec![], vec![(r, c, value)])).expect("grille lisible");
    assert!(!verdict.accepted);
    assert_eq!(verdict.n_bad(), 1);
    assert!(verdict.step_verdicts[0]
        .reason
        .contains("la solution l'y place"));
}

#[test]
fn a_contradicting_placement_is_refused() {
    let puzzle = first_puzzle();
    let (r, c) = cell(puzzle, false);
    let wrong = solution_of(puzzle)[r][c] % 9 + 1;
    let verdict =
        verify_trace(&forged(puzzle, vec![(r, c, wrong)], vec![])).expect("grille lisible");
    assert!(!verdict.accepted);
    assert!(verdict.step_verdicts[0]
        .reason
        .contains("contredit la solution"));
}

#[test]
fn out_of_bounds_cells_are_refused_without_panicking() {
    let puzzle = first_puzzle();
    for trace in [
        forged(puzzle, vec![(9, 0, 1)], vec![]),
        forged(puzzle, vec![], vec![(0, 9, 1)]),
    ] {
        assert!(!verify_trace(&trace).expect("grille lisible").accepted);
        assert!(replay_trace(&trace).is_err());
    }
}

#[test]
fn diverges_on_placement_in_a_prefilled_cell() {
    let puzzle = first_puzzle();
    let (r, c) = cell(puzzle, true);
    let value = solution_of(puzzle)[r][c];
    assert_diverges(&forged(puzzle, vec![(r, c, value)], vec![]), "deja remplie");
}

#[test]
fn diverges_on_elimination_in_a_prefilled_cell() {
    let puzzle = first_puzzle();
    let (r, c) = cell(puzzle, true);
    let other = solution_of(puzzle)[r][c] % 9 + 1;
    assert_diverges(&forged(puzzle, vec![], vec![(r, c, other)]), "case remplie");
}

#[test]
fn diverges_on_elimination_of_zero() {
    let puzzle = first_puzzle();
    let (r, c) = cell(puzzle, false);
    assert_diverges(&forged(puzzle, vec![], vec![(r, c, 0)]), "hors bornes");
}

#[test]
fn diverges_on_elimination_of_ten() {
    let puzzle = first_puzzle();
    let (r, c) = cell(puzzle, false);
    assert_diverges(&forged(puzzle, vec![], vec![(r, c, 10)]), "hors bornes");
}

#[test]
fn replay_refuses_an_absent_candidate() {
    let puzzle = first_puzzle();
    let state = State::parse(puzzle).expect("grille lisible");
    let (r, c) = cell(puzzle, false);
    let absent = (1..=9u8)
        .find(|v| state.candidates[r][c] & (1 << v) == 0)
        .expect("au moins un candidat absent");
    assert_diverges(
        &forged(puzzle, vec![], vec![(r, c, absent)]),
        "n'y est pas candidat",
    );
}

fn honest() -> Trace {
    let trace = Trace::solve(first_puzzle()).expect("grille lisible");
    assert!(trace.solved && replay_trace(&trace).is_ok());
    trace
}

#[test]
fn replay_refuses_a_deleted_step_even_after_reindexing() {
    let mut trace = honest();
    assert!(!trace.steps[0].placements.is_empty());
    trace.steps.remove(0);
    let error = replay_trace(&trace).expect_err("rang");
    assert!(error.reason.contains("rang declare"), "{error}");
    for (rank, step) in trace.steps.iter_mut().enumerate() {
        step.index = rank;
    }
    let error = replay_trace(&trace).expect_err("continuite");
    assert_eq!(error.step, Some(0));
}

#[test]
fn replay_refuses_an_altered_grid() {
    let mut trace = honest();
    trace.steps[1].grid_after = "0".repeat(81);
    let error = replay_trace(&trace).expect_err("grid_after");
    assert_eq!(error.step, Some(1));
    assert!(error.reason.contains("grid_after"), "{error}");
}

#[test]
fn replay_refuses_false_terminal_claims() {
    let mut truncated = honest();
    truncated.steps.truncate(3);
    let error = replay_trace(&truncated).expect_err("solved");
    assert!(error.reason.contains("revendication solved"), "{error}");

    truncated.solved = false;
    truncated.stalled = true;
    let error = replay_trace(&truncated).expect_err("stalled");
    assert!(error.reason.contains("tire encore"), "{error}");

    truncated.stalled = false;
    assert!(
        replay_trace(&truncated).is_ok(),
        "troncature sans revendication"
    );

    let mut full = honest();
    full.solved = false;
    full.stalled = true;
    let error = replay_trace(&full).expect_err("grille complete");
    assert!(error.reason.contains("complete"), "{error}");
}
