use inference_trace::State;

fn empty() -> State {
    State::parse(&"0".repeat(81)).expect("grille vide valide")
}

#[test]
fn naked_single_place_et_elimine_chez_les_pairs() {
    let mut state = empty();
    state.candidates[0][0] = 1 << 5;
    let step = state.naked_single().expect("single attendu");
    assert_eq!(step.placements, vec![(0, 0, 5)]);
    assert!(step.eliminations.contains(&(0, 1, 5)));
    assert!(!step.eliminations.contains(&(4, 4, 5)));
    assert_eq!(state.candidates[0][0], 0);
    assert_eq!(step.grid_after.chars().next(), Some('5'));
}

#[test]
fn naked_single_sans_single_ne_change_rien() {
    let mut state = empty();
    state.candidates[0][0] = (1 << 5) | (1 << 6);
    let before = state.clone();
    assert_eq!(state.naked_single(), None);
    assert_eq!(state, before);
}

#[test]
fn hidden_single_trouve_position_unique_dans_ligne() {
    let mut state = empty();
    for c in 1..9 {
        state.candidates[0][c] &= !(1 << 5);
    }
    let step = state.hidden_single().expect("single cache attendu");
    assert_eq!(step.placements, vec![(0, 0, 5)]);
    assert_eq!(step.rule, "hidden_single");
}

#[test]
fn hidden_single_deux_positions_ne_change_rien() {
    let mut state = empty();
    for c in 2..9 {
        state.candidates[0][c] &= !(1 << 5);
    }
    let before = state.clone();
    assert_eq!(state.hidden_single(), None);
    assert_eq!(state, before);
}

#[test]
fn candidats_initiaux_excluent_ligne_colonne_et_bloc() {
    let mut puzzle = ['0'; 81];
    puzzle[1] = '1';
    puzzle[9] = '2';
    puzzle[10] = '3';
    let state = State::parse(&puzzle.iter().collect::<String>()).expect("grille valide");
    assert_eq!(state.candidates[0][0] & ((1 << 1) | (1 << 2) | (1 << 3)), 0);
    assert_ne!(state.candidates[0][0] & (1 << 4), 0);
    assert_eq!(state.candidates[0][1], 0);
}

#[test]
fn format_invalide_est_refuse() {
    assert!(State::parse("0").is_err());
    assert!(State::parse(&format!("{}x", "0".repeat(80))).is_err());
}
