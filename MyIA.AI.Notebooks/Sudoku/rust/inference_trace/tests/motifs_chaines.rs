//! Témoins des motifs, chaînes et règles d'unicité, traduits de
//! `Sudoku/tests/test_inference_trace.py`.

use inference_trace::{solve_oracle, Effect, Oracle, Rule, State, RULE_ORDER};

type Cell = (usize, usize);
type Keep<'a> = &'a [(u8, &'a [Cell])];
type Exact<'a> = &'a [(Cell, &'a [u8])];

/// Rectangle (A, B, C, D) à cheval sur deux blocs.
const A: Cell = (0, 0);
const B: Cell = (3, 0);
const C: Cell = (0, 1);
const D: Cell = (3, 1);
const RECT: [Cell; 4] = [A, B, C, D];

fn blank() -> State {
    State::parse(&"0".repeat(81)).expect("grille vide valide")
}

fn mask(values: &[u8]) -> u16 {
    values.iter().fold(0, |mask, &value| mask | 1 << value)
}

/// `value` n'est candidat que dans `cells`.
fn keep_only(state: &mut State, value: u8, cells: &[Cell]) {
    for row in &mut state.candidates {
        for candidates in row {
            *candidates &= !(1 << value);
        }
    }
    for &(r, c) in cells {
        state.candidates[r][c] |= 1 << value;
    }
}

/// Confinements de valeurs, puis candidats exacts de certaines cases.
fn motif(keep: Keep, exact: Exact) -> State {
    let mut state = blank();
    for &(value, cells) in keep {
        keep_only(&mut state, value, cells);
    }
    for &((r, c), values) in exact {
        state.candidates[r][c] = mask(values);
    }
    state
}

fn rect_plus(extra: &[Cell]) -> Vec<Cell> {
    RECT.iter().chain(extra).copied().collect()
}

/// La règle conclut sous son nom ; rend ses éliminations.
fn fires(state: &mut State, rule: Rule, name: &str) -> Vec<Effect> {
    let step = rule(state).expect("motif attendu");
    assert_eq!(step.rule, name);
    assert!(step.placements.is_empty());
    step.eliminations
}

/// La règle se tait et ne touche à rien.
fn silent(mut state: State, rule: Rule) {
    let before = state.clone();
    assert_eq!(rule(&mut state), None);
    assert_eq!(state, before);
}

#[test]
fn aucune_regle_ne_tire_a_candidats_pleins() {
    for (name, rule) in RULE_ORDER {
        let mut state = blank();
        assert_eq!(rule(&mut state), None, "{name}");
        assert_eq!(state, blank(), "{name}");
    }
}

#[test]
fn solve_enchaine_les_regles_jusqu_a_la_grille_pleine() {
    let mut state = State::parse(
        "530070000600195000098000060800060003400803001700020006060000280000419005000080079",
    )
    .expect("grille valide");
    let steps = state.solve();
    assert!(state.grid.iter().flatten().all(|&value| value != 0));
    assert!(steps.iter().enumerate().all(|(i, step)| step.index == i));
    assert_eq!(state.next_step(), None);
}

// Skyscraper

#[test]
fn skyscraper_elimine_les_cases_qui_voient_les_deux_toits() {
    let mut state = blank();
    keep_only(&mut state, 5, &[(0, 2), (0, 5), (1, 2), (1, 4)]);
    state.candidates[2][4] |= 1 << 5;
    state.candidates[2][5] |= 1 << 5;
    let eliminations = fires(&mut state, State::skyscraper, "skyscraper");
    assert!(eliminations.contains(&(2, 4, 5)));
    assert!(eliminations.contains(&(2, 5, 5)));
}

#[test]
fn skyscraper_muet_quand_les_lignes_partagent_deux_colonnes() {
    let mut state = blank();
    keep_only(&mut state, 6, &[(0, 1), (0, 6), (5, 1), (5, 6)]);
    state.candidates[2][1] |= 1 << 6;
    silent(state, State::skyscraper);
}

// Two-string kite

#[test]
fn two_string_kite_elimine_les_cases_qui_voient_les_deux_pinces() {
    let mut state = blank();
    keep_only(&mut state, 5, &[(0, 1), (0, 6), (1, 2), (7, 2)]);
    state.candidates[7][6] |= 1 << 5;
    let eliminations = fires(&mut state, State::two_string_kite, "two_string_kite");
    assert!(eliminations.contains(&(7, 6, 5)));
}

#[test]
fn two_string_kite_muet_quand_les_liens_partagent_la_charniere() {
    let mut state = blank();
    keep_only(&mut state, 6, &[(0, 1), (0, 6), (7, 1)]);
    state.candidates[7][6] |= 1 << 6;
    silent(state, State::two_string_kite);
}

// Rectangle vide

#[test]
fn empty_rectangle_retire_la_valeur_au_coin_oppose() {
    let cells = [
        (0, 0),
        (0, 1),
        (1, 2),
        (2, 2),
        (0, 5),
        (7, 5),
        (7, 2),
        (7, 8),
    ];
    let mut state = motif(&[(5, &cells)], &[]);
    assert_eq!(
        fires(&mut state, State::empty_rectangle, "empty_rectangle"),
        vec![(7, 2, 5)]
    );
}

#[test]
fn empty_rectangle_transpose_lit_un_lien_fort_de_ligne() {
    let cells = [
        (0, 0),
        (1, 0),
        (2, 1),
        (2, 2),
        (5, 0),
        (5, 7),
        (2, 7),
        (8, 7),
    ];
    let mut state = motif(&[(5, &cells)], &[]);
    assert_eq!(
        fires(&mut state, State::empty_rectangle, "empty_rectangle"),
        vec![(2, 7, 5)]
    );
}

#[test]
fn empty_rectangle_muet_sans_cible_hors_du_bloc_ni_lien_fort() {
    let cases: [&[Cell]; 3] = [
        &[(0, 0), (0, 1), (1, 2), (2, 2), (0, 5), (2, 5)],
        &[(0, 0), (0, 1), (1, 2), (2, 2), (0, 5), (7, 2)],
        &[(0, 0), (0, 1), (1, 2), (2, 2), (4, 5), (7, 5), (7, 2)],
    ];
    for cells in cases {
        silent(motif(&[(5, cells)], &[]), State::empty_rectangle);
    }
}

// XY-Wing

#[test]
fn xy_wing_elimine_z_des_cases_qui_voient_les_deux_pinces() {
    let mut state = motif(
        &[
            (1, &[(0, 0), (0, 1)]),
            (2, &[(0, 0), (1, 0)]),
            (3, &[(0, 1), (1, 0), (2, 2)]),
        ],
        &[((0, 0), &[1, 2]), ((0, 1), &[1, 3]), ((1, 0), &[2, 3])],
    );
    assert_eq!(
        fires(&mut state, State::xy_wing, "xy_wing"),
        vec![(2, 2, 3)]
    );
}

#[test]
fn xy_wing_muet_quand_les_pinces_prennent_la_meme_valeur_du_pivot() {
    let state = motif(
        &[
            (1, &[(0, 0), (0, 1), (1, 0)]),
            (2, &[(0, 0)]),
            (3, &[(0, 1), (1, 0), (2, 2)]),
        ],
        &[((0, 0), &[1, 2]), ((0, 1), &[1, 3]), ((1, 0), &[1, 3])],
    );
    silent(state, State::xy_wing);
}

#[test]
fn xy_wing_muet_quand_la_cible_ne_voit_pas_les_pinces() {
    let state = motif(
        &[
            (1, &[(0, 0), (0, 1)]),
            (2, &[(0, 0), (1, 0)]),
            (3, &[(0, 1), (1, 0), (5, 5)]),
        ],
        &[((0, 0), &[1, 2]), ((0, 1), &[1, 3]), ((1, 0), &[2, 3])],
    );
    silent(state, State::xy_wing);
}

// XYZ-Wing

#[test]
fn xyz_wing_elimine_z_des_cases_qui_voient_les_trois() {
    let mut state = motif(
        &[(3, &[(0, 0), (0, 1), (1, 0), (2, 2)])],
        &[((0, 0), &[1, 2, 3]), ((0, 1), &[1, 3]), ((1, 0), &[2, 3])],
    );
    assert_eq!(
        fires(&mut state, State::xyz_wing, "xyz_wing"),
        vec![(2, 2, 3)]
    );
}

#[test]
fn xyz_wing_muet_quand_une_pince_sort_du_pivot() {
    let state = motif(
        &[],
        &[
            ((0, 0), &[1, 2, 3]),
            ((0, 1), &[1, 3]),
            ((1, 0), &[2, 4]),
            ((2, 2), &[3, 4]),
        ],
    );
    silent(state, State::xyz_wing);
}

// Paires distantes

#[test]
fn remote_pairs_elimine_les_deux_valeurs() {
    let mut state = motif(
        &[],
        &[
            ((0, 0), &[1, 2]),
            ((0, 4), &[1, 2]),
            ((4, 4), &[1, 2]),
            ((4, 8), &[1, 2]),
            ((0, 8), &[1, 2, 5]),
            ((4, 0), &[1, 2, 5]),
        ],
    );
    assert_eq!(
        fires(&mut state, State::remote_pairs, "remote_pairs"),
        vec![(0, 8, 1), (0, 8, 2), (4, 0, 1), (4, 0, 2)]
    );
}

#[test]
fn remote_pairs_muet_sur_une_chaine_incomplete_ou_heterogene() {
    let cases: [Exact; 4] = [
        &[
            ((0, 0), &[1, 2]),
            ((0, 4), &[1, 2]),
            ((4, 4), &[1, 2]),
            ((0, 8), &[1, 2, 5]),
        ],
        &[
            ((0, 0), &[1, 2]),
            ((0, 4), &[1, 2]),
            ((4, 4), &[1, 3]),
            ((4, 8), &[1, 2]),
            ((0, 8), &[1, 2, 5]),
        ],
        &[
            ((0, 0), &[1, 2]),
            ((0, 4), &[1, 2, 3]),
            ((4, 4), &[1, 2]),
            ((4, 8), &[1, 2]),
            ((0, 8), &[1, 2, 5]),
        ],
        // anneau : aucune case extérieure n'est à distance impaire
        &[
            ((0, 0), &[1, 2]),
            ((0, 4), &[1, 2]),
            ((4, 4), &[1, 2]),
            ((4, 0), &[1, 2]),
            ((2, 2), &[1, 2, 5]),
        ],
    ];
    for exact in cases {
        silent(motif(&[], exact), State::remote_pairs);
    }
}

// Chaîne XY

/// Chaîne (0,0) {1,2} - (0,1) {2,3} - (1,1) {3,4} - (1,2) `far`, z = 1.
fn xy_motif(ones: &[Cell], middle: &[u8], far: &[u8]) -> State {
    motif(
        &[
            (1, ones),
            (2, &[(0, 0), (0, 1)]),
            (3, &[(0, 1), (1, 1)]),
            (4, &[(1, 1), (1, 2)]),
        ],
        &[
            ((0, 0), &[1, 2]),
            ((0, 1), &[2, 3]),
            ((1, 1), middle),
            ((1, 2), far),
        ],
    )
}

#[test]
fn xy_chain_elimine_z_des_cases_qui_voient_les_deux_bouts() {
    let mut state = xy_motif(&[(0, 0), (1, 2), (0, 2), (5, 5)], &[3, 4], &[1, 4]);
    assert_eq!(
        fires(&mut state, State::xy_chain, "xy_chain"),
        vec![(0, 2, 1)]
    );
}

#[test]
fn xy_chain_muette_sans_cible_sans_z_au_bout_ou_maillon_trivalue() {
    silent(
        xy_motif(&[(0, 0), (1, 2), (5, 5)], &[3, 4], &[1, 4]),
        State::xy_chain,
    );
    silent(
        xy_motif(&[(0, 0), (0, 2), (5, 5)], &[3, 4], &[4, 5]),
        State::xy_chain,
    );
    silent(
        xy_motif(&[(0, 0), (1, 2), (0, 2), (5, 5)], &[3, 4, 9], &[1, 4]),
        State::xy_chain,
    );
}

#[test]
fn xy_chain_ne_reprend_pas_la_paire_nue() {
    let state = motif(
        &[(1, &[(0, 0), (0, 1), (0, 2)])],
        &[((0, 0), &[1, 2]), ((0, 1), &[1, 2])],
    );
    silent(state, State::xy_chain);
}

// Chaîne X

#[test]
fn x_chain_elimine_des_cases_vues_par_les_deux_bouts() {
    let cells = [(0, 0), (1, 1), (4, 1), (4, 4), (0, 4), (8, 8)];
    let mut state = motif(&[(1, &cells)], &[]);
    assert_eq!(
        fires(&mut state, State::x_chain, "x_chain"),
        vec![(1, 1, 1)]
    );
}

#[test]
fn x_chain_exige_un_lien_fort_a_chaque_bout() {
    let mut cells = vec![(0, 0), (0, 4), (4, 4), (4, 0), (8, 0)];
    let mut state = motif(&[(1, &cells)], &[]);
    assert_eq!(
        fires(&mut state, State::x_chain, "x_chain"),
        vec![(8, 0, 1)]
    );
    for extra in [(0, 8), (4, 6)] {
        cells.push(extra);
        silent(motif(&[(1, &cells)], &[]), State::x_chain);
        cells.pop();
    }
}

#[test]
fn x_chain_muette_sans_lien_fort_et_sur_les_candidats_verrouilles() {
    silent(blank(), State::x_chain);
    let cases: [&[Cell]; 2] = [
        &[(1, 3), (1, 4), (1, 2), (8, 3), (7, 4)],
        &[(0, 0), (4, 0), (4, 2), (0, 2), (1, 1)],
    ];
    for cells in cases {
        silent(motif(&[(5, cells)], &[]), State::x_chain);
    }
}

// Coloriage simple

#[test]
fn simple_coloring_conflit_et_double_visibilite() {
    let cases: [(&[Cell], &[Effect]); 3] = [
        (&[(0, 0), (0, 1), (1, 1)], &[(0, 0, 5), (1, 1, 5)]),
        (
            &[(0, 0), (1, 1), (1, 4), (3, 4), (3, 0), (6, 0)],
            &[(0, 0, 5), (1, 4, 5), (3, 0, 5)],
        ),
        (&[(0, 0), (1, 1), (1, 4), (0, 5), (0, 7)], &[(0, 7, 5)]),
    ];
    for (cells, expected) in cases {
        let mut state = motif(&[(5, cells)], &[]);
        assert_eq!(
            fires(&mut state, State::simple_coloring, "simple_coloring"),
            expected
        );
    }
}

#[test]
fn simple_coloring_muet_sur_deux_cases_cycle_impair_ou_sans_cible() {
    let cases: [&[Cell]; 3] = [
        &[(0, 0), (0, 4)],
        &[(3, 4), (4, 3), (4, 8), (6, 4), (6, 8)],
        &[(0, 0), (1, 1), (1, 4), (0, 5)],
    ];
    for cells in cases {
        silent(motif(&[(5, cells)], &[]), State::simple_coloring);
    }
}

// W-Wing

const WINGS: Exact = &[((0, 0), &[1, 2]), ((1, 8), &[1, 2])];

#[test]
fn w_wing_retire_l_autre_valeur_sur_l_un_ou_l_autre_lien() {
    let link: &[Cell] = &[(0, 0), (1, 8), (3, 0), (3, 8)];
    let free: &[Cell] = &[(0, 0), (1, 8), (0, 8)];
    let mut state = motif(&[(1, link), (2, free)], WINGS);
    assert_eq!(fires(&mut state, State::w_wing, "w_wing"), vec![(0, 8, 2)]);
    let mut state = motif(&[(1, free), (2, link)], WINGS);
    assert_eq!(fires(&mut state, State::w_wing, "w_wing"), vec![(0, 8, 1)]);
}

#[test]
fn w_wing_muet_sans_lien_exploitable() {
    let twos: &[Cell] = &[(0, 0), (1, 8), (0, 8)];
    let ones: [&[Cell]; 3] = [
        &[(0, 0), (1, 8), (3, 8)],
        &[(0, 0), (1, 8), (3, 0), (3, 4)],
        &[(0, 0), (1, 8), (3, 0), (3, 4), (3, 8)],
    ];
    for cells in ones {
        silent(motif(&[(1, cells), (2, twos)], WINGS), State::w_wing);
    }
}

#[test]
fn w_wing_muet_ailes_en_vue_paires_differentes_ou_sans_cible() {
    silent(
        motif(
            &[(1, &[(0, 0), (0, 8), (0, 4)]), (2, &[(0, 0), (0, 8)])],
            &[((0, 0), &[1, 2]), ((0, 8), &[1, 2])],
        ),
        State::w_wing,
    );
    let link: &[Cell] = &[(0, 0), (1, 8), (3, 0), (3, 8)];
    silent(
        motif(
            &[(1, link), (2, &[(0, 0), (1, 8), (0, 8)])],
            &[((0, 0), &[1, 2]), ((1, 8), &[1, 3])],
        ),
        State::w_wing,
    );
    silent(
        motif(&[(1, link), (2, &[(0, 0), (1, 8)])], WINGS),
        State::w_wing,
    );
}

// Unique Rectangle

#[test]
fn unique_rectangle_types_1_2_5_et_6() {
    let type_1 = motif(
        &[(1, &RECT), (2, &RECT), (3, &[D, (7, 7)])],
        &[(A, &[1, 2]), (B, &[1, 2]), (C, &[1, 2]), (D, &[1, 2, 3])],
    );
    let type_2 = motif(
        &[(1, &RECT), (2, &RECT), (3, &[C, D, (2, 1), (7, 7)])],
        &[(A, &[1, 2]), (B, &[1, 2]), (C, &[1, 2, 3]), (D, &[1, 2, 3])],
    );
    let type_5 = motif(
        &[(1, &RECT), (2, &RECT), (3, &[A, B, C, (1, 0), (2, 1)])],
        &[
            (A, &[1, 2, 3]),
            (B, &[1, 2, 3]),
            (C, &[1, 2, 3]),
            (D, &[1, 2]),
        ],
    );
    let type_6 = motif(
        &[(1, &RECT), (2, &RECT), (3, &[B, C])],
        &[(A, &[1, 2]), (B, &[1, 2, 3]), (C, &[1, 2, 3]), (D, &[1, 2])],
    );
    let cases: [(State, &[Effect]); 4] = [
        (type_1, &[(3, 1, 1), (3, 1, 2)]),
        (type_2, &[(2, 1, 3)]),
        (type_5, &[(1, 0, 3)]),
        (type_6, &[(0, 0, 2), (3, 1, 2)]),
    ];
    for (mut state, expected) in cases {
        assert_eq!(
            fires(&mut state, State::unique_rectangle, "unique_rectangle"),
            expected
        );
    }
}

#[test]
fn unique_rectangle_type_3_retire_les_extras_du_reste_de_la_ligne() {
    let mut state = motif(
        &[
            (1, &RECT),
            (2, &RECT),
            (3, &[A, (0, 5), (0, 2)]),
            (4, &[C, (0, 5), (0, 2)]),
        ],
        &[
            (A, &[1, 2, 3]),
            (B, &[1, 2]),
            (C, &[1, 2, 4]),
            (D, &[1, 2]),
            ((0, 5), &[3, 4]),
        ],
    );
    assert_eq!(
        fires(&mut state, State::unique_rectangle, "unique_rectangle"),
        vec![(0, 2, 3), (0, 2, 4)]
    );
}

/// Type 4 : `ones` et `twos` sont les places de 1 et 2 hors du rectangle.
fn type_4(ones: &[Cell], twos: &[Cell]) -> State {
    motif(
        &[
            (1, &rect_plus(ones)),
            (2, &rect_plus(twos)),
            (3, &[A]),
            (4, &[C]),
        ],
        &[(A, &[1, 2, 3]), (B, &[1, 2]), (C, &[1, 2, 4]), (D, &[1, 2])],
    )
}

#[test]
fn unique_rectangle_type_4_demande_une_seule_unite_confinee() {
    let cases: [(&[Cell], &[Effect]); 4] = [
        (&[], &[(0, 0, 2), (0, 1, 2)]),
        (&[(2, 2)], &[(0, 0, 2), (0, 1, 2)]),
        (&[(0, 7)], &[(0, 0, 2), (0, 1, 2)]),
        (&[(0, 7), (2, 2)], &[(0, 0, 1), (0, 1, 1)]),
    ];
    for (ones, expected) in cases {
        let mut state = type_4(ones, &[]);
        assert_eq!(
            fires(&mut state, State::unique_rectangle, "unique_rectangle"),
            expected
        );
    }
    silent(
        type_4(&[(0, 7), (2, 2)], &[(0, 8), (2, 1)]),
        State::unique_rectangle,
    );
}

#[test]
fn unique_rectangle_muet_extras_differents_tiers_trop_charge_ou_valeur_libre() {
    let extra_2 = motif(
        &[
            (1, &rect_plus(&[(1, 1)])),
            (2, &rect_plus(&[(1, 1)])),
            (3, &[C, (2, 1), (7, 7)]),
            (4, &[D]),
        ],
        &[(A, &[1, 2]), (B, &[1, 2]), (C, &[1, 2, 3]), (D, &[1, 2, 4])],
    );
    let extra_5 = motif(
        &[
            (1, &RECT),
            (2, &RECT),
            (3, &[A, B, (1, 0), (2, 1)]),
            (4, &[C]),
        ],
        &[
            (A, &[1, 2, 3]),
            (B, &[1, 2, 3]),
            (C, &[1, 2, 4]),
            (D, &[1, 2]),
        ],
    );
    let third_cell = motif(
        &[
            (1, &rect_plus(&[(0, 8), (2, 2)])),
            (2, &rect_plus(&[(0, 8), (2, 2)])),
            (3, &[A, (0, 5), (0, 2)]),
            (4, &[C, (0, 5), (0, 2)]),
            (5, &[(0, 5)]),
        ],
        &[
            (A, &[1, 2, 3]),
            (B, &[1, 2]),
            (C, &[1, 2, 4]),
            (D, &[1, 2]),
            ((0, 5), &[3, 4, 5]),
        ],
    );
    let type_6 = motif(
        &[
            (1, &rect_plus(&[(0, 7)])),
            (2, &rect_plus(&[(0, 8)])),
            (3, &[B, C]),
        ],
        &[(A, &[1, 2]), (B, &[1, 2, 3]), (C, &[1, 2, 3]), (D, &[1, 2])],
    );
    for state in [extra_2, extra_5, third_cell, type_6] {
        silent(state, State::unique_rectangle);
    }
}

// Hidden Rectangle

/// (0,0) serré {1, 2} ; son diagonal (3,1) porte {1, 2, 3}.
fn hidden_motif(ones: &[Cell], twos: &[Cell]) -> State {
    motif(
        &[
            (1, &rect_plus(ones)),
            (2, &rect_plus(twos)),
            (3, &[D]),
            (4, &[B]),
            (5, &[C]),
        ],
        &[
            (A, &[1, 2]),
            (B, &[1, 2, 4]),
            (C, &[1, 2, 5]),
            (D, &[1, 2, 3]),
        ],
    )
}

#[test]
fn hidden_rectangle_retire_l_autre_valeur_sur_le_diagonal() {
    let cases: [(&[Cell], &[Cell], Effect); 3] = [
        (&[], &[], (3, 1, 2)),
        (&[(7, 1)], &[], (3, 1, 1)),
        (&[], &[(3, 7)], (3, 1, 2)),
    ];
    for (ones, twos, expected) in cases {
        let mut state = hidden_motif(ones, twos);
        assert_eq!(
            fires(&mut state, State::hidden_rectangle, "hidden_rectangle"),
            vec![expected]
        );
    }
}

#[test]
fn hidden_rectangle_muet_quand_les_deux_valeurs_s_echappent() {
    silent(hidden_motif(&[(7, 1)], &[(3, 7)]), State::hidden_rectangle);
}

// Avoidable Rectangle

/// Coins résolus par l'inférence ; `given_corner` fait de (0,0) un indice.
fn resolved(cells: &[(Cell, u8)], given_corner: bool) -> State {
    let mut state = blank();
    state.givens[0][0] = given_corner;
    for &((r, c), value) in cells {
        state.grid[r][c] = value;
        state.candidates[r][c] = 0;
    }
    state
}

fn type_1(cells: &[(Cell, u8)], given_corner: bool) -> State {
    let mut state = resolved(cells, given_corner);
    state.candidates[0][1] = mask(&[2, 5]);
    state
}

#[test]
fn avoidable_rectangle_type_1_retire_q_du_quatrieme_coin() {
    let corners = [(A, 1), (D, 1), (B, 2)];
    let mut state = type_1(&corners, false);
    assert_eq!(
        fires(
            &mut state,
            State::avoidable_rectangle,
            "avoidable_rectangle"
        ),
        vec![(0, 1, 2)]
    );
    silent(type_1(&corners, true), State::avoidable_rectangle);
    silent(
        type_1(&[(A, 1), (B, 2), (D, 3)], false),
        State::avoidable_rectangle,
    );
}

fn type_2(corner_c: &[u8], corner_d: &[u8], cells: &[(Cell, u8)], given_corner: bool) -> State {
    let mut state = resolved(cells, given_corner);
    keep_only(&mut state, 3, &[C, D, (2, 1), (7, 7)]);
    state.candidates[0][1] = mask(corner_c);
    state.candidates[3][1] = mask(corner_d);
    state
}

#[test]
fn avoidable_rectangle_type_2_retire_l_extra_commun() {
    let corners = [(A, 1), (B, 2)];
    let mut state = type_2(&[2, 3], &[1, 3], &corners, false);
    assert_eq!(
        fires(
            &mut state,
            State::avoidable_rectangle,
            "avoidable_rectangle"
        ),
        vec![(2, 1, 3)]
    );
    for state in [
        type_2(&[2, 3], &[1, 3, 4], &corners, false),
        type_2(&[3, 4], &[1, 3], &corners, false),
        type_2(&[2, 3], &[1, 3], &corners, true),
        type_2(&[1, 3], &[1, 3], &[(A, 1), (B, 1)], false),
    ] {
        silent(state, State::avoidable_rectangle);
    }
}

#[test]
fn les_regles_d_unicite_exigent_un_rectangle_sur_deux_blocs() {
    // un seul bloc, puis quatre blocs
    let rects: [[Cell; 4]; 2] = [
        [(0, 0), (1, 0), (0, 1), (1, 1)],
        [(0, 0), (3, 0), (0, 4), (3, 4)],
    ];
    for rect in rects {
        let [a, b, c, d] = rect;
        let unique = motif(
            &[(1, &rect), (2, &rect), (3, &[d, (7, 7)])],
            &[(a, &[1, 2]), (b, &[1, 2]), (c, &[1, 2]), (d, &[1, 2, 3])],
        );
        silent(unique, State::unique_rectangle);
        let hidden = motif(
            &[(1, &rect), (2, &rect), (3, &[d]), (4, &[b]), (5, &[c])],
            &[
                (a, &[1, 2]),
                (b, &[1, 2, 4]),
                (c, &[1, 2, 5]),
                (d, &[1, 2, 3]),
            ],
        );
        silent(hidden, State::hidden_rectangle);
        let mut avoidable = resolved(&[(a, 1), (d, 1), (b, 2)], false);
        avoidable.candidates[c.0][c.1] = mask(&[2, 5]);
        silent(avoidable, State::avoidable_rectangle);
    }
}

// BUG+1

/// Grille générée sous unicité, avant son 39e pas.
fn bug_witness() -> State {
    let mut state = State::parse(
        "058060200000021000030070500941000000000002000500010609600300000010000807400000030",
    )
    .expect("grille valide");
    for _ in 0..38 {
        state.next_step().expect("pas attendu");
    }
    state
}

fn first_bivalue(state: &State) -> Cell {
    (0..81)
        .map(|i| (i / 9, i % 9))
        .find(|&(r, c)| state.candidates[r][c].count_ones() == 2)
        .expect("case à deux valeurs")
}

#[test]
fn bug_plus_one_place_le_candidat_surnumeraire() {
    let mut state = bug_witness();
    let step = state.bug_plus_one().expect("BUG+1 attendu");
    assert_eq!(step.rule, "bug_plus_one");
    assert_eq!(step.placements, vec![(6, 8, 2)]);
}

#[test]
fn bug_plus_one_muet_avec_deux_triplets() {
    let mut state = bug_witness();
    let (r, c) = first_bivalue(&state);
    let outside = (1..=9)
        .find(|&v| state.candidates[r][c] & (1 << v) == 0)
        .expect("valeur absente");
    state.candidates[r][c] |= 1 << outside;
    silent(state, State::bug_plus_one);
}

#[test]
fn bug_plus_one_muet_si_les_comptes_d_unite_sont_faux() {
    let mut state = bug_witness();
    let (r, c) = first_bivalue(&state);
    state.candidates[r][c] = if state.candidates[r][c] == mask(&[8, 9]) {
        mask(&[1, 2])
    } else {
        mask(&[8, 9])
    };
    silent(state, State::bug_plus_one);
}

// Coloriage XOR

#[test]
fn xor_coloring_debloque_le_temoin_reel() {
    let mut state = State::parse(
        "...92......68.3...19..7...623..4.1....1...7....8.3..297...8..91...5.72......64...",
    )
    .expect("grille valide");
    // Seules les règles balayées avant le coloriage XOR sont appliquées.
    let mut steps = 0;
    while RULE_ORDER
        .iter()
        .take_while(|(name, _)| *name != "xor_coloring")
        .find_map(|(_, rule)| rule(&mut state))
        .is_some()
    {
        steps += 1;
    }
    assert_eq!(steps, 31);
    let mut expected = state.clone();
    expected.candidates[3][7] &= !(1 << 8);
    assert_eq!(
        fires(&mut state, State::xor_coloring, "xor_coloring"),
        vec![(3, 7, 8)]
    );
    assert_eq!(state, expected);
}

#[test]
fn xor_coloring_muet_sans_lien_ou_avec_un_lien_sans_cible() {
    silent(blank(), State::xor_coloring);
    let mut state = blank();
    state.candidates = [[0; 9]; 9];
    state.candidates[0][0] = mask(&[1, 2]);
    silent(state, State::xor_coloring);
}

// Chaîne alternée (AIC)

/// Candidats 3 à 9 partout, puis les 1 et 2 qui forment la chaîne.
fn aic_motif() -> State {
    let mut state = blank();
    for row in &mut state.candidates {
        row.fill(mask(&[3, 4, 5, 6, 7, 8, 9]));
    }
    for (r, c, value) in [
        (0, 0, 1),
        (0, 4, 1),
        (0, 4, 2),
        (4, 4, 2),
        (4, 1, 2),
        (1, 1, 1),
        (4, 7, 2),
        (2, 2, 1),
        (8, 1, 1),
    ] {
        state.candidates[r][c] |= 1 << value;
    }
    state.candidates[4][1] = mask(&[1, 2]);
    state
}

#[test]
fn aic_chaine_mixte_elimine_un_candidat() {
    // Les liens faibles intermédiaires ne sont pas tous des liens XOR.
    for rule in [State::x_chain as Rule, State::xy_chain, State::xor_coloring] {
        silent(aic_motif(), rule);
    }
    let mut state = aic_motif();
    let mut expected = state.clone();
    expected.candidates[1][1] &= !(1 << 1);
    let step = state.aic().expect("chaîne attendue");
    assert_eq!(step.rule, "aic");
    assert_eq!(
        step.premises,
        "chaîne (0,0)=1 (0,4)=1 (0,4)=2 (4,4)=2 (4,1)=2 (4,1)=1"
    );
    assert!(step.placements.is_empty());
    assert_eq!(step.eliminations, vec![(1, 1, 1)]);
    assert_eq!(state, expected);
}

#[test]
fn aic_troisieme_place_rompt_le_lien_fort() {
    let mut state = aic_motif();
    state.candidates[0][8] |= 1 << 1;
    state.aic();
    assert_ne!(state.candidates[1][1] & (1 << 1), 0);
}

#[test]
fn aic_grille_reelle_controlee_par_la_solution_unique() {
    let puzzle = include_str!("../../../Puzzles/Sudoku_top95.txt")
        .lines()
        .next()
        .expect("une grille");
    let solution = match solve_oracle(puzzle).expect("grille valide") {
        Oracle::Unique(solution) => Some(solution),
        _ => None,
    }
    .expect("solution unique attendue");
    let mut state = State::parse(puzzle).expect("grille valide");
    let step = state.aic().expect("chaîne attendue");
    assert!(!step.eliminations.is_empty());
    for (r, c, value) in step.eliminations {
        assert_ne!(solution[r][c], value);
    }
}

// Sue de Coq

fn sdc_motif() -> State {
    motif(
        &[],
        &[
            ((0, 0), &[1, 2, 3]),
            ((0, 1), &[2, 3, 4]),
            ((0, 5), &[1, 2]),
            ((1, 1), &[3, 4]),
        ],
    )
}

#[test]
fn sue_de_coq_elimine_ligne_et_bloc() {
    let mut state = sdc_motif();
    let step = state.sue_de_coq().expect("motif attendu");
    assert_eq!(
        step.premises,
        "intersection (0,0) (0,1) = [1, 2, 3, 4], ligne (0,5) = [1, 2], bloc (1,1) = [3, 4]"
    );
    let mut expected = Vec::new();
    for c in [3, 4, 6, 7, 8] {
        for v in [1, 2] {
            expected.push((0, c, v));
        }
    }
    for r in 1..=2 {
        for c in 0..3 {
            if (r, c) != (1, 1) {
                for v in [3, 4] {
                    expected.push((r, c, v));
                }
            }
        }
    }
    for v in 1..=4 {
        expected.push((0, 2, v));
    }
    expected.sort_unstable();
    assert_eq!(step.eliminations, expected);
    assert_eq!(state.candidates[0][5], mask(&[1, 2]));
    assert_eq!(state.candidates[1][1], mask(&[3, 4]));
}

#[test]
fn sue_de_coq_motifs_rompus_ne_modifient_rien() {
    for (r, c, values) in [
        (1, 1, &[1, 4][..]),
        (1, 1, &[3, 7]),
        (0, 5, &[7, 8]),
        (0, 1, &[1, 2, 3]),
    ] {
        let mut state = sdc_motif();
        state.candidates[r][c] = mask(values);
        silent(state, State::sue_de_coq);
    }
}

#[test]
fn sue_de_coq_top95_rang_30_verifie_et_rejoue() {
    let puzzle = include_str!("../../../Puzzles/Sudoku_top95.txt")
        .lines()
        .nth(30)
        .unwrap();
    let trace = inference_trace::Trace::solve(puzzle).unwrap();
    let steps: Vec<_> = trace
        .steps
        .iter()
        .filter(|s| s.rule == "sue_de_coq")
        .collect();
    assert_eq!(steps.len(), 1);
    assert_eq!(steps[0].premises, "intersection (6,0) (7,0) (8,0) = [2, 4, 5, 6, 8, 9], colonne (4,0) = [5, 9], bloc (7,1) (8,2) = [4, 6, 8]");
    assert_eq!(steps[0].eliminations, vec![(8, 1, 4), (8, 1, 6)]);
    assert!(trace.stalled && !trace.solved);
    assert!(inference_trace::verify_trace(&trace).unwrap().accepted);
    inference_trace::replay_trace(&trace).unwrap();
    let mut prematurely_stalled = trace.clone();
    assert_eq!(prematurely_stalled.steps.pop().unwrap().rule, "sue_de_coq");
    let error = inference_trace::replay_trace(&prematurely_stalled).unwrap_err();
    assert!(error.reason.contains("sue_de_coq"), "{error}");
}

// ALS-XZ

/// A = (0,0) (0,1) = {1,2,5}, B = (4,0) (4,4) = {1,5,7}. Le 1 est restreint
/// (colonne 0) ; (0,4) voit les trois places du 5.
fn als_motif() -> State {
    motif(
        &[],
        &[
            ((0, 0), &[1, 2, 5]),
            ((0, 1), &[2, 5]),
            ((4, 0), &[1, 7]),
            ((4, 4), &[5, 7]),
        ],
    )
}

#[test]
fn als_xz_elimine_z_des_seules_cases_qui_voient_tout() {
    // La case a trois candidats sort le motif des chaînes et des ailes.
    for rule in [
        State::naked_pair as Rule,
        State::naked_triple,
        State::x_chain,
        State::xy_wing,
        State::xyz_wing,
        State::xy_chain,
        State::xor_coloring,
        State::aic,
    ] {
        silent(als_motif(), rule);
    }
    let mut state = als_motif();
    let mut expected = state.clone();
    expected.candidates[0][4] &= !(1 << 5);
    let step = state.als_xz().expect("motif attendu");
    assert_eq!(step.rule, "als_xz");
    assert_eq!(
        step.premises,
        "ALS (0,0) (0,1) = [1, 2, 5] et ALS (4,0) (4,4) = [1, 5, 7], \
         candidat restreint 1 : 5 elimine"
    );
    assert!(step.placements.is_empty());
    // (4,1) voit (0,1) mais pas (0,0) : elle garde son 5.
    assert_eq!(step.eliminations, vec![(0, 4, 5)]);
    assert_eq!(state, expected);
}

#[test]
fn als_xz_candidat_commun_non_restreint_ne_modifie_rien() {
    let mut state = als_motif();
    // Un 1 de B que le 1 de A ne voit pas.
    state.candidates[4][4] = mask(&[1, 5, 7]);
    silent(state, State::als_xz);
}

#[test]
fn als_xz_grille_reelle_resolue_et_controlee_par_la_solution_unique() {
    // top95, rang 39 : les 31 règles antérieures s'arrêtent, ALS-XZ ferme.
    let puzzle = include_str!("../../../Puzzles/Sudoku_top95.txt")
        .lines()
        .nth(39)
        .expect("une grille");
    let Oracle::Unique(solution) = solve_oracle(puzzle).expect("grille valide") else {
        panic!("solution unique attendue");
    };
    let mut before = State::parse(puzzle).expect("grille valide");
    while RULE_ORDER
        .iter()
        .take_while(|(name, _)| *name != "als_xz")
        .find_map(|(_, rule)| rule(&mut before))
        .is_some()
    {}
    assert!(before.grid.iter().flatten().any(|&value| value == 0));
    let mut state = State::parse(puzzle).expect("grille valide");
    let steps = state.solve();
    assert_eq!(state.grid, solution);
    let used: Vec<_> = steps.iter().filter(|step| step.rule == "als_xz").collect();
    assert!(!used.is_empty());
    for step in used {
        for &(r, c, value) in &step.eliminations {
            assert_ne!(solution[r][c], value);
        }
    }
}
