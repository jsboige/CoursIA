use inference_trace::State;

fn empty() -> State {
    State::parse(&"0".repeat(81)).expect("grille vide valide")
}

fn keep_value(state: &mut State, value: u8, positions: &[(usize, usize)]) {
    for r in 0..9 {
        for c in 0..9 {
            if !positions.contains(&(r, c)) {
                state.candidates[r][c] &= !(1 << value);
            }
        }
    }
}

#[test]
fn finned_x_wing_elimine_dans_le_bloc_de_l_aileron() {
    let mut state = empty();
    keep_value(
        &mut state,
        7,
        &[(0, 0), (0, 1), (0, 2), (4, 0), (4, 1), (1, 0), (2, 1)],
    );
    let step = state.finned_x_wing().expect("motif attendu");
    assert_eq!(step.rule, "finned_x_wing");
    assert_eq!(step.eliminations, vec![(1, 0, 7), (2, 1, 7)]);
    assert_ne!(state.candidates[0][2] & (1 << 7), 0);
}

#[test]
fn finned_x_wing_trie_les_eliminations_par_ligne_et_colonne() {
    let mut state = empty();
    keep_value(
        &mut state,
        7,
        &[(0, 0), (0, 1), (0, 2), (4, 0), (4, 1), (2, 0), (1, 1)],
    );
    let step = state.finned_x_wing().expect("motif attendu");
    assert_eq!(step.eliminations, vec![(1, 1, 7), (2, 0, 7)]);
}

#[test]
fn finned_x_wing_explore_les_bases_colonnes() {
    let mut state = empty();
    keep_value(
        &mut state,
        6,
        &[
            (0, 0),
            (1, 0),
            (2, 0),
            (0, 4),
            (1, 4),
            (0, 1),
            (0, 2),
            (1, 1),
            (1, 2),
        ],
    );
    let step = state.finned_x_wing().expect("motif attendu");
    assert!(step.premises.contains("colonnes"));
    assert!(!step.eliminations.is_empty());
    assert!(step
        .eliminations
        .iter()
        .all(|&(r, c, v)| r / 3 == 0 && c / 3 == 0 && v == 6));
    assert_ne!(state.candidates[2][0] & (1 << 6), 0);
}

#[test]
fn finned_swordfish_elimine_dans_le_bloc_de_l_aileron() {
    let mut state = empty();
    keep_value(
        &mut state,
        5,
        &[
            (0, 1),
            (0, 2),
            (0, 3),
            (0, 4),
            (4, 1),
            (4, 2),
            (4, 3),
            (8, 1),
            (8, 2),
            (8, 3),
            (1, 3),
            (2, 3),
        ],
    );
    let step = state.finned_swordfish().expect("motif attendu");
    assert_eq!(step.eliminations, vec![(1, 3, 5), (2, 3, 5)]);
    assert_ne!(state.candidates[0][4] & (1 << 5), 0);
}

#[test]
fn poissons_a_ailerons_ne_jouent_pas_un_poisson_ordinaire() {
    let mut xwing = empty();
    keep_value(&mut xwing, 3, &[(0, 1), (0, 4), (5, 1), (5, 4), (2, 1)]);
    let before = xwing.clone();
    assert_eq!(xwing.finned_x_wing(), None);
    assert_eq!(xwing, before);
    assert!(xwing.x_wing().is_some());

    let mut swordfish = empty();
    keep_value(
        &mut swordfish,
        5,
        &[
            (0, 1),
            (0, 2),
            (0, 3),
            (4, 1),
            (4, 2),
            (4, 3),
            (8, 1),
            (8, 2),
            (8, 3),
            (1, 3),
            (2, 3),
        ],
    );
    let before = swordfish.clone();
    assert_eq!(swordfish.finned_swordfish(), None);
    assert_eq!(swordfish, before);
    assert!(swordfish.swordfish().is_some());
}

#[test]
fn finned_x_wing_refuse_aileron_sans_cible_dans_son_bloc() {
    let mut state = empty();
    keep_value(
        &mut state,
        5,
        &[(0, 0), (0, 1), (0, 6), (4, 0), (4, 1), (1, 0)],
    );
    let before = state.clone();
    assert_eq!(state.finned_x_wing(), None);
    assert_eq!(state, before);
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
fn paire_nue_elimine_dans_la_premiere_unite() {
    let mut state = empty();
    let pair = (1 << 2) | (1 << 7);
    state.candidates[0][0] = pair;
    state.candidates[0][1] = pair;
    let step = state.naked_pair().expect("paire nue attendue");
    assert_eq!(step.rule, "naked_pair");
    assert!(step.placements.is_empty());
    assert_eq!(step.eliminations.len(), 14);
    assert!(step.eliminations.contains(&(0, 2, 2)));
    assert!(step.eliminations.contains(&(0, 8, 7)));
    assert_eq!(state.candidates[0][0], pair);
    assert_eq!(state.candidates[0][1], pair);
    assert_eq!(state.candidates[1][0] & pair, pair);
    assert_eq!(step.grid_after, "0".repeat(81));
}

#[test]
fn paire_sans_elimination_ne_change_rien() {
    let mut state = empty();
    let pair = (1 << 2) | (1 << 7);
    state.candidates[0][0] = pair;
    state.candidates[0][1] = pair;
    for r in 0..9 {
        for c in 0..9 {
            if (r == 0 && c > 1) || (r > 0 && c < 2) || (r < 3 && c == 2) {
                state.candidates[r][c] &= !pair;
            }
        }
    }
    let before = state.clone();
    assert_eq!(state.naked_pair(), None);
    assert_eq!(state, before);
}

#[test]
fn trois_cases_identiques_ne_forment_pas_une_paire() {
    let mut state = empty();
    let pair = (1 << 2) | (1 << 7);
    for c in 0..3 {
        state.candidates[0][c] = pair;
    }
    let before = state.clone();
    assert_eq!(state.naked_pair(), None);
    assert_eq!(state, before);
}

#[test]
fn paire_cachee_restreint_les_deux_cases() {
    let mut state = empty();
    let pair = (1 << 2) | (1 << 7);
    for c in 2..9 {
        state.candidates[0][c] &= !pair;
    }
    let step = state.hidden_pair().expect("paire cachee attendue");
    assert_eq!(step.rule, "hidden_pair");
    assert_eq!(step.eliminations.len(), 14);
    assert_eq!(state.candidates[0][0], pair);
    assert_eq!(state.candidates[0][1], pair);
    assert!(step.placements.is_empty());
    assert_eq!(step.grid_after, "0".repeat(81));
}

#[test]
fn paire_cachee_non_confinee_ne_change_rien() {
    let mut state = empty();
    let before = state.clone();
    assert_eq!(state.hidden_pair(), None);
    assert_eq!(state, before);
}

#[test]
fn paire_cachee_sans_elimination_ne_change_rien() {
    let mut state = empty();
    let pair = (1 << 2) | (1 << 7);
    state.candidates[0][0] = pair;
    state.candidates[0][4] = pair;
    for c in 1..9 {
        if c != 4 {
            state.candidates[0][c] &= !pair;
        }
    }
    let before = state.clone();
    assert_eq!(state.hidden_pair(), None);
    assert_eq!(state, before);
}

#[test]
fn alignement_ligne_elimine_hors_bloc() {
    let mut state = empty();
    for r in 1..3 {
        for c in 0..3 {
            state.candidates[r][c] &= !(1 << 5);
        }
    }
    let step = state.pointing_pair().expect("alignement attendu");
    assert_eq!(step.rule, "pointing_pair");
    assert_eq!(
        step.eliminations,
        (3..9).map(|c| (0, c, 5)).collect::<Vec<_>>()
    );
    assert_ne!(state.candidates[0][0] & (1 << 5), 0);
}

#[test]
fn alignement_colonne_elimine_hors_bloc() {
    let mut state = empty();
    for r in 0..3 {
        for c in 1..3 {
            state.candidates[r][c] &= !(1 << 5);
        }
    }
    let step = state.pointing_pair().expect("alignement attendu");
    assert_eq!(
        step.eliminations,
        (3..9).map(|r| (r, 0, 5)).collect::<Vec<_>>()
    );
}

#[test]
fn sans_alignement_aucune_mutation() {
    let mut state = empty();
    let before = state.clone();
    assert_eq!(state.pointing_pair(), None);
    assert_eq!(state, before);
}

#[test]
fn x_wing_lignes_elimine_dans_les_colonnes() {
    let mut state = empty();
    for r in [1, 4] {
        for c in 0..9 {
            if c != 2 && c != 7 {
                state.candidates[r][c] &= !(1 << 5);
            }
        }
    }
    let step = state.x_wing().expect("x-wing lignes attendu");
    assert_eq!(step.rule, "x_wing");
    assert_eq!(step.eliminations.len(), 14);
    assert_eq!(step.eliminations[0], (0, 2, 5));
    assert_ne!(state.candidates[1][2] & (1 << 5), 0);
}

#[test]
fn x_wing_colonnes_elimine_dans_les_lignes() {
    let mut state = empty();
    for c in [1, 4] {
        for r in 0..9 {
            if r != 2 && r != 7 {
                state.candidates[r][c] &= !(1 << 5);
            }
        }
    }
    let step = state.x_wing().expect("x-wing colonnes attendu");
    assert_eq!(step.eliminations.len(), 14);
    assert_eq!(step.eliminations[0], (2, 0, 5));
    assert_ne!(state.candidates[2][1] & (1 << 5), 0);
}

#[test]
fn x_wing_sans_motif_ne_change_rien() {
    let mut state = empty();
    let before = state.clone();
    assert_eq!(state.x_wing(), None);
    assert_eq!(state, before);
}

fn mask(values: &[u8]) -> u16 {
    values.iter().fold(0, |acc, &v| acc | (1 << v))
}

#[test]
fn triplet_nu_elimine_son_union() {
    let mut state = empty();
    state.candidates[0][0] = mask(&[1, 2, 3]);
    state.candidates[0][1] = mask(&[1, 2]);
    state.candidates[0][2] = mask(&[2, 3]);
    state.candidates[0][4] = mask(&[1, 9]);
    let step = state.naked_triple().expect("triplet attendu");
    assert_eq!(step.rule, "naked_triple");
    assert!(step.eliminations.contains(&(0, 4, 1)));
    assert!(!step.eliminations.contains(&(0, 4, 9)));
    assert_eq!(state.candidates[0][4], mask(&[9]));
}

#[test]
fn triplet_nu_union_trop_grande_ne_change_rien() {
    let mut state = empty();
    state.candidates[0][0] = mask(&[1, 2, 3]);
    state.candidates[0][1] = mask(&[1, 2]);
    state.candidates[0][2] = mask(&[3, 4]);
    let before = state.clone();
    assert_eq!(state.naked_triple(), None);
    assert_eq!(state, before);
}

#[test]
fn quadruplet_nu_elimine_son_union() {
    let mut state = empty();
    state.candidates[0][0] = mask(&[1, 2, 3, 4]);
    state.candidates[0][1] = mask(&[1, 2]);
    state.candidates[0][2] = mask(&[3, 4]);
    state.candidates[0][3] = mask(&[2, 3]);
    state.candidates[0][5] = mask(&[4, 9]);
    let step = state.naked_quad().expect("quadruplet attendu");
    assert_eq!(step.rule, "naked_quad");
    assert!(step.eliminations.contains(&(0, 5, 4)));
    assert_eq!(state.candidates[0][5], mask(&[9]));
}

#[test]
fn quadruplet_nu_union_trop_grande_ne_change_rien() {
    let mut state = empty();
    state.candidates[0][0] = mask(&[1, 2, 3, 4]);
    state.candidates[0][1] = mask(&[1, 2]);
    state.candidates[0][2] = mask(&[3, 4]);
    state.candidates[0][3] = mask(&[2, 5]);
    state.candidates[0][5] = mask(&[4, 9]);
    let before = state.clone();
    assert_eq!(state.naked_quad(), None);
    assert_eq!(state, before);
}

#[test]
fn triplet_nu_colonne_preserve_les_autres_unites() {
    let mut state = empty();
    state.candidates[0][0] = mask(&[1, 2, 3]);
    state.candidates[1][0] = mask(&[1, 2]);
    state.candidates[3][0] = mask(&[2, 3]);
    let step = state.naked_triple().expect("triplet en colonne attendu");
    assert!(step.eliminations.contains(&(4, 0, 1)));
    assert!(!step.eliminations.contains(&(4, 1, 1)));
    assert_eq!(state.candidates[4][1] & (1 << 1), 1 << 1);
}

#[test]
fn triplet_nu_exclut_les_singles_de_la_combinaison() {
    let mut state = empty();
    state.candidates[0][0] = mask(&[5]);
    state.candidates[0][1] = mask(&[1, 2, 3]);
    state.candidates[0][2] = mask(&[1, 2]);
    state.candidates[0][3] = mask(&[2, 3]);
    state.candidates[0][4] = mask(&[1, 9]);
    let step = state.naked_triple().expect("triplet attendu");
    assert!(step.eliminations.contains(&(0, 4, 1)));
    assert_eq!(state.candidates[0][0], mask(&[5]));
}

#[test]
fn triplet_cache_restreint_les_trois_cases() {
    let mut state = empty();
    let selected = mask(&[7, 8, 9]);
    for c in 0..9 {
        state.candidates[0][c] &= !selected;
    }
    state.candidates[0][0] |= mask(&[7]);
    state.candidates[0][1] |= mask(&[8]);
    state.candidates[0][2] |= selected;
    let step = state.hidden_triple().expect("triplet cache attendu");
    assert_eq!(step.rule, "hidden_triple");
    assert_eq!(state.candidates[0][0], mask(&[7]));
    assert_eq!(state.candidates[0][1], mask(&[8]));
    assert_eq!(state.candidates[0][2], selected);
    let expected: Vec<_> = (0..3)
        .flat_map(|c| (1..=6).map(move |value| (0, c, value)))
        .collect();
    assert_eq!(step.eliminations, expected);
}

#[test]
fn quadruplet_cache_restreint_les_quatre_cases() {
    let mut state = empty();
    let selected = mask(&[6, 7, 8, 9]);
    for c in 0..9 {
        state.candidates[0][c] &= !selected;
    }
    for (c, values) in [
        (0, &[6, 7][..]),
        (1, &[8][..]),
        (2, &[6, 9][..]),
        (3, &[7, 8, 9][..]),
    ] {
        state.candidates[0][c] |= mask(values);
    }
    let step = state.hidden_quad().expect("quadruplet cache attendu");
    assert_eq!(step.rule, "hidden_quad");
    for (c, values) in [
        (0, &[6, 7][..]),
        (1, &[8][..]),
        (2, &[6, 9][..]),
        (3, &[7, 8, 9][..]),
    ] {
        assert_eq!(state.candidates[0][c], mask(values));
    }
}

#[test]
fn triplet_cache_en_colonne_respecte_l_ordre_des_cases() {
    let mut state = empty();
    let selected = mask(&[7, 8, 9]);
    for r in 0..9 {
        state.candidates[r][0] &= !selected;
    }
    state.candidates[0][0] |= mask(&[7]);
    state.candidates[3][0] |= mask(&[8]);
    state.candidates[6][0] |= selected;
    let step = state
        .hidden_triple()
        .expect("triplet cache en colonne attendu");
    let expected: Vec<_> = [0, 3, 6]
        .into_iter()
        .flat_map(|r| (1..=6).map(move |value| (r, 0, value)))
        .collect();
    assert_eq!(step.eliminations, expected);
}

#[test]
fn quadruplet_cache_sans_elimination_ne_change_rien() {
    let mut state = empty();
    for c in 0..9 {
        state.candidates[0][c] &= !mask(&[6, 7, 8, 9]);
    }
    for c in 0..4 {
        state.candidates[0][c] = mask(&[6, 7, 8, 9]);
    }
    let before = state.clone();
    assert_eq!(state.hidden_quad(), None);
    assert_eq!(state, before);
}

#[test]
fn tuples_caches_absents_ne_changent_pas_etat() {
    let mut state = empty();
    let before = state.clone();
    assert_eq!(state.hidden_triple(), None);
    assert_eq!(state.hidden_quad(), None);
    assert_eq!(state, before);
}

#[test]
fn claiming_colonne_elimine_dans_le_bloc_en_ordre() {
    let mut state = empty();
    for r in 0..9 {
        state.candidates[r][0] &= !(1 << 5);
    }
    state.candidates[0][0] |= 1 << 5;
    state.candidates[1][0] |= 1 << 5;
    let step = state.locked_claiming().expect("claiming attendu");
    assert_eq!(step.rule, "locked_claiming");
    assert_eq!(
        step.eliminations,
        vec![
            (0, 1, 5),
            (0, 2, 5),
            (1, 1, 5),
            (1, 2, 5),
            (2, 1, 5),
            (2, 2, 5)
        ]
    );
    assert!(step.placements.is_empty());
    assert_ne!(state.candidates[0][0] & (1 << 5), 0);
}

#[test]
fn claiming_ligne_elimine_seulement_hors_ligne() {
    let mut state = empty();
    for r in 0..9 {
        for c in 0..9 {
            state.candidates[r][c] &= !(1 << 5);
        }
    }
    for (r, c) in [(0, 0), (0, 2), (4, 0), (4, 2), (1, 1)] {
        state.candidates[r][c] |= 1 << 5;
    }
    let step = state.locked_claiming().expect("claiming attendu");
    assert_eq!(step.eliminations, vec![(1, 1, 5)]);
}

#[test]
fn claiming_sans_motif_productif_ne_change_rien() {
    let mut state = empty();
    for c in 0..9 {
        state.candidates[0][c] &= !(1 << 5);
    }
    state.candidates[0][0] |= 1 << 5;
    state.candidates[0][4] |= 1 << 5;
    let before = state.clone();
    assert_eq!(state.locked_claiming(), None);
    assert_eq!(state, before);
}

#[test]
fn claiming_position_unique_ne_change_rien() {
    let mut state = empty();
    for c in 1..9 {
        state.candidates[0][c] &= !(1 << 5);
    }
    let before = state.clone();
    assert_eq!(state.locked_claiming(), None);
    assert_eq!(state, before);
}

#[test]
fn claiming_confine_sans_elimination_ne_change_rien() {
    let mut state = empty();
    for r in 0..9 {
        for c in 0..9 {
            state.candidates[r][c] &= !(1 << 5);
        }
    }
    state.candidates[0][0] |= 1 << 5;
    state.candidates[0][1] |= 1 << 5;
    let before = state.clone();
    assert_eq!(state.locked_claiming(), None);
    assert_eq!(state, before);
}

#[test]
fn swordfish_lignes_elimine_sur_les_trois_colonnes() {
    let mut state = empty();
    for r in [1, 4, 7] {
        for c in 0..9 {
            if ![2, 5, 8].contains(&c) {
                state.candidates[r][c] &= !(1 << 5);
            }
        }
    }
    let step = state.swordfish().expect("swordfish attendu");
    assert_eq!(step.rule, "swordfish");
    assert_eq!(step.eliminations.len(), 18);
    assert_eq!(step.eliminations[0], (0, 2, 5));
    assert_ne!(state.candidates[1][2] & (1 << 5), 0);
}

#[test]
fn jellyfish_colonnes_elimine_sur_les_quatre_lignes() {
    let mut state = empty();
    for c in [0, 2, 4, 6] {
        for r in 0..9 {
            if ![1, 3, 5, 7].contains(&r) {
                state.candidates[r][c] &= !(1 << 5);
            }
        }
    }
    let step = state.jellyfish().expect("jellyfish attendu");
    assert_eq!(step.rule, "jellyfish");
    assert_eq!(step.eliminations.len(), 20);
    assert_eq!(step.eliminations[0], (1, 1, 5));
    assert_ne!(state.candidates[1][0] & (1 << 5), 0);
}

#[test]
fn swordfish_colonnes_accepte_des_couvertures_partielles() {
    let mut state = empty();
    for (c, allowed) in [(0, [1, 4]), (3, [4, 7]), (6, [1, 7])] {
        for r in 0..9 {
            if !allowed.contains(&r) {
                state.candidates[r][c] &= !(1 << 5);
            }
        }
    }
    let step = state.swordfish().expect("swordfish attendu");
    assert_eq!(step.eliminations.len(), 18);
    assert_eq!(step.eliminations[0], (1, 1, 5));
    assert_ne!(state.candidates[1][0] & (1 << 5), 0);
}

#[test]
fn jellyfish_lignes_accepte_des_couvertures_partielles() {
    let mut state = empty();
    for (r, allowed) in [(0, [1, 3]), (2, [3, 5]), (4, [5, 7]), (6, [1, 7])] {
        for c in 0..9 {
            if !allowed.contains(&c) {
                state.candidates[r][c] &= !(1 << 5);
            }
        }
    }
    let step = state.jellyfish().expect("jellyfish attendu");
    assert_eq!(step.eliminations.len(), 20);
    assert_eq!(step.eliminations[0], (1, 1, 5));
    assert_ne!(state.candidates[0][1] & (1 << 5), 0);
}

#[test]
fn fish_ignore_les_bases_uniques_et_les_motifs_non_productifs() {
    let mut state = empty();
    for r in [1, 4, 7] {
        for c in 0..9 {
            if c != 2 {
                state.candidates[r][c] &= !(1 << 5);
            }
        }
    }
    let before = state.clone();
    assert_eq!(state.swordfish(), None);
    assert_eq!(state.jellyfish(), None);
    assert_eq!(state, before);
}

#[test]
fn swordfish_sans_cible_ne_change_rien() {
    let mut state = empty();
    for r in 0..9 {
        for c in 0..9 {
            state.candidates[r][c] &= !(1 << 5);
        }
    }
    for r in [1, 4, 7] {
        for c in [2, 5, 8] {
            state.candidates[r][c] |= 1 << 5;
        }
    }
    let before = state.clone();
    assert_eq!(state.swordfish(), None);
    assert_eq!(state, before);
}

#[test]
fn format_invalide_est_refuse() {
    assert!(State::parse("0").is_err());
    assert!(State::parse(&format!("{}x", "0".repeat(80))).is_err());
}
