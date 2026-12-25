//! Règles d'inférence Sudoku, sans recherche.
//!
//! Ce module couvre les singles, les tuples nus et cachés jusqu'à quatre valeurs,
//! le pointing pair, le locked claiming et les poissons (X-Wing, Swordfish,
//! Jellyfish, avec ou sans ailerons). Les motifs à liens forts et les ailes sont
//! dans `motifs`, les chaînes et coloriages dans `chaines`, les ensembles presque
//! verrouillés (ALS-XZ) dans `als`, les règles d'unicité dans `unicite`. La vérification contre la solution unique et le rejeu strict
//! d'une trace sont dans `verification`.

mod als;
mod chaines;
mod motifs;
mod unicite;
mod verification;

pub use verification::{
    replay_trace, solve_oracle, verify_trace, Oracle, ReplayError, StepVerdict, Trace, TraceVerdict,
};

const ALL: u16 = 0x03fe;

/// Une modification de valeur ou de candidat, indexée à partir de zéro.
pub type Effect = (usize, usize, u8);

/// Résultat d'une seule application de règle.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Step {
    pub index: usize,
    pub rule: &'static str,
    pub premises: String,
    pub placements: Vec<Effect>,
    pub eliminations: Vec<Effect>,
    pub grid_after: String,
}

/// État d'inférence : une grille et les masques de candidats associés.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct State {
    pub grid: [[u8; 9]; 9],
    pub candidates: [[u16; 9]; 9],
    /// Cases qui étaient des indices de la grille d'origine.
    pub givens: [[bool; 9]; 9],
}

impl State {
    /// Lit 81 chiffres ou points, en ignorant espaces et sauts de ligne.
    pub fn parse(puzzle: &str) -> Result<Self, &'static str> {
        let chars: Vec<char> = puzzle.chars().filter(|c| *c != ' ' && *c != '\n').collect();
        if chars.len() != 81 {
            return Err("81 caracteres attendus");
        }
        let mut grid = [[0; 9]; 9];
        for (i, ch) in chars.into_iter().enumerate() {
            grid[i / 9][i % 9] = match ch {
                '.' | '0' => 0,
                '1'..='9' => ch as u8 - b'0',
                _ => return Err("caractere de grille invalide"),
            };
        }
        let mut candidates = [[0; 9]; 9];
        for r in 0..9 {
            for c in 0..9 {
                if grid[r][c] == 0 {
                    let mut mask = ALL;
                    for pr in 0..9 {
                        for pc in 0..9 {
                            if peers(r, c, pr, pc) {
                                mask &= !(1 << grid[pr][pc]);
                            }
                        }
                    }
                    candidates[r][c] = mask;
                }
            }
        }
        let givens = grid.map(|row| row.map(|value| value != 0));
        Ok(Self {
            grid,
            candidates,
            givens,
        })
    }

    /// Première case à candidat unique dans l'ordre ligne-colonne.
    pub fn naked_single(&mut self) -> Option<Step> {
        for r in 0..9 {
            for c in 0..9 {
                let mask = self.candidates[r][c];
                if self.grid[r][c] == 0 && mask.count_ones() == 1 && mask & ALL == mask {
                    let v = mask.trailing_zeros() as u8;
                    return Some(self.place(
                        r,
                        c,
                        v,
                        "naked_single",
                        format!("case ({r},{c}) n'a qu'un candidat : {v}"),
                    ));
                }
            }
        }
        None
    }

    /// Première valeur unique dans une ligne, colonne, puis un bloc.
    pub fn hidden_single(&mut self) -> Option<Step> {
        for unit in 0..27 {
            for v in 1..=9 {
                let mut spot = None;
                let mut count = 0;
                for i in 0..9 {
                    let (r, c) = unit_cell(unit, i);
                    if self.grid[r][c] == 0 && self.candidates[r][c] & (1 << v) != 0 {
                        count += 1;
                        spot = Some((r, c));
                    }
                }
                if count == 1 {
                    if let Some((r, c)) = spot {
                        return Some(self.place(
                            r,
                            c,
                            v,
                            "hidden_single",
                            format!("valeur {v} n'apparait qu'en ({r},{c}) dans son unite"),
                        ));
                    }
                }
            }
        }
        None
    }

    /// Élimine les candidats d'une paire nue dans la première unité concernée.
    pub fn naked_pair(&mut self) -> Option<Step> {
        for unit in 0..27 {
            for i in 0..9 {
                let (r1, c1) = unit_cell(unit, i);
                let mask = self.candidates[r1][c1];
                if self.grid[r1][c1] != 0 || mask.count_ones() != 2 || mask & ALL != mask {
                    continue;
                }
                let occurrences = (0..9)
                    .map(|k| unit_cell(unit, k))
                    .filter(|&(r, c)| self.grid[r][c] == 0 && self.candidates[r][c] == mask)
                    .count();
                if occurrences != 2 {
                    continue;
                }
                for j in i + 1..9 {
                    let (r2, c2) = unit_cell(unit, j);
                    if self.grid[r2][c2] != 0 || self.candidates[r2][c2] != mask {
                        continue;
                    }
                    let mut eliminations = Vec::new();
                    for k in 0..9 {
                        if k == i || k == j {
                            continue;
                        }
                        let (r, c) = unit_cell(unit, k);
                        if self.grid[r][c] != 0 {
                            continue;
                        }
                        for value in 1..=9 {
                            let bit = 1 << value;
                            if mask & bit != 0 && self.candidates[r][c] & bit != 0 {
                                self.candidates[r][c] &= !bit;
                                eliminations.push((r, c, value));
                            }
                        }
                    }
                    if !eliminations.is_empty() {
                        let grid_after = self
                            .grid
                            .iter()
                            .flatten()
                            .map(|v| char::from(b'0' + *v))
                            .collect();
                        return Some(Step {
                            index: 0,
                            rule: "naked_pair",
                            premises: format!("({r1},{c1}) et ({r2},{c2}) partagent une paire nue"),
                            placements: Vec::new(),
                            eliminations,
                            grid_after,
                        });
                    }
                }
            }
        }
        None
    }

    /// Élimine les candidats d'un triplet nu.
    pub fn naked_triple(&mut self) -> Option<Step> {
        self.naked_tuple(3, "naked_triple")
    }

    /// Élimine les candidats d'un quadruplet nu.
    pub fn naked_quad(&mut self) -> Option<Step> {
        self.naked_tuple(4, "naked_quad")
    }

    fn naked_tuple(&mut self, n: usize, rule: &'static str) -> Option<Step> {
        for unit in 0..27 {
            let empty: Vec<_> = (0..9)
                .map(|i| unit_cell(unit, i))
                .filter(|&(r, c)| self.grid[r][c] == 0)
                .collect();
            let eligible: Vec<_> = empty
                .iter()
                .copied()
                .filter(|&(r, c)| {
                    let mask = self.candidates[r][c];
                    mask & ALL == mask && (2..=n as u32).contains(&mask.count_ones())
                })
                .collect();
            if eligible.len() < n {
                continue;
            }
            let mut indices: Vec<usize> = (0..n).collect();
            loop {
                let selected: Vec<_> = indices.iter().map(|&i| eligible[i]).collect();
                let mask = selected
                    .iter()
                    .fold(0, |acc, &(r, c)| acc | self.candidates[r][c]);
                if mask.count_ones() == n as u32 {
                    let mut eliminations = Vec::new();
                    for &(r, c) in &empty {
                        if selected.contains(&(r, c)) {
                            continue;
                        }
                        for value in 1..=9 {
                            let bit = 1 << value;
                            if mask & bit != 0 && self.candidates[r][c] & bit != 0 {
                                self.candidates[r][c] &= !bit;
                                eliminations.push((r, c, value));
                            }
                        }
                    }
                    if !eliminations.is_empty() {
                        return Some(Step {
                            index: 0,
                            rule,
                            premises: format!("cases {selected:?}, tuple nu d'ordre {n}"),
                            placements: Vec::new(),
                            eliminations,
                            grid_after: self
                                .grid
                                .iter()
                                .flatten()
                                .map(|v| char::from(b'0' + *v))
                                .collect(),
                        });
                    }
                }
                let Some(pos) = (0..n).rev().find(|&i| indices[i] < eligible.len() - n + i) else {
                    break;
                };
                indices[pos] += 1;
                for i in pos + 1..n {
                    indices[i] = indices[i - 1] + 1;
                }
            }
        }
        None
    }

    /// Restreint deux cases aux deux valeurs confinées dans une unité.
    pub fn hidden_pair(&mut self) -> Option<Step> {
        for unit in 0..27 {
            for first in 1..=8 {
                for second in first + 1..=9 {
                    let pair = (1 << first) | (1 << second);
                    let mut spots = Vec::new();
                    let mut found = 0;
                    for i in 0..9 {
                        let (r, c) = unit_cell(unit, i);
                        if self.grid[r][c] == 0 && self.candidates[r][c] & pair != 0 {
                            found |= self.candidates[r][c] & pair;
                            spots.push((r, c));
                        }
                    }
                    if spots.len() != 2 || found != pair {
                        continue;
                    }
                    spots.sort_unstable();
                    let mut eliminations = Vec::new();
                    for &(r, c) in &spots {
                        for value in 1..=9 {
                            let bit = 1 << value;
                            if pair & bit == 0 && self.candidates[r][c] & bit != 0 {
                                self.candidates[r][c] &= !bit;
                                eliminations.push((r, c, value));
                            }
                        }
                    }
                    if !eliminations.is_empty() {
                        return Some(Step {
                            index: 0,
                            rule: "hidden_pair",
                            premises: format!("valeurs {first} et {second} confinees a {spots:?}"),
                            placements: Vec::new(),
                            eliminations,
                            grid_after: self
                                .grid
                                .iter()
                                .flatten()
                                .map(|v| char::from(b'0' + *v))
                                .collect(),
                        });
                    }
                }
            }
        }
        None
    }

    /// Restreint les cases d'un triplet caché à ses trois valeurs.
    pub fn hidden_triple(&mut self) -> Option<Step> {
        self.hidden_tuple(3, "hidden_triple")
    }

    /// Restreint les cases d'un quadruplet caché à ses quatre valeurs.
    pub fn hidden_quad(&mut self) -> Option<Step> {
        self.hidden_tuple(4, "hidden_quad")
    }

    fn hidden_tuple(&mut self, n: usize, rule: &'static str) -> Option<Step> {
        for unit in 0..27 {
            let digits: Vec<u8> = (1..=9)
                .filter(|&value| {
                    (0..9).any(|i| {
                        let (r, c) = unit_cell(unit, i);
                        self.grid[r][c] == 0 && self.candidates[r][c] & (1 << value) != 0
                    })
                })
                .collect();
            if digits.len() < n {
                continue;
            }
            let mut indices: Vec<usize> = (0..n).collect();
            loop {
                let selected: Vec<u8> = indices.iter().map(|&i| digits[i]).collect();
                let mask = selected.iter().fold(0u16, |acc, &v| acc | (1 << v));
                let mut spots: Vec<_> = (0..9)
                    .map(|i| unit_cell(unit, i))
                    .filter(|&(r, c)| self.grid[r][c] == 0 && self.candidates[r][c] & mask != 0)
                    .collect();
                if spots.len() == n {
                    spots.sort_unstable();
                    let mut eliminations = Vec::new();
                    for &(r, c) in &spots {
                        for value in 1..=9 {
                            let bit = 1 << value;
                            if mask & bit == 0 && self.candidates[r][c] & bit != 0 {
                                self.candidates[r][c] &= !bit;
                                eliminations.push((r, c, value));
                            }
                        }
                    }
                    if !eliminations.is_empty() {
                        return Some(Step {
                            index: 0,
                            rule,
                            premises: format!("valeurs {selected:?} confinees a {spots:?}, tuple cache d'ordre {n}"),
                            placements: Vec::new(),
                            eliminations,
                            grid_after: self.grid.iter().flatten().map(|v| char::from(b'0' + *v)).collect(),
                        });
                    }
                }
                let Some(pos) = (0..n).rev().find(|&i| indices[i] < digits.len() - n + i) else {
                    break;
                };
                indices[pos] += 1;
                for i in pos + 1..n {
                    indices[i] = indices[i - 1] + 1;
                }
            }
        }
        None
    }

    /// Recherche un X-Wing, d'abord par lignes puis par colonnes.
    pub fn x_wing(&mut self) -> Option<Step> {
        for rows in [true, false] {
            for value in 1..=9 {
                let bit = 1 << value;
                let mut units = Vec::new();
                for base in 0..9 {
                    let spots: Vec<usize> = (0..9)
                        .filter(|&other| {
                            let (r, c) = if rows { (base, other) } else { (other, base) };
                            self.grid[r][c] == 0 && self.candidates[r][c] & bit != 0
                        })
                        .collect();
                    if spots.len() == 2 {
                        units.push((base, spots));
                    }
                }
                for i in 0..units.len() {
                    for j in i + 1..units.len() {
                        let (first, ref spots) = units[i];
                        let (second, ref other_spots) = units[j];
                        if spots != other_spots {
                            continue;
                        }
                        let mut eliminations = Vec::new();
                        for &cover in spots {
                            for base in 0..9 {
                                if base == first || base == second {
                                    continue;
                                }
                                let (r, c) = if rows { (base, cover) } else { (cover, base) };
                                if self.grid[r][c] == 0 && self.candidates[r][c] & bit != 0 {
                                    self.candidates[r][c] &= !bit;
                                    eliminations.push((r, c, value));
                                }
                            }
                        }
                        if !eliminations.is_empty() {
                            return Some(Step {
                                index: 0,
                                rule: "x_wing",
                                premises: format!(
                                    "valeur {value}, bases {first},{second} : {spots:?}"
                                ),
                                placements: Vec::new(),
                                eliminations,
                                grid_after: self
                                    .grid
                                    .iter()
                                    .flatten()
                                    .map(|v| char::from(b'0' + *v))
                                    .collect(),
                            });
                        }
                    }
                }
            }
        }
        None
    }

    /// Recherche un Swordfish par lignes, puis par colonnes.
    pub fn swordfish(&mut self) -> Option<Step> {
        self.fish(3, "swordfish")
    }

    /// Recherche un Jellyfish par lignes, puis par colonnes.
    pub fn jellyfish(&mut self) -> Option<Step> {
        self.fish(4, "jellyfish")
    }

    fn fish(&mut self, n: usize, rule: &'static str) -> Option<Step> {
        for rows in [true, false] {
            for value in 1..=9 {
                let bit = 1 << value;
                let bases: Vec<(usize, u16)> = (0..9)
                    .filter_map(|base| {
                        let mask = (0..9).fold(0u16, |acc, cover| {
                            let (r, c) = if rows { (base, cover) } else { (cover, base) };
                            if self.grid[r][c] == 0 && self.candidates[r][c] & bit != 0 {
                                acc | (1 << cover)
                            } else {
                                acc
                            }
                        });
                        (2..=n as u32)
                            .contains(&mask.count_ones())
                            .then_some((base, mask))
                    })
                    .collect();
                if bases.len() < n {
                    continue;
                }
                let mut indices: Vec<usize> = (0..n).collect();
                loop {
                    let selected: Vec<usize> = indices.iter().map(|&i| bases[i].0).collect();
                    let covers = indices.iter().fold(0u16, |acc, &i| acc | bases[i].1);
                    if covers.count_ones() == n as u32 {
                        let mut eliminations = Vec::new();
                        for cover in 0..9 {
                            if covers & (1 << cover) == 0 {
                                continue;
                            }
                            for base in 0..9 {
                                if selected.contains(&base) {
                                    continue;
                                }
                                let (r, c) = if rows { (base, cover) } else { (cover, base) };
                                if self.grid[r][c] == 0 && self.candidates[r][c] & bit != 0 {
                                    self.candidates[r][c] &= !bit;
                                    eliminations.push((r, c, value));
                                }
                            }
                        }
                        if !eliminations.is_empty() {
                            return Some(Step {
                                index: 0,
                                rule,
                                premises: format!(
                                    "valeur {value}, bases {selected:?}, couverture {covers:#x}"
                                ),
                                placements: Vec::new(),
                                eliminations,
                                grid_after: self
                                    .grid
                                    .iter()
                                    .flatten()
                                    .map(|v| char::from(b'0' + *v))
                                    .collect(),
                            });
                        }
                    }
                    let Some(pos) = (0..n).rev().find(|&i| indices[i] < bases.len() - n + i) else {
                        break;
                    };
                    indices[pos] += 1;
                    for i in pos + 1..n {
                        indices[i] = indices[i - 1] + 1;
                    }
                }
            }
        }
        None
    }

    /// Recherche un X-Wing à ailerons, par lignes puis par colonnes.
    pub fn finned_x_wing(&mut self) -> Option<Step> {
        self.finned_fish(2, "finned_x_wing")
    }

    /// Recherche un Swordfish à ailerons, par lignes puis par colonnes.
    pub fn finned_swordfish(&mut self) -> Option<Step> {
        self.finned_fish(3, "finned_swordfish")
    }

    fn finned_fish(&mut self, n: usize, rule: &'static str) -> Option<Step> {
        // L'ordre lexicographique reproduit itertools.combinations du Python.
        fn combinations(items: &[usize], n: usize) -> Vec<Vec<usize>> {
            fn visit(
                items: &[usize],
                n: usize,
                start: usize,
                current: &mut Vec<usize>,
                out: &mut Vec<Vec<usize>>,
            ) {
                if current.len() == n {
                    out.push(current.clone());
                    return;
                }
                for i in start..items.len() {
                    current.push(items[i]);
                    visit(items, n, i + 1, current, out);
                    current.pop();
                }
            }
            let mut out = Vec::new();
            visit(items, n, 0, &mut Vec::new(), &mut out);
            out
        }
        for rows in [true, false] {
            for value in 1..=9 {
                let bit = 1 << value;
                let bases: Vec<usize> = (0..9)
                    .filter(|&base| {
                        let count = (0..9)
                            .filter(|&cover| {
                                let (r, c) = if rows { (base, cover) } else { (cover, base) };
                                self.grid[r][c] == 0 && self.candidates[r][c] & bit != 0
                            })
                            .count();
                        (2..=n + 3).contains(&count)
                    })
                    .collect();
                for selected in combinations(&bases, n) {
                    let mut positions = Vec::new();
                    for &base in &selected {
                        for cover in 0..9 {
                            let (r, c) = if rows { (base, cover) } else { (cover, base) };
                            if self.grid[r][c] == 0 && self.candidates[r][c] & bit != 0 {
                                positions.push((r, c));
                            }
                        }
                    }
                    for br in 0..3 {
                        for bc in 0..3 {
                            let mut needed = 0u16;
                            let mut in_box = 0u16;
                            let mut box_positions = Vec::new();
                            for &(r, c) in &positions {
                                let cover = if rows { c } else { r };
                                if (r / 3, c / 3) == (br, bc) {
                                    in_box |= 1 << cover;
                                    box_positions.push((r, c));
                                } else {
                                    needed |= 1 << cover;
                                }
                            }
                            let count = needed.count_ones() as usize;
                            if box_positions.is_empty() || count > n {
                                continue;
                            }
                            let pool: Vec<usize> = (0..9)
                                .filter(|&k| in_box & !needed & (1 << k) != 0)
                                .collect();
                            for extra in combinations(&pool, n - count) {
                                let covers = extra.iter().fold(needed, |mask, &k| mask | (1 << k));
                                let fins = box_positions
                                    .iter()
                                    .filter(|&&(r, c)| {
                                        let cover = if rows { c } else { r };
                                        covers & (1 << cover) == 0
                                    })
                                    .count();
                                if !(1..=3).contains(&fins) {
                                    continue;
                                }
                                let mut eliminations = Vec::new();
                                for cover in 0..9 {
                                    if covers & (1 << cover) == 0 {
                                        continue;
                                    }
                                    for other in 0..9 {
                                        let (r, c) =
                                            if rows { (other, cover) } else { (cover, other) };
                                        if (r / 3, c / 3) != (br, bc) || positions.contains(&(r, c))
                                        {
                                            continue;
                                        }
                                        if self.grid[r][c] == 0 && self.candidates[r][c] & bit != 0
                                        {
                                            self.candidates[r][c] &= !bit;
                                            eliminations.push((r, c, value));
                                        }
                                    }
                                }
                                if !eliminations.is_empty() {
                                    eliminations.sort_unstable();
                                    return Some(Step {
                                        index: 0, rule,
                                        premises: format!("valeur {value}, bases {} {selected:?}, couverture {covers:#x}, bloc ({br},{bc})", if rows { "lignes" } else { "colonnes" }),
                                        placements: Vec::new(), eliminations,
                                        grid_after: self.grid.iter().flatten().map(|v| char::from(b'0' + *v)).collect(),
                                    });
                                }
                            }
                        }
                    }
                }
            }
        }
        None
    }

    /// Élimine une valeur alignée dans un bloc du reste de sa ligne ou colonne.
    pub fn pointing_pair(&mut self) -> Option<Step> {
        for br in 0..3 {
            for bc in 0..3 {
                for value in 1..=9 {
                    let bit = 1 << value;
                    let mut spots = Vec::new();
                    for i in 0..3 {
                        for j in 0..3 {
                            let (r, c) = (3 * br + i, 3 * bc + j);
                            if self.grid[r][c] == 0 && self.candidates[r][c] & bit != 0 {
                                spots.push((r, c));
                            }
                        }
                    }
                    if spots.len() < 2 {
                        continue;
                    }
                    let same_row = spots.iter().all(|&(r, _)| r == spots[0].0);
                    let same_col = spots.iter().all(|&(_, c)| c == spots[0].1);
                    let mut eliminations = Vec::new();
                    for i in 0..9 {
                        let target = if same_row && i / 3 != bc {
                            Some((spots[0].0, i))
                        } else if !same_row && same_col && i / 3 != br {
                            Some((i, spots[0].1))
                        } else {
                            None
                        };
                        if let Some((r, c)) = target {
                            if self.grid[r][c] == 0 && self.candidates[r][c] & bit != 0 {
                                self.candidates[r][c] &= !bit;
                                eliminations.push((r, c, value));
                            }
                        }
                    }
                    if !eliminations.is_empty() {
                        return Some(Step {
                            index: 0,
                            rule: "pointing_pair",
                            premises: format!("valeur {value} alignee dans le bloc ({br},{bc})"),
                            placements: Vec::new(),
                            eliminations,
                            grid_after: self
                                .grid
                                .iter()
                                .flatten()
                                .map(|v| char::from(b'0' + *v))
                                .collect(),
                        });
                    }
                }
            }
        }
        None
    }

    /// Élimine du bloc une valeur confinée à une ligne ou à une colonne.
    pub fn locked_claiming(&mut self) -> Option<Step> {
        for unit in 0..18 {
            for value in 1..=9 {
                let bit = 1 << value;
                let spots: Vec<_> = (0..9)
                    .map(|i| unit_cell(unit, i))
                    .filter(|&(r, c)| self.grid[r][c] == 0 && self.candidates[r][c] & bit != 0)
                    .collect();
                if spots.len() < 2 {
                    continue;
                }
                let (br, bc) = (spots[0].0 / 3, spots[0].1 / 3);
                if !spots.iter().all(|&(r, c)| (r / 3, c / 3) == (br, bc)) {
                    continue;
                }
                let mut eliminations = Vec::new();
                for r in 3 * br..3 * br + 3 {
                    for c in 3 * bc..3 * bc + 3 {
                        if !spots.contains(&(r, c))
                            && self.grid[r][c] == 0
                            && self.candidates[r][c] & bit != 0
                        {
                            self.candidates[r][c] &= !bit;
                            eliminations.push((r, c, value));
                        }
                    }
                }
                if !eliminations.is_empty() {
                    let (kind, idx) = if unit < 9 {
                        ("ligne", unit)
                    } else {
                        ("colonne", unit - 9)
                    };
                    return Some(Step {
                        index: 0,
                        rule: "locked_claiming",
                        premises: format!(
                            "valeur {value} de la {kind} {idx} confinee au bloc ({br},{bc})"
                        ),
                        placements: Vec::new(),
                        eliminations,
                        grid_after: self
                            .grid
                            .iter()
                            .flatten()
                            .map(|v| char::from(b'0' + *v))
                            .collect(),
                    });
                }
            }
        }
        None
    }

    fn place(
        &mut self,
        r: usize,
        c: usize,
        value: u8,
        rule: &'static str,
        premises: String,
    ) -> Step {
        self.grid[r][c] = value;
        self.candidates[r][c] = 0;
        let mut eliminations = Vec::new();
        for pr in 0..9 {
            for pc in 0..9 {
                let bit = 1 << value;
                if peers(r, c, pr, pc)
                    && self.grid[pr][pc] == 0
                    && self.candidates[pr][pc] & bit != 0
                {
                    self.candidates[pr][pc] &= !bit;
                    eliminations.push((pr, pc, value));
                }
            }
        }
        let grid_after = self
            .grid
            .iter()
            .flatten()
            .map(|v| char::from(b'0' + *v))
            .collect();
        Step {
            index: 0,
            rule,
            premises,
            placements: vec![(r, c, value)],
            eliminations,
            grid_after,
        }
    }
}

const fn peers(r: usize, c: usize, pr: usize, pc: usize) -> bool {
    (r != pr || c != pc) && (r == pr || c == pc || (r / 3 == pr / 3 && c / 3 == pc / 3))
}

fn unit_cell(unit: usize, i: usize) -> (usize, usize) {
    match unit {
        0..=8 => (unit, i),
        9..=17 => (i, unit - 9),
        _ => {
            let block = unit - 18;
            (3 * (block / 3) + i / 3, 3 * (block % 3) + i % 3)
        }
    }
}

// Ensembles de cases : un bit par case `9 * ligne + colonne`. L'ordre croissant
// des bits est l'ordre ligne-colonne.

/// Cases vues par chaque case.
const PEERS: [u128; 81] = {
    let mut table = [0u128; 81];
    let mut cell = 0;
    while cell < 81 {
        let mut other = 0;
        while other < 81 {
            if peers(cell / 9, cell % 9, other / 9, other % 9) {
                table[cell] |= 1 << other;
            }
            other += 1;
        }
        cell += 1;
    }
    table
};

/// Les 27 unités : lignes (0 à 8), colonnes (9 à 17), blocs (18 à 26).
const UNITS: [u128; 27] = {
    let mut table = [0u128; 27];
    let mut cell = 0;
    while cell < 81 {
        let (r, c) = (cell / 9, cell % 9);
        table[r] |= 1 << cell;
        table[9 + c] |= 1 << cell;
        table[18 + 3 * (r / 3) + c / 3] |= 1 << cell;
        cell += 1;
    }
    table
};

/// Cases d'un ensemble, en ordre croissant.
fn cells(mut set: u128) -> impl Iterator<Item = usize> {
    std::iter::from_fn(move || {
        (set != 0).then(|| {
            let cell = set.trailing_zeros() as usize;
            set &= set - 1;
            cell
        })
    })
}

/// Chiffres d'un masque de candidats, en ordre croissant.
fn digits(mask: u16) -> impl Iterator<Item = u8> {
    (1..=9u8).filter(move |&value| mask >> value & 1 != 0)
}

fn fmt_cells(list: impl IntoIterator<Item = usize>) -> String {
    list.into_iter()
        .map(|cell| format!("({},{})", cell / 9, cell % 9))
        .collect::<Vec<_>>()
        .join(" ")
}

fn same_line(a: usize, b: usize) -> bool {
    a / 9 == b / 9 || a % 9 == b % 9
}

fn same_block(a: usize, b: usize) -> bool {
    a / 27 == b / 27 && a % 9 / 3 == b % 9 / 3
}

impl State {
    fn value(&self, cell: usize) -> u8 {
        self.grid[cell / 9][cell % 9]
    }

    fn mask(&self, cell: usize) -> u16 {
        self.candidates[cell / 9][cell % 9]
    }

    /// Cases vides dont le masque de candidats satisfait `keep`.
    fn empty_where(&self, keep: impl Fn(u16) -> bool) -> u128 {
        (0..81)
            .filter(|&cell| self.value(cell) == 0 && keep(self.mask(cell)))
            .fold(0, |set, cell| set | 1 << cell)
    }

    /// Cases vides qui portent `value` en candidat.
    fn holding(&self, value: u8) -> u128 {
        self.empty_where(|mask| mask >> value & 1 != 0)
    }

    /// Retire les chiffres de `values` des cases vides de `targets`, en ordre
    /// ligne-colonne puis chiffre ; `None`, sans rien toucher, si rien ne tombe.
    fn elim_step(
        &mut self,
        rule: &'static str,
        targets: u128,
        values: u16,
        premises: impl FnOnce() -> String,
    ) -> Option<Step> {
        let mut eliminations = Vec::new();
        for cell in cells(targets) {
            if self.value(cell) != 0 {
                continue;
            }
            for value in digits(values & self.mask(cell)) {
                eliminations.push((cell / 9, cell % 9, value));
            }
            self.candidates[cell / 9][cell % 9] &= !values;
        }
        (!eliminations.is_empty()).then(|| Step {
            index: 0,
            rule,
            premises: premises(),
            placements: Vec::new(),
            eliminations,
            grid_after: self
                .grid
                .iter()
                .flatten()
                .map(|v| char::from(b'0' + *v))
                .collect(),
        })
    }

    /// Applique la première règle de `RULE_ORDER` qui conclut.
    pub fn next_step(&mut self) -> Option<Step> {
        RULE_ORDER.iter().find_map(|(_, rule)| rule(self))
    }

    /// Enchaîne les règles, en repartant à chaque pas de la plus simple, jusqu'à
    /// la grille pleine ou au blocage. Aucune recherche.
    ///
    /// Dans un pas `naked_pair` ou `swordfish`, l'ordre des éliminations peut
    /// différer de la référence Python, qui y itère un `set` ; les cases et les
    /// valeurs éliminées sont les mêmes.
    pub fn solve(&mut self) -> Vec<Step> {
        let mut steps = Vec::new();
        while self.grid.iter().flatten().any(|&v| v == 0) && steps.len() < 10_000 {
            let Some(mut step) = self.next_step() else {
                break;
            };
            step.index = steps.len();
            steps.push(step);
        }
        steps
    }
}

/// Une règle : un pas appliqué à l'état, ou `None`.
pub type Rule = fn(&mut State) -> Option<Step>;

/// Les règles dans l'ordre de balayage de la référence Python.
pub const RULE_ORDER: [(&str, Rule); 33] = [
    ("naked_single", State::naked_single),
    ("hidden_single", State::hidden_single),
    ("naked_pair", State::naked_pair),
    ("naked_triple", State::naked_triple),
    ("naked_quad", State::naked_quad),
    ("hidden_pair", State::hidden_pair),
    ("hidden_triple", State::hidden_triple),
    ("hidden_quad", State::hidden_quad),
    ("pointing_pair", State::pointing_pair),
    ("locked_claiming", State::locked_claiming),
    ("x_wing", State::x_wing),
    ("swordfish", State::swordfish),
    ("jellyfish", State::jellyfish),
    ("finned_x_wing", State::finned_x_wing),
    ("finned_swordfish", State::finned_swordfish),
    ("skyscraper", State::skyscraper),
    ("two_string_kite", State::two_string_kite),
    ("empty_rectangle", State::empty_rectangle),
    ("xy_wing", State::xy_wing),
    ("xyz_wing", State::xyz_wing),
    ("remote_pairs", State::remote_pairs),
    ("xy_chain", State::xy_chain),
    ("x_chain", State::x_chain),
    ("simple_coloring", State::simple_coloring),
    ("w_wing", State::w_wing),
    ("unique_rectangle", State::unique_rectangle),
    ("hidden_rectangle", State::hidden_rectangle),
    ("avoidable_rectangle", State::avoidable_rectangle),
    ("bug_plus_one", State::bug_plus_one),
    ("xor_coloring", State::xor_coloring),
    ("aic", State::aic),
    ("als_xz", State::als_xz),
    ("sue_de_coq", State::sue_de_coq),
];
