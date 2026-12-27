//! Règles d'unicité : rectangles (unique, caché, évitable) et BUG+1.
//!
//! Elles supposent que la grille d'origine a une solution unique.

use crate::{cells, digits, fmt_cells, same_block, same_line, State, Step, ALL, PEERS, UNITS};

/// Rectangles (A, B, C, D) à cheval sur exactement deux blocs : A et C sur une
/// ligne, A et B sur une colonne, dans l'ordre du `_RECTANGLES` Python.
fn rectangles() -> impl Iterator<Item = [usize; 4]> {
    (0..9).flat_map(|r1| {
        (r1 + 1..9).flat_map(move |r2| {
            (0..9).flat_map(move |c1| {
                (c1 + 1..9)
                    .filter(move |&c2| (r1 / 3 == r2 / 3) != (c1 / 3 == c2 / 3))
                    .map(move |c2| [9 * r1 + c1, 9 * r2 + c1, 9 * r1 + c2, 9 * r2 + c2])
            })
        })
    })
}

/// Paires de valeurs communes aux quatre coins, croissantes.
fn common_pairs(masks: [u16; 4]) -> Vec<(u8, u8)> {
    let common: Vec<u8> = digits(masks[0] & masks[1] & masks[2] & masks[3]).collect();
    common
        .iter()
        .enumerate()
        .flat_map(|(i, &a)| common[i + 1..].iter().map(move |&b| (a, b)))
        .collect()
}

fn mask_of(list: &[usize]) -> u128 {
    list.iter().fold(0, |mask, &cell| mask | 1 << cell)
}

impl State {
    /// Unique Rectangle, types 1 à 6.
    pub fn unique_rectangle(&mut self) -> Option<Step> {
        for rect in rectangles() {
            let masks = rect.map(|cell| self.mask(cell));
            for (a, b) in common_pairs(masks) {
                let step = self.ur_step(rect, a, b);
                if step.is_some() {
                    return step;
                }
            }
        }
        None
    }

    fn ur_step(&mut self, rect: [usize; 4], a: u8, b: u8) -> Option<Step> {
        const RULE: &str = "unique_rectangle";
        let pair = (1u16 << a) | (1 << b);
        let corners = mask_of(&rect);
        // Coins « serrés » : exactement la paire ; « lâches » : les autres.
        let (tight, loose): (Vec<usize>, Vec<usize>) =
            rect.iter().partition(|&&cell| self.mask(cell) == pair);
        let head = |kind: &str| format!("rectangle {}, paire ({a},{b}), {kind}", fmt_cells(rect));

        // Type 1 : trois coins serrés.
        if tight.len() == 3 {
            return self.elim_step(RULE, mask_of(&loose), pair, || head("type 1"));
        }
        // Types 2 et 5 : les coins lâches portent les mêmes trois valeurs.
        if let Some(&first) = loose.first() {
            let shared = self.mask(first);
            if shared.count_ones() == 3 && loose.iter().all(|&c| self.mask(c) == shared) {
                let seen = loose.iter().fold(u128::MAX, |mask, &c| mask & PEERS[c]);
                let step = self.elim_step(RULE, seen & !corners, shared & !pair, || {
                    head("type 2 ou 5")
                });
                if step.is_some() {
                    return step;
                }
            }
        }
        // Types 3 et 4 : deux coins lâches alignés.
        if let [p1, p2] = loose[..] {
            if same_line(p1, p2) {
                let line = UNITS[if p1 / 9 == p2 / 9 { p1 / 9 } else { 9 + p1 % 9 }];
                let ends = mask_of(&loose);
                let extras = (self.mask(p1) | self.mask(p2)) & !pair;
                if extras.count_ones() >= 2 {
                    let others = self.empty_where(|m| m != 0 && m & !extras == 0) & line & !ends;
                    if others.count_ones() == extras.count_ones() - 1 {
                        let seen =
                            cells(others).fold(PEERS[p1] & PEERS[p2], |mask, c| mask & PEERS[c]);
                        let targets = seen & !ends & !others;
                        let step = self.elim_step(RULE, targets, extras, || head("type 3"));
                        if step.is_some() {
                            return step;
                        }
                    }
                }
                let block = same_block(p1, p2).then(|| UNITS[18 + 3 * (p1 / 27) + p1 % 9 / 3]);
                for (v, w) in [(a, b), (b, a)] {
                    for unit in std::iter::once(line).chain(block) {
                        if self.holding(v) & unit & !ends != 0 {
                            continue;
                        }
                        let step = self.elim_step(RULE, ends, 1 << w, || head("type 4"));
                        if step.is_some() {
                            return step;
                        }
                    }
                }
            }
        }
        // Type 6 : deux coins serrés en diagonale.
        if let [t1, t2] = tight[..] {
            if !same_line(t1, t2) {
                let lines = UNITS[t1 / 9] | UNITS[t2 / 9] | UNITS[9 + t1 % 9] | UNITS[9 + t2 % 9];
                for (v, w) in [(a, b), (b, a)] {
                    if self.holding(v) & lines & !corners != 0 {
                        continue;
                    }
                    let step = self.elim_step(RULE, mask_of(&tight), 1 << w, || head("type 6"));
                    if step.is_some() {
                        return step;
                    }
                }
            }
        }
        None
    }

    /// Hidden Rectangle : un coin serré et la valeur cachée sur son diagonal.
    pub fn hidden_rectangle(&mut self) -> Option<Step> {
        for rect in rectangles() {
            let masks = rect.map(|cell| self.mask(cell));
            for (a, b) in common_pairs(masks) {
                for i in 0..4 {
                    if masks[i] != (1u16 << a) | (1 << b) {
                        continue;
                    }
                    let d = rect[3 - i];
                    let row_mate = rect.into_iter().find(|&x| x != d && x / 9 == d / 9);
                    let col_mate = rect.into_iter().find(|&x| x != d && x % 9 == d % 9);
                    let (Some(row_mate), Some(col_mate)) = (row_mate, col_mate) else {
                        continue;
                    };
                    for (v, w) in [(a, b), (b, a)] {
                        let spots = self.holding(v);
                        if spots & UNITS[d / 9] & !(1 << d | 1 << row_mate) != 0
                            || spots & UNITS[9 + d % 9] & !(1 << d | 1 << col_mate) != 0
                        {
                            continue;
                        }
                        let step = self.elim_step("hidden_rectangle", 1 << d, 1 << w, || {
                            format!("rectangle {}, paire ({a},{b})", fmt_cells(rect))
                        });
                        if step.is_some() {
                            return step;
                        }
                    }
                }
            }
        }
        None
    }

    /// Avoidable Rectangle (types 1 et 2), sur des rectangles sans aucun indice.
    pub fn avoidable_rectangle(&mut self) -> Option<Step> {
        const RULE: &str = "avoidable_rectangle";
        // Type 2 : paire de coins résolus alignés, puis paire de coins vides en face.
        const PAIRS: [[usize; 4]; 4] = [[0, 1, 2, 3], [2, 3, 0, 1], [0, 2, 1, 3], [1, 3, 0, 2]];
        for rect in rectangles() {
            if rect.iter().any(|&c| self.givens[c / 9][c % 9]) {
                continue;
            }
            let values = rect.map(|cell| self.value(cell));
            // Type 1 : trois coins résolus.
            for e in 0..4 {
                let q_i = 3 - e;
                let p: Vec<usize> = (0..4).filter(|&i| i != e && i != q_i).collect();
                let q = values[q_i];
                if values[e] != 0
                    || (0..4).any(|i| i != e && values[i] == 0)
                    || values[p[0]] != values[p[1]]
                    || values[p[0]] == q
                {
                    continue;
                }
                let step = self.elim_step(RULE, 1 << rect[e], 1 << q, || {
                    format!("rectangle {}, type 1", fmt_cells(rect))
                });
                if step.is_some() {
                    return step;
                }
            }
            // Type 2 : deux coins résolus alignés.
            for [i1, i2, j1, j2] in PAIRS {
                let (a, b) = (values[i1], values[i2]);
                if a == 0 || b == 0 || a == b || values[j1] != 0 || values[j2] != 0 {
                    continue;
                }
                let (u1, u2) = (rect[j1], rect[j2]);
                // Chaque coin vide attend la valeur du coin résolu qu'il ne voit pas.
                let want1 = if same_line(u1, rect[i2]) { a } else { b };
                let want2 = if same_line(u2, rect[i1]) { b } else { a };
                let (m1, m2) = (self.mask(u1), self.mask(u2));
                if m1 >> want1 & 1 == 0 || m2 >> want2 & 1 == 0 {
                    continue;
                }
                let extra = m1 & !(1 << want1);
                if extra.count_ones() != 1 || m2 & !(1 << want2) != extra {
                    continue;
                }
                let targets = PEERS[u1] & PEERS[u2] & !mask_of(&rect);
                let step = self.elim_step(RULE, targets, extra, || {
                    format!("rectangle {}, type 2", fmt_cells(rect))
                });
                if step.is_some() {
                    return step;
                }
            }
        }
        None
    }

    /// BUG+1 : place le candidat surnuméraire de l'unique case à trois valeurs.
    pub fn bug_plus_one(&mut self) -> Option<Step> {
        let empty: Vec<usize> = (0..81).filter(|&c| self.value(c) == 0).collect();
        let triples: Vec<usize> = empty
            .iter()
            .copied()
            .filter(|&c| self.mask(c).count_ones() == 3)
            .collect();
        let [triple] = triples[..] else { return None };
        if empty
            .iter()
            .any(|&c| c != triple && self.mask(c).count_ones() != 2)
        {
            return None;
        }
        for extra in digits(self.mask(triple)) {
            // Sans `extra`, chaque chiffre manquant a deux places par unité.
            let valid = UNITS.iter().all(|&unit| {
                digits(ALL).all(|digit| {
                    let present = cells(unit).any(|c| self.value(c) == digit);
                    let count = cells(unit)
                        .filter(|&c| {
                            self.value(c) == 0
                                && self.mask(c) >> digit & 1 != 0
                                && !(c == triple && digit == extra)
                        })
                        .count();
                    count == if present { 0 } else { 2 }
                })
            });
            if valid {
                return Some(self.place(
                    triple / 9,
                    triple % 9,
                    extra,
                    "bug_plus_one",
                    format!("unicité BUG+1, case {}", fmt_cells([triple])),
                ));
            }
        }
        None
    }
}
