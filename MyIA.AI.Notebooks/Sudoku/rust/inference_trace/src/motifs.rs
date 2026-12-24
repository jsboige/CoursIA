//! Motifs à liens forts hors poissons et ailes : Skyscraper, Two-string kite,
//! rectangle vide, XY-Wing et XYZ-Wing.

use crate::{cells, digits, fmt_cells, same_block, State, Step, PEERS, UNITS};

impl State {
    /// Les lignes (`rows`) ou colonnes qui ne portent `value` qu'en deux cases,
    /// dans l'ordre des unités.
    fn line_pairs(&self, value: u8, rows: bool) -> Vec<[usize; 2]> {
        let spots = self.holding(value);
        let first = if rows { 0 } else { 9 };
        UNITS[first..first + 9]
            .iter()
            .filter_map(|&unit| {
                let pair: Vec<usize> = cells(spots & unit).collect();
                <[usize; 2]>::try_from(pair).ok()
            })
            .collect()
    }

    /// Skyscraper : deux lignes (puis deux colonnes) à deux positions, dont une
    /// position de chacune tombe sur la même perpendiculaire.
    pub fn skyscraper(&mut self) -> Option<Step> {
        for value in 1..=9 {
            for rows in [true, false] {
                let pairs = self.line_pairs(value, rows);
                let cover = |cell: usize| if rows { cell % 9 } else { cell / 9 };
                for (i, &first) in pairs.iter().enumerate() {
                    for &second in &pairs[i + 1..] {
                        let shared: Vec<usize> = first
                            .iter()
                            .map(|&x| cover(x))
                            .filter(|&k| second.iter().any(|&y| cover(y) == k))
                            .collect();
                        let [base] = shared[..] else { continue };
                        // (ancre, toit) de chacune des deux unités
                        let split = |pair: [usize; 2]| {
                            if cover(pair[0]) == base {
                                (pair[0], pair[1])
                            } else {
                                (pair[1], pair[0])
                            }
                        };
                        let (anchor1, top1) = split(first);
                        let (anchor2, top2) = split(second);
                        let pattern = 1u128 << top1 | 1 << top2 | 1 << anchor1 | 1 << anchor2;
                        let targets = PEERS[top1] & PEERS[top2] & !pattern;
                        let step = self.elim_step("skyscraper", targets, 1 << value, || {
                            format!(
                                "valeur {value}, ancres {}, toits {}",
                                fmt_cells([anchor1, anchor2]),
                                fmt_cells([top1, top2])
                            )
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

    /// Two-string kite : un lien fort de ligne et un de colonne, reliés par un bloc.
    pub fn two_string_kite(&mut self) -> Option<Step> {
        for value in 1..=9 {
            let rows = self.line_pairs(value, true);
            let cols = self.line_pairs(value, false);
            for &row in &rows {
                for &col in &cols {
                    for (i, j) in [(0, 0), (0, 1), (1, 0), (1, 1)] {
                        let (a, b) = (row[i], col[j]);
                        if a == b || !same_block(a, b) {
                            continue;
                        }
                        let (free_a, free_b) = (row[1 - i], col[1 - j]);
                        let pattern = 1u128 << a | 1 << b | 1 << free_a | 1 << free_b;
                        let targets = PEERS[free_a] & PEERS[free_b] & !pattern;
                        let step = self.elim_step("two_string_kite", targets, 1 << value, || {
                            format!(
                                "valeur {value}, charnières {}, pinces {}",
                                fmt_cells([a, b]),
                                fmt_cells([free_a, free_b])
                            )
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

    /// Rectangle vide : les places d'une valeur dans un bloc tiennent sur une
    /// ligne et une colonne dont le croisement ne la porte pas.
    pub fn empty_rectangle(&mut self) -> Option<Step> {
        for block in 18..27 {
            for value in 1..=9 {
                let spots: Vec<usize> = cells(self.holding(value) & UNITS[block]).collect();
                if !(2..=4).contains(&spots.len()) {
                    continue;
                }
                let rows = spots.iter().fold(0u16, |mask, &s| mask | 1 << (s / 9));
                let cols = spots.iter().fold(0u16, |mask, &s| mask | 1 << (s % 9));
                if rows.count_ones() < 2 || cols.count_ones() < 2 {
                    continue;
                }
                for er_row in (0..9).filter(|&r| rows >> r & 1 != 0) {
                    for er_col in (0..9).filter(|&c| cols >> c & 1 != 0) {
                        if !spots.iter().all(|&s| s / 9 == er_row || s % 9 == er_col)
                            || self.holding(value) >> (9 * er_row + er_col) & 1 != 0
                        {
                            continue;
                        }
                        for column in [true, false] {
                            let step =
                                self.er_conjugate(value, (er_row, er_col), UNITS[block], column);
                            if step.is_some() {
                                return step;
                            }
                        }
                    }
                }
            }
        }
        None
    }

    /// Lien fort (de colonne si `column`, sinon de ligne) qui conclut le rectangle vide.
    fn er_conjugate(
        &mut self,
        value: u8,
        (er_row, er_col): (usize, usize),
        block: u128,
        column: bool,
    ) -> Option<Step> {
        for idx in 0..9 {
            let unit = if column { 9 + idx } else { idx };
            let pair: Vec<usize> = cells(self.holding(value) & UNITS[unit]).collect();
            let [a, b] = pair[..] else { continue };
            for (pivot, strong) in [(a, b), (b, a)] {
                let on_corner_line = if column {
                    pivot / 9 == er_row
                } else {
                    pivot % 9 == er_col
                };
                if !on_corner_line {
                    continue;
                }
                let target = if column {
                    9 * (strong / 9) + er_col
                } else {
                    9 * er_row + strong % 9
                };
                // Une cible dans le bloc est elle-même une place : la preuve tombe.
                if block & (1 << pivot | 1 << strong | 1 << target) != 0
                    || target == pivot
                    || target == strong
                {
                    continue;
                }
                let step = self.elim_step("empty_rectangle", 1 << target, 1 << value, || {
                    format!(
                        "coin ({er_row},{er_col}), lien fort {}, valeur {value}",
                        fmt_cells([pivot, strong])
                    )
                });
                if step.is_some() {
                    return step;
                }
            }
        }
        None
    }

    /// XY-Wing : pivot à deux valeurs et deux pinces à deux valeurs.
    pub fn xy_wing(&mut self) -> Option<Step> {
        let bivalue = self.empty_where(|mask| mask.count_ones() == 2);
        for pivot in cells(bivalue) {
            let center = self.mask(pivot);
            let wings: Vec<usize> = cells(bivalue & PEERS[pivot]).collect();
            for (i, &first) in wings.iter().enumerate() {
                for &second in &wings[i + 1..] {
                    let (w1, w2) = (self.mask(first), self.mask(second));
                    let (anchor1, anchor2) = (w1 & center, w2 & center);
                    if anchor1.count_ones() != 1 || anchor2.count_ones() != 1 || anchor1 == anchor2
                    {
                        continue;
                    }
                    let z = w1 & !anchor1;
                    if w2 & !anchor2 != z {
                        continue;
                    }
                    let pattern = 1u128 << pivot | 1 << first | 1 << second;
                    let targets = PEERS[first] & PEERS[second] & !pattern;
                    let step = self.elim_step("xy_wing", targets, z, || {
                        format!(
                            "pivot {}, pinces {}, valeurs {:?}",
                            fmt_cells([pivot]),
                            fmt_cells([first, second]),
                            digits(z).collect::<Vec<_>>()
                        )
                    });
                    if step.is_some() {
                        return step;
                    }
                }
            }
        }
        None
    }

    /// XYZ-Wing : pivot à trois valeurs et deux pinces incluses dans ce triplet.
    pub fn xyz_wing(&mut self) -> Option<Step> {
        let trivalue = self.empty_where(|mask| mask.count_ones() == 3);
        let bivalue = self.empty_where(|mask| mask.count_ones() == 2);
        for pivot in cells(trivalue) {
            let xyz = self.mask(pivot);
            let wings: Vec<usize> = cells(bivalue & PEERS[pivot])
                .filter(|&w| self.mask(w) & !xyz == 0)
                .collect();
            for (i, &first) in wings.iter().enumerate() {
                for &second in &wings[i + 1..] {
                    let (w1, w2) = (self.mask(first), self.mask(second));
                    if w1 | w2 != xyz || (w1 & w2).count_ones() != 1 {
                        continue;
                    }
                    let pattern = 1u128 << pivot | 1 << first | 1 << second;
                    let targets = PEERS[pivot] & PEERS[first] & PEERS[second] & !pattern;
                    let step = self.elim_step("xyz_wing", targets, w1 & w2, || {
                        format!(
                            "pivot {}, pinces {}",
                            fmt_cells([pivot]),
                            fmt_cells([first, second])
                        )
                    });
                    if step.is_some() {
                        return step;
                    }
                }
            }
        }
        None
    }
}
