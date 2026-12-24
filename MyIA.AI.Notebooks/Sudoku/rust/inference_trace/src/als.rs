//! Ensembles presque verrouillés : ALS-XZ.

use std::collections::BTreeSet;

use crate::{cells, digits, fmt_cells, State, Step, PEERS, UNITS};

/// Un ensemble presque verrouillé (ALS) : `k` cases d'une même unité dont l'union
/// des candidats compte `k + 1` valeurs.
struct Als {
    cases: u128,
    /// Valeurs de l'union des candidats, en masque.
    values: u16,
    /// Par valeur, les cases de l'ALS qui la portent.
    places: [u128; 10],
    /// Par valeur, les cases qui voient toutes ces places.
    seen_by: [u128; 10],
}

/// Ajoute à `found` les groupes d'au moins une case de `empty`, à partir de
/// `start`, qui forment un ALS.
fn collect(
    state: &State,
    empty: &[usize],
    start: usize,
    group: &mut Vec<usize>,
    values: u16,
    found: &mut BTreeSet<(usize, Vec<usize>)>,
) {
    for index in start..empty.len() {
        group.push(empty[index]);
        let union = values | state.mask(empty[index]);
        if group.len() < empty.len() {
            if union.count_ones() as usize == group.len() + 1 {
                found.insert((group.len(), group.clone()));
            }
            collect(state, empty, index + 1, group, union, found);
        }
        group.pop();
    }
}

/// Les ALS de la grille, du plus petit au plus grand puis en ordre ligne-colonne ;
/// un groupe aligné dans un bloc, vu par deux unités, n'est retenu qu'une fois.
fn sets(state: &State) -> Vec<Als> {
    let mut found = BTreeSet::new();
    for unit in UNITS {
        let empty: Vec<usize> = cells(unit).filter(|&c| state.value(c) == 0).collect();
        collect(state, &empty, 0, &mut Vec::new(), 0, &mut found);
    }
    found
        .into_iter()
        .map(|(_, group)| {
            let values = group.iter().fold(0, |mask, &c| mask | state.mask(c));
            let mut als = Als {
                cases: group.iter().fold(0, |set, &c| set | 1 << c),
                values,
                places: [0; 10],
                seen_by: [!0; 10],
            };
            for value in digits(values) {
                let v = value as usize;
                for &c in &group {
                    if state.mask(c) >> value & 1 != 0 {
                        als.places[v] |= 1 << c;
                        als.seen_by[v] &= PEERS[c];
                    }
                }
            }
            als
        })
        .collect()
}

impl State {
    /// ALS-XZ : deux ALS disjoints A et B partagent un candidat restreint X (les
    /// places de X dans A voient toutes ses places dans B) et un autre candidat Z ;
    /// une case hors des deux ensembles qui voit toutes les places de Z dans A et
    /// dans B perd Z. Les ALS qui se recouvrent et la forme doublement restreinte
    /// ne sont pas traités.
    pub fn als_xz(&mut self) -> Option<Step> {
        let places: [u128; 10] =
            std::array::from_fn(|v| if v == 0 { 0 } else { self.holding(v as u8) });
        let sets = sets(self);
        for (index, a) in sets.iter().enumerate() {
            for b in &sets[index + 1..] {
                let common = a.values & b.values;
                if a.cases & b.cases != 0 || common.count_ones() < 2 {
                    continue;
                }
                for x in digits(common) {
                    if b.places[x as usize] & !a.seen_by[x as usize] != 0 {
                        continue;
                    }
                    for z in digits(common) {
                        let v = z as usize;
                        let targets =
                            a.seen_by[v] & b.seen_by[v] & places[v] & !(a.cases | b.cases);
                        if z == x || targets == 0 {
                            continue;
                        }
                        let premises = format!(
                            "ALS {} = {:?} et ALS {} = {:?}, candidat restreint {x} : {z} elimine",
                            fmt_cells(cells(a.cases)),
                            digits(a.values).collect::<Vec<_>>(),
                            fmt_cells(cells(b.cases)),
                            digits(b.values).collect::<Vec<_>>(),
                        );
                        return self.elim_step("als_xz", targets, 1 << z, || premises);
                    }
                }
            }
        }
        None
    }
}
