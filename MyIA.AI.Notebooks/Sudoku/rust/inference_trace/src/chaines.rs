//! Chaînes et coloriages : paires distantes, chaîne XY, chaîne X, coloriage
//! simple, W-Wing et coloriage XOR.

use crate::{cells, digits, fmt_cells, State, Step, PEERS, UNITS};

/// Absence de parent dans un parcours en largeur.
const ROOT: usize = usize::MAX;

/// Cases du chemin d'un parcours, du départ jusqu'à `state` (`2 * case + drapeau`).
fn path_to(parent: &[usize; 162], mut state: usize) -> Vec<usize> {
    let mut path = vec![state / 2];
    while parent[state] != ROOT {
        state = parent[state];
        path.push(state / 2);
    }
    path.reverse();
    path
}

/// Masque d'un chemin simple d'au moins trois liens.
fn long_simple_path(path: &[usize]) -> Option<u128> {
    let mask = path.iter().fold(0u128, |mask, &cell| mask | 1 << cell);
    (path.len() >= 4 && mask.count_ones() as usize == path.len()).then_some(mask)
}

/// Parcours en profondeur d'une chaîne XY depuis `start`, pour la valeur `z`.
struct XyWalk<'a> {
    state: &'a State,
    start: usize,
    z: u8,
    bivalue: u128,
    ends: u128,
    good: [u16; 81],
    path: Vec<usize>,
    on_path: u128,
}

impl XyWalk<'_> {
    /// Prolonge la chaîne sous l'hypothèse « `cur` vaut `link` » ; rend les cibles
    /// de la première chaîne qui élimine, `path` portant alors cette chaîne.
    fn walk(&mut self, cur: usize, link: u16) -> Option<u128> {
        for nxt in cells(PEERS[cur] & self.bivalue) {
            let mask = self.state.mask(nxt);
            if self.on_path >> nxt & 1 != 0 || mask & link == 0 {
                continue;
            }
            let other = mask & !link;
            if self.good[nxt] & other == 0 {
                continue;
            }
            if other == 1 << self.z && self.ends >> nxt & 1 != 0 && self.path.len() >= 2 {
                let targets = PEERS[self.start]
                    & PEERS[nxt]
                    & !self.on_path
                    & !(1 << nxt)
                    & self.state.holding(self.z);
                if targets != 0 {
                    self.path.push(nxt);
                    return Some(targets);
                }
            }
            self.path.push(nxt);
            self.on_path |= 1 << nxt;
            let found = self.walk(nxt, other);
            if found.is_some() {
                return found;
            }
            self.path.pop();
            self.on_path &= !(1 << nxt);
        }
        None
    }
}

impl State {
    /// Paires distantes : chaîne de cases de même paire, aux extrémités opposées.
    pub fn remote_pairs(&mut self) -> Option<Step> {
        for low in 1..=8u8 {
            for high in low + 1..=9 {
                let pair = (1u16 << low) | (1 << high);
                let members = self.empty_where(|mask| mask == pair);
                for start in cells(members) {
                    // État du parcours : 2 * case + parité.
                    let mut parent = [ROOT; 162];
                    let mut seen = [false; 162];
                    seen[2 * start] = true;
                    let mut queue = vec![2 * start];
                    let mut head = 0;
                    while head < queue.len() {
                        let state = queue[head];
                        head += 1;
                        let (cur, parity) = (state / 2, state % 2);
                        if parity == 1 && cur != start {
                            let path = path_to(&parent, state);
                            if let Some(on_path) = long_simple_path(&path) {
                                let targets = PEERS[start] & PEERS[cur] & !on_path;
                                let step = self.elim_step("remote_pairs", targets, pair, || {
                                    format!("chaîne {}, paire ({low},{high})", fmt_cells(path))
                                });
                                if step.is_some() {
                                    return step;
                                }
                            }
                        }
                        for nxt in cells(PEERS[cur] & members) {
                            let next = 2 * nxt + (1 - parity);
                            if !seen[next] {
                                seen[next] = true;
                                parent[next] = state;
                                queue.push(next);
                            }
                        }
                    }
                }
            }
        }
        None
    }

    /// Chaîne XY : cases à deux valeurs dont l'une des extrémités vaut `z`.
    pub fn xy_chain(&mut self) -> Option<Step> {
        let bivalue = self.empty_where(|mask| mask.count_ones() == 2);
        for start in cells(bivalue) {
            for z in digits(self.mask(start)) {
                let step = self.xy_chain_from(start, z, bivalue);
                if step.is_some() {
                    return step;
                }
            }
        }
        None
    }

    fn xy_chain_from(&mut self, start: usize, z: u8, bivalue: u128) -> Option<Step> {
        let spots = self.holding(z);
        let seen = cells(PEERS[start] & spots).fold(0u128, |mask, t| mask | PEERS[t]);
        let ends = seen & bivalue & spots & !(1 << start);
        if ends == 0 {
            return None;
        }
        // good[case] : valeurs affirmées d'où une extrémité reste atteignable.
        let mut good = [0u16; 81];
        for end in cells(ends) {
            good[end] |= 1 << z;
        }
        let mut changed = true;
        while changed {
            changed = false;
            for cur in cells(bivalue) {
                for asserted in digits(self.mask(cur)) {
                    let bit = 1u16 << asserted;
                    if good[cur] & bit != 0 {
                        continue;
                    }
                    let supported = cells(PEERS[cur] & bivalue).any(|nxt| {
                        let mask = self.mask(nxt);
                        mask & bit != 0 && good[nxt] & mask & !bit != 0
                    });
                    if supported {
                        good[cur] |= bit;
                        changed = true;
                    }
                }
            }
        }
        let other_start = self.mask(start) & !(1 << z);
        if good[start] & other_start == 0 {
            return None;
        }
        let mut walk = XyWalk {
            state: self,
            start,
            z,
            bivalue,
            ends,
            good,
            path: vec![start],
            on_path: 1 << start,
        };
        let targets = walk.walk(start, other_start)?;
        let path = walk.path;
        self.elim_step("xy_chain", targets, 1 << z, || {
            format!("chaîne {}, valeur {z}", fmt_cells(path))
        })
    }

    /// Cases vides portant `value` et, pour chacune, ses liens forts (les autres
    /// cases d'une unité à deux positions).
    fn strong_links(&self, value: u8) -> (u128, [u128; 81]) {
        let spots = self.holding(value);
        let mut links = [0u128; 81];
        for unit in UNITS {
            let pair = spots & unit;
            if pair.count_ones() == 2 {
                for cell in cells(pair) {
                    links[cell] |= pair & !(1 << cell);
                }
            }
        }
        (spots, links)
    }

    /// Chaîne X : une valeur, liens forts et faibles alternés.
    pub fn x_chain(&mut self) -> Option<Step> {
        for value in 1..=9 {
            let (spots, strong) = self.strong_links(value);
            for start in cells(spots) {
                // État du parcours : 2 * case + 1 si le prochain lien doit être fort.
                let mut parent = [ROOT; 162];
                let mut seen = [false; 162];
                seen[2 * start + 1] = true;
                let mut queue = vec![2 * start + 1];
                let mut head = 0;
                while head < queue.len() {
                    let state = queue[head];
                    head += 1;
                    let (cur, want_strong) = (state / 2, state % 2 == 1);
                    let links = if want_strong {
                        strong[cur]
                    } else {
                        PEERS[cur] & spots
                    };
                    for nxt in cells(links) {
                        let next = 2 * nxt + usize::from(!want_strong);
                        if seen[next] {
                            continue;
                        }
                        seen[next] = true;
                        parent[next] = state;
                        // Les extrémités sont examinées dans l'ordre de découverte.
                        if want_strong && nxt != start {
                            let path = path_to(&parent, next);
                            if let Some(on_path) = long_simple_path(&path) {
                                let targets = PEERS[start] & PEERS[nxt] & !on_path;
                                let step = self.elim_step("x_chain", targets, 1 << value, || {
                                    format!("chaîne {}, valeur {value}", fmt_cells(path))
                                });
                                if step.is_some() {
                                    return step;
                                }
                            }
                        }
                        queue.push(next);
                    }
                }
            }
        }
        None
    }

    /// Chaîne alternée : liens forts et faibles entre candidats individuels.
    ///
    /// Les extrémités d'une chaîne commençant et finissant par un lien fort ne
    /// peuvent être toutes deux fausses : un candidat incompatible avec les deux
    /// tombe. Le parcours, borné à neuf liens, garde au plus un chemin par état ;
    /// il est correct mais pas exhaustif.
    pub fn aic(&mut self) -> Option<Step> {
        // Nœud = 9 * case + chiffre - 1 : l'ordre des entiers est (ligne, colonne, chiffre).
        const NODES: usize = 729;
        let nodes: Vec<usize> = (0..81)
            .filter(|&cell| self.value(cell) == 0)
            .flat_map(|cell| digits(self.mask(cell)).map(move |v| 9 * cell + usize::from(v) - 1))
            .collect();
        let mut spots = [0u128; 9];
        for &node in &nodes {
            spots[node % 9] |= 1 << (node / 9);
        }
        let mut strong = vec![Vec::new(); NODES];
        let mut weak = vec![Vec::new(); NODES];
        for &node in &nodes {
            let (cell, value) = (node / 9, node % 9);
            weak[node].extend(
                digits(self.mask(cell))
                    .map(|v| 9 * cell + usize::from(v) - 1)
                    .filter(|&other| other != node),
            );
            weak[node].extend(cells(PEERS[cell] & spots[value]).map(|peer| 9 * peer + value));
            weak[node].sort_unstable();
        }
        let mut connect = |a: usize, b: usize| {
            strong[a].push(b);
            strong[b].push(a);
        };
        for cell in 0..81 {
            let values: Vec<u8> = digits(self.mask(cell)).collect();
            if self.value(cell) == 0 && values.len() == 2 {
                connect(
                    9 * cell + usize::from(values[0]) - 1,
                    9 * cell + usize::from(values[1]) - 1,
                );
            }
        }
        for unit in UNITS {
            for (value, &holders) in spots.iter().enumerate() {
                let pair = unit & holders;
                if pair.count_ones() == 2 {
                    let mut ends = cells(pair).map(|cell| 9 * cell + value);
                    if let (Some(a), Some(b)) = (ends.next(), ends.next()) {
                        connect(a, b);
                    }
                }
            }
        }
        for links in &mut strong {
            links.sort_unstable();
            links.dedup();
        }

        let incompatible = |a: usize, b: usize| {
            let (cell_a, cell_b) = (a / 9, b / 9);
            (cell_a == cell_b && a != b) || (a % 9 == b % 9 && PEERS[cell_a] >> cell_b & 1 != 0)
        };
        for &start in &nodes {
            let mut seen = [[false; NODES]; 2];
            seen[1][start] = true;
            let mut queue = vec![(start, true, vec![start])];
            let mut head = 0;
            while head < queue.len() {
                let (current, want_strong, path) = queue[head].clone();
                head += 1;
                if path.len() > 9 {
                    continue;
                }
                let links = if want_strong {
                    &strong[current]
                } else {
                    &weak[current]
                };
                for &next in links {
                    let flag = usize::from(!want_strong);
                    if path.contains(&next) || seen[flag][next] {
                        continue;
                    }
                    let mut new_path = path.clone();
                    new_path.push(next);
                    seen[flag][next] = true;
                    if want_strong && new_path.len() >= 4 {
                        let target = nodes.iter().copied().find(|&t| {
                            !new_path.contains(&t)
                                && incompatible(t, start)
                                && incompatible(t, next)
                        });
                        if let Some(target) = target {
                            return self.elim_step(
                                "aic",
                                1 << (target / 9),
                                1 << (target % 9 + 1),
                                || {
                                    let chain: Vec<String> = new_path
                                        .iter()
                                        .map(|&n| {
                                            format!("({},{})={}", n / 81, n / 9 % 9, n % 9 + 1)
                                        })
                                        .collect();
                                    format!("chaîne {}", chain.join(" "))
                                },
                            );
                        }
                    }
                    queue.push((next, !want_strong, new_path));
                }
            }
        }
        None
    }

    /// Coloriage simple : les deux couleurs d'une composante de liens forts.
    pub fn simple_coloring(&mut self) -> Option<Step> {
        const BLANK: u8 = 2;
        for value in 1..=9 {
            let (spots, links) = self.strong_links(value);
            let mut color = [BLANK; 81];
            for start in cells(spots) {
                if color[start] != BLANK {
                    continue;
                }
                color[start] = 0;
                let mut component = vec![start];
                let mut bipartite = true;
                let mut head = 0;
                while head < component.len() {
                    let cur = component[head];
                    head += 1;
                    for nxt in cells(links[cur]) {
                        if color[nxt] == BLANK {
                            color[nxt] = 1 - color[cur];
                            component.push(nxt);
                        } else if color[nxt] == color[cur] {
                            bipartite = false;
                        }
                    }
                }
                if component.len() < 3 || !bipartite {
                    continue;
                }
                let mut by_color = [0u128; 2];
                for &cell in &component {
                    by_color[usize::from(color[cell])] |= 1 << cell;
                }
                // Conflit : deux cases d'une même couleur se voient.
                let conflict = by_color.into_iter().find(|&group| {
                    cells(group).any(|a| PEERS[a] & group & (u128::MAX << (a + 1)) != 0)
                });
                if let Some(group) = conflict {
                    let step = self.elim_step("simple_coloring", group, 1 << value, || {
                        format!(
                            "valeur {value}, couleur en conflit {}",
                            fmt_cells(cells(group))
                        )
                    });
                    if step.is_some() {
                        return step;
                    }
                }
                // Double visibilité : une case extérieure voit les deux couleurs.
                let seen =
                    by_color.map(|group| cells(group).fold(0u128, |mask, c| mask | PEERS[c]));
                let targets = seen[0] & seen[1] & !(by_color[0] | by_color[1]);
                let step = self.elim_step("simple_coloring", targets, 1 << value, || {
                    format!(
                        "valeur {value}, couleurs {} / {}",
                        fmt_cells(cells(by_color[0])),
                        fmt_cells(cells(by_color[1]))
                    )
                });
                if step.is_some() {
                    return step;
                }
            }
        }
        None
    }

    /// W-Wing : deux ailes de même paire, reliées par un lien fort.
    pub fn w_wing(&mut self) -> Option<Step> {
        for w1 in cells(self.empty_where(|mask| mask.count_ones() == 2)) {
            let pair = self.mask(w1);
            // Seconde aile : plus loin dans la lecture, même paire, hors de vue.
            let others =
                self.empty_where(|mask| mask == pair) & !PEERS[w1] & (u128::MAX << (w1 + 1));
            for w2 in cells(others) {
                for link in digits(pair) {
                    for unit in UNITS {
                        let positions = self.holding(link) & unit;
                        if positions.count_ones() != 2 || positions & (1 << w1 | 1 << w2) != 0 {
                            continue;
                        }
                        let ends: Vec<usize> = cells(positions).collect();
                        for (a, b) in [(ends[0], ends[1]), (ends[1], ends[0])] {
                            if PEERS[w1] >> a & 1 == 0 || PEERS[w2] >> b & 1 == 0 {
                                continue;
                            }
                            let targets = PEERS[w1] & PEERS[w2];
                            let other = pair & !(1 << link);
                            let step = self.elim_step("w_wing", targets, other, || {
                                format!(
                                    "ailes {}, lien fort sur {link} {}",
                                    fmt_cells([w1, w2]),
                                    fmt_cells([a, b])
                                )
                            });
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

    /// Coloriage XOR : liens exclusifs entre candidats, sans hypothèse d'unicité.
    pub fn xor_coloring(&mut self) -> Option<Step> {
        const BLANK: u8 = 2;
        // Nœud `9 * case + chiffre - 1` : l'ordre des indices est l'ordre
        // (ligne, colonne, chiffre).
        let node = |cell: usize, value: u8| 9 * cell + usize::from(value) - 1;
        let mut links = vec![Vec::new(); 729];
        let mut connect = |a: usize, b: usize| {
            links[a].push(b);
            links[b].push(a);
        };
        for cell in cells(self.empty_where(|mask| mask.count_ones() == 2)) {
            let pair: Vec<usize> = digits(self.mask(cell)).map(|v| node(cell, v)).collect();
            connect(pair[0], pair[1]);
        }
        for unit in UNITS {
            for value in 1..=9 {
                let spots = self.holding(value) & unit;
                if spots.count_ones() == 2 {
                    let pair: Vec<usize> = cells(spots).map(|c| node(c, value)).collect();
                    connect(pair[0], pair[1]);
                }
            }
        }
        for list in &mut links {
            list.sort_unstable();
            list.dedup();
        }
        let conflicts = |a: usize, b: usize| {
            let (cell_a, cell_b) = (a / 9, b / 9);
            (cell_a == cell_b && a != b) || (a % 9 == b % 9 && PEERS[cell_a] >> cell_b & 1 != 0)
        };
        let mut color = [BLANK; 729];
        for start in 0..729 {
            if links[start].is_empty() || color[start] != BLANK {
                continue;
            }
            color[start] = 0;
            let mut component = vec![start];
            let mut bipartite = true;
            let mut head = 0;
            while head < component.len() {
                let cur = component[head];
                head += 1;
                for &nxt in &links[cur] {
                    if color[nxt] == BLANK {
                        color[nxt] = 1 - color[cur];
                        component.push(nxt);
                    } else if color[nxt] == color[cur] {
                        bipartite = false;
                    }
                }
            }
            if !bipartite {
                continue;
            }
            let groups = [0, 1].map(|k| {
                component
                    .iter()
                    .copied()
                    .filter(|&n| color[n] == k)
                    .collect::<Vec<_>>()
            });
            for cell in cells(self.empty_where(|_| true)) {
                for value in digits(self.mask(cell)) {
                    let target = node(cell, value);
                    if groups
                        .iter()
                        .all(|group| group.iter().any(|&n| conflicts(target, n)))
                    {
                        return self.elim_step("xor_coloring", 1 << cell, 1 << value, || {
                            format!(
                                "candidat {} = {value} incompatible avec les deux couleurs",
                                fmt_cells([cell])
                            )
                        });
                    }
                }
            }
        }
        None
    }
}
