//! Le moteur de PyPhi 1.2.0 : information integree, structure cause-effet, emergence.
//!
//! Les carnets de la serie IIT mesurent `Phi` avec la bibliotheque Python PyPhi (theorie de
//! l'information integree, version 3.0). Cette crate refait le meme calcul en Rust, au
//! millionieme pres : l'ordre des partitions, celui des additions et la regle d'arrondi
//! decident du resultat, et un moteur recopie de carnet en carnet les perd.
//!
//! ```
//! use myia_pyphi::{examples, phi, Subsystem};
//!
//! // pyphi.compute.phi(pyphi.Subsystem(net, (0, 0, 0, 0), range(4)))
//! let net = examples::macro_network();
//! let micro = phi(&Subsystem::whole(&net, &[0, 0, 0, 0]));
//! assert_eq!(format!("{micro:.4}"), "0.1139");
//! ```
//!
//! # Correspondance avec PyPhi
//!
//! | PyPhi | ici |
//! |---|---|
//! | `pyphi.Network(tpm, cm)` | [`Network::new`], [`Network::fully_connected`], [`Network::from_state_by_state`] |
//! | `pyphi.Subsystem(net, state, nodes)` | [`Subsystem::new`], [`Subsystem::whole`] |
//! | `pyphi.compute.phi(sub)` | [`phi`] |
//! | `pyphi.compute.ces(sub)` | [`ces`] |
//! | `pyphi.compute.complexes(net, state)`, `major_complex` | [`complexes`], [`major_complex`] |
//! | `sub.cause_repertoire(m, p)`, `sub.effect_repertoire(m, p)` | [`Subsystem::cause_repertoire`], [`Subsystem::effect_repertoire`] |
//! | `pyphi.macro.emergence(net, state)` | [`emergence`] |
//! | `pyphi.macro.phi_by_grain(net, state)` | [`phi_by_grain`] |
//! | `pyphi.macro.effective_info(net)` | [`effective_info`] |
//! | `coarse_grain.macro_tpm(tpm)` | [`CoarseGrain::macro_tpm`] |
//! | `pyphi.convert.state_by_node2state_by_state(tpm)` | [`state_by_node2state_by_state`] |
//! | `pyphi.utils.all_states(n)` | [`all_states`] |
//! | `pyphi.examples` | [`examples`] |
//!
//! La TPM se donne « etat par noeud », les etats dans l'ordre de PyPhi : le noeud `i` est le
//! bit `i` du numero de ligne (petit-boutiste). Les reglages sont ceux de PyPhi 1.2.0 par
//! defaut : partitions `BI`, distance `EMD`, precision de six decimales, un noeud seul vaut
//! zero. Seule difference : un etat hors d'atteinte ne leve pas d'erreur, comme avec
//! `VALIDATE_SUBSYSTEM_STATES = False` ; [`Subsystem::reachable`] le dit.
//!
//! # Ce que la crate ne porte pas
//!
//! `pyphi.actual` (causalite effective), les boites noires de `pyphi.macro`, les echelles de
//! temps, et les partitions `TRI` et `ALL`. L'agregation s'arrete a cinq noeuds et a quatre
//! noeuds par groupe.
//!
//! # Origine et licence
//!
//! Portage de PyPhi 1.2.0 (Mayner W.G.P., Marshall W., Albantakis L., Findlay G.,
//! Marchman R., Tononi G., 2018, PLOS Computational Biology 14(7): e1006343), distribue sous
//! GPL version 3 ou ulterieure : cette crate l'est aussi, a la difference du reste du depot.
//! La distance reproduit celle de `pyemd` (Pele O. et Werman M., 2009) : masses et couts
//! quantifies au millionieme.

use std::cell::RefCell;
use std::collections::{HashMap, VecDeque};
use std::rc::Rc;

/// Precision de PyPhi : les distances s'arrondissent a six decimales.
pub const PRECISION: i32 = 6;

/// `pyphi.constants.EPSILON` : en dessous, deux `Phi` se valent.
pub const EPSILON: f64 = 1e-6;

/// Sens d'un repertoire.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Direction {
    Cause,
    Effect,
}

/// Une distribution de probabilite sur les etats d'un ensemble de noeuds.
#[derive(Clone, Debug, PartialEq)]
pub struct Repertoire {
    /// Les noeuds, croissants.
    pub purview: Vec<usize>,
    /// Une valeur par etat des noeuds, `purview[0]` en bit de poids faible.
    pub values: Vec<f64>,
}

/// Un reseau : sa TPM « etat par noeud » et sa matrice de connectivite.
#[derive(Clone, Debug)]
pub struct Network {
    /// Nombre de noeuds.
    pub size: usize,
    /// `tpm[etat][noeud]` : probabilite que le noeud soit actif au pas suivant.
    pub tpm: Vec<Vec<f64>>,
    /// `cm[i][j] = 1` quand `i` agit sur `j`.
    pub cm: Vec<Vec<u8>>,
    /// Rangement du tableau que PyPhi aurait construit : il decide de l'ordre des sommes.
    memory: Memory,
}

impl Network {
    /// `pyphi.Network(tpm, cm)`.
    pub fn new(tpm: Vec<Vec<f64>>, cm: Vec<Vec<u8>>) -> Self {
        let size = tpm.first().map_or(0, Vec::len);
        assert_eq!(tpm.len(), 1 << size, "la TPM porte une ligne par etat");
        assert!(tpm.iter().all(|l| l.len() == size), "une colonne par noeud");
        assert!(cm.len() == size && cm.iter().all(|l| l.len() == size), "la cm est carree");
        Network { size, tpm, cm, memory: Memory::F }
    }

    /// `pyphi.Network(tpm, cm)` pour une TPM carree, « etat par etat ».
    pub fn from_state_by_state(sbs: &[Vec<f64>], cm: Vec<Vec<u8>>) -> Self {
        Network { memory: Memory::C, ..Network::new(state_by_state2state_by_node(sbs), cm) }
    }

    /// `pyphi.Network(tpm)` : sans matrice, chaque noeud agit sur tous.
    pub fn fully_connected(tpm: Vec<Vec<f64>>) -> Self {
        let n = tpm.first().map_or(0, Vec::len);
        Network::new(tpm, vec![vec![1; n]; n])
    }
}

/// Numero de ligne d'un etat dans la TPM (noeud `i` = bit `i`).
pub fn state_index(state: &[usize]) -> usize {
    state.iter().enumerate().map(|(i, &s)| s << i).sum()
}

/// `pyphi.utils.all_states(n)` : tous les etats, dans l'ordre des lignes de la TPM.
pub fn all_states(n: usize) -> Vec<Vec<usize>> {
    (0..1usize << n).map(|s| (0..n).map(|i| (s >> i) & 1).collect()).collect()
}

type CacheKey = (Direction, u32, u32);

/// `pyphi.Subsystem` : des noeuds d'un reseau dans un etat, avec les autres noeuds figes.
#[derive(Clone, Debug)]
pub struct Subsystem {
    net: Network,
    state: Vec<usize>,
    cm: Vec<Vec<u8>>,
    nodes: Vec<usize>,
    /// Parents de chaque noeud, dans le sous-systeme.
    inputs: Vec<Vec<usize>>,
    /// `P(noeud actif | parents)`, `inputs[noeud][0]` en bit de poids faible.
    node_on: Vec<Vec<f64>>,
    cache: RefCell<HashMap<CacheKey, Rc<Repertoire>>>,
    /// Causes et effets deja trouves, par mecanisme.
    found: RefCell<HashMap<(Direction, u32), Mice>>,
}

fn mask(nodes: &[usize]) -> u32 {
    nodes.iter().fold(0, |m, &n| m | 1 << n)
}

impl Subsystem {
    /// `pyphi.Subsystem(net, state, nodes)` ; `state` porte tous les noeuds du reseau.
    pub fn new(net: &Network, state: &[usize], nodes: &[usize]) -> Self {
        Subsystem::with_cm(net, state, net.cm.clone(), nodes)
    }

    /// Le reseau entier, dans l'etat donne.
    pub fn whole(net: &Network, state: &[usize]) -> Self {
        let nodes: Vec<usize> = (0..net.size).collect();
        Subsystem::new(net, state, &nodes)
    }

    fn with_cm(net: &Network, state: &[usize], cm: Vec<Vec<u8>>, nodes: &[usize]) -> Self {
        assert_eq!(state.len(), net.size, "un etat porte tous les noeuds du reseau");
        let mut nodes = nodes.to_vec();
        nodes.sort_unstable();
        nodes.dedup();
        let mut inputs = vec![Vec::new(); net.size];
        let mut node_on = vec![Vec::new(); net.size];
        for &m in &nodes {
            let parents: Vec<usize> = nodes.iter().copied().filter(|&i| cm[i][m] == 1).collect();
            // Dans le sous-systeme, ce qui n'agit pas sur `m` est moyenne ; au dehors, tout
            // reste fige dans l'etat courant.
            let on: Vec<f64> = (0..1usize << nodes.len())
                .map(|a| {
                    let mut st = state.to_vec();
                    nodes.iter().enumerate().for_each(|(j, &i)| st[i] = (a >> j) & 1);
                    net.tpm[state_index(&st)][m]
                })
                .collect();
            let drop: Vec<bool> = nodes.iter().map(|&i| cm[i][m] == 0).collect();
            let values = marginalize_out(&on, &drop, net.memory);
            inputs[m] = parents;
            node_on[m] = values;
        }
        Subsystem {
            net: net.clone(),
            state: state.to_vec(),
            cm,
            nodes,
            inputs,
            node_on,
            cache: RefCell::default(),
            found: RefCell::default(),
        }
    }

    /// Le meme sous-systeme, les connexions de `from` vers `to` coupees.
    ///
    /// Comme PyPhi, il herite des causes et des effets que la coupe ne touche pas. Ce n'est
    /// pas qu'une economie : recalcules, ils differeraient au dernier bit, et le concept
    /// passerait pour modifie.
    fn cut(&self, from: &[usize], to: &[usize]) -> Self {
        let cm = cut_cm(&self.cm, from, to);
        let cut = Subsystem::with_cm(&self.net, &self.state, cm, &self.nodes);
        let (from, to) = (mask(from), mask(to));
        let severed = |a: u32, b: u32| a & from != 0 && b & to != 0;
        for (&(dir, mech), mice) in self.found.borrow().iter() {
            let pur = mask(&mice.purview);
            let (a, b) = if dir == Direction::Cause { (pur, mech) } else { (mech, pur) };
            if !severed(mech, mech) && !severed(a, b) {
                cut.found.borrow_mut().insert((dir, mech), mice.clone());
            }
        }
        cut
    }

    /// Les noeuds du sous-systeme, croissants.
    pub fn nodes(&self) -> &[usize] {
        &self.nodes
    }

    /// L'etat du reseau.
    pub fn state(&self) -> &[usize] {
        &self.state
    }

    /// `sub.cause_repertoire(mechanism, purview)`.
    pub fn cause_repertoire(&self, mechanism: &[usize], purview: &[usize]) -> Repertoire {
        (*self.repertoire(Direction::Cause, mechanism, purview)).clone()
    }

    /// `sub.effect_repertoire(mechanism, purview)`.
    pub fn effect_repertoire(&self, mechanism: &[usize], purview: &[usize]) -> Repertoire {
        (*self.repertoire(Direction::Effect, mechanism, purview)).clone()
    }

    fn repertoire(&self, dir: Direction, mech: &[usize], pur: &[usize]) -> Rc<Repertoire> {
        let key = (dir, mask(mech), mask(pur));
        if let Some(r) = self.cache.borrow().get(&key) {
            return r.clone();
        }
        let r = Rc::new(if pur.is_empty() {
            neutral()
        } else if dir == Direction::Cause {
            self.compute_cause(mech, pur)
        } else {
            self.compute_effect(mech, pur)
        });
        self.cache.borrow_mut().insert(key, r.clone());
        r
    }

    fn compute_cause(&self, mech: &[usize], pur: &[usize]) -> Repertoire {
        if mech.is_empty() {
            return max_entropy(pur);
        }
        let mut product: Option<Repertoire> = None;
        for &m in mech {
            let inputs = &self.inputs[m];
            // Sachant l'etat du noeud, la moyenne sur ses parents hors du purview.
            let given: Vec<f64> = self.node_on[m]
                .iter()
                .map(|&on| if self.state[m] == 1 { on } else { 1.0 - on })
                .collect();
            let drop: Vec<bool> = inputs.iter().map(|i| !pur.contains(i)).collect();
            let single = Repertoire {
                purview: inputs.iter().copied().filter(|i| pur.contains(i)).collect(),
                values: marginalize_out(&given, &drop, self.net.memory),
            };
            product = Some(match product {
                None => single,
                Some(r) => multiply(&r, &single),
            });
        }
        let r = product.unwrap();
        normalize(Repertoire { purview: pur.to_vec(), values: broadcast(&r, pur) })
    }

    fn compute_effect(&self, mech: &[usize], pur: &[usize]) -> Repertoire {
        let mut product: Option<Repertoire> = None;
        for &p in pur {
            let inputs = &self.inputs[p];
            let free: Vec<usize> = inputs.iter().copied().filter(|i| !mech.contains(i)).collect();
            let mut values = Vec::with_capacity(2);
            for next in 0..2 {
                let mut sum = 0.0;
                for a in 0..1usize << free.len() {
                    let a = self.net.memory.index(a, free.len());
                    let on = self.node_on[p][parent_index(inputs, |i| {
                        match free.iter().position(|&f| f == i) {
                            Some(k) => (a >> k) & 1,
                            None => self.state[i],
                        }
                    })];
                    sum += if next == 1 { on } else { 1.0 - on };
                }
                values.push(sum / (1usize << free.len()) as f64);
            }
            let single = Repertoire { purview: vec![p], values };
            product = Some(match product {
                None => single,
                Some(r) => multiply(&r, &single),
            });
        }
        product.unwrap()
    }

    /// L'etat a-t-il un predecesseur ? PyPhi leve `StateUnreachableError` quand non.
    pub fn reachable(&self) -> bool {
        (0..1usize << self.net.size).any(|sigma| {
            let st: Vec<usize> = (0..self.net.size)
                .map(|i| if self.nodes.contains(&i) { (sigma >> i) & 1 } else { self.state[i] })
                .collect();
            let line = &self.net.tpm[state_index(&st)];
            self.nodes.iter().all(|&m| (line[m] - self.state[m] as f64).abs() < 1.0)
        })
    }
}

fn parent_index(inputs: &[usize], bit: impl Fn(usize) -> usize) -> usize {
    inputs.iter().enumerate().map(|(j, &i)| bit(i) << j).sum()
}

// ------------------------------------------------------------------ repertoires

/// Repertoire d'un purview vide : l'element neutre du produit.
fn neutral() -> Repertoire {
    Repertoire { purview: Vec::new(), values: vec![1.0] }
}

fn max_entropy(pur: &[usize]) -> Repertoire {
    let n = 1usize << pur.len();
    Repertoire { purview: pur.to_vec(), values: vec![1.0 / n as f64; n] }
}

fn union(a: &[usize], b: &[usize]) -> Vec<usize> {
    let mut u: Vec<usize> = a.iter().chain(b).copied().collect();
    u.sort_unstable();
    u.dedup();
    u
}

/// Les valeurs d'un repertoire, relues sur un purview qui le contient.
fn broadcast(r: &Repertoire, target: &[usize]) -> Vec<f64> {
    let pos: Vec<usize> =
        r.purview.iter().map(|n| target.iter().position(|t| t == n).unwrap()).collect();
    (0..1usize << target.len())
        .map(|i| r.values[pos.iter().enumerate().map(|(j, &p)| ((i >> p) & 1) << j).sum::<usize>()])
        .collect()
}

fn multiply(a: &Repertoire, b: &Repertoire) -> Repertoire {
    let purview = union(&a.purview, &b.purview);
    let values =
        broadcast(a, &purview).iter().zip(broadcast(b, &purview)).map(|(x, y)| x * y).collect();
    Repertoire { purview, values }
}

/// Rangement d'un tableau NumPy : `F`, le premier axe varie le plus vite ; `C`, le dernier.
///
/// NumPy additionne dans l'ordre de la memoire. Le dernier bit d'un repertoire en depend, et
/// avec lui la question « ce concept a-t-il change ? », que PyPhi tranche a l'egalite stricte.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Memory {
    F,
    C,
}

impl Memory {
    /// L'element de rang `offset` en memoire, dans la numerotation des etats.
    fn index(self, offset: usize, axes: usize) -> usize {
        match self {
            Memory::F => offset,
            Memory::C => (0..axes).map(|b| ((offset >> b) & 1) << (axes - 1 - b)).sum(),
        }
    }
}

/// `np.sum` d'un tableau contigu : par paquets de huit des qu'il compte huit nombres.
fn np_sum(a: &[f64]) -> f64 {
    if a.len() < 8 {
        return a.iter().fold(0.0, |s, x| s + x);
    }
    let mut r = [0.0; 8];
    r.copy_from_slice(&a[..8]);
    let whole = a.len() - a.len() % 8;
    for block in a[8..whole].chunks_exact(8) {
        for (x, y) in r.iter_mut().zip(block) {
            *x += y;
        }
    }
    let s = ((r[0] + r[1]) + (r[2] + r[3])) + ((r[4] + r[5]) + (r[6] + r[7]));
    a[whole..].iter().fold(s, |s, x| s + x)
}

/// `a.sum(axes)` sur des axes de longueur deux : les axes sommes qui varient le plus vite
/// passent d'un bloc dans [`np_sum`], les autres s'accumulent.
fn np_reduce(values: &[f64], drop: &[bool], memory: Memory) -> Vec<f64> {
    let axes = drop.len();
    let fast = |b: usize| if memory == Memory::F { drop[b] } else { drop[axes - 1 - b] };
    let run = (0..axes).take_while(|&b| fast(b)).count();
    let kept: Vec<usize> = (0..axes).filter(|&j| !drop[j]).collect();
    let mut out = vec![0.0; 1 << kept.len()];
    for outer in 0..1usize << (axes - run) {
        let at = |r: usize| memory.index(outer << run | r, axes);
        let block: Vec<f64> = (0..1usize << run).map(|r| values[at(r)]).collect();
        let first = at(0);
        let k: usize = kept.iter().enumerate().map(|(b, &j)| ((first >> j) & 1) << b).sum();
        out[k] += np_sum(&block);
    }
    out
}

/// `pyphi.tpm.marginalize_out` : la moyenne sur les axes `drop`.
fn marginalize_out(values: &[f64], drop: &[bool], memory: Memory) -> Vec<f64> {
    let count = (1usize << drop.iter().filter(|&&d| d).count()) as f64;
    np_reduce(values, drop, memory).into_iter().map(|x| x / count).collect()
}

/// `a.sum()` d'un repertoire, que PyPhi range toujours en ordre `C`.
fn total(values: &[f64]) -> f64 {
    np_reduce(values, &vec![true; values.len().trailing_zeros() as usize], Memory::C)[0]
}

fn normalize(r: Repertoire) -> Repertoire {
    let s = total(&r.values);
    if s == 0.0 {
        return r;
    }
    Repertoire { values: r.values.iter().map(|x| x / s).collect(), purview: r.purview }
}

/// Probabilite marginale que le noeud soit inactif.
fn marginal_zero(r: &Repertoire, node: usize) -> f64 {
    match r.purview.iter().position(|&n| n == node) {
        None => total(&r.values),
        Some(pos) => {
            let off = (0..r.values.len()).filter(|i| (i >> pos) & 1 == 0).map(|i| r.values[i]);
            total(&off.collect::<Vec<f64>>())
        }
    }
}

// ------------------------------------------------------------------ distances

/// Distance du terrassier entre deux distributions, comme `pyemd.emd`.
///
/// La masse commune reste sur place ; le reste se transporte au moindre cout, masses et
/// couts ramenes a des entiers (un million pour le plus grand) ; la masse en trop se paie au
/// cout le plus fort.
fn emd(d1: &[f64], d2: &[f64], cost: impl Fn(usize, usize) -> f64) -> f64 {
    const MULT: f64 = 1e6;
    let n = d1.len();
    let mut max_c = cost(0, 0);
    let (mut sum_p, mut sum_q) = (0.0, 0.0);
    for i in 0..n {
        sum_p += d1[i];
        sum_q += d2[i];
        for j in 0..n {
            max_c = f64::max(max_c, cost(i, j));
        }
    }
    let (min_sum, max_sum) = (f64::min(sum_p, sum_q), f64::max(sum_p, sum_q));
    if max_sum <= 0.0 || max_c <= 0.0 {
        return 0.0;
    }
    let (pq_norm, c_norm) = (MULT / max_sum, MULT / max_c);
    let entier = |x: f64| (x + 0.5).floor() as i64;
    let mut supply = Vec::new();
    let mut demand = Vec::new();
    for i in 0..n {
        let (p, q) = if d1[i] < d2[i] { (0.0, d2[i] - d1[i]) } else { (d1[i] - d2[i], 0.0) };
        for (mass, list) in [(entier(p * pq_norm), &mut supply), (entier(q * pq_norm), &mut demand)]
        {
            if mass > 0 {
                list.push((i, mass));
            }
        }
    }
    let mass = |l: &[(usize, i64)]| l.iter().map(|x| x.1).sum::<i64>();
    let costs = |a: &[(usize, i64)], b: &[(usize, i64)], flip: bool| -> Vec<Vec<i64>> {
        a.iter()
            .map(|&(i, _)| {
                b.iter()
                    .map(|&(j, _)| {
                        entier(if flip { cost(j, i) } else { cost(i, j) } * c_norm)
                    })
                    .collect()
            })
            .collect()
    };
    let masses = |l: &[(usize, i64)]| l.iter().map(|x| x.1).collect::<Vec<i64>>();
    // Le fournisseur porte la masse la plus lourde.
    let best = if mass(&demand) > mass(&supply) {
        transport(&masses(&demand), &masses(&supply), &costs(&demand, &supply, true))
    } else {
        transport(&masses(&supply), &masses(&demand), &costs(&supply, &demand, false))
    };
    best as f64 / pq_norm / c_norm + (max_sum - min_sum) * max_c
}

/// Transport entier de cout minimal ; ce que `supply` porte en trop reste sans frais.
///
/// Plus courts chemins successifs sur le graphe residuel : la source est `0`, puis viennent
/// les fournisseurs, les demandeurs et le puits.
fn transport(supply: &[i64], demand: &[i64], cost: &[Vec<i64>]) -> i64 {
    let (n, m) = (supply.len(), demand.len());
    let sink = n + m + 1;
    let mut to: Vec<usize> = Vec::new();
    let mut cap: Vec<i64> = Vec::new();
    let mut price: Vec<i64> = Vec::new();
    let mut edges = vec![Vec::new(); sink + 1];
    let mut link = |u: usize, v: usize, c: i64, w: i64| {
        for (a, b, c, w) in [(u, v, c, w), (v, u, 0, -w)] {
            edges[a].push(to.len());
            to.push(b);
            cap.push(c);
            price.push(w);
        }
    };
    for i in 0..n {
        link(0, 1 + i, supply[i], 0);
        for j in 0..m {
            link(1 + i, 1 + n + j, i64::MAX / 4, cost[i][j]);
        }
    }
    for j in 0..m {
        link(1 + n + j, sink, demand[j], 0);
    }
    let mut best = 0;
    loop {
        let mut dist = vec![i64::MAX; sink + 1];
        let mut from = vec![usize::MAX; sink + 1];
        let mut queued = vec![false; sink + 1];
        let mut queue = VecDeque::from([0]);
        dist[0] = 0;
        while let Some(u) = queue.pop_front() {
            queued[u] = false;
            for &e in &edges[u] {
                if cap[e] > 0 && dist[u] + price[e] < dist[to[e]] {
                    dist[to[e]] = dist[u] + price[e];
                    from[to[e]] = e;
                    if !queued[to[e]] {
                        queued[to[e]] = true;
                        queue.push_back(to[e]);
                    }
                }
            }
        }
        if from[sink] == usize::MAX {
            return best;
        }
        // L'arete `e ^ 1` est l'arete inverse de `e`.
        let mut path = Vec::new();
        let mut v = sink;
        while v != 0 {
            path.push(from[v]);
            v = to[from[v] ^ 1];
        }
        let flow = path.iter().map(|&e| cap[e]).min().unwrap();
        for e in path {
            cap[e] -= flow;
            cap[e ^ 1] += flow;
            best += flow * price[e];
        }
    }
}

/// Distance entre deux repertoires : le cout d'un deplacement est le nombre de noeuds qui
/// changent.
fn hamming_emd(a: &Repertoire, b: &Repertoire) -> f64 {
    if a.purview.is_empty() {
        return 0.0;
    }
    emd(&a.values, &b.values, |i, j| (i ^ j).count_ones() as f64)
}

/// `round(x, 6)` de Python : au plus proche sur la valeur binaire exacte, au pair a egalite.
fn round_python(x: f64) -> f64 {
    if !x.is_finite() || x == 0.0 {
        return x;
    }
    let bits = x.abs().to_bits();
    let raw = (bits >> 52) as i32;
    let fraction = bits & ((1 << 52) - 1);
    let (mantissa, exponent) =
        if raw == 0 { (fraction, -1074) } else { (fraction | 1 << 52, raw - 1075) };
    if exponent >= 0 {
        return x; // deja entier
    }
    let shift = -exponent as u32;
    if shift > 120 {
        return 0.0_f64.copysign(x); // tres en dessous d'un demi-millionieme
    }
    let scaled = mantissa as u128 * 10u128.pow(PRECISION as u32);
    let (mut quotient, rest) = (scaled >> shift, scaled & ((1u128 << shift) - 1));
    let half = 1u128 << (shift - 1);
    if rest > half || (rest == half && quotient & 1 == 1) {
        quotient += 1;
    }
    (quotient as f64 / 10f64.powi(PRECISION)).copysign(x)
}

/// `np.float64.__round__` : `rint(x * 10**6) / 10**6`.
fn round_numpy(x: f64) -> f64 {
    let p = 10f64.powi(PRECISION);
    (x * p).round_ties_even() / p
}

/// Distance d'une partition : celle de PyPhi change de formule, et d'arrondi, avec le sens.
fn directional_distance(dir: Direction, a: &Repertoire, b: &Repertoire, size: usize) -> f64 {
    match dir {
        Direction::Cause => round_python(hamming_emd(a, b)),
        Direction::Effect => round_numpy(
            (0..size).fold(0.0, |s, i| s + (marginal_zero(a, i) - marginal_zero(b, i)).abs()),
        ),
    }
}

// ------------------------------------------------------------------ partitions

/// Sous-ensembles dans l'ordre de `itertools.combinations`, des plus petits aux plus grands.
fn powerset(items: &[usize]) -> Vec<Vec<usize>> {
    fn choose(items: &[usize], r: usize, head: &mut Vec<usize>, out: &mut Vec<Vec<usize>>) {
        if r == 0 {
            out.push(head.clone());
            return;
        }
        for i in 0..items.len() {
            head.push(items[i]);
            choose(&items[i + 1..], r - 1, head, out);
            head.pop();
        }
    }
    let mut out = Vec::new();
    for r in 0..=items.len() {
        choose(items, r, &mut Vec::new(), &mut out);
    }
    out
}

type Halves = (Vec<usize>, Vec<usize>);

fn bipartitions(items: &[usize]) -> Vec<Halves> {
    if items.is_empty() {
        return Vec::new();
    }
    (0..1usize << (items.len() - 1))
        .map(|i| {
            let part = |bit| {
                (0..items.len()).filter(|k| (i >> k) & 1 == bit).map(|k| items[k]).collect()
            };
            (part(1), part(0))
        })
        .collect()
}

fn directed_bipartitions(items: &[usize]) -> Vec<Halves> {
    let half = bipartitions(items);
    let back: Vec<Halves> = half.iter().rev().map(|(a, b)| (b.clone(), a.clone())).collect();
    half.into_iter().chain(back).collect()
}

// ------------------------------------------------------------------ connectivite

/// `pyphi.connectivity.block_reducible` : ces connexions se separent-elles en blocs ?
fn block_reducible(cm: &[Vec<u8>], from: &[usize], to: &[usize]) -> bool {
    if from.is_empty() || to.is_empty() {
        return true;
    }
    let sub: Vec<Vec<u8>> =
        from.iter().map(|&i| to.iter().map(|&j| cm[i][j]).collect()).collect();
    if sub.iter().any(|l| l.iter().all(|&c| c == 0))
        || (0..to.len()).any(|j| sub.iter().all(|l| l[j] == 0))
    {
        return true;
    }
    from.len() > 1 && to.len() > 1 && block_cm(&sub)
}

fn block_cm(cm: &[Vec<u8>]) -> bool {
    let sums: Vec<u32> = cm.iter().map(|l| l.iter().map(|&c| c as u32).sum()).collect();
    if sums.contains(&0) || sums.iter().all(|&s| s == 1) {
        return true;
    }
    let cols = cm[0].len();
    let outputs = |rows: &[usize]| -> Vec<usize> {
        (0..cols).filter(|&j| rows.iter().any(|&i| cm[i][j] != 0)).collect()
    };
    let inputs = |sinks: &[usize]| -> Vec<usize> {
        (0..cm.len()).filter(|&i| sinks.iter().any(|&j| cm[i][j] != 0)).collect()
    };
    let top = *sums.iter().max().unwrap();
    let mut sources = vec![sums.iter().position(|&s| s == top).unwrap()];
    let mut feeding = inputs(&outputs(&sources));
    loop {
        if feeding == sources {
            return true;
        }
        sources = feeding;
        let sinks = outputs(&sources);
        feeding = inputs(&sinks);
        if sinks.len() == cols {
            return false;
        }
    }
}

/// Chaque noeud atteint-il tous les autres ?
fn is_strong(cm: &[Vec<u8>], nodes: &[usize]) -> bool {
    let Some(&start) = nodes.first() else { return false };
    let reach = |forward: bool| {
        let mut seen = vec![start];
        let mut k = 0;
        while k < seen.len() {
            let u = seen[k];
            k += 1;
            for &v in nodes {
                let edge = if forward { cm[u][v] } else { cm[v][u] };
                if edge != 0 && !seen.contains(&v) {
                    seen.push(v);
                }
            }
        }
        seen.len() == nodes.len()
    };
    reach(true) && reach(false)
}

// ------------------------------------------------------------------ concepts

/// La cause ou l'effet le plus irreductible d'un mecanisme (`sub.mic`, `sub.mie`).
#[derive(Clone, Debug)]
pub struct Mice {
    /// `phi` : distance au decoupage qui change le moins le repertoire.
    pub phi: f64,
    pub purview: Vec<usize>,
    /// `None` quand aucun purview ne convient.
    pub repertoire: Option<Repertoire>,
}

/// Un concept : un mecanisme, sa cause et son effet.
#[derive(Clone, Debug)]
pub struct Concept {
    pub mechanism: Vec<usize>,
    pub cause: Mice,
    pub effect: Mice,
}

impl Concept {
    /// Le plus petit des deux `phi`.
    pub fn phi(&self) -> f64 {
        f64::min(self.cause.phi, self.effect.phi)
    }
}

/// La partition qui change le moins le repertoire (`find_mip`), ou zero des qu'une ne change
/// rien.
fn minimum_partition(sub: &Subsystem, dir: Direction, mech: &[usize], pur: &[usize]) -> Mice {
    let rep = sub.repertoire(dir, mech, pur);
    let found = |phi| Mice { phi, purview: pur.to_vec(), repertoire: Some((*rep).clone()) };
    if dir == Direction::Cause && rep.values.iter().all(|&x| x == 0.0) {
        return found(0.0); // etat sans predecesseur
    }
    let mut best = f64::INFINITY;
    let purviews = directed_bipartitions(pur);
    for (m0, m1) in bipartitions(mech) {
        for (p0, p1) in &purviews {
            if (m0.is_empty() && p0.is_empty()) || (m1.is_empty() && p1.is_empty()) {
                continue;
            }
            let cut = multiply(&sub.repertoire(dir, &m0, p0), &sub.repertoire(dir, &m1, p1));
            let phi = directional_distance(dir, &rep, &cut, sub.net.size);
            if phi == 0.0 {
                return found(0.0);
            }
            best = f64::min(best, phi);
        }
    }
    found(best)
}

fn mice(sub: &Subsystem, dir: Direction, mech: &[usize]) -> Mice {
    let key = (dir, mask(mech));
    if let Some(known) = sub.found.borrow().get(&key) {
        return known.clone();
    }
    let reducible = |cm: &[Vec<u8>], p: &[usize]| match dir {
        Direction::Cause => block_reducible(cm, p, mech),
        Direction::Effect => block_reducible(cm, mech, p),
    };
    let mut best: Option<Mice> = None;
    for p in powerset(&sub.nodes) {
        if reducible(&sub.net.cm, &p) || reducible(&sub.cm, &p) {
            continue;
        }
        let new = minimum_partition(sub, dir, mech, &p);
        // A `phi` egal, le plus grand purview l'emporte ; a taille egale, le premier vu.
        if best.as_ref().map_or(true, |b| {
            new.phi > b.phi || (new.phi == b.phi && new.purview.len() > b.purview.len())
        }) {
            best = Some(new);
        }
    }
    let best = best.unwrap_or(Mice { phi: 0.0, purview: Vec::new(), repertoire: None });
    if best.phi > 0.0 {
        sub.found.borrow_mut().insert(key, best.clone());
    }
    best
}

/// `pyphi.compute.ces(sub)` : les concepts dont `phi` n'est pas nul.
pub fn ces(sub: &Subsystem) -> Vec<Concept> {
    ces_of(sub, powerset(&sub.nodes).into_iter().filter(|m| !m.is_empty()).collect())
}

fn ces_of(sub: &Subsystem, mut mechanisms: Vec<Vec<usize>>) -> Vec<Concept> {
    mechanisms.sort_by(|a, b| a.len().cmp(&b.len()).then_with(|| a.cmp(b)));
    mechanisms
        .into_iter()
        .map(|m| Concept {
            cause: mice(sub, Direction::Cause, &m),
            effect: mice(sub, Direction::Effect, &m),
            mechanism: m,
        })
        .filter(|c| c.phi() > 0.0)
        .collect()
}

/// Un repertoire etendu a un purview plus grand, les noeuds ajoutes sans contrainte.
fn expand(sub: &Subsystem, dir: Direction, rep: &Repertoire, purview: &[usize]) -> Repertoire {
    let added: Vec<usize> =
        purview.iter().copied().filter(|n| !rep.purview.contains(n)).collect();
    let free = match dir {
        Direction::Cause => Rc::new(max_entropy(&added)),
        Direction::Effect => sub.repertoire(Direction::Effect, &[], &added),
    };
    normalize(multiply(rep, &free))
}

/// Un concept et le sous-systeme ou il vit ; `None` est le concept nul.
type Placed<'a> = (Option<&'a Concept>, &'a Subsystem);

fn concept_distance(a: Placed, b: Placed) -> f64 {
    let side = |dir: Direction| {
        let read = |x: Placed| -> Repertoire {
            x.0.map(|c| if dir == Direction::Cause { &c.cause } else { &c.effect })
                .and_then(|m| m.repertoire.clone())
                .unwrap_or_else(neutral)
        };
        let (ra, rb) = (read(a), read(b));
        let purview = union(&ra.purview, &rb.purview);
        hamming_emd(&expand(a.1, dir, &ra, &purview), &expand(b.1, dir, &rb, &purview))
    };
    side(Direction::Cause) + side(Direction::Effect)
}

/// Meme mecanisme, meme `phi`, memes repertoires (`Concept.emd_eq`).
fn same_concept(a: &Concept, b: &Concept) -> bool {
    a.phi() == b.phi()
        && a.mechanism == b.mechanism
        && a.cause.repertoire == b.cause.repertoire
        && a.effect.repertoire == b.effect.repertoire
}

/// Ce que coute le passage d'une structure cause-effet a une autre.
fn ces_distance(c1: &[Concept], s1: &Subsystem, c2: &[Concept], s2: &Subsystem) -> f64 {
    let only = |a: &[Concept], b: &[Concept]| -> Vec<Concept> {
        a.iter().filter(|x| !b.iter().any(|y| same_concept(x, y))).cloned().collect()
    };
    let (u1, u2) = (only(c1, c2), only(c2, c1));
    if !u1.is_empty() && !u2.is_empty() {
        return round_python(ces_emd(&u1, s1, &u2, s2));
    }
    // Des concepts disparaissent sans que les autres changent : on les ramene au concept nul.
    let (lost, sub) = if c2.len() > c1.len() { (u2, s2) } else { (u1, s1) };
    let mut sum = 0.0;
    let mut from_numpy = false;
    for c in &lost {
        sum += c.phi() * concept_distance((Some(c), sub), (None, sub));
        // Dans PyPhi, ce `phi`-la est un nombre NumPy, et son arrondi s'applique a la somme.
        from_numpy |= c.effect.phi < c.cause.phi;
    }
    if from_numpy {
        round_numpy(sum)
    } else {
        round_python(sum)
    }
}

fn ces_emd(u1: &[Concept], s1: &Subsystem, u2: &[Concept], s2: &Subsystem) -> f64 {
    let (n, m) = (u1.len(), u2.len());
    let size = n + m + 1;
    let between: Vec<Vec<f64>> = u1
        .iter()
        .map(|a| u2.iter().map(|b| concept_distance((Some(a), s1), (Some(b), s2))).collect())
        .collect();
    let max = between.iter().flatten().fold(0.0, |x, &y| f64::max(x, y));
    let to_null: Vec<f64> = u1
        .iter()
        .map(|c| concept_distance((Some(c), s1), (None, s1)))
        .chain(u2.iter().map(|c| concept_distance((Some(c), s2), (None, s2))))
        .collect();
    let mut cost = vec![vec![max + 1.0; size]; size];
    for i in 0..n {
        for j in 0..m {
            cost[i][n + j] = between[i][j];
            cost[n + j][i] = between[i][j];
        }
    }
    for i in 0..n + m {
        cost[size - 1][i] = to_null[i];
        cost[i][size - 1] = to_null[i];
    }
    cost[size - 1][size - 1] = 0.0;
    let mut d1 = vec![0.0; size];
    let mut d2 = vec![0.0; size];
    let (mut sum1, mut sum2) = (0.0, 0.0);
    for (i, c) in u1.iter().enumerate() {
        d1[i] = c.phi();
        sum1 += d1[i];
    }
    for (j, c) in u2.iter().enumerate() {
        d2[n + j] = c.phi();
        sum2 += d2[n + j];
    }
    d2[size - 1] = sum1 - sum2;
    emd(&d1, &d2, |i, j| cost[i][j])
}

// ------------------------------------------------------------------ Phi

fn with_cut_mechanisms(kept: &[Concept], cut: Vec<Vec<usize>>) -> Vec<Vec<usize>> {
    let mut mechs: Vec<Vec<usize>> = kept.iter().map(|c| c.mechanism.clone()).collect();
    for m in cut {
        if !mechs.contains(&m) {
            mechs.push(m);
        }
    }
    mechs
}

fn cut_cm(cm: &[Vec<u8>], from: &[usize], to: &[usize]) -> Vec<Vec<u8>> {
    let mut cm = cm.to_vec();
    for &i in from {
        for &j in to {
            cm[i][j] = 0;
        }
    }
    cm
}

/// `pyphi.compute.phi(sub)` : ce que perd la structure cause-effet au decoupage qui la
/// change le moins.
///
/// Vaut zero pour un systeme qui n'est pas fortement connexe et pour un noeud seul.
pub fn phi(sub: &Subsystem) -> f64 {
    if sub.nodes.len() < 2 || !is_strong(&sub.cm, &sub.nodes) {
        return 0.0;
    }
    let whole = ces(sub);
    if whole.is_empty() {
        return 0.0;
    }
    let mut best = f64::INFINITY;
    for (from, to) in directed_bipartitions(&sub.nodes) {
        if from.is_empty() || to.is_empty() {
            continue;
        }
        let cut = sub.cut(&from, &to);
        let split = powerset(&sub.nodes)
            .into_iter()
            .filter(|m| m.iter().any(|i| from.contains(i)) && m.iter().any(|i| to.contains(i)))
            .collect();
        let parts = ces_of(&cut, with_cut_mechanisms(&whole, split));
        let d = ces_distance(&whole, sub, &parts, &cut);
        if d == 0.0 {
            return 0.0;
        }
        best = f64::min(best, d);
    }
    best
}

/// Un sous-systeme et son `Phi`, tel que [`complexes`] le rend.
#[derive(Clone, Debug, PartialEq)]
pub struct Complex {
    pub nodes: Vec<usize>,
    pub phi: f64,
}

/// `pyphi.compute.complexes(net, state)` : les sous-systemes dont `Phi` n'est pas nul, des
/// plus grands aux plus petits.
pub fn complexes(net: &Network, state: &[usize]) -> Vec<Complex> {
    // Un noeud sans entree ou sans sortie n'entre dans aucun complexe. PyPhi part des
    // derniers noeuds : l'ordre de la liste en depend.
    let linked: Vec<usize> = (0..net.size)
        .rev()
        .filter(|&i| net.cm[i].contains(&1) && net.cm.iter().any(|l| l[i] == 1))
        .collect();
    let mut systems = powerset(&linked);
    systems.sort_by_key(|s| std::cmp::Reverse(s.len())); // stable
    systems
        .into_iter()
        .map(|nodes| Subsystem::new(net, state, &nodes))
        .map(|sub| Complex { phi: phi(&sub), nodes: sub.nodes })
        .filter(|c| c.phi > 0.0)
        .collect()
}

/// `pyphi.compute.major_complex(net, state)` : le complexe de plus grand `Phi` ; a egalite
/// le plus grand, puis celui dont les noeuds viennent en dernier. Sans complexe, aucun noeud
/// et `Phi` nul.
pub fn major_complex(net: &Network, state: &[usize]) -> Complex {
    complexes(net, state)
        .into_iter()
        .max_by(|a, b| {
            a.phi
                .total_cmp(&b.phi)
                .then(a.nodes.len().cmp(&b.nodes.len()))
                .then_with(|| a.nodes.cmp(&b.nodes))
        })
        .unwrap_or(Complex { nodes: Vec::new(), phi: 0.0 })
}

// ------------------------------------------------------------------ TPM

/// `pyphi.convert.state_by_node2state_by_state(tpm)`.
pub fn state_by_node2state_by_state(tpm: &[Vec<f64>]) -> Vec<Vec<f64>> {
    let states = tpm.len();
    tpm.iter()
        .map(|line| {
            (0..states)
                .map(|c| {
                    line.iter()
                        .enumerate()
                        .fold(1.0, |p, (i, &x)| p * if (c >> i) & 1 == 1 { x } else { 1.0 - x })
                })
                .collect()
        })
        .collect()
}

/// `pyphi.convert.state_by_state2state_by_node(tpm)`.
pub fn state_by_state2state_by_node(sbs: &[Vec<f64>]) -> Vec<Vec<f64>> {
    let nodes = sbs.len().trailing_zeros() as usize;
    sbs.iter()
        .map(|line| {
            (0..nodes)
                .map(|i| {
                    let on = line.iter().enumerate().map(|(c, x)| x * ((c >> i) & 1) as f64);
                    np_sum(&on.collect::<Vec<f64>>())
                })
                .collect()
        })
        .collect()
}

/// La TPM se factorise-t-elle noeud par noeud ? PyPhi ecarte les agregations ou elle ne le
/// fait pas (`ConditionallyDependentError`).
fn conditionally_independent(sbs: &[Vec<f64>]) -> bool {
    let back = state_by_node2state_by_state(&state_by_state2state_by_node(sbs));
    sbs.iter()
        .zip(&back)
        .all(|(a, b)| a.iter().zip(b).all(|(x, y)| (x - y).abs() <= 1e-8))
}

// ------------------------------------------------------------------ agregation

/// Partitions de `{0..n-1}` dans l'ordre de `pyphi.partition_lists` : `01|2` se lit
/// `((0, 1), (2,))`. L'ordre compte, PyPhi garde le premier des ex aequo.
const PARTITIONS: [&str; 6] = [
    "",
    "0",
    "0|1",
    "01|2 02|1 0|12 0|1|2",
    "012|3 013|2 01|23 01|2|3 023|1 02|13 02|1|3 03|12 0|123 0|12|3 03|1|2 0|13|2 0|1|23 \
     0|1|2|3",
    "0123|4 0124|3 012|34 012|3|4 0134|2 013|24 013|2|4 014|23 01|234 01|23|4 014|2|3 \
     01|24|3 01|2|34 01|2|3|4 0234|1 023|14 023|1|4 024|13 02|134 02|13|4 024|1|3 02|14|3 \
     02|1|34 02|1|3|4 034|12 03|124 03|12|4 04|123 0|1234 0|123|4 04|12|3 0|124|3 0|12|34 \
     0|12|3|4 034|1|2 03|14|2 03|1|24 03|1|2|4 04|13|2 0|134|2 0|13|24 0|13|2|4 04|1|23 \
     0|14|23 0|1|234 0|1|23|4 04|1|2|3 0|14|2|3 0|1|24|3 0|1|2|34 0|1|2|3|4",
];

fn partitions(n: usize) -> Vec<Vec<Vec<usize>>> {
    assert!(n < PARTITIONS.len(), "agregation portee jusqu'a cinq noeuds");
    PARTITIONS[n]
        .split_whitespace()
        .map(|p| {
            p.split('|').map(|g| g.bytes().map(|c| (c - b'0') as usize).collect()).collect()
        })
        .collect()
}

/// `pyphi.macro.CoarseGrain` : des groupes de noeuds, et l'etat de chaque groupe selon le
/// nombre de ses noeuds actifs.
#[derive(Clone, Debug, PartialEq)]
pub struct CoarseGrain {
    /// Les noeuds de chaque groupe.
    pub partition: Vec<Vec<usize>>,
    /// Pour chaque groupe, les nombres de noeuds actifs qui donnent 0, puis ceux qui
    /// donnent 1.
    pub grouping: Vec<[Vec<usize>; 2]>,
}

impl CoarseGrain {
    /// Les noeuds couverts, croissants.
    pub fn micro_indices(&self) -> Vec<usize> {
        let mut all = self.partition.concat();
        all.sort_unstable();
        all
    }

    /// `coarse_grain.macro_state(state)` : l'etat des groupes, `micro` portant les noeuds
    /// couverts dans l'ordre.
    pub fn macro_state(&self, micro: &[usize]) -> Vec<usize> {
        let nodes = self.micro_indices();
        self.partition
            .iter()
            .zip(&self.grouping)
            .map(|(group, sums)| {
                let on: usize =
                    group.iter().map(|g| micro[nodes.iter().position(|n| n == g).unwrap()]).sum();
                usize::from(!sums[0].contains(&on))
            })
            .collect()
    }

    fn macro_tpm_sbs(&self, sbs: &[Vec<f64>]) -> Vec<Vec<f64>> {
        let micro = all_states(self.micro_indices().len());
        let map: Vec<usize> =
            micro.iter().map(|s| state_index(&self.macro_state(s))).collect();
        let states = 1usize << self.partition.len();
        let mut out = vec![vec![0.0; states]; states];
        for (p, line) in sbs.iter().enumerate() {
            for (c, x) in line.iter().enumerate() {
                out[map[p]][map[c]] += x;
            }
        }
        for line in &mut out {
            let sum = np_sum(line);
            if sum != 0.0 {
                line.iter_mut().for_each(|x| *x /= sum);
            }
        }
        out
    }

    /// `coarse_grain.macro_tpm(tpm)` : la TPM des groupes, etat par noeud. `None` quand elle
    /// ne se factorise pas par groupe (PyPhi leve `ConditionallyDependentError`).
    pub fn macro_tpm(&self, tpm: &[Vec<f64>]) -> Option<Vec<Vec<f64>>> {
        let sbs = self.macro_tpm_sbs(&state_by_node2state_by_state(tpm));
        conditionally_independent(&sbs).then(|| state_by_state2state_by_node(&sbs))
    }

    /// La partition comme Python l'ecrit : `((0, 1), (2, 3))`, `((0, 1),)`.
    pub fn py_partition(&self) -> String {
        let groups: Vec<String> = self.partition.iter().map(|g| py_tuple(g)).collect();
        py_tuple(&groups)
    }
}

fn py_tuple<T: ToString>(items: &[T]) -> String {
    let inner: Vec<String> = items.iter().map(T::to_string).collect();
    format!("({}{})", inner.join(", "), if items.len() == 1 { "," } else { "" })
}

/// `pyphi.macro.all_coarse_grains(indices)`, dans l'ordre de PyPhi.
pub fn all_coarse_grains(indices: &[usize]) -> Vec<CoarseGrain> {
    let mut out = Vec::new();
    let mut lists = partitions(indices.len());
    // PyPhi met le groupe unique a la place de la derniere partition (tous separes).
    if let Some(last) = lists.last_mut() {
        *last = vec![(0..indices.len()).collect()];
    }
    for partition in lists {
        let choices: Vec<Vec<[Vec<usize>; 2]>> = partition
            .iter()
            .map(|g| {
                if g.len() == 1 {
                    return vec![[vec![0], vec![1]]];
                }
                partitions(g.len() + 1)
                    .into_iter()
                    .filter_map(|p| <[Vec<usize>; 2]>::try_from(p).ok())
                    .collect()
            })
            .collect();
        // Produit cartesien, le dernier groupe varie le plus vite.
        let mut rows: Vec<Vec<[Vec<usize>; 2]>> = vec![Vec::new()];
        for c in &choices {
            rows = rows
                .iter()
                .flat_map(|r| {
                    c.iter().map(move |x| r.iter().cloned().chain([x.clone()]).collect())
                })
                .collect();
        }
        let partition: Vec<Vec<usize>> =
            partition.iter().map(|g| g.iter().map(|&k| indices[k]).collect()).collect();
        out.extend(rows.into_iter().map(|grouping| CoarseGrain {
            partition: partition.clone(),
            grouping,
        }));
    }
    out
}

/// La TPM d'un sous-systeme, etat par noeud, lignes et colonnes prises dans `nodes`.
fn subsystem_tpm(net: &Network, state: &[usize], cm: Vec<Vec<u8>>, nodes: &[usize]) -> Vec<Vec<f64>> {
    let sub = Subsystem::with_cm(net, state, cm, nodes);
    (0..1usize << nodes.len())
        .map(|s| {
            nodes
                .iter()
                .map(|&m| {
                    sub.node_on[m][parent_index(&sub.inputs[m], |i| {
                        (s >> nodes.iter().position(|&n| n == i).unwrap()) & 1
                    })]
                })
                .collect()
        })
        .collect()
}

/// Le `Phi` d'une agregation ; `None` quand PyPhi l'ecarte. Les coupes portent sur les
/// noeuds, avant l'agregation.
fn macro_phi(net: &Network, state: &[usize], system: &[usize], cg: &CoarseGrain) -> Option<f64> {
    let macro_sub = |cm: Vec<Vec<u8>>, check: bool| {
        let tpm = subsystem_tpm(net, state, cm, system);
        let sbs = cg.macro_tpm_sbs(&state_by_node2state_by_state(&tpm));
        if check && !conditionally_independent(&sbs) {
            return None;
        }
        let micro: Vec<usize> = system.iter().map(|&i| state[i]).collect();
        let groups = cg.partition.len();
        let coarse = Network::from_state_by_state(&sbs, vec![vec![1; groups]; groups]);
        Some(Subsystem::whole(&coarse, &cg.macro_state(&micro)))
    };
    let sub = macro_sub(net.cm.clone(), true)?;
    if system.len() < 2 {
        return Some(0.0);
    }
    let whole = ces(&sub);
    if whole.is_empty() {
        return Some(0.0);
    }
    let mut best = f64::INFINITY;
    for (from, to) in directed_bipartitions(system) {
        if from.is_empty() || to.is_empty() {
            continue;
        }
        let cut = macro_sub(cut_cm(&net.cm, &from, &to), false)?;
        let split = powerset(&sub.nodes)
            .into_iter()
            .filter(|m| {
                let touches =
                    |side: &[usize]| m.iter().any(|&g| cg.partition[g].iter().any(|i| side.contains(i)));
                touches(&from) && touches(&to)
            })
            .collect();
        let parts = ces_of(&cut, with_cut_mechanisms(&whole, split));
        let d = ces_distance(&whole, &sub, &parts, &cut);
        if d == 0.0 {
            return Some(0.0);
        }
        best = f64::min(best, d);
    }
    Some(best)
}

/// `pyphi.macro.MacroNetwork` : l'agregation de plus grand `Phi`.
#[derive(Clone, Debug)]
pub struct MacroNetwork {
    /// Le sous-systeme agrege.
    pub system: Vec<usize>,
    pub coarse_grain: CoarseGrain,
    pub phi: f64,
    /// `Phi` du complexe majeur du reseau : ce n'est pas toujours le reseau entier.
    pub micro_phi: f64,
}

impl MacroNetwork {
    /// `phi - micro_phi`, arrondi comme PyPhi.
    pub fn emergence(&self) -> f64 {
        round_python(self.phi - self.micro_phi)
    }
}

/// `pyphi.macro.emergence(net, state, do_blackbox=False)` : l'agregation de plus grand
/// `Phi`, sur tous les sous-systemes.
pub fn emergence(net: &Network, state: &[usize]) -> MacroNetwork {
    let micro_phi = major_complex(net, state).phi;
    let mut best: Option<MacroNetwork> = None;
    for system in powerset(&(0..net.size).collect::<Vec<_>>()) {
        for coarse_grain in all_coarse_grains(&system) {
            let Some(phi) = macro_phi(net, state, &system, &coarse_grain) else { continue };
            if best.as_ref().map_or(true, |b| phi - b.phi > EPSILON) {
                best = Some(MacroNetwork { system: system.clone(), coarse_grain, phi, micro_phi });
            }
        }
    }
    best.expect("un reseau a au moins un noeud")
}

/// Une ligne de `phi_by_grain`.
#[derive(Clone, Debug)]
pub struct Grain {
    /// Nombre d'elements : les noeuds, ou les groupes de l'agregation.
    pub size: usize,
    pub phi: f64,
    pub system: Vec<usize>,
    /// `None` pour le sous-systeme lui-meme, sans agregation.
    pub coarse_grain: Option<CoarseGrain>,
}

/// `pyphi.macro.phi_by_grain(net, state)` : le `Phi` de chaque sous-systeme et de chacune de
/// ses agregations.
pub fn phi_by_grain(net: &Network, state: &[usize]) -> Vec<Grain> {
    let mut out = Vec::new();
    for system in powerset(&(0..net.size).collect::<Vec<_>>()) {
        if system.is_empty() {
            continue;
        }
        out.push(Grain {
            size: system.len(),
            phi: phi(&Subsystem::new(net, state, &system)),
            system: system.clone(),
            coarse_grain: None,
        });
        for cg in all_coarse_grains(&system) {
            if let Some(phi) = macro_phi(net, state, &system, &cg) {
                out.push(Grain {
                    size: cg.partition.len(),
                    phi,
                    system: system.clone(),
                    coarse_grain: Some(cg),
                });
            }
        }
    }
    out
}

/// Entropie de Shannon, en bits.
pub fn entropy(p: &[f64]) -> f64 {
    p.iter().filter(|&&x| x > 0.0).fold(0.0, |h, x| h - x * x.log2())
}

/// `pyphi.macro.effective_info(net)` : l'information effective, en bits.
pub fn effective_info(net: &Network) -> f64 {
    let sbs = state_by_node2state_by_state(&net.tpm);
    let states = sbs.len() as f64;
    let mean: Vec<f64> =
        (0..sbs.len()).map(|c| sbs.iter().fold(0.0, |s, l| s + l[c] / states)).collect();
    entropy(&mean) - sbs.iter().map(|l| entropy(l)).sum::<f64>() / states
}

/// Les reseaux de `pyphi.examples` que les carnets emploient.
pub mod examples {
    use super::Network;

    /// `pyphi.examples.xor_network()` : chaque noeud est le OU exclusif des deux autres.
    pub fn xor_network() -> Network {
        let tpm = (0..8usize)
            .map(|s| {
                let b = |i: usize| (s >> i) & 1;
                vec![(b(1) ^ b(2)) as f64, (b(0) ^ b(2)) as f64, (b(0) ^ b(1)) as f64]
            })
            .collect();
        Network::new(tpm, vec![vec![0, 1, 1], vec![1, 0, 1], vec![1, 1, 0]])
    }

    /// `pyphi.examples.basic_network()` : `A = B ou C`, `B = C`, `C = A ou exclusif B`.
    pub fn basic_network() -> Network {
        let tpm = (0..8usize)
            .map(|s| {
                let b = |i: usize| (s >> i) & 1;
                vec![(b(1) | b(2)) as f64, b(2) as f64, (b(0) ^ b(1)) as f64]
            })
            .collect();
        Network::new(tpm, vec![vec![0, 0, 1], vec![1, 0, 1], vec![1, 1, 0]])
    }

    /// `pyphi.examples.macro_network()` : quatre noeuds bruites, dont deux paires.
    pub fn macro_network() -> Network {
        let tpm = (0..16usize)
            .map(|s| {
                let ab = if s & 0b1100 == 0b1100 { 1.0 } else { 0.3 };
                let cd = if s & 0b0011 == 0b0011 { 1.0 } else { 0.3 };
                vec![ab, ab, cd, cd]
            })
            .collect();
        Network::fully_connected(tpm)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn net(rows: &[[u8; 3]]) -> Network {
        Network::fully_connected(
            rows.iter().map(|r| r.iter().map(|&x| f64::from(x)).collect()).collect(),
        )
    }

    fn landscape(net: &Network) -> Vec<String> {
        all_states(net.size)
            .iter()
            .map(|s| format!("{:.6}", phi(&Subsystem::whole(net, s))))
            .collect()
    }

    /// Les sorties du carnet ICT-02 (PyPhi 1.2.0), cellules 8 et 26.
    #[test]
    fn phi_of_every_state_as_pyphi() {
        let andor = net(&[
            [0, 0, 0], [0, 0, 1], [1, 0, 1], [1, 0, 0], [1, 1, 0], [1, 1, 1], [1, 1, 1], [1, 1, 0],
        ]);
        let got: Vec<String> = all_states(3)
            .iter()
            .map(|s| format!("{:.4}", phi(&Subsystem::whole(&andor, s))))
            .collect();
        assert_eq!(
            got,
            ["0.1875", "2.3125", "0.1875", "0.1875", "0.1875", "0.6875", "0.1875", "0.1875"]
        );
        assert_eq!(landscape(&examples::xor_network()), ["1.874999"; 8]);
        let mut permuted = examples::xor_network().tpm;
        permuted.iter_mut().for_each(|l| l.swap(1, 2));
        assert_eq!(landscape(&Network::fully_connected(permuted)), ["1.249999"; 8]);
        let copy = net(&[
            [0, 0, 0], [0, 0, 1], [1, 0, 0], [1, 0, 1], [0, 1, 0], [0, 1, 1], [1, 1, 0], [1, 1, 1],
        ]);
        assert_eq!(landscape(&copy), ["1.000000"; 8]);
        let acyclic = net(&[
            [0, 0, 0], [0, 1, 0], [0, 0, 1], [0, 1, 1], [0, 0, 0], [0, 1, 0], [0, 0, 1], [0, 1, 1],
        ]);
        assert_eq!(landscape(&acyclic), ["0.000000"; 8]);
    }

    /// Les sorties du carnet ICT-04 (PyPhi 1.2.0), cellules 4, 7, 12 et 17.
    #[test]
    fn emergence_as_pyphi() {
        let row = |net: &Network, state: &[usize]| {
            let m = emergence(net, state);
            format!(
                "{:.6} {:.6} {:+.6} {}",
                m.micro_phi, m.phi, m.emergence(), m.coarse_grain.py_partition()
            )
        };
        let hoel = examples::macro_network();
        assert_eq!(row(&hoel, &[0; 4]), "0.113889 0.597212 +0.483323 ((0, 1), (2, 3))");
        assert_eq!(format!("{:.4}", effective_info(&hoel)), "1.1486");
        let short = |net: &Network, state: &[usize]| {
            let m = emergence(net, state);
            format!(
                "{:.4} {:.4} {:+.4} {}",
                m.micro_phi, m.phi, m.emergence(), m.coarse_grain.py_partition()
            )
        };
        assert_eq!(short(&examples::xor_network(), &[0; 3]), "1.8750 0.5000 -1.3750 ((0, 1),)");
        assert_eq!(
            short(&examples::basic_network(), &[1, 0, 0]),
            "2.3125 0.5208 -1.7917 ((0,), (1, 2))"
        );
        let noise = Network::fully_connected(vec![vec![0.5; 4]; 16]);
        assert_eq!(row(&noise, &[0; 4]), "0.000000 0.000000 +0.000000 ((0,),)");
    }

    /// Le paysage des agregations du carnet ICT-04, cellules 20 et 23.
    #[test]
    fn phi_by_grain_as_pyphi() {
        let hoel = examples::macro_network();
        let all = phi_by_grain(&hoel, &[0; 4]);
        let mut full: Vec<&Grain> =
            all.iter().filter(|g| g.system.len() == 4 && g.coarse_grain.is_some()).collect();
        assert_eq!(full.len(), 26);
        let best = |n: usize| {
            full.iter().filter(|g| g.size == n).map(|g| g.phi).fold(0.0, f64::max)
        };
        assert_eq!([best(1), best(2), best(3)].map(|x| format!("{x:.6}")),
                   ["0.379520", "0.597212", "0.194673"]);
        let mean = full.iter().map(|g| g.phi).sum::<f64>() / 26.0;
        assert_eq!(format!("{mean:.6}"), "0.072101");
        full.sort_by(|a, b| a.phi.total_cmp(&b.phi));
        assert_eq!(format!("{:.6}", (full[12].phi + full[13].phi) / 2.0), "0.013227");
        let pairs = vec![vec![0, 1], vec![2, 3]];
        let same: Vec<String> = full
            .iter()
            .filter(|g| g.coarse_grain.as_ref().unwrap().partition == pairs)
            .map(|g| format!("{:.6}", g.phi))
            .collect();
        assert_eq!(same, ["0.003298", "0.003298", "0.009524", "0.012250", "0.012250", "0.027843",
                          "0.086208", "0.086208", "0.597212"]);

        let winner = full[25].coarse_grain.as_ref().unwrap();
        let coarse = Network::fully_connected(winner.macro_tpm(&hoel.tpm).unwrap());
        assert_eq!(format!("{:.4}", effective_info(&coarse)), "1.5518");
    }

    /// `pyphi.examples.basic_network()` dans l'etat `(1, 0, 0)`, lu dans PyPhi 1.2.0.
    #[test]
    fn concepts_and_complexes_as_pyphi() {
        let net = examples::basic_network();
        let sub = Subsystem::whole(&net, &[1, 0, 0]);
        let found: Vec<String> = ces(&sub)
            .iter()
            .map(|c| {
                format!(
                    "{:?} {:?} {:?}{:?} {:?}{:?}",
                    c.mechanism, c.phi(), c.cause.phi, c.cause.purview, c.effect.phi, c.effect.purview
                )
            })
            .collect();
        assert_eq!(found, [
            "[1] 0.25 0.5[2] 0.25[0]",
            "[2] 0.5 0.5[0, 1] 0.5[1]",
            "[0, 1] 0.333333 0.333333[1, 2] 0.5[2]",
            "[0, 1, 2] 0.5 0.5[0, 1, 2] 0.5[0, 1, 2]",
        ]);
        let all: Vec<(Vec<usize>, f64)> =
            complexes(&net, &[1, 0, 0]).into_iter().map(|c| (c.nodes, c.phi)).collect();
        assert_eq!(all, [(vec![0, 1, 2], 2.3125), (vec![1, 2], 1.0), (vec![0, 2], 1.0)]);
        assert_eq!(major_complex(&net, &[1, 0, 0]).nodes, [0, 1, 2]);
        assert_eq!(sub.effect_repertoire(&[0, 1], &[1, 2]).values, [0.0, 0.0, 0.5, 0.5]);
        assert!(sub.reachable());
        let zeros = Network::fully_connected(vec![vec![0.0; 2]; 4]);
        assert!(!Subsystem::whole(&zeros, &[1, 0]).reachable());
    }

    /// Deux reseaux tires au hasard ou le dernier bit decide : l'ordre des additions de NumPy
    /// pour le premier, les causes et les effets herites a la coupe pour le second.
    #[test]
    fn last_bit_as_pyphi() {
        let read = |nodes: usize, tenths: &str| {
            let values: Vec<f64> =
                tenths.split(' ').map(|x| x.parse::<f64>().unwrap() / 10.0).collect();
            Network::fully_connected(values.chunks(nodes).map(<[f64]>::to_vec).collect())
        };
        let three = read(3, "10 5 0 0 5 0 0 0 0 3 3 10 0 5 10 3 3 0 3 0 0 0 3 3");
        assert_eq!(phi(&Subsystem::whole(&three, &[1, 0, 0])), 0.12424);
        assert_eq!(major_complex(&three, &[1, 0, 0]), Complex { nodes: vec![0, 2], phi: 0.2125 });
        let four = read(4, "3 5 10 3 3 3 0 0 0 10 3 0 0 10 5 5 5 0 3 3 10 10 10 10 5 10 5 3 3 3 3 5 \
                            3 3 5 10 3 5 3 5 0 10 5 3 5 5 3 0 10 10 0 10 10 3 0 0 10 5 10 10 5 5 0 3");
        assert_eq!(phi(&Subsystem::whole(&four, &[0, 0, 1, 0])), 1.100734);
        assert_eq!(phi(&Subsystem::new(&four, &[0, 0, 1, 0], &[1, 2, 3])), 0.449934);
    }

    #[test]
    fn rounding_follows_python_and_numpy() {
        // 0.1875 + 0.333333 * 1.5 + 1.625 : juste sous le milieu en binaire.
        let x = 0.1875 + 0.333333 * 1.5 + 1.625;
        assert_eq!((round_python(x), round_numpy(x)), (2.312499, 2.3125));
        assert_eq!(round_python(0.0078125), 0.007812); // egalite exacte : au pair
        assert_eq!(round_python(-1.0 / 3.0), -0.333333);
        assert_eq!(round_python(1e-300), 0.0);
    }

    #[test]
    fn transport_leaves_the_surplus_and_reroutes() {
        assert_eq!(transport(&[3, 3], &[3, 2], &[vec![1, 2], vec![1, 9]]), 2 * 2 + 1 + 2 * 1);
        assert_eq!(transport(&[], &[], &[]), 0);
    }

    #[test]
    fn coarse_grains_follow_the_order_of_pyphi() {
        assert_eq!(all_coarse_grains(&[]).len(), 0);
        let one = all_coarse_grains(&[2]);
        assert_eq!((one.len(), one[0].py_partition()), (1, "((2,),)".to_string()));
        let two: Vec<_> = all_coarse_grains(&[0, 1]).into_iter().map(|c| c.grouping).collect();
        assert_eq!(two, [
            vec![[vec![0, 1], vec![2]]],
            vec![[vec![0, 2], vec![1]]],
            vec![[vec![0], vec![1, 2]]],
        ]);
    }
}
