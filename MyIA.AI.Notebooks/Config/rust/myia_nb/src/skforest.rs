//! Replique deterministe des tirages et de la foret aleatoire de scikit-learn 1.8.0.
//!
//! Aucune crate Rust ne redonne la foret de scikit-learn avec ses probabilites
//! de feuille : smartcore 0.7.0 ne vote que par classes majoritaires et ne sait
//! pas relire la graine d'un entrainement Python. Ce module replique la chaine
//! complete, tir pour tir, pour que le carnet Rust affiche les memes nombres que
//! le carnet Python :
//!
//! - `Mt19937` : le generateur "legacy" de NumPy (`np.random.RandomState`), avec
//!   son rejet masque pour `randint` et sa permutation ;
//! - `stratified_shuffle_split` : `train_test_split(..., stratify=y)` ;
//! - `stratified_kfold` : `StratifiedKFold(n_splits)` sans melange ;
//! - `Forest` : `RandomForestClassifier` en classification binaire, reglages par
//!   defaut (bootstrap, `max_features="sqrt"`, critere de Gini, arbre developpe
//!   jusqu'aux feuilles pures) et proportion de classe 1 de chaque feuille.
//!
//! Les valeurs sont lues en `f32`, comme scikit-learn avant de batir un arbre.

use std::cmp::Ordering;

/// Borne des graines d'estimateurs : `np.iinfo(np.int32).max`.
pub const MAX_INT: u32 = i32::MAX as u32;

pub const RAND_R_MAX: u32 = i32::MAX as u32;
const FEATURE_THRESHOLD: f32 = 1e-7;
const EPSILON: f64 = f64::EPSILON;

/// Generateur MT19937 de `np.random.RandomState` (API "legacy" de NumPy).
#[derive(Clone)]
pub struct Mt19937 {
    mt: [u32; 624],
    index: usize,
}

impl Mt19937 {
    pub fn new(seed: u32) -> Mt19937 {
        let mut mt = [0u32; 624];
        mt[0] = seed;
        let mut i = 1usize;
        while i < 624 {
            mt[i] = 1812433253u32
                .wrapping_mul(mt[i - 1] ^ (mt[i - 1] >> 30))
                .wrapping_add(i as u32);
            i += 1;
        }
        Mt19937 { mt, index: 624 }
    }

    /// Amorcage par un tableau de mots (`init_by_array` de la reference
    /// MT19937). CPython `random.seed(int)` l'emploie avec les mots de 32 bits
    /// de la graine, du poids faible au poids fort ; `np.random.seed` avec une
    /// suite l'emploie aussi. Une suite vide vaut `[0]`.
    pub fn from_key(key: &[u32]) -> Mt19937 {
        let key: &[u32] = if key.is_empty() { &[0] } else { key };
        let mut g = Mt19937::new(19_650_218);
        let mt = &mut g.mt;
        let mut i = 1usize;
        let mut j = 0usize;
        for _ in 0..624usize.max(key.len()) {
            mt[i] = (mt[i] ^ (mt[i - 1] ^ (mt[i - 1] >> 30)).wrapping_mul(1_664_525))
                .wrapping_add(key[j])
                .wrapping_add(j as u32);
            i += 1;
            j += 1;
            if i >= 624 {
                mt[0] = mt[623];
                i = 1;
            }
            if j >= key.len() {
                j = 0;
            }
        }
        for _ in 0..623 {
            mt[i] = (mt[i] ^ (mt[i - 1] ^ (mt[i - 1] >> 30)).wrapping_mul(1_566_083_941))
                .wrapping_sub(i as u32);
            i += 1;
            if i >= 624 {
                mt[0] = mt[623];
                i = 1;
            }
        }
        mt[0] = 0x8000_0000;
        g
    }

    fn regenerate(&mut self) {
        let n = 624usize;
        let m = 397usize;
        let upper: u32 = 0x8000_0000;
        let lower: u32 = 0x7fff_ffff;
        for i in 0..n {
            let y = (self.mt[i] & upper) | (self.mt[(i + 1) % n] & lower);
            let mut v = self.mt[(i + m) % n] ^ (y >> 1);
            if y & 1 == 1 {
                v ^= 0x9908_b0df;
            }
            self.mt[i] = v;
        }
        self.index = 0;
    }

    /// Mot de 32 bits tempere.
    pub fn next_u32(&mut self) -> u32 {
        if self.index == 624 {
            self.regenerate();
        }
        let mut y = self.mt[self.index];
        self.index += 1;
        y ^= y >> 11;
        y ^= (y << 7) & 0x9d2c_5680;
        y ^= (y << 15) & 0xefc6_0000;
        y ^= y >> 18;
        y
    }

    /// `randint(low, high)` : rejet masque, rendu dans `[low, high)`.
    pub fn randint(&mut self, low: u32, high: u32) -> u32 {
        low + self.masked(high - low - 1)
    }

    /// `random_interval(rng)` : entier de `[0, rng]`, un mot par essai.
    fn masked(&mut self, rng: u32) -> u32 {
        if rng == 0 {
            return 0;
        }
        let mut mask = rng;
        mask |= mask >> 1;
        mask |= mask >> 2;
        mask |= mask >> 4;
        mask |= mask >> 8;
        mask |= mask >> 16;
        loop {
            let v = self.next_u32() & mask;
            if v <= rng {
                return v;
            }
        }
    }

    /// `permutation(n)` : Fisher-Yates de `range(n)` par `np.random.RandomState`.
    pub fn permutation(&mut self, n: usize) -> Vec<usize> {
        let mut a: Vec<usize> = (0..n).collect();
        let mut i = n;
        while i > 1 {
            i -= 1;
            let j = self.masked(i as u32) as usize;
            a.swap(i, j);
        }
        a
    }
}

/// Un arbre de decision binaire (classification a deux classes, 0 et 1).
#[derive(Debug, Clone)]
pub struct Tree {
    pub feature: Vec<i64>,
    pub threshold: Vec<f64>,
    pub children_left: Vec<i64>,
    pub children_right: Vec<i64>,
    /// Proportion de classe 1 de chaque noeud, comme `tree_.value[:, 0, 1]`.
    pub value1: Vec<f64>,
    pub impurity: Vec<f64>,
    pub n_node_samples: Vec<usize>,
}

impl Tree {
    fn new() -> Tree {
        Tree {
            feature: Vec::new(),
            threshold: Vec::new(),
            children_left: Vec::new(),
            children_right: Vec::new(),
            value1: Vec::new(),
            impurity: Vec::new(),
            n_node_samples: Vec::new(),
        }
    }

    /// Proportion de classe 1 de la feuille atteinte par une ligne.
    pub fn predict_one(&self, row: &[f32]) -> f64 {
        let mut node = 0usize;
        loop {
            let left = self.children_left[node];
            if left < 0 {
                return self.value1[node];
            }
            if row[self.feature[node] as usize] as f64 <= self.threshold[node] {
                node = left as usize;
            } else {
                node = self.children_right[node] as usize;
            }
        }
    }

    /// Nombre de noeuds de l'arbre.
    pub fn node_count(&self) -> usize {
        self.feature.len()
    }
}

/// Foret de `Tree` : `RandomForestClassifier` en classification binaire.
pub struct Forest {
    pub trees: Vec<Tree>,
}

struct StackRecord {
    start: usize,
    end: usize,
    parent: usize,
    is_left: bool,
    impurity: f64,
    n_constant_features: usize,
}

struct Split {
    feature: usize,
    pos: usize,
    threshold: f64,
    impurity_left: f64,
    impurity_right: f64,
    n_constant_features: usize,
}

struct Builder<'a> {
    xs: &'a [f32],
    ys: &'a [u8],
    ws: &'a [f64],
    n_features: usize,
    max_features: usize,
    samples: Vec<usize>,
    values: Vec<f32>,
    features: Vec<usize>,
    constant_features: Vec<usize>,
    rng_state: u32,
}

impl<'a> Builder<'a> {
    fn value(&self, pos: usize, feature: usize) -> f32 {
        self.xs[self.samples[pos] * self.n_features + feature]
    }

    /// Indice de Gini d'un noeud, operations dans l'ordre de scikit-learn.
    fn gini(sums: [f64; 2], weight: f64) -> f64 {
        let mut sq = 0.0f64;
        let mut c = 0usize;
        while c < 2 {
            let count = sums[c];
            sq += count * count;
            c += 1;
        }
        let mut g = 0.0f64;
        g += 1.0 - sq / (weight * weight);
        g
    }

    /// Sommes ponderees de chaque classe et poids total sur `[start, end)`.
    fn node_sums(&self, start: usize, end: usize) -> ([f64; 2], f64) {
        let mut sums = [0.0f64; 2];
        let mut weight = 0.0f64;
        for p in start..end {
            let s = self.samples[p];
            sums[self.ys[s] as usize] += self.ws[s];
            weight += self.ws[s];
        }
        (sums, weight)
    }

    /// Trie les lignes de `[start, end)` selon une feature et remplit `values`.
    fn sort_by_feature(&mut self, start: usize, end: usize, feature: usize) {
        let mut pairs: Vec<(f32, usize)> = Vec::with_capacity(end - start);
        for p in start..end {
            pairs.push((self.value(p, feature), self.samples[p]));
        }
        pairs.sort_by(|a, b| a.0.partial_cmp(&b.0).unwrap_or(Ordering::Equal));
        for (k, pair) in pairs.into_iter().enumerate() {
            self.values[start + k] = pair.0;
            self.samples[start + k] = pair.1;
        }
    }

    /// Une sortie du xorshift32 de scikit-learn (state ne doit pas etre nul).
    fn rand_r(&mut self) -> u32 {
        if self.rng_state == 0 {
            self.rng_state = 1;
        }
        let mut x = self.rng_state;
        x ^= x << 13;
        x ^= x >> 17;
        x ^= x << 5;
        self.rng_state = x;
        x % (RAND_R_MAX + 1)
    }

    /// `rand_int(low, high)` de scikit-learn : `low + our_rand_r % (high - low)`.
    fn rand_int(&mut self, low: usize, high: usize) -> usize {
        low + (self.rand_r() as usize) % (high - low)
    }

    /// Meilleure separation du noeud `[start, end)`, meme tirage de features que scikit-learn.
    fn node_split(
        &mut self,
        start: usize,
        end: usize,
        total: [f64; 2],
        weight: f64,
        n_known_constants: usize,
    ) -> Option<Split> {
        let mut f_i = self.n_features;
        let mut n_visited_features = 0usize;
        let mut n_found_constants = 0usize;
        let mut n_drawn_constants = 0usize;
        let mut n_total_constants = n_known_constants;
        let mut best: Option<Split> = None;
        let mut best_proxy: f64 = f64::NEG_INFINITY;

        while f_i > n_total_constants
            && (n_visited_features < self.max_features
                || n_visited_features <= n_found_constants + n_drawn_constants)
        {
            n_visited_features += 1;
            let mut f_j = self.rand_int(n_drawn_constants, f_i - n_found_constants);
            if f_j < n_known_constants {
                self.features.swap(n_drawn_constants, f_j);
                n_drawn_constants += 1;
                continue;
            }
            f_j += n_found_constants;
            let feature = self.features[f_j];
            self.sort_by_feature(start, end, feature);
            if self.values[end - 1] <= self.values[start] + FEATURE_THRESHOLD {
                self.features.swap(f_j, n_total_constants);
                n_found_constants += 1;
                n_total_constants += 1;
                continue;
            }
            f_i -= 1;
            self.features.swap(f_i, f_j);

            let mut left = [0.0f64; 2];
            let mut weight_left = 0.0f64;
            let mut cursor = start;
            let mut p = start;
            while p < end {
                let mut q = p;
                while q + 1 < end && self.values[q + 1] <= self.values[q] + FEATURE_THRESHOLD {
                    q += 1;
                }
                let p_prev = q;
                p = q + 1;
                if p >= end {
                    continue;
                }
                let n_left = p - start;
                let n_right = end - p;
                if n_left < 1 || n_right < 1 {
                    continue;
                }
                for i in cursor..p {
                    let s = self.samples[i];
                    left[self.ys[s] as usize] += self.ws[s];
                    weight_left += self.ws[s];
                }
                cursor = p;
                let weight_right = weight - weight_left;
                let right = [total[0] - left[0], total[1] - left[1]];
                let gini_left = Self::gini(left, weight_left);
                let gini_right = Self::gini(right, weight_right);
                let proxy = -weight_right * gini_right - weight_left * gini_left;
                if proxy > best_proxy {
                    best_proxy = proxy;
                    let v_next = f64::from(self.values[p]);
                    let mut threshold = f64::from(self.values[p_prev]) / 2.0 + v_next / 2.0;
                    if threshold == v_next || threshold.is_infinite() {
                        threshold = f64::from(self.values[p_prev]);
                    }
                    best = Some(Split {
                        feature,
                        pos: p,
                        threshold,
                        impurity_left: gini_left,
                        impurity_right: gini_right,
                        n_constant_features: 0,
                    });
                }
            }
        }

        if let Some(split) = best.as_mut() {
            // Les lignes sous le seuil passent a gauche. La position de coupure
            // reste celle du trie : elle n'est pas recalculee ici.
            let mut p = start;
            let mut partition_end = end - 1;
            while p < partition_end {
                if f64::from(self.value(p, split.feature)) <= split.threshold {
                    p += 1;
                } else {
                    self.samples.swap(p, partition_end);
                    partition_end -= 1;
                }
            }
            split.n_constant_features = n_total_constants;
        }

        // Les features constantes connues reprennent leur ordre d'origine.
        for k in 0..n_known_constants {
            self.features[k] = self.constant_features[k];
        }
        // Les features constantes decouvertes ici sont notees pour la suite.
        for k in n_known_constants..n_known_constants + n_found_constants {
            self.constant_features[k] = self.features[k];
        }
        best
    }
}

/// Bootstrap d'un arbre : nombre de tirages de chaque ligne (son poids dans l'arbre).
pub fn bootstrap_counts(n: usize, seed: u32) -> Vec<u32> {
    let mut mt = Mt19937::new(seed);
    let mut counts = vec![0u32; n];
    for _ in 0..n {
        counts[mt.randint(0, n as u32) as usize] += 1;
    }
    counts
}

fn fit_tree(xs: &[f32], n_features: usize, max_features: usize, ys: &[u8], seed: u32) -> Tree {
    let n = ys.len();
    let counts = bootstrap_counts(n, seed);
    // Le separateur repart d'un `RandomState(seed)` neuf et tire d'abord son etat.
    let rng_state = Mt19937::new(seed).randint(0, RAND_R_MAX);
    let mut rows: Vec<usize> = Vec::new();
    for i in 0..n {
        if counts[i] > 0 {
            rows.push(i);
        }
    }
    let m = rows.len();
    let mut kept_x: Vec<f32> = Vec::with_capacity(m * n_features);
    let mut kept_y: Vec<u8> = Vec::with_capacity(m);
    let mut weights: Vec<f64> = Vec::with_capacity(m);
    for &i in &rows {
        for j in 0..n_features {
            kept_x.push(xs[i * n_features + j]);
        }
        kept_y.push(ys[i]);
        weights.push(f64::from(counts[i]));
    }

    let mut builder = Builder {
        xs: &kept_x,
        ys: &kept_y,
        ws: &weights,
        n_features,
        max_features,
        samples: (0..m).collect(),
        values: vec![0.0f32; m],
        features: (0..n_features).collect(),
        constant_features: vec![0usize; n_features],
        rng_state,
    };
    let mut tree = Tree::new();
    let mut stack = vec![StackRecord {
        start: 0,
        end: m,
        parent: usize::MAX,
        is_left: false,
        impurity: f64::INFINITY,
        n_constant_features: 0,
    }];
    let mut first = true;
    while let Some(record) = stack.pop() {
        let (total, weight) = builder.node_sums(record.start, record.end);
        let n_node_samples = record.end - record.start;
        let mut impurity = record.impurity;
        let mut is_leaf = n_node_samples < 2 || weight < 0.0;
        if first {
            impurity = Builder::gini(total, weight);
            first = false;
        }
        is_leaf = is_leaf || impurity <= EPSILON;
        let split = if is_leaf {
            None
        } else {
            builder.node_split(
                record.start,
                record.end,
                total,
                weight,
                record.n_constant_features,
            )
        };
        // Une separation retenue a toujours sa coupure avant la fin du noeud.

        let node_id = tree.feature.len();
        if record.parent != usize::MAX {
            if record.is_left {
                tree.children_left[record.parent] = node_id as i64;
            } else {
                tree.children_right[record.parent] = node_id as i64;
            }
        }
        match &split {
            Some(s) => {
                tree.feature.push(s.feature as i64);
                tree.threshold.push(s.threshold);
            }
            None => {
                tree.feature.push(-2);
                tree.threshold.push(-2.0);
            }
        }
        tree.children_left.push(-1);
        tree.children_right.push(-1);
        tree.value1.push(total[1] / weight);
        tree.impurity.push(impurity);
        tree.n_node_samples.push(n_node_samples);

        if let Some(s) = split {
            let constants = s.n_constant_features;
            stack.push(StackRecord {
                start: s.pos,
                end: record.end,
                parent: node_id,
                is_left: false,
                impurity: s.impurity_right,
                n_constant_features: constants,
            });
            stack.push(StackRecord {
                start: record.start,
                end: s.pos,
                parent: node_id,
                is_left: true,
                impurity: s.impurity_left,
                n_constant_features: constants,
            });
        }
    }
    tree
}

impl Forest {
    /// Replique `RandomForestClassifier(n_estimators, random_state=seed)`, binaire, reglages par defaut.
    ///
    /// `x` est la matrice des lignes (n_lignes * n_features valeurs), `y` les etiquettes 0/1.
    pub fn fit(x: &[f32], n_features: usize, y: &[usize], n_estimators: usize, seed: u32) -> Forest {
        assert!(!x.is_empty(), "x vide");
        assert_eq!(x.len(), y.len() * n_features, "x et y de tailles incompatibles");
        let mut labels: Vec<u8> = Vec::with_capacity(y.len());
        for &v in y {
            assert!(v <= 1, "labels hors 0/1 : classification binaire uniquement");
            labels.push(v as u8);
        }
        let mut max_features = (n_features as f64).sqrt().floor() as usize;
        if max_features < 1 {
            max_features = 1;
        }
        let mut mt = Mt19937::new(seed);
        let mut trees = Vec::with_capacity(n_estimators);
        for _ in 0..n_estimators {
            let tree_seed = mt.randint(0, MAX_INT);
            trees.push(fit_tree(x, n_features, max_features, &labels, tree_seed));
        }
        Forest { trees }
    }

    /// Moyenne des probabilites de feuille : `predict_proba(x)[:, 1]`.
    pub fn predict_proba1(&self, x: &[f32], n_features: usize) -> Vec<f64> {
        let n = x.len() / n_features;
        assert_eq!(n * n_features, x.len(), "x non multiple de n_features");
        let mut out = vec![0.0f64; n];
        for tree in &self.trees {
            for i in 0..n {
                out[i] += tree.predict_one(&x[i * n_features..(i + 1) * n_features]);
            }
        }
        let k = self.trees.len() as f64;
        for v in out.iter_mut() {
            *v /= k;
        }
        out
    }
}

/// Replique de `_approximate_mode` : partage `n_draws` entre classes.
fn approximate_mode(counts: &[usize], n_draws: usize, rng: &mut Mt19937) -> Vec<usize> {
    let total: usize = counts.iter().sum();
    let continuous: Vec<f64> = counts
        .iter()
        .map(|&c| c as f64 / total as f64 * n_draws as f64)
        .collect();
    let mut floored: Vec<usize> = continuous.iter().map(|v| v.floor() as usize).collect();
    let mut need = n_draws - floored.iter().sum::<usize>();
    if need > 0 {
        let rem: Vec<f64> = continuous
            .iter()
            .zip(floored.iter())
            .map(|(c, f)| c - *f as f64)
            .collect();
        let mut values: Vec<f64> = rem.clone();
        values.sort_by(|a, b| b.partial_cmp(a).unwrap_or(Ordering::Equal));
        values.dedup();
        for value in values {
            if need == 0 {
                break;
            }
            let mut inds: Vec<usize> = Vec::new();
            for k in 0..counts.len() {
                if rem[k] == value {
                    inds.push(k);
                }
            }
            let add = inds.len().min(need);
            if add < inds.len() {
                let perm = rng.permutation(inds.len());
                inds = perm[..add].iter().map(|&k| inds[k]).collect();
            }
            for k in inds {
                floored[k] += 1;
            }
            need -= add;
        }
    }
    floored
}

/// Replique de `train_test_split(range(n), y, test_size, random_state=seed, stratify=y)`.
pub fn stratified_shuffle_split(
    y: &[usize],
    n_classes: usize,
    test_size: f64,
    seed: u32,
) -> (Vec<usize>, Vec<usize>) {
    let n = y.len();
    let mut counts = vec![0usize; n_classes];
    for &v in y {
        counts[v] += 1;
    }
    let mut class_indices: Vec<Vec<usize>> = vec![Vec::new(); n_classes];
    for i in 0..n {
        class_indices[y[i]].push(i);
    }
    let n_test = (test_size * n as f64).ceil() as usize;
    let n_train = n - n_test;
    let mut mt = Mt19937::new(seed);
    let n_i = approximate_mode(&counts, n_train, &mut mt);
    let mut remaining = vec![0usize; n_classes];
    for c in 0..n_classes {
        remaining[c] = counts[c] - n_i[c];
    }
    let t_i = approximate_mode(&remaining, n_test, &mut mt);
    let mut train: Vec<usize> = Vec::with_capacity(n_train);
    let mut test: Vec<usize> = Vec::with_capacity(n_test);
    for c in 0..n_classes {
        let perm = mt.permutation(counts[c]);
        let chosen: Vec<usize> = perm.iter().map(|&k| class_indices[c][k]).collect();
        for &v in &chosen[..n_i[c]] {
            train.push(v);
        }
        for &v in &chosen[n_i[c]..n_i[c] + t_i[c]] {
            test.push(v);
        }
    }
    let perm_train = mt.permutation(train.len());
    let train_sorted: Vec<usize> = perm_train.iter().map(|&k| train[k]).collect();
    let perm_test = mt.permutation(test.len());
    let test_sorted: Vec<usize> = perm_test.iter().map(|&k| test[k]).collect();
    (train_sorted, test_sorted)
}

/// Replique de `StratifiedKFold(n_splits).split(X, y)` sans melange : `(train, test)` par pli.
pub fn stratified_kfold(y: &[usize], n_splits: usize) -> Vec<(Vec<usize>, Vec<usize>)> {
    let n = y.len();
    // Classes numerotees par ordre d'apparition (sklearn : `class_perm[y_inv]`).
    let mut order: Vec<usize> = Vec::new();
    let mut encoded = vec![0usize; n];
    for i in 0..n {
        let label = y[i];
        let mut found = None;
        for (k, &l) in order.iter().enumerate() {
            if l == label {
                found = Some(k);
                break;
            }
        }
        match found {
            Some(k) => encoded[i] = k,
            None => {
                order.push(label);
                encoded[i] = order.len() - 1;
            }
        }
    }
    let n_classes = order.len();
    let mut sorted = encoded.clone();
    sorted.sort_unstable();
    // allocation[f][k] : elements de classe k aux positions f, f+n_splits, ... de y trie
    let mut allocation = vec![vec![0usize; n_classes]; n_splits];
    for pos in 0..n {
        allocation[pos % n_splits][sorted[pos]] += 1;
    }
    let mut fold_of = vec![0usize; n];
    for k in 0..n_classes {
        let mut blocks: Vec<usize> = Vec::new();
        for f in 0..n_splits {
            for _ in 0..allocation[f][k] {
                blocks.push(f);
            }
        }
        let mut it = blocks.into_iter();
        for i in 0..n {
            if encoded[i] == k {
                fold_of[i] = it.next().unwrap();
            }
        }
    }
    let mut out = Vec::with_capacity(n_splits);
    for f in 0..n_splits {
        let mut train = Vec::new();
        let mut test = Vec::new();
        for i in 0..n {
            if fold_of[i] == f {
                test.push(i);
            } else {
                train.push(i);
            }
        }
        out.push((train, test));
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn mt19937_reproductible_par_graine() {
        let mut a = Mt19937::new(42);
        let mut b = Mt19937::new(42);
        let premier: Vec<u32> = (0..5).map(|_| a.next_u32()).collect();
        let second: Vec<u32> = (0..5).map(|_| b.next_u32()).collect();
        assert_eq!(premier, second);
    }

    #[test]
    fn mt19937_permutation_complete() {
        let mut rng = Mt19937::new(7);
        let mut p = rng.permutation(20);
        p.sort_unstable();
        assert_eq!(p, (0..20).collect::<Vec<usize>>());
    }

    #[test]
    fn bootstrap_effectifs_somment_a_n() {
        let c = bootstrap_counts(40, 3);
        assert_eq!(c.len(), 40);
        assert_eq!(c.iter().sum::<u32>() as usize, 40);
    }

    #[test]
    fn decoupage_stratifie_conserve_les_proportions() {
        // 60 benins, 40 malins ; test a 30 % : 18 et 12.
        let mut y = vec![1usize; 60];
        y.extend(vec![0usize; 40]);
        let (train, test) = stratified_shuffle_split(&y, 2, 0.3, 42);
        assert_eq!(test.len(), 30);
        assert_eq!(train.len(), 70);
        let benins_test = test.iter().filter(|&&i| y[i] == 1).count();
        assert_eq!(benins_test, 18);
        // Partition sans recouvrement de tout l'ensemble.
        let mut tous: Vec<usize> = train.iter().chain(test.iter()).copied().collect();
        assert_eq!(tous.len(), 100);
        tous.sort_unstable();
        assert_eq!(tous, (0..100).collect::<Vec<usize>>());
    }

    #[test]
    fn kfold_stratifie_partitionne_chaque_classe() {
        let mut y = vec![1usize; 30];
        y.extend(vec![0usize; 20]);
        let folds = stratified_kfold(&y, 5);
        assert_eq!(folds.len(), 5);
        let mut vus = vec![0usize; 50];
        for (train, test) in &folds {
            assert_eq!(test.len(), 10);
            assert_eq!(train.len(), 40);
            // Chaque pli de test contient 6 benins et 4 malins.
            assert_eq!(test.iter().filter(|&&i| y[i] == 1).count(), 6);
            for &i in test {
                vus[i] += 1;
            }
        }
        // Chaque indice est dans le pli de test exactement une fois.
        assert!(vus.iter().all(|&c| c == 1));
    }

    #[test]
    fn foret_separe_deux_groupes() {
        let x: Vec<f32> = vec![0.0, 0.1, 0.2, 0.9, 1.0, 1.1];
        let y: Vec<usize> = vec![0, 0, 0, 1, 1, 1];
        let foret = Forest::fit(&x, 1, &y, 5, 0);
        assert_eq!(foret.trees.len(), 5);
        let p = foret.predict_proba1(&[0.05f32, 1.05f32], 1);
        assert_eq!(p.len(), 2);
        assert!(p[0] < 0.5 && p[1] > 0.5);
    }
}
