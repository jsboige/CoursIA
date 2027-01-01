//! Le module `random` de CPython, tirage pour tirage.
//!
//! Les jumeaux Rust rejouent des carnets Python amorces par `random.seed(n)`,
//! dont la prose cite des tirages precis. Pour que les trajectoires restent
//! comparables ligne a ligne, il faut le meme generateur : MT19937 amorce par
//! `init_by_array`, puis les memes transformations que `Lib/random.py`
//! (CPython 3.11 a 3.13).
//!
//! La lignee **NumPy** (`np.random`, API legacy) est ailleurs :
//! [`crate::skforest::Mt19937`], dont le coeur est reemploye ici. Les deux
//! amorcages different : `random.seed(42)` et `np.random.seed(42)` ne donnent
//! pas la meme suite.
//!
//! ```
//! use myia_nb::pyrandom::PyRandom;
//!
//! let mut alea = PyRandom::new(42);
//! assert_eq!(alea.random(), 0.6394267984578837);
//! ```

use crate::skforest::Mt19937;

/// Etat d'un `random.Random` de CPython.
#[derive(Clone)]
pub struct PyRandom {
    mt: Mt19937,
    /// Second tirage gaussien en attente : `gauss` en produit deux.
    gauss_next: Option<f64>,
}

impl PyRandom {
    /// `random.seed(seed)` pour une graine entiere positive ou nulle.
    ///
    /// CPython decoupe l'entier en mots de 32 bits, du poids faible au poids
    /// fort, et n'en garde qu'un quand le mot haut est nul.
    pub fn new(seed: u64) -> PyRandom {
        let lo = seed as u32;
        let hi = (seed >> 32) as u32;
        let mt = if hi == 0 {
            Mt19937::from_key(&[lo])
        } else {
            Mt19937::from_key(&[lo, hi])
        };
        PyRandom {
            mt,
            gauss_next: None,
        }
    }

    /// `random.seed(seed)` sur un generateur existant ; vide aussi le cache
    /// gaussien, comme en Python.
    pub fn seed(&mut self, seed: u64) {
        *self = PyRandom::new(seed);
    }

    /// `random.random()` : reel de `[0, 1)` sur 53 bits, deux mots.
    pub fn random(&mut self) -> f64 {
        let a = (self.mt.next_u32() >> 5) as f64;
        let b = (self.mt.next_u32() >> 6) as f64;
        (a * 67_108_864.0 + b) / 9_007_199_254_740_992.0
    }

    /// `random.uniform(a, b)` : `a + (b - a) * random()`.
    pub fn uniform(&mut self, a: f64, b: f64) -> f64 {
        a + (b - a) * self.random()
    }

    /// `random.getrandbits(k)`, pour `k` de 0 a 64.
    ///
    /// # Panics
    ///
    /// Si `k > 64` : Python rend alors un entier plus large que `u64`.
    pub fn getrandbits(&mut self, k: u32) -> u64 {
        assert!(k <= 64, "getrandbits : k = {k} depasse 64 bits");
        if k == 0 {
            return 0;
        }
        if k <= 32 {
            return u64::from(self.mt.next_u32() >> (32 - k));
        }
        // CPython remplit les mots du poids faible au poids fort : le premier
        // mot tire est entier, le second garde `k - 32` bits.
        let lo = u64::from(self.mt.next_u32());
        let hi = u64::from(self.mt.next_u32() >> (64 - k));
        (hi << 32) | lo
    }

    /// `random._randbelow(n)` : entier de `[0, n)` par rejet sur
    /// `getrandbits(n.bit_length())`.
    ///
    /// # Panics
    ///
    /// Si `n == 0` : l'intervalle est vide (Python leve une exception).
    pub fn randbelow(&mut self, n: u64) -> u64 {
        assert!(n > 0, "randbelow : intervalle vide");
        let k = 64 - n.leading_zeros();
        loop {
            let r = self.getrandbits(k);
            if r < n {
                return r;
            }
        }
    }

    /// `random.randint(a, b)` : entier de `[a, b]`, bornes comprises.
    ///
    /// # Panics
    ///
    /// Si `b < a`, ou si l'intervalle couvre tout `i64`.
    pub fn randint(&mut self, a: i64, b: i64) -> i64 {
        assert!(a <= b, "randint : intervalle vide [{a}, {b}]");
        let width = (b.wrapping_sub(a) as u64)
            .checked_add(1)
            .expect("randint : intervalle plus large que u64");
        a.wrapping_add(self.randbelow(width) as i64)
    }

    /// `random.shuffle(x)` : Fisher-Yates, du dernier indice vers le premier.
    pub fn shuffle<T>(&mut self, x: &mut [T]) {
        for i in (1..x.len()).rev() {
            let j = self.randbelow(i as u64 + 1) as usize;
            x.swap(i, j);
        }
    }

    /// `random.choice(seq)` : un element pris au hasard.
    ///
    /// # Panics
    ///
    /// Si `seq` est vide (Python leve une exception).
    pub fn choice<'a, T>(&mut self, seq: &'a [T]) -> &'a T {
        assert!(!seq.is_empty(), "choice : sequence vide");
        &seq[self.randbelow(seq.len() as u64) as usize]
    }

    /// `random.sample(population, k)` : `k` elements sans remise, dans l'ordre du
    /// tirage.
    ///
    /// CPython a deux methodes selon les tailles, et elles ne consomment pas le meme
    /// flux : une liste entamee par la fin pour une petite population, un rejet des
    /// indices deja pris pour une grande.
    ///
    /// # Panics
    ///
    /// Si `k` depasse la taille de la population.
    pub fn sample<T: Clone>(&mut self, population: &[T], k: usize) -> Vec<T> {
        let n = population.len();
        assert!(k <= n, "sample : {k} elements demandes sur {n}");
        // 21, plus la plus petite puissance de 4 qui atteint 3k quand k > 5.
        let mut seuil = 21;
        if k > 5 {
            let mut table = 1;
            while table < 3 * k {
                table *= 4;
            }
            seuil += table;
        }
        let mut tires = Vec::with_capacity(k);
        if n <= seuil {
            let mut reste: Vec<usize> = (0..n).collect();
            for i in 0..k {
                let j = self.randbelow((n - i) as u64) as usize;
                tires.push(population[reste[j]].clone());
                reste[j] = reste[n - i - 1];
            }
        } else {
            let mut pris = std::collections::HashSet::with_capacity(k);
            while tires.len() < k {
                let j = self.randbelow(n as u64) as usize;
                if pris.insert(j) {
                    tires.push(population[j].clone());
                }
            }
        }
        tires
    }

    /// `random.choices(population, k=k)` : `k` elements avec remise.
    ///
    /// # Panics
    ///
    /// Si la population est vide et `k > 0`.
    pub fn choices<T: Clone>(&mut self, population: &[T], k: usize) -> Vec<T> {
        let n = population.len() as f64;
        (0..k)
            .map(|_| population[(self.random() * n) as usize].clone())
            .collect()
    }

    /// `random.choices(population, weights=poids, k=k)` : `k` elements avec remise,
    /// tires selon des poids qui n'ont pas a sommer a 1.
    ///
    /// # Panics
    ///
    /// Si les longueurs different, ou si le total des poids n'est pas un nombre fini
    /// strictement positif.
    pub fn choices_weighted<T: Clone>(
        &mut self,
        population: &[T],
        poids: &[f64],
        k: usize,
    ) -> Vec<T> {
        assert_eq!(population.len(), poids.len(), "choices : un poids par element");
        let mut somme = 0.0;
        let cumul: Vec<f64> = poids
            .iter()
            .map(|p| {
                somme += p;
                somme
            })
            .collect();
        assert!(
            somme > 0.0 && somme.is_finite(),
            "choices : total des poids invalide"
        );
        let dernier = population.len() - 1;
        (0..k)
            .map(|_| {
                let x = self.random() * somme;
                population[cumul[..dernier].partition_point(|&c| c <= x)].clone()
            })
            .collect()
    }

    /// `random.gauss(mu, sigma)` : Box-Muller ; le second tirage de la paire
    /// est rendu a l'appel suivant, avec ses propres `mu` et `sigma`.
    pub fn gauss(&mut self, mu: f64, sigma: f64) -> f64 {
        let z = match self.gauss_next.take() {
            Some(z) => z,
            None => {
                let x2pi = self.random() * std::f64::consts::TAU;
                let g2rad = (-2.0 * (1.0 - self.random()).ln()).sqrt();
                self.gauss_next = Some(x2pi.sin() * g2rad);
                x2pi.cos() * g2rad
            }
        };
        mu + z * sigma
    }
}

#[cfg(test)]
mod tests {
    //! Parite avec CPython 3.13.16. Les valeurs attendues sont les `repr` de
    //! Python, donc les memes `f64` au bit pres. Pour les reproduire :
    //! `random.seed(n)`, puis les appels de chaque test dans le meme ordre.

    use super::*;

    fn six(rng: &mut PyRandom) -> Vec<f64> {
        (0..6).map(|_| rng.random()).collect()
    }

    #[test]
    fn graine_42_flux_de_la_spec_search_04() {
        let mut g = PyRandom::new(42);
        assert_eq!(
            six(&mut g),
            [
                0.6394267984578837,
                0.025010755222666936,
                0.27502931836911926,
                0.22321073814882275,
                0.7364712141640124,
                0.6766994874229113,
            ]
        );
        let u: Vec<f64> = (0..3).map(|_| g.uniform(-2.0, 10.0)).collect();
        assert_eq!(
            u,
            [8.706154812458145, -0.9567340084470062, 3.0630618362232447]
        );
        let z: Vec<f64> = (0..4).map(|_| g.gauss(0.0, 0.5)).collect();
        assert_eq!(
            z,
            [
                0.34508649958230087,
                0.06537320388314195,
                -0.1158964304190106,
                -0.0039011865227541816,
            ]
        );
        let n: Vec<i64> = (0..5).map(|_| g.randint(0, 7)).collect();
        assert_eq!(n, [3, 6, 3, 7, 4]);
    }

    #[test]
    fn melange_comme_cpython() {
        let mut court = [0, 1, 2, 3, 4, 5];
        PyRandom::new(42).shuffle(&mut court);
        assert_eq!(court, [3, 1, 2, 4, 0, 5]);

        let mut g = PyRandom::new(42);
        for _ in 0..2000 {
            g.random();
        }
        assert_eq!(g.random(), 0.14326043416332868);
        assert_eq!(g.getrandbits(32), 2_835_590_759);
    }

    #[test]
    fn graines_d_un_et_de_deux_mots() {
        let attendu: [(u64, [f64; 2], [i64; 4]); 6] = [
            (
                0,
                [0.8444218515250481, 0.7579544029403025],
                [425, 36, 260, 983],
            ),
            (
                1,
                [0.13436424411240122, 0.8474337369372327],
                [777, 59, 256, 115],
            ),
            (
                7,
                [0.32383276483316237, 0.15084917392450192],
                [661, 44, 69, 835],
            ),
            (
                123,
                [0.052363598850944326, 0.08718667752263232],
                [412, 267, 105, 853],
            ),
            (
                (1 << 40) + 5,
                [0.5043802970418443, 0.2686044399723282],
                [943, 23, 538, 771],
            ),
            (
                u64::MAX,
                [0.021825695401270107, 0.3380953268613758],
                [212, 462, 624, 92],
            ),
        ];
        for (graine, reels, entiers) in attendu {
            let mut g = PyRandom::new(graine);
            assert_eq!([g.random(), g.random()], reels, "graine {graine}");
            let tires = [(); 4].map(|()| g.randint(-5, 1000));
            assert_eq!(tires, entiers, "graine {graine}");
        }
    }

    #[test]
    fn getrandbits_sur_un_et_deux_mots() {
        let mut g = PyRandom::new(42);
        let tires = [0, 1, 7, 32, 33, 48, 64].map(|k| g.getrandbits(k));
        assert_eq!(
            tires,
            [
                0,
                1,
                14,
                107_420_369,
                3_184_935_163,
                62_827_833_408_400,
                13_585_496_030_504_862_185,
            ]
        );
    }

    #[test]
    fn cle_de_trois_mots() {
        // Python : random.seed((3 << 64) | (2 << 32) | 1).
        let mut g = Mt19937::from_key(&[1, 2, 3]);
        let mots = [(); 4].map(|()| g.next_u32());
        assert_eq!(
            mots,
            [2_619_334_238, 1_552_691_353, 3_808_334_787, 2_540_200_029]
        );
    }

    #[test]
    fn cache_gaussien_conserve_puis_vide_par_seed() {
        let mut g = PyRandom::new(42);
        let a = g.gauss(0.0, 1.0);
        // Le cache survit a un `random()` intercale ...
        let b = g.random();
        let c = g.gauss(10.0, 2.0);
        assert_eq!(
            [a, b, c],
            [-0.14409032957792836, 0.27502931836911926, 9.654192799336961]
        );
        // ... et `seed` le vide.
        g.seed(42);
        g.gauss(0.0, 1.0);
        g.seed(42);
        assert_eq!(g.gauss(0.0, 1.0), -0.14409032957792836);
    }

    #[test]
    fn melange_de_vingt_elements() {
        let mut x: Vec<u8> = (0..20).collect();
        PyRandom::new(42).shuffle(&mut x);
        assert_eq!(
            x,
            [19, 5, 14, 4, 9, 13, 15, 18, 6, 12, 17, 10, 1, 11, 2, 16, 7, 8, 0, 3]
        );
    }

    #[test]
    fn choix_et_echantillons_comme_cpython() {
        // Meme flux d'un bout a l'autre : une methode qui consommerait un tirage de
        // trop decalerait toutes les suivantes.
        let suite = |n: usize| (0..n).collect::<Vec<_>>();
        let mut g = PyRandom::new(42);
        assert_eq!(g.sample(&suite(12), 5), [10, 1, 0, 4, 3]);
        assert_eq!(g.sample(&suite(1000), 6), [228, 142, 754, 104, 692, 758]);
        // De part et d'autre des seuils 21 + 4^m ou CPython change de methode.
        assert_eq!(g.sample(&suite(38), 7), [34, 5, 27, 2, 1, 36, 13]);
        assert_eq!(g.sample(&suite(85), 7), [29, 64, 77, 3, 71, 25, 69]);
        assert_eq!(g.sample(&suite(86), 7), [53, 28, 57, 75, 35, 0, 20]);
        let dix = suite(10);
        assert_eq!([(); 6].map(|()| *g.choice(&dix)), [6, 5, 4, 2, 3, 5]);
        assert_eq!(g.choices(&dix, 6), [1, 3, 3, 3, 2, 0]);
        let lettres = g.choices_weighted(&['a', 'b', 'c'], &[1.0, 0.0, 3.0], 8);
        assert_eq!(lettres, ['c', 'a', 'c', 'a', 'c', 'c', 'c', 'c']);
        assert_eq!(g.getrandbits(32), 825_873_196);
    }

    #[test]
    #[should_panic(expected = "sample : 4 elements demandes sur 3")]
    fn echantillon_plus_grand_que_la_population() {
        PyRandom::new(0).sample(&[1, 2, 3], 4);
    }
}
