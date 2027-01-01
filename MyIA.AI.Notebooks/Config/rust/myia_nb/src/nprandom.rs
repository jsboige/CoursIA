//! Le generateur `numpy.random.default_rng` de NumPy, tirage pour tirage.
//!
//! Beaucoup de carnets Python tirent leurs donnees par `np.random.default_rng(graine)`.
//! Un jumeau Rust qui part d'un autre generateur obtient d'autres donnees, donc
//! d'autres resultats a chaque ligne. Ce module rejoue le meme flux : melange de la
//! graine (`SeedSequence`), generateur PCG64 (XSL-RR sur 128 bits), puis les memes
//! transformations que la classe `Generator` de NumPy 2.4.4.
//!
//! Trois lignees a ne pas confondre : `random.seed(42)` (CPython) est dans
//! [`crate::pyrandom`], `np.random.seed(42)` et `RandomState` (ancienne API NumPy) dans
//! [`crate::skforest::Mt19937`], `np.random.default_rng(42)` ici. La meme graine donne
//! trois suites differentes.
//!
//! ```
//! use myia_nb::nprandom::default_rng;
//!
//! let mut rng = default_rng(42);
//! assert_eq!(rng.random(), 0.7739560485559633);
//! // rng.integers(0, 10, size=3)
//! let des: Vec<i64> = (0..3).map(|_| rng.integers(0, 10)).collect();
//! assert_eq!(des, [6, 4, 4]);
//! ```
//!
//! Un tableau NumPy se tire element par element, dans l'ordre des lignes :
//! `rng.normal(0, 1, size=(2, 3))` prend les memes six nombres que six appels de
//! `normal(0.0, 1.0)`.
//!
//! # Ce que le module ne rejoue pas
//!
//! Les types reduits (`dtype=np.float32`, `np.int8`, `np.int16`, `np.bool_`), dont le
//! flux differe ; `binomial`, `poisson`, `beta`, `multivariate_normal` ; et
//! `SeedSequence.spawn`.
//!
//! # Exactitude
//!
//! Compile avec la chaine Windows MSVC, le module rend les memes bits que NumPy 2.4.4 pour
//! toutes les lois portees. Avec la chaine Windows GNU, les entiers, `random`,
//! `standard_normal` et `standard_exponential` restent identiques, mais `lognormal`, et
//! `gamma` ou `dirichlet` pour une forme inferieure a 1, s'ecartent de 1 a 14 unites du
//! dernier chiffre : ces lois passent par `exp` et `powf` a chaque tirage, et ces fonctions
//! viennent de la bibliotheque mathematique du systeme.
//!
//! # Origine
//!
//! Algorithmes et tables portes de NumPy 2.4.4 (licence BSD-3-Clause, Copyright (c)
//! 2005-2025, NumPy Developers) ; PCG64 et melange de la graine de Melissa O'Neill
//! (licence MIT) ; tirage borne sans biais de Daniel Lemire (arXiv:1805.10941) ; loi
//! gamma de Marsaglia et Tsang.

use crate::nprandom_tables::{FE, FI, KE, KI, WE, WI};

/// Multiplicateur de PCG64.
const MULTIPLICATEUR: u128 = 0x2360_ED05_1FC6_5DA4_4385_DF64_9FCC_F645;

/// Abscisse de la derniere bande de la loi normale, et son inverse.
const NORMALE_R: f64 = 3.654_152_885_361_009;
const NORMALE_INV_R: f64 = 0.273_661_237_329_758_27;

/// Abscisse de la derniere bande de la loi exponentielle.
const EXPONENTIELLE_R: f64 = 7.697_117_470_131_05;

/// Etat d'un `numpy.random.Generator` pose sur PCG64.
#[derive(Clone, Debug)]
pub struct NpRng {
    etat: u128,
    increment: u128,
    /// Moitie haute d'un tirage de 64 bits, gardee pour le prochain `next_u32`.
    reserve: Option<u32>,
}

/// `np.random.default_rng(graine)`.
pub fn default_rng(graine: u64) -> NpRng {
    NpRng::new(graine)
}

/// Decoupe un entier en mots de 32 bits, poids faible d'abord ; zero garde un mot.
fn mots(n: u64) -> Vec<u32> {
    let bas = n as u32;
    let haut = (n >> 32) as u32;
    if haut == 0 {
        vec![bas]
    } else {
        vec![bas, haut]
    }
}

/// `SeedSequence(entropie).generate_state(4, np.uint64)`.
fn melange_graine(entropie: &[u32]) -> [u64; 4] {
    const TAILLE: usize = 4;

    fn brouille(valeur: u32, constante: &mut u32) -> u32 {
        let v = valeur ^ *constante;
        *constante = constante.wrapping_mul(0x931e_8875);
        let v = v.wrapping_mul(*constante);
        v ^ (v >> 16)
    }

    fn combine(x: u32, y: u32) -> u32 {
        let r = 0xca01_f9dd_u32
            .wrapping_mul(x)
            .wrapping_sub(0x4973_f715_u32.wrapping_mul(y));
        r ^ (r >> 16)
    }

    let mut constante = 0x43b0_d7e5_u32;
    let mut reservoir = [0_u32; TAILLE];
    for (i, case) in reservoir.iter_mut().enumerate() {
        *case = brouille(entropie.get(i).copied().unwrap_or(0), &mut constante);
    }
    for source in 0..TAILLE {
        for cible in 0..TAILLE {
            if source != cible {
                let v = brouille(reservoir[source], &mut constante);
                reservoir[cible] = combine(reservoir[cible], v);
            }
        }
    }
    for &mot in entropie.iter().skip(TAILLE) {
        for case in reservoir.iter_mut() {
            *case = combine(*case, brouille(mot, &mut constante));
        }
    }

    let mut constante = 0x8b51_f9dd_u32;
    let mut sortie = [0_u64; 4];
    for i in 0..8 {
        let mut v = reservoir[i % TAILLE] ^ constante;
        constante = constante.wrapping_mul(0x58f3_8ded);
        v = v.wrapping_mul(constante);
        v ^= v >> 16;
        sortie[i / 2] |= u64::from(v) << (32 * (i % 2));
    }
    sortie
}

impl NpRng {
    /// `np.random.default_rng(graine)` pour une graine entiere positive ou nulle.
    pub fn new(graine: u64) -> NpRng {
        NpRng::depuis_mots(&mots(graine))
    }

    /// `np.random.default_rng([a, b, ...])` : une graine faite de plusieurs entiers.
    ///
    /// # Panics
    ///
    /// Si la liste est vide.
    pub fn from_entropy(entropie: &[u64]) -> NpRng {
        assert!(!entropie.is_empty(), "from_entropy : liste vide");
        let plats: Vec<u32> = entropie.iter().flat_map(|&n| mots(n)).collect();
        NpRng::depuis_mots(&plats)
    }

    fn depuis_mots(entropie: &[u32]) -> NpRng {
        let g = melange_graine(entropie);
        let depart = (u128::from(g[0]) << 64) | u128::from(g[1]);
        let suite = (u128::from(g[2]) << 64) | u128::from(g[3]);
        let mut rng = NpRng {
            etat: 0,
            increment: (suite << 1) | 1,
            reserve: None,
        };
        rng.avance();
        rng.etat = rng.etat.wrapping_add(depart);
        rng.avance();
        rng
    }

    fn avance(&mut self) {
        self.etat = self
            .etat
            .wrapping_mul(MULTIPLICATEUR)
            .wrapping_add(self.increment);
    }

    /// Mot brut de 64 bits (`rng.bit_generator.random_raw()`).
    pub fn next_u64(&mut self) -> u64 {
        self.avance();
        let plie = (self.etat >> 64) as u64 ^ self.etat as u64;
        plie.rotate_right((self.etat >> 122) as u32)
    }

    /// Mot brut de 32 bits : un tirage de 64 bits en fournit deux, moitie basse
    /// d'abord. La moitie haute attend le prochain appel, meme si d'autres tirages
    /// s'intercalent.
    pub fn next_u32(&mut self) -> u32 {
        if let Some(mot) = self.reserve.take() {
            return mot;
        }
        let mot = self.next_u64();
        self.reserve = Some((mot >> 32) as u32);
        mot as u32
    }

    /// `rng.random()` : reel de `[0, 1)` sur 53 bits.
    pub fn random(&mut self) -> f64 {
        (self.next_u64() >> 11) as f64 * (1.0 / 9_007_199_254_740_992.0)
    }

    /// `rng.uniform(bas, haut)`.
    pub fn uniform(&mut self, bas: f64, haut: f64) -> f64 {
        bas + (haut - bas) * self.random()
    }

    /// Entier de `[0, max]` par la methode de Lemire (`integers`, `choice`).
    fn borne(&mut self, max: u64) -> u64 {
        if max == 0 {
            return 0;
        }
        if max == u64::from(u32::MAX) {
            return u64::from(self.next_u32());
        }
        if max == u64::MAX {
            return self.next_u64();
        }
        if max < u64::from(u32::MAX) {
            let n = max as u32 + 1;
            let mut m = u64::from(self.next_u32()) * u64::from(n);
            if (m as u32) < n {
                let seuil = (u32::MAX - max as u32) % n;
                while (m as u32) < seuil {
                    m = u64::from(self.next_u32()) * u64::from(n);
                }
            }
            return m >> 32;
        }
        let n = max + 1;
        let mut m = u128::from(self.next_u64()) * u128::from(n);
        if (m as u64) < n {
            let seuil = (u64::MAX - max) % n;
            while (m as u64) < seuil {
                m = u128::from(self.next_u64()) * u128::from(n);
            }
        }
        (m >> 64) as u64
    }

    /// Entier de `[0, max]` par rejet sur masque (`shuffle`, `permutation`) : NumPy ne
    /// prend pas ici le meme chemin que pour `integers`.
    fn intervalle(&mut self, max: u64) -> u64 {
        if max == 0 {
            return 0;
        }
        let masque = u64::MAX >> max.leading_zeros();
        loop {
            let v = if max <= u64::from(u32::MAX) {
                u64::from(self.next_u32())
            } else {
                self.next_u64()
            } & masque;
            if v <= max {
                return v;
            }
        }
    }

    /// `rng.integers(bas, haut)` : entier de `[bas, haut)`, borne haute exclue.
    ///
    /// `rng.integers(n)` s'ecrit `integers(0, n)` ; `endpoint=True` s'ecrit
    /// `integers(bas, haut + 1)`.
    ///
    /// # Panics
    ///
    /// Si `bas >= haut`.
    pub fn integers(&mut self, bas: i64, haut: i64) -> i64 {
        assert!(bas < haut, "integers : intervalle vide [{bas}, {haut})");
        let max = (haut.wrapping_sub(bas) as u64) - 1;
        bas.wrapping_add(self.borne(max) as i64)
    }

    /// `rng.standard_normal()` : loi normale centree reduite, par bandes (ziggurat).
    pub fn standard_normal(&mut self) -> f64 {
        loop {
            let r = self.next_u64();
            let bande = (r & 0xff) as usize;
            let r = r >> 8;
            let negatif = r & 1 == 1;
            let rabs = (r >> 1) & 0x000f_ffff_ffff_ffff;
            let mut x = rabs as f64 * f64::from_bits(WI[bande]);
            if negatif {
                x = -x;
            }
            if rabs < KI[bande] {
                return x;
            }
            if bande == 0 {
                loop {
                    let xx = -NORMALE_INV_R * (-self.random()).ln_1p();
                    let yy = -(-self.random()).ln_1p();
                    if yy + yy > xx * xx {
                        return if (rabs >> 8) & 1 == 1 {
                            -(NORMALE_R + xx)
                        } else {
                            NORMALE_R + xx
                        };
                    }
                }
            }
            let (dessus, dessous) = (f64::from_bits(FI[bande - 1]), f64::from_bits(FI[bande]));
            if (dessus - dessous) * self.random() + dessous < (-0.5 * x * x).exp() {
                return x;
            }
        }
    }

    /// `rng.normal(moyenne, ecart_type)`.
    pub fn normal(&mut self, moyenne: f64, ecart_type: f64) -> f64 {
        moyenne + ecart_type * self.standard_normal()
    }

    /// `rng.lognormal(moyenne, sigma)`.
    pub fn lognormal(&mut self, moyenne: f64, sigma: f64) -> f64 {
        self.normal(moyenne, sigma).exp()
    }

    /// `rng.standard_exponential()` : loi exponentielle de moyenne 1, par bandes.
    pub fn standard_exponential(&mut self) -> f64 {
        loop {
            let r = self.next_u64() >> 3;
            let bande = (r & 0xff) as usize;
            let r = r >> 8;
            let x = r as f64 * f64::from_bits(WE[bande]);
            if r < KE[bande] {
                return x;
            }
            if bande == 0 {
                return EXPONENTIELLE_R - (-self.random()).ln_1p();
            }
            let (dessus, dessous) = (f64::from_bits(FE[bande - 1]), f64::from_bits(FE[bande]));
            if (dessus - dessous) * self.random() + dessous < (-x).exp() {
                return x;
            }
        }
    }

    /// `rng.exponential(echelle)` : l'argument est la moyenne, pas le taux.
    pub fn exponential(&mut self, echelle: f64) -> f64 {
        echelle * self.standard_exponential()
    }

    /// `rng.standard_gamma(forme)`.
    ///
    /// # Panics
    ///
    /// Si `forme` est negative ou n'est pas un nombre.
    pub fn standard_gamma(&mut self, forme: f64) -> f64 {
        assert!(forme >= 0.0, "standard_gamma : forme = {forme}");
        if forme == 1.0 {
            return self.standard_exponential();
        }
        if forme == 0.0 {
            return 0.0;
        }
        if forme < 1.0 {
            loop {
                let u = self.random();
                let v = self.standard_exponential();
                if u <= 1.0 - forme {
                    let x = u.powf(1.0 / forme);
                    if x <= v {
                        return x;
                    }
                } else {
                    let y = -((1.0 - u) / forme).ln();
                    let x = (1.0 - forme + forme * y).powf(1.0 / forme);
                    if x <= v + y {
                        return x;
                    }
                }
            }
        }
        let b = forme - 1.0 / 3.0;
        let c = 1.0 / (9.0 * b).sqrt();
        loop {
            let (x, v) = loop {
                let x = self.standard_normal();
                let v = 1.0 + c * x;
                if v > 0.0 {
                    break (x, v);
                }
            };
            let v = v * v * v;
            let u = self.random();
            if u < 1.0 - 0.0331 * (x * x) * (x * x)
                || u.ln() < 0.5 * x * x + b * (1.0 - v + v.ln())
            {
                return b * v;
            }
        }
    }

    /// `rng.gamma(forme, echelle)`.
    pub fn gamma(&mut self, forme: f64, echelle: f64) -> f64 {
        echelle * self.standard_gamma(forme)
    }

    /// `rng.dirichlet(alpha)` : un point du simplexe.
    ///
    /// # Panics
    ///
    /// Si tous les `alpha` sont sous 0,1 : NumPy passe alors par la loi beta, que ce
    /// module ne porte pas.
    pub fn dirichlet(&mut self, alpha: &[f64]) -> Vec<f64> {
        assert!(
            alpha.iter().any(|&a| a >= 0.1),
            "dirichlet : au moins un alpha >= 0.1 est attendu"
        );
        let tires: Vec<f64> = alpha.iter().map(|&a| self.standard_gamma(a)).collect();
        let mut somme = 0.0;
        for t in &tires {
            somme += t;
        }
        let inverse = 1.0 / somme;
        tires.iter().map(|t| t * inverse).collect()
    }

    /// `rng.choice(n, size=taille)` : indices tires avec remise.
    ///
    /// Pour `rng.choice(liste, ...)`, prendre `n = liste.len()` et lire la liste aux
    /// indices rendus. Un seul tirage (`rng.choice(n)`) s'ecrit `choice(n, 1)[0]`.
    ///
    /// # Panics
    ///
    /// Si `n == 0`.
    pub fn choice(&mut self, n: usize, taille: usize) -> Vec<usize> {
        assert!(n > 0, "choice : population vide");
        (0..taille).map(|_| self.borne(n as u64 - 1) as usize).collect()
    }

    /// `rng.choice(n, size=taille, p=poids)` : indices tires avec remise, selon des
    /// probabilites de somme 1.
    ///
    /// # Panics
    ///
    /// Si les poids sont vides, negatifs, ou de somme differente de 1.
    pub fn choice_p(&mut self, poids: &[f64], taille: usize) -> Vec<usize> {
        verifie_poids(poids);
        let cumul = cumul_normalise(poids);
        (0..taille).map(|_| rang(&cumul, self.random())).collect()
    }

    /// `rng.choice(n, size=taille, replace=False)` : indices tous differents.
    ///
    /// # Panics
    ///
    /// Si `taille > n`.
    pub fn choice_no_replace(&mut self, n: usize, taille: usize) -> Vec<usize> {
        assert!(taille <= n, "choice_no_replace : {taille} tirages parmi {n}");
        if n > 10_000 && taille > n / 50 {
            // Grand echantillon : melange de la seule fin du tableau.
            let mut indices: Vec<usize> = (0..n).collect();
            self.melange_lemire(&mut indices, (n - taille).max(1));
            return indices.split_off(n - taille);
        }
        // Algorithme de Floyd : au tour j, un indice deja pris est remplace par j.
        let mut pris = std::collections::HashSet::with_capacity(taille);
        let mut indices = Vec::with_capacity(taille);
        for j in n - taille..n {
            let v = self.borne(j as u64) as usize;
            let retenu = if pris.insert(v) { v } else { j };
            pris.insert(retenu);
            indices.push(retenu);
        }
        self.melange_lemire(&mut indices, 1);
        indices
    }

    /// `rng.choice(n, size=taille, replace=False, p=poids)` : indices tous differents,
    /// selon des probabilites de somme 1.
    ///
    /// # Panics
    ///
    /// Si les poids sont invalides, ou s'il y a moins de poids non nuls que de tirages.
    pub fn choice_p_no_replace(&mut self, poids: &[f64], taille: usize) -> Vec<usize> {
        verifie_poids(poids);
        assert!(
            poids.iter().filter(|&&p| p > 0.0).count() >= taille,
            "choice_p_no_replace : moins de poids non nuls que de tirages"
        );
        let mut poids = poids.to_vec();
        let mut trouves: Vec<usize> = Vec::with_capacity(taille);
        while trouves.len() < taille {
            // NumPy tire d'un coup tout ce qui manque, puis retire les doublons.
            let x: Vec<f64> = (trouves.len()..taille).map(|_| self.random()).collect();
            for &i in &trouves {
                poids[i] = 0.0;
            }
            let cumul = cumul_normalise(&poids);
            for i in x.into_iter().map(|u| rang(&cumul, u)) {
                if !trouves.contains(&i) {
                    trouves.push(i);
                }
            }
        }
        trouves
    }

    fn melange_lemire(&mut self, x: &mut [usize], premier: usize) {
        for i in (premier..x.len()).rev() {
            let j = self.borne(i as u64) as usize;
            x.swap(i, j);
        }
    }

    /// `rng.shuffle(x)` : Fisher-Yates, du dernier indice vers le premier.
    pub fn shuffle<T>(&mut self, x: &mut [T]) {
        for i in (1..x.len()).rev() {
            let j = self.intervalle(i as u64) as usize;
            x.swap(i, j);
        }
    }

    /// `rng.permutation(n)` : les entiers de `0` a `n - 1`, melanges.
    ///
    /// Pour `rng.permutation(tableau)`, lire le tableau aux indices rendus.
    pub fn permutation(&mut self, n: usize) -> Vec<usize> {
        let mut indices: Vec<usize> = (0..n).collect();
        self.shuffle(&mut indices);
        indices
    }
}

fn verifie_poids(poids: &[f64]) {
    assert!(!poids.is_empty(), "choice : poids vides");
    assert!(
        poids.iter().all(|&p| p >= 0.0),
        "choice : un poids est negatif ou n'est pas un nombre"
    );
    let somme: f64 = poids.iter().sum();
    assert!(
        (somme - 1.0).abs() <= f64::EPSILON.sqrt(),
        "choice : les poids somment a {somme}, pas a 1"
    );
}

/// `cdf = p.cumsum(); cdf /= cdf[-1]`.
fn cumul_normalise(poids: &[f64]) -> Vec<f64> {
    let mut somme = 0.0;
    let mut cumul: Vec<f64> = poids
        .iter()
        .map(|p| {
            somme += p;
            somme
        })
        .collect();
    for c in cumul.iter_mut() {
        *c /= somme;
    }
    cumul
}

/// `cdf.searchsorted(u, side='right')`.
fn rang(cumul: &[f64], u: f64) -> usize {
    cumul.partition_point(|&c| c <= u)
}

#[cfg(test)]
mod tests {
    //! Parite avec NumPy 2.4.4. Les valeurs attendues sont les `repr` de Python, donc
    //! les memes `f64` au bit pres. Pour les reproduire :
    //! `rng = np.random.default_rng(graine)`, puis les appels de chaque test dans
    //! l'ordre. Un test qui finit par `next_u64` controle aussi le nombre de tirages
    //! consommes (`rng.bit_generator.random_raw()`).

    use super::*;

    fn proches(rust: &[f64], numpy: &[f64]) {
        assert_eq!(rust.len(), numpy.len());
        for (r, p) in rust.iter().zip(numpy) {
            assert!((r - p).abs() <= 1e-13 * p.abs(), "{r} contre {p}");
        }
    }

    #[test]
    fn graine_42_enchainement_de_lois() {
        let mut g = default_rng(42);
        let u = [(); 4].map(|()| g.random());
        assert_eq!(
            u,
            [
                0.7739560485559633,
                0.4388784397520523,
                0.8585979199113825,
                0.6973680290593639
            ]
        );
        assert_eq!([(); 6].map(|()| g.integers(0, 10)), [2, 0, 5, 9, 7, 7]);
        let z = [(); 4].map(|()| g.normal(0.0, 1.0));
        assert_eq!(
            z,
            [
                -0.3162425923435822,
                -0.016801157504288795,
                -0.85304392757358,
                0.8793979748628286
            ]
        );
        let v = [(); 2].map(|()| g.uniform(-2.0, 10.0));
        assert_eq!(v, [9.121179866183223, 5.726381440967975]);
        let e = [(); 2].map(|()| g.exponential(2.5));
        assert_eq!(e, [0.9672370614747783, 3.0789641566539316]);
        assert_eq!(g.next_u64(), 4_191_814_544_400_666_938);
    }

    #[test]
    fn graines_d_un_et_de_deux_mots() {
        let attendu: [(u64, [f64; 2], [i64; 3]); 5] = [
            (
                0,
                [0.6369616873214543, 0.2697867137638703],
                [849, 635, 508],
            ),
            (
                1,
                [0.5118216247002567, 0.9504636963259353],
                [470, 509, 753],
            ),
            (
                123,
                [0.6823518632481435, 0.053821018802222675],
                [10, 680, 590],
            ),
            (
                (1 << 40) + 5,
                [0.004739459374490829, 0.3725845824112115],
                [9, -1, 447],
            ),
            (
                u64::MAX,
                [0.6800266789616931, 0.8453117585624743],
                [545, 678, 949],
            ),
        ];
        for (graine, reels, entiers) in attendu {
            let mut g = default_rng(graine);
            assert_eq!([g.random(), g.random()], reels, "graine {graine}");
            let mut g = default_rng(graine);
            let tires = [(); 3].map(|()| g.integers(-5, 1000));
            assert_eq!(tires, entiers, "graine {graine}");
        }
    }

    #[test]
    fn graine_en_liste() {
        let attendu: [(&[u64], [f64; 2]); 3] = [
            (&[1, 2], [0.44841514333227195, 0.4308819875443376]),
            (
                &[1, 2, 3, 4, 5, 6],
                [0.6218049217551649, 0.11940126789606353],
            ),
            (&[(1 << 40) + 5, 3], [0.7278392106064934, 0.7317157856484809]),
        ];
        for (entropie, reels) in attendu {
            let mut g = NpRng::from_entropy(entropie);
            assert_eq!([g.random(), g.random()], reels, "{entropie:?}");
        }
    }

    #[test]
    fn la_moitie_haute_attend_le_tirage_entier_suivant() {
        // Un `random` intercale ne vide pas la reserve de 32 bits.
        let mut g = default_rng(42);
        assert_eq!(g.integers(0, 100), 8);
        assert_eq!(g.random(), 0.4388784397520523);
        assert_eq!(g.integers(0, 100), 77);
        assert_eq!(g.random(), 0.8585979199113825);
        assert_eq!(g.integers(0, 100), 8);
    }

    #[test]
    fn grands_intervalles() {
        let mut g = default_rng(7);
        let bornes = [
            (0, 1 << 32),
            (0, (1 << 32) + 1),
            (-(1 << 62), 1 << 62),
            (0, i64::MAX),
            (3, 4),
            (0, 3_000_000_000),
        ];
        assert_eq!(
            bornes.map(|(a, b)| g.integers(a, b)),
            [
                4_058_335_883,
                3_853_503_933,
                2_542_751_686_368_525_489,
                2_077_169_698_657_866_656,
                3,
                166_594_732
            ]
        );
    }

    #[test]
    fn branches_rares_consomment_autant_de_tirages() {
        // 200 000 tirages passent par la queue et par les rejets de chaque loi.
        let mut g = default_rng(7);
        for _ in 0..200_000 {
            g.standard_normal();
        }
        assert_eq!(g.next_u64(), 14_342_505_758_154_772_859);
        let mut g = default_rng(7);
        for _ in 0..200_000 {
            g.standard_exponential();
        }
        assert_eq!(g.next_u64(), 619_270_014_139_054_380);
    }

    #[test]
    fn melanges() {
        assert_eq!(
            default_rng(42).permutation(10),
            [5, 6, 0, 7, 3, 2, 4, 9, 1, 8]
        );
        let mut x = ['a', 'b', 'c', 'd', 'e', 'f'];
        default_rng(42).shuffle(&mut x);
        assert_eq!(x, ['d', 'c', 'f', 'e', 'b', 'a']);
    }

    #[test]
    fn choix_avec_et_sans_remise() {
        let p = [0.1, 0.05, 0.25, 0.0, 0.2, 0.4];
        assert_eq!(default_rng(42).choice(5, 8), [0, 3, 3, 2, 2, 4, 0, 3]);
        assert_eq!(default_rng(42).choice_no_replace(10, 4), [4, 0, 5, 6]);
        assert_eq!(default_rng(42).choice_p(&p, 8), [5, 4, 5, 5, 0, 5, 5, 5]);
        assert_eq!(default_rng(42).choice_p_no_replace(&p, 4), [5, 4, 0, 2]);
    }

    #[test]
    fn grand_echantillon_sans_remise() {
        // Au-dela de 10 000 elements et d'un cinquantieme, NumPy change d'algorithme.
        let mut g = default_rng(3);
        let tires = g.choice_no_replace(12_000, 6_000);
        assert_eq!(tires[..4], [1266, 8622, 9654, 1521]);
        assert_eq!(tires.iter().sum::<usize>(), 35_888_536);
        assert_eq!(g.next_u64(), 13_232_324_332_175_638_140);
    }

    #[test]
    fn gamma_dirichlet_lognormale() {
        let mut g = default_rng(42);
        proches(
            &[(); 3].map(|()| g.standard_gamma(2.0)),
            &[2.0918172704999494, 2.8353455897858653, 1.8372155803071377],
        );
        proches(
            &[(); 3].map(|()| g.gamma(0.5, 2.0)),
            &[0.03282620575464939, 0.2749823495495718, 0.8968603206247577],
        );
        proches(
            &[(); 2].map(|()| g.lognormal(0.1, 0.7)),
            &[1.533045898226881, 0.6056186847685239],
        );
        proches(
            &g.dirichlet(&[1.0, 1.0, 1.0]),
            &[0.07001557028804613, 0.24097084581270664, 0.6890135838992473],
        );
        proches(
            &g.dirichlet(&[0.5, 2.0, 3.5]),
            &[0.10006481695813702, 0.21909603795408694, 0.6808391450877759],
        );
        assert_eq!(g.next_u64(), 3_590_450_430_582_768_912);
    }

    #[test]
    #[should_panic(expected = "intervalle vide")]
    fn intervalle_vide_refuse() {
        default_rng(0).integers(5, 5);
    }

    #[test]
    #[should_panic(expected = "pas a 1")]
    fn poids_non_normalises_refuses() {
        default_rng(0).choice_p(&[0.5, 0.6], 1);
    }
}
