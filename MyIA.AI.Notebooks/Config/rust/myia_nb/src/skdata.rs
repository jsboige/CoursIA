//! Jeux de donnees embarques dans la crate, pour les carnets jumeaux Rust.
//!
//! Le carnet `MLC-05b-Calibration-Probabilites-Rust.ipynb` ne charge aucun fichier a
//! l'execution : `breast_cancer_05b` lit le contenu compile dans le binaire du kernel.
//! Le fichier `data/breast_cancer_05b.csv` reprend, dans l'ordre de `sklearn.datasets.
//! load_breast_cancer()`, deux mesures du jeu breast_cancer (UCI ML Repository, id 17) :
//! `mean perimeter` et `mean fractal dimension`, plus l'etiquette binaire.
//!
//! Attribution (CC BY 4.0) : William Wolberg, Olvi Mangasarian, Nick Street (don
//! 1995-10-31) ; Wolberg, Mangasarian, Street & Street (1993), Nuclear feature
//! extraction for breast tumor diagnosis, DOI 10.24432/C5DW2B. Les lignes et valeurs
//! proviennent de scikit-learn 1.8.0, sans transformation.
//!
//! Format : une ligne par patient, `mean_perimeter,mean_fractal_dimension,label` avec
//! `label` = 1 pour benin, 0 pour malin ; les lignes commencant par `#` sont des
//! commentaires et sont ignorees.
//!
//! `make_regression` regenere un jeu au lieu de le lire : il rejoue
//! `sklearn.datasets.make_regression` de scikit-learn 1.8.0. Le carnet
//! `MLC-02-Descente-de-gradient-Rust.ipynb` l'appelle la ou son jumeau Python
//! appelle scikit-learn, et les deux carnets travaillent le meme jeu.
//!
//! Tirages reproduits, dans l'ordre ou la fonction les prend : la lignee
//! "legacy" de NumPy (`np.random.RandomState`, MT19937 amorce par `init_genrand`,
//! porte par `Mt19937` du module `skforest`) ; la normale centree reduite par la
//! methode polaire de `legacy_gauss`, dont le second point tire sert a l'appel
//! suivant ; les permutations par Fisher-Yates avec rejet sur masque.

use crate::skforest::Mt19937;
use std::str::FromStr;

/// Contenu du fichier embarque (6 lignes de commentaire puis 569 lignes de donnees).
const BREAST_CANCER_05B: &str = include_str!("../data/breast_cancer_05b.csv");

/// Nombre de patients du jeu breast_cancer.
pub const BREAST_CANCER_05B_N: usize = 569;

/// Nombre de mesures retenues par carnet.
pub const BREAST_CANCER_05B_N_FEATURES: usize = 2;

/// Charge le jeu breast_cancer reduit a deux mesures.
///
/// Rend les mesures a plat (`n * 2` valeurs, lignes dans l'ordre du fichier) et les
/// etiquettes (`n` valeurs, 1 = benin). La conversion texte vers `f64` est celle de
/// `str::parse`, correctement arrondie : les bits obtenus sont ceux des valeurs
/// d'origine de scikit-learn.
pub fn breast_cancer_05b() -> (Vec<f64>, Vec<usize>) {
    let mut x = Vec::with_capacity(BREAST_CANCER_05B_N * BREAST_CANCER_05B_N_FEATURES);
    let mut y = Vec::with_capacity(BREAST_CANCER_05B_N);
    for (numero, brute) in BREAST_CANCER_05B.lines().enumerate() {
        let ligne = brute.trim();
        if ligne.is_empty() || ligne.starts_with('#') {
            continue;
        }
        let champs: Vec<&str> = ligne.split(',').collect();
        assert_eq!(champs.len(), 3, "breast_cancer_05b, ligne {} : 3 champs attendus", numero + 1);
        let perimetre = champ_f64(champs[0], "mean_perimeter", numero + 1);
        let fractale = champ_f64(champs[1], "mean_fractal_dimension", numero + 1);
        let etiquette = champ_usize(champs[2], "label", numero + 1);
        x.push(perimetre);
        x.push(fractale);
        y.push(etiquette);
    }
    assert_eq!(y.len(), BREAST_CANCER_05B_N, "breast_cancer_05b : nombre de lignes inattendu");
    (x, y)
}

/// Convertit un champ decimal en `f64` ; une valeur illisible nomme la ligne et le champ.
fn champ_f64(texte: &str, champ: &str, numero: usize) -> f64 {
    match f64::from_str(texte) {
        Ok(v) => v,
        Err(e) => panic!("breast_cancer_05b, ligne {} : {} illisible ({})", numero, champ, e),
    }
}

/// Convertit un champ entier en `usize` ; une valeur illisible nomme la ligne et le champ.
fn champ_usize(texte: &str, champ: &str, numero: usize) -> usize {
    match usize::from_str(texte) {
        Ok(v) => v,
        Err(e) => panic!("breast_cancer_05b, ligne {} : {} illisible ({})", numero, champ, e),
    }
}

/// Nombre maximal de variables informatives : le reglage `n_informative="auto"`.
const MAX_VARIABLES_INFORMATIVES: usize = 10;

/// Genere un jeu de regression a une cible, comme `sklearn.datasets.make_regression`.
///
/// Rend les mesures a plat (`n_samples * n_features` valeurs, ligne par ligne) et
/// la cible (`n_samples` valeurs). Les reglages sont ceux du carnet
/// `MLC-02-Descente-de-gradient` : rang plein, `min(n_features, 10)` premieres
/// variables informatives, de pentes uniformes dans `[0, 100)`, bruit gaussien
/// d'ecart type `noise` (tire seulement si `noise > 0`), ordonnee a l'origine
/// `bias`, puis melange des lignes et des colonnes. `seed` joue le role de
/// `random_state`.
///
/// La cible d'une ligne vaut la somme de ses mesures ponderes par les pentes,
/// plus `bias`, plus le bruit : la meme suite d'operations que la source, pour
/// que les deux carnets affichent les memes chiffres.
pub fn make_regression(
    n_samples: usize,
    n_features: usize,
    noise: f64,
    bias: f64,
    seed: u32,
) -> (Vec<f64>, Vec<f64>) {
    let mut tirages = Tirages::new(seed);

    // Les mesures, ligne par ligne.
    let mut x: Vec<f64> = Vec::with_capacity(n_samples * n_features);
    for _ in 0..n_samples * n_features {
        x.push(tirages.normale());
    }

    // Les pentes des variables informatives ; les autres valent zero.
    let mut pentes = vec![0.0f64; n_features];
    for pente in pentes.iter_mut().take(n_features.min(MAX_VARIABLES_INFORMATIVES)) {
        *pente = 100.0 * tirages.uniforme();
    }

    // La cible : signal, ordonnee, puis bruit.
    let mut y: Vec<f64> = Vec::with_capacity(n_samples);
    for ligne in 0..n_samples {
        let mut signal = 0.0f64;
        for colonne in 0..n_features {
            signal += x[ligne * n_features + colonne] * pentes[colonne];
        }
        y.push(signal + bias);
    }
    // Le bruit n'est tire que s'il est strictement positif : a zero, la source
    // n'y touche pas et les permutations qui suivent partent du meme etat.
    if noise > 0.0 {
        for cible in y.iter_mut() {
            *cible += noise * tirages.normale();
        }
    }

    // Melange des lignes : une seule permutation, appliquee aux mesures et a la cible.
    let lignes = tirages.permutation(n_samples);
    let y: Vec<f64> = lignes.iter().map(|&ancienne| y[ancienne]).collect();
    let mut x_range: Vec<f64> = vec![0.0; x.len()];
    for (nouvelle, &ancienne) in lignes.iter().enumerate() {
        x_range[nouvelle * n_features..(nouvelle + 1) * n_features]
            .copy_from_slice(&x[ancienne * n_features..(ancienne + 1) * n_features]);
    }

    // Melange des colonnes de mesures.
    let colonnes = tirages.permutation(n_features);
    for nouvelle_ligne in 0..n_samples {
        let bloc = &mut x_range[nouvelle_ligne * n_features..(nouvelle_ligne + 1) * n_features];
        let ancien = bloc.to_vec();
        for (nouvelle_colonne, &ancienne_colonne) in colonnes.iter().enumerate() {
            bloc[nouvelle_colonne] = ancien[ancienne_colonne];
        }
    }

    (x_range, y)
}

/// Les tirages d'un `np.random.RandomState` : le generateur et le point de la
/// normale garde pour l'appel suivant. Le cache dure autant que le generateur.
struct Tirages {
    generateur: Mt19937,
    cache_normale: Option<f64>,
}

impl Tirages {
    fn new(seed: u32) -> Tirages {
        Tirages {
            generateur: Mt19937::new(seed),
            cache_normale: None,
        }
    }

    /// `rk_double` de NumPy : 53 bits de mantisse pris dans deux mots de 32 bits.
    fn uniforme(&mut self) -> f64 {
        let a = f64::from(self.generateur.next_u32() >> 5);
        let b = f64::from(self.generateur.next_u32() >> 6);
        (a * 67108864.0 + b) / 9007199254740992.0
    }

    /// `legacy_gauss` de NumPy : methode polaire, dans l'ordre de ses tirages.
    fn normale(&mut self) -> f64 {
        if let Some(garde) = self.cache_normale.take() {
            return garde;
        }
        loop {
            let x1 = 2.0 * self.uniforme() - 1.0;
            let x2 = 2.0 * self.uniforme() - 1.0;
            let r2 = x1 * x1 + x2 * x2;
            if r2 < 1.0 && r2 != 0.0 {
                let f = (-2.0 * r2.ln() / r2).sqrt();
                self.cache_normale = Some(f * x1);
                return f * x2;
            }
        }
    }

    /// `permutation(n)` de NumPy.
    fn permutation(&mut self, n: usize) -> Vec<usize> {
        self.generateur.permutation(n)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn breast_cancer_05b_dimensions() {
        let (x, y) = breast_cancer_05b();
        assert_eq!(y.len(), 569);
        assert_eq!(x.len(), 569 * 2);
    }

    #[test]
    fn breast_cancer_05b_premiere_ligne() {
        let (x, y) = breast_cancer_05b();
        assert_eq!(x[0], 122.8);
        assert_eq!(x[1], 0.07871);
        assert_eq!(y[0], 0);
    }

    #[test]
    fn breast_cancer_05b_etiquettes_binaires() {
        let (_, y) = breast_cancer_05b();
        assert!(y.iter().all(|&v| v == 0 || v == 1));
        // 357 benins (etiquette 1) et 212 malins dans le jeu complet.
        let benins = y.iter().filter(|&&v| v == 1).count();
        assert_eq!(benins, 357);
    }

    // Valeurs de reference de make_regression : scikit-learn 1.8.0 et NumPy 2.5.3,
    // lues par `repr(float(v))` sur le carnet Python.

    #[test]
    fn make_regression_une_variable_rejoue_numpy() {
        // make_regression(n_samples=100, n_features=1, noise=20.0, bias=3.0, random_state=42)
        let (x, y) = make_regression(100, 1, 20.0, 3.0, 42);
        assert_eq!(x.len(), 100);
        assert_eq!(y.len(), 100);
        let x_attendu = [
            0.9312801191161986,
            0.08704706823817122,
            -1.0577109289559004,
            0.3142473325952739,
        ];
        for (i, attendu) in x_attendu.iter().enumerate() {
            assert_eq!(x[i], *attendu, "x[{}]", i);
        }
        assert_eq!(x[99], -0.3092123758512146);
        let y_attendu = [
            65.6872019955535,
            -20.763980726880405,
            -22.686765822851868,
            10.936456538764315,
        ];
        for (i, attendu) in y_attendu.iter().enumerate() {
            assert_eq!(y[i], *attendu, "y[{}]", i);
        }
    }

    #[test]
    fn make_regression_une_variable_donne_le_meme_ajustement_que_numpy() {
        // Tout le jeu intervient : moindres carres de la cible sur la mesure,
        // en forme close centree, et cout quadratique moyen de depart.
        let (x, y) = make_regression(100, 1, 20.0, 3.0, 42);
        let n = y.len() as f64;
        let x_moyen = x.iter().sum::<f64>() / n;
        let y_moyen = y.iter().sum::<f64>() / n;
        let sxx: f64 = x.iter().map(|v| (v - x_moyen) * (v - x_moyen)).sum();
        let sxy: f64 = x
            .iter()
            .zip(y.iter())
            .map(|(xi, yi)| (xi - x_moyen) * (yi - y_moyen))
            .sum();
        let pente = sxy / sxx;
        let ordonnee = y_moyen - pente * x_moyen;
        assert!((pente - 47.13323966963204).abs() < 1e-9, "pente {}", pente);
        assert!((ordonnee - 5.330230641053945).abs() < 1e-9, "ordonnee {}", ordonnee);
        let cout: f64 = y.iter().map(|v| v * v).sum::<f64>() / n;
        assert!((cout - 2126.3453353858504).abs() < 1e-9, "cout {}", cout);
    }

    #[test]
    fn make_regression_deux_variables_rejoue_numpy() {
        // make_regression(n_samples=100, n_features=2, noise=20.0, bias=3.0, random_state=42)
        let (x, y) = make_regression(100, 2, 20.0, 3.0, 42);
        assert_eq!(x.len(), 200);
        assert_eq!(y.len(), 100);
        let x_attendu = [
            [-1.1913034972026486, 0.6565536086338297],
            [0.058208718445999896, -1.142970297830623],
            [0.5868570938002703, 2.1904556258099785],
        ];
        for (ligne, attendu) in x_attendu.iter().enumerate() {
            for colonne in 0..2 {
                assert_eq!(
                    x[2 * ligne + colonne],
                    attendu[colonne],
                    "x[{}][{}]",
                    ligne,
                    colonne
                );
            }
        }
        // La cible additionne deux produits : elle se compare a 1e-9 pres.
        let y_attendu = [-39.643716488577795, -87.76419735815395, 211.6999767074802];
        for (i, attendu) in y_attendu.iter().enumerate() {
            assert!((y[i] - attendu).abs() < 1e-9, "y[{}] = {}", i, y[i]);
        }
        let somme: f64 = x.iter().map(|v| v.abs()).sum();
        assert!((somme - 147.90086806558372).abs() < 1e-9, "somme |x| {}", somme);
    }

    #[test]
    fn make_regression_trois_variables_sans_bruit_rejoue_numpy() {
        // make_regression(n_samples=7, n_features=3, noise=0.0, bias=0.0, random_state=1)
        // Le nombre de mesures est impair : le bruit nul commence par le point
        // garde en cache, et les deux permutations suivent.
        let (x, y) = make_regression(7, 3, 0.0, 0.0, 1);
        let x_attendu: [[f64; 3]; 7] = [
            [-0.2493703754774101, 1.462107937044974, -2.060140709497654],
            [-1.0998912673140309, -0.17242820755043575, -0.8778584179213718],
            [0.04221374671559283, 0.5828152137158222, -1.1006191772129212],
            [-0.3224172040135075, -0.38405435466841564, 1.1337694423354374],
            [1.6243453636632417, -0.6117564136500754, -0.5281717522634557],
            [1.74481176421648, -0.7612069008951028, 0.31903909605709857],
            [-1.0729686221561705, 0.8654076293246785, -2.3015386968802827],
        ];
        for (ligne, attendu) in x_attendu.iter().enumerate() {
            for colonne in 0..3 {
                assert_eq!(
                    x[3 * ligne + colonne],
                    attendu[colonne],
                    "x[{}][{}]",
                    ligne,
                    colonne
                );
            }
        }
        let y_attendu = [
            101.14434005777433,
            -91.50439021566766,
            49.52838868575429,
            -52.11466434602135,
            59.48676397591117,
            56.83267491241946,
            -5.63937084001557,
        ];
        for (i, attendu) in y_attendu.iter().enumerate() {
            assert!((y[i] - attendu).abs() < 1e-9, "y[{}] = {}", i, y[i]);
        }
    }

    #[test]
    fn make_regression_une_variable_sans_bruit_rejoue_numpy() {
        // make_regression(n_samples=5, n_features=1, noise=0.0, bias=0.0, random_state=7)
        let (x, y) = make_regression(5, 1, 0.0, 0.0, 7);
        let x_attendu = [
            -0.4659373705408328,
            0.0328201636785844,
            0.40751628299650783,
            1.690525703800356,
            -0.7889230286257386,
        ];
        let y_attendu = [
            -12.50757525393288,
            0.8810211264655674,
            10.939325538248807,
            45.380299576416554,
            -21.17776931831726,
        ];
        for i in 0..5 {
            assert_eq!(x[i], x_attendu[i], "x[{}]", i);
            assert_eq!(y[i], y_attendu[i], "y[{}]", i);
        }
    }

    #[test]
    fn make_regression_meme_graine_meme_jeu() {
        let premier = make_regression(100, 2, 20.0, 3.0, 42);
        let second = make_regression(100, 2, 20.0, 3.0, 42);
        assert_eq!(premier.0, second.0);
        assert_eq!(premier.1, second.1);
        let autre = make_regression(100, 2, 20.0, 3.0, 43);
        assert_ne!(premier.0, autre.0);
    }
}
