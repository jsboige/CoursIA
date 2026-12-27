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
}
