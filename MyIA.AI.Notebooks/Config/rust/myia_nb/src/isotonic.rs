//! Regression isotonique : Pool Adjacent Violators (PAVA) puis interpolation lineaire.
//!
//! Replique `IsotonicRegression(out_of_bounds="clip")` de scikit-learn 1.8.0 sur des
//! etiquettes 0/1 : scores tries, abscisses egales moyennees, PAVA a poids egaux,
//! noeuds conserves aux bornes et a chaque changement de valeur ajustee, predictions
//! bornees a l'intervalle des abscisses puis interpolees lineairement.
//!
//! Reference : Zadrozny, B. & Elkan, C. (2002). Transforming classifier scores into
//! accurate multiclass probability estimates. KDD 2002.

/// Pool Adjacent Violators : moyenne ponderee croissante la plus proche.
///
/// Les entrees `y` sont niveau par niveau et `w` leur poids ; le resultat a la meme
/// longueur que `y` et est croissant (au sens de la moyenne ponderee).
pub fn pava(y: &[f64], w: &[f64]) -> Vec<f64> {
    assert_eq!(y.len(), w.len(), "pava : y et w de longueurs differentes");
    let sommes: Vec<f64> = y.iter().zip(w).map(|(niveau, poids)| niveau * poids).collect();
    pava_sommes(&sommes, w)
}

// Le regroupement des scores dispose deja des sommes ponderees exactes.
fn pava_sommes(y: &[f64], w: &[f64]) -> Vec<f64> {
    let mut sum_y: Vec<f64> = Vec::new();
    let mut sum_w: Vec<f64> = Vec::new();
    let mut sizes: Vec<usize> = Vec::new();
    for i in 0..y.len() {
        sum_y.push(y[i]);
        sum_w.push(w[i]);
        sizes.push(1);
        while sum_y.len() > 1 {
            let k = sum_y.len() - 1;
            if sum_y[k - 1] / sum_w[k - 1] > sum_y[k] / sum_w[k] {
                let a = sum_y.pop().unwrap();
                let b = sum_w.pop().unwrap();
                let c = sizes.pop().unwrap();
                sum_y[k - 1] += a;
                sum_w[k - 1] += b;
                sizes[k - 1] += c;
            } else {
                break;
            }
        }
    }
    let mut out = Vec::with_capacity(y.len());
    for k in 0..sum_y.len() {
        for _ in 0..sizes[k] {
            out.push(sum_y[k] / sum_w[k]);
        }
    }
    out
}

/// Regression isotonique ajustee : noeuds `(x, y)` croissants en `x` et en `y`.
///
/// `x` porte les abscisses conservees (minimum, maximum et changements de palier),
/// `y` la valeur ajustee correspondante.
pub struct Isotonic {
    pub x: Vec<f64>,
    pub y: Vec<f64>,
}

impl Isotonic {
    /// Ajuste l'isotonique sur des scores et des etiquettes binaires (0/1).
    ///
    /// Les couples sont tries par (score, etiquette) ; des scores egaux donnent une
    /// seule abscisse dont l'etiquette est la moyenne (effectif comme poids).
    pub fn fit(scores: &[f64], targets: &[usize]) -> Isotonic {
        let mut pairs: Vec<(f64, f64)> =
            scores.iter().zip(targets.iter()).map(|(s, &t)| (*s, t as f64)).collect();
        pairs.sort_by(|a, b| a.0.total_cmp(&b.0).then(a.1.total_cmp(&b.1)));
        // Scores egaux : une seule abscisse, etiquettes moyennees (effectif = poids).
        let mut ux: Vec<f64> = Vec::new();
        let mut sum_y: Vec<f64> = Vec::new();
        let mut sum_w: Vec<f64> = Vec::new();
        for (x, y) in pairs {
            match ux.last() {
                Some(last) if *last == x => {
                    let k = ux.len() - 1;
                    sum_y[k] += y;
                    sum_w[k] += 1.0;
                }
                _ => {
                    ux.push(x);
                    sum_y.push(y);
                    sum_w.push(1.0);
                }
            }
        }
        let fitted = pava_sommes(&sum_y, &sum_w);
        let n = ux.len();
        let mut x = Vec::new();
        let mut y = Vec::new();
        for k in 0..n {
            let keep = k == 0
                || k == n - 1
                || fitted[k] != fitted[k - 1]
                || fitted[k] != fitted[k + 1];
            if keep {
                x.push(ux[k]);
                y.push(fitted[k]);
            }
        }
        Isotonic { x, y }
    }

    /// Predit la probabilite pour un score `t`.
    ///
    /// `t` est borne a `[x[0], x[dernier]]` (comportement `out_of_bounds="clip"`), puis
    /// la valeur est interpolee lineairement entre les deux noeuds encadrants. Le
    /// resultat est deja dans `[0, 1]` pour des etiquettes 0/1 ; un `.clamp(0.0, 1.0)`
    /// de l'appelant reste sans effet.
    pub fn predict(&self, t: f64) -> f64 {
        if self.x.len() == 1 {
            return self.y[0];
        }
        let t = t.clamp(self.x[0], *self.x.last().unwrap());
        let hi = self.x.partition_point(|&v| v < t).clamp(1, self.x.len() - 1);
        let lo = hi - 1;
        let slope = (self.y[hi] - self.y[lo]) / (self.x[hi] - self.x[lo]);
        slope * (t - self.x[lo]) + self.y[lo]
    }

    /// Nombre de noeuds conserves.
    pub fn node_count(&self) -> usize {
        self.x.len()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn pava_retablit_la_monotonie() {
        // 1 puis 0 viole la croissance : les deux niveaux fusionnent a 0.5.
        let out = pava(&[1.0, 0.0], &[1.0, 1.0]);
        assert_eq!(out, vec![0.5, 0.5]);
    }

    #[test]
    fn pava_garde_une_suite_deja_croissante() {
        let out = pava(&[0.0, 0.25, 0.75, 1.0], &[1.0, 1.0, 1.0, 1.0]);
        assert_eq!(out, vec![0.0, 0.25, 0.75, 1.0]);
    }

    #[test]
    fn pava_pondere_par_les_effectifs() {
        // Moyenne ponderee : (3 * 1 + 1 * 0) / 4 = 0.75.
        let out = pava(&[1.0, 0.0], &[3.0, 1.0]);
        assert_eq!(out, vec![0.75, 0.75]);
    }

    #[test]
    fn pava_poids_inegaux_sans_violation_et_fusions_en_cascade() {
        let croissant = pava(&[0.2, 0.8], &[3.0, 2.0]);
        assert!((croissant[0] - 0.2).abs() < 1e-12);
        assert!((croissant[1] - 0.8).abs() < 1e-12);
        let out = pava(&[3.0, 2.0, 0.0], &[1.0, 2.0, 3.0]);
        for valeur in out {
            assert!((valeur - 7.0 / 6.0).abs() < 1e-12);
        }
    }

    #[test]
    fn isotonic_suit_les_paliers() {
        let scores = [0.1, 0.2, 0.3, 0.4, 0.5, 0.6];
        let cibles = [0usize, 0, 1, 1, 0, 1];
        let iso = Isotonic::fit(&scores, &cibles);
        // Le creux 0 apres un 1 est lisse : la valeur ajustee est croissante.
        assert!(iso.y.windows(2).all(|w| w[0] <= w[1]));
        // Les bornes des scores sont conservees comme noeuds.
        assert_eq!(iso.x[0], 0.1);
        assert_eq!(*iso.x.last().unwrap(), 0.6);
        // Une prediction sous le minimum est bornee au premier palier.
        assert_eq!(iso.predict(0.0), iso.y[0]);
        // Une prediction au-dessus du maximum est bornee au dernier palier.
        let dernier = *iso.y.last().unwrap();
        assert!((iso.predict(1.0) - dernier).abs() < 1e-12);
    }

    #[test]
    fn isotonic_etiquettes_toutes_nulles() {
        let scores = [0.2, 0.4, 0.8];
        let cibles = [0usize, 0, 0];
        let iso = Isotonic::fit(&scores, &cibles);
        // Un palier constant ne garde que ses bornes.
        assert_eq!(iso.x, vec![0.2, 0.8]);
        assert_eq!(iso.y, vec![0.0, 0.0]);
        assert_eq!(iso.predict(0.5), 0.0);
    }

    #[test]
    fn isotonic_scores_egaux_regroupes() {
        let scores = [0.5, 0.5, 0.9];
        let cibles = [0usize, 1, 1];
        let iso = Isotonic::fit(&scores, &cibles);
        // Abscisse 0.5 unique, etiquette moyennee a 0.5.
        assert_eq!(iso.x, vec![0.5, 0.9]);
        assert_eq!(iso.y, vec![0.5, 1.0]);
        assert_eq!(iso.predict(0.5), 0.5);
    }

    #[test]
    fn isotonic_scores_repetes_et_fusion_ponderee() {
        // Le groupe 0.1 a trois etiquettes positives, puis le groupe 0.5 une nulle.
        let iso = Isotonic::fit(&[0.1, 0.1, 0.1, 0.5, 0.9], &[1, 1, 1, 0, 1]);
        assert_eq!(iso.x, vec![0.1, 0.5, 0.9]);
        assert_eq!(iso.y, vec![0.75, 0.75, 1.0]);
        assert_eq!(iso.predict(0.3), 0.75);
    }

    #[test]
    fn isotonic_interpole_lineairement() {
        let iso = Isotonic { x: vec![0.0, 1.0], y: vec![0.0, 1.0] };
        assert_eq!(iso.predict(0.25), 0.25);
        assert_eq!(iso.node_count(), 2);
    }

    #[test]
    fn isotonic_abscisse_unique() {
        let iso = Isotonic { x: vec![0.3], y: vec![0.7] };
        assert_eq!(iso.predict(0.0), 0.7);
        assert_eq!(iso.predict(0.9), 0.7);
    }
}
