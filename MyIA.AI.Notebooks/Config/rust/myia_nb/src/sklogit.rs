//! Regression logistique binaire ajustee comme scikit-learn 1.8.0 (solveur "lbfgs").
//!
//! scikit-learn minimise la perte logarithmique moyenne, penalisee en L2, par L-BFGS-B
//! (Byrd, Lu, Nocedal, Zhu, 1995). L'optimiseur s'arrete des que `max |g_i| <= tol`
//! (1e-4 par defaut) : le point rendu n'est pas l'optimum exact mais l'itere ou le critere
//! tombe. Ce module reecrit ce chemin complet : meme perte (codage 0/1, moyenne), meme
//! force de regularisation (`l2 = 1 / (C * n)`), meme recherche lineaire de More et
//! Thuente (MINPACK-2 : `dcsrch` et `dcstep`, traduits de scipy), memes tests d'arret.
//!
//! Credits. L-BFGS-B (Fortran version 3.0, avril 2011) est l'oeuvre de Ciyou Zhu,
//! Richard H. Byrd, Jorge Nocedal et Jose Luis Morales. Condition d'usage, reprise du
//! README de scipy (`scipy/optimize/lbfgsb_src/README`) : « This software is freely
//! available, but we expect that all publications describing work using this software,
//! or all commercial products using it, quote at least one of the references given
//! below. This software is released under the BSD License. » References :
//! - R. H. Byrd, P. Lu, J. Nocedal (1995), A limited memory algorithm for bound
//!   constrained optimization, SIAM J. Sci. Comput. 16(5), p. 1190-1208.
//! - C. Zhu, R. H. Byrd, J. Nocedal (1997), L-BFGS-B: Algorithm 778, ACM TOMS 23(4),
//!   p. 550-560.
//! - J. L. Morales, J. Nocedal (2011), Remark on Algorithm 778, ACM TOMS 38(1).
//!
//! Seul le cas sans bornes (`nbd = 0`) est porte, celui de la regression logistique de
//! scikit-learn : pas de point de Cauchy a chercher (le premier pas suit le gradient),
//! minimisation dans le sous-espace par la representation compacte de Byrd, Nocedal et
//! Schnabel, ecrite ici comme la recursion a deux boucles equivalente. Les constantes et
//! les enchainements de tests suivent scipy 1.18.1 (`scipy/optimize/src/lbfgsb.c`).

/// Nombre de couples (s, y) conserves par L-BFGS-B (`maxcor` de scipy : 10).
const MEMORY: usize = 10;

/// Critere d'arret rapporte par l'optimiseur.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Stop {
    /// `max |g_i| <= pgtol` (scipy : NORM_OF_PROJECTED_GRADIENT_<=_PGTOL).
    Gradient,
    /// Baisse de f sous `tol * max(|f_old|, |f|, 1)` (scipy : REL_REDUCTION_OF_F).
    RelReduction,
    /// Plafond d'iterations atteint.
    MaxIter,
    /// La recherche lineaire n'a pas trouve de pas acceptable.
    LineSearch,
}

/// Resultat d'une minimisation.
#[derive(Debug, Clone)]
pub struct Minimum {
    pub x: Vec<f64>,
    pub f: f64,
    pub g: Vec<f64>,
    pub n_iter: usize,
    pub n_evals: usize,
    pub stop: Stop,
}

/// Logit de `z` : 1 / (1 + exp(-z)), la forme unique de `scipy.special.expit`.
///
/// Une forme a deux branches (`exp(z) / (1 + exp(z))` du cote positif) est aussi
/// exacte en mathematiques mais rend un resultat different au dernier bit : mesure
/// sur les 171 probabilites de la regression de Platt du carnet 2.5b, la forme
/// unique reproduit toutes les valeurs de scikit-learn, chaque forme a deux
/// branches s'en ecarte sur 48 a 60 d'entre elles.
pub fn expit(z: f64) -> f64 {
    1.0 / (1.0 + (-z).exp())
}

fn dot(a: &[f64], b: &[f64]) -> f64 {
    let mut s = 0.0;
    for i in 0..a.len() {
        s += a[i] * b[i];
    }
    s
}

fn sup_norm(v: &[f64]) -> f64 {
    let mut m = 0.0;
    for x in v {
        let a = x.abs();
        if a > m {
            m = a;
        }
    }
    m
}

/// Mise a l'echelle des colonnes : moyenne et ecart-type populationnels (ddof = 0),
/// comme `StandardScaler` de scikit-learn ; une colonne constante garde l'echelle 1.
#[derive(Debug, Clone)]
pub struct Scaler {
    pub mean: Vec<f64>,
    pub scale: Vec<f64>,
}

impl Scaler {
    /// Ajuste la moyenne et l'echelle sur `x` (lignes de `n_features` colonnes).
    pub fn fit(x: &[f64], n_features: usize) -> Scaler {
        Scaler::fit_min_var(x, n_features, 0.0)
    }

    /// Ajuste en mettant a 1 l'echelle des colonnes de variance <= `min_var`.
    pub fn fit_min_var(x: &[f64], n_features: usize, min_var: f64) -> Scaler {
        let n = if n_features == 0 { 0 } else { x.len() / n_features };
        let mut mean = vec![0.0; n_features];
        let mut scale = vec![1.0; n_features];
        for j in 0..n_features {
            let mut s = 0.0;
            for i in 0..n {
                s += x[i * n_features + j];
            }
            let m = s / n as f64;
            let mut v = 0.0;
            for i in 0..n {
                let d = x[i * n_features + j] - m;
                v += d * d;
            }
            let var = v / n as f64;
            mean[j] = m;
            scale[j] = if var > min_var { var.sqrt() } else { 1.0 };
        }
        Scaler { mean, scale }
    }

    /// Applique la mise a l'echelle a une matrice rangee par rangee.
    pub fn transform(&self, x: &[f64]) -> Vec<f64> {
        let p = self.mean.len();
        let mut out = vec![0.0; x.len()];
        for (i, row) in x.chunks(p).enumerate() {
            for j in 0..p {
                out[i * p + j] = (row[j] - self.mean[j]) / self.scale[j];
            }
        }
        out
    }

    /// Applique la mise a l'echelle a une ligne.
    pub fn transform_row(&self, row: &[f64]) -> Vec<f64> {
        let p = self.mean.len();
        let mut out = vec![0.0; p];
        for j in 0..p {
            out[j] = (row[j] - self.mean[j]) / self.scale[j];
        }
        out
    }
}

/// Regression logistique binaire (classes 0 et 1, sans ponderation).
#[derive(Debug, Clone)]
pub struct Logit {
    pub coef: Vec<f64>,
    pub intercept: f64,
    pub n_iter: usize,
    pub n_evals: usize,
    pub stop: Stop,
}

impl Logit {
    /// Ajuste avec `C = 1` : le reglage par defaut de `LogisticRegression`.
    pub fn fit(x: &[f64], n_features: usize, y: &[usize], max_iter: usize) -> Result<Logit, String> {
        Logit::fit_c(x, n_features, y, 1.0, max_iter)
    }

    /// Ajuste avec la force de regularisation `c` (inverse de C) et au plus `max_iter` iterations.
    /// Retourne une erreur si les etiquettes ne sont pas binaires ou si une classe manque.
    pub fn fit_c(
        x: &[f64],
        n_features: usize,
        y: &[usize],
        c: f64,
        max_iter: usize,
    ) -> Result<Logit, String> {
        if n_features == 0 {
            return Err("nombre de variables nul".to_string());
        }
        if x.len() % n_features != 0 {
            return Err("la matrice n'a pas un multiple de n_features valeurs".to_string());
        }
        if x.len() / n_features != y.len() {
            return Err("la matrice et les etiquettes n'ont pas le meme nombre de lignes".to_string());
        }
        if !(c > 0.0) || !c.is_finite() {
            return Err("C doit etre strictement positif".to_string());
        }
        if y.iter().any(|&classe| classe > 1) {
            return Err("les etiquettes doivent valoir 0 ou 1".to_string());
        }
        if !y.contains(&0) || !y.contains(&1) {
            return Err("les deux classes 0 et 1 doivent etre presentes".to_string());
        }
        let n = y.len();
        let l2 = 1.0 / (c * n as f64);
        let x0 = vec![0.0; n_features + 1];
        // tol et ftol de scikit-learn : gtol = 1e-4, ftol = 64 * eps, maxls = 50.
        let res = lbfgs(
            &x0,
            &mut |w| loss_gradient(w, x, y, l2),
            1e-4,
            64.0 * f64::EPSILON,
            max_iter,
            50,
        );
        Ok(Logit {
            coef: res.x[..n_features].to_vec(),
            intercept: res.x[n_features],
            n_iter: res.n_iter,
            n_evals: res.n_evals,
            stop: res.stop,
        })
    }

    /// Score lineaire `w . x + b` d'une ligne.
    pub fn decision(&self, row: &[f64]) -> f64 {
        let mut z = 0.0;
        for j in 0..self.coef.len() {
            z += row[j] * self.coef[j];
        }
        z + self.intercept
    }

    /// Probabilite de la classe 1 : `expit(w . x + b)`, comme `predict_proba[:, 1]`.
    pub fn proba(&self, row: &[f64]) -> f64 {
        expit(self.decision(row))
    }
}

/// Perte et gradient d'un point, dans les branches de `closs_grad_half_binomial`
/// de scikit-learn 1.8.0 (`sklearn/_loss/_loss.pyx.tp`, BSD-3-Clause) : lien logit,
/// cible `yi` dans {0, 1}, prediction brute `z`.
fn point_loss_grad(yi: f64, z: f64) -> (f64, f64) {
    if z <= -37.0 {
        let t = z.exp();
        (t - yi * z, t - yi)
    } else if z <= -2.0 {
        let t = z.exp();
        (t.ln_1p() - yi * z, ((1.0 - yi) * t - yi) / (1.0 + t))
    } else if z <= 18.0 {
        let t = (-z).exp();
        (t.ln_1p() + (1.0 - yi) * z, ((1.0 - yi) - yi * t) / (1.0 + t))
    } else {
        let t = (-z).exp();
        (t + (1.0 - yi) * z, ((1.0 - yi) - yi * t) / (1.0 + t))
    }
}

/// Perte logarithmique moyenne + penalite L2, et son gradient (formules de scikit-learn).
///
/// `w` porte les coefficients `w[0..p]` puis l'ordonnee a l'origine ; `x` est la matrice
/// des observations rangee par rangee (`p` colonnes) ; `y` vaut 0 ou 1 ; `l2` est la force
/// de la penalite (`1 / (C * n)`), appliquee aux coefficients seulement.
///
/// Chaque terme (perte, gradient) suit `closs_grad_half_binomial` ; les sommes sont
/// sequentielles, la ou numpy fait une somme vectorisee (`loss.sum()`) et un produit
/// BLAS (`X.T @ grad`), d'ou un ecart possible d'un ulp sur `f` et `g`.
pub fn loss_gradient(w: &[f64], x: &[f64], y: &[usize], l2: f64) -> (f64, Vec<f64>) {
    let n = y.len();
    let p = w.len() - 1;
    let mut perte = 0.0;
    let mut gp = vec![0.0; n];
    for i in 0..n {
        let mut z = 0.0;
        for j in 0..p {
            z += x[i * p + j] * w[j];
        }
        z += w[p];
        let (li, gi) = point_loss_grad(y[i] as f64, z);
        perte += li;
        gp[i] = gi;
    }
    let mut f = perte / n as f64;
    let mut carres = 0.0;
    for j in 0..p {
        carres += w[j] * w[j];
    }
    f += 0.5 * l2 * carres;

    for v in gp.iter_mut() {
        *v /= n as f64;
    }
    let mut g = vec![0.0; p + 1];
    for j in 0..p {
        let mut acc = 0.0;
        for i in 0..n {
            acc += x[i * p + j] * gp[i];
        }
        g[j] = acc + l2 * w[j];
    }
    let mut acc = 0.0;
    for i in 0..n {
        acc += gp[i];
    }
    g[p] = acc;
    (f, g)
}

/// Etat de la recherche lineaire `dcsrch` (More et Thuente, MINPACK-2).
struct LineSearch {
    stp: f64,
    brackt: bool,
    stage: i32,
    finit: f64,
    ginit: f64,
    gtest: f64,
    stx: f64,
    fx: f64,
    gx: f64,
    sty: f64,
    fy: f64,
    gy: f64,
    stmin: f64,
    stmax: f64,
    width: f64,
    width1: f64,
    stpmax: f64,
    started: bool,
}

const LS_FTOL: f64 = 1e-3;
const LS_GTOL: f64 = 0.9;
const LS_XTOL: f64 = 0.1;
const LS_XTRAPL: f64 = 1.1;
const LS_XTRAPU: f64 = 4.0;

impl LineSearch {
    fn new(stp: f64, stpmax: f64) -> LineSearch {
        LineSearch {
            stp,
            brackt: false,
            stage: 1,
            finit: 0.0,
            ginit: 0.0,
            gtest: 0.0,
            stx: 0.0,
            fx: 0.0,
            gx: 0.0,
            sty: 0.0,
            fy: 0.0,
            gy: 0.0,
            stmin: 0.0,
            stmax: 0.0,
            width: 0.0,
            width1: 0.0,
            stpmax,
            started: false,
        }
    }

    /// Avance d'un appel. Rend `true` s'il faut evaluer (f, g) au pas courant,
    /// `false` quand la recherche est finie (convergence ou avertissement).
    fn advance(&mut self, f: f64, g: f64) -> bool {
        if !self.started {
            self.started = true;
            self.brackt = false;
            self.stage = 1;
            self.finit = f;
            self.ginit = g;
            self.gtest = LS_FTOL * g;
            self.width = self.stpmax;
            self.width1 = self.width / 0.5;
            self.stx = 0.0;
            self.fx = f;
            self.gx = g;
            self.sty = 0.0;
            self.fy = f;
            self.gy = g;
            self.stmin = 0.0;
            self.stmax = self.stp + LS_XTRAPU * self.stp;
            return true;
        }
        let stp = self.stp;
        let ftest = self.finit + stp * self.gtest;
        if self.stage == 1 && f <= ftest && g >= 0.0 {
            self.stage = 2;
        }
        let mut warn = false;
        if self.brackt && (stp <= self.stmin || stp >= self.stmax) {
            warn = true;
        }
        if self.brackt && (self.stmax - self.stmin) <= LS_XTOL * self.stmax {
            warn = true;
        }
        if stp == self.stpmax && f <= ftest && g <= self.gtest {
            warn = true;
        }
        if stp == 0.0 && (f > ftest || g >= self.gtest) {
            warn = true;
        }
        let converge = f <= ftest && g.abs() <= LS_GTOL * (-self.ginit);
        if warn || converge {
            return false;
        }
        if self.stage == 1 && f <= self.fx && f > ftest {
            let fm = f - stp * self.gtest;
            let mut fxm = self.fx - self.stx * self.gtest;
            let mut fym = self.fy - self.sty * self.gtest;
            let gm = g - self.gtest;
            let mut gxm = self.gx - self.gtest;
            let mut gym = self.gy - self.gtest;
            self.stp = dcstep(
                &mut self.stx,
                &mut fxm,
                &mut gxm,
                &mut self.sty,
                &mut fym,
                &mut gym,
                stp,
                fm,
                gm,
                &mut self.brackt,
                self.stmin,
                self.stmax,
            );
            self.fx = fxm + self.stx * self.gtest;
            self.fy = fym + self.sty * self.gtest;
            self.gx = gxm + self.gtest;
            self.gy = gym + self.gtest;
        } else {
            self.stp = dcstep(
                &mut self.stx,
                &mut self.fx,
                &mut self.gx,
                &mut self.sty,
                &mut self.fy,
                &mut self.gy,
                stp,
                f,
                g,
                &mut self.brackt,
                self.stmin,
                self.stmax,
            );
        }
        if self.brackt {
            if (self.sty - self.stx).abs() >= 0.66 * self.width1 {
                self.stp = self.stx + 0.5 * (self.sty - self.stx);
            }
            self.width1 = self.width;
            self.width = (self.sty - self.stx).abs();
        }
        if self.brackt {
            self.stmin = self.stx.min(self.sty);
            self.stmax = self.stx.max(self.sty);
        } else {
            self.stmin = self.stp + LS_XTRAPL * (self.stp - self.stx);
            self.stmax = self.stp + LS_XTRAPU * (self.stp - self.stx);
        }
        self.stp = self.stp.max(self.stmin);
        self.stp = self.stp.min(self.stpmax);
        if (self.brackt && (self.stp <= self.stmin || self.stp >= self.stmax))
            || (self.brackt && (self.stmax - self.stmin <= LS_XTOL * self.stmax))
        {
            self.stp = self.stx;
        }
        true
    }
}

/// Pas d'essai de `dcstep` (More et Thuente) : met a jour l'intervalle et rend `stp`.
#[allow(clippy::too_many_arguments)]
fn dcstep(
    stx: &mut f64,
    fx: &mut f64,
    dx: &mut f64,
    sty: &mut f64,
    fy: &mut f64,
    dy: &mut f64,
    stp: f64,
    fp: f64,
    dp: f64,
    brackt: &mut bool,
    stpmin: f64,
    stpmax: f64,
) -> f64 {
    let sgnd = dp * (*dx / dx.abs());
    let mut stpf;
    let theta;
    let s;
    let mut gamma;
    let p;
    let q;
    let r;
    let stpc;
    let stpq;
    if fp > *fx {
        // Cas 1 : valeur plus haute, le minimum est encadre.
        theta = 3.0 * (*fx - fp) / (stp - *stx) + *dx + dp;
        s = theta.abs().max(dx.abs().max(dp.abs()));
        gamma = s * ((theta / s) * (theta / s) - (*dx / s) * (dp / s)).sqrt();
        if stp < *stx {
            gamma = -gamma;
        }
        p = (gamma - *dx) + theta;
        q = ((gamma - *dx) + gamma) + dp;
        r = p / q;
        stpc = *stx + r * (stp - *stx);
        stpq = *stx + ((*dx / ((*fx - fp) / (stp - *stx) + *dx)) / 2.0) * (stp - *stx);
        if (stpc - *stx).abs() < (stpq - *stx).abs() {
            stpf = stpc;
        } else {
            stpf = stpc + (stpq - stpc) / 2.0;
        }
        *brackt = true;
    } else if sgnd < 0.0 {
        // Cas 2 : valeur plus basse, derivees de signes opposes : minimum encadre.
        theta = 3.0 * (*fx - fp) / (stp - *stx) + *dx + dp;
        s = theta.abs().max(dx.abs().max(dp.abs()));
        gamma = s * ((theta / s) * (theta / s) - (*dx / s) * (dp / s)).sqrt();
        if stp > *stx {
            gamma = -gamma;
        }
        p = (gamma - dp) + theta;
        q = ((gamma - dp) + gamma) + *dx;
        r = p / q;
        stpc = stp + r * (*stx - stp);
        stpq = stp + (dp / (dp - *dx)) * (*stx - stp);
        if (stpc - stp).abs() > (stpq - stp).abs() {
            stpf = stpc;
        } else {
            stpf = stpq;
        }
        *brackt = true;
    } else if dp.abs() < dx.abs() {
        // Cas 3 : valeur plus basse, derivees de meme signe, derivee qui diminue.
        theta = 3.0 * (*fx - fp) / (stp - *stx) + *dx + dp;
        s = theta.abs().max(dx.abs().max(dp.abs()));
        gamma = s * (0.0f64.max((theta / s) * (theta / s) - (*dx / s) * (dp / s))).sqrt();
        if stp > *stx {
            gamma = -gamma;
        }
        p = (gamma - dp) + theta;
        q = (gamma + (*dx - dp)) + gamma;
        r = p / q;
        if r < 0.0 && gamma != 0.0 {
            stpc = stp + r * (*stx - stp);
        } else if stp > *stx {
            stpc = stpmax;
        } else {
            stpc = stpmin;
        }
        stpq = stp + (dp / (dp - *dx)) * (*stx - stp);
        if *brackt {
            if (stpc - stp).abs() < (stpq - stp).abs() {
                stpf = stpc;
            } else {
                stpf = stpq;
            }
            if stp > *stx {
                stpf = (stp + 0.66 * (*sty - stp)).min(stpf);
            } else {
                stpf = (stp + 0.66 * (*sty - stp)).max(stpf);
            }
        } else {
            if (stpc - stp).abs() > (stpq - stp).abs() {
                stpf = stpc;
            } else {
                stpf = stpq;
            }
            stpf = stpmax.min(stpf);
            stpf = stpmin.max(stpf);
        }
    } else {
        // Cas 4 : derivee de meme signe qui ne diminue pas.
        if *brackt {
            theta = 3.0 * (fp - *fy) / (*sty - stp) + *dy + dp;
            s = theta.abs().max(dy.abs().max(dp.abs()));
            gamma = s * ((theta / s) * (theta / s) - (*dy / s) * (dp / s)).sqrt();
            if stp > *sty {
                gamma = -gamma;
            }
            p = (gamma - dp) + theta;
            q = ((gamma - dp) + gamma) + *dy;
            r = p / q;
            stpc = stp + r * (*sty - stp);
            stpf = stpc;
        } else if stp > *stx {
            stpf = stpmax;
        } else {
            stpf = stpmin;
        }
    }
    if fp > *fx {
        *sty = stp;
        *fy = fp;
        *dy = dp;
    } else {
        if sgnd < 0.0 {
            *sty = *stx;
            *fy = *fx;
            *dy = *dx;
        }
        *stx = stp;
        *fx = fp;
        *dx = dp;
    }
    stpf
}

/// L-BFGS-B sans bornes, avec les tests d'arret et la recherche lineaire de scipy.
///
/// `objective` rend (f, gradient). `pgtol` : seuil sur `max |g_i|` ; `ftol` : seuil
/// relatif de baisse de f (compare a `ftol * max(|f_old|, |f|, 1)`) ; `max_iter` :
/// plafond d'iterations ; `max_ls` : plafond d'evaluations par recherche lineaire.
pub fn lbfgs(
    x0: &[f64],
    objective: &mut dyn FnMut(&[f64]) -> (f64, Vec<f64>),
    pgtol: f64,
    ftol: f64,
    max_iter: usize,
    max_ls: usize,
) -> Minimum {
    let n = x0.len();
    // scipy : epsmach = np.finfo(float).eps ; factr = ftol / eps ; tol = factr * epsmach.
    let epsmach = f64::EPSILON;
    let tol = (ftol / f64::EPSILON) * epsmach;

    let mut x = x0.to_vec();
    let mut n_evals = 0usize;
    let mut n_iter = 0usize;
    let (mut f, mut g) = objective(&x);
    n_evals += 1;
    let mut stop = None;
    if sup_norm(&g) <= pgtol {
        stop = Some(Stop::Gradient);
    }

    // Memoire : couples (s, y, s.y), du plus ancien au plus recent.
    let mut s_mem: Vec<Vec<f64>> = Vec::new();
    let mut y_mem: Vec<Vec<f64>> = Vec::new();
    let mut sy_mem: Vec<f64> = Vec::new();
    let mut theta = 1.0f64;

    while stop.is_none() {
        // Direction : Cauchy (premier pas : -g) ou sous-espace (recursion a deux boucles).
        let z = {
            let mut z = vec![0.0; n];
            if s_mem.is_empty() {
                for i in 0..n {
                    z[i] = x[i] - g[i];
                }
            } else {
                let d = two_loop(&g, &s_mem, &y_mem, &sy_mem, theta);
                for i in 0..n {
                    z[i] = x[i] + d[i];
                }
            }
            z
        };
        let mut d = vec![0.0; n];
        for i in 0..n {
            d[i] = z[i] - x[i];
        }
        let dnorm = dot(&d, &d).sqrt();
        let stpmx = 1.0e+10;
        let stp0 = if n_iter == 0 {
            (1.0 / dnorm).min(stpmx)
        } else {
            1.0
        };
        let t = x.clone();
        let r = g.clone();
        let fold = f;
        let mut gdold = -1.0;
        let mut ls = LineSearch::new(stp0, stpmx);
        // Reprise de lnsrlb : ifun compte les evaluations demandees par la recherche.
        let mut ifun = 0usize;
        let mut first = true;
        let mut line_failed = false;
        loop {
            let gd = dot(&g, &d);
            if first {
                gdold = gd;
                if gd >= 0.0 {
                    // Derivee directionnelle >= 0 : recherche impossible (info = -4).
                    line_failed = true;
                    break;
                }
                first = false;
            }
            if ls.advance(f, gd) {
                ifun += 1;
                let iback = ifun - 1;
                if iback >= max_ls {
                    line_failed = true;
                    break;
                }
                let stp = ls.stp;
                if stp == 1.0 {
                    x = z.clone();
                } else {
                    for i in 0..n {
                        x[i] = stp * d[i] + t[i];
                    }
                }
                let (fn_, gn) = objective(&x);
                n_evals += 1;
                f = fn_;
                g = gn;
            } else {
                // NEW_X : pas accepte (convergence ou avertissement de dcsrch).
                break;
            }
        }
        let stp = ls.stp;
        if line_failed {
            // Restaure l'itere precedent.
            x = t;
            f = fold;
            g = r;
            if s_mem.is_empty() {
                n_iter += 1;
                stop = Some(Stop::LineSearch);
                break;
            }
            // Memoire effacee, redemarrage dans la meme iteration (task = RESTART).
            s_mem.clear();
            y_mem.clear();
            sy_mem.clear();
            theta = 1.0;
            continue;
        }
        n_iter += 1;
        if n_iter >= max_iter {
            stop = Some(Stop::MaxIter);
            break;
        }
        let sbgnrm = sup_norm(&g);
        if sbgnrm <= pgtol {
            stop = Some(Stop::Gradient);
            break;
        }
        let ddum = fold.abs().max(f.abs()).max(1.0);
        if fold - f <= tol * ddum {
            stop = Some(Stop::RelReduction);
            break;
        }
        // Mise a jour de la memoire.
        let mut yv = vec![0.0; n];
        for i in 0..n {
            yv[i] = g[i] - r[i];
        }
        let rr = dot(&yv, &yv);
        let gd = dot(&g, &d);
        let (dr, sv, ddum) = if stp == 1.0 {
            (gd - gdold, d.clone(), -gdold)
        } else {
            (
                (gd - gdold) * stp,
                d.iter().map(|v| v * stp).collect::<Vec<f64>>(),
                -gdold * stp,
            )
        };
        if dr <= epsmach * ddum {
            // Suffixant : pas de mise a jour.
        } else {
            theta = rr / dr;
            s_mem.push(sv);
            y_mem.push(yv);
            sy_mem.push(dr);
            if s_mem.len() > MEMORY {
                s_mem.remove(0);
                y_mem.remove(0);
                sy_mem.remove(0);
            }
        }
    }

    Minimum {
        x,
        f,
        g,
        n_iter,
        n_evals,
        stop: stop.unwrap_or(Stop::MaxIter),
    }
}

/// Recursion a deux boucles de L-BFGS : rend la direction `-H g` avec `H0 = (1/theta) I`.
fn two_loop(
    g: &[f64],
    s_mem: &[Vec<f64>],
    y_mem: &[Vec<f64>],
    sy_mem: &[f64],
    theta: f64,
) -> Vec<f64> {
    let n = g.len();
    let k = s_mem.len();
    let mut q = g.to_vec();
    let mut alpha = vec![0.0; k];
    for j in (0..k).rev() {
        let a = dot(&s_mem[j], &q) / sy_mem[j];
        alpha[j] = a;
        for i in 0..n {
            q[i] -= a * y_mem[j][i];
        }
    }
    for i in 0..n {
        q[i] /= theta;
    }
    for j in 0..k {
        let b = dot(&y_mem[j], &q) / sy_mem[j];
        let c = alpha[j] - b;
        for i in 0..n {
            q[i] += c * s_mem[j][i];
        }
    }
    for i in 0..n {
        q[i] = -q[i];
    }
    q
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn expit_bornes_et_symetrie() {
        assert_eq!(expit(0.0), 0.5);
        assert_eq!(expit(1000.0), 1.0);
        assert_eq!(expit(-1000.0), 0.0);
        assert!((expit(1.5) + expit(-1.5) - 1.0).abs() < 1e-15);
    }

    #[test]
    fn scaler_moyenne_et_ecart_populationnels() {
        // Deux lignes, deux colonnes : colonne 0 = (1, 3) ; colonne 1 constante = 5.
        let x = [1.0, 5.0, 3.0, 5.0];
        let s = Scaler::fit(&x, 2);
        assert_eq!(s.mean, vec![2.0, 5.0]);
        assert_eq!(s.scale, vec![1.0, 1.0]);
        assert_eq!(s.transform(&x), vec![-1.0, 0.0, 1.0, 0.0]);
    }

    #[test]
    fn logit_apprend_un_separateur_lineaire() {
        let x = [-2.0, -1.0, 0.5, 1.0, 2.0];
        let y = [0usize, 0, 1, 1, 1];
        let modele = Logit::fit(&x, 1, &y, 100).expect("ajustement");
        assert!(modele.coef[0] > 0.0);
        assert!(modele.proba(&[-2.0]) < 0.5);
        assert!(modele.proba(&[2.0]) > 0.5);
        assert_eq!(modele.stop, Stop::Gradient);
    }

    #[test]
    fn logit_refuse_entrees_incoherentes() {
        let x = [1.0, 2.0, 3.0];
        let y = [0usize, 1];
        assert!(Logit::fit(&x, 2, &y, 10).is_err());
        assert!(Logit::fit(&x, 0, &y, 10).is_err());
        assert!(Logit::fit_c(&x, 3, &y, 0.0, 10).is_err());
    }

    #[test]
    fn logit_refuse_classes_non_binaires_ou_absentes() {
        assert!(Logit::fit(&[], 1, &[], 100).is_err());
        assert!(Logit::fit(&[0.0, 1.0], 1, &[0, 0], 100).is_err());
        assert!(Logit::fit(&[0.0, 1.0], 1, &[1, 1], 100).is_err());
        assert!(Logit::fit(&[0.0, 1.0], 1, &[0, 2], 100).is_err());
        assert!(Logit::fit_c(&[0.0, 1.0], 1, &[1, 2], 1.0, 100).is_err());
        assert!(Logit::fit(&[0.0, 1.0], 1, &[0, 1], 100).is_ok());
    }

    #[test]
    fn perte_logistique_vaut_log2_a_poids_nul() {
        // Poids nuls : p = 0.5 pour chaque exemple, perte moyenne = log(2).
        let x = [0.0, 0.0];
        let y = [0usize, 1];
        let (f, g) = loss_gradient(&[0.0, 0.0], &x, &y, 0.0);
        assert!((f - 2.0_f64.ln()).abs() < 1e-15);
        // Gradient moyen : moyenne de (p - y) par colonne ; ici les deux etiquettes se compensent.
        assert!(g.iter().all(|v| v.abs() < 1e-15));
    }
}
