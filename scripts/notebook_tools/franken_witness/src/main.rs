//! Temoin d'execution de la famille `fnp-*` (FrankenNumPy), mesure contre les
//! alternatives deja retenues par le cluster (`nalgebra`, `ndarray`).
//!
//! Le cote Python (NumPy, la bibliotheque source) est produit par
//! `reference_numpy.py` ; `run_witness.py` compare les trois sources sur les
//! memes entrees (`entrees.txt`), avec des tolerances declarees.
//!
//! Format d'une mesure, une ligne par source :
//!
//! ```text
//! CAS <cas> <metrique> <source> OK <valeurs...>
//! CAS <cas> <metrique> <source> ERR:<code>
//! ```
//!
//! `ERR:<code>` porte le code stable du crate Franken (`reason_code()`) ou un
//! code local (`non_inversible`, `non_positive_definite`, `panic`).
//!
//! Deux lectures du temoin, et pourquoi :
//!
//! - sans la feature `linalg`, le crate numerique `fnp-linalg` est absent : il
//!   exige une toolchain nightly (`#![feature(portable_simd)]`) et ne compile
//!   pas en stable. Le temoin mesure alors la seule partie qui compile en
//!   stable (`fnp-ndarray`), et le declare ;
//! - avec la feature `linalg`, la toolchain nightly est requise et les
//!   metriques numeriques sont mesurees.

use std::panic::{catch_unwind, AssertUnwindSafe};

use fnp_ndarray as fnd;
#[cfg(feature = "linalg")]
use nalgebra::DMatrix;
use ndarray::ShapeBuilder as _;

/// Resultat d'une mesure : les valeurs, ou un code d'echec.
type Valeurs = Result<Vec<f64>, String>;

/// Sans la feature `linalg`, seules les dimensions du cas sont lues (partie disposition).
#[derive(Debug, Clone)]
#[cfg_attr(not(feature = "linalg"), allow(dead_code))]
struct Cas {
    id: String,
    lignes: usize,
    colonnes: usize,
    matrice: Vec<f64>,
    vecteur: Vec<f64>,
}

/// Lit le fichier d'entrees : une source unique pour le temoin Rust et la
/// reference NumPy.
fn analyser(texte: &str) -> Vec<Cas> {
    let mut cas: Vec<Cas> = Vec::new();
    let mut id = String::new();
    let mut lignes = 0usize;
    let mut colonnes = 0usize;
    let mut matrice: Vec<f64> = Vec::new();
    let mut vecteur: Vec<f64> = Vec::new();
    let mut section = 0u8;
    for ligne in texte.lines() {
        let ligne = ligne.trim();
        if ligne.is_empty() || ligne.starts_with('#') {
            continue;
        }
        let mut mots = ligne.split_whitespace();
        let mot = mots.next().unwrap_or("");
        match mot {
            "CAS" => {
                id = mots.next().unwrap_or("").to_string();
                matrice.clear();
                vecteur.clear();
                section = 0;
            }
            "M" => {
                lignes = mots.next().and_then(|v| v.parse().ok()).unwrap_or(0);
                colonnes = mots.next().and_then(|v| v.parse().ok()).unwrap_or(0);
                section = 1;
            }
            "V" => section = 2,
            "END" => {
                cas.push(Cas {
                    id: id.clone(),
                    lignes,
                    colonnes,
                    matrice: std::mem::take(&mut matrice),
                    vecteur: std::mem::take(&mut vecteur),
                });
                section = 0;
            }
            _ => {
                let valeurs: Vec<f64> = ligne
                    .split_whitespace()
                    .filter_map(|v| v.parse::<f64>().ok())
                    .collect();
                match section {
                    1 => matrice.extend(valeurs),
                    2 => vecteur.extend(valeurs),
                    _ => {}
                }
            }
        }
    }
    cas
}

/// Emet une mesure au format lu par le comparateur.
fn emettre(cas: &str, metrique: &str, source: &str, resultat: Valeurs) {
    match resultat {
        Ok(valeurs) => {
            let texte: Vec<String> = valeurs.iter().map(|v| format!("{v:.17e}")).collect();
            println!("CAS {cas} {metrique} {source} OK {}", texte.join(" "));
        }
        Err(code) => println!("CAS {cas} {metrique} {source} ERR:{code}"),
    }
}

/// Execute un calcul `nalgebra` en capturant un eventuel panic : une
/// dimension incompatible doit se lire comme un echec mesure, pas comme un
/// arret du temoin.
fn attraper<F: FnOnce() -> Valeurs>(calcul: F) -> Valeurs {
    match catch_unwind(AssertUnwindSafe(calcul)) {
        Ok(resultat) => resultat,
        Err(_) => Err("panic".to_string()),
    }
}

/// Matrice `nalgebra` du cas courant.
#[cfg(feature = "linalg")]
fn matrice(cas: &Cas) -> DMatrix<f64> {
    DMatrix::from_row_slice(cas.lignes, cas.colonnes, &cas.matrice)
}

/// Le cas de disposition : formes, strides et diffusion. Ces metriques ne
/// dependent que de `fnp-ndarray`, qui compile en stable.
fn traiter_layout(cas: &Cas) {
    let id = cas.id.as_str();
    emettre(
        id,
        "broadcast_shape_ok",
        "fnp",
        fnd::broadcast_shapes(&[&[3, 1], &[1, 4]])
            .map(|forme| forme.iter().map(|d| *d as f64).collect())
            .map_err(|e| format!("{e:?}")),
    );
    emettre(
        id,
        "broadcast_shape_ok",
        "ndarray",
        attraper(|| {
            let source = ndarray::Array2::<f64>::zeros((3, 1));
            match source.broadcast((3, 4)) {
                Some(vue) => Ok(vue.shape().iter().map(|d| *d as f64).collect()),
                None => Err("diffusion_refusee".to_string()),
            }
        }),
    );
    emettre(
        id,
        "broadcast_shape_ko",
        "fnp",
        fnd::broadcast_shape(&[3], &[4])
            .map(|forme| forme.iter().map(|d| *d as f64).collect())
            .map_err(|e| format!("{e:?}")),
    );
    emettre(
        id,
        "broadcast_shape_ko",
        "ndarray",
        attraper(|| {
            let source = ndarray::Array1::<f64>::zeros(3);
            match source.broadcast((4,)) {
                Some(vue) => Ok(vue.shape().iter().map(|d| *d as f64).collect()),
                None => Err("diffusion_refusee".to_string()),
            }
        }),
    );
    emettre(
        id,
        "strides_c",
        "fnp",
        fnd::contiguous_strides(&[3, 4], 8, fnd::MemoryOrder::C)
            .map(|strides| strides.iter().map(|s| *s as f64).collect())
            .map_err(|e| format!("{e:?}")),
    );
    emettre(
        id,
        "strides_c",
        "ndarray",
        attraper(|| {
            let tableau = ndarray::Array2::<f64>::zeros((3, 4));
            Ok(tableau.strides().iter().map(|s| (*s as f64) * 8.0).collect())
        }),
    );
    emettre(
        id,
        "strides_f",
        "fnp",
        fnd::contiguous_strides(&[3, 4], 8, fnd::MemoryOrder::F)
            .map(|strides| strides.iter().map(|s| *s as f64).collect())
            .map_err(|e| format!("{e:?}")),
    );
    emettre(
        id,
        "strides_f",
        "ndarray",
        attraper(|| {
            // `ndarray` tient aussi l'ordre Fortran : le tableau est alloue
            // en colonne-major (`.f()`), ses strides se lisent comme ceux
            // de l'ordre C.
            let tableau = ndarray::Array2::<f64>::zeros((3, 4).f());
            Ok(tableau.strides().iter().map(|s| (*s as f64) * 8.0).collect())
        }),
    );
    emettre(
        id,
        "broadcast_strides",
        "fnp",
        fnd::broadcast_strides(&[3, 1], &[8, 8], &[3, 4])
            .map(|strides| strides.iter().map(|s| *s as f64).collect())
            .map_err(|e| format!("{e:?}")),
    );
    emettre(
        id,
        "broadcast_strides",
        "ndarray",
        attraper(|| {
            let source = ndarray::Array2::<f64>::zeros((3, 1));
            match source.broadcast((3, 4)) {
                Some(vue) => Ok(vue.strides().iter().map(|s| (*s as f64) * 8.0).collect()),
                None => Err("diffusion_refusee".to_string()),
            }
        }),
    );
}

/// Les metriques numeriques : resolution, valeurs propres, Cholesky, moindres
/// carres, valeurs singulieres -- et leurs cas negatives.
#[cfg(feature = "linalg")]
fn traiter_numerique(cas: &Cas) {
    use fnp_linalg as fl;
    use nalgebra::{Cholesky, DVector, LU, SVD, SymmetricEigen};

    let id = cas.id.as_str();
    match id {
        // Systeme lineaire non symetrique : resolution LU.
        "solve4" => {
            emettre(
                id,
                "solve",
                "fnp",
                fl::solve_nxn(&cas.matrice, &cas.vecteur, cas.lignes)
                    .map_err(|e| e.reason_code().to_string()),
            );
            emettre(
                id,
                "solve",
                "nalgebra",
                attraper(|| {
                    match LU::new(matrice(cas)).solve(&DVector::from_vec(cas.vecteur.clone())) {
                        Some(x) => Ok(x.iter().copied().collect()),
                        None => Err("non_inversible".to_string()),
                    }
                }),
            );
            emettre(
                id,
                "det",
                "fnp",
                fl::det_nxn(&cas.matrice, cas.lignes)
                    .map(|v| vec![v])
                    .map_err(|e| e.reason_code().to_string()),
            );
            emettre(
                id,
                "det",
                "nalgebra",
                attraper(|| Ok(vec![matrice(cas).determinant()])),
            );
        }

        // Matrice symetrique definie positive : valeurs propres, Cholesky, norme.
        "sym4" => {
            emettre(
                id,
                "eigvalsh",
                "fnp",
                fl::eigvalsh_nxn(&cas.matrice, cas.lignes)
                    .map_err(|e| e.reason_code().to_string()),
            );
            emettre(
                id,
                "eigvalsh",
                "nalgebra",
                attraper(|| {
                    let valeurs = SymmetricEigen::new(matrice(cas)).eigenvalues;
                    Ok(valeurs.iter().copied().collect())
                }),
            );
            emettre(
                id,
                "cholesky",
                "fnp",
                fl::cholesky_nxn(&cas.matrice, cas.lignes)
                    .map_err(|e| e.reason_code().to_string()),
            );
            emettre(
                id,
                "cholesky",
                "nalgebra",
                attraper(|| match Cholesky::new(matrice(cas)) {
                    Some(facteur) => Ok(facteur.l().iter().copied().collect()),
                    None => Err("non_positive_definite".to_string()),
                }),
            );
            emettre(
                id,
                "norme_fro",
                "fnp",
                fl::matrix_norm_nxn(&cas.matrice, cas.lignes, cas.colonnes, "fro")
                    .map(|v| vec![v])
                    .map_err(|e| e.reason_code().to_string()),
            );
            emettre(
                id,
                "norme_fro",
                "nalgebra",
                attraper(|| Ok(vec![matrice(cas).norm()])),
            );
        }

        // Systeme surdimensionne : moindres carres par QR.
        "rect53" => {
            emettre(
                id,
                "lstsq",
                "fnp",
                fl::qr_mxn_reduced(&cas.matrice, cas.lignes, cas.colonnes)
                    .and_then(|(q, r)| {
                        let k = cas.colonnes.min(cas.lignes);
                        let mut qtb = vec![0.0f64; k];
                        for j in 0..k {
                            let mut somme = 0.0;
                            for i in 0..cas.lignes {
                                somme += q[i * k + j] * cas.vecteur[i];
                            }
                            qtb[j] = somme;
                        }
                        fl::solve_triangular(&r, &qtb, k, false, false)
                    })
                    .map_err(|e| e.reason_code().to_string()),
            );
            emettre(
                id,
                "lstsq",
                "nalgebra",
                attraper(|| {
                    // `QR::solve` de `nalgebra` panique sur un systeme non
                    // carre (mesure : lu.rs/qr.rs, assertion de dimension). La
                    // solution des moindres carres passe ici par la SVD.
                    let svd = SVD::new(matrice(cas), true, true);
                    match svd.solve(&DVector::from_vec(cas.vecteur.clone()), f64::EPSILON) {
                        Ok(x) => Ok(x.iter().copied().collect()),
                        Err(_) => Err("non_resolu".to_string()),
                    }
                }),
            );
        }

        // Valeurs singulieres d'une matrice rectangulaire.
        "svd43" => {
            emettre(
                id,
                "valeurs_singulieres",
                "fnp",
                fl::svd_mxn(&cas.matrice, cas.lignes, cas.colonnes)
                    .map_err(|e| e.reason_code().to_string()),
            );
            emettre(
                id,
                "valeurs_singulieres",
                "nalgebra",
                attraper(|| {
                    // `compute_v = true` : nalgebra ne publie le champ
                    // `singular_values` que lorsque V est calcule.
                    let valeurs = SVD::new(matrice(cas), false, true).singular_values;
                    Ok(valeurs.iter().copied().collect())
                }),
            );
        }

        // Cas negatif : systeme singulier.
        "sing2" => {
            emettre(
                id,
                "solve",
                "fnp",
                fl::solve_nxn(&cas.matrice, &cas.vecteur, cas.lignes)
                    .map_err(|e| e.reason_code().to_string()),
            );
            emettre(
                id,
                "solve",
                "nalgebra",
                attraper(|| {
                    match LU::new(matrice(cas)).solve(&DVector::from_vec(cas.vecteur.clone())) {
                        Some(x) => Ok(x.iter().copied().collect()),
                        None => Err("non_inversible".to_string()),
                    }
                }),
            );
        }

        // Cas negatif : matrice symetrique non definie positive.
        "nonspd2" => {
            emettre(
                id,
                "cholesky",
                "fnp",
                fl::cholesky_nxn(&cas.matrice, cas.lignes)
                    .map_err(|e| e.reason_code().to_string()),
            );
            emettre(
                id,
                "cholesky",
                "nalgebra",
                attraper(|| match Cholesky::new(matrice(cas)) {
                    Some(facteur) => Ok(facteur.l().iter().copied().collect()),
                    None => Err("non_positive_definite".to_string()),
                }),
            );
        }

        // Cas negatif : contrat de forme (second membre de mauvaise longueur).
        "badsolve" => {
            emettre(
                id,
                "solve",
                "fnp",
                fl::solve_nxn(&cas.matrice, &cas.vecteur, cas.lignes)
                    .map_err(|e| e.reason_code().to_string()),
            );
            emettre(
                id,
                "solve",
                "nalgebra",
                attraper(|| {
                    match LU::new(matrice(cas)).solve(&DVector::from_vec(cas.vecteur.clone())) {
                        Some(x) => Ok(x.iter().copied().collect()),
                        None => Err("non_inversible".to_string()),
                    }
                }),
            );
        }

        // Cas limite declare : matrice non symetrique lue par une routine
        // symetrique.
        "nonsym3" => {
            emettre(
                id,
                "eigvalsh",
                "fnp",
                fl::eigvalsh_nxn(&cas.matrice, cas.lignes)
                    .map_err(|e| e.reason_code().to_string()),
            );
            emettre(
                id,
                "eigvalsh",
                "nalgebra",
                attraper(|| {
                    let valeurs = SymmetricEigen::new(matrice(cas)).eigenvalues;
                    Ok(valeurs.iter().copied().collect())
                }),
            );
        }

        autre => {
            println!("CAS {autre} numerique fnp ERR:cas_inconnu");
        }
    }
}

fn traiter(cas: &Cas) {
    if cas.id == "layout" {
        traiter_layout(cas);
        return;
    }
    #[cfg(feature = "linalg")]
    traiter_numerique(cas);
    #[cfg(not(feature = "linalg"))]
    {
        // Le crate numerique exige nightly : en stable, il n'est pas mesure.
        println!("CAS {} numerique fnp ERR:crate_numerique_absente", cas.id);
        println!("CAS {} numerique nalgebra ERR:crate_numerique_absente", cas.id);
    }
}

fn main() {
    let chemin = std::env::args()
        .nth(1)
        .unwrap_or_else(|| "entrees.txt".to_string());
    let texte = std::fs::read_to_string(&chemin).unwrap_or_else(|e| {
        eprintln!("lecture des entrees impossible : {e}");
        std::process::exit(2);
    });
    for cas in analyser(&texte) {
        traiter(&cas);
    }
}
