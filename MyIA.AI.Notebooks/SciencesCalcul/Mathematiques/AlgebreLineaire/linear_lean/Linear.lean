/-
  Linear — racine du lake `linear_lean` (Fille 3.1, Epic Origami #24838)
  ============================================

  Série des marches d'Axler (*Linear Algebra Done Right*, 4e éd., CC BY-NC
  4.0, copie archivée — chemin dans `Linear/EspacesVectoriels.lean`) :
  - `Linear.EspacesVectoriels` — chapitre 1 (1.A-1.C) : scalaires, vecteur
    nul, sommes et sommes directes ;
  - `Linear.DimensionFinie` — chapitre 2 (2.A-2.C) : familles libres,
    bases, dimension finie, formule de Grassmann ;
  - `Linear.ApplicationsLineaires` — chapitre 3, sections 3.A, 3.B et 3.D :
    applications linéaires, noyau, image, théorème fondamental (3.21),
    inversibilité et isomorphismes ;
  - `Linear.Matrices` — chapitre 3, section 3.C : matrices, matrice d'une
    application linéaire, produit matriciel, rang et transposée ;
  - `Linear.ProduitsQuotients` — chapitre 3, section 3.E : produits et
    quotients d'espaces vectoriels, application induite (3.106-3.107) ;
  - `Linear.Dualite` — chapitre 3, section 3.F : espace dual, base duale,
    application duale, annihilateur, matrice de l'application duale ;
  - `Linear.Dualite_en` — jumeau anglais de `Linear.Dualite` (convention
    i18n #4980) ;
  - `Linear.Polynomes` — chapitre 4 : facteur linéaire et zéro (4.6),
    factorisations sur `ℂ` et sur `ℝ` (4.12–4.17) ;
  - `Linear.Eigenvalues` — chapitre 5 : opérateurs et sous-espaces
    invariants (5.1–5.2), valeurs et vecteurs propres (5.5–5.8),
    indépendance des vecteurs propres (5.11), borne du nombre de valeurs
    propres (5.12), existence sur `ℂ` (5.19), polynômes appliqués à un
    opérateur (5.14–5.18), polynôme minimal (5.22, 5.27) ;
  - `Linear.ProduitScalaire` — chapitre 6 : produit scalaire (6.2),
    norme (6.7, 6.9), orthogonalité (6.10–6.13), Cauchy–Schwarz (6.14),
    inégalité triangulaire (6.17), égalité du parallélogramme (6.21) et
    familles orthonormées (6.22) ;
  - `Linear.OperateursProduitScalaire` — chapitre 7 : adjoints (7.1, 7.5,
    7.6, 7.9), opérateurs auto-adjoints (7.10, 7.12, 7.14, 7.16), opérateurs
    normaux (7.18–7.22), parties réelle et imaginaire (7.23), expressions
    quadratiques (7.26), polynôme minimal (7.27), théorème spectral (7.29)
    et son exemple (7.30), théorème spectral complexe, direction (c) ⇒ (a)
    (7.31), base orthonormée de vecteurs propres sur `ℂ²` (7.33),
    opérateurs positifs (7.34 ; 7.38, sens (a) ⇒ (b) et (f) ⇒ (a) ; 7.43),
    isométries et opérateurs unitaires (7.44, 7.49, 7.51, 7.53), valeurs
    singulières (7.64 (b), 7.65, 7.68 (a), 7.69 sens direct, exercice 7E.2).

  Chaque module porte l'ordre d'Axler et délègue les résultats à Mathlib.
  Les jumeaux `_en` (convention #4980) suivent au fur et à mesure : le
  premier, `Linear.Dualite_en`, est déjà porté par cette tranche.
-/
import Linear.EspacesVectoriels
import Linear.DimensionFinie
import Linear.ApplicationsLineaires
import Linear.Matrices
import Linear.ProduitsQuotients
import Linear.Dualite
import Linear.Dualite_en
import Linear.Polynomes
import Linear.Eigenvalues
import Linear.ProduitScalaire
import Linear.OperateursProduitScalaire
