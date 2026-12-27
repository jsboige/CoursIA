/-
  Linear.Polynomes — marche 4 (chapitre 4 d'Axler)
  ==================================================

  Source : Sheldon Axler, *Linear Algebra Done Right*, 4e éd., Springer 2024,
  licence CC BY-NC 4.0, version du 30 octobre 2026. Copie archivée au gisement
  partagé ; voir le README du lake pour le chemin et la provenance.

  Cette marche suit l'ordre du chapitre 4 : zéros et facteurs linéaires avant
  la division des polynômes et les factorisations sur R et C. Mathlib porte la
  représentation native `Polynomial K` et ses opérations ; ce module énonce une
  conséquence générale de l'évaluation, puis la vérifie sur un exemple exact.
  Aucun code n'est repris des compagnons externes.
-/
import Mathlib

namespace Linear

noncomputable section

open Polynomial

variable {K : Type*} [Field K]

/-! ### 4.6 — Un facteur linéaire fournit un zéro

Le sens « facteur ⇒ zéro » de la caractérisation d'Axler 4.6 est immédiat dans
Mathlib : l'évaluation en `a` envoie `X - C a` sur zéro, et respecte le produit.
Le sens réciproque et la division algorithmique sont les prochaines étapes de
cette marche ; ils ne sont pas affirmés ici.
-/

/-- **Axler 4.6, sens « facteur ⇒ zéro »** : si `X - C a` divise `p`, alors `a` est un
zéro de `p`. Forme factorisée, portée par les lois natives d'évaluation. -/
theorem racine_si_facteur (a : K) (q : Polynomial K) :
    eval a ((X - C a) * q) = 0 := by
  simp

/-! ### Exemple exact — factoriser avant de lire les zéros

Le polynôme `x² - 3x + 2` se factorise en `(x - 1)(x - 2)`. La factorisation
est vérifiée par calcul formel dans `Polynomial ℝ`, puis l'évaluation en chaque
facteur donne les deux zéros distincts. C'est un exemple de la direction
factorisation → zéros, pas une preuve du théorème général de dénombrement 4.8.
-/

def polynome_exemple : Polynomial ℝ := X ^ 2 - 3 * X + 2

/-- Factorisation exacte de l'exemple (Axler 4.6). -/
theorem factorisation_exemple (x : ℝ) :
    polynome_exemple.eval x = (x - 1) * (x - 2) := by
  simp [polynome_exemple]
  ring

/-- Le premier facteur fournit le zéro 1. -/
theorem zero_un_exemple : polynome_exemple.eval 1 = 0 := by
  rw [factorisation_exemple]
  norm_num

/-- Le second facteur fournit le zéro 2. -/
theorem zero_deux_exemple : polynome_exemple.eval 2 = 0 := by
  rw [factorisation_exemple]
  norm_num

/-- Les deux zéros observés sont distincts. -/
theorem zeros_exemple_distincts : (1 : ℝ) ≠ 2 := by
  norm_num

end
end Linear
