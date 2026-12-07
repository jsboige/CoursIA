/-
  Geometry — racine du lac `geometry_lean`
  =======================================

  * Racine du lac companion de la série Geometry (`SciencesCalcul/Mathematiques/Geometry/`,
    EPIC #18601 volet B), présentée selon la convention i18n #4980 :
    `Geometry.lean` canonique FR ; les siblings `_en` suivront si une
    audience externe les justifie (l'umbrella les globbe via `.submodules`).

  * Cible : doubler chaque notebook Python de concept (01 figure vers
    équation, 02 Gröbner, 03 Wu, 03b Ritt) d'un module qui formalise ce que
    l'algorithme Python calcule. Le lac ne remplace pas sympy : il en
    formalise la sémantique.

  * Modules :
    - `Geometry.MidpointHypotenuse` — le théorème du milieu de l'hypoténuse,
      fil rouge de la série Python et première marche du pont formel
      (position 05 du programme gradué #17544).
    - `Geometry.FromFigureToEquation` — la traduction figure vers équations du
      notebook 01 : encodage, famille paramétrique des triangles rectangles,
      témoin négatif, tirage biaisé, instance de Schwartz–Zippel.
    - `Geometry.WuMethod` — companion du `Geometry-03` : ce que le test de
      Wu garantit (certificats d'appartenance idéale T1, identité maîtresse
      de Ceva T3, témoins négatifs).
    - `Geometry.GroebnerBridge` — companion du `Geometry-02` : ce que
      « prouvé par Gröbner » garantit (appartenance à l'idéal `C1 = 1 • H`,
      théorème faux du §6 réfuté, saturation de Ritt et encodage
      Rabinowitsch en sept variables).
    - `Geometry.Ritt` — companion du `Geometry-03b` : ce que la
      décomposition de Ritt garantit quand le test de Wu global est NON
      CONCLUANT (équivalence sur le lieu non dégénéré, strate au zéro
      trivial, témoin du bord réfutant l'énoncé global, branches vides de
      la scission, témoins rationnels positif et négatif).
-/

import Geometry.MidpointHypotenuse
import Geometry.FromFigureToEquation
import Geometry.WuMethod
import Geometry.GroebnerBridge
import Geometry.Ritt
