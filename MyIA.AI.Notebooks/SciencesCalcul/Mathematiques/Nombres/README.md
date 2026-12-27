# Nombres — la branche élémentaire de la théorie des nombres

Sous-série de `SciencesCalcul/Mathematiques/`, ouverte pour combler le palier P0 que la [carte des théories](../../README.md) mesurait **VIDE** : divisibilité, pgcd, Euclide et primalité n'avaient aucun carnet de premier cours, alors que le palier suivant compte déjà les facteurs premiers d'un entier pour définir la fonction de Möbius. Le dossier porte aussi, au palier P2, le carnet [NOMBRES-02](NOMBRES-02-Approximation-Diophantienne-Liouville-Roth-Ridout-Python.ipynb) sur l'approximation diophantienne et son [jumeau Rust](NOMBRES-02-Approximation-Diophantienne-Liouville-Roth-Ridout-Rust.ipynb).

## Comment lire ce README — Découverte

Le principe [« Choisir sa vitesse de lecture »](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture) permet de choisir son parcours.

- **Vous découvrez** : commencez par les objectifs et le palier P0 de l'escalier, puis ouvrez NOMBRES-01.
- **Vous approfondissez** : les sections consacrées aux paliers P0 et P2 détaillent les calculs, les exercices et les différences entre les versions Python et Rust.
- **Vous poursuivez la branche** : l'escalier renvoie aux carnets de Serre100 ; la carte des théories situe ces paliers parmi les autres branches.

## Objectifs

À la fin du palier P0, un lecteur sait :

1. écrire une division euclidienne et vérifier son invariant, y compris avec un diviseur négatif ;
2. écrire l'algorithme d'Euclide, le compter, et expliquer pourquoi l'ordre des arguments change le coût ;
3. extraire les coefficients de Bézout et s'en servir pour décider l'inversibilité modulaire ;
4. décider la primalité par trois voies indépendantes et reconnaître un nombre de Carmichael ;
5. séparer « tester la primalité » de « factoriser », et dire pourquoi les deux difficultés n'ont rien à voir.

## Escalier de la branche élémentaire

| Palier | Carnets |
|---|---|
| **P0** | [NOMBRES-01](NOMBRES-01-Divisibilite-Pgcd-Euclide-Primalite-Python.ipynb) et son [jumeau Rust](NOMBRES-01-Divisibilite-Pgcd-Euclide-Primalite-Rust.ipynb) — ce dossier |
| P1 | [SERRE-28-inversion-mobius-phi-euler-Python](../Serre100/SERRE-28-inversion-mobius-phi-euler-Python.ipynb) (inversion de Möbius, indicatrice d'Euler), [SERRE-01b-chevalley-warning-divisibilite-solutions-Python](../Serre100/SERRE-01b-chevalley-warning-divisibilite-solutions-Python.ipynb) |
| P2 | [NOMBRES-02](NOMBRES-02-Approximation-Diophantienne-Liouville-Roth-Ridout-Python.ipynb) et son [jumeau Rust](NOMBRES-02-Approximation-Diophantienne-Liouville-Roth-Ridout-Rust.ipynb) — ce dossier — et carnets `Serre100` (11, 13, 15, 26, 27, 29, 30) |
| P3 | carnets `Serre100` (14, 24) |

Le contenu de chaque palier est celui que la [carte des théories](../../README.md) lui donne, section 5 ; ce dossier ouvre le palier P0 (NOMBRES-01, en Python et en Rust) et un carnet du palier P2 (NOMBRES-02, en Python et en Rust). Selon la carte, le chaînement de la branche est : division et primalité → calcul modulaire et fonctions arithmétiques → équations et partitions → réciprocité et local-global. Les trois branches (élémentaire, algébrique, analytique) partagent les notions de divisibilité, de congruences et de caractères, puis divergent.

## Approfondissements — parcours et comparaison des langages

Les sections ci-dessous détaillent les deux paliers proposés dans ce dossier. Le palier P0 construit les bases de l'arithmétique ; le palier P2 aborde l'approximation diophantienne. Les paliers intermédiaires et les prolongements figurent dans l'escalier ci-dessus.

### Les carnets du palier P0

La version Python, [NOMBRES-01](NOMBRES-01-Divisibilite-Pgcd-Euclide-Primalite-Python.ipynb), construit quatre opérations élémentaires, et les **mesure** au lieu de les affirmer :

- la division euclidienne et son invariant `a = b*q + r`, `0 <= r < |b|`, avec la normalisation que `divmod` ne fait pas quand le diviseur est négatif ;
- l'algorithme d'Euclide écrit à la main, confronté à `math.gcd` et `sympy.gcd` sur un tableau de huit couples, et **compté** en divisions ;
- la relation de Bézout, lue dans les restes successifs et vérifiée par multiplication, puis son usage : l'inverse modulaire ;
- la primalité par trois voies indépendantes — crible, division, Miller–Rabin — et le tableau des témoins négatifs (341 pseudo-premier de Fermat, 561 et 1105 de Carmichael) qui montre pourquoi un test de Fermat ne suffit pas ;
- le compte des nombres premiers jusqu'à `10^5`, obtenu par trois voies et confronté à une valeur publiée (suite A006880 de l'OEIS) ;
- le théorème fondamental, vérifié par remultiplication et contre `sympy.factorint`, et l'écart de coût entre tester la primalité et factoriser par division.

Prérequis : Python 3 et `sympy`, arithmétique élémentaire. Durée : environ 60 à 75 minutes, exercices compris.

#### Le jumeau Rust

[La version Rust](NOMBRES-01-Divisibilite-Pgcd-Euclide-Primalite-Rust.ipynb) suit la même structure, section par section, et mesure les mêmes quantités : mêmes restes, mêmes comptes de divisions, même tableau des témoins négatifs. Elle n'est pas une traduction littérale : la bibliothèque standard de Rust n'a ni fonction pgcd ni bibliothèque de calcul formel, et le carnet n'utilise aucune dépendance. Les témoins que la version Python empruntait sont donc écrits sur place ou remplacés :

- un second algorithme du pgcd (le pgcd binaire) et la vérification par définition tiennent lieu de `math.gcd` et `sympy.gcd` ;
- la division euclidienne écrite à la main est contrôlée par `div_euclid` et `rem_euclid`, que la bibliothèque standard fournit ;
- sans `sympy.factorint`, la décomposition en facteurs premiers est vérifiée par remultiplication, chaque facteur étant déclaré premier par Miller–Rabin ;
- sans `sympy.isprime`, le compte des nombres premiers garde pour seul témoin extérieur la valeur publiée de l'OEIS.

S'y lisent des mesures propres au langage : le reste de `%` suit le signe du dividende, un débordement arithmétique arrête le calcul en mode débogage, et le refus d'un inverse modulaire est une valeur de type `Result`.

Prérequis : le noyau Jupyter `rust` (evcxr) ; aucune dépendance hors de la bibliothèque standard. Durée : environ 60 à 75 minutes, exercices compris.

### Les carnets du palier P2

La version Python, [NOMBRES-02](NOMBRES-02-Approximation-Diophantienne-Liouville-Roth-Ridout-Python.ipynb) (noyau `python3`, `sympy`), suit une seule question — comment mesurer la qualité d'une approximation rationnelle d'un irrationnel — et la déroule en six sections :

- **exposant de qualité** : records d'approximation pour `√2`, le nombre d'or et π, sur des erreurs calculées en fractions exactes ;
- **fractions continues** : quotients partiels et réduites, algorithme entier pour un irrationnel quadratique, arithmétique décimale à précision fixée pour π, encadrement de l'erreur d'une réduite ;
- **inégalité de Liouville, démontrée** : deux arguments, et une constante explicite pour `X^2 - 2` (`|√2 - p/q| > 1/(5 q^2)`), traduite en borne sur l'exposant de qualité ;
- **constante de Liouville** : sommes partielles exactes, dénominateurs `10^(n!)`, queue majorée, exposants mesurés des troncatures, et ce que la constante n'est pas — ni rationnelle, ni algébrique d'aucun degré ;
- **normes p-adiques** : définition de Mathlib, proposition sur le produit `|x|_ℓ · |y|_ℓ` pour des entiers premiers entre eux, démontrée et mise à l'épreuve par balayage ;
- **les quatre énoncés d'une archive Lean d'énoncés seuls** (Roth, Ridout, sous-espace, équation à quatre termes), cités caractère pour caractère, traduits, et évalués à petite échelle : seuils, logarithmes, tours de puissances et pièges de noms.

**Statut des énoncés cités.** Les quatre déclarations Lean de la section 6 sont des énoncés annoncés, pas des théorèmes prouvés : l'archive consultée ne contient que `theorem statement : Statement := sorry`, et rien n'a été compilé pour ce carnet. Chaque ligne du bilan final porte un statut daté du 2026-12-17. Les théorèmes classiques que ces déclarations versionnent ne sont pas énoncés dans le carnet.

Quatre exercices à compléter (`# TODO etudiant`) : le développement de `√3`, la constante explicite pour `X^3 - 2`, l'inégalité ultramétrique, le seuil de Roth pour `X^3 - 2`. Prérequis : NOMBRES-01, ou arithmétique élémentaire et Python 3 avec `sympy`. Durée : environ 75 à 90 minutes, exercices compris.

#### Le jumeau Rust de NOMBRES-02

[La version Rust](NOMBRES-02-Approximation-Diophantienne-Liouville-Roth-Ridout-Rust.ipynb) (noyau evcxr `rust`, dépendances `num-bigint`, `num-rational`, `num-integer`, `num-traits` et le module `myia_nb` du dépôt) suit la même structure section par section et mesure les mêmes quantités. Sans `sympy`, les témoins externes sont remplacés :

- sans `sympy.sqrt` ni `sympy.continued_fraction`, les quotients partiels d'un irrationnel quadratique sont lus sur le couple d'états `(P_k, Q_k)`, et la valeur d'une réduite est recalculée par recomposition depuis le bas ;
- sans `sympy.Rational`, les erreurs sont mesurées en `BigRational` et converties en virgule fixe à précision choisie, avec une fonction `f64_exact` qui rend la même valeur que la conversion Python ;
- sans `sympy.primerange`, le crible d'Ératosthène est écrit sur place et contrôlé contre l'essai de division ;
- sans `sympy.log`, les logarithmes appelés par Roth, Ridout et le sous-espace sont calculés en virgule fixe par deux voies disjointes (normalisation par puissances de 2, série artanh) et comparées.

S'y lisent des contrôles propres au langage : encadrement `i128` pour les carrés d'entiers de la section 2, recomposition des réduites du nombre d'or jusqu'au rang 19 (record `10946/6765`), mesure de `μ` pour les troncatures de la constante de Liouville avec cinq décimales, et deux implémentations de la valuation entière (`valuation_entiere` à la section 5.3, `valuation_dans_entier` à la section 7) pour que chaque cellule reste autonome.

Prérequis : le noyau Jupyter `rust` (evcxr), et les dépendances déclarées dans la première cellule code. Durée : environ 75 à 90 minutes, exercices compris.

## Conventions

- Documentation et prose en français ; code et commentaires en français.
- Chaque carnet est exécuté de bout en bout avant commit, avec ses sorties (`execution_count` entier, cellules code sans erreur).
- Les exercices sont des stubs `# TODO etudiant` : le carnet s'exécute sans erreur, exercices non complétés compris.
