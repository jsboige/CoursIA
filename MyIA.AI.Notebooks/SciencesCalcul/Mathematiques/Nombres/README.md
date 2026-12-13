# Nombres — la branche élémentaire de la théorie des nombres

Sous-série de `SciencesCalcul/Mathematiques/`, ouverte pour combler le palier P0 que la [carte des théories](../../README.md) mesurait **VIDE** : divisibilité, pgcd, Euclide et primalité n'avaient aucun carnet de premier cours, alors que le palier suivant compte déjà les facteurs premiers d'un entier pour définir la fonction de Möbius.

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
| P1 | [SERRE-28-inversion-mobius-phi-euler-Python](../../../SymbolicAI/Lean/Serre100/SERRE-28-inversion-mobius-phi-euler-Python.ipynb) (inversion de Möbius, indicatrice d'Euler), [SERRE-01b-chevalley-warning-divisibilite-solutions-Python](../../../SymbolicAI/Lean/Serre100/SERRE-01b-chevalley-warning-divisibilite-solutions-Python.ipynb) |
| P2 | carnets `Serre100` (11, 13, 15, 26, 27, 29, 30) |
| P3 | carnets `Serre100` (14, 24) |

Le contenu de chaque palier est celui que la [carte des théories](../../README.md) lui donne, section 5 ; ce dossier n'ouvre que le palier P0. Selon la carte, le chaînement de la branche est : division et primalité → calcul modulaire et fonctions arithmétiques → équations et partitions → réciprocité et local-global. Les trois branches (élémentaire, algébrique, analytique) partagent les notions de divisibilité, de congruences et de caractères, puis divergent.

## Les carnets du palier P0

La version Python, [NOMBRES-01](NOMBRES-01-Divisibilite-Pgcd-Euclide-Primalite-Python.ipynb), construit quatre opérations élémentaires, et les **mesure** au lieu de les affirmer :

- la division euclidienne et son invariant `a = b*q + r`, `0 <= r < |b|`, avec la normalisation que `divmod` ne fait pas quand le diviseur est négatif ;
- l'algorithme d'Euclide écrit à la main, confronté à `math.gcd` et `sympy.gcd` sur un tableau de huit couples, et **compté** en divisions ;
- la relation de Bézout, lue dans les restes successifs et vérifiée par multiplication, puis son usage : l'inverse modulaire ;
- la primalité par trois voies indépendantes — crible, division, Miller–Rabin — et le tableau des témoins négatifs (341 pseudo-premier de Fermat, 561 et 1105 de Carmichael) qui montre pourquoi un test de Fermat ne suffit pas ;
- le compte des nombres premiers jusqu'à `10^5`, obtenu par trois voies et confronté à une valeur publiée (suite A006880 de l'OEIS) ;
- le théorème fondamental, vérifié par remultiplication et contre `sympy.factorint`, et l'écart de coût entre tester la primalité et factoriser par division.

Prérequis : Python 3 et `sympy`, arithmétique élémentaire. Durée : environ 60 à 75 minutes, exercices compris.

### Le jumeau Rust

[La version Rust](NOMBRES-01-Divisibilite-Pgcd-Euclide-Primalite-Rust.ipynb) suit la même structure, section par section, et mesure les mêmes quantités : mêmes restes, mêmes comptes de divisions, même tableau des témoins négatifs. Elle n'est pas une traduction littérale : la bibliothèque standard de Rust n'a ni fonction pgcd ni bibliothèque de calcul formel, et le carnet n'utilise aucune dépendance. Les témoins que la version Python empruntait sont donc écrits sur place ou remplacés :

- un second algorithme du pgcd (le pgcd binaire) et la vérification par définition tiennent lieu de `math.gcd` et `sympy.gcd` ;
- la division euclidienne écrite à la main est contrôlée par `div_euclid` et `rem_euclid`, que la bibliothèque standard fournit ;
- sans `sympy.factorint`, la décomposition en facteurs premiers est vérifiée par remultiplication, chaque facteur étant déclaré premier par Miller–Rabin ;
- sans `sympy.isprime`, le compte des nombres premiers garde pour seul témoin extérieur la valeur publiée de l'OEIS.

S'y lisent des mesures propres au langage : le reste de `%` suit le signe du dividende, un débordement arithmétique arrête le calcul en mode débogage, et le refus d'un inverse modulaire est une valeur de type `Result`.

Prérequis : le noyau Jupyter `rust` (evcxr) ; aucune dépendance hors de la bibliothèque standard. Durée : environ 60 à 75 minutes, exercices compris.

## Conventions

- Documentation et prose en français ; code et commentaires en français.
- Chaque carnet est exécuté de bout en bout avant commit, avec ses sorties (`execution_count` entier, cellules code sans erreur).
- Les exercices sont des stubs `# TODO etudiant` : le carnet s'exécute sans erreur, exercices non complétés compris.
