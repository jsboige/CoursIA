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
| **P0** | [NOMBRES-01](NOMBRES-01-Divisibilite-Pgcd-Euclide-Primalite-Python.ipynb) — ce dossier |
| P1 | [28-inversion-mobius-phi-euler](../../../SymbolicAI/Lean/Serre100/28-inversion-mobius-phi-euler.ipynb) (inversion de Möbius, indicatrice d'Euler), [01b-chevalley-warning-divisibilite-solutions](../../../SymbolicAI/Lean/Serre100/01b-chevalley-warning-divisibilite-solutions.ipynb) |
| P2 | — | carnets `Serre100` (11, 13, 15, 26, 27, 29, 30) |
| P3 | — | carnets `Serre100` (14, 24) |

Le contenu de chaque palier est celui que la [carte des théories](../../README.md) lui donne, section 5 ; ce dossier n'ouvre que le palier P0. Selon la carte, le chaînement de la branche est : division et primalité → calcul modulaire et fonctions arithmétiques → équations et partitions → réciprocité et local-global. Les trois branches (élémentaire, algébrique, analytique) partagent les notions de divisibilité, de congruences et de caractères, puis divergent.

## Le carnet P0

[NOMBRES-01](NOMBRES-01-Divisibilite-Pgcd-Euclide-Primalite-Python.ipynb) construit quatre opérations élémentaires, et les **mesure** au lieu de les affirmer :

- la division euclidienne et son invariant `a = b*q + r`, `0 <= r < |b|`, avec la normalisation que `divmod` ne fait pas quand le diviseur est négatif ;
- l'algorithme d'Euclide écrit à la main, confronté à `math.gcd` et `sympy.gcd` sur un tableau de huit couples, et **compté** en divisions ;
- la relation de Bézout, lue dans les restes successifs et vérifiée par multiplication, puis son usage : l'inverse modulaire ;
- la primalité par trois voies indépendantes — crible, division, Miller–Rabin — et le tableau des témoins négatifs (341 pseudo-premier de Fermat, 561 et 1105 de Carmichael) qui montre pourquoi un test de Fermat ne suffit pas ;
- le compte des nombres premiers jusqu'à `10^5`, obtenu par trois voies et confronté à une valeur publiée (suite A006880 de l'OEIS) ;
- le théorème fondamental, vérifié par remultiplication et contre `sympy.factorint`, et l'écart de coût entre tester la primalité et factoriser par division.

Prérequis : Python 3 et `sympy`, arithmétique élémentaire. Durée : environ 60 à 75 minutes, exercices compris.

## Conventions

- Documentation et prose en français ; code et commentaires en français.
- Chaque carnet est exécuté de bout en bout avant commit, avec ses sorties (`execution_count` entier, cellules code sans erreur).
- Les exercices sont des stubs `# TODO etudiant` : le carnet s'exécute sans erreur, exercices non complétés compris.
