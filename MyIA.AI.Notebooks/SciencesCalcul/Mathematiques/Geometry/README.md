# Géométrie — du milieu de l’hypoténuse à la preuve automatique

[↑ Mathématiques](../README.md) · [Sciences du calcul](../../README.md) · [Lean](../../../SymbolicAI/Lean/README.md)

Sur une feuille quadrillée, placez $A$ à l’origine, $B$ six carreaux à droite et $C$ huit carreaux plus haut que $A$. Le milieu $M$ de $BC$ se trouve à cinq carreaux de chacun des trois sommets. On comprend tout de suite pourquoi pour $B$ et $C$. **Comment faire apparaître le troisième rayon du cercle dans le calcul d’une machine ?**

Déplacez $C$ d’un carreau vers la droite et replacez le milieu. Les distances $MB$ et $MC$ restent égales. Cette fois, $MA$ est plus longue et l’écart entre les carrés des distances vaut exactement six. Ce petit entier va servir à reconnaître l’hypothèse dont la preuve a besoin. Il nous donnera aussi un moyen de prendre en défaut un programme qui conclurait à l’équidistance sur toutes les figures.

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture).

- **Pour voir naître la conjecture**, ouvrez Lean-38, puis essayez le déplacement avant de lire [le fil rouge](#le-fil-rouge). La géométrie du lycée suffit.
- **Pour programmer une démonstration**, suivez les numéros de 01 à 05 dans [le programme](#le-programme). En 03 et 04, comparez les traces des calculs en Python et en C# sur les mêmes figures.
- **Pour éprouver la portée d’une méthode**, revenez aux étapes marquées d’une lettre. Le [papillon](#autour-de-03) pose la question des figures limites. Le [problème olympique](#autour-de-04) oblige à choisir les points à construire.

## Parcours principal — De la découverte à l’expérimentation

### Le programme

| # | Notebook ou série | Ce qu'on y apprend | Public | Pour approfondir |
|---|---|---|---|---|
| 00 | [Lean-38, trois rayons](Lean-38-Capstone-Geometry-Lean-Python.ipynb) · [C#](Lean-38-Capstone-Geometry-Lean-CSharp.ipynb) | Faire varier les côtés du triangle, remplacer les longueurs par des lettres et retrouver l’énoncé dans le texte Lean. | Découverte | [Le fil rouge](#le-fil-rouge) |
| 01 | [De la figure aux équations](Geometry-01-From-Figure-To-Equation-Python.ipynb) | Écrire l’angle droit et le milieu en coordonnées. Comparer un tirage de figures à un test d’identité polynomiale. | Découverte | [Le protocole de tirage](#le-protocole-de-tirage) |
| 02 | [De l’équation à la preuve](Geometry-02-From-Equation-To-Proof-Python.ipynb) | Diviser la conclusion par les hypothèses, former une base de Gröbner et chercher un contre-exemple réel. | Licence | [02b](#autour-de-02) |
| 03 | [Méthode de Wu](Geometry-03-Wu-Method-Python.ipynb) · [C#](Geometry-03-Wu-Method-CSharp.ipynb) | Éliminer les variables par pseudo-division et repérer les conditions introduites en chemin, du milieu au théorème de Ceva. | Licence | [03b](#autour-de-03) |
| 04 | [Déduction et algèbre](Geometry-04-DD-AR-Python.ipynb) · [C#](Geometry-04-DD-AR-CSharp.ipynb) | Suivre les conséquences des règles jusqu’à épuisement, puis confier les égalités restantes au calcul algébrique. | Licence | [04b](#autour-de-04) |
| 05 | [Du certificat à Lean](Geometry-05-Pont-Formel-Python.ipynb) · [C#](Geometry-05-Pont-Formel-CSharp.ipynb) | Recomposer un polynôme à partir de ses cofacteurs et confronter le résultat à une preuve formelle du théorème. | Recherche | [Projet Lean](geometry_lean/README.md) |

### Le fil rouge

Écrivez $M=(B+C)/2$. L’égalité $MB=MC$ est acquise, quelle que soit la position de $A$. Pour le rayon qui manque, développez les deux carrés avant de donner des valeurs aux coordonnées. Les termes qui restent se reconnaissent à vue.

$$
MA^2-MB^2=(B-A)\cdot(C-A).
$$

Le membre de gauche mesure l’écart que nous cherchions à annuler. Celui de droite est le produit scalaire qui exprime l’orthogonalité. Sur le quadrillage, le déplacement de $C$ donne bien $6\times 1+0\times 8=6$. L’identité vaut pour tous les points. L’angle droit intervient au moment de conclure que l’écart vaut zéro.

Voilà pourquoi, en 02, la division de la conclusion par l’hypothèse donne pour quotient un et pour reste zéro. La difficulté du 04 est tout autre. Les règles de déduction disponibles retrouvent bien $MB=MC$. Quand elles cessent de produire des faits, il manque encore les égalités avec $MA$. Vous venez d’écrire le calcul qui permet au moteur algébrique de les établir. La trace d’une recherche révèle ainsi à quel endroit précis il a fallu changer de langage.

## Approfondissements — Licence et master

### Le protocole de tirage

Le 01 confronte une conjecture et une variante fausse à 10 000 figures. Pour comprendre la force d’un tel test, essayez de le tromper. Un polynôme non nul peut s’annuler à chaque essai si le générateur choisit ses points sur sa courbe de zéros. Le lemme de Schwartz–Zippel borne le risque de manquer une non-identité pour des coordonnées tirées indépendamment et uniformément dans un ensemble fini. Il faut donc savoir **quelles variables sont libres** après avoir imposé l’angle droit. [FromFigureToEquation.lean](geometry_lean/Geometry/FromFigureToEquation.lean) formalise le tirage biaisé et un exemple de dénombrement des zéros.

### Autour de 02

Deux droites perpendiculaires à une même droite sont parallèles. Que devient l’hypothèse quand les points $A$ et $B$ qui définissaient la droite commune se confondent ? Le vecteur nul est orthogonal à tout vecteur. L’encodage admet soudain des figures que le dessin écartait d’emblée.

[02b — Saturation et Nullstellensatz](Geometry-02b-Saturation-Nullstellensatz-Python.ipynb) reprend ce défaut de traduction. Avec $g=AB^2$, adjoindre l’équation $zg=1$ impose que $g$ soit inversible. En éliminant $z$, on obtient l’idéal saturé. Le carnet montre les générateurs obtenus et fait distinguer deux opérations sur un exemple minuscule. Dans l’idéal engendré par $x^2$, il faut élever $x$ au carré pour obtenir l’appartenance, alors que $x$ s’annule déjà sur tous les zéros de l’idéal.

Un reste non nul après réduction par une base de Gröbner tranche l’appartenance à l’idéal. L’existence d’une figure réelle qui réfute l’énoncé demande encore un examen. Le [module de décision réelle](real_geometry_bridge.py) interroge Z3 sur les hypothèses jointes à la négation de la conclusion. À la lecture de `invalid`, examinez le champ `exact` du verdict. Pour un témoin rationnel exact, `verify_witness` vérifie la substitution indépendamment du solveur. Une coordonnée irrationnelle est fournie sous forme d’un encadrement rationnel à 30 chiffres. Le contrôle peut alors rejeter cette approximation, car elle laisse un résidu là où l’égalité exige zéro. Les deux autres réponses distinguent la validité établie (`valid`) du cas où le solveur laisse la question ouverte (`unknown`).

### Autour de 03

Dans le calcul de Wu, multiplier par une puissance du coefficient dominant permet de poursuivre la division. Pour remonter du pseudo-reste nul à la conclusion, il faut savoir où ces coefficients, les *initiales*, sont non nuls. Comparez les constantes du premier exemple aux conditions obtenues pour Ceva. Le jumeau C# expose la mécanique des rationnels exacts et des polynômes creux avec la bibliothèque standard de .NET.

[03b — Ritt et le théorème du papillon](Geometry-03b-Ritt-Decomposition-Python.ipynb) commence où le test global laisse la question ouverte. En séparant les cas, on découvre qu’une intersection peut partir à l’infini et qu’un zéro obtenu après élimination des dénominateurs peut devenir trivial. Sur quelle partie du dessin le quotient de départ a-t-il encore un sens ? Comparez les essais sur 400 figures aux cas de bord de [Ritt.lean](geometry_lean/Geometry/Ritt.lean).

### Autour de 04

Dans [04b — IMO-AG-30](Geometry-04b-IMO-AG-30-Python.ipynb), changer le cercle de la construction suffit à rendre faux un énoncé voisin du premier problème des Olympiades de 2008. Cherchez d’abord la figure exacte qui le réfute. Revenez ensuite à l’énoncé original et comparez la réduction par Wu, le contrôle par Gröbner et la traduction de la cocyclicité en déterminant. Les règles du 04 se heurtent ici à une difficulté en amont du calcul. Comment utiliser des intersections que le moteur ne sait pas encore construire ?

C’est la place qu’occupe le choix d’une construction auxiliaire dans un système comme AlphaGeometry. Le petit modèle entraîné sur des triangles à la fin du carnet permet de mesurer la réussite d’une proposition. Pour en faire une preuve, il reste à déduire la conclusion sur la figure ainsi enrichie.

## Prérequis et coût

Depuis ce dossier, utilisez un noyau Python 3.10 ou plus récent avec NumPy, SymPy et Matplotlib. Ajoutez `z3-solver` pour la décision réelle et `pytest` pour en [tester les témoins](tests/test_real_geometry_bridge.py). Les expériences Python s’exécutent sur processeur, sans service de modèle. Les versions C# demandent un noyau .NET Interactive. Les sorties enregistrées permettent de comparer les méthodes avant de compléter les exercices.

```bash
python -m pytest -q tests/test_real_geometry_bridge.py
```

Lean-38 et 05 lisent le fichier Lean comme du texte. Pour vérifier les preuves avec le noyau, utilisez le [projet geometry_lean](geometry_lean/README.md) avec Elan et la [version de Lean du projet](geometry_lean/lean-toolchain). Le premier téléchargement du cache Mathlib demande du réseau et de l’espace disque.

```bash
cd geometry_lean
lake exe cache get
lake build
```

## Pour aller plus loin — Recherche

### Pourquoi une série de plus

Reprenez le triangle de départ à l’échelle moitié. Le 05 y éprouve la fausse égalité $MA^2=MB^2/4$. Le rayon vaut désormais $5/2$, et l’écart $75/16$ suffit à régler la question. Pour l’égalité vraie, la démarche est plus exigeante. Il faut pouvoir reconstruire la conclusion à partir des hypothèses et justifier que ces hypothèses décrivent la figure annoncée.

Lisez en regard [MidpointHypotenuse.lean](geometry_lean/Geometry/MidpointHypotenuse.lean) pour les distances, [GroebnerBridge.lean](geometry_lean/Geometry/GroebnerBridge.lean) pour l’appartenance à l’idéal et [WuMethod.lean](geometry_lean/Geometry/WuMethod.lean) pour l’identité utilisée dans Ceva. Ces preuves donnent un sens mathématique à des certificats précis. La correction générale des programmes Python et C# serait elle-même un autre théorème à démontrer.

## Ressources — Tous niveaux

### Références

- Wu Wen-tsün, *On the Decision Problem and the Mechanization of Theorem Proving in Elementary Geometry* (1978), pour les ensembles caractéristiques.
- Shang-Ching Chou, *Mechanical Geometry Theorem Proving* (1988), pour les encodages classiques du 03.
- J. F. Ritt, *Differential Algebra* (1950), pour le fondement de la décomposition du 03b.
- Sinha et al., [Wu’s Method can Boost Symbolic AI to Rival Silver Medalists and AlphaGeometry to Outperform Gold Medalists at IMO Geometry](https://arxiv.org/abs/2404.06405) (2024), pour situer l’expérience du 04b.
- [Programme de la série](https://github.com/jsboige/CoursIA/issues/17544) et [formalisation en Lean](https://github.com/jsboige/CoursIA/issues/18601).
