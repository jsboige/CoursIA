---
pagetitle: "SymPy — apprendre le calcul formel"
---

[↑ SymbolicAI](../README.md) · [Parcours de notebooks](../../README.md)

**SymPy** est la bibliothèque de calcul formel de Python. Là où NumPy et SciPy approchent un résultat par des nombres à virgule flottante, SymPy garde les symboles : une expression y est un objet exact, que l'on peut dériver, intégrer, factoriser ou résoudre sans perdre une décimale. Cette série apprend **l'outil** : ce qu'une expression SymPy représente, quelles transformations il sait faire, lesquelles il laisse non calculées, et comment un résultat exact passe — ou ne passe pas — vers le calcul numérique et vers la preuve formelle.

Elle vit à côté de la série [Lean](../Lean/README.md), dans la famille [SymbolicAI](../README.md), qui porte les outils du calcul. Les domaines qui s'en servent — mathématiques, physique, biologie, information et calcul — ont leur entrée sur le hub [Sciences et calcul](../../SciencesCalcul/README.md).

**Ce que vous y apprenez.** À l'issue du parcours, le lecteur est capable de :

1. **Construire une expression** : déclarer des symboles avec leurs hypothèses, composer des expressions, les substituer et les évaluer, et lire l'arbre qu'une expression représente.
2. **Réécrire** : reconnaître deux écritures d'un même objet avec `simplify`, `expand` et `factor`, choisir la forme qui rend une propriété visible, et savoir qu'une simplification qui n'aboutit pas n'est pas une preuve d'égalité.
3. **Résoudre** une équation ou un système avec `solve` et `solveset`, lire une solution paramétrique, et repérer les conditions d'existence qu'une résolution ajoute.
4. **Dériver et intégrer** exactement : `diff`, `integrate`, limites et développements en série ; savoir ce que le calcul formel rend exact et ce qu'il rend sous une forme qu'il ne sait pas réduire.
5. **Traiter une équation différentielle** avec `dsolve`, contrôler la forme close obtenue par substitution, puis mesurer l'écart d'un solveur numérique à cette forme close.
6. **Calculer en algèbre linéaire exacte** : déterminant, rang, valeurs propres, résolution d'un système, avec des rationnels et des radicaux plutôt que des flottants.
7. **Passer au numérique** avec `lambdify` : transformer une expression en fonction NumPy ou SciPy, et nommer ce qui se perd dans ce passage.
8. **Dialoguer avec une preuve** : distinguer ce que SymPy calcule de ce qu'un énoncé Lean certifie, et utiliser l'un pour conjecturer ce que l'autre démontre.

## Comment lire ce README — découverte

**Découverte.** Le principe [« Choisir sa vitesse de lecture »](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture) distingue entrée dans le sujet, approfondissements et recherche.

- **Vous découvrez** : commencez par l'étape 1, qui ne demande que Python de base et l'algèbre du lycée. L'étape 5 suppose en plus la dérivation et l'intégration par SymPy ; elle se lit avec le calcul différentiel du secondaire.
- **Vous approfondissez** : l'étape 1 montre qu'une hypothèse posée sur un symbole change ce que SymPy accepte de simplifier ; l'étape sur les équations différentielles distingue trois statuts d'affirmation — calculé, mesuré, prouvé — et ses exercices font manipuler les paramètres.
- **Vous explorez des fondements** : la question « le solveur a-t-il trouvé *la* solution ou *une* solution ? » ne se règle pas en raffinant un maillage ; elle renvoie à un énoncé d'unicité.

Aucune séquence n'est imposée avec les autres séries. Les carnets de la sous-série [Physique/Numerique](../../Physique/Numerique/README.md) et ceux de la série [ML/learning_theory_lean](../../ML/learning_theory_lean/README.md) sont des voies d'approfondissement naturelles.

## Parcours principal — le plan de la série

**Découverte.** Le parcours se lit dans l'ordre des numéros. Chaque étape suppose celles qui la précèdent.

| # | Carnet | Ce qu'on y apprend | État |
|---|---|---|---|
| 1 | [Expressions et symboles](SymPy-01-Expressions-Symboles-Python.ipynb) | Symboles et hypothèses ; nombres exacts contre flottants ; substitution par `subs`, évaluation par `evalf` et `lambdify` ; arbre d'une expression lu par `srepr`, `func` et `args` | disponible |
| 2 | Simplification et réécriture | `simplify`, `expand`, `factor`, `rewrite` ; deux écritures d'un même objet | à écrire |
| 3 | Résolution | `solve`, `solveset`, systèmes, solutions paramétriques, conditions d'existence | à écrire |
| 4 | Calcul différentiel et intégral | `diff`, `integrate`, limites, développements en série | à écrire |
| 5 | [Équation différentielle linéaire](SymPy-05-Equation-Differentielle-Lineaire-Python.ipynb) | `dsolve` ; forme close contrôlée par substitution et par un candidat faux ; erreur d'un solveur SciPy mesurée sur plusieurs tolérances ; seuil de stabilité d'un schéma explicite ; lecture d'un énoncé Lean de la même classe d'équations | disponible |
| 6 | Algèbre linéaire | Matrices exactes, déterminant, rang, valeurs propres, résolution | à écrire |
| 7 | `lambdify` | De l'expression exacte à une fonction NumPy ou SciPy ; ce que le passage perd | à écrire |
| 8 | Dialogue avec Lean | Ce que SymPy calcule et ce que Lean certifie ; vérifier un résultat calculé | à écrire |

Les étapes non écrites arrivent une par PR. Chaque carnet est exécuté, porte trois exercices et ses sorties réelles.

## Approfondissements — la série à côté de Lean

**Licence et recherche.** La série n'a pas encore de compagnon : ses approfondissements sont la frontière qu'elle partage avec la preuve formelle, et les séries qui se servent de ses outils.

### Calculer et certifier

Les deux séries tiennent le calcul exact par deux bouts. **SymPy calcule** : il transforme des expressions et rend un résultat, sans attacher de démonstration à ce résultat. **Lean certifie** : un énoncé y est vrai quand le noyau a vérifié une preuve, sous des hypothèses explicites. Un `simplify` qui rend zéro est un calcul ; c'est un indice sérieux, pas une preuve que deux expressions sont égales sur leur domaine commun. La dernière étape de la série prend ce dialogue pour objet.

Le hub [Sciences et calcul](../../SciencesCalcul/README.md) porte les domaines. Ses carnets utilisent les outils enseignés ici, comme ceux de [Search](../../Search/README.md), de [ML](../../ML/README.md) et de [Probas](../../Probas/README.md).

### Pas de capstone

Pas de capstone : le parcours n'est pas encore écrit d'un bout à l'autre, et un carnet de synthèse n'aurait rien à consommer.

## Installation — pratique, tous niveaux

**Pratique.** Depuis la racine du dépôt :

```bash
python -m venv .venv-sympy
source .venv-sympy/bin/activate
python -m pip install jupyterlab ipykernel numpy scipy sympy matplotlib
python -m ipykernel install --user --name coursia-sympy --display-name "Python — SymPy"
jupyter lab MyIA.AI.Notebooks/SymbolicAI/SymPy/
```

Sous Windows, activer l'environnement avec `.\.venv-sympy\Scripts\Activate.ps1`. Les carnets tournent sur le noyau `python3`, sans GPU, et sont livrés avec leurs sorties. Les étapes disponibles ne comportent aucun tirage aléatoire : deux exécutions rejouent les mêmes nombres.

## Pour aller plus loin — recherche

**Recherche.** Deux questions restent ouvertes après l'étape sur les équations différentielles, et elles sont de nature différente. La première est numérique : à partir de quel rapport entre le pas et le coefficient de perte un schéma explicite cesse-t-il d'être utilisable, et comment un solveur adaptatif paie-t-il ce coût ? La seconde est formelle : l'énoncé Lean cité certifie une conséquence qualitative, pour le coefficient issu du flot où il est énoncé ; la forme close, elle, n'est pas dérivée dans l'assistant de preuve. Écrire cette dérivation — ou montrer qu'elle n'apporte rien — est un grain à part entière.

## Ressources — tous niveaux

**Tous niveaux.**

- Documentation SymPy : [tutoriel officiel](https://docs.sympy.org/latest/tutorial/) ; `sympy.dsolve` pour la résolution d'équations différentielles, `sympy.simplify` pour le contrôle par substitution.
- Documentation SciPy : `scipy.integrate.solve_ivp`, contrôle d'erreur par `rtol` et `atol`, et les méthodes à pas fixe.
- Les pièges courants de SymPy (symboles contre variables Python, `=` contre `Eq`, division entière, `^`) : [Gotchas and Pitfalls](https://docs.sympy.org/latest/explanation/gotchas.html), qui prolonge l'étape 1.
- Le fichier Lean cité dans la dernière partie de l'étape 5 : [EffectiveTheory/GrokkingLemmas.lean](../../ML/learning_theory_lean/EffectiveTheory/GrokkingLemmas.lean).

## Licence

**Tous niveaux.** Les notebooks sont distribués sous licence MIT, comme le précise [LICENSE](../../../LICENSE) à la racine du dépôt ; SymPy, NumPy et SciPy gardent la licence de leur projet d'origine.

[↑ SymbolicAI](../README.md) · [Parcours de notebooks](../../README.md) · [Catalogue du dépôt](../../../COURSE_CATALOG.generated.md)
