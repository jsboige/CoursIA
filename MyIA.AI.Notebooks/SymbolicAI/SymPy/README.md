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

Dans les carnets disponibles, une même idée relie les manipulations : **la représentation compte**. Un tiers saisi comme `1/3` devient un flottant avant d'entrer dans SymPy ; une hypothèse sur un symbole change les simplifications possibles ; deux polynômes égaux peuvent avoir des arbres différents. Même après un calcul exact, l'écriture choisie influe sur l'évaluation numérique près d'une racine, et deux écritures égales ne gardent pas toutes deux leurs chiffres en flottants.

La série confronte ensuite une équation de refroidissement à coefficient périodique à trois regards : une forme close contrôlée par substitution, une trajectoire numérique dont l'erreur est mesurée, et un énoncé Lean de la même classe d'équations. Un résidu nul ne démontre pas l'unicité ; un schéma stable n'est pas nécessairement précis ; le théorème cité porte sur ses propres hypothèses, pas directement sur le code du solveur.

## Comment lire ce README — découverte

**Découverte.** Le principe [« Choisir sa vitesse de lecture »](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture) distingue entrée dans le sujet, approfondissements et recherche.

- **Vous découvrez** : commencez par l'étape 1, qui ne demande que Python de base et l'algèbre du lycée. L'étape 2 demande les identités remarquables et les formules d'addition trigonométriques. L'étape 5 suppose en plus la dérivation et l'intégration par SymPy ; elle se lit avec le calcul différentiel du secondaire.
- **Vous approfondissez** : l'étape 1 montre qu'une hypothèse posée sur un symbole change ce que SymPy accepte de simplifier ; l'étape sur les équations différentielles distingue trois statuts d'affirmation — calculé, mesuré, prouvé — et ses exercices font manipuler les paramètres.
- **Vous explorez des fondements** : la question « le solveur a-t-il trouvé *la* solution ou *une* solution ? » ne se règle pas en raffinant un maillage ; elle renvoie à un énoncé d'unicité.

Aucune séquence n'est imposée avec les autres séries. Les carnets de la sous-série [Physique/Numerique](../../Physique/Numerique/README.md) et ceux de la série [ML/learning_theory_lean](../../ML/learning_theory_lean/README.md) sont des voies d'approfondissement naturelles.

## Parcours principal — le plan de la série

**Découverte.** Le parcours se lit dans l'ordre des numéros. Chaque étape suppose celles qui la précèdent.

| # | Carnet | Ce qu'on y apprend | État |
|---|---|---|---|
| 1 | [Expressions et symboles](SymPy-01-Expressions-Symboles-Python.ipynb) | Symboles et hypothèses ; nombres exacts contre flottants ; substitution par `subs`, évaluation par `evalf` et `lambdify` ; arbre d'une expression lu par `srepr`, `func` et `args` | disponible |
| 2 | [Simplification et réécriture](SymPy-02-Simplification-Reecriture-Python.ipynb) | Développer, factoriser, regrouper ; fonctions ciblées (`cancel`, `radsimp`, `sqrtdenest`, `trigsimp`) ; `rewrite` ; ce qu'une simplification qui n'aboutit pas dit et ne dit pas ; deux écritures égales comparées en flottants | disponible |
| 3 | [Résolution](SymPy-03-Resolution-Python.ipynb) | `solve`, `solveset`, systèmes, solutions paramétriques, conditions d'existence | disponible |
| 4 | Calcul différentiel et intégral | `diff`, `integrate`, limites, développements en série | à écrire |
| 5 | [Équation différentielle linéaire](SymPy-05-Equation-Differentielle-Lineaire-Python.ipynb) | `dsolve` ; forme close contrôlée par substitution et par un candidat faux ; erreur d'un solveur SciPy mesurée sur plusieurs tolérances ; seuil de stabilité d'un schéma explicite ; lecture d'un énoncé Lean de la même classe d'équations | disponible |
| 6 | [Algèbre linéaire exacte](SymPy-06-Algebre-Lineaire-Exacte-Python.ipynb) | Matrices de rationnels ; déterminant et inversibilité ; rang lu sur `rref` et théorème du rang vérifié par `nullspace` ; valeurs propres exactes et diagonalisation contrôlée par `P D P⁻¹` ; matrice non diagonalisable et Cayley-Hamilton ; `solve` contre `linsolve`, famille de solutions et `EmptySet` | disponible |
| 7 | `lambdify` | De l'expression exacte à une fonction NumPy ou SciPy ; ce que le passage perd | à écrire |
| 8 | Dialogue avec Lean | Ce que SymPy calcule et ce que Lean certifie ; vérifier un résultat calculé | à écrire |

Les carnets disponibles sont exécutés et accompagnés de leurs sorties réelles et d'exercices.

### Étape 1 — Expressions et symboles : ce qu'une expression représente

Le carnet d'ouverture pose le vocabulaire que les étapes suivantes supposent acquis : un symbole, une expression, une hypothèse, un arbre. Il ne demande que Python de base et l'algèbre du lycée, et s'appuie sur `sympy` seul, accompagné de `mpmath` pour les évaluations numériques. Il suit les pièges que la documentation de SymPy recense pour les débutants et les organise autour d'une seule idée : une expression est un arbre exact, et chaque piège est un écart entre cet arbre et ce que l'on croit avoir écrit.

- **Symboles et nombres exacts.** `sp.symbols("x y")` crée des objets qui représentent des inconnues, et toute opération entre eux construit une expression au lieu de calculer un nombre. Deux noms coexistent, le nom Python de la variable et le nom du symbole, que SymPy affiche seul. L'opérateur `^` est refusé : pour Python, c'est le OU exclusif bit à bit. La puissance s'écrit `**`. Le piège du calcul exact tient à l'ordre d'évaluation : dans `x + 1/3`, Python calcule `1/3` avant que SymPy ne voie quoi que ce soit, et rend un flottant. `sp.Rational(1, 3)`, `sp.S(1) / 3` et `sympify("1/3")` gardent le tiers exact. L'identité `0.1 + 0.2 == 0.3` est fausse en flottants et vraie entre rationnels.
- **Hypothèses.** Un symbole sans précision peut désigner n'importe quel nombre complexe, et SymPy refuse alors des simplifications faites d'instinct : $\sqrt{x^2} = x$ est faux pour $x = -2$. Les hypothèses `real=True`, `positive=True`, `integer=True` restreignent le domaine et autorisent les identités qui y deviennent vraies. Les questions `is_positive` et voisines répondent dans une logique à trois valeurs : `True`, `False` ou `None`, « on ne sait pas ». Deux symboles de même nom `x` mais d'hypothèses différentes sont deux objets distincts : leur différence s'affiche `x - x` et ne vaut pas zéro.
- **Substituer et évaluer.** `subs` rend une nouvelle expression et laisse l'originale intacte. Avec plusieurs remplacements, ils s'appliquent par défaut l'un après l'autre : l'échange de `x` et `y` dans `x + 2*y` donne `3*x` en séquentiel, et `2*x + y` avec `simultaneous=True`. `evalf(n)` et `sp.N(expr, n)` donnent une valeur décimale à `n` chiffres significatifs, calculée par `mpmath` en précision arbitraire. L'exemple compare $(x - 1)^7$ et sa forme développée au point $x = 1{,}001$, tout près de la racine : en exact, les deux écritures rendent la même fraction, $10^{-21}$. En flottants, la forme factorisée reste juste à l'arrondi près, tandis que la forme développée rend une valeur plus grande de plusieurs ordres de grandeur, parce que ses huit termes se compensent presque entièrement et que leurs erreurs d'arrondi, elles, ne se compensent pas. D'où la règle : substituer un rationnel, garder le calcul exact jusqu'au bout, et ne demander des décimales qu'à la fin.
- **L'arbre.** `srepr` imprime l'arbre en entier, `expr.func` donne le type du nœud racine et `expr.args` ses enfants. L'arbre n'est pas l'écriture saisie : il ne contient ni soustraction (`x - y` y est `x + (-1)·y`) ni division (`x/y` y est $x \cdot y^{-1}$), et une racine y est une puissance. SymPy évalue automatiquement ce qui est sûr, et range les arguments d'une somme dans un ordre canonique, terme constant en tête. L'opérateur `==` compare des arbres : `(x + 1)**2 == x**2 + 2*x + 1` rend `False`. Pour l'égalité mathématique, on ramène les deux côtés à une même forme (`expand`), on demande `equals`, ou on vérifie que la différence se simplifie en `0`.
- **Ce que `subs` trouve.** `subs` cherche l'ancien terme dans l'arbre, pas dans l'écriture affichée. Il trouve un sous-arbre présent tel quel et quelques motifs algébriques : `x + y` dans `x + y + z`, `x**2` dans `x**4`, l'opposé `y - x` dans `x - y`. Il ne trouve ni `x + y` dans `2*x + 2*y` ni `x**2` dans `x**3`, et rend alors l'expression inchangée, sans erreur ni avertissement. `factor` répare le premier cas en réécrivant `2*(x + y)` ; `xreplace`, lui, ne fait aucune reconnaissance algébrique. Sur une intégrale définie, `free_symbols` ne liste pas la variable muette d'intégration, alors que `atoms(sp.Symbol)` la compte.
- **Taille d'une expression.** L'exemple guidé dessine l'arbre avec une indentation par niveau et compare le nombre de nœuds, obtenu par `sp.preorder_traversal`, à `sp.count_ops`. La forme factorisée de $(x+1)^2$ tient en cinq nœuds contre huit pour la forme développée : c'est cette mesure que `simplify` utilise par défaut pour départager deux écritures.

**Exercices.** (1) Ce qu'un symbole `integer=True` simplifie : $(-1)^{2n}$, $\sin(\pi n)$ et $\cos(\pi n)$, comparés à un symbole sans hypothèse. (2) Évaluer $x^3 - 3xy^2$ exactement en $x = 1/2$, $y = 1/3$, échanger $x$ et $y$ en séquentiel puis en simultané, et rattacher la différence à la section sur les nombres exacts. (3) Pour trois écritures de $(x+1)^3$, compter les nœuds par type, prédire si `.subs(x + 1, a)` trouve son sous-arbre, puis vérifier.

### Étape 2 — Simplification et réécriture : deux écritures d'un même objet

Le carnet part d'une constatation faite à l'étape 1 : deux écritures d'un même objet sont deux arbres différents, et `==` rend `False`. Toute la question est de savoir quelle écriture demander, et de contrôler le résultat. Il s'appuie sur `sympy` seul, `numpy` n'intervenant qu'en une occasion, pour montrer ce qu'une écriture change dans un calcul en flottants. Il est sur CPU et sans aléa.

- **Développer, factoriser, regrouper.** `expand` développe : elle applique la distributivité jusqu'à obtenir une somme de monômes, et `factor` fait le chemin inverse en rendant un produit de facteurs irréductibles sur les rationnels. Aucune des deux ne modifie son argument. `collect` range une somme suivant les puissances d'une variable : `collect(x**2*y + x*y + x + y, x)` rend `x**2*y + x*(y + 1) + y`, les termes en $x$ groupés, le reste tel quel. Par défaut, `factor(x**2 - 2)` rend l'expression telle quelle, parce que ses racines ne sont pas rationnelles ; avec `extension=sqrt(2)`, elle rend `(x - sqrt(2))*(x + sqrt(2))`. C'est l'argument qui décide du corps des coefficients, pas l'expression.
- **Deux écritures, deux lectures.** Pour $f(x) = x^4 - 5x^2 + 4$ et sa forme factorisée $g = (x - 2)(x - 1)(x + 1)(x + 2)$, `f == g` rend `False` alors que `expand(f - g)` rend `0`. Les deux réponses sont justes : `==` compare la structure des deux expressions, et `expand` établit l'égalité mathématique. La forme factorisée donne les quatre racines sans calcul ; la forme développée donne le coefficient de $x^4$ et la valeur en $x = 0$. Une forme n'est pas « plus simple » pour autant : `count_ops` compte 5 opérations dans `f` et 7 dans `g`.
- **Ce que `simplify` rend.** `sin(x)**2 + cos(x)**2` donne `1` et `(x**2 - 1)/(x - 1)` donne `x + 1`, mais `sqrt(x**2) - x` et `(x**a)**b - x**(a*b)` restent en place. Ce n'est pas un défaut : sans hypothèse, $x$ peut être négatif ou complexe, et pour un réel $x < 0$, $\sqrt{x^2}$ vaut $-x$. Ce qui manque est une **hypothèse**, pas une transformation. La règle de lecture est asymétrique : si `simplify` rend `0`, l'expression **est** nulle ; si elle rend autre chose, on **ne sait rien**. Une réserve de même nature porte sur le quotient : réduit en `x + 1`, il ne porte plus l'exclusion de $x = 1$, où il n'est pas défini.
- **Fonctions ciblées.** Quand on connaît la famille de l'identité attendue, une fonction **ciblée** fait mieux : elle ne tente qu'une seule transformation, donc elle est rapide et son résultat est prévisible. `cancel` rend `x + 1` pour `(x**3 + 2*x**2 - x - 2)/(x**2 + x - 2)`, et `count_ops` passe de 10 à 1 ; `radsimp` rend `(-1 + sqrt(3))/2` pour `1/(1 + sqrt(3))` ; `sqrtdenest` rend `sqrt(3) + 2` pour `sqrt(4*sqrt(3) + 7)` ; `trigsimp` rend `tan(x)` pour `sin(x)/cos(x)`. Hors de sa famille, une fonction ciblée ne fausse rien, mais ne garantit pas de ne rien toucher : sur le quotient rationnel, `sqrtdenest` l'éclate en une somme de quatre fractions, résultat juste et plus long.
- **`rewrite`.** `rewrite` ne simplifie pas : elle remplace une fonction par une expression construite avec une autre, souvent **plus longue**, pour rendre la suite du calcul possible. `exp(I*x)` devient `I*sin(x) + cos(x)`, `factorial(n)` devient `gamma(n + 1)`, `cos(x)` devient `sin(x + pi/2)`. Quand aucune règle ne relie les deux familles, elle rend l'expression inchangée : `factorial(n).rewrite(sin)` rend `factorial(n)`.
- **Annulation.** $A(x) = \frac{1 - \cos(2x)}{2}$ et $B(x) = \sin^2 x$ sont égales exactement, et ne se valent pas en flottants. Pour $x$ petit, $1 - \cos(2x)$ retranche deux nombres proches et perd des chiffres significatifs. Mesurée contre `sin(x)**2` calculée à 50 chiffres, l'erreur relative de $A$ passe de $1{,}1 \times 10^{-13}$ en $x = 10^{-2}$ à $1{,}1 \times 10^{-1}$ en $x = 10^{-8}$, où il ne reste aucun chiffre fiable ; celle de $B$ reste au plus à $1{,}23 \times 10^{-16}$. `A.rewrite(sin)` rend `1/2 - sin(2*x + pi/2)/2`, qui garde une soustraction de nombres proches : `rewrite` fait ce qu'on lui demande, pas ce dont on a besoin. C'est `trigsimp(A)` qui reconnaît l'identité et rend `sin(x)**2`.
- **L'écriture qui rend un résultat exact.** On veut $\cos(3\theta)$ sachant $\cos\theta = \frac13$. Ni l'appel direct ni `simplify` ne sortent de `cos(3*acos(1/3))`. La formule de l'angle triple change la nature du calcul : `expand_trig(cos(3*theta))` rend `4*cos(theta)**3 - 3*cos(theta)`, la substitution de $\cos\theta$ par un symbole $c$ donne le polynôme `4*c**3 - 3*c`, et l'évaluation en $c = \frac13$ rend le rationnel $-\frac{23}{27}$. Les deux écritures évaluées à 20 chiffres rendent le même développement décimal : l'accord en flottants est une vérification, la valeur exacte vient de la réécriture.

**Exercices.** (1) Pour $d(x) = (x + 1)^4 - (x - 1)^4$, développer, factoriser et lire les racines, puis dire quelle forme répond à « $d$ est-elle impaire ? » et laquelle à « combien a-t-elle de racines réelles ? ». (2) Pour quatre expressions — un quotient rationnel, un radical au dénominateur, un radical imbriqué, une expression trigonométrique — choisir **une** fonction ciblée, l'appliquer, et contrôler le résultat en montrant que la différence se réduit à `0`. (3) Obtenir par `expand_trig` la formule de l'angle triple du sinus, en déduire une valeur exacte, puis composer pour $\cos(6\theta)$.

### Étape 3 — Résolution : solve, solveset, systèmes, conditions d'existence

Le carnet répond à la question que l'étape 2 a laissée ouverte : quand le calcul formel **cherche** une solution, que rend-il exactement, et que faut-il faire de ce qu'il ne rend pas ? Il n'utilise que `sympy` et la bibliothèque standard, tous sur CPU et sans aléa.

- **Résoudre n'est pas prouver.** `solve` cherche les solutions *isolées* d'une égalité donnée : pour `2x + 3 = 11` il rend `[4]`. Pour l'identité `x^2 = x^2`, il rend `[]` — non pas « aucune solution », mais « rien à isoler ». Le retour d'un outil de résolution se lit comme une réponse à une question précise, jamais comme un verdict global.
- **Une solution se vérifie, elle ne se présume pas.** La substitution de la solution dans l'équation d'origine et la mesure de la différence — nulle si la solution convient — sont le contrôle ; `checksol` en est la forme booléenne, et refuse une candidate voisine (`13` contre `11`).
- **Le domaine décide.** `solveset` rend un *ensemble* avec son domaine : `x^2 + 1 = 0` donne `EmptySet` sur les réels et `{-I, I}` sur les complexes, là où `solve` rend `[-I, I]` dans les deux cas.
- **Un `ConditionSet` porte la condition d'existence.** Pour `sin(x) = a`, l'ensemble rendu porte la condition `-1 <= a <= 1` : pour `a = 2`, il est vide. C'est la réponse que `solve` ne sait pas donner.
- **Une formule conditionnelle n'est pas une solution.** `solve(a*x + 1 = 0, x)` rend `[-1/a]` sans dire que la formule n'a de sens que si `a ≠ 0` — et substituting `a = 0` ne donne pas un nombre mais `zoo`.
- **Un système a trois issues.** Une solution isolée (`{x: 6, y: 4}`), une **famille** (`{x: 10 - y}`, la seconde équation étant redondante), ou un néant (`[]`, les deux équations se contredisant). La forme se lit dans le rang des équations, avant la résolution.
- **Un refus explicite vaut mieux qu'un silence.** `solve` lève sur `|x| = 3` ; `solveset` y répond sur les réels mais refuse sur les complexes (la valeur absolue n'a pas d'inverse) ; `solveset` refuse les systèmes.

**Exercices.** (1) Résoudre trois équations et vérifier chaque solution par substitution, puis remplacer une solution par une valeur voisine pour voir `checksol` la refuser, et traiter une équation dont `solve` rend `[]`. (2) Trouver la condition d'existence que la formule rendue par `solve` ne dit pas, en comparant avec l'ensemble et la condition que rend `solveset`. (3) Prédire la forme de la réponse de trois systèmes — isolée, famille ou néant — **avant** de résoudre, puis comparer.

### Étape 5 — Équation différentielle linéaire : forme close, erreur mesurée, preuve formelle

Le carnet met côte à côte trois voies sur un même problème : le calcul exact, la mesure numérique et l'énoncé formel. Il utilise `numpy`, `scipy`, `sympy` et `matplotlib`, tous sur CPU et sans aléa.

L'équation est un refroidissement de Newton à coefficient d'échange modulé périodiquement, $C' = -\kappa(t)\,C$ avec $\kappa(t) = k_0(1 + \varepsilon\cos(\omega t))$ et $C(0) = C_0$. Le problème tient en une ligne et admet une forme close, ce qui en fait un étalon : on peut y poser trois questions d'égale importance — quelle est la solution exacte, que vaut-elle à une tolérance donnée, et que peut-on affirmer sans calculer aucune valeur.

- **Forme close et résidu.** `dsolve` rend le produit de l'exponentielle d'une décroissance régulière en $-k_0 t$ par celle d'une correction périodique portée par $\sin(\omega t)$, d'amplitude $k_0\varepsilon/\omega$ dans l'exposant : la modulation déforme la courbe sans changer le taux de décroissance moyen. Les paramètres restent symboliques, et c'est ce qui permet de vérifier l'égalité pour toutes les valeurs. Le contrôle remplace la candidate dans l'équation et dans la condition initiale : deux résidus exactement nuls. Un contrôle n'a de valeur que s'il sait refuser : on lui soumet le candidat faux $C_0\,e^{-k_0 t}$, la solution non modulée, et son résidu vaut $C_0\,\varepsilon k_0\,e^{-k_0 t}\cos(\omega t)$, exactement le terme de modulation oublié.
- **Ce qui est établi, et ce qui ne l'est pas.** Le calcul exact a établi que *cette expression est une solution*, et non son unicité. La valeur à un instant donné reste à calculer : c'est l'objet de la partie numérique.
- **Mesure de l'écart.** Le cas de base est $k_0 = 1$, $\varepsilon = 0{,}5$, $\omega = 3$, $C_0 = 1$, sur $0 \le t \le 10$. La forme close devient une fonction numérique par `lambdify` et sert de référence. SciPy résout la même équation par `solve_ivp` en méthode `RK45`, un Runge–Kutta adaptatif qui estime son erreur locale et ajuste le pas. Pour `rtol = 1e-6`, l'écart mesuré vaut environ $1{,}4 \times 10^{-5}$ : plus de dix fois la tolérance demandée, parce que `rtol` borne l'erreur de chaque pas et que ces erreurs s'accumulent. Le balayage de `1e-2` à `1e-10`, `atol` restant à `1e-14`, montre que l'écart suit la tolérance — pente proche de $0{,}9$ entre écart et tolérance — tandis que le coût croît d'une centaine à plus de mille sept cents évaluations du second membre. À `rtol = 1e-2`, l'écart atteint près de sept pour cent.
- **Stabilité et précision.** Confié au schéma d'Euler explicite, le même problème révèle ce qui arrive quand le pas est choisi sans contrôle. Le schéma multiplie par $1 - h\lambda$ à chaque pas pour $y' = -\lambda y$, donc ne reste borné que si $h\lambda \le 2$. Deux ruptures se lisent, et de natures différentes : la rupture de précision vient d'abord — dès le pas le plus petit, alors que le schéma est stable, l'écart atteint près de quarante pour cent ; la rupture de stabilité vient ensuite, franche — au-delà du seuil, l'écart saute à plus de mille six cents, et pour un seul pas la solution sort négative alors que toute solution de l'équation reste positive. Le contraste avec RK45, qui choisit à chaque pas le plus grand pas qui tienne la précision demandée, est la morale de la section.
- **Un énoncé Lean de la même classe.** Le dépôt contient des preuves formelles en Lean 4, et l'une d'elles porte sur la classe d'équations du carnet : `meanZero_invariant`, dans `ML/learning_theory_lean/EffectiveTheory/GrokkingLemmas.lean`. Une courbe $\gamma$ suit le flot effectif d'un problème d'apprentissage, et $C(t) = \sum_k \gamma_k(t)$ obéit à $C' = \kappa C$ le long de cette courbe. Sous quatre hypothèses explicites — $\gamma$ suit ce flot, $Z_0(\gamma(t))$ ne s'annule pas, $\kappa$ est continue, et $C(0) = 0$ —, la conclusion porte sur tout temps réel : $C(t) = 0$. La démonstration pose $K(t) = \int_0^t \kappa$ et le facteur intégrant $F = C\,e^{-K}$, montre que $F'$ est nulle, et conclut par un lemme voisin selon lequel une fonction de dérivée nulle est constante. Notre équation a la même structure, à un signe et un coefficient près ; **le théorème n'est donc pas énoncé pour elle**, et le carnet le lit sans l'étendre.
- **La conséquence, confiée au solveur.** Parti de $C_0 = 0$, le solveur rend zéro aux trois tolérances testées, pour un coût identique : cinquante évaluations. Ce n'est pas une performance, mais la linéarité du second membre. Un contre-témoin, une condition initiale de $10^{-3}$, donne une solution non nulle : la mesure distingue bien les deux situations. Le théorème et la mesure disent la même chose, mais pas avec la même portée.
- **Qui établit quoi.** Une table des affirmations nomme, pour chacune, son porteur et ce qui reste hors de sa portée. Trois affirmations restent hors du carnet, et sont nommées pour être opposables : l'unicité de la solution pour $C_0 \ne 0$, une borne d'erreur *a priori* pour le solveur adaptatif, et un lien formel entre le théorème et le code du solveur.

**Exercices.** (1) Retrouver le refroidissement non modulé comme cas particulier $\varepsilon = 0$, le contrôler comme dans le carnet, puis chiffrer l'écart entre les deux modèles. (2) Reprendre la mesure avec `rtol = 1e-8` et deux valeurs de `atol`, `1e-14` puis `1e-2`, et conclure sur la grandeur que chaque tolérance protège : une solution de l'ordre de $10^{-4}$ approchée à $10^{-2}$ près n'est plus approchée du tout. (3) Chercher sur le cas de base le plus grand pas d'Euler donnant un écart sous le pour cent, compter les pas, et comparer aux évaluations que RK45 demande pour un écart comparable — en évitant le piège de conclure du seuil de stabilité.

### Étape 6 — Algèbre linéaire exacte : ce qu'une matrice rend, et ce qui le contrôle

Le carnet change d'échelle : les cinq premières étapes portaient sur une expression, une variable à la fois ; celui-ci manipule des tableaux de coefficients, et les questions deviennent « ce système a-t-il une solution, et combien ? ». Le fil ne change pas — **chaque résultat se contrôle par un second calcul** — mais le second calcul est ici une multiplication : `A · A⁻¹`, `C · v`, `P · D · P⁻¹`, `A · x − b`. Il n'utilise que `sympy` et la bibliothèque standard, sur CPU et sans aléa.

- **Une matrice exacte reste exacte.** Sur `A = [[1, 2, 3], [4, 5, 6], [7, 8, 10]]`, `det` rend `-3`, un `Integer` : un déterminant exact se compare à zéro, il ne se compare pas à une tolérance. `inv` rend des coefficients rationnels (`-2/3`, `11/3`), et `A · A⁻¹` rend l'identité, vérifiée par égalité de matrices. `rref(A)` rend l'identité et trois colonnes pivots : l'élimination et le déterminant disent la même chose, par deux chemins indépendants.
- **Trois canaux pour la singularité.** Sur `B = [[1, 2], [2, 4]]`, le déterminant vaut `0`, le rang `1`, et `inv()` lève `NonInvertibleMatrixError` avec le message « Matrix det == 0; not invertible ». L'erreur n'est pas un accident de l'outil : c'est le déterminant qui parle par un autre canal. Attraper l'exception pour continuer avec une matrice approchée changerait silencieusement de problème.
- **Exact contre flottant, mesuré.** Pour `R` de coefficients `1/3` et `1/6`, `det` rend `1/12` et `R.evalf().det()` rend `0.0833333333333333`. La multiplication par douze sépare les deux objets : la version exacte rend `1` et compare égale à `1` ; la version flottante rend `1.00000000000000` et la comparaison `== 1` vaut **`False`**. Le flottant affiche « 1 » sans être 1.
- **Rang et théorème du rang.** Sur `C` de forme `(3, 3)`, le rang vaut `2`, la `rref` est `[[1, 0, -1], [0, 1, 2], [0, 0, 0]]` et les colonnes pivots sont `(0, 1)` : la troisième colonne, sans pivot, est une combinaison des deux autres. `nullspace` rend une base de dimension `1`, égale à `n − rang = 3 − 2`, et le vecteur `(1, -2, 1)` multiplié par `C` rend le vecteur nul — la dimension annoncée et le vecteur témoin, les deux.
- **Valeurs propres et diagonalisation contrôlée.** Sur `M = [[2, 1], [1, 2]]`, `charpoly` rend `lambda**2 - 4*lambda + 3`, `eigenvals` rend `{3: 1, 1: 1}` et deux vecteurs propres indépendants. `diagonalize` rend `P = [[-1, 1], [1, 1]]` et `D = [[1, 0], [0, 3]]` ; le produit `P · D · P⁻¹` redonne exactement `M`, et Cayley-Hamilton (`M² − 4M + 3I` nulle) se calcule sur le même objet.
- **Une erreur peut être la réponse.** Sur `N = [[1, 1], [0, 1]]`, `charpoly` rend `(λ − 1)²` et `eigenvals` rend `{1: 2}` : la multiplicité algébrique vaut deux. Mais `eigenvects` ne rend qu'un vecteur, `(1, 0)`, et `diagonalize()` lève `MatrixError` — la multiplicité géométrique vaut un. Ce qui reste vrai se calcule : `N² = [[1, 2], [0, 1]]`, `N³ = [[1, 3], [0, 1]]`.
- **Résoudre rend un objet dont le type compte.** `S.solve(b)` rend `(-4, 9/2)` et le résidu `S · x − b` vaut `(0, 0)`. Un système redondant rend une **famille**, `(3 - v, v)`. Un système surdéterminé sans solution exacte rend `EmptySet` : c'est une réponse, pas une erreur d'exécution — on relâche une équation ou l'on change de problème, et les moindres carrés sortent du périmètre exact de la série.

**Exercices.** (1) Calculer un déterminant 3×3 par la règle de Sarrus à la main et le comparer à `det()` sur trois matrices, dont une rationnelle et une singulière. (2) Vérifier le théorème du rang sur trois matrices 4×3 de rangs 3, 2 et 1, en produisant pour chacune la dimension du noyau et le produit nul. (3) Calculer `M**10` par multiplication répétée puis par `P · D¹⁰ · P⁻¹`, et lire dans `D**10` pourquoi les coefficients de `M**10` valent ce qu'ils valent.

### Étapes annoncées

Les étapes 4, 7 et 8 ne sont pas encore écrites. Leurs lignes du tableau donnent l'intention de chacune, rien de plus : `diff`, `integrate`, les limites et les développements en série pour le calcul différentiel ; le passage à une fonction NumPy ou SciPy pour `lambdify` ; la distinction entre ce que SymPy calcule et ce que Lean certifie pour le dialogue avec la preuve. Le lecteur qui veut avancer dès maintenant les aborde par les carnets disponibles et par les séries voisines citées plus bas.

## Approfondissements — la série à côté de Lean

**Licence et recherche.** La série n'a pas encore de compagnon : ses approfondissements sont la frontière qu'elle partage avec la preuve formelle, et les séries qui se servent de ses outils.

### Calculer et certifier

Les deux séries tiennent le calcul exact par deux bouts. **SymPy calcule** : il transforme des expressions et rend un résultat, sans attacher de démonstration à ce résultat. **Lean certifie** : un énoncé y est vrai quand le noyau a vérifié une preuve, sous des hypothèses explicites. Un `simplify` qui rend zéro est un calcul ; c'est un indice sérieux, pas une preuve que deux expressions sont égales sur leur domaine commun. L'étape 2 lit ce que `simplify` rend, et ce qu'un résultat autre que `0` ne dit pas. La dernière étape de la série prend ce dialogue pour objet.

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
- Les pages de SymPy [Simplification](https://docs.sympy.org/latest/tutorial/simplification.html) (`cancel`, `radsimp`, `sqrtdenest`, `trigsimp`) et [Expression Manipulation](https://docs.sympy.org/latest/tutorial/manipulation.html) (`expand`, `factor`, `collect`, `rewrite`), qui prolongent l'étape 2.
- Le fichier Lean cité dans la dernière partie de l'étape 5 : [EffectiveTheory/GrokkingLemmas.lean](../../ML/learning_theory_lean/EffectiveTheory/GrokkingLemmas.lean).

## Licence

**Tous niveaux.** Les notebooks sont distribués sous licence MIT, comme le précise [LICENSE](../../../LICENSE) à la racine du dépôt ; SymPy, NumPy et SciPy gardent la licence de leur projet d'origine.

[↑ SymbolicAI](../README.md) · [Parcours de notebooks](../../README.md) · [Catalogue du dépôt](../../../COURSE_CATALOG.generated.md)
