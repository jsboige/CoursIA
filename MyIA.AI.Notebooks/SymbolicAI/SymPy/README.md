---
pagetitle: "SymPy — apprendre le calcul formel"
---

# SymPy — deux écritures égales, deux résultats numériques

[↑ IA symbolique](../README.md) · [Parcours des carnets](../../README.md) · [Calcul numérique](../../SciencesCalcul/Physique/Numerique/README.md) · [Preuve en Lean](../Lean/README.md)

Combien vaut $(x-1)^7$ pour $x=1{,}001$ ? De tête, on trouve $10^{-21}$. Le [premier carnet](SymPy-01-Expressions-Symboles-Python.ipynb) développe le polynôme, remplace $x$ par la même valeur en virgule flottante et obtient environ $8{,}88 \times 10^{-15}$. En gardant la parenthèse, il retrouve un résultat voisin de celui du calcul mental. D'où vient cet écart de près de sept ordres de grandeur ?

Dans la somme développée, huit termes se compensent presque parfaitement. Les erreurs d'arrondi de chacun subsistent. Pour séparer l'effet de l'algèbre de celui de l'arrondi, SymPy permet de refaire le calcul en substituant la fraction exacte $1001/1000$. Les deux formes donnent alors le même rationnel.

À travers la série, vous allez choisir la forme qui révèle les racines d'un polynôme, celle qui évite de perdre des chiffres et celle qui met à nu les hypothèses d'un théorème. Il arrive que ce soient trois écritures différentes.

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture). Avec l'algèbre du lycée et quelques lignes de Python, partez de **01**. Pour travailler sur les équations, rapprochez **03** et **06**. Si vous connaissez déjà les dérivées, suivez le trajet de **04** à **05**, puis ouvrez **07** pour voir comment la solution exacte devient une fonction numérique. En **08**, une grille de points entiers donne l'occasion de passer d'un calcul à une preuve.

### Objectifs d'apprentissage

1. **Construire** une expression en maîtrisant les nombres, les symboles et les hypothèses que la bibliothèque reçoit.
2. **Choisir** une transformation adaptée au problème et contrôler son résultat par un calcul indépendant.
3. **Mesurer** ce qui se perd au passage en virgule flottante et formuler les conditions sous lesquelles une conclusion reste valable.

### À quel moment une simplification change-t-elle le problème ?

Écrivez le quotient de `x² − 1` par `x − 1`. La forme `x + 1` est plus commode à évaluer, mais elle possède une valeur en 1, là où le quotient initial n’en avait pas. Notez le domaine sur une ligne séparée. Cette petite précaution vous servira dans toute la série.

[Les expressions et les symboles](SymPy-01-Expressions-Symboles-Python.ipynb) donnent accès à l’arbre que le programme transforme. Ouvrez la [réécriture](SymPy-02-Simplification-Reecriture-Python.ipynb) et comparez développement, factorisation et réduction à un même dénominateur. Pour une identité polynomiale, ramener la différence à sa forme normale suffit. Une expression simplement laissée intacte par `simplify` n’autorise aucune conclusion semblable.

Dans [la résolution](SymPy-03-Resolution-Python.ipynb), remplacez les inconnues par les valeurs proposées dans les équations d’origine. Ce test contrôle les candidats rendus. Pour déceler une famille de solutions perdue lors d’une division, il faut rouvrir le cas où le facteur divisé était nul. Cette distinction entre correction et exhaustivité accompagne ensuite le [calcul différentiel et intégral](SymPy-04-Calcul-Differentiel-Integral-Python.ipynb) et les [équations différentielles](SymPy-05-Equation-Differentielle-Lineaire-Python.ipynb).

## Parcours principal — Licence

### Plan de la série

Le premier carnet se décline en Python et en C#. Les étapes suivantes s'appuient sur les objets de la bibliothèque Python.

| # | Notebook | Ce qu'on y apprend | Public et prérequis | Pour approfondir |
|---|---|---|---|---|
| 01 | [Expressions et symboles](SymPy-01-Expressions-Symboles-Python.ipynb) · [C#](SymPy-01-Expressions-Symboles-CSharp.ipynb) | Construire un rationnel et un arbre d'expression. Prédire quelles substitutions sont possibles. | Algèbre élémentaire | [Qui calcule le tiers ?](#le-tiers-avant-la-somme) |
| 02 | [Simplification et réécriture](SymPy-02-Simplification-Reecriture-Python.ipynb) | Développer, factoriser ou changer de fonctions selon la propriété que l'on veut lire. | Polynômes et trigonométrie | [Une égalité et son domaine](#une-égalité-et-son-domaine) |
| 03 | [Résolution](SymPy-03-Resolution-Python.ipynb) | Lire un ensemble de solutions, une condition sur un paramètre et les cas qu'une formule laisse de côté. | Équations et systèmes | [Le sens d'une réponse vide](#le-sens-dune-réponse-vide) |
| 04 | [Calcul différentiel et intégral](SymPy-04-Calcul-Differentiel-Integral-Python.ipynb) | Vérifier une dérivée par une limite et une primitive par dérivation. Mesurer l'erreur d'une série tronquée. | Dérivation, primitives et séries à une variable | [Un second calcul](#un-second-calcul) |
| 05 | [Équation différentielle linéaire](SymPy-05-Equation-Differentielle-Lineaire-Python.ipynb) | Construire une solution exacte, l'utiliser pour évaluer un solveur et distinguer stabilité et précision. | Équations différentielles du premier ordre | [Un refroidissement modulé](#un-refroidissement-modulé) |
| 06 | [Algèbre linéaire exacte](SymPy-06-Algebre-Lineaire-Exacte-Python.ipynb) | Relier pivots, rang et noyau. Vérifier une diagonalisation et comprendre pourquoi elle peut échouer. | Calcul matriciel | [Une matrice comme témoin](#une-matrice-comme-témoin) |
| 07 | [Du symbole au nombre](SymPy-07-Passage-Au-Numerique-Lambdify-Python.ipynb) | Transformer une expression avec `lambdify` et retrouver les hypothèses qu'un appel numérique devra respecter. | Fonctions Python et NumPy | [Le retour de la racine](#le-retour-de-la-racine) |
| 08 | [Dialogue avec Lean](SymPy-08-Dialogue-Avec-Lean-Python.ipynb) | Conjecturer une formule, chercher le cas oublié, puis lire l'énoncé qui couvre toutes les tailles. | Récurrence et ensembles | [Deux droites dans une grille](#deux-droites-dans-une-grille) |

### Retrouver les détails des huit étapes

Le tableau ci-dessus relie chaque étape à son carnet et à une section de ce README. Pour retrouver les détails du parcours antérieur, ouvrez le carnet indiqué :

1. **Expressions** : nombres exacts, hypothèses, substitutions et arbre dans **01** ; voir aussi [Le tiers avant la somme](#le-tiers-avant-la-somme).
2. **Réécriture** : développement, factorisation, fonctions ciblées et annulation numérique dans **02** ; voir [Une égalité et son domaine](#une-égalité-et-son-domaine).
3. **Résolution** : `solve`, `solveset`, conditions et systèmes dans **03** ; voir [Le sens d'une réponse vide](#le-sens-dune-réponse-vide).
4. **Calcul infinitésimal** : dérivées, intégrales, limites et séries dans **04** ; voir [Un second calcul](#un-second-calcul).
5. **Équation différentielle** : solution exacte, tolérances, stabilité et comparaison Lean dans **05** ; voir [Un refroidissement modulé](#un-refroidissement-modulé) et [Calculer et certifier](#calculer-et-certifier).
6. **Algèbre linéaire** : déterminant, rang, noyau, diagonalisation et systèmes dans **06** ; voir [Une matrice comme témoin](#une-matrice-comme-témoin).
7. **Passage au numérique** : cibles de `lambdify`, domaines, hypothèses et stabilité dans **07** ; voir [Le retour de la racine](#le-retour-de-la-racine).
8. **Dialogue avec Lean** : calcul, conjecture, hypothèses et lecture de la preuve dans **08** ; voir [Deux droites dans une grille](#deux-droites-dans-une-grille).

## Approfondissements — Licence avancée

### Le tiers avant la somme

Dans `x + 1/3`, Python effectue la division avant de rencontrer le symbole `x`. Ce qui paraît être une fraction dans le code est déjà un nombre approché. Avec `sp.Rational(1, 3)`, on conserve le tiers exact jusqu'au moment de demander des décimales par `evalf`. En C#, la division des deux entiers `1 / 3` donne même zéro. Le carnet C# construit son propre petit moteur avec les entiers de précision arbitraire de .NET. On peut y suivre la normalisation d'une fraction et la construction des nœuds de l'arbre. Les transformations plus générales de la suite utilisent SymPy en Python.

**Manipulation.** Dans un noyau Python où SymPy est installé, prédisez les résultats des deux dernières lignes.

```python
import sympy as sp

x, y = sp.symbols("x y")
r = x + 2*y
echange = [(x, y), (y, x)]
print(r.subs(echange))
print(r.subs(echange, simultaneous=True))
```

Le premier remplacement donne $3y$. Le second transforme cette expression en $3x$. La substitution simultanée donne au contraire $2x+y$. Pour comprendre ce que `subs` peut retrouver, inspectez `sp.srepr(r)`, puis `r.func` et `r.args`. Un regroupement évident sur le papier peut manquer dans l'arbre. Essayez de remplacer $x+y$ dans $2x+2y$ avant et après factorisation.

Une substitution qui ne trouve pas son motif peut laisser l'expression inchangée sans avertissement. Contrairement à `subs`, `xreplace` remplace les nœuds exacts sans reconnaissance algébrique. Pour une intégrale définie, `free_symbols` exclut la variable muette d'intégration, tandis que `atoms(sp.Symbol)` recense aussi les symboles liés.

Les hypothèses participent à l'identité d'un symbole : deux symboles affichés sous le même nom mais créés avec des hypothèses différentes ne sont pas nécessairement égaux. Une propriété comme `is_positive` peut répondre `True`, `False` ou `None` : ce dernier résultat signifie que SymPy ne sait pas conclure.

### Une égalité et son domaine

Dans **02**, $x^4-5x^2+4$ laisse voir immédiatement sa valeur en zéro. Le produit $(x-2)(x-1)(x+1)(x+2)$ livre ses racines. `==` distingue les deux arbres. En développant leur différence avec `expand`, on obtient le polynôme nul. La comparaison structurelle et le calcul algébrique ont répondu à deux questions différentes.

Si `simplify` ne réduit pas la différence de deux expressions à zéro, cela ne prouve pas qu'elles diffèrent : la simplification peut simplement ne pas aboutir.

La transformation dépend aussi du domaine. Sur les rationnels, `factor` laisse $x^2-2$ intact. En autorisant √2 dans les coefficients, on obtient deux facteurs linéaires. À l'inverse, réduire $(x^2-1)/(x-1)$ à $x+1$ fait disparaître de l'écriture l'interdiction de substituer $x=1$. Conservez cette exclusion avec le résultat.

| Ce que vous cherchez | Opération à essayer | Contrôle |
|---|---|---|
| Un coefficient ou une racine | `expand`, `collect`, `factor` | Développer la différence des polynômes. |
| Une fraction réduite ou un radical plus lisible | `cancel`, `radsimp`, `sqrtdenest` | Relever les dénominateurs et les hypothèses de signe. |
| Une autre écriture trigonométrique | `trigsimp`, `expand_trig`, `rewrite` | Comparer les formes près d'une annulation. |

Par exemple, $(1-\cos(2x))/2$ et $\sin^2 x$ coïncident. Quand $x$ devient très petit, la première expression soustrait deux nombres presque égaux. On retrouve le problème du polynôme d'ouverture. Une réécriture mécanique en sinus peut conserver cette soustraction. L'identité reconnue par `trigsimp` l'élimine.

### Le sens d'une réponse vide

Le carnet **03** soumet à `solve` une identité vraie pour toute valeur de l'inconnue. La liste rendue est vide. Il n'y a aucune valeur isolée à extraire. Quand on interroge `solveset` sur $x^2+1=0$ dans les réels, `EmptySet` signifie cette fois qu'aucun réel ne convient. Dans les complexes, la réponse contient $i$ et $-i$.

Pour $\sin x=a$ sur les réels, cherchez dans le `ConditionSet` la condition $-1\leq a\leq1$. Pour $ax+1=0$, la formule $-1/a$ impose de traiter $a=0$ séparément. Dans les deux cas, revenez à l'équation de départ et testez une valeur frontière. La fonction `checksol` permet aussi de vérifier une solution proposée et une candidate voisine.

Les solveurs ont aussi leurs limites : dans l'exemple du carnet, `solve` refuse l'équation avec valeur absolue, tandis que `solveset` la traite sur les réels mais pas sur les complexes ; `solveset` ne traite pas les systèmes.

### Un second calcul

**04** retrouve la dérivée de $\sin(x^2)$ par deux voies. La règle de la chaîne donne $2x\cos(x^2)$ et la limite du taux d'accroissement confirme l'expression. Pour une intégrale, on peut parcourir le chemin inverse. La dérivée de $-(x+1)e^{-x}$ donne bien $xe^{-x}$, dont l'intégrale sur $[0,1]$ vaut $1-2/e$.

Pour une intégrale dont la borne dépend de $x$, distinguez la variable d'intégration de cette borne : `integrate(sin(t), (t, 0, x))` permet de dériver le résultat par rapport à $x$ sans ambiguïté.

Le type du résultat renseigne sur ce que le calcul a accompli. Une primitive de $e^{-x^2}$ fait intervenir la fonction d'erreur `erf`. Pour $e^{\sin x}$, le carnet obtient un objet `Integral` encore à évaluer. Avec une série, c'est le terme `O(...)` qui garde la trace de ce que l'on néglige. À $x=1$, l'erreur des polynômes de Taylor du sinus descend d'environ $8{,}14\times10^{-3}$ au degré trois à $2{,}49\times10^{-8}$ au degré neuf. Que vaut ce gain si l'on s'éloigne du point de développement ?

Pour une limite, la direction compte aussi : $1/x$ tend vers $+\infty$ à droite de zéro et vers $-\infty$ à gauche ; il n'a donc pas de limite bilatérale en zéro.

### Un refroidissement modulé

Le taux de perte de chaleur varie au cours du temps. Avec une pulsation $\omega$ non nulle, **05** demande à `dsolve` de résoudre

$$
C'(t)=-k_0(1+\varepsilon\cos(\omega t))\,C(t),\qquad C(0)=C_0.
$$

La solution proposée est $C(t)=C_0\exp(-k_0(t+\varepsilon\sin(\omega t)/\omega))$. Remplacez $C$ et sa dérivée dans l'équation. L'écart entre les deux membres s'annule, et la condition initiale est satisfaite. Retirez maintenant la modulation de l'exposant. La condition initiale tient encore, mais le résidu contient précisément le terme en cosinus oublié. Ce contre-exemple montre pourquoi il faut effectuer les deux contrôles.

Pour $k_0=C_0=1$, $\varepsilon=0{,}5$ et $\omega=3$, la formule donne une référence sur l'intervalle de 0 à 10. Le carnet mesure l'écart de la méthode adaptative RK45 aux 2 001 instants de la grille. La tolérance absolue reste fixée à $10^{-14}$.

| Tolérance relative demandée | Écart relatif maximal mesuré | Évaluations du second membre |
|---|---:|---:|
| `1e-2` | `6,888 × 10⁻²` | 98 |
| `1e-6` | `1,372 × 10⁻⁵` | 380 |
| `1e-10` | `2,297 × 10⁻⁹` | 1 700 |

Pourquoi l'écart peut-il dépasser la tolérance ? Le solveur ajuste son pas en fonction d'une estimation locale de l'erreur. Le tableau compare la trajectoire accumulée à la solution exacte. Les erreurs de chaque pas se cumulent d'un bout à l'autre de l'intervalle, et aucune ligne du tableau ne descend sous la tolérance demandée.

Pour distinguer les deux tolérances, comparez aussi les résultats avec `atol=1e-14` puis `atol=1e-2` : près de zéro, une tolérance absolue grande devant la solution peut dominer le contrôle relatif.

**Exercice.** Sur le cas plus raide du carnet, étudiez le schéma d'Euler explicite. Pour $y'=-\lambda y$ avec $\lambda>0$, chaque pas multiplie la valeur précédente par $1-h\lambda$. Pour quelles valeurs de $h$ ce facteur reste-t-il entre −1 et 1 ? Parmi ces pas, lesquels préservent aussi la positivité ? Revenez enfin au coefficient modulé du cas de base. Sur l'intervalle de 0 à 10, cherchez le plus grand pas testé qui maintient l'écart relatif maximal à la solution exacte sous un pour cent. Vous venez de poser trois exigences différentes. Dans le cas raide mesuré par le carnet, la précision se dégrade avant la rupture de stabilité : être stable ne garantit donc pas un résultat précis. Comparez enfin le nombre de pas d'Euler aux évaluations de RK45 pour un écart comparable.

### Une matrice comme témoin

En **06**, le déterminant de la première matrice vaut exactement $-3$. Son inverse contient des rationnels. Pour le contrôler, multipliez les deux matrices et retrouvez l'identité. Quand l'inversion échoue sur une autre matrice, examinez les pivots de `rref` et cherchez avec `nullspace` un vecteur non nul que la matrice envoie sur zéro. Un tel vecteur suffit à exclure l'existence d'un inverse.

Une valeur propre double fournit-elle deux directions indépendantes ? Le bloc de Jordan du carnet n'en donne qu'une. On comprend alors pourquoi `diagonalize` échoue. Pour la matrice symétrique étudiée juste avant, reconstituez au contraire $M$ par $PDP^{-1}$ et contrôlez que $M^2-4M+3I$ est nulle. L'exercice sur $M^{10}$ donne une raison pratique de chercher cette base.

Pour les systèmes, la question de **03** revient avec le rang. `linsolve` décrit toute une famille par $(3-v,v)$ lorsque la seconde contrainte répète la première. Si les équations se contredisent, il rend `EmptySet`. Chercher alors la meilleure approximation aux moindres carrés changerait le critère de réussite.

### Le retour de la racine

Déclarez $x$ réel. SymPy réduit `sqrt(x**2)` à $|x|$. Déclarez-le positif et il reste $x$. La fonction numérique obtenue avec `lambdify` en **07** reçoit donc l'expression déjà simplifiée. Appelez-la avec $-2$ et elle rend $-2$. L'hypothèse qui autorisait le calcul est devenue une condition à contrôler à l'entrée de la fonction.

La cible choisie a aussi son importance. Un même nom dans le code généré peut désigner des fonctions différentes. Lisez `f.__globals__`, puis comparez `log(-1)`. La bibliothèque `math` signale une erreur de domaine. Sur une entrée réelle, NumPy renvoie `nan` avec un avertissement. En calcul symbolique complexe, SymPy donne $i\pi$. Une fonction par morceaux peut même déclencher un avertissement pour une branche écartée, car le calcul vectorisé évalue ses arguments avant de sélectionner les valeurs.

Les types d'entrée comptent également : dans l'exemple du carnet avec un rationnel SymPy, la cible NumPy lève une `TypeError`, tandis que `mpmath` fournit un nombre à précision arbitraire et la cible SymPy conserve une expression exacte. NumPy accepte aussi un tableau d'entrées dans cet exemple, contrairement aux cibles `math` et `sympy` : choisir une cible implique donc de vérifier son contrat de types et sa vectorisation.

Une fonction symbolique inconnue peut aussi être acceptée par `lambdify` à la construction puis provoquer un `NameError` à l'appel ; l'argument `modules` permet de fournir son implémentation. Pour une dérivée approchée par différence finie, diminuer indéfiniment le pas n'améliore pas toujours le résultat : l'annulation finit par amplifier l'arrondi. Le carnet compare cette approximation à la dérivée exacte compilée.

Dernier essai numérique. La petite racine de $x^2-bx+1=0$ pour $b=10^8$ est proche de $10^{-8}$. La formule usuelle soustrait deux nombres voisins et donne ici une erreur relative d'environ 25 %. Multipliez par la quantité conjuguée pour obtenir $2/(b+(b^2-4)^{1/2})$. L'erreur affichée tombe à zéro à la précision de la comparaison. L'expression exacte permet encore de lire une correction de l'ordre de $10^{-24}$.

### Deux droites dans une grille

En **08**, on cherche les points entiers du carré $[-s,s]^2$ qui vérifient $uv+u^2=0$. En résolvant pour $v$, le carnet obtient $v=-u$. Que se passe-t-il quand $u=0$ ? La factorisation $u(u+v)$ révèle la seconde droite. Chacune apporte $2s+1$ points. L'origine a été comptée deux fois. Il reste donc $4s+1$ points.

Avant ce dénombrement, le carnet distingue les deux obligations d'une récurrence : la base, vérifiée par substitution, et le pas, ramené à une identité polynomiale. Tester plusieurs cas ne remplace ni l'une ni l'autre. Il montre aussi pourquoi les hypothèses comptent : pour $x=y=-1$, l'identité $\log(x)+\log(y)=\log(xy)$ échoue avec la branche complexe principale ; la positivité permet de l'appliquer dans le cadre réel étudié.

On peut tester cette formule pour plusieurs tailles, la déduire du dénombrement, puis chercher le même énoncé dans [le fichier Lean de géométrie](../../SciencesCalcul/Mathematiques/Geometry/geometry_lean/Geometry/FromFigureToEquation.lean). Le théorème `zeros_grid_count` porte sur tout entier naturel $s$. Le carnet lit le fichier et le [manifeste de vérification](../../../scripts/lean/ci_lakes.json). La compilation du projet Lean est une opération distincte.

**Exercice.** Le polynôme $n^2+n+41$ produit des nombres premiers pour les entiers de zéro à trente-neuf. À quarante, il donne $41^2$. Remplacez 41 par un nombre premier $p$ et expliquez pourquoi $p-1$ est toujours un bon candidat pour mettre à l'épreuve une conjecture de ce type.

### Du résultat exact à deux usages différents

Dans [l’algèbre linéaire exacte](SymPy-06-Algebre-Lineaire-Exacte-Python.ipynb), gardez le paramètre dont dépend une matrice et cherchez les valeurs où son rang change. Le [passage au numérique](SymPy-07-Passage-Au-Numerique-Lambdify-Python.ipynb) permet d’évaluer rapidement la formule autour de ces valeurs. Près d’une singularité, comparez le résultat numérique à une substitution exacte avant d’attribuer l’écart à la théorie.

Le [dialogue avec Lean](SymPy-08-Dialogue-Avec-Lean-Python.ipynb) part dans l’autre direction. Le calcul sur des grilles suggère une régularité. Le travail de preuve commence quand vous écrivez les quantificateurs, les domaines et les cas limites qui manquent encore à cette observation. Dans le rapprochement entre `solve` et `diophantine`, retrouvez en particulier la branche singulière et expliquez pourquoi la vérification des solutions déjà trouvées ne suffisait pas à la découvrir.

## Installation — pratique, tous niveaux

Les carnets Python s'exécutent sur CPU. Les étapes ne comportent pas de tirage aléatoire : à environnement et données inchangés, deux exécutions doivent redonner les mêmes résultats. Depuis la racine du dépôt, dans un terminal Bash, créez un environnement et enregistrez son noyau. La liste nomme explicitement `mpmath`, utilisée dans la comparaison des cibles numériques du carnet 07 ; l'ancienne commande ne la nommait pas.

```bash
python -m venv .venv-sympy   # python3 si la commande python n'existe pas
source .venv-sympy/bin/activate
python -m pip install jupyterlab ipykernel numpy scipy sympy matplotlib mpmath
python -m ipykernel install --user --name coursia-sympy --display-name "Python — SymPy"
jupyter lab MyIA.AI.Notebooks/SymbolicAI/SymPy/
```

Sous PowerShell, utilisez `.\.venv-sympy\Scripts\Activate.ps1` pour l'activation. Sélectionnez **Python — SymPy** dans Jupyter. Conservez l'arborescence du dépôt pour les lectures de fichiers de **08**. La version C# de **01** utilise le noyau .NET Interactive et la bibliothèque standard de .NET. Sa sortie indique .NET 10. Les cellules d'exercice à compléter restent des invitations à essayer le calcul vous-même.

## Pour aller plus loin — recherche

### Calculer et certifier

La substitution de **05** établit que l'expression proposée satisfait l'équation. Comment exclure une autre trajectoire de même valeur initiale ? Pour une équation $y'=a(t)y$ à coefficient continu, le produit de $y(t)$ par $\exp(-\int_0^t a(r)\,dr)$ a une dérivée nulle. Sa valeur est donc fixée par $y(0)$. C'est l'argument que formalise `linearODE_closed_form` dans [GrokkingLemmas.lean](../../ML/learning_theory_lean/EffectiveTheory/GrokkingLemmas.lean). Pour le refroidissement, prenez $a(t)=-k_0(1+\varepsilon\cos(\omega t))$.

Dans le même fichier, `meanZero_invariant` étudie une somme initialement nulle le long d'un flot d'apprentissage. Ses hypothèses comprennent le suivi du flot, la non-annulation de $Z_0$, la continuité du coefficient et la condition initiale nulle. On peut comparer sa conclusion à l'essai numérique de **05** avec $C_0=0$, puis au contre-témoin $C_0=10^{-3}$, qui donne une solution non nulle. Cette comparaison ne certifie pas le solveur : pour contrôler son code ou borner son erreur numérique, il faudrait encore relier ses opérations à l'équation continue.

## Ressources

- Le [tutoriel SymPy](https://docs.sympy.org/latest/tutorial/) et les [pièges courants](https://docs.sympy.org/latest/explanation/gotchas.html) prolongent le travail sur les symboles, les égalités et les rationnels.
- Les pages sur la [simplification](https://docs.sympy.org/latest/tutorial/simplification.html) et la [manipulation des expressions](https://docs.sympy.org/latest/tutorial/manipulation.html) détaillent les transformations de **02**.
- La [documentation de `solve_ivp`](https://docs.scipy.org/doc/scipy/reference/generated/scipy.integrate.solve_ivp.html) précise le rôle des tolérances de **05**. Les [méthodes numériques en physique](../../SciencesCalcul/Physique/Numerique/README.md) étendent la comparaison à des lois de conservation.
- Les [preuves en théorie de l'apprentissage](../../ML/learning_theory_lean/README.md) et les [applications en sciences](../../SciencesCalcul/README.md) permettent de poursuivre sur d'autres modèles. Le dépôt réunit aussi les séries [Search](../../Search/README.md), [ML](../../ML/README.md) et [Probas](../../Probas/README.md).

## Licence

Les carnets suivent la [licence MIT du dépôt](../../../LICENSE). Les bibliothèques conservent leurs licences respectives.

[↑ IA symbolique](../README.md) · [Parcours des carnets](../../README.md) · [Catalogue du dépôt](../../../COURSE_CATALOG.generated.md)
