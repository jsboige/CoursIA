# Applications — des problèmes complets autour du hasard

[↑ Série Probas](../README.md)

Ce dossier réunit des carnets autonomes. Chacun prend un problème entier, le pose, le calcule et dit ce que le calcul établit ; aucun ne suppose les autres. On y rencontre un auditeur qui comprend une exagération, deux observations d'un même phénomène que l'on cherche à comparer, et la géométrie des mesures log-concaves en grande dimension. Deux sous-séries prolongent le dossier : [Marches](Marches/README.md), du retour de Pólya au « problème final » de Watson, et [Percolation](Percolation/README.md), une transition de phase sur réseau, mesurée en Python et formalisée en Lean 4.

Les progressions de la série vivent ailleurs : l'inférence bayésienne en C# dans [Infer](../Infer/README.md), sa contrepartie Python dans [PyMC](../PyMC/README.md), la décision sous incertitude dans [DecisionTheory](../DecisionTheory/README.md). Les carnets d'ici s'adressent à des étudiants de licence avancée et de master qui ont vu les probabilités discrètes et continues. Ils ont un trait commun : une valeur n'y est annoncée qu'après avoir été confrontée à une référence, et un carnet peut conclure qu'il n'a pas obtenu ce qu'il cherchait.

## Comment lire ce README — Découverte

Le principe [« Choisir sa vitesse de lecture »](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture) distingue le parcours principal, les approfondissements et les prolongements de recherche.

- **Vous découvrez** : choisissez une question dans le parcours principal. Les carnets se lisent dans n'importe quel ordre. Pour un départ avec le moins de prérequis, commencez par la sous-série [Marches](Marches/README.md).
- **Vous creusez** : « Approfondissements » décrit la méthode que ces carnets partagent et leurs exercices ; « Sous-séries » présente Marches et Percolation.
- **Vous cherchez la recherche en cours** : « Pour aller plus loin » dit ce que chaque carnet laisse ouvert et où se prolonge sa question.

### Que signifie une expérience qui ne s’est pas terminée ?

Une particule quitte l’origine. Vous la suivez pendant mille pas et ne la voyez pas revenir. Ce relevé suffit pour répondre à la question « est-elle revenue avant le millième pas ? ». Il laisse ouverte celle de son retour futur. Les [marches aléatoires](Marches/README.md) donnent deux raisons très différentes d’observer une attente aussi longue.

Le [premier carnet](Marches/Marches-01-Retour-Polya-Watson-Python.ipynb) demande si le retour aura lieu un jour. Le [second](Marches/Marches-02-TempsRetour-PremierRetour-Python.ipynb) étudie le temps du premier retour. Sur la droite, le retour est presque sûr alors que son temps moyen est infini. La part des trajectoires encore absentes décroît lentement, comme l’inverse de la racine du temps. En dimension trois, une partie des trajectoires ne revient jamais. Une courbe qui devrait garder un plancher ne peut donc pas être ajustée par la même loi décroissant vers zéro.

Relisez la simulation en séparant les chemins déjà revenus de tous ceux qui attendent encore. Calculer une moyenne sur les seuls retours observés favorise les retours rapides. L’identité de renouvellement fournit ici une référence indépendante pour examiner ce biais.

## Parcours principal — Licence avancée et Master

| Question | Notebook | Ce qu'on y apprend | Public | Pour approfondir |
|---|---|---|---|---|
| Comment un auditeur comprend-il une exagération ? | [Pyro_RSA_Hyperbole — Le cadre Rational Speech Act](Pyro_RSA_Hyperbole.ipynb) | Le cadre RSA modélise la conversation comme un raisonnement emboîté : un auditeur littéral, un locuteur qui choisit l'énoncé le plus informatif, un auditeur pragmatique qui raisonne sur ce choix. Premier exemple : devant quatre objets, dire « some » rend improbable l'état où tous sont bleus. C'est l'implicature scalaire. Second exemple : l'hyperbole. L'état joint un prix et un degré d'irritation, et une « question en discussion » dit ce que le locuteur veut transmettre. À l'énoncé « 10000 », l'état de prix 50 avec irritation reçoit une probabilité de `0.1719`, contre `0.0190` sans irritation : l'exagération signale l'affect, pas le prix. Le carnet termine sur le halo pragmatique : « 50 » se lit « environ 50 », « 51 » se lit au plus près. L'inférence est exacte, par énumération des états. | Master : inférence bayésienne, notions de PyTorch. Outils : pyro-ppl, torch, matplotlib. | Exercices : seuil d'inversion de l'implicature selon le prior, seuil de rationalité pour qu'un nombre signale l'irritation, lecture d'un nombre selon la question en discussion, halo au multiple de 100. |
| Que partagent deux observations d'un même phénomène ? | [Quotients, fibres et recollement — ce qui survit à la projection](Quotients-Fibres-Recollement-Python.ipynb) · [jumeau C#](Quotients-Fibres-Recollement-CSharp.ipynb) | Un protocole en quatre temps pour comparer deux représentations autrement que par leur proximité. On construit un couple gaussien de corrélation 0,6, puis on mesure ce qu'il partage : l'information mutuelle estimée vaut `0.2645` nats, pour `0.2231` en théorie. L'écart est une sur-estimation, de signe stable sur huit graines ; la correction de Miller–Madow en prédit la direction, pas l'ampleur. On cherche ensuite un quotient commun : une variable grossière qui rendrait les deux observations presque indépendantes. Le quotient essayé échoue, car l'information conditionnelle monte à `0.4453` nats, soit un rapport de `1.684`. Le quatrième temps, la composition de transports, n'est donc pas tenté, et le carnet l'écrit. | Master : entropie, information mutuelle. Outils : numpy, scipy. | Exercices : couple lié non linéairement, raffinement du quotient, cas à quotient opérationnel. |
| Que devient une mesure log-concave quand la dimension grandit ? | [Probas-KLS-Concentration — trou spectral, constante de Cheeger et thin-shell](Probas-KLS-Concentration.ipynb) | Trois mesures isotropes — gaussienne, cube, simplexe — suivies de la dimension 2 à la dimension 20. La marche hit-and-run, dont le temps d'autocorrélation d'une coordonnée croît avec la dimension : de `3.0` à `123.2` sur le cube, de `3.9` à `386.5` sur le simplexe. La constante de Cheeger, sondée par des demi-espaces : la sonde rend `0.7979` sur la gaussienne, valeur exacte $\sqrt{2/\pi}$, et reste près de $1/\sqrt{3}$ sur le cube à toutes les dimensions. La variance thin-shell, confrontée à ses formules exactes : en dimension 20, `40.09`, `16.01` et `63.68` pour des valeurs exactes de 40, 16 et 63,91. Le carnet dit pourquoi ces mesures ne démontrent pas la conjecture KLS : un balayage de demi-espaces ne détermine pas l'infimum pris sur tous les ensembles. | Master et Recherche : chaînes de Markov, inégalités de concentration, vues dans [PyMC](../PyMC/README.md) et [Infer](../Infer/README.md). Outils : numpy, scipy, matplotlib. | Exercices : sonde direction par direction, estimateur sur un processus à deux modes, effet de l'isotropisation. |
| Que dit une équation dont cinq facteurs sur sept ne sont pas mesurés ? | [Drake-01 — Propager l'incertitude d'un produit de facteurs](Drake-01-Propagation-Incertitude-Python.ipynb) · [jumeau C#](Drake-01-Propagation-Incertitude-CSharp.ipynb) | L'équation de Drake comme produit de sept facteurs, dont cinq reçoivent une plage déclarée. L'incertitude est propagée par trois routes — convolution exacte des densités, un million de tirages Monte-Carlo, approximation normale — dont les quantiles se rejoignent : l'écart maximal sur les quantiles à 5 %, 50 % et 95 %, en log10, vaut `0.0046` entre le Monte-Carlo et la route exacte, et `0.0128` pour l'approximation normale. L'intervalle à 90 % va de `0.0209` à `1.91e+03` civilisations. Le carnet sépare ensuite trois valeurs centrales d'une même distribution : son espérance vaut `119.5` fois sa médiane. Il recalcule enfin la « ligne du pessimisme » des deux sources, `2.5e-24` pour le préprint et `1e-22` pour l'entretien, et mesure ce que leur rapport de 40 change dans la conclusion. | Master : logarithmes, loi de Poisson, simulation. Outils : numpy, scipy. | Exercices : médiane d'un facteur par Monte-Carlo, part de variance d'une plage resserrée, ligne pour un autre recensement d'étoiles. |
| Comment choisir la prochaine expérience quand chaque mesure coûte ? | [BoTorch-01 — Optimisation bayésienne](BoTorch-01-Optimisation-Bayesienne-Python.ipynb) | Un processus gaussien et une acquisition LogEI guident cinq mesures ; la boucle est comparée à une recherche aléatoire de même budget sur douze graines. Le carnet borne la conclusion à cette fonction et à ce protocole. | Licence avancée et Master : espérance, variance et régression ; outils : PyTorch, GPyTorch et BoTorch. | Exercices : choix glouton, objectif à deux bosses et observations bruitées. |

## Approfondissements — Master

### Mesurer contre une référence : la méthode commune

Ces carnets partagent une façon de travailler, qui vaut d'être lue pour elle-même. La sous-série [Marches](Marches/README.md) en pratique deux autres, calculer avant de comparer et faire rejouer un résultat par une route indépendante.

- **Étalonner l'instrument sur un cas connu.** Probas-KLS-Concentration valide chaque sonde avant de s'en servir : un processus AR(1) de trou spectral connu pour le temps d'autocorrélation, la gaussienne pour la constante de Cheeger, trois formules exactes pour la variance thin-shell.
- **Mesurer un signe au lieu de le recopier.** Le carnet des quotients ne reprend pas d'un manuel le sens du biais de son estimateur. Il le calcule, puis le rejoue sur huit tirages : l'écart à la théorie va de `+0.0151` à `+0.0481` nats, toujours du même signe.
- **Dire ce qui n'est pas atteint.** Le carnet des quotients s'arrête avant son dernier temps, et celui de la conjecture KLS borne la portée de ses tables.

### Exercices des carnets

- **Pyro_RSA_Hyperbole** : le poids a priori à partir duquel « some » cesse d'exclure « all », la valeur de rationalité `alpha` à partir de laquelle l'hyperbole signale l'irritation du locuteur, la lecture d'un nombre selon la question qu'il a en tête, l'extension du halo pragmatique à l'arrondi au multiple de 100.
- **Quotients, fibres et recollement** : un couple lié non linéairement où l'ajustement affine échoue, le raffinement du quotient et le démasquage d'un quotient déguisé, la construction du cas où la composition de transports devient mesurable.
- **Probas-KLS-Concentration** : la sonde de demi-espaces sur le simplexe, direction par direction, l'estimateur d'autocorrélation sur un processus à deux modes, la variance thin-shell du cube non isotrope.
- **Drake-01** : la médiane d'un seul facteur, obtenue par Monte-Carlo ; la part de variance de $L$ dans un cas de figure où $f_l$ et $f_i$ sont connus à un ordre de grandeur près ; la ligne du pessimisme recalculée pour un autre recensement d'étoiles.

Les cellules d'exercice s'exécutent sans erreur tant qu'elles ne sont pas complétées.

## Sous-séries — Licence avancée et Master

### Marches — Licence avancée et Master

[Marches](Marches/README.md) suit une seule question, de 1921 à nos jours : la marche revient-elle jamais à son point de départ ? Le théorème de Pólya distingue les dimensions où la réponse est certaine de celles où elle ne l'est pas ; la probabilité de retour exacte de la marche cubique se ramène à une intégrale, celle de Watson. Le premier carnet, [Marches-01](Marches/Marches-01-Retour-Polya-Watson-Python.ipynb), calcule cette intégrale à haute précision avant de la confronter à sa forme fermée, puis traite la marche à trois taux de saut inégaux, le « problème final » de Watson. Sa probabilité de retour, environ 0,3791, est rejouée par une simulation indépendante. Un jumeau en C# reprend le même fil en `double`, sans aucun paquet. Le second, [Marches-02](Marches/Marches-02-TempsRetour-PremierRetour-Python.ipynb), répond à la question suivante : combien de temps attendre ce retour ? Il mesure la queue du premier retour par une série exacte et par cinq graines de simulation, et donne au nombre de visites à l'origine sa loi, géométrique de paramètre $1-R$. L'entrée se lit avec des probabilités et des intégrales ; le second carnet suppose le premier.

### Percolation — Master

[Percolation](Percolation/README.md) garde chaque arête d'un réseau avec une probabilité $p$ et suit la transition qui en résulte : sous un seuil le réseau reste en morceaux, au-dessus une composante géante absorbe l'essentiel des sommets. La sous-série mesure cette transition sur des tores finis, en Python. Elle part du régime supercritique, s'installe au point critique pour en mesurer les exposants, reprend ces mesures à plus grande taille, confronte une loi d'échelle au théorème de *supercritical sharpness*, puis mesure la dimension fractale de l'amas critique. Des carnets Lean 4 l'accompagnent : ils lisent le lake `percolation_lean`, qui prouve sans `sorry` un noyau fini, de la corrélation positive des événements croissants à une inégalité de sharpness finie.

Sa règle est celle du dossier : un tore fini n'est pas le réseau infini de la théorie, chaque mesure est rapportée avec son écart à la valeur de la littérature, et le palier consacré à la sharpness conclut que sa fenêtre de mesure ne retrouve pas la loi visée. L'entrée est [Percolation-01](Percolation/Percolation-01-Supercritique-Python.ipynb), qui se lit sans prérequis de physique statistique. [Marches](Marches/README.md) pose la question voisine par l'autre bout : le retour à l'origine plutôt que la connectivité.

### Choisir le sens de la simulation

Dans [le modèle de Drake](Drake-01-Propagation-Incertitude-Python.ipynb), vous partez des distributions attribuées aux facteurs pour suivre l’incertitude jusqu’au résultat. Deux scénarios peuvent différer par une convention sur une seule entrée. Identifiez-la avant d’interpréter l’écart final.

En [optimisation bayésienne](BoTorch-01-Optimisation-Bayesienne-Python.ipynb), vous choisissez au contraire la prochaine mesure en fonction des précédentes. Avec cinq mesures disponibles, consacrer un essai à une région mal connue coûte une exploitation du meilleur point actuel. Comparez au tirage aléatoire sur les différentes graines et regardez la dispersion avant de conclure.

La [percolation bayésienne](../Probas-Capstone-Percolation-Bayesienne-Python.ipynb) fait travailler ces deux sens ensemble. On peut produire des observations à probabilité fixée, puis masquer ce paramètre et examiner ce que les observations permettent d’en retrouver.

## Installation — pratique, tous niveaux

Les carnets Python du dossier tournent sur le noyau `python3`, sans GPU.

```bash
python -m pip install jupyterlab ipykernel numpy scipy matplotlib mpmath pyro-ppl torch
jupyter lab MyIA.AI.Notebooks/Probas/Applications/Marches/Marches-01-Retour-Polya-Watson-Python.ipynb
```

Le fichier [`requirements.txt`](../requirements.txt) de la série couvre ces dépendances, sauf `mpmath`, que la ligne ci-dessus ajoute pour Marches-01. Le carnet RSA imprime la version de Pyro avec laquelle il a été exécuté, `1.9.1`. Les tirages sont semés, et les carnets qui comparent plusieurs graines les impriment.

Les sous-séries ont des besoins propres : le noyau C# pour Marches (son carnet Python utilise `mpmath`, déjà dans la ligne ci-dessus), `networkx` et Lean 4 pour Percolation. Leur README détaille l'installation.

## Pour aller plus loin — Recherche

**Marches.** Ce que le carnet des marches rapporte sans le refaire — la certification numérique du cas anisotrope — et ce qu'il laisse ouvert sont lus dans le README de la [sous-série](Marches/README.md).

**La conjecture KLS.** Elle compare la constante isopérimétrique prise sur tous les ensembles à celle des seuls demi-espaces. Le carnet ne sonde que des demi-espaces, par Monte-Carlo. Il étalonne ses instruments et montre ce qu'une expérience numérique peut dire, sans prétendre tester la conjecture. Il dérive au passage la variance thin-shell exacte du simplexe isotrope, puis la vérifie à 3 % près sur six dimensions. Le ralentissement de la marche hit-and-run, observé sur une coordonnée, ne donne pas une loi de mélange générale.

**Du quotient au recollement.** Le carnet des quotients n'atteint pas son critère de fond : un défaut de recollement devrait produire un témoin opérationnel, pas un résidu. Il nomme les suites possibles : un quotient à plusieurs dimensions, puis des représentations à valeurs dans un groupe, où la distance entropique de Ruzsa deviendrait applicable. Cette distance est mesurée dans le carnet [ANALYSE-04](../../SymbolicAI/Lean/Analyse/ANALYSE-04-PFR-Primitives-Python.ipynb), dans une autre série.

**Au-delà de l'énumération.** Le carnet RSA calcule par recherche exhaustive, ce qui convient à de petits espaces d'états. Pour un domaine plus grand, il renvoie à l'échantillonnage MCMC et à l'inférence variationnelle. Il indique aussi comment un affect à deux dimensions, valence et intensité, permet de modéliser l'ironie.

**La ligne du pessimisme.** Le carnet Drake-01 recalcule cette ligne sous ses deux lectures : `2.5e-24` dans le préprint de Frank et Sullivan, `1e-22` dans l'entretien d'Adam Frank. L'écart, un rapport de 40, tient à un nombre — `4e+21` planètes habitables d'un côté, `1e+22` de l'autre — et à une convention, le choix $A = 0.01$. Lu comme une probabilité d'être la seule espèce apparue, le seuil du préprint donne plus de 99 chances sur 100, celui de l'entretien 58. Le carnet ne choisit pas entre les deux lignes. Il pose en outre une convention « uniforme en logarithme », que les sources ne valident pas.

**Formalisations Lean.** Les énoncés formels du dossier sont ceux de la sous-série Percolation. Son lake [`percolation_lean`](Percolation/percolation_lean/) reste fini et uniforme : le cas de probabilité $p$ quelconque, la grille infinie et l'existence d'un seuil critique sont hors de sa portée.

## Ressources — tous niveaux

- [Pyro](https://pyro.ai/) : la bibliothèque de programmation probabiliste du carnet RSA.
- Chaque carnet donne sa bibliographie en fin de texte : géométrie des mesures log-concaves pour Probas-KLS-Concentration, pragmatique probabiliste pour Pyro_RSA_Hyperbole. Les sources de la sous-série Marches — Pólya, Watson, Joyce, Glasser et Zucker, Schwartz — sont dans [son README](Marches/README.md).

[↑ Série Probas](../README.md) · [Catalogue du dépôt](../../../COURSE_CATALOG.generated.md)
