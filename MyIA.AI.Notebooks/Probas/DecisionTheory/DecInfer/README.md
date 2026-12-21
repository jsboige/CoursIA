# DecInfer — Que vaut la possibilité de changer d’avis ?

[↑ Théorie de la décision](../README.md) · [Inférence avec Infer.NET](../../Infer/README.md) · [Décider avec PyMC](../DecPyMC/README.md)

On vous propose 200 000 € pour des droits de forage. Vous pouvez les vendre, forer à vos frais ou dépenser 50 000 € pour une étude sismique avant de choisir. Même un résultat favorable laisse environ une chance sur trois de forer à perte. Vaut-il la peine de payer pour une réponse aussi incertaine ?

Une façon de le savoir consiste à écrire deux phrases avant de commander l’étude. **Que ferez-vous si le signal est positif ? Et s’il est négatif ?** Si vous vendez dans les deux cas, apprendre quelque chose sur le sous-sol ne vous rapporte rien dans cette transaction. Si la réponse change votre décision, on peut commencer à chiffrer ce qu’elle vaut.

Dans DecInfer, vous construirez ce raisonnement en C#. Vous apprendrez à traduire une préférence en utilité, à faire réviser une probabilité par **Infer.NET** et à combiner les deux pour choisir une action. À la fin du parcours, une difficulté supplémentaire apparaît. Essayer une solution aujourd’hui peut être le seul moyen de savoir ce qu’elle rapportera demain.

La série s’adresse aux étudiants de licence avancée et de master à l’aise avec les probabilités conditionnelles, l’espérance et les bases du C#. Les [réseaux bayésiens d’Infer-04](../../Infer/Infer-04-Bayesian-Networks.ipynb) préparent la lecture des modèles. Les préférences et la théorie de la décision sont introduites dès la première expérience. Les cas médicaux, industriels et financiers sont des simulations dont vous pouvez modifier les hypothèses.

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture).

- **Vous découvrez la décision sous incertitude.** Suivez le [parcours principal](#parcours-principal--licence-avancée-et-master). Pour retrouver le forage, faites une halte en 04 et 05.
- **Vous voulez refaire un calcul.** Les [approfondissements](#approfondissements--master-et-recherche) montrent où interviennent les probabilités, les préférences et le coût de l’information. Les compagnons Lean se lisent séparément.
- **Vous cherchez une question ouverte.** Consultez les [formalisations Lean](#formalisations-lean) pour situer la frontière des preuves, puis examinez ce qui change face à un autre décideur.

## Parcours principal — Licence avancée et Master

| # | Notebook | Ce qu'on y apprend | Public | Pour approfondir |
|---|---|---|---|---|
| 01 | [Fondements de l’utilité](DecInfer-01-Utility-Foundations-CSharp.ipynb) | Passer d’une préférence entre loteries à une décision après un test. | Licence avancée | [01b](#représenter-les-préférences) · [01c](#fixer-le-prix-dun-pari) |
| 02 | [Utilité de l’argent](DecInfer-02-Utility-Money-CSharp.ipynb) | Calculer la somme certaine qui ferait renoncer à un gain aléatoire. | Licence avancée | [Prime de risque](#autour-de-02--le-prix-du-risque) |
| 03 | [Utilité multi-attributs](DecInfer-03-Multi-Attribute-CSharp.ipynb) | Pondérer plusieurs critères et repérer le poids qui fait basculer le choix. | Licence avancée | [Échelles et poids](#autour-de-03--comparer-des-améliorations) |
| 04 | [Réseaux de décision](DecInfer-04-Decision-Networks-CSharp.ipynb) | Distinguer une action d’une politique qui associe une action à chaque information disponible. | Licence avancée et master | [Ordre des observations](#autour-de-04--observer-avant-de-choisir) |
| 05 | [Valeur de l’information](DecInfer-05-Value-Information-CSharp.ipynb) | Fixer le prix maximal d’une étude et déduire le gain net de la décision de la commander. | Master | [Le forage](#autour-de-05--le-contrat-de-forage) |
| 06 | [Systèmes experts et décision robuste](DecInfer-06-Expert-Systems-CSharp.ipynb) | Combiner des indices puis choisir une règle quand les probabilités sont discutables. | Master | [Trois placements](#autour-de-06--trois-manières-de-choisir) |
| 07 | [Décisions séquentielles](DecInfer-07-Sequential.ipynb) | Calculer une politique, explorer plusieurs options et maintenir une croyance sur un état caché. | Master | [07b](#actualiser-les-récompenses) |
| 08 | [Échantillonnage de Thompson](DecInfer-08-Thompson-Sampling.ipynb) | Apprendre le taux de succès de chaque option au fil des choix et estimer laquelle est la meilleure. | Master | [Regret et identification](#autour-de-08--apprendre-en-choisissant) |

## Approfondissements — Master et Recherche

### Autour de 01 — La décision après le test

Dans le modèle de 01, un premier test positif porte à 65,9 % la probabilité d’une maladie. Il faut encore évaluer les conséquences de chaque action. Si la personne est malade, traiter vaut 80 points et s’abstenir en vaut zéro. Si elle est en bonne santé, traiter vaut 60 points et s’abstenir en vaut 100. En pondérant chaque conséquence par sa probabilité, on obtient 73,2 points pour le traitement et 34,1 pour l’abstention.

Changez maintenant les conséquences d’un traitement inutile. Vous pouvez inverser la décision en gardant exactement la même probabilité. Puis rendez possible un second examen. Dans l’exercice résolu, la probabilité après IRM peut monter à 94,8 % ou redescendre à 9,7 %. Cette information change l’action dans une branche de l’arbre. Pourtant le coût attribué à l’examen, 500 points sur une échelle d’utilités allant de 0 à 100, absorbe largement le bénéfice espéré. Le forage donnera un exemple où payer pour en savoir plus devient avantageux.

#### Représenter les préférences

[01b · Utilité espérée en Lean](DecInfer-01b-ExpectedUtility-Lean.ipynb) demande de savoir lire une définition et les hypothèses d’un théorème en Lean 4. Une loterie est décrite sur un ensemble fini d’issues. Quand la préférence est représentée par l’espérance d’une utilité, on peut en déduire complétude, transitivité, continuité et indépendance. Ce dernier axiome dit que mélanger chacune de deux loteries à une même troisième, dans la même proportion positive, préserve leur ordre.

Le sens de l’implication compte. Pourrait-on partir de ces quatre axiomes et retrouver une fonction d’utilité ? Cette existence reste à établir dans le projet. Un autre résultat montre qu’en remplaçant $u$ par $a u + b$ avec $a > 0$, on conserve les préférences. La question de savoir si toutes les représentations s’obtiennent ainsi demande encore un argument d’unicité.

#### Fixer le prix d’un pari

[01c · Cohérence en Lean](DecInfer-01c-Coherence-Lean.ipynb) suppose les opérations sur les ensembles finis. Un ticket rapporte une unité si un événement se produit. Un parieur qui annonce un prix doit accepter aussi bien d’acheter que de vendre à ce prix. Que peut lui proposer une contrepartie si le prix de l’union de deux événements et celui de leur intersection ne se compensent pas comme le prévoit la formule d’inclusion-exclusion ?

Avec quatre tickets, la contrepartie peut alors construire un portefeuille qui fait perdre le parieur dans tous les cas, un *Dutch book*. Limiter l’échange à un seul ticket change ce qu’on peut en déduire. Sur un univers fini non vide, il suffit alors de respecter les bornes entre zéro et un et les valeurs imposées aux événements impossible et certain. La [lecture actuarielle](../Actuariat/README.md) pose la même question du côté de l’assureur qui affiche un tarif.

### Autour de 02 — Le prix du risque

Choisissez entre une richesse finale certaine et une loterie qui donne 15 000 € avec probabilité 0,6 et 7 000 € sinon. Son espérance est de 11 800 €. Pour une utilité logarithmique, la somme certaine équivalente est la moyenne géométrique pondérée des deux richesses, environ 11 058 €. La différence de **742 €** mesure ce que le décideur accepterait de sacrifier en moyenne pour éliminer le risque.

![À gauche et au centre, la racine carrée et le logarithme s’aplatissent quand la richesse augmente. À droite, l’utilité linéaire conserve sa pente.](../../assets/readme/probas-utility-functions.png)

Sur les courbes concaves, perdre un euro au niveau de richesse le plus bas pèse davantage que gagner un euro au niveau le plus élevé. Comparez les pentes au sein de chaque courbe. Le niveau d’une courbe par rapport à une autre dépend de l’échelle choisie. Cette illustration accompagne aussi la lecture de [DecPyMC-02](../DecPyMC/DecPyMC-02-Utility-Money-Python.ipynb).

Avec des notions de dérivation, distinguez l’aversion absolue constante (CARA) de l’aversion relative constante (CRRA). Dans la seconde famille, porter le coefficient de 1 à 2 fait passer la prime de 742 à 1 506 €. Revenez ensuite au jeu de Saint-Pétersbourg. Les gains très rares rendent la moyenne simulée instable tandis que l’équivalent certain sous utilité logarithmique reste proche de 4 €. Les choix du paradoxe d’Allais permettent enfin de discuter la pertinence de l’axiome d’indépendance pour décrire des préférences observées.

### Autour de 03 — Comparer des améliorations

Pour choisir une voiture, demander quel critère est le plus important ne suffit guère. Préféreriez-vous porter le confort de sa pire à sa meilleure valeur, ou faire le même trajet sur l’échelle du prix ? C’est ce que comparent les *swing weights*. Changer les bornes de l’échelle peut donc changer le poids que vous lui accordez.

Avec les poids initiaux de 35, 30, 20 et 15 % pour le prix, la sécurité, la consommation et le confort, l’hybride arrive en tête avec 0,768. Le carnet examine les conditions qui justifient d’additionner les contributions, puis introduit une forme multiplicative pour rendre compte des interactions. Appliquez la méthode SMART au choix d’une carrière. Faites varier le poids du salaire jusqu’à changer le premier du classement. Dans l’expérience inverse, où l’on tente d’apprendre les poids à partir de cinq choix, demandez-vous combien de profils auraient pu donner les mêmes réponses.

### Autour de 04 — Observer avant de choisir

Un réseau de décision fait apparaître trois objets sur un même dessin. Les variables incertaines décrivent ce qui peut arriver. Les décisions décrivent ce que vous contrôlez. Les utilités attachent une valeur aux conséquences. Un arc qui entre dans un nœud de décision précise ce que vous aurez appris au moment d’agir. Avancez ou retardez la date à laquelle arrive un résultat. Le même test peut devenir inutile si l’action est déjà engagée.

Dans le premier réseau médical de 04, la probabilité initiale de maladie est de 10 %. Le test sera positif dans 18,5 % des cas. S’il l’est, la probabilité de maladie passe à 51,4 %. Sinon, elle tombe à 0,6 %. La politique retenue consiste à traiter après un résultat positif et à s’abstenir après un résultat négatif. Le modèle compilé plus loin dans le carnet utilise d’autres paramètres et donne respectivement 57,5 % et 1,6 %. Repérez les hypothèses qui changent avant de comparer ces sorties à celles de 01.

Pour décider aujourd’hui de faire un test, on commence ainsi par résoudre les décisions que l’on prendra demain. Cette induction à rebours s’applique aussi au lancement d’un produit. Avant de déduire le coût de l’étude, le profit espéré passe de 80 000 à 104 000 € quand on peut conditionner le lancement au résultat d’une étude de marché. À quel prix signeriez-vous le contrat ?

### Autour de 05 — Le contrat de forage

Reprenons les droits de forage. La probabilité initiale de trouver du pétrole est de 30 %. Un forage réussi rapporte 1 500 000 € après frais. En cas d’échec, les 500 000 € dépensés sont perdus. L’espérance du forage vaut donc 100 000 €. La vente certaine à 200 000 € est le meilleur choix immédiat. C’est à elle qu’il faut comparer toute proposition d’étude.

| Information disponible | Décision prévue | Profit espéré avant frais d’information |
|---|---|---:|
| Aucune étude | Vendre les droits | 200 000 € |
| Signal sismique | Forer si le signal est positif, vendre sinon | 453 000 € |
| Présence ou absence de pétrole connue avec certitude | Forer en présence de pétrole, vendre sinon | 590 000 € |

Le signal est positif sur 90 % des terrains qui contiennent du pétrole et sur 20 % de ceux qui n’en contiennent pas. Il sera donc positif dans 41 % des cas. Dans cette branche, la probabilité de trouver du pétrole atteint 65,9 % et forer vaut en moyenne 817 073 €. Dans l’autre branche, la probabilité tombe à 5,1 % et on vend les droits.

```mermaid
flowchart LR
    A["Commander l’étude"] --> B["Signal positif · 41 %"]
    A --> C["Signal négatif · 59 %"]
    B --> D["Forer · 817 073 € en moyenne"]
    C --> E["Vendre · 200 000 €"]
```

En pondérant ces deux montants, on retrouve les 453 000 € du tableau. La **valeur de l’information du test** (EVSI) est le supplément de 253 000 € par rapport à la vente immédiate. Après paiement des 50 000 € de l’étude, le profit espéré s’établit à 403 000 €, soit un **gain net de 203 000 €**. La valeur de l’information parfaite (EVPI) plafonne ce qu’un renseignement pourrait rapporter à 390 000 €. Le test en capte environ 65 % avant frais.

Il est tentant de retenir le test qui s’approche le plus de ce plafond. Dans le diagnostic à trois états de 05, l’IRM en atteint 77 % et le test rapide seulement 44 %. Après déduction des coûts, la première fait perdre 227 € en espérance et le second apporte 105 €. Pour transposer ce calcul à une décision de souscription, poursuivez avec [Actuariat-05](../Actuariat/Actuariat-05-Valeur-Info-Souscription-Python.ipynb).

### Autour de 06 — Trois manières de choisir

Dans le système expert de 06, plusieurs indices alimentent un diagnostic probabiliste. Pour le diagnostic d’un disque, le carnet va jusqu’à la décision de remplacement. Que faire lorsque les probabilités nécessaires à ce raisonnement sont elles-mêmes contestées ? Le tableau des placements permet de changer de règle en gardant les mêmes conséquences.

- **Maximiser l’espérance.** Avec 25 % de probabilité de récession, 50 % de stabilité et 25 % de croissance, les actions arrivent en tête.
- **Protéger le pire résultat.** Pour chaque placement, conservez sa valeur la plus faible et choisissez la plus élevée de ces valeurs. Ce critère, appelé *Minimax* dans le carnet, retient les obligations.
- **Limiter le regret maximal.** Pour chaque scénario, calculez ce que vous perdez par rapport au placement que vous auriez choisi en connaissant l’avenir. C’est l’immobilier qui limite le plus grand de ces écarts.

Il existe encore une autre source de désaccord. Deux personnes peuvent maximiser l’espérance tout en ayant des vues différentes sur la conjoncture. La grille de sensibilité répartit la probabilité restante à raison de 65 % pour la stabilité et 35 % pour la croissance. Les actions restent en tête à 30 % de probabilité de récession et les obligations passent devant à 40 %. Reprenez l’exercice du fournisseur de services en ligne en indiquant séparément les probabilités et le critère retenus.

### Autour de 07 — Agir plusieurs fois

Sur une grille de quatre cases par trois, chaque mouvement change à la fois la récompense immédiate et la position depuis laquelle on jouera le coup suivant. L’équation de Bellman rassemble ces deux effets. Avec un facteur d’actualisation de 0,9, l’itération de valeur atteint sa tolérance en quatorze passages. L’itération de politique se stabilise au troisième et donne les mêmes actions. Une étape de cette seconde méthode comporte elle-même cinquante itérations d’évaluation. Comparer les seuls nombres de passages donnerait une idée trompeuse du coût.

La programmation dynamique en temps réel (RTDP) concentre le calcul sur des trajectoires simulées. Après cent essais depuis la même case, elle retrouve certaines valeurs et s’écarte encore de 0,6217 en position `(0, 2)`. Regardez quelles cases les trajectoires visitent souvent avant de modifier le nombre d’essais.

Si l’état est caché, c’est une distribution de probabilité qu’il faut mettre à jour. Dans le problème du tigre, trois écoutes concordantes font passer la croyance initiale de 50 % à 85 %, puis 97 % et 99,5 %, sous les hypothèses du modèle. En maintenance, une mesure normale puis deux mesures anormales conduisent successivement à continuer, intervenir et intervenir de nouveau. Ici les actions résultent d’une comparaison des utilités immédiates. Pour évaluer une politique à long terme, il faudrait aussi tenir compte de l’effet d’une intervention sur l’état futur.

#### Actualiser les récompenses

[07b · Bandits et indice d’allocation en Lean](DecInfer-07b-Gittins-Lean.ipynb) suppose la notion de politique, les séries géométriques et des bases de Lean. Quelle somme vaut aujourd’hui une unité versée à chaque tour ? Avec un facteur de 0,9, les cinquante premiers termes valent environ 9,948462 pour une limite de 10. Le carnet utilise des flottants pour rendre ce calcul directement visible.

Dans un bandit, on appelle *bras* chaque option que l’on peut essayer. Quand sa moyenne est connue, la définition simplifiée de l’indice dans 07b renvoie cette moyenne. Pour un bras de Bernoulli incertain, l’exemple numérique ajoute un bonus à la moyenne estimée. Cette heuristique peut même dépasser 1. Distinguez-la de l’indice exact et consultez les [formalisations Lean](#formalisations-lean) pour voir quelles propriétés sont établies.

### Autour de 08 — Apprendre en choisissant

En 07, une stratégie qui explore au hasard une fois sur dix obtient un regret de 13,6 contre 83,9 pour UCB1 sur un tirage stationnaire. Dans une seconde simulation, le meilleur bras change en cours de route. Le regret dynamique moyen sur cinq tirages vaut alors 221,4 contre 99,5. L’ordre s’inverse. Entre les deux expériences, la référence utilisée pour calculer le regret a elle aussi changé.

En 08, chaque bras donne un succès ou un échec. Partez d’une loi uniforme sur sa probabilité de succès. Après sept succès et trois échecs, la [conjugaison bêta-Bernoulli](../../Infer/Infer-06-Skills-IRT.ipynb) et le moteur d’inférence donnent tous deux une loi $\mathrm{Beta}(8,4)$ de moyenne $2/3$. À chaque tour, l’échantillonnage de Thompson tire une probabilité pour chaque bras dans sa loi actuelle et essaie celui dont le tirage est le plus élevé. Une option encore mal connue peut ainsi gagner le droit d’être explorée.

Sur quinze répétitions de deux cents tours à trois bras, le pseudo-regret cumulé moyen vaut 6,1 pour cette stratégie, 17,5 pour l’exploration aléatoire à 10 % et 19,3 pour UCB1. Ce calcul additionne les écarts entre la moyenne du meilleur bras et celle du bras joué. Les écarts observés décrivent cette expérience. Essayez de les reproduire avec un quatrième bras, une loi initiale plus informative ou un mécanisme d’oubli.

**Identifier le meilleur bras** pose une autre question. Dans l’expérience d’arrêt, après soixante tours, le troisième bras arrive en tête dans 98,6 % des 2 000 tirages effectués à partir des lois a posteriori. Cette probabilité dépend du modèle et des observations recueillies. Pour estimer la fréquence à laquelle une règle d’arrêt se trompe, il faudrait répéter toute l’expérience, arrêt compris.

### Lire DecInfer et DecPyMC en parallèle

En C#, une partie des tableaux d’utilité est calculée directement. Lorsqu’on spécifie un modèle probabiliste, Infer.NET compile un algorithme d’inférence. Dans les expériences correspondantes de [DecPyMC](../DecPyMC/README.md), on peut examiner les tirages et les diagnostics d’échantillonnage. Pour le test médical de 01, la sortie Python donne 66,3 % à côté de la valeur analytique de 65,9 % que retrouve Infer.NET.

| Question commune | Expérience en C# | Expérience à rapprocher dans DecPyMC |
|---|---|---|
| Comment une croyance devient-elle une action ? | [Utilité](DecInfer-01-Utility-Foundations-CSharp.ipynb) | [Test médical et échantillonnage](../DecPyMC/DecPyMC-01-Utility-Foundations-Python.ipynb) |
| Comment mesurer une préférence ? | [Argent](DecInfer-02-Utility-Money-CSharp.ipynb) · [Attributs](DecInfer-03-Multi-Attribute-CSharp.ipynb) | [Risque](../DecPyMC/DecPyMC-02-Utility-Money-Python.ipynb) · [Pondérations](../DecPyMC/DecPyMC-03-Multi-Attribute-Python.ipynb) |
| Que change une observation ? | [Politiques](DecInfer-04-Decision-Networks-CSharp.ipynb) · [Information](DecInfer-05-Value-Information-CSharp.ipynb) | [Réseaux](../DecPyMC/DecPyMC-04-Decision-Networks-Python.ipynb) · [Études et tests](../DecPyMC/DecPyMC-05-Value-Information-Python.ipynb) |
| Que faire si les probabilités sont fragiles ? | [Systèmes experts](DecInfer-06-Expert-Systems-CSharp.ipynb) | [Version Python](../DecPyMC/DecPyMC-06-Expert-Systems-Python.ipynb) · [Compagnon C#](../DecPyMC/DecPyMC-06-Expert-Systems-CSharp.ipynb) |
| Comment tenir compte du prochain tour ? | [Séquences](DecInfer-07-Sequential.ipynb) · [Bandits bayésiens](DecInfer-08-Thompson-Sampling.ipynb) | [Décisions séquentielles](../DecPyMC/DecPyMC-07-Sequential-Python.ipynb) · [Bandits](../DecPyMC/DecPyMC-07b-Bandits-Python.ipynb) · [États cachés](../DecPyMC/DecPyMC-07c-POMDP-Python.ipynb) |

**Refaites le forage avant de comparer les moteurs.** Avec les montants de DecPyMC-05, l’information parfaite vaut 90 000 €. Pour retrouver les 390 000 € de DecInfer-05, utilisez le [banc de comparaison de la valeur de l’information](../voi/README.md), qui soumet aux deux moteurs le [même problème](../voi/problems/forage-petrolier.json) et dispose d’une [référence exacte en Lean](../../../GameTheory/lean_game_defs_ext/Bayesian/VoiBench.lean).

Dans les [résultats enregistrés](../voi/comparison.json), la valeur brute de l’étude atteint 253 000 € avec Infer.NET et 252 796 € avec PyMC. D’où vient alors le gain net de 193 000 € affiché pour Infer.NET, alors que nous avions trouvé 203 000 € ? Le banc facture l’étude **60 000 €**, contre **50 000 €** dans le premier calcul de 05. Avec ce tarif, l’estimation nette de PyMC est de 192 796 €. On peut ainsi distinguer les 204 € d’écart liés à l’échantillonnage des 10 000 € d’écart entre tarifs.

Essayez enfin le [contrat témoin](../voi/problems/forage-non-informatif.json), où le signal n’apprend rien. Les deux moteurs lui donnent une valeur brute nulle. Si vous commandez tout de même l’étude, vous perdez son prix de 60 000 €. C’est le cas envisagé au début du parcours, où l’on vend quelle que soit la réponse.

## Installation — tous niveaux

**C#.** Utilisez le SDK .NET 9 ou ultérieur et le noyau `.net-csharp` de .NET Interactive. Depuis la racine du dépôt, dans un environnement où JupyterLab est disponible, installez l’outil et le noyau s’ils manquent, puis ouvrez le premier carnet.

```bash
dotnet tool install --global Microsoft.dotnet-interactive --version 1.0.712001
dotnet interactive jupyter install
jupyter kernelspec list
jupyter lab MyIA.AI.Notebooks/Probas/DecisionTheory/DecInfer/DecInfer-01-Utility-Foundations-CSharp.ipynb
```

Exécutez les premières cellules pour restaurer `Microsoft.ML.Probabilistic` et `Microsoft.ML.Probabilistic.Compiler` via NuGet. La sortie de 01 indique la version `0.4.2504.701`. Conservez les chemins relatifs vers [FactorGraphHelper.cs](../../Infer/FactorGraphHelper.cs) et, en 05, 06 et 07, [SvgChartHelper.cs](../../Infer/SvgChartHelper.cs). Graphviz est facultatif pour les calculs et sert à dessiner les graphes de facteurs. Le parcours fonctionne sur CPU.

**Lean.** Consultez le [guide des noyaux](../../../../docs/reference/kernels-runtime.md) pour `lean4-wsl`. Les compagnons 01b et 01c importent les bibliothèques du [projet Lean](../decision_theory_lean/README.md), à construire avec Mathlib et la [version de Lean prévue](../decision_theory_lean/lean-toolchain). Le compagnon 07b se lit et s’exécute sans ces imports. Pour une première lecture, les sorties conservent les signatures et les résultats des calculs.

**Python.** Pour prolonger le parcours avec les règles de décision face à un prédicteur, choisissez le noyau `python3` et installez les [dépendances de Probas](../../requirements.txt) depuis la racine avec `python -m pip install -r MyIA.AI.Notebooks/Probas/requirements.txt`.

## Pour aller plus loin — Recherche

### Formalisations Lean

L’[inventaire des formalisations de Probas](../../LEAN_INVENTORY.md) situe le [projet de théorie de la décision](../decision_theory_lean/README.md). Pour lire une sortie Lean, commencez par la conclusion exacte de l’énoncé. La commande `#check` donne le type d’une déclaration. Avec `#print axioms`, vous pouvez examiner de quelles hypothèses dépend une preuve et repérer le recours à un résultat admis.

- **Utilité.** Dans [Representation.lean](../decision_theory_lean/Utility/Representation.lean), confrontez `expected_utility_rep_is_rational` et `affine_rep_is_rep` aux deux questions de 01b. Les dépendances affichées pour le premier théorème sont `propext`, `Classical.choice` et `Quot.sound`.
- **Cohérence.** [DutchBook.lean](../decision_theory_lean/Coherence/DutchBook.lean) construit le portefeuille à quatre tickets. [Probability.lean](../decision_theory_lean/Coherence/Probability.lean) traite le ticket isolé et montre aussi que des prix issus de poids de probabilité cohérents évitent le pari perdant sur ce portefeuille à quatre tickets. Caractériser tous les portefeuilles possibles reste une question plus générale. [Premium.lean](../decision_theory_lean/Coherence/Premium.lean), présenté dans 01c sans être importé par ce carnet, développe le cas des primes pures.
- **Bandits.** Les [sommes actualisées](../decision_theory_lean/Gittins/Discount.lean) sont étudiées sur les réels. Les [trois démonstrations complémentaires](../decision_theory_lean/Gittins/Panel.lean) comprennent la convergence des sommes partielles. Dans le [modèle à moyennes connues](../decision_theory_lean/Gittins/GittinsTheorem.lean), la politique d’indice coïncide avec la politique gloutonne. La valeur est définie par une somme actualisée des moyennes des bras choisis. Même pour ces moyennes non négatives et un facteur strictement entre zéro et un, la preuve de l’optimalité reste admise avec `sorry`. La situation où les moyennes doivent être apprises demanderait un modèle plus riche.

### Quand la décision modifie ce que l’on apprend

Si vous retirez à l’agent de 07 la connaissance des transitions de la grille, comment peut-il découvrir une politique en se déplaçant ? C’est le point de départ de l’[apprentissage par renforcement](../../../ML/ApprentissageParRenforcement/README.md).

Une autre difficulté apparaît quand votre action est corrélée à la prédiction de quelqu’un d’autre. [Règles de décision](../ReglesDeDecision-01-EDT-CDT-CCDT-UDT-Python.ipynb) puis [Décider face à un prédicteur](../ReglesDeDecision-01b-Theories-Decision-Predicteur-Python.ipynb) permettent de chercher les conditions dans lesquelles observer son choix et intervenir pour l’imposer conduisent à des conclusions différentes. Le prédicteur y est donné. Pour étudier deux agents qui se modélisent mutuellement, passez aux [oracles réflexifs](../../../GameTheory/GameTheory-04e-Reflective-Oracles-Python.ipynb) en [théorie des jeux](../../../GameTheory/README.md).

## Ressources — tous niveaux

- [Infer](../../Infer/README.md) pour les modèles probabilistes en C# et [Causalité](../../Causalite/README.md) pour les interventions.
- [Passage à l’actuariat en Python](../DecPyMC/DecPyMC-08-Actuariat-Capstone-Python.ipynb) et [en C#](../DecPyMC/DecPyMC-08-Actuariat-Capstone-CSharp.ipynb) pour prolonger la décision sous risque par la [tarification](../Actuariat/README.md).
- [Théorie de la décision](../README.md) · [Probabilités](../../README.md) · [Catalogue du cours](../../../../COURSE_CATALOG.generated.md)
