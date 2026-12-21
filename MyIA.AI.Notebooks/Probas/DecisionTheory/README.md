# Théorie de la décision — À quel moment une information change-t-elle le choix ?

[↑ Probabilités](../README.md) · [Le cours en C#](DecInfer/README.md) · [Le cours en Python](DecPyMC/README.md) · [Les règles de décision](ReglesDeDecision-01-EDT-CDT-CCDT-UDT-Python.ipynb)

Une étude sismique vous apprend qu’un terrain a plus de chances de contenir du pétrole que vous ne le pensiez. Vous le vendez quand même. L’étude aurait-elle été plus utile si l’acheteur vous avait offert un peu moins ?

Sur un autre bureau attend un questionnaire d’assurance. Il permet de mieux distinguer les risques. Pourtant, au tarif proposé, l’assureur accepterait chaque candidat quelle que soit sa réponse. À quoi bon lui faire remplir le formulaire ?

Ces deux histoires ont un point commun. Pour donner un prix à un renseignement, il faut savoir ce que l’on en fera. On peut décrire très précisément l’incertitude sur le sous-sol ou sur les dépenses à venir et rester incapable de dire s’il faut payer pour la réduire. Il manque la liste des **actions possibles**, la **valeur de leurs conséquences** et le **moment où l’on devra choisir**.

Au fil du parcours, la décision prend une place croissante dans la production de l’information. Vous commencerez par acheter un résultat avant d’agir. Puis vous devrez essayer une action pour savoir ce qu’elle rapporte. Enfin, face à un prédicteur, vous vous demanderez ce que votre propre choix vous apprend sur un événement déjà survenu.

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture).

- **Pour une première séance**, prenez une calculatrice et [l’offre de l’acheteur](#le-prix-qui-fait-basculer-le-choix). Retrouvez le seuil de forage, puis essayez le même raisonnement sur [la décision de souscrire](#un-questionnaire-qui-ne-rapporte-rien).
- **Pour apprendre à construire une politique**, choisissez [DecInfer](DecInfer/README.md) avec C# ou [DecPyMC](DecPyMC/README.md) avec Python. Les étapes 01 à 07 suivent la même progression. Les probabilités conditionnelles et l’espérance suffisent pour commencer.
- **Pour comparer les méthodes de calcul**, rejoignez le [banc de comparaison](voi/README.md) au moment d’évaluer une étude. Revenez ensuite aux exemples où les deux cours changent les données du problème.
- **Pour étudier les fondements**, lisez [les actes et leurs conséquences](#ce-que-mon-choix-révèle) après une première rencontre avec la [causalité](../Causalite/README.md). Le [projet Lean](decision_theory_lean/README.md) permet d’examiner les hypothèses que l’on utilise pour passer du calcul à une règle générale.

## Parcours principal — De la découverte à l’expérimentation

| # | Notebook ou série | Ce qu'on y apprend | Public | Pour approfondir |
|---|---|---|---|---|
| 01 | Utilité espérée · [C#](DecInfer/DecInfer-01-Utility-Foundations-CSharp.ipynb) · [Python](DecPyMC/DecPyMC-01-Utility-Foundations-Python.ipynb) | Partir d’un choix entre loteries et exprimer la valeur d’un résultat incertain. | Licence | [01b](DecInfer/DecInfer-01b-ExpectedUtility-Lean.ipynb) · [01c](DecInfer/DecInfer-01c-Coherence-Lean.ipynb) |
| 02 | Prix du risque · [C#](DecInfer/DecInfer-02-Utility-Money-CSharp.ipynb) · [Python](DecPyMC/DecPyMC-02-Utility-Money-Python.ipynb) | Trouver la somme certaine qui ferait renoncer à un pari. | Licence | [Primes d’assurance](Actuariat/Actuariat-01-Prime-Pure-Chargement-Python.ipynb) |
| 03 | Plusieurs critères · [C#](DecInfer/DecInfer-03-Multi-Attribute-CSharp.ipynb) · [Python](DecPyMC/DecPyMC-03-Multi-Attribute-Python.ipynb) | Mesurer ce que l’on gagne en passant du pire au meilleur niveau d’un attribut. | Licence | [Apprendre les préférences](#ce-que-vaut-un-euro) |
| 04 | Réseaux de décision · [C#](DecInfer/DecInfer-04-Decision-Networks-CSharp.ipynb) · [Python](DecPyMC/DecPyMC-04-Decision-Networks-Python.ipynb) | Préciser ce que l’on saura à chaque étape et résoudre les décisions en remontant le temps. | Licence et master | [L’étude de marché](#commencer-par-la-fin) |
| 05 | Valeur de l’information · [C#](DecInfer/DecInfer-05-Value-Information-CSharp.ipynb) · [Python](DecPyMC/DecPyMC-05-Value-Information-Python.ipynb) | Chiffrer l’avantage d’un test imparfait et le prix maximal d’une réponse certaine. | Master | [Contrats et résultats](voi/README.md) |
| 06 | Expertise et robustesse · [C#](DecInfer/DecInfer-06-Expert-Systems-CSharp.ipynb) · [Python](DecPyMC/DecPyMC-06-Expert-Systems-Python.ipynb) | Combiner les observations de plusieurs sources et décider lorsque les probabilités font débat. | Master | [Autre mise en œuvre en C#](DecPyMC/DecPyMC-06-Expert-Systems-CSharp.ipynb) |
| 07 | Décisions successives · [C#](DecInfer/DecInfer-07-Sequential.ipynb) · [Python](DecPyMC/DecPyMC-07-Sequential-Python.ipynb) | Calculer ce que l’action rapporte maintenant et ce qu’elle permet de faire ensuite. | Master | [07b](DecPyMC/DecPyMC-07b-Bandits-Python.ipynb) · [07c](DecPyMC/DecPyMC-07c-POMDP-Python.ipynb) · [07b en Lean](DecInfer/DecInfer-07b-Gittins-Lean.ipynb) |
| 08 | [Explorer en C#](DecInfer/DecInfer-08-Thompson-Sampling.ipynb) ou [tarifer en Python](DecPyMC/DecPyMC-08-Actuariat-Capstone-Python.ipynb) | Choisir entre l’apprentissage du rendement d’une option et la construction d’un premier tarif. | Master | [Tarification en C#](DecPyMC/DecPyMC-08-Actuariat-Capstone-CSharp.ipynb) · [Actuariat](Actuariat/README.md) |
| Règles | [Actes, causes et politiques](ReglesDeDecision-01-EDT-CDT-CCDT-UDT-Python.ipynb) | Comparer ce que le choix révèle, ce qu’il provoque et ce que changerait une autre façon de choisir. | Master | [01b](ReglesDeDecision-01b-Theories-Decision-Predicteur-Python.ipynb) |

Les numéros repartent au début de chaque série. Le dernier parcours se lit directement dans ce dossier. Pour les deux versions du cours, choisissez un langage jusqu’à la fin du 07. Si ce sont les bandits qui vous intéressent, le rendez-vous se fait ensuite entre le 08 de DecInfer et le détour 07b de DecPyMC.

## Approfondissements — Licence et master

### Le prix qui fait basculer le choix

Commencez par le [contrat de forage commun](voi/problems/forage-petrolier.json). Vous estimez à 30 % la probabilité de trouver du pétrole. Votre gain net si vous forez sera de 1 500 000 € en cas de succès et de −500 000 € en cas d’échec. La vente vous assure 200 000 €. Supposons pour commencer que vous cherchiez à maximiser votre gain moyen.

Écrivons les montants en milliers d’euros. Si `p` est la probabilité de succès, forer rapporte en moyenne `1 500 p − 500 (1 − p)`, soit `2 000 p − 500`. Pour dépasser les 200 offerts, il faut que `p` dépasse **35 %**. Aujourd’hui, vous vendez.

L’étude prévue au contrat répond positivement sur 90 % des terrains avec pétrole et 20 % des terrains sans pétrole. Sur cent terrains de même profil, on attend donc 27 vrais positifs et 14 faux positifs. Parmi les réponses positives, la proportion de terrains avec pétrole monte à `27/41`. Elle franchit le seuil. Parmi les réponses négatives, elle tombe à `3/59`.

```mermaid
flowchart LR
    A["Avant de connaître le résultat"] --> B["Vendre tout de suite"]
    B --> V["200 000 €"]
    A --> C["Acheter l’étude"]
    C --> P["Réponse positive · 41 %"]
    C --> N["Réponse négative · 59 %"]
    P --> D["Forer"]
    N --> E["Vendre"]
```

Combien rapporte cette **politique**, c’est-à-dire la règle qui prescrit une action pour chaque réponse possible ? Sur les cent terrains, on forerait 27 fois avec succès et 14 fois à perte. On vendrait les 59 autres. Divisez la somme des gains par cent pour retrouver les montants du tableau.

| Information disponible | Gain espéré avant frais d’information | Supplément par rapport à la vente immédiate |
|---|---:|---:|
| Aucune étude | 200 000 € | 0 € |
| Signal sismique | 453 000 € | 253 000 € |
| Sous-sol connu avec certitude | 590 000 € | 390 000 € |

Le supplément de 390 000 € donne la valeur espérée de l’information parfaite, ou EVPI. C’est le plafond de ce qu’un renseignement pourrait apporter dans cette décision. Le supplément de 253 000 € donne la valeur brute de l’étude, ou EVSI. Au prix de 60 000 €, l’étude procure donc un **gain net attendu de 193 000 €** par rapport à la vente immédiate.

<details>
<summary>Un autre signal pour répondre à la question de départ</summary>

Essayez cette variante sur une copie du contrat. Faites répondre le test positivement dans 55 % des cas avec pétrole et 45 % des cas sans pétrole. Complétez la ligne des réponses négatives avec 45 % et 55 % respectivement.

Sur mille terrains, on attend 165 vrais positifs et 315 faux positifs. Une réponse positive porte donc la probabilité de succès à `165/480 = 34,375 %`. C’est mieux que 30 %. Pourtant, même après cette bonne nouvelle, vous vendez. La valeur brute du signal est nulle.

L’acheteur ramène maintenant son offre à 180 000 €. Le seuil descend à 34 %. Sur les 480 terrains où la réponse est positive, l’espérance de gain du forage atteint 187 500 € par terrain. Le signal vaut désormais `0,48 × (187 500 − 180 000) = 3 600 €`. Le test a gardé exactement la même précision. À 60 000 €, l’achèteriez-vous ?

Le [contrat témoin](voi/problems/forage-non-informatif.json) donne une autre raison de toujours vendre. Sa réponse est indépendante du sous-sol. Comment distingueriez-vous ces deux tests si vous n’aviez conservé que la liste des ventes au tarif initial ?

</details>

### Ce que vaut un euro

En forant, on risque de perdre 500 000 €. Pour quelqu’un que cette perte obligerait à cesser son activité, maximiser le gain moyen peut paraître bien peu raisonnable. Les premières étapes des deux cours servent à découvrir quelle fonction d’utilité traduirait les préférences du décideur.

Dans [DecInfer 01b](DecInfer/DecInfer-01b-ExpectedUtility-Lean.ipynb), deux loteries jugées équivalentes le restent si l’on multiplie toutes les utilités par trois puis ajoute une unité à chacune. Remplacer les montants par leurs logarithmes peut en revanche changer le classement. Essayez sur le pari du 02.

Le 02 propose une richesse finale de 15 000 € avec probabilité 0,6 et de 7 000 € sinon. Son espérance vaut 11 800 €. Une personne qui évalue la richesse par son logarithme serait indifférente entre cette loterie et environ 11 058 € à coup sûr. La différence de 742 € est sa **prime de risque**. Dans DecPyMC, on remonte aussi des choix observés à l’aversion au risque. Chaque valeur plausible de ce paramètre donne une autre prime.

Revenez au forage et ajoutez une richesse de départ suffisante pour rester au-dessus de zéro, même en cas d’échec. Quel seuil obtenez-vous en comparant les logarithmes des richesses finales ? Pour chiffrer l’étude dans ce modèle, déduisez son prix de la richesse dans chaque branche avant de calculer l’utilité.

Le 03 fait intervenir plusieurs attributs. Pour choisir une voiture, comparez le passage du plus mauvais au meilleur niveau de sécurité à une amélioration analogue sur l’échelle du prix. Les poids ainsi obtenus dépendent de l’étendue des améliorations proposées. L’hybride arrive en tête avec 0,768 dans les deux carnets. Changez les bornes d’une échelle, puis demandez-vous s’il est cohérent de conserver les mêmes poids.

### Commencer par la fin

Dans un réseau de décision, une flèche qui entre dans un nœud de choix indique une information disponible à cet instant. Si le rapport de l’étude arrive après la signature de la vente, sa précision devient sans intérêt pour cette transaction. Pour décider de le commander, on commence donc par résoudre les choix à venir. C’est le principe de l’induction à rebours.

Le 04 l’applique au lancement d’un produit. En adaptant le lancement à la réponse d’une étude de marché, le profit espéré passe de 80 000 à 104 000 € avant frais. On peut offrir jusqu’à 24 000 € pour l’étude. Dans l’exemple de l’aéroport en Python, le site rural est le meilleur sur 76 % des tirages. Pour choisir un site, que faudrait-il encore savoir sur les gains et les pertes dans les autres tirages ?

Au 06, conservez le tableau des rendements et changez ce que vous demandez à la règle de choix. Les actions maximisent l’espérance sous les probabilités retenues. Les obligations garantissent le meilleur des pires rendements. L’immobilier limite le regret maximal, c’est-à-dire le plus grand manque à gagner par rapport à ce que l’on aurait choisi en connaissant l’avenir. Quelle promesse accepteriez-vous de faire avant de connaître le scénario ?

### Un questionnaire qui ne rapporte rien

Dans [Actuariat](Actuariat/README.md), il faut d’abord fixer le prix auquel on s’engage à couvrir le risque. Le premier tarif de DecPyMC 08 part d’une prime pure de 208,50 €, le coût attendu des sinistres. Une fois les chargements appliqués, la prime commerciale atteint 305,79 €. Comparez ces deux montants à la prime de risque du 02. Qui évalue la perte dans chacun des trois calculs ?

Avant d’estimer une prime pure, on peut déjà se demander si plusieurs primes sont compatibles entre elles. Le [01c de DecInfer](DecInfer/DecInfer-01c-Coherence-Lean.ipynb) vous propose de fixer le prix de tickets qui paient une unité quand un événement se produit. Deux événements incompatibles coûtent 0,40 et 0,35 à couvrir séparément. Si leur union coûte 0,80, que gagne celui qui vend le ticket commun et achète les deux autres ? Vérifiez ce qu’il lui reste à verser dans chaque cas.

Pour une assurance automobile ou la responsabilité civile d’un cabinet médical, les historiques peuvent être très inégaux. [Mutualiser une partie de l’expérience](Actuariat/Actuariat-02-Freq-Sev-Hierarchique-Python.ipynb) aide à estimer un tarif sur peu de données. Le portefeuille simulé fournit un contrôle précieux, le coût moyen véritable de chaque groupe. Comparez les erreurs des tarifs communs, séparés et partiellement mutualisés. Le classement change entre les échantillons des carnets Python et C#. Retrouvez d’abord les effectifs et les diagnostics d’inférence. Cherchez ensuite le groupe atypique pour lequel emprunter l’expérience des autres augmente l’erreur.

La suite demande quel capital permettra d’honorer les contrats. Une réserve qui repasse au-dessus de zéro en fin d’année a pu manquer au moment d’une indemnisation. Ouvrez [la simulation des réserves](Actuariat/Actuariat-04-Ruine-Lundberg-Python.ipynb) et repérez la première date de passage sous zéro. Quels incidents peuvent échapper à une observation mensuelle ?

Dans [l’expérience de souscription](Actuariat/Actuariat-05-Valeur-Info-Souscription-Python.ipynb), le prix proposé vaut 2 640 €. Au-delà de 38 % de probabilité d’appartenir au groupe le plus coûteux, accepter le contrat fait perdre de l’argent en moyenne. Le questionnaire porte cette probabilité à 28,3 % ou 32,9 %. Les deux réponses conduisent à accepter. Comme dans la variante du forage, la prévision s’affine et la décision reste la même.

L’examen, lui, change certaines décisions. Il apporte 310,80 € en moyenne avant de coûter 90 €. La télématique apporte encore plus, 478,30 €, pour un coût de 500 €. Si vous pouviez renégocier un seul de ces prix, de combien devrait-il baisser pour que vous changiez de dispositif ?

### Quand choisir permet d’apprendre

Au 07, un agent se déplace sur une grille. Il connaît les probabilités de transition. L’équation de Bellman ajoute à la récompense immédiate la valeur future attendue, actualisée, des états qu’il peut atteindre. L’itération de valeur et l’itération de politique retrouvent les mêmes actions dans l’exemple. Avant de comparer leur vitesse, comptez les calculs qu’exige une étape d’évaluation de politique.

Deux difficultés peuvent alors apparaître.

- **L’état est caché.** Dans [DecPyMC 07c](DecPyMC/DecPyMC-07c-POMDP-Python.ipynb), chaque écoute renseigne sur la porte derrière laquelle se tient un tigre. Trois indices concordants font passer la croyance de 50 % à 85 %, puis 97 % et 99,5 %. À quel prix une écoute supplémentaire serait-elle raisonnable ? L’exercice de maintenance remplace les bruits par des mesures de capteur.
- **Le rendement de l’action est inconnu.** Dans [DecPyMC 07b](DecPyMC/DecPyMC-07b-Bandits-Python.ipynb) et [DecInfer 08](DecInfer/DecInfer-08-Thompson-Sampling.ipynb), il faut jouer un bras du bandit pour apprendre sa probabilité de succès. Une loi uniforme mise à jour après sept succès et trois échecs devient une loi bêta de paramètres 8 et 4. L’échantillonnage de Thompson tire une probabilité pour chaque bras et joue celui qui obtient le meilleur tirage.

Sur quinze répétitions de deux cents tours dans DecInfer 08, le pseudo-regret cumulé moyen vaut 6,1 pour cette dernière règle, 17,5 pour la stratégie ε-greedy (ε = 0,1) et 19,3 pour UCB1. Après l’initialisation, ε-greedy choisit au hasard une fois sur dix en moyenne et joue le bras dont la moyenne estimée est la plus haute le reste du temps. On additionne ici les écarts entre le rendement moyen du meilleur bras et celui du bras joué. Si votre mission était d’annoncer le meilleur bras au terme de l’expérience, conserveriez-vous ce critère ?

### Ce que mon choix révèle

Le [premier carnet des règles de décision](ReglesDeDecision-01-EDT-CDT-CCDT-UDT-Python.ipynb) propose deux mondes fictifs. Dans les deux, les taux observés chez les fumeurs et les non-fumeurs sont identiques d’un monde à l’autre, 60 % et 20 % pour la maladie considérée. Dans le premier monde, l’acte modifie le risque. Dans le second, une cause commune détermine la propension à fumer et influe sur le risque. Le second graphe supprime volontairement tout effet du tabagisme sur la maladie. Cet exemple de logique ne décrit pas les effets sanitaires réels.

Sur les échantillons simulés, le contraste brut vaut 0,4161 dans les deux cas. Avec les graphes correspondants, DoWhy estime un effet de 0,4161 dans le premier et de zéro dans le second. Le calcul exact sur les mondes finis aide à comprendre pourquoi deux règles de décision peuvent alors diverger.

- La théorie **évidentielle** (EDT) compare les conséquences auxquelles on peut s’attendre sachant que l’on a choisi tel acte.
- La théorie **causale** (CDT) compare les conséquences auxquelles on peut s’attendre si l’on impose cet acte par intervention.

Le [01b sur les prédicteurs](ReglesDeDecision-01b-Theories-Decision-Predicteur-Python.ipynb) reprend le problème de Newcomb. Une boîte transparente contient 1 000 dollars. Une boîte opaque contient un million si le prédicteur a annoncé que vous prendriez seulement celle-ci. Sinon, elle est vide. Allez-vous prendre la boîte opaque seule ou emporter les deux ?

Avec la symétrie du modèle et une fiabilité de 90 %, choisir la seule boîte opaque est un indice très favorable sur son contenu. Si vous tenez le remplissage pour acquis et changez votre geste au dernier moment, prendre aussi la boîte transparente ajoute toujours 1 000 dollars.

| Calcul dans le monde du carnet | Boîte opaque seule | Deux boîtes |
|---|---:|---:|
| Conditionnement sur le choix, EDT | 900 000 $ | 101 000 $ |
| Intervention sur le geste, CDT, avec une chance sur deux que la boîte soit pleine | 500 000 $ | 501 000 $ |

Retrouvez le seuil d’indifférence de la première ligne en égalant `1 000 000 p` et `1 000 000 (1 − p) + 1 000`. Il vaut 0,5005. Dans la seconde ligne, faites varier la probabilité que la boîte soit pleine. Que devient l’écart ?

Pour comprendre pourquoi la probabilité de remplissage change de rôle entre les deux lignes, reprenez [l’échelle de Pearl](../Causalite/Causalite-00-Echelle-de-Pearl-Intro-Python.ipynb), puis [le calcul des interventions](../Causalite/Causalite-01-Calcul-Do-Python.ipynb). Dessinez le graphe où la prévision a déjà déterminé le contenu de la boîte. Quelles flèches entrantes vers le choix faut-il supprimer pour modéliser une intervention ? Quelle information perd-on alors sur la prévision ?

Le premier carnet examine aussi une règle causale conditionnelle (CCDT). Elle retrouve les scores évidentiels sur une famille de mondes où la description fine des conséquences permet de retrouver l’acte choisi. Le plaisir associé à l’acte est par exemple codé par `J = S` dans le monde de Fisher. Le 01b permet de retirer cette composante et de regarder ce que deviennent les poids attribués aux conséquences. Avant de conclure à l’équivalence de deux règles, il faut ainsi préciser ce que chacune compte comme une conséquence.

La démarche UDT déplace le choix vers la politique adoptée avant l’observation. Si deux agents suivent des versions d’une même procédure, changer la procédure commune et changer le dernier geste de l’un des agents sont deux expériences différentes. Dans le dilemme du prisonnier du premier carnet, retrouvez les variables que l’on modifie dans chaque expérience.

<details>
<summary>Reprendre les exercices des deux carnets</summary>

Les cellules qui affichent « à compléter » signalent le travail à fournir. Gardez les tableaux précédents comme points de comparaison.

- Dans le **01**, affaiblissez le lien entre la cause commune et le choix, changez la description d’une conséquence, puis faites évoluer la proportion de chaque règle dans une population en fonction des gains.
- Dans le **01b**, donnez au prédicteur deux précisions différentes selon le choix. Étudiez ensuite le chantage XOR, modifiez les gains du dilemme du prisonnier et changez la distribution initiale de productivité dans l’expérience sur le coût de l’attention.

</details>

## Installation et prérequis

Les sorties se lisent sans installation. Pour refaire un calcul, gardez l’arborescence du dépôt. Certains carnets accèdent aux fichiers de leurs voisins, en particulier le 05 et le 08 de DecPyMC.

- **Python.** Pour l’ensemble du cours, prévoyez un environnement Python 3.12 ou plus récent et le noyau `python3`. Les [dépendances de Probabilités](../requirements.txt) incluent PyMC, ArviZ et DoWhy. Depuis la racine du dépôt, les commandes ci-dessous ouvrent le premier carnet consacré aux règles.
- **C#.** Le [guide DecInfer](DecInfer/README.md) décrit le SDK .NET 9, le noyau `.net-csharp` de .NET Interactive et les dépendances NuGet. Les exemples actuariels qui appellent Python.NET ont aussi besoin de l’environnement Python.
- **Lean.** Consultez les [instructions pour les noyaux](../../../docs/reference/kernels-runtime.md) et celles du [projet Lean](decision_theory_lean/README.md). Les compagnons 01b et 01c de DecInfer importent des modules à construire avec Mathlib. Le 07b de DecInfer permet aussi de commencer par des calculs en virgule flottante.

```bash
python -m pip install -r MyIA.AI.Notebooks/Probas/requirements.txt
python -m pip install jupyterlab ipykernel
jupyter lab MyIA.AI.Notebooks/Probas/DecisionTheory/ReglesDeDecision-01-EDT-CDT-CCDT-UDT-Python.ipynb
```

Pour vérifier le forage en arithmétique exacte, la [procédure du comparateur](voi/README.md) commence par `python lean_voi_adapter.py problems/*.json` depuis `voi/`. Vous pouvez lire les [résultats enregistrés](voi/comparison.json) avant de refaire la comparaison des moteurs sur une copie. Cette seconde opération réécrit les résultats.

## Pour aller plus loin — Recherche

### Deux chiffres proches peuvent-ils donner deux décisions différentes ?

L’information parfaite sur le forage vaut 390 000 € dans DecInfer 05 et 90 000 € dans le scénario principal de DecPyMC 05. Les gains diffèrent entre les deux énoncés. Pour comparer les moteurs, passez à l’annexe D de DecPyMC 05 et au contrat commun. Vérifiez aussi le tarif de l’étude. Le premier calcul de DecInfer la paie 50 000 €, ce qui explique son gain net de 203 000 €.

Sur le contrat commun, la valeur brute enregistrée vaut 253 000 € avec Infer.NET et 252 796 € avec PyMC. Au tarif du contrat, les deux calculs conduisent à acheter l’étude. Imaginez maintenant qu’elle coûte 252 900 €. Le calcul exact donne un avantage de 100 €, l’estimation par tirages une perte de 104 €. Quel degré de précision demanderiez-vous à la simulation avant de conseiller l’acheteur ?

### Lire la portée d’un théorème

Les compagnons de DecInfer et les [sources de la théorie de la décision](decision_theory_lean/README.md) permettent de distinguer plusieurs niveaux de garantie.

| Expérience | Résultat établi dans le projet | Question qui demeure |
|---|---|---|
| 01b, représenter une préférence | Une représentation par l’utilité espérée entraîne complétude, transitivité, indépendance et continuité. | Comment construire la représentation à partir des axiomes ? |
| 01c, donner des prix aux paris | Un défaut d’inclusion-exclusion permet de construire un portefeuille perdant à coup sûr. | Comment traiter tous les portefeuilles de taille arbitraire ? |
| 07b, actualiser les gains | Deux unités par tour, actualisées de moitié à chaque tour, donnent 3,5 après trois tours et tendent vers 4. La bibliothèque établit la convergence. | Comment prouver qu’une politique d’allocation est optimale ? |

Dans le module sur les bandits, les moyennes des bras sont connues et la politique d’indice coïncide avec celle qui choisit la meilleure moyenne. Examinez `#print axioms Gittins.gittins_optimality`. La preuve de l’optimalité comporte encore un `sorry`. Pour rejoindre le problème d’exploration de DecInfer 08, il faudrait aussi que l’état représente ce que les observations ont appris au décideur.

### Quand l’attention elle-même a un prix

À la fin du 01b sur les prédicteurs, un décideur choisit une prime en fonction de la productivité. Distinguer davantage de situations coûte de l’information. L’algorithme de Blahut–Arimoto et une optimisation sous contraintes retrouvent la même valeur de l’objectif à moins d’un milliardième près sur les trois coûts comparés. Repérez les primes qui cessent d’être utilisées, puis celles qui réapparaissent. Si vous deviez décider quelles distinctions conserver, lesquelles changeraient encore le montant versé ?

## Ressources — Tous niveaux

- [Réseaux bayésiens en C#](../Infer/Infer-04-Bayesian-Networks.ipynb) et [en Python](../PyMC/PyMC-04-Bayesian-Networks.ipynb) pour reconstruire une croyance avant de choisir.
- [Observer ou intervenir](../Causalite/Causalite-00-Echelle-de-Pearl-Intro-Python.ipynb) pour reprendre le geste de la théorie causale. [Apprentissage par renforcement](../../ML/ApprentissageParRenforcement/README.md) pour apprendre une politique par interaction.
- [Théorie des jeux](../../GameTheory/README.md) et [oracles réflexifs](../../GameTheory/GameTheory-04e-Reflective-Oracles-Python.ipynb) pour passer du prédicteur donné à deux décideurs qui se modélisent mutuellement.

Les bibliographies des carnets permettent de retrouver *Theory of Games and Economic Behavior* (1944) sur l’utilité, *Influence Diagrams* (1984) pour les réseaux de décision, *Bandit Processes and Dynamic Allocation Indices* (1979) sur l’exploration, *Causality* (2ᵉ édition, 2009) sur l’intervention et *La prévision, ses lois logiques, ses sources subjectives* (1937) sur les prix cohérents.
