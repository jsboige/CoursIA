# Causalité — quel effet peut-on identifier ?

[↑ Série Probas](../README.md)

Recevoir un mentorat et progresser vont de pair. Cela signifie-t-il qu'attribuer un mentor ferait progresser un élève ? Le parcours part de cette différence entre observation et intervention, puis examine ce qui reste identifiable quand le graphe, le mécanisme ou les mesures sont incertains. Prérequis : probabilités conditionnelles et lecture d'un graphe orienté sans cycle.

## Comment lire ce README — découverte

[Choisir sa vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture) : chaque palier change une hypothèse de l'étude.

- Vous découvrez : partez du mentorat, puis identifiez un effet avant de l'estimer.
- Vous creusez un palier : choisissez la difficulté qui vous concerne, par exemple un instrument faible ou un confondeur caché.
- Vous cherchez la recherche en cours : comparez les effets conditionnels sur deux populations au palier 10b.

### Construire la comparaison avant de mesurer l’effet

Pour le mentorat, commencez par décrire la décision qui pourrait changer. Proposer le programme à toute une promotion, y inscrire les volontaires et ajouter une séance à ceux qui y participent déjà définissent trois interventions différentes. Le groupe de comparaison et les variables à recueillir changent avec elles.

[Le calcul d’intervention](Causalite-01-Calcul-Do-Python.ipynb) apprend à lire sur un graphe les chemins qui rendent trompeuse une comparaison brute. [L’estimation avec DoWhy](Causalite-02-DoWhy-Estimand-Intervention-Python.ipynb) oblige à écrire la quantité recherchée avant de choisir un estimateur. Puis [le contrefactuel individuel](Causalite-03-DoWhy-Contrefactuel-Individuel-Python.ipynb) resserre la question. Même si vous aviez tiré les inscriptions au sort, vous n’auriez observé pour une étudiante qu’un seul des deux résultats possibles.

Il reste à savoir d’où viennent les sommets du graphe. [La découverte de structure](Causalite-04-DoWhy-Decouverte-Structure-Python.ipynb) suppose déjà que vous avez nommé les variables. Dans [les expériences de représentation causale](Causalite-04b-Apprentissage-Representation-Causale-Python.ipynb), elles sont elles-mêmes cachées. Une rotation des coordonnées latentes, compensée par la transformation inverse au décodage, peut reconstruire aussi bien les observations. Pour donner un sens causal à un axe, il faut motiver ce qui distingue cette base des autres. Testez tour à tour ce qu’apportent indépendance, parcimonie et ordre temporel.

## Parcours principal — licence avancée et master

| # | Notebook | Ce qu'on y apprend | Public | Pour approfondir |
|---|---|---|---|---|
| 00 | [Observer ou intervenir](Causalite-00-Echelle-de-Pearl-Intro-Python.ipynb) · [jumeau C#](Causalite-00-Echelle-de-Pearl-Intro-CSharp.ipynb) | Dans le monde simulé du mentorat, la réussite vaut 0,7078 chez les bénéficiaires, mais 0,6063 si l’on attribue le mentorat par intervention. Le jumeau C# rejoue la même échelle de Pearl (observation, intervention, backdoor) en port natif et illustre la même distinction avec ses propres valeurs, 0,7068 et 0,6067. Il y double l'observation et l'intervention d'une lecture par passage de messages (Infer.NET), qui aboutit au même constat sans tirer un seul aléa. | Licence | — |
| 01 | [Calculer avec do](Causalite-01-Calcul-Do-Python.ipynb) · [jumeau C#](Causalite-01-Calcul-Do-CSharp.ipynb) | Couper les flèches entrantes et tester la séparation dans le graphe. Distinguer ajustement, médiation et transport vers une autre population. Le carnet exécute en code les tâches 3 et 4 de la fusion de données (sous sélection, la pondération inverse ramène l’effet de 1,029 à 0,808 pour une vérité de 0,800), les tâches 1 et 2 étant couvertes par les critères déjà rencontrés. Il rend le théorème de la hiérarchie causale vérifiable à la machine avec deux modèles de même loi jointe aux interventions opposées, et relie le calcul do à l’attribution de Shapley. Le jumeau C# rejoue le même parcours — do-calculus, critères *backdoor* et *front-door*, pondération inverse, transport stratifié, théorème de la hiérarchie causale, valeurs de Shapley L3 — sur un moteur écrit dans le carnet : l’identification y devient un moteur de d-séparation (Bayes-ball), l’estimation une résolution par Gauss-Jordan, et chaque valeur affichée porte une assertion exécutable. | Licence | — |
| 02 | [Nommer la quantité à estimer](Causalite-02-DoWhy-Estimand-Intervention-Python.ipynb) | En rééducation, l’effet naïf vaut 3,274, contre 2,382 après ajustement pour une cible de 2,390. Un test placebo favorable ne valide pas le graphe. | Master | — |
| 03 | [Poser un contrefactuel individuel](Causalite-03-DoWhy-Contrefactuel-Individuel-Python.ipynb) | Reconstruire les bruits pour un même individu avant de changer son traitement ; une moyenne nulle peut masquer des effets opposés. | Master | — |
| 04 | [Découvrir le graphe](Causalite-04-DoWhy-Decouverte-Structure-Python.ipynb) | PC retrouve le squelette sans orienter toutes les arêtes. Des orientations compatibles avec les observations donnent pourtant des effets différents. | Master | [04b](Causalite-04b-Apprentissage-Representation-Causale-Python.ipynb) |
| 05 | [Tester la sensibilité](Causalite-05-DoWhy-Sensibilite-Confondeur-Python.ipynb) | Évaluer la force nécessaire à un confondeur caché pour annuler un effet ; distinguer robustesse de l’estimation et preuve d’absence de confusion. | Master | — |
| 06 | [Exploiter une quasi-expérience](Causalite-06-Quasi-Experimentales-Python.ipynb) · [jumeau C#](Causalite-06-Quasi-Experimentales-CSharp.ipynb) | Comparer différences de différences, contrôle synthétique, discontinuité et variables instrumentales ; chercher un placebo ou une rupture des hypothèses. Le jumeau C# rejoue les quatre estimations avec les mêmes chiffres, sans bibliothèque externe : le générateur de la source y est reproduit bit à bit et chaque valeur affichée porte une assertion exécutable. | Master | — |
| 07 | [Éprouver un instrument](Causalite-07-DoWhy-Instrument-Faible-Python.ipynb) | Comparer les statistiques de première étape (2 333,75 et 6,71). Une forte association avec le traitement ne garantit pas l’exclusion. | Master | — |
| 08 | [Décomposer un écart entre groupes](Causalite-08-Equite-Causale-Python.ipynb) | Séparer effets directs, indirects et association non causale ; supprimer le chemin direct ne supprime pas forcément l’écart observé. | Master | — |
| 09 | [Émuler un essai cible](Causalite-09-Hernan-Emulation-Essai-Cible-Python.ipynb) | Définir le protocole avant l’analyse. Quand un confondeur varie avec les traitements antérieurs, comparer g-formule, pondération et ajustement naïf. | Master | — |
| 10 | [Interroger des sujets simulés](Causalite-10-Science-Sociale-Automatisee-Python.ipynb) | Comparer les réponses de modèles de langage à un mécanisme vendeur connu : deux quantifications de Qwen2.5-0.5B (AWQ et GPTQ) répondent sur trois graines, soit 450 exécutions exploitables. Une sensibilité au libellé mesure le comportement du simulateur, pas celui de vendeurs humains. | Master | [10b](Causalite-10b-ML-CATE-CFRNet-TARNet-Python.ipynb) |

## Approfondissements — master et recherche

### Autour de 04 — et si les variables causales n'étaient pas données ?

| Lettre | Notebook | Ce qu'il ajoute | Prérequis en plus | Public |
| --- | --- | --- | --- | --- |
| 04b | [Apprentissage de la représentation causale](Causalite-04b-Apprentissage-Representation-Causale-Python.ipynb) | Partir d'observations basses dimensions et chercher les variables causales de haut niveau. Sans hypothèse, l'objectif de reconstruction est exactement plat sous rotation : les données fixent l'espace des latentes, pas la base. Le tableau de verdicts met parcimonie causale, modalités indépendantes et structure temporelle en concurrence sur trois mondes : chacune restaure une partie du recouvrement dans son monde et échoue dans les deux autres. | Les paliers précédents, où les variables causales sont supposées données | Master |

[Apprentissage de la représentation causale](Causalite-04b-Apprentissage-Representation-Causale-Python.ipynb) prend le problème à l'envers : jusqu'ici la série supposait les variables causales connues, on y apprenait à estimer un effet ; ici on demande comment *obtenir* ces variables. Le carnet le démontre sur des données synthétiques : sans hypothèse, tourner la base des latentes ne change rien à la reconstruction — l'objectif est exactement plat — alors que le recouvrement avec la vérité varie. La corrélation est un mauvais juge dans ce cadre, parce que la recherche de la meilleure permutation la gonfle : des bases tirées au hasard dans le même espace l'atteignent presque. La distance, elle, sépare, et le **plancher** du sous-espace fournit la borne basse honnête. Le tableau de verdicts oppose ensuite parcimonie causale, modalités indépendantes et structure temporelle sur trois mondes : chacune identifie son monde et échoue sur les deux autres, et un couple qui réussit sur une graine sur trois est rejeté par l'agrégation. Le cas anti-causal ferme la marche — l'hypothèse d'indépendance y retrouve la cause et le bruit, pas la cause et l'effet, et son recouvrement reste flatteur.

### Autour de 10 — pour qui le traitement fonctionne-t-il ?

| Lettre | Notebook | Ce qu'il ajoute | Prérequis en plus | Public |
| --- | --- | --- | --- | --- |
| 10b | [Effets conditionnels, TARNet et CFRNet](Causalite-10b-ML-CATE-CFRNet-TARNet-Python.ipynb) | Comparer des estimateurs d'effets conditionnels sur des données dont l'effet est connu. La PEHE mesure l'erreur sur les effets individuels, pas l'erreur de prédiction du résultat observé ; le classement dépend du monde où on l'éprouve. | Entraînement d'un réseau de neurones (dropout, pénalité ℓ2) | Master |

[Effets conditionnels, TARNet et CFRNet](Causalite-10b-ML-CATE-CFRNet-TARNet-Python.ipynb) compare des estimateurs sur des données dont l'effet est connu. La PEHE mesure l'erreur sur les effets individuels, pas l'erreur de prédiction du résultat observé. Sur IHDP (Hill, 2011 : 747 unités, 25 covariables), TARNet atteint une PEHE médiane de 0,281, mais ne conserve pas cet avantage sur les simulations ACIC. La leçon mesurée est la régularisation : sans dropout ni pénalité ℓ2, le même réseau finit dernier avec une PEHE de 1,484. Le classement dépend donc du monde où on l'éprouve.

### Du graphe à l'expérience

Pour mettre une identification à l'épreuve, reprendre le palier 01 avec un chemin qui contourne le médiateur. Au palier 04, augmenter l'effectif ne suffit pas à distinguer des graphes observationnellement équivalents. Au palier 07, ajouter un effet direct de l'instrument sur la réponse : le logiciel peut encore rendre un nombre alors que l'interprétation causale ne tient plus.

### Travaux pratiques de Causalite-01

1. **Ajouter un second confondeur à la backdoor** — étendre l'ensemble d'ajustement à `{aptitude, motivation}`.
2. **Rompre le critère front-door** — ajouter un chemin direct qui contourne le médiateur et vérifier que l'identification front-door échoue.
3. **Comparer effet naïf et effet ajusté** — générer un nouveau jeu à effet vrai connu, mesurer l'écart dû au confondeur.
4. **Le compromis biais-variance du transport stratifié** — refaire le transport de la tâche 4 à K ∈ {3, 20, 100} strates : biais résiduel intra-strate à petit K, variance Monte-Carlo à grand K.

### Travaux pratiques de Causalite-02

1. **Le graphe assume** — une chaîne de retail hésite entre une campagne publicitaire `P` et une baisse de prix `B`, pour une cible de chiffre de ventes `V` ; indices du terrain : les campagnes sont lancées en période de forte saisonnalité `S` (observée), qui porte aussi les ventes ; la campagne augmente la notoriété `N` (observée), qui porte les ventes ; le budget promo `B` est décidé par les mêmes équipes qui observent les ventes faiblir. Écrire le graphe DOT supposé (variables observées seulement), puis lister par écrit : (a) les chemins de porte arrière vers `P`, (b) ce que le graphe exclut explicitement, (c) l'ensemble d'ajustement attendu.
2. **L'estimand (et son nom)** — sur le second cas du carnet (application de révision, terrain latent `U`, médiateur observé `M`) : construire le `CausalModel` en déclarant `U` comme `[latent]`, puis identifier, estimer et nommer la stratégie d'identification employée ; un écart faible à `verite_scores` confirme que la stratégie ferme la bonne porte.
3. **La réfutation : le tableau de sensibilité** — reprendre le cas principal et produire le tableau de sensibilité de votre graphe : au moins trois hypothèses rétorquées (arêtes retirées ou ajoutées, différentes de celles du carnet), chacune avec son estimé et son écart à la vérité ; une phrase de lecture dit quelle hypothèse, si elle est fausse, fait le plus mal au chiffre.

### Travaux pratiques de Causalite-03

1. **Le contrefactuel inverse** — pour un étudiant non traité à `V > 0`, estimer son `Y` sous `T := 1` et comparer à son observation : aurait-il gagné au mentorat ?
2. **La CATE par sous-groupe** — déduire de la série d'écarts individuels l'effet moyen pour `V > 0.5` vs `V < -0.5`, interpréter le signe.
3. **La méthode survit-elle au tirage ?** — re-générer le monde (`seed=7`), refitter, re-mesurer moyenne et écart-type des écarts : la structure doit survivre, pas les individus.

### Travaux pratiques de Causalite-04

1. **L'ambiguïté ne se résout pas avec des données** — pour `n ∈ {500, 2000, 10000}`, constater que le CPDAG de PC garde `C–X` et `X–M` ambiguës : la classe de Markov est une borne structurelle, pas un problème de taille d'échantillon.
2. **`alpha` de PC, le compromis mesuré** — pour `alpha ∈ {0.2, 0.05, 0.01}` sur 5 seeds : arêtes parasites à `0.2`, v-structure perdue sur 2 seeds sur 20 à `n = 2000` et 5 seeds sur 20 à `n = 500` à `0.05` (mesuré sur ce monde, hors des 5 seeds prescrites), propre à `0.01` au prix de la puissance sur signaux faibles — il n'y a pas d'alpha gratuit.
3. **Diagnostiquer l'échec silencieux de LiNGAM** — sur 5 seeds gaussiens : DAG complet, faux et instable inter-seeds ; l'instabilité est le seul signal que l'hypothèse de non-gaussianité ne tient pas, la librairie reste muette.

### Travaux pratiques de Causalite-04b

1. **Reproduire la non-identifiabilité sur un autre monde** — reprendre la démonstration sur le monde multimodal : l'objectif de reconstruction y est lui aussi exactement plat sous rotation, alors que le recouvrement varie ; obtenir une variation relative nulle et un intervalle de recouvrement non dégénéré sur les bases tournées.
2. **Le cas anti-causal, à deux facteurs** — reprendre le cas anti-causal du carnet sur une graine différente et vérifier que l'hypothèse d'indépendance retrouve la cause et le bruit plutôt que la cause et l'effet : la distance à (cause, bruit) est inférieure à la distance à (cause, effet), alors que le recouvrement ne tranche pas.
3. **Le plancher est-il vraiment une borne basse ?** — sur une graine neuve, calculer le plancher du sous-espace appris et le comparer à la distance de plusieurs bases aléatoires du même sous-espace : aucune ne doit être plus proche de la vérité que le plancher.
4. **Mesurer les trois critères à la main** — sans l'organe, calculer sur la vérité terrain le kurtosis des facteurs des mondes sparse et multimodal et la diagonale de la matrice d'autocorrélation du monde temporel : la non-gaussianité ne distingue rien dans le monde sparse, distingue beaucoup dans le monde multimodal, et l'autocorrélation propre sépare les facteurs du monde temporel.
5. **Un seuil, un couple à cheval** — sur une graine neuve, mesurer le tableau de verdicts complet et examiner le couple `multimodal` / `parcimonie_causale` ; modifier l'un des seuils (par exemple le seuil du gap) et observer ce que devient le verdict : un verdict se déplace quand on déplace un seuil, c'est pourquoi il se publie avec ses seuils et ses graines.

### Travaux pratiques de Causalite-05

1. **Le rapport de forces** — renforcer le cache (`coef_u_*=1.8`) : la robustness value MONTE avec l'association observée (ça survit encore) ; affaiblir le signal (`tau=0.2, bruit_y=3.0`) : le RV passe sous le R² réel de U et le verdict bascule en ANNULABLE — c'est l'effet faible qu'on annule, pas le cache fort.
2. **L'E-value de l'IC et la taille d'échantillon** — à `n=10000` l'IC se resserre, sa borne s'éloigne de 1 et l'E-value de l'IC monte vers celui de l'estimé ; l'estimé ponctuel (biais constant de U) bouge à peine.
3. **Γ\* d'un effet plus faible** — reprendre le monde binaire à `b_x=0.2`, ré-apparier et recalculer Γ* : plus proche de 1 ; Γ\* mesure la solidité statistique face au pire des mondes, pas la vérité de l'effet.

### Travaux pratiques de Causalite-06

1. **Placebo sur la période post-traitement** — utiliser uniquement les périodes post (`t ≥ 5`) du panel sain `df_did` et estimer une différence de différences avec une fausse date d'intervention à `t = 6` : l'effet vrai étant un saut de niveau unique à `t = 5`, l'estimateur placebo doit être proche de 0 ; un résultat nettement non nul signale une dynamique d'effet (effet croissant ou décroissant, anticipation).
2. **Jouer sur la taille du donor pool** — refaire l'optimisation du contrôle synthétique sur des sous-ensembles du pool (uniquement les colonnes du vrai support `[1, 4, 6]`, un pool réduit à 5 contrôles, puis les 8 complets) et comparer `pre-RMS` et effet post estimé dans chaque cas : que gagne-t-on à élargir le pool ?
3. **Design fuzzy** — substituer au traitement déterministe au seuil une probabilité de traitement discontinue (`P(D=1)` passe de ≈ 0,1 sous le seuil à ≈ 0,8 au-dessus : compliance imparfaite) et estimer l'effet par le ratio de Wald, le saut de `E[Y]` divisé par le saut de `E[D]` au seuil, chacun des deux sauts s'estimant par le RDD sharp.
4. **Violer l'hypothèse d'exclusion** — introduire un effet direct de l'instrument sur le résultat (`Y = 2.0 X + 1.0 U + 0.5 Z + ε`) et réestimer le 2SLS : le biais par rapport au vrai 2,0 est-il vers le haut ? Que devient le test de Sargan à deux instruments si seul `Z` a un effet direct ?

### Travaux pratiques de Causalite-07

1. **L'exclusion respectée vs VIOLEE** — générer un DGP `effet_direct_z = 0.5`, vérifier que `dowhy` identifie l'estimand `iv`, et constater l'écart entre `tau dowhy` et `TAU_VRAI = 2.0` ; verdict local NON_IDENTIFIABLE en mode observation.
2. **Le F-stat comme garde-fou** — faire varier la taille d'échantillon `n ∈ {500, 1000, 2000, 5000}` sur instrument faible, observer comment le F-stat monte avec `n` (sans faire passer l'identification, qui reste structurelle).
3. **Verdict NON_IDENTIFIABLE sur DAG incomplet** — démontrer que `dowhy` identifie un estimand `iv` même quand l'exclusion est structurellement violée ; le verdict NON_IDENTIFIABLE doit venir du praticien, pas de `dowhy`.

### Travaux pratiques de Causalite-08

1. **Casser l'identité linéaire** — ajouter une interaction `A × W` dans l'équation de `Y` : l'identité simple `NDE − NIE = TE` ne tient plus, mais Lem 4.1 et Thm 4.2 (algébriques) tiennent à la précision machine.
2. **Str-DE-fair n'efface pas l'écart observé** — mettre le coefficient direct `A → Y` à zéro : NDE ≈ 0 mais la TV reste positive (canal indirect + spurieux) ; la règle des 80 % mesure l'écart, pas la discrimination directe.
3. **La règle des 80 % sur d'autres attributs du crédit allemand** — `foreign_worker` (groupe de référence minuscule : quelle confiance au ratio ?) et l'âge binarisé à 25 ans.

### Travaux pratiques de Causalite-09

1. **Ajouter une visite `t=2`** — étendre `simulate_lbp` à une troisième visite (`L2`, `A2`), la douleur de cette visite dépendant de `L1` et `A1` et l'outcome dépendant aussi de `A2` et `L2` ; relancer le benchmark à `gamma=1.2` : le biais des estimateurs naïfs augmente-t-il ?
2. **Changer le mécanisme de censuration** — faire dépendre `C` aussi de `A0`, à signe opposé, puis mesurer le biais de l'IPTW sans poids de censuration (retirer `w_cens`) et avec : que se passe-t-il quand la censuration devient très informative ?
3. **IPTW avec poids non stabilisés** — passer `stabilized=False`, exposer les poids et comparer leurs distributions (maximum, somme, histogramme) ; vérifier que le contraste, lui, ne bouge pas à la précision machine — sur des stratégies pures, le numérateur de stabilisation est constant dans chaque strate et se simplifie dans la moyenne pondérée — et conclure sur l'écart-type inter-répliques et la couverture.
4. **Double robustesse** — combiner un modèle d'outcome (g-formula) et les poids IPTW : si l'un des deux est bien spécifié, l'estimateur est sans biais ; le vérifier en mal-spécifiant volontairement le modèle d'outcome (retirer `A0:L1`).
5. **L'analyse par sous-groupe naïve** — restreindre aux patients switchers à `t=0` (`A0 == 1`) et comparer les switchers de `t=1` aux non-switchers de ce sous-groupe : ce contraste conditionnel répond à une autre question que l'essai, l'effet de `A1` parmi les switchers ; son yardstick est l'effet structurel de `A1` (bascule de `A1` seul dans l'équation de `Y`), non la vérité de l'essai ; mesurer son biais contre ce yardstick conditionnel.

### Travaux pratiques de Causalite-10

1. **Le parseur de secours** — le parseur strict compte `None` toute réponse non conforme ; écrire un parseur fallback (DECLINE/REFUSE/NO d'un côté, ACCEPT/YES/OK de l'autre, trancher seulement si un seul camp apparaît) et mesurer le taux de récupération sur une copie perturbée du registre, puis le déplacement des β̂ — sur les runs committés la conformité du format est de 1,0 : il n'y a rien à récupérer, l'exercice consiste à fabriquer les pannes que le parseur doit absorber.
2. **Les coefficients standardisés** — calculer les β* (β × σ(cause) / σ(réponse)) des trois causes sur les sujets simulés : quelle cause domine la décision du vendeur ? (comparer les amplitudes plutôt que les unités).
3. **La sensibilité au libellé** — rejouer la cellule pilote avec une paraphrase du prompt (par ex. « Would you sell your mug at that price? », offre mécanique inchangée à 0.8 × budget, sinon le β vrai ne tient plus) et mesurer combien de réponses changent : c'est le bruit de mesure propre aux sujets simulés.

### Travaux pratiques de Causalite-10b

1. **Ablation de la pénalité MMD** — balayer α ∈ {0, 0.5, 1, 2} (3 graines) et relever la PEHE à chaque α ; les sorties committées ne portent que les mesures à α = 0 et α = 1. Trouver un régime (petit α, noyau non linéaire) où CFRNet repasse devant TARNet.
2. **Ablation du tronc partagé** — définir un T-Learner neuronal (deux réseaux indépendants, un par bras, sans représentation commune) et mesurer sa PEHE contre TARNet sur les 5 graines.
3. **GANITE from scratch** — générateur de contrefactuels + discriminateur ; comparer sa PEHE à TARNet sur 3 graines.
4. **CEVAE simplifié** — VAE à facteur latent z portant confondeur et hétérogénéité ; ITE par différence de décodages à z échantillonné.
5. **Dragonnet** — tronc partagé + tête outcome + tête propension, régularisation ciblée ε ∈ {0, 0.1, 1} ; mesurer la PEHE par strate de propension.

### Quand une évaluation change de population

Supposez que le programme soit proposé en priorité au-dessous d’un seuil de notes. Les [quasi-expériences](Causalite-06-Quasi-Experimentales-Python.ipynb) invitent à étudier les élèves juste de part et d’autre du seuil. Si l’offre ne change que très peu la participation, le [problème de l’instrument faible](Causalite-07-DoWhy-Instrument-Faible-Python.ipynb) devient concret. Dans les deux cas, indiquez pour quels élèves l’effet obtenu est interprétable.

Pour élargir l’étude, rédigez le protocole de [l’essai cible](Causalite-09-Hernan-Emulation-Essai-Cible-Python.ipynb) que vous voudriez émuler. Alignez l’éligibilité, la date d’inscription et le début du suivi. Puis demandez à l’[étude des effets hétérogènes](Causalite-10b-ML-CATE-CFRNet-TARNet-Python.ipynb) quelles différences elle peut estimer entre groupes comparables. Une prédiction très fine pour un profil rarement traité peut reposer presque entièrement sur l’extrapolation du modèle.

## Installation — pratique

Les carnets Python déclarent le noyau `python3`, sauf ceux des paliers 04, 05, 06 et 07, qui déclarent `coursia-ml-training` ; les jumeaux C# (paliers 00, 01 et 06) utilisent le noyau `.net-csharp`. Voir les [dépendances de la série](../requirements.txt). `dowhy` identifie une expression à partir du graphe, l'estime puis propose des tests de réfutation ; `causal-learn` intervient dans la découverte de structure. Les réponses déjà enregistrées au palier 10 se distinguent d'une nouvelle campagne, qui nécessite un serveur de génération.

## Pour aller plus loin — recherche

Comparer [l'intervention par graphe de facteurs](../Infer/Infer-05-Causal-Inference.ipynb), [l'opérateur `pm.do`](../PyMC/PyMC-05-Causal-Inference.ipynb) et [le contrefactuel logique](../../SymbolicAI/Tweety/Tweety-11-Causal-Python.ipynb). L'[émergence causale](../../IIT/ICT-Series/ICT-04-CausalEmergence-Python.ipynb) pose une question différente : à quelle échelle décrire le système pour rendre ses transitions plus informatives ?
