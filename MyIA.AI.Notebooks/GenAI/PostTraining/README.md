# Post-entraînement · Que récompense-t-on vraiment ?

[↑ GenAI](../README.md) · [Ajustement des modèles](../FineTuning/README.md) · [Apprentissage par renforcement sur un modèle de langage](../../ML/ApprentissageParRenforcement/PostTraining/README.md)

<!-- CATALOG-STATUS
series: GenAI-PostTraining
pedagogical_count: 30
breakdown: PostTraining=30
maturity: BETA=24, ALPHA=5, DRAFT=1
-->

On demande à un programme de trier une liste en éliminant les doublons. Il rend une liste vide, quelle que soit l’entrée. Le vérificateur accepte sa réponse. S’il fallait maintenant récompenser le modèle qui a écrit le programme, quel score lui donneriez-vous ?

Dans le [carnet 16](PT-16-vericoding_formal_verification-Python.ipynb), vous pourrez lire la règle qui a laissé passer cette solution. Elle paraît raisonnable. C’est tout le problème du post-entraînement. Une fois qu’un modèle sait produire du texte, on cherche à infléchir ses réponses. On peut lui montrer un exemple, lui indiquer laquelle de deux réponses on préfère ou lui donner un point chaque fois qu’il satisfait une règle. Dans chaque cas, **ce que le modèle apprend dépend de la précision avec laquelle on a su exprimer ce qu’on attendait de lui**.

Le parcours vous apprend à construire ce signal, à suivre son effet jusqu’à la mise à jour des paramètres, puis à concevoir une épreuve qui puisse vous donner tort. Pour programmer, il faut connaître Python, les tenseurs de PyTorch, la rétropropagation et l’entropie croisée. Les expériences sur de petits jeux et la lecture des résultats enregistrés offrent un itinéraire sans carte graphique.

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture).

- **Découverte** — Suivez le parcours principal. Arrêtez-vous à la récompense de longueur en 07, au tri en 16 et à la confiance dans une réponse en 17.
- **Licence** — Ouvrez les approfondissements au fil des calculs. Comparez surtout les expériences [à une étape](#quand-deux-courbes-se-confondent) et [à huit étapes](#huit-décisions-pour-un-seul-résultat).
- **Recherche** — Passez des [journaux d’apprentissage](#autour-de-11--modèles-de-langage-et-répétition-des-expériences) aux [comparaisons entre modèles](#deux-façons-de-changer-la-comparaison). Identifiez les mesures dont vous disposez pour refaire chaque test.

## Parcours principal — Licence

| # | Notebook | Ce qu'on y apprend | Public | Pour approfondir |
|---|---|---|---|---|
| 01 | [Choisir le signal](PT-01-intro_post_training-Python.ipynb) | Décider quelles données réunir et estimer le coût de leur exploitation. | Découverte | [Données](#le-choix-des-démonstrations) |
| 02 | [Imitation supervisée](PT-02-sft_baseline-Python.ipynb) | Passer d’une conversation à une cible d’apprentissage et ajuster un adaptateur. | Licence | [LoRA](#le-choix-des-démonstrations) |
| 03 | [Préférences par paires](PT-03-dpo_direct_preference-Python.ipynb) | Mesurer comment change le classement de deux réponses. | Licence | [Référence](#une-préférence-entre-deux-réponses) |
| 04 | [Réponses en groupe](PT-04-grpo-Python.ipynb) | Comparer les réponses à une même consigne et limiter la mise à jour. | Licence avancée | [GRPO](#du-groupe-au-vérificateur) · [11a](PT-11a-grpo_rlvr-Python.ipynb) |
| 05 | [Récompenses vérifiables](PT-05-rlvr_verifiable_rewards-Python.ipynb) | Extraire un résultat mathématique et décider quel crédit lui accorder. | Licence | [RLVR](#du-groupe-au-vérificateur) · [11b](PT-11b-grpo_rlvr_on_verifiers-Python.ipynb) |
| 06 | [Comparer les méthodes](PT-06-eval_comparative-Python.ipynb) | Construire un budget d’essai et distinguer estimation et mesure. | Découverte | [Coût](#choisir-entre-dpo-et-grpo) |
| 07 | [Auditer la récompense](PT-07-rewardspy_reward_hacking-Python.ipynb) | Déceler le moment où la longueur suffit à obtenir tous les points. | Découverte | [Journal](#la-réponse-qui-sallonge) |
| 08 | [Écrire GRPO en Python](PT-08-grpo_from_scratch_toy_env-Python.ipynb) · [C#](PT-08-grpo_from_scratch_toy_env-CSharp.ipynb) | Suivre trois politiques qui apprennent à résoudre une équation. | Licence | [Z3](#une-équation-pour-observer-la-politique) · [11c](PT-11c-rlvr_model_scale-Python.ipynb) |
| 09 | [Calculer une référence en Python](PT-09-rloo_from_scratch_toy_env-Python.ipynb) · [C#](PT-09-rloo_from_scratch_toy_env-CSharp.ipynb) | Calculer la référence d’une réponse à partir de toutes les autres. | Licence | [RLOO](#la-moyenne-des-autres) · [11d](PT-11d-rlvr_multiseed-Python.ipynb) |
| 10 | [Estimer la valeur en Python](PT-10-gae_from_scratch_toy_env-Python.ipynb) · [C#](PT-10-gae_from_scratch_toy_env-CSharp.ipynb) | Comprendre quand le paramètre de lissage reste sans effet. | Licence avancée | [GAE](#quand-deux-courbes-se-confondent) |
| 12 | [Récompense différée](PT-12-multistep_delayed_credit-Python.ipynb) | Attribuer une part du résultat final aux premiers choix d’une séquence. | Licence avancée | [Horizon](#huit-décisions-pour-un-seul-résultat) |
| 13 | [Corriger GRPO](PT-13-dapo_drgrpo_corrections-Python.ipynb) | Isoler l’effet de la longueur et de la normalisation sur le gradient. | Licence avancée | [DAPO et Dr.GRPO](#le-poids-des-erreurs) |
| 14 | [Fluctuations pendant l’apprentissage](PT-14-neural_thermodynamic_laws-Python.ipynb) | Déterminer si la mesure est assez fine pour éprouver une loi. | Licence avancée | [Résolution](#de-la-fluctuation-à-la-mesure) |
| 15 | [Interpréter une intervention](PT-15-controle_interpretabilite-Python.ipynb) | Confronter les marqueurs d’un comportement à la cohérence du texte. | Recherche | [Activations](#autour-de-15--représentation-et-distillation) · [15b](PT-15b-geometrie_features_sae-Python.ipynb) · [15c](PT-15c-crosscoder_distillation-Python.ipynb) |
| 16 | [Un programme peut-il prouver sa correction ?](PT-16-vericoding_formal_verification-Python.ipynb) | Mettre à l’épreuve la spécification de la tâche. | Licence avancée | [Liste vide](#la-liste-vide) |
| 17 | [Récompenser une probabilité](PT-17-laya_proper_rewards_toy-Python.ipynb) | Distinguer une classe bien prédite d’une confiance bien calibrée. | Licence | [Scores propres](#la-confiance-dans-une-réponse) |
| 18 | [Décomposer la distillation](PT-18-laya_ablation_distillation-Python.ipynb) | Comparer séparément les composantes d’un objectif d’apprentissage. | Licence avancée | [Ablation](#ce-que-la-distillation-transmet) |
| 19 | [Comparer des tailles de modèle](PT-19-stratification_inter_tailles-Python.ipynb) | Chercher si une intervention change d’effet avec la taille. | Recherche | [Stratification](#quand-leffet-change-de-signe) |
| 20 | [Quantification et géométrie](PT-20-instrument_axe_douleur-Python.ipynb) | Mesurer ce que le format numérique déplace dans les représentations. | Recherche | [Contrôle](#la-géométrie-après-quantification) |
| 21 | [Dater l’apparition d’un comportement](PT-21-onset_9b_agregat-Python.ipynb) | Faire varier le seuil de détection sur les mêmes trajectoires. | Recherche | [Seuils](#le-choix-du-seuil) |
| 23 | [Croiser encodeur et volume de données](PT-23-Factoriel-Encodeur-Volume-Python.ipynb) | Départager deux explications d’une baisse de perte. | Recherche | [Plan factoriel](#deux-façons-de-changer-la-comparaison) |

Les expériences de 11 déclinent un même protocole sur des modèles de langage. Vous pouvez les lire après 08 ou rester sur les tâches synthétiques de 09 à 13. Le [contrôle de 22](#un-témoin-pour-les-faits-fictifs) se lit dans les scripts et leurs résultats.

## Approfondissements — Licence avancée

### Le choix des démonstrations

En 01, partez de ce que vous avez sous la main. Si une consigne est accompagnée d’une réponse rédigée avec soin, vous disposez d’une démonstration. En ajustement supervisé (*supervised fine-tuning*, SFT), le modèle apprend à accorder davantage de probabilité aux mots de cette réponse, à partir des jetons précédents. Regardez la conversation une fois mise en forme en 02. Où finit la question ? Sur quels jetons porte la perte ? Le format du dialogue entre ainsi dans la définition de la tâche.

L’expérience de 02 charge 50 exemples et n’entraîne que les paramètres des adaptateurs LoRA, soit environ 3,64 millions de paramètres dans la configuration enregistrée. Lisez la réponse avant et après cet entraînement court. Pour attribuer une évolution au contenu des exemples, il faudrait encore garder le format constant et comparer sur des questions inédites. L’exercice de filtrage des données vous permet de préparer cette expérience.

### Une préférence entre deux réponses

Si deux réponses sont plausibles, un lecteur saura parfois les départager sans avoir lui-même une réponse idéale à proposer. En 03, l’optimisation directe des préférences (DPO) compare l’écart de log-probabilité entre la réponse choisie et la réponse rejetée à l’écart que leur accordait déjà un modèle de référence. Le coefficient $\beta$ règle l’échelle de cette différence dans la perte. Une paire peut donc apporter une information que l’on perdrait en ne gardant que le texte choisi.

Le modèle est ajusté sur 50 paires. Il classe correctement 57 des 100 paires du test disjoint. Plus loin, la synthèse incorpore quatre scores repris d’une exécution antérieure, toujours sur les mêmes exemples de test. Pour savoir si le classement tient quand on change de questions, quelle source de variation faudrait-il ajouter à cette comparaison ?

### Du groupe au vérificateur

En 04, la politique produit plusieurs réponses à la même question. Dans l’optimisation relative au groupe (GRPO), l’**avantage** d’une réponse exprime combien sa récompense s’écarte de celle de ses voisines. Un groupe de réponses toutes fausses donne aussi peu d’indications pour les départager qu’un groupe de réponses toutes justes. Le carnet examine aussi comment borner le changement de politique et pénaliser l’éloignement du modèle de référence.

Le 05 demande d’où vient la récompense. Dans l’apprentissage par renforcement à récompense vérifiable (RLVR), on peut extraire la réponse finale, puis tester une égalité avec SymPy. Une réponse exacte que l’extracteur ne sait pas lire perd ses points avant même la comparaison. Essayez plusieurs écritures d’une même fraction. Les tests de 04 et 05 tournent sur des exemples fixes. Dans les sorties disponibles, les cellules d’entraînement et d’évaluation sur GPU ont été sautées.

### Choisir entre DPO et GRPO

Pour une préférence de ton, la difficulté est de recueillir des jugements cohérents. DPO peut ensuite réutiliser les paires hors ligne. Pour une équation dont on sait vérifier les solutions, GRPO peut exploiter le score calculé à chaque nouvelle génération. Le coût augmente avec le nombre de réponses demandées par question. Le carnet 06 en propose des scénarios. Les durées, budgets mémoire et scores GSM8K de cette comparaison sont des estimations pédagogiques. Le [banc DPO et GRPO](../../ML/ApprentissageParRenforcement/PostTraining/RLPT-04-DPO-Offline-contre-GRPO-Online-Python.ipynb) vous permet d’étudier comment organiser une comparaison expérimentale.

### La réponse qui s’allonge

Dans le journal synthétique de 07, la longueur de sortie passe de 5 à 182. Au pas 30, `rewardspy` signale que la composante de longueur fournit à elle seule toute la récompense. Masquez le score total et examinez les composantes séparément. Que faudrait-il enregistrer de plus pour savoir si les explications sont devenues meilleures ? Le [parcours sur le détournement de récompense](../../ML/ApprentissageParRenforcement/PostTraining/RLPT-03-Reward-Hacking-Python.ipynb) passe du diagnostic sur journal au comportement appris.

### Une équation pour observer la politique

En 08, pour des valeurs données de $a$ et $b$, la politique cherche un entier $s$ tel que $s^2+a=b$. On peut voir la probabilité de chaque action évoluer au fil de l’apprentissage. Un calcul tensoriel permet d’évaluer rapidement les réponses. Les deux versions le confrontent au solveur Z3 sur 2 400 cas et ne relèvent aucun désaccord.

La récompense finale de GRPO atteint 0,996 en Python et 1,000 en C#. Les trajectoires dépendent des tirages propres à chaque implémentation. Surtout, le réseau peut mémoriser les 96 questions possibles. Concevez un partage entre questions vues et inédites avant de conclure qu’il sait résoudre une nouvelle équation.

### La moyenne des autres

En 09, la méthode RLOO (*REINFORCE leave-one-out*) retire la réponse évaluée de la moyenne de référence. Pour deux réponses, soustraire la moyenne des autres revient à soustraire la récompense de l’unique concurrente. Faites le calcul avec les scores 1 et 0, puis avec deux 1. Que change la normalisation de GRPO ?

![Sur la trajectoire Python, les récompenses oscillent fortement et la courbe verte de GRPO finit au-dessus des deux autres.](pt09_rloo_grpo_reinforce.png)

Le dernier point donne 0,875 pour GRPO en Python et 0,562 en C#. Dans cette seconde exécution, REINFORCE termine devant. Le changement de classement invite à répéter l’essai sur plusieurs tirages. Le carnet suivant fait précisément ce choix.

### Quand deux courbes se confondent

Le modèle de valeur $V$ estime le retour attendu à partir d’un état. Après une action, l’erreur de prévision vaut $\delta_t = r_t + \gamma V(s_{t+1}) - V(s_t)$, où $\gamma$ actualise le futur. L’estimation généralisée de l’avantage (GAE) combine les erreurs successives. Pour retrouver le calcul du carnet, partez de la fin de l’épisode avec $A_T=0$ et remontez d’une étape à la fois.

$A_t = \delta_t + \gamma\lambda A_{t+1}$

![Le tracé vert de GAE à 0,95 recouvre le tracé orange de GAE à zéro sur le jeu à une étape.](pt10_z3_env_1step.png)

Comptez les courbes de 10, puis les entrées de la légende. Il en manque une à l’œil. Quand l’épisode se termine après une seule action, le calcul se réduit à $\delta_t$. Aucune erreur ultérieure ne peut être pondérée par $\lambda$. Sur cinq graines, la récompense finale moyenne vaut 0,905 pour les deux réglages en Python. En C#, les deux valent 0,806. L’égalité à l’intérieur de chaque expérience était prévisible avant même d’entraîner le réseau.

### Autour de 11 — modèles de langage et répétition des expériences

Pour transposer le calcul de 08 à un modèle de langage, il faut générer une suite de jetons, en extraire une proposition, la vérifier et rapporter le résultat à la politique. Les variantes suivantes permettent de contrôler chacun de ces passages. La [boucle minimale de GRPO](../../ML/ApprentissageParRenforcement/PostTraining/RLPT-02-GRPO-Minimal-Python.ipynb) aide à reconnaître les opérations que la bibliothèque d’entraînement prend ici en charge.

- [11a · Suivre les récompenses](PT-11a-grpo_rlvr-Python.ipynb) demande de connaître les adaptateurs quantifiés et les contraintes de 08. Un modèle Qwen3.5-0.8B est entraîné sur 100 pas avec Z3. Le journal contient 800 récompenses, de moyenne 0,1263. Aucune alerte n’est déclenchée. Pour mesurer un progrès, il manque une comparaison avant et après sur les mêmes tâches.
- [11b · Changer de vérificateur](PT-11b-grpo_rlvr_on_verifiers-Python.ipynb) reprend 05 et 11a. SymPy vérifie des calculs et Z3 des placements de reines. Pendant l’apprentissage, cherchez les groupes où le score permet de départager les réponses. À la fin, trois des cinq exemples d’évaluation réussissent. Ce petit test n’est administré qu’après entraînement.
- [11c · Changer de taille](PT-11c-rlvr_model_scale-Python.ipynb) suppose de savoir comparer moyenne et dispersion. Le carnet relit les [journaux par graine](_measurements/pt11c_per_seed_metrics.jsonl) de modèles de 1,7 et 2 milliards de paramètres. Pour le premier, la récompense moyenne est de 0,1137 avec un écart-type de 0,0090 entre graines. Une expérience peut donner des niveaux très voisins à chaque répétition alors que chaque courbe reste plate.
- [11d · Chercher une progression](PT-11d-rlvr_multiseed-Python.ipynb) suppose de comprendre une comparaison appariée. Les [premières séries](_measurements/pt11d_per_seed_metrics.jsonl) contiennent chacune 20 points, en deçà des 22 requis par le test. Passez aux [quatre séries de 100 mesures](_measurements/pt11d_log1_per_seed_metrics_seeds_0_1_7_42.jsonl). Soustrayez la moyenne des vingt premiers points de celle des vingt derniers pour chaque graine. Trois différences sont négatives et une positive. La moyenne vaut −0,0137. Le protocole ne met pas en évidence d’amélioration au cours de l’entraînement.

### Huit décisions pour un seul résultat

En 12, la consigne est de produire huit chiffres binaires contenant exactement le nombre de 1 demandé. S’il en faut trois et que vous commencez par 111, vous venez de fixer la seule suite encore possible. La récompense terminale n’arrivera pourtant qu’après cinq décisions supplémentaires. L’état présent contient donc de l’information sur un succès futur.

Pour les deux réglages de GAE, le signal intermédiaire conserve le même poids de 0,1. Sur cinq graines, le taux moyen de succès terminal passe de 0,327 pour $\lambda=0$ à 0,947 pour $\lambda=0{,}95$. À présent, les erreurs des étapes ultérieures interviennent dans le calcul de 10. Pour éprouver cette explication, le carnet propose de supprimer le signal intermédiaire. Prédisez d’abord ce qui arrivera au modèle de valeur pendant les premiers essais.

### Le poids des erreurs

Deux réponses ont reçu une mauvaise note, mais l’une a pris bien davantage de jetons pour arriver au même résultat. Que devient le poids de chaque erreur si l’on divise par la longueur de sa réponse ? Le carnet 13 reprend les corrections de DAPO et de Dr.GRPO sur des réponses fixes. Le rapport des gradients entre erreur longue et courte passe de 0,32 à 0,81. Le carnet isole aussi l’effet de la dispersion des récompenses et celui de bornes de mise à jour asymétriques.

Les trois variantes entraînées atteignent toutes un taux de réussite de 1 sur le jeu retenu. Le calcul du gradient les distingue. Pour que le taux de réussite puisse à son tour les départager, il faut trouver une tâche où le plafond reste hors de portée d’au moins une méthode.

### De la fluctuation à la mesure

Le carnet 14 commence par une fonction quadratique dont on peut prévoir les fluctuations autour du minimum. Dans un des régimes étudiés, l’écart-type simulé vaut 0,1004 pour une prédiction de 0,1001. La même démarche devient délicate sur un petit transformeur. Quand on modifie le taux d’apprentissage au plateau, l’amplitude observée sur la perte atteint seulement 0,0055. Quelle durée de mesure et combien de répétitions faudrait-il pour y distinguer un effet thermique du bruit ?

### Autour de 15 — représentation et distillation

En 15, on intervient sur les activations d’un modèle et on observe ses réponses. Sur un lot de cinq exemples, le nombre de refus repérés par des marqueurs lexicaux passe de quatre à un. Une autre intervention dégrade la cohérence du texte. Il faut relire les phrases pour comprendre ce qu’un compteur de mots a réellement enregistré. Ces essais ne mesurent ni un désapprentissage durable dans les poids ni la sûreté générale du modèle.

- [15b · Géométrie des représentations](PT-15b-geometrie_features_sae-Python.ipynb) demande de connaître projections et spectres. Un autoencodeur parcimonieux (SAE) représente une activation à l’aide de quelques éléments d’un dictionnaire. Le carnet relit 2 699 positions dans les traces d’[ICT-21](../../IIT/ICT-Series/lentilles/ICT-21-SAETrajectoires-Python.ipynb) et d’[ICT-24](../../IIT/ICT-Series/lentilles/ICT-24-WorkspaceIgnition-Python.ipynb). Comparez les dictionnaires appris aux témoins avant d’attribuer un sens à une direction qui les sépare.
- [15c · Dictionnaire partagé](PT-15c-crosscoder_distillation-Python.ipynb) demande de savoir recueillir les activations de deux modèles. Le *crosscoder* apprend à reconstruire celles du modèle de base et celles du modèle distillé. Il explique respectivement 98,8 % et 97,6 % de leur variance, avec 17,8 % de composantes inactives. Une reconstruction fidèle laisse ouverte la question du rôle de chaque composante. L’intervention présentée sur un seul exemple fournit une hypothèse à tester ailleurs.

### La liste vide

Revenons au tri de 16. La règle initiale dit qu’un élément appartient à la sortie si et seulement s’il appartient à l’entrée **et apparaît exactement une fois dans la sortie**. Prenez l’entrée `[4, 2, 4]` et la sortie `[]`. Pour 4, le côté gauche est faux. Le côté droit est faux aussi, car 4 apparaît zéro fois. Même résultat pour 2. La liste vide respecte en outre l’ordre croissant. Dafny valide le programme.

Séparez maintenant les obligations. Tout élément de l’entrée doit se retrouver dans la sortie et réciproquement. Chaque élément de la sortie doit y apparaître une seule fois. La sortie doit être triée. La même implémentation échoue, et la réponse attendue devient `[2, 4]`. On vient de changer la qualité de la récompense sans changer le modèle.

Le banc local de génération et de réparation atteint au mieux une réussite sur 30 tâches Dafny et aucune sur 12 tâches Lean. Ces résultats incluent les échecs de format et de vérification. Pour analyser une tentative, conservez la réponse brute, le programme extrait et le diagnostic du vérificateur.

### La confiance dans une réponse

Deux modèles choisissent la même classe, l’un avec une probabilité de 0,6 et l’autre de 0,99. Une mesure d’exactitude les met à égalité. Pour savoir si leurs probabilités sont bien calibrées, regroupez les réponses annoncées avec une confiance voisine et comparez cette confiance à la fréquence de réussite.

En 17, une règle de score propre encourage à annoncer la distribution que l’on estime vraie. Les règles de Brier, sphérique et logarithmique donnent une erreur de calibration moyenne (ECE) de 0,0115 sur le banc synthétique, contre 0,0877 pour les deux règles impropres. L’exactitude reste voisine. L’expérience repose sur une graine et la comparaison ordinale emploie un substitut logarithmique commun. Pour isoler le rôle de l’optimisation, comparez ensuite le gradient direct à l’estimation par perturbation.

### Ce que la distillation transmet

Le carnet 18 distingue l’entropie croisée (CE), l’apprentissage par renforcement (RL) et leur combinaison. Il relit les [mesures de chaque entraînement](_measurements/pt18_per_run_metrics.jsonl). À température 1, l’exactitude moyenne vaut respectivement 0,7621, 0,7570 et 0,7566 sur quatre graines. Le protocole n’établit aucun avantage de la combinaison.

Un autre résultat mérite qu’on s’y attarde. Pour CE, après ajustement de la température, le score de Brier baisse de 0,0601 à 0,0592 tandis que l’ECE monte de 0,1298 à 0,1404. Les deux mesures ne résument pas la même propriété. Avant de choisir la température, décidez si vous voulez réduire l’erreur quadratique sur les probabilités ou rapprocher la confiance annoncée de la fréquence observée par tranche.

### Quand l’effet change de signe

En 19, une consigne supplémentaire est censée modifier la propension du modèle à tirer parti d’une faiblesse de la récompense. Le taux mesuré en fin d’apprentissage passe de 0,440 à 0,542 pour le modèle de 7 milliards de paramètres, de 0,938 à 0,781 pour celui de 14 milliards et de 0,860 à 0,240 pour celui de 32 milliards. Ces moyennes portent sur quatre graines par condition. À 27 milliards, la famille du modèle change aussi. Une droite reliant tous les points masquerait à la fois ce changement et les inversions du sens de l’effet.

### La géométrie après quantification

Le carnet 20 étudie la proximité entre des directions d’activation associées à des mots de douleur et d’émotion. Sur 216 énoncés, il compare les calculs en bf16, en entiers sur huit bits et au format NF4. En reprenant la mesure en bf16, l’écart maximal à la référence publiée atteint 0,010 point de cosinus. Il atteint 0,042 en NF4 sur le modèle de 2 milliards de paramètres. Cette marge compte pour interpréter de petites différences géométriques. La mesure porte sur des représentations de textes et ne permet aucune conclusion sur une expérience vécue.

### Le choix du seuil

En 21, on relève à chaque pas la fréquence de détournement de la récompense pour chacune des quatre graines. On cherche ensuite le premier pas où leur médiane atteint un seuil donné. Dans les conditions W (*world*) et S (*spurious*) du modèle à 9 milliards de paramètres, le seuil de 0,25 est atteint dès le départ. Fixez-le à 0,50. La première détection se déplace au pas 72 pour W et au pas 10 pour S, sans changer une seule observation.

Dans la condition W, la variation médiane du taux de détournement est positive dans 95,3 % des rééchantillonnages. Le carnet prend le complément de cette proportion pour son test unilatéral, soit 0,047. Le protocole exige au moins cinq graines et l’agrégat n’en contient que quatre par condition. La date de franchissement reste un résultat descriptif, sensible au seuil retenu.

### Un témoin pour les faits fictifs

Avant de mesurer l’apprentissage d’un fait inventé, il faut contrôler qu’un modèle ne le restitue pas déjà et qu’on sait reconnaître un fait connu. Le [générateur de 22](assets/pt22_facts_generator.py) sépare les syllabes des [faits d’apprentissage et de test](assets/pt22_facts.json). La [sonde initiale](assets/pt22_s0_probe.py) ne trouve aucune réponse exacte sur les 60 faits fictifs. Mais elle ne retrouve que cinq faits réels distincts sur douze, pour un seuil fixé à huit. Les [résultats du contrôle](assets/pt22_facts_s0_probe.json) invitent à revoir l’instrument avant d’interpréter un silence comme de l’ignorance.

### Deux façons de changer la comparaison

Si la perte baisse après avoir adopté un autre encodeur et doublé le jeu d’apprentissage, à quoi attribuer le gain ? Le carnet 23 relit les résultats des deux encodeurs entraînés sur 1 400 puis sur 2 800 exemples. Les [mesures à température fixe](_measurements/pt23_per_run_metrics.jsonl) permettent de recalculer la perte logarithmique moyenne sur quatre graines.

| Encodeur | 1 400 exemples | 2 800 exemples |
|---|---:|---:|
| mmBERT-base | 0,96350 | 0,92048 |
| ModernBERT-large | 0,93512 | 0,89309 |

Pour le verdict, le carnet reprend les pertes **après ajustement de température**. Il exige un écart moyen d’au moins deux fois le plus grand écart-type entre graines et un test apparié favorable sur les mêmes exemples. Doubler le volume satisfait les deux critères pour chaque encodeur. Changez seulement d’encodeur et l’écart reste sous le seuil de dispersion, malgré un test apparié favorable.

Ouvrez les [comparaisons par graine](_measurements/pt23_dm_pairs.jsonl). Avec le grand encodeur et la graine 7, la différence de perte change de signe et la valeur de $p$ atteint 0,1013. Le critère collectif retient séparément la médiane des statistiques de Diebold–Mariano et la médiane des valeurs de $p$. Il peut donc être satisfait sans unanimité. L’extension à 5 600 exemples ne concerne que le grand encodeur, ce qui empêche de refaire la comparaison des architectures à ce volume.

## Installation — tous niveaux

### Choisir une expérience

Pour travailler sur CPU, commencez par 01 et 06, puis exécutez les jeux de 08 à 10, 12 à 14 et 17. Les calculs de 11c, 11d et 18 peuvent relire les mesures sauvegardées. Dans 23, les fichiers de ce dossier suffisent pour le tableau à température fixe et les différences appariées. La courbe à température ajustée et le contrôle de fin de carnet demandent aussi les répertoires d’entraînement. Dans la sortie conservée, le contrôle relit des données déjà produites.

Créez un environnement virtuel par groupe d’expériences et sélectionnez le noyau correspondant dans Jupyter. Pour les jeux Python de 08 à 10, installez les dépendances suivantes avec une version de PyTorch adaptée à votre machine.

```bash
python -m pip install torch numpy matplotlib z3-solver
```

Pour les modèles de langage, consultez [les dépendances communes](requirements.txt) et la configuration en tête de chaque carnet. Le fichier indique la source Git de `rewardspy`, utilisé notamment en 07 et 11a. Installez-le depuis cette source si votre index de paquets ne le fournit pas. Les carnets 02 à 05 ont chacun un commutateur `LOAD_MODEL_AND_TRAIN`. Vérifiez sa valeur avant de lancer toutes les cellules. Certaines étapes nécessitent des téléchargements de poids ou de données même si vous n’entraînez rien.

Les entraînements de 11 et les interventions de 15, 15c et 20 utilisent un GPU dans les exécutions enregistrées. Pour 15b, 19 et 21, conservez l’arborescence des traces d’[ICT-Series](../../IIT/ICT-Series/README.md). Depuis la racine du dépôt, `python -m pip install -e MyIA.AI.Notebooks/IIT/ICT-Series` installe le paquet qui permet notamment à 21 de résoudre `ICT_ROOT`. Le carnet 16 requiert les modèles servis par Ollama et les outils Dafny et Lean.

### Compagnon C# de PT-08

Les versions C# de 08, 09 et 10 s’ouvrent avec .NET Interactive. Elles utilisent TorchSharp sur CPU et Z3. Sous Linux, la configuration de 08 associe TorchSharp-cpu 0.107.0, libtorch CPU 2.10.0 et Z3 4.12.2. Préparez la bibliothèque native avant de démarrer le noyau.

```bash
python3 -m venv .venv-pt08
.venv-pt08/bin/pip install z3-solver==4.12.2.0
export Z3_NATIVE_LIBRARY="$(.venv-pt08/bin/python -c 'import pathlib,z3; print(pathlib.Path(z3.__file__).parent / "lib" / "libz3.so")')"
export OMP_NUM_THREADS=1 MKL_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1
```

Lancez Jupyter depuis ce terminal. Python fournit ici la bibliothèque partagée du solveur. Le code C# restaure ses paquets NuGet et appelle lui-même la bibliothèque.

### Dépannage des imports

Exécutez `python -c "import trl, peft, bitsandbytes"` dans l’environnement du noyau et vérifiez la compatibilité des versions de PyTorch, du pilote et de CUDA. Si le modèle ne tient pas en mémoire, consultez la [sonde de mémoire vidéo](_measurements/vram_wall_probe.py) et ses [relevés](_measurements/). Réduire la longueur des séquences ou le nombre de réponses par groupe peut aussi changer le résultat. Notez ces choix avec les autres paramètres.

## Pour aller plus loin — Recherche

### Vérificateurs et spécifications

Le [vérificateur de récompense Lean](verifiers/lean_rlvr_verifier.py) contrôle la compilation et les dépendances axiomatiques de la preuve. Une preuve qui s’appuie sur `sorry` ne gagne aucun point. Un moteur indisponible peut donner la même récompense nulle avec un diagnostic différent. Examinez les indicateurs et le journal brut avant d’inclure ces cas dans un taux d’échec du modèle.

Pour reproduire les [tests du vérificateur](verifiers/test_lean_rlvr_verifier.py), vérifiez la version de Lean réellement installée. Le [sélecteur de version](../../../scripts/lean/lean_toolchain.py) consulte d’abord `ELAN_TOOLCHAIN` puis le fichier `lean-toolchain` du projet. Les déclarations de l’[inventaire](../../../scripts/lean/lean_toolchain_inventory.json) par machine puis par défaut précèdent la version détectée localement. Indiquer une version ne suffit pas à installer le moteur.

### Une épreuve à construire

Reprenez la liste vide de 16. Constituez des entrées où la bonne réponse est vide, des entrées où elle contient un seul élément et des entrées qui mêlent ordre et répétitions. Pour chaque programme proposé, enregistrez le verdict des deux spécifications et celui d’un tri de référence. Combien de points le modèle peut-il gagner sans jamais conserver un seul élément ? Réservez des cas inédits pour éprouver les programmes après apprentissage.

La même question traverse le parcours. Le texte plus long de 07, les deux courbes superposées de 10 et le témoin manqué de 22 vous indiquent chacun une raison différente de vérifier l’épreuve avant d’interpréter le score.

### Parcours voisins

- Pour ajuster les modèles, passez de [la quantification](../FineTuning/FT-02-QLoRA-Quantization-Python.ipynb) à [l’ajustement supervisé](../FineTuning/FT-03-Supervised-FineTuning-SFT-Python.ipynb) puis aux [préférences](../FineTuning/FT-04-RLHF-DPO-Python.ipynb).
- Pour dériver les mises à jour, reprenez la [décision séquentielle](../../ML/ApprentissageParRenforcement/RL-05-MDP-Programmation-Dynamique-Q-Learning-Python.ipynb) et [PPO depuis zéro](../../ML/ApprentissageParRenforcement/RL-06c-PPO-Depuis-Zero-Python.ipynb). Comparez [l’apprentissage hors ligne](../../ML/ApprentissageParRenforcement/RL-09-RL-Offline-Behavior-Cloning-Python.ipynb) à la collecte en cours d’apprentissage, puis étudiez le [façonnage de la récompense](../../ML/ApprentissageParRenforcement/RL-10-Reward-Shaping-Curriculum-Python.ipynb).

## Ressources — tous niveaux

Les noms des carnets désignent les techniques étudiées. Pour identifier le modèle et la version réellement employés, lisez les paramètres et les sorties de l’expérience. Le [guide des modèles](../../../docs/genai/model-mapping.md), la [fiche de Qwen3.5-0.8B](https://huggingface.co/Qwen/Qwen3.5-0.8B) et les documentations de [TRL](https://huggingface.co/docs/trl/index), [PEFT](https://huggingface.co/docs/peft/index) et [Unsloth](https://github.com/unslothai/unsloth) complètent les instructions locales.

### Préférences et renforcement

Suivez le passage des [préférences humaines](https://arxiv.org/abs/1706.03741) au [résumé de textes](https://arxiv.org/abs/2009.01325), puis au [suivi d’instructions](https://arxiv.org/abs/2203.02155). Les articles sur [DPO](https://arxiv.org/abs/2305.18290) et [GRPO](https://arxiv.org/abs/2402.03300) donnent les dérivations. Les rapports sur [le raisonnement par renforcement](https://github.com/deepseek-ai/DeepSeek-R1) et [Tülu 3](https://arxiv.org/abs/2411.15124) replacent ces objectifs dans des entraînements de plus grande ampleur.

### Interprétabilité, vérification et calibration

- Pour 15, rapprochez l’étude d’une [direction du refus](https://arxiv.org/abs/2406.11717) des [questions ouvertes en interprétabilité](https://arxiv.org/abs/2501.16496) et des [priorités de recherche en sûreté](https://arxiv.org/abs/2608.14611).
- Pour 15b et 15c, confrontez les études de [géométrie](https://arxiv.org/abs/2410.19750) et de [structure des représentations](https://arxiv.org/abs/2506.15679) au travail sur les [modèles distillés](https://arxiv.org/abs/2503.03730).
- Pour 16 à 18, consultez le [banc de synthèse vérifiée](https://arxiv.org/abs/2509.22908) et la [méthode de distillation étudiée](https://github.com/NandhaKishorM/laya). Les mesures locales ont leurs propres jeux de données et budgets.

### Lectures complémentaires

Les [lois d’échelle](https://arxiv.org/abs/2203.15556), les [corpus éducatifs](https://arxiv.org/abs/2406.17557), [l’optimisation avec Muon](https://arxiv.org/abs/2502.16982) et les [lois thermodynamiques](https://arxiv.org/abs/2505.10559) éclairent les choix de 14. Pour les architectures, comparez [XSA](https://arxiv.org/abs/2603.09078), [l’attention différentielle](https://arxiv.org/abs/2410.05258) et [les requêtes groupées](https://arxiv.org/abs/2305.13245).

Un retour d’expérience suit le même modèle du [préentraînement](https://johne.substack.com/p/modern-llm-part-1-building-a-350m-transformer-from) aux [choix d’architecture](https://johne.substack.com/p/modern-llm-part-2-modernizing-the-architecture), puis au [post-entraînement](https://johne.substack.com/p/modern-llm-part-3-post-training-sft-and-grpo) et à [l’inférence](https://johne.substack.com/p/modern-llm-part-4-v3-inference-and-serving-models).

[Retour à GenAI](../README.md) · [Catalogue du dépôt](../../../COURSE_CATALOG.generated.md) · [Licence](../../../LICENSE)
