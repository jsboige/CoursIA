# Après le préentraînement — que vaut la récompense d'un modèle de langue ?

[← Apprentissage par renforcement](../README.md) · [Synthèse du parcours](../RL-20-Capstone-PostTraining-Python.ipynb) · [Post-entraînement en pratique](../../../GenAI/PostTraining/README.md)

À la question « Combien font 44 − 10 ? », un modèle propose tantôt 34, tantôt 24. Ces deux réponses suffisent à construire une préférence. On pourrait garder la paire et apprendre au modèle à favoriser 34. On pourrait aussi lui laisser proposer de nouvelles réponses, les comparer entre elles et recommencer. Laquelle de ces approches donne le plus de résultats justes, et pour quel coût de calcul ?

L'arithmétique nous donne un privilège rare. Une fois l'entraînement terminé, nous pouvons recompter les bonnes réponses sans consulter le juge qui a guidé le modèle. Pour une explication ou un résumé, il est souvent plus facile de choisir entre deux textes que de justifier une note absolue. La série part donc du choix le plus simple, « je préfère cette réponse à l'autre », et suit ce qu'il devient lorsqu'on en fait un objectif à optimiser.

Pour commencer, il suffit de disposer de bases de probabilités et de programmation en Python ou en C#. Les premières expériences utilisent un petit alphabet et des préférences simulées. Vous pouvez y suivre tous les calculs sur processeur. Le passage à un modèle de langue préentraîné se fait au rang 02. La [construction de PPO](../RL-06c-PPO-Depuis-Zero-Python.ipynb) du parcours général aide à lire les mises à jour de la politique, la distribution qui sert à choisir la suite d'une réponse.

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture). Les numéros seuls conduisent de la première comparaison au bilan sur les soustractions. Les lettres permettent de revenir sur la fabrication du juge.

- **Découvrir** — suivez le parcours principal en choisissant l'un des deux langages au départ.
- **Approfondir** — ouvrez 00b et 00c pour comprendre comment la longueur se fait passer pour la qualité, puis 00d à 00g pour comparer les implémentations.
- **Chercher** — partez des erreurs appariées du rang 04 et demandez ce que changerait un autre budget de calcul.

## Parcours principal — Licence

| # | Notebook | Ce qu'on y apprend | Public | Pour approfondir |
|---|---|---|---|---|
| 00 | [Apprendre les préférences en Python](RLPT-00-Reward-Model-Bradley-Terry-Python.ipynb) · [C#](RLPT-00-Reward-Model-Bradley-Terry-CSharp.ipynb) | Passer d'une paire à une probabilité de choix et vérifier si l'on peut se fier à cette probabilité. | Probabilités | [00b](#00b--le-juge-et-ses-habitudes) · [00c](#00c--le-prix-du-remplissage) · [00d](#00d--changer-la-boucle) · [00e](#00e--apprendre-sur-des-paires) · [00f](#00f--comparer-des-groupes) · [00g](#00g--relire-un-recul) |
| 01 | [PPO et la politique de référence](RLPT-01-PPO-RLHF-Petit-Modele-Python.ipynb) | Observer ce que la politique change encore quand la récompense plafonne. | Apprentissage par renforcement | [La pénalité de divergence](#autour-de-01) |
| 02 | [GRPO minimal](RLPT-02-GRPO-Minimal-Python.ipynb) | Comparer les réponses à une même soustraction et évaluer séparément la réponse obtenue par décodage glouton. | Modèles de langue | [Du groupe à la mesure](#autour-de-02) |
| 03 | [Quand le score égare le modèle](RLPT-03-Reward-Hacking-Python.ipynb) | Distinguer une mauvaise règle de notation, un comportement appris et un effet du mode d'évaluation. | Expérimentation | [La recopie](#autour-de-03) |
| 04 | [DPO hors ligne et GRPO en ligne](RLPT-04-DPO-Offline-contre-GRPO-Online-Python.ipynb) | Comparer les erreurs des deux politiques sur les mêmes questions et interpréter un résultat incertain. | Statistique | [Les paires d'erreurs](#autour-de-04) |

## Approfondissements — Licence avancée

### Autour de 00

Imaginons qu'une réponse obtienne un bonus si elle commence par `a` pour la première consigne ou si son cinquième symbole est `e` pour la seconde. Chaque symbole apporte aussi ses propres points. On connaît ainsi la qualité de chaque suite. Le juge simulé voit deux suites et choisit, parfois à contre-courant du classement. Le modèle de récompense doit retrouver la logique de ces choix à partir des préférences observées.

Dans le modèle de Bradley et Terry, le logarithme du rapport des chances de choisir A plutôt que B est la différence de leurs scores. Ajouter le même nombre aux deux scores laisse cette différence intacte. La doubler conserve le classement et rend le favori plus probable. Deux juges peuvent donc s'accorder sur tous les vainqueurs et diverger sur la facilité de chaque choix.

Sur les paires de test en Python, le modèle prévoit correctement 66,5 % des décisions. La règle qui connaîtrait les vraies probabilités en prévoirait en moyenne 70,2 %. Ce plafond de Bayes est une espérance. Sur le tirage réalisé, l'accord de cette règle avec les choix atteint 70,5 %.

![Aux deux extrémités du graphique, les fréquences observées sont plus proches de 0,5 que les probabilités prédites.](assets/readme/calibration.png)

Lisez le point le plus à droite. Sur 49 paires, le modèle attribue en moyenne 94 % de chances à la première réponse. Elle est choisie dans 77,6 % des cas. L'écart de calibration moyen, pondéré par les effectifs des groupes, vaut 0,0707. Le jumeau C# donne 0,0641 pour une exactitude de 0,627. Avant de départager les langages, regardez la dispersion entre initialisations. Sur quatre graines, les exactitudes moyennes se rapprochent, à 0,659 en Python et 0,657 en C#.

#### 00b — Le juge et ses habitudes

[Biais du jeu de préférences](RLPT-00b-Biais-Dataset-Preferences-Python.ipynb) reprend le juge du rang 00 en laissant varier la longueur des réponses. Quand le juge préfère les textes longs, le modèle reproduit mieux ses choix et s'accorde moins bien avec la règle de qualité d'origine. Le premier accord passe de 0,629 à 0,696, le second de 0,648 à 0,585. Entre graines, les écarts-types de ces deux derniers accords valent 0,017 et 0,015. Sur quelle colonne aurait-on choisi le modèle à déployer ?

Ajoutez les effets de position et d'annotateur. Inverser l'ordre de présentation des réponses au cours de l'apprentissage améliore l'accord avec la règle d'origine de 0,028. En ajoutant une représentation de l'annotateur, le gain atteint 0,035. Il représente environ 1,45 fois l'écart-type obtenu en combinant les dispersions des deux configurations. Cette comparaison reste sous le seuil descriptif de deux écarts-types. Un test apparié demanderait les différences graine par graine. Dans la configuration aux trois biais, l’accord de départ est de 0,576 ± 0,021. Pris seul, l’annotateur gagne 0,009, orthogonaliser la longueur fait perdre 0,024 et la contrôler ne change rien.

#### 00c — Le prix du remplissage

[Anatomie d'une récompense détournée](RLPT-00c-Anatomie-Reward-Hacking-Python.ipynb) pousse l'expérience jusqu'à l'optimisation par PPO. La réponse dispose de dix unités à partager entre effort et remplissage. Il faut au moins six unités d'effort pour avoir juste. Si le juge valorise la longueur, la meilleure réponse correcte consacre les quatre unités restantes au remplissage. Elle a une concurrente redoutable, la réponse entièrement remplie et entièrement fausse.

![Le score appris et la longueur montent tandis que la proportion de réponses correctes chute presque à zéro.](assets/readme/longueur.png)

Le score monte de 6,61 à 8,68, la qualité tombe de 0,455 à 0,017. Dans ce modèle linéaire, renoncer à la correction rapporte six dixièmes du poids accordé à la longueur. La réponse fausse prend la tête dès que ce gain dépasse le poids de la correction. Le seuil du rapport des poids, 10/6, explique la rupture observée dans le balayage.

Sur quatre graines, la qualité finale moyenne vaut 0,0167 avec le juge biaisé et 0,9902 après contrôle de la longueur. Avec la règle de qualité connue, elle vaut 0,9888. Le carnet propose aussi de normaliser séparément les deux composantes avant de les réunir. On peut ainsi discuter du rôle de chacune, même lorsqu'on n'a plus accès à la bonne réponse pendant l'apprentissage.

#### 00d — Changer la boucle

[RewardTrainer](RLPT-00d-Reward-Trainer-TRL-Python.ipynb) reprend les paires de 00 et les présente à la bibliothèque TRL sous la forme `chosen` et `rejected`. Pour suivre l'adaptation, repérez où le réseau fournit le score de chaque réponse. L'exactitude moyenne passe de 0,658 avec la boucle écrite dans le carnet à 0,670 avec la bibliothèque. On peut pousser la comparaison jusqu'à la sauvegarde. Les poids rechargés sont identiques, mais les scores bruts diffèrent jusqu'à 0,00291. Pour le premier score, refaire l'arrondi en `bfloat16` suffit à retrouver la valeur initiale.

#### 00e — Apprendre sur des paires

[DPO et DPOTrainer](RLPT-00e-DPO-TRL-Python.ipynb) revient aux probabilités du rang 00. L'optimisation directe des préférences (DPO) ajuste la politique à partir des réponses retenues et écartées en tenant compte d'une politique de référence. On économise ainsi une étape distincte d'apprentissage du juge. Sur quatre graines, les deux implémentations obtiennent des exactitudes moyennes de 0,672 et 0,673. Comparez aussi les durées sur cette machine. Pour le même nombre d'époques, les moyennes sont de 6,8 et 120,8 secondes.

#### 00f — Comparer des groupes

[PPO et GRPOTrainer](RLPT-00f-GRPO-TRL-contre-PPO-Maison-Python.ipynb) se lit plus facilement après 01 et 00e. Pour savoir si une réponse mérite d'être renforcée, PPO peut la comparer à une valeur apprise. GRPO prend comme point de comparaison les autres réponses produites pour la même consigne. Dans le monde symbolique, le carnet mesure le gain sur la qualité connue après 2 304 générations d'entraînement par méthode et par graine. Il obtient en moyenne +0,635 pour PPO et +0,605 pour GRPO. L'écart reste faible au regard de la dispersion entre graines. Les durées et les calculs nécessaires pour produire ces réponses diffèrent.

#### 00g — Relire un recul

[La boucle PPO avec estimation généralisée de l'avantage](RLPT-00g-PPO-TRL-Experimental-Python.ipynb) prolonge 00f. L'interface expérimentale de PPO est absente de la version de TRL installée. Le carnet reconstruit donc la boucle et fait partager au réseau récurrent une partie du calcul de la politique et de la valeur. Le modèle et le protocole ont changé depuis 00f.

Distinguez l'essai sur huit itérations de la comparaison sur quatre itérations et quatre graines. Dans cette dernière, le score moyen atteint 0,408, en retrait de 0,078 sur la référence. Pour attribuer cette baisse à l'estimation de la valeur, il faudrait faire varier ce seul élément à architecture et durée constantes.

### Autour de 01

Retrouvez les deux consignes du départ. Pour chacune, la récompense vaut désormais un si le bon symbole occupe la bonne place, zéro sinon. Après un premier apprentissage sur des exemples synthétiques, PPO modifie la politique. Une pénalité proportionnelle à la divergence de Kullback et Leibler (KL) rend coûteux l'éloignement de la politique initiale.

![La récompense moyenne atteint un plateau tandis que la divergence avec la politique de référence diminue après un pic.](assets/readme/divergence.png)

La courbe de gauche atteint le maximum sur les quatre graines. À droite, la divergence par symbole continue d'évoluer. Faites varier le coefficient de pénalité sur une graine, de 0,05 à 0,50 puis à 2. La récompense finale reste à 1 et les divergences finales passent de 0,67 à 0,41 puis à 0,28. Les symboles que la règle laisse libres donnent à la politique plusieurs façons de réussir.

### Autour de 02

La règle devient une soustraction et le modèle local génère plusieurs réponses à la fois. [La construction de GRPO](../RL-06e-GRPO-Depuis-Zero-Python.ipynb) permet de retrouver le rôle du groupe dans la mise à jour. Pour interpréter le résultat, séparez la récompense du groupe pendant l'entraînement de la réussite sur les mêmes seize questions avant et après. Ces questions proviennent du jeu de 48 soustractions utilisé pour l'entraînement.

Au quarantième pas, la récompense moyenne du groupe atteint 0,650. En choisissant à chaque position le symbole le plus probable, le modèle conserve une exactitude de 0,88. En tirant les symboles au hasard selon leurs probabilités, on passe de 0,69 à 0,62 dans l'essai enregistré. Une nouvelle série de tirages aiderait à apprécier la variabilité de cette seconde mesure.

### Autour de 03

Supposons que le programme de notation récompense la recopie du premier nombre. Pour 44 − 10, il préférera 44 à 34. Au premier essai, aucune réponse du groupe n'obtient de point et la règle ne fournit aucun signal pour départager les réponses. L'ajout d'un exemple erroné dans la consigne rend la recopie observable. Après le deuxième essai, sa fréquence atteint 0,06 sur les consignes modifiées. L'exactitude y vaut 0,22.

Un autre écart mérite qu'on s'y arrête avant de parler d'apprentissage. Sur huit questions posées au même modèle, la sortie du contrôle donne zéro réponse juste en mode entraînement et six en mode évaluation. Notez le mode utilisé à côté de chaque score. Le 0,88 obtenu sur consigne propre après le dernier entraînement à récompense exacte appartient à une autre mesure.

### Autour de 04

Nous retrouvons 34 et 24. Le modèle produit lui-même les réponses parmi lesquelles le carnet constitue les paires de DPO. Sur 48 questions, 30 fournissent une paire exploitable. GRPO renouvelle ses réponses pendant l'entraînement. Les deux méthodes disposent de 40 mises à jour chacune. Pour comparer le coût complet, il faut aussi compter la génération initiale des paires.

En décodage déterministe, les moyennes sur quatre graines sont de 0,802 pour DPO et de 0,781 pour GRPO. L'écart correspond à quatre bonnes réponses de plus sur 192 observations. Le tableau par graine révèle que, sur l'une d'elles, GRPO a l'avantage. Regardons maintenant **quelles** erreurs les deux méthodes commettent sur les mêmes questions.

## Installation — tous niveaux

- **Sur processeur**, le noyau `python3` avec PyTorch, NumPy et Matplotlib permet de commencer par 00, 00b et 01. Le jumeau de 00 utilise `.net-csharp` et TorchSharp. Le carnet 00c déclare `coursia-ml-training` pour sa simulation à budget fixe.
- **Pour les expériences avec TRL**, 00d à 00g utilisent `python3`. Relevez les versions de `transformers`, `datasets` et `trl` en tête de chaque carnet. Les sorties de 00d, 00f et 00g indiquent TRL 1.17.1, celle de 00e indique 1.10.0. Sous 1.17.1, la partie de 00f prévue pour `trl.experimental.ppo` reste à lire sans résultat d'entraînement.
- **Pour les soustractions**, les rangs 02 à 04 demandent `coursia-ml-training`, les poids locaux de Qwen3.5-0.8B et un GPU CUDA pour l'adaptation QLoRA sur un modèle quantifié en quatre bits. Pour une lecture sans entraînement, ouvrez les tableaux enregistrés puis le carnet de synthèse.

## Pour aller plus loin — Recherche

Le test de Diebold et Mariano du rang 04 porte sur la différence des erreurs pour chaque question et chaque graine. Il donne une statistique de −1,701 et une valeur p de 0,0905. Au seuil de 5 %, la comparaison reste indécise. Conclure à une équivalence demanderait de fixer l'écart que l'on juge négligeable et de montrer que l'incertitude sur la différence reste contenue dans cette marge.

Les 192 observations reprennent quatre fois les mêmes 48 questions. Celles-ci ont aussi servi à construire les préférences pour DPO et à entraîner la politique par GRPO. Pour éprouver la portée du résultat, regroupez les erreurs par soustraction, puis demandez-vous comment construire un second jeu de questions inédites. La conclusion tiendrait-elle encore si les méthodes disposaient du même temps de calcul, préparation des paires comprise ?

Le [carnet de synthèse en Python](../RL-20-Capstone-PostTraining-Python.ipynb) et son [jumeau C#](../RL-20-Capstone-PostTraining-CSharp.ipynb) relisent les sorties de la série sur processeur. Ils permettent de remonter d'une conclusion à la mesure qui la soutient.

## Ressources — tous niveaux

- [Références du parcours d'apprentissage par renforcement](../README.md#références) — retrouver les travaux qui fondent les méthodes de la série.
- [Post-entraînement génératif](../../../GenAI/PostTraining/README.md) — poursuivre avec [GRPO](../../../GenAI/PostTraining/PT-11a-grpo_rlvr-Python.ipynb) et [ses vérificateurs](../../../GenAI/PostTraining/PT-11b-grpo_rlvr_on_verifiers-Python.ipynb).
- [Détection des détournements de récompense](../../../GenAI/PostTraining/PT-07-rewardspy_reward_hacking-Python.ipynb) — comparer la recopie du rang 03 aux signaux suivis par `rewardspy`.
- [Provenance des figures](assets/readme/MANIFEST.md) — retrouver les tableaux et les courbes des carnets 00, 00c et 01.
