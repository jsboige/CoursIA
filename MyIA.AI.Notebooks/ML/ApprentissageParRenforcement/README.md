---
pagetitle: "RL - Reinforcement Learning"
---

# Apprentissage par renforcement — apprendre à agir au fil des conséquences

[↑ Apprentissage automatique](../README.md) · [Tous les notebooks](../../README.md) · [Théorie des jeux →](../../GameTheory/README.md)

<!-- CATALOG-STATUS
series: RL
pedagogical_count: 0
breakdown: 
maturity: 
-->

Un chariot peut rouler à gauche ou à droite. Sur le chariot, une perche commence à tomber. Pour la redresser, on pousse le chariot sous elle. On a sauvé la perche, mais on a aussi donné de la vitesse au chariot. Que faudra-t-il faire au prochain instant ?

Dans *CartPole*, chaque pas rapporte un point et la partie s’arrête au plus tard au cinq centième pas. Un agent entraîné tient en moyenne 483,5 pas. On lui présente alors une grille de situations et on note, dans chaque cas, de quel côté il pousserait. Un petit programme de cinq règles retrouve **91,55 % de ses décisions**. Aux commandes du chariot, il ne tient plus que **198,1 pas** en moyenne.

Où sont passés les autres points ? Sur la grille, chaque question compte une fois. Sur la piste, la réponse à une question détermine en partie **quelle sera la suivante**. Pour apprendre à décider, il faut tenir compte de cette suite de conséquences. C’est le fil de l’apprentissage par renforcement, ou *reinforcement learning* (RL).

Vous commencerez par entraîner un agent. Vous pourrez ensuite ouvrir son algorithme, remplacer une partie du calcul et choisir une expérience qui révèle l’effet de cette modification. À la fin du parcours, la perche aura cédé la place à des réponses écrites par un modèle de langue. Une question demeurera familière. Que devient une règle quand on laisse le modèle produire lui-même les situations dans lesquelles elle va servir ?

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture).

- **Voir une première partie.** Ouvrez 01. Lisez la boucle qui fait avancer le chariot, puis les résultats avant et après entraînement. Pour résoudre l’énigme des cinq règles, rejoignez [le retour sur la piste](#retour-sur-la-piste).
- **Construire les algorithmes.** Passez de 04 à 06 pour aller d’un choix isolé à une suite de décisions. L’[atelier de programmation dynamique](gateway/README.md) permet de refaire le calcul sur papier. Revenez ensuite au stationnement de 03 si vous préférez comprendre le moteur avant de l’utiliser.
- **Mettre une conclusion à l’épreuve.** Partez du [tigre derrière la porte](#le-tigre-derrière-la-porte) ou du [comparatif sur le chariot](#quand-payer-les-points). Repérez ce qui change dans l’évaluation ou dans la récompense.
- **Suivre le passage aux modèles de langue.** Le [guide du post-entraînement](PostTraining/README.md) commence par une préférence entre deux réponses. Le carnet 20 reprend les sorties de cette série sur processeur.

Les numéros du parcours principal se suivent. Les lettres de la dernière colonne ouvrent des expériences facultatives. Choisissez Python ou C# lorsqu’une étape propose les deux. Plusieurs étapes ont aussi un jumeau Rust. Les durées donnent un repère de lecture active. Le temps d’entraînement dépend aussi du matériel et du protocole.

## Parcours principal — De la découverte à l’expérimentation

### Socle du parcours principal

Une **politique** indique comment choisir une action à partir de ce que l’agent sait. Un **épisode** rassemble les pas d’une partie. Son **retour** cumule les récompenses, parfois en accordant moins de poids aux plus lointaines. Sur le chariot, un point est versé à chaque pas. Le score affiché est donc la durée de la partie en pas. Au rang 15, vous garderez ce score en changeant le moment du paiement.

| # | Notebook | Ce qu'on y apprend | Durée indicative | Pour approfondir |
|---|---|---|---|---|
| 01 | [Le chariot et la perche](RL-01-Premiers-Pas-Stable-Baselines3-Python.ipynb) · [C#](RL-01-Premiers-Pas-Stable-Baselines3-CSharp.ipynb) | Utiliser Stable-Baselines3 pour entraîner une politique PPO et comparer son retour à celui d’un joueur aléatoire. | 25 à 30 min | [01b](#retour-sur-la-piste) · [01c](#retour-sur-la-piste) · [01d](#retour-sur-la-piste) |
| 02 | [Suivre et reprendre une expérience](RL-02-Wrappers-Sauvegarde-Callbacks-Python.ipynb) · [C#](RL-02-Wrappers-Sauvegarde-Callbacks-CSharp.ipynb) · [Rust](RL-02-Wrappers-Sauvegarde-Callbacks-Rust.ipynb) | Transformer les observations, suivre plusieurs parties en parallèle, sauvegarder les poids et contrôler la reprise. | 35 à 40 min | [Deux boucles de mesure](#deux-boucles-de-mesure) |
| 03 | [Se garer à une place donnée](RL-03-Experience-Replay-HER-Python.ipynb) · [C#](RL-03-Experience-Replay-HER-CSharp.ipynb) | Réutiliser les transitions d’une manœuvre avec un autre but et recalculer la récompense pour SAC ou DDPG. | 40 à 45 min | [Changer de but](#la-mémoire-et-le-but) |
| 04 | [Choisir le bras d’une machine à sous](RL-04-Bandits-Manchots-Python.ipynb) · [C#](RL-04-Bandits-Manchots-CSharp.ipynb) · [Rust](RL-04-Bandits-Manchots-Rust.ipynb) | Estimer le manque à gagner quand on explore les bras ou qu’on revient vers le meilleur connu. | 25 à 30 min | [04b](#le-prix-de-la-curiosité) |
| 05 | [Traverser un lac gelé](RL-05-MDP-Programmation-Dynamique-Q-Learning-Python.ipynb) · [C#](RL-05-MDP-Programmation-Dynamique-Q-Learning-CSharp.ipynb) | Résoudre un processus de décision markovien par l’équation de Bellman, puis apprendre à partir des passages observés. | 45 à 50 min | [La grille incertaine](gateway/README.md) |
| 06 | [Apprendre la valeur ou le geste](RL-06-DQN-Policy-Gradient-Python.ipynb) · [C#](RL-06-DQN-Policy-Gradient-CSharp.ipynb) | Revenir à CartPole avec un réseau de valeurs d’action, DQN, puis modifier directement les probabilités des actions avec REINFORCE. | 50 à 55 min | [06b](#lacteur-et-le-critique) · [06c](#lacteur-et-le-critique) · [06d](#le-pendule-et-le-portefeuille) · [06e](#le-pendule-et-le-portefeuille) · [06f](#le-pendule-et-le-portefeuille) |

### Ce que l’agent peut savoir

Pour traverser le lac gelé, nous disposions d’une carte et de la règle de déplacement. Que reste-t-il du calcul si un autre joueur apprend lui aussi, si la carte change ou si l’on doit s’en remettre aux traces d’un voyageur précédent ?

| # | Notebook | Ce qu'on y apprend | Durée indicative | Pour approfondir |
|---|---|---|---|---|
| 07 | [Apprendre à plusieurs](RL-07-Apprentissage-Multi-Agent-Python.ipynb) · [C#](RL-07-Apprentissage-Multi-Agent-CSharp.ipynb) | Faire apprendre les joueurs séparément, puis mesurer l’effet du premier coup au morpion. | 45 à 50 min | [07b](#deux-joueurs-qui-apprennent) |
| 08 | [Planifier dans un labyrinthe](RL-08-Dyna-Q-Planification-Python.ipynb) · [C#](RL-08-Dyna-Q-Planification-CSharp.ipynb) · [Rust](RL-08-Dyna-Q-Planification-Rust.ipynb) | Faire alterner déplacements réels dans la grille et transitions simulées par Dyna-Q, puis déplacer un mur. | 45 à 50 min | [Le plan et les traces](#le-plan-et-les-traces) |
| 09 | [Apprendre hors ligne](RL-09-RL-Offline-Behavior-Cloning-Python.ipynb) · [C#](RL-09-RL-Offline-Behavior-Cloning-CSharp.ipynb) · [Rust](RL-09-RL-Offline-Behavior-Cloning-Rust.ipynb) | Comparer l’imitation, le Q-learning et une restriction aux actions attestées dans un jeu de trajets figé. | 50 à 55 min | [L’action jamais essayée](#le-plan-et-les-traces) |
| 10 | [Guider les premiers pas](RL-10-Reward-Shaping-Curriculum-Python.ipynb) · [C#](RL-10-Reward-Shaping-Curriculum-CSharp.ipynb) · [Rust](RL-10-Reward-Shaping-Curriculum-Rust.ipynb) | Aider l’agent en changeant les récompenses intermédiaires ou la difficulté des départs et vérifier ce qui reste optimal. | 45 à 50 min | [Le potentiel](#aider-sans-changer-la-destination) |
| 11 | [Écouter avant d’ouvrir](RL-11-POMDP-Croyances-Python.ipynb) · [C#](RL-11-POMDP-Croyances-CSharp.ipynb) · [Rust](RL-11-POMDP-Croyances-Rust.ipynb) | Maintenir une croyance sur un état caché et calculer ce que vaut une observation supplémentaire. | 45 à 50 min | [Le tigre](#le-tigre-derrière-la-porte) |
| 12 | [Prévoir une distribution de retours](RL-12-Distributional-RL-C51-Python.ipynb) · [C#](RL-12-Distributional-RL-C51-CSharp.ipynb) | Répartir la probabilité des gains futurs sur une grille fixe avec C51 et retrouver leur espérance. | 50 à 55 min | [Deux sortes de dispersion](#deux-sortes-de-dispersion) |
| 13 | [Explorer par curiosité](RL-13-Curiosite-RND-Python.ipynb) · [C#](RL-13-Curiosite-RND-CSharp.ipynb) | Se servir de l’erreur d’un prédicteur pour aller au-delà d’une petite récompense facile à obtenir. | 35 à 40 min | [La chaîne](#aller-plus-loin-en-une-décision) |
| 14 | [Passer d’une pièce à l’autre](RL-14-RL-Hierarchique-Options-Python.ipynb) · [C#](RL-14-RL-Hierarchique-Options-CSharp.ipynb) · [Rust](RL-14-RL-Hierarchique-Options-Rust.ipynb) | Confier un trajet à une politique locale et attribuer sa récompense à une décision qui dure plusieurs pas. | 50 min | [La carte fournie](#aller-plus-loin-en-une-décision) |

### Ce que mesure le score

Revenons au chariot. Sa durée de survie peut servir à départager deux algorithmes. Il faut encore préciser quand l’agent reçoit ses points, comment on a choisi les parties et quelles propriétés de la perche ont changé entre l’entraînement et le test.

| # | Notebook | Ce qu'on y apprend | Durée indicative | Pour approfondir |
|---|---|---|---|---|
| 15 | [PPO et GRPO sur les mêmes graines](RL-15-GRPO-Comparatif-Multi-Graines-Python.ipynb) | Comparer des retours appariés quand le paiement passe de chaque pas à la fin de la partie. | 40 à 45 min | [Le renversement du classement](#quand-payer-les-points) |
| 16 | [Dream et RSI](RL-16-Dream-RSI-Python.ipynb) · [C#](RL-16-Dream-RSI-CSharp.ipynb) · [Rust](RL-16-Dream-RSI-Rust.ipynb) | Rejouer l’exploration de programmes de placement de cercles et repérer ce qui manque à l’historique. | 40 à 45 min | [Le coût des essais](#le-coût-du-rejeu) |
| 17 | [Quand l’agent modifie le barème](RL-17-Reward-Tampering-Python.ipynb) · [C#](RL-17-Reward-Tampering-CSharp.ipynb) · [Rust](RL-17-Reward-Tampering-Rust.ipynb) | Résoudre un jeu par induction arrière et comparer le score visible à celui qu’on voulait obtenir. | 35 à 40 min | [Les roches et les diamants](#un-barème-à-la-portée-du-joueur) |
| 18 | [Varier la physique du chariot](RL-18-Randomisation-Domaine-Sim-to-Real-Python.ipynb) | Séparer le test dans la plage d’entraînement de l’extrapolation à d’autres paramètres du simulateur. | 40 à 45 min | [Changer la perche](#changer-la-perche-ou-ladversaire) |
| 19 | [Apprendre par auto-jeu](RL-19-Auto-Jeu-AlphaZero-Python.ipynb) | Guider la recherche arborescente par un réseau de politique et de valeur et comparer les joueurs en duel. | 40 à 50 min | [Le tournoi et le duel](#changer-la-perche-ou-ladversaire) |
| 20 | [Relire les expériences de post-entraînement](RL-20-Capstone-PostTraining-Python.ipynb) · [C#](RL-20-Capstone-PostTraining-CSharp.ipynb) | Recalculer les écarts entre modèles à partir des sorties enregistrées et distinguer la qualité de son indicateur. | Synthèse sur processeur | [Post-entraînement](PostTraining/README.md) |

### Comment attribuer le mérite d’une réussite ?

Dans [les bandits](RL-04-Bandits-Manchots-Python.ipynb), l’action choisie produit une observation et prive l’agent du résultat qu’auraient donné les autres bras. Dans un [processus de décision markovien](RL-05-MDP-Programmation-Dynamique-Q-Learning-Python.ipynb), elle modifie aussi les possibilités du tour suivant. La valeur d’un déplacement peut venir entièrement d’une récompense reçue bien plus tard.

Sur une petite grille dont on connaît les transitions, calculez cette valeur par programmation dynamique. Puis masquez les transitions et apprenez à partir des déplacements observés. Le Q-learning met à jour la valeur d’un couple état-action à la fois. Avec [DQN et les gradients de politique](RL-06-DQN-Policy-Gradient-Python.ipynb), un même paramètre peut intervenir dans les réponses à de nombreux états. Une modification locale peut donc changer le comportement loin de l’expérience qui l’a déclenchée.

La [passerelle de programmation dynamique](gateway/README.md) permet de s’arrêter à cette étape. Reprenez la grille incertaine dans la [section 9 du carnet RL-05](RL-05-MDP-Programmation-Dynamique-Q-Learning-Python.ipynb) : l’itération de la valeur y améliore les valeurs avant de choisir une direction, l’itération de la politique y évalue une conduite fixée avant de la modifier. Pour comparer les résultats, lisez `converged` et la tolérance d’évaluation. Un appel de service peut avoir réussi alors que le calcul a atteint son plafond d’itérations.

Les implémentations de [PPO](RL-06c-PPO-Depuis-Zero-Python.ipynb) et de [GRPO](RL-06e-GRPO-Depuis-Zero-Python.ipynb) mettent au premier plan la référence utilisée pour juger une action. Le [comparatif à graines appariées](RL-15-GRPO-Comparatif-Multi-Graines-Python.ipynb) sur CartPole donne l’avantage à PPO lorsque le signal est distribué au fil de l’épisode. Le classement s’inverse dans le protocole à récompense différée. À épisodes égaux, PPO reçoit toutefois environ deux fois plus de pas, et l’inversion vaut contre le réglage de PPO utilisé (γ = 0,99, λ = 0,95) : la cause des écarts n’est pas isolée. Avant de transposer ce résultat aux modèles de langage, refaites le schéma temporel du signal. Que sait l’agent à chaque pas et avec quelles autres trajectoires compare-t-il la sienne ?

## Approfondissements — Licence et master

### Retour sur la piste

Le carnet 01 permet de voir apprendre une politique en quelques lignes. Dans la sortie Python, le joueur aléatoire tient 21,92 pas en moyenne. La politique initiale du réseau en tient déjà 95,08. Le modèle entraîné avec PPO (*Proximal Policy Optimization*) atteint 405,09 sur cent épisodes. Pour estimer le progrès dû à l’entraînement, laquelle des deux premières valeurs prendriez-vous comme référence ?

Les expériences suivantes repartent du même problème avec leurs propres contrôleurs. L’une construit des règles à la main. L’autre cherche à les extraire d’une politique entraînée. La troisième reprend les règles de la première comme un texte à réécrire : un agent de code propose une modification, le programme est recompilé puis rejoué.

| # | Carnet | Durée indicative | Expérience |
|---|---|---|---|
| 01b | [Lire les bits de signe](RL-01b-Synthese-Logique-Bitwise-Python.ipynb) · [C#](RL-01b-Synthese-Logique-Bitwise-CSharp.ipynb) · [Rust](RL-01b-Synthese-Logique-Bitwise-Rust.ipynb) | 20 à 25 min | Comparer un contrôleur à quatre règles à un régulateur linéaire et à PPO. Retirer une règle ou ajouter du bruit. |
| 01c | [Distiller une politique en Prolog](RL-01c-Distillation-Politique-Prolog-Python.ipynb) | 45 à 60 min | Apprendre des clauses à partir des réponses du réseau, vérifier leur traduction puis redonner le chariot à l’élève. |
| 01d | [Faire écrire le contrôleur par un agent de code](RL-01d-Controleur-Ecrit-Par-Agent-De-Code-Python.ipynb) | 45 à 60 min | Proposer, recompiler et rejouer des politiques écrites comme des programmes. Chercher ce qu’une recherche au budget fixé d’avance, à la main ou mécanique, retrouve des quatre règles de 01b. |

Le contrôleur de 01b tient 500 pas sur chacune des séries d’essais présentées au départ. Sur les états traversés par le régulateur linéaire, il propose pourtant des milliers de gestes différents. À proximité de l’équilibre, plusieurs façons de maintenir la perche debout donnent le même score. La limite de temps les rend difficiles à départager.

Pour retrouver les chiffres de l’introduction, ouvrez 01c. La position et la vitesse du chariot, l’angle et la vitesse angulaire de la perche définissent les quatre dimensions de la grille. L’enseignant choisit l’action la plus probable au centre de chaque case de cette grille de 6 × 6 × 12 × 12 positions. Les cinq règles de l’élève donnent la même réponse que lui dans 91,55 % des cas. SWI-Prolog et la transcription Python des règles s’accordent sur **toute** la grille. L’écart entre 483,5 et 198,1 subsiste une fois la traduction vérifiée.

Laissez maintenant l’élève conduire et demandez à l’enseignant ce qu’il aurait fait dans les situations rencontrées. C’est le principe de DAgger. Après trois passages, l’accord sur la grille tombe à 76,08 % et le retour remonte à 243,1. L’élève a perdu des points à l’examen écrit et en a gagné sur la piste. Pour comprendre pourquoi, il faudrait pondérer chaque désaccord par la fréquence de visite de la situation et par les conséquences du geste.

Dans 01d, ces règles deviennent un texte à réécrire. Une recherche qui propose d’ajouter ou de retirer un morceau du programme, et ne garde une proposition que si son score augmente, s’arrête sous le plafond, même après avoir tout essayé : trois passages complets plus loin, le retour moyen reste à 288,70 sur les vingt graines qui ont servi à chercher. Un morceau pris seul fait perdre ; deux pris ensemble font gagner. Lire le programme autrement, comme un aiguillage entre le signe de l’angle et celui de la vitesse angulaire, change le résultat : le balayage de cette famille atteint le plafond à la 45ᵉ proposition, et 43 de ses programmes y parviennent. À capteur exact, aucun ne se distingue du régulateur linéaire. Il faut bruiter le capteur ou changer le monde pour les départager, puis lire chaque écart avec son erreur standard : sur les 14 conditions comparées, les 9 égalités des quatre règles viennent toutes du plafond.

### Deux boucles de mesure

Dans la version C# de 01, la fonction `evaluate_policy` de Stable-Baselines3 et la boucle écrite en C# repartent des mêmes états avec les mêmes poids. Elles donnent toutes deux 393,45 points en moyenne. Sur cent épisodes, 37 s’arrêtent à la limite des 500 pas. Le journal de fin d’épisode permet de distinguer cette **troncature** de la chute de la perche. La distinction compte pour estimer ce qu’aurait rapporté la suite.

La mesure à 405,09 du carnet Python porte sur un autre entraînement. De même, dans 01b, le bref entraînement de PPO produit 473,44 dans l’essai sur processeur graphique et 346,82 dans celui sur processeur central. Pour isoler l’effet du langage, il faudrait d’abord fixer le modèle, les états initiaux et le mode de décision, comme dans la comparaison des deux boucles.

Le carnet 02 donne les instruments pour le faire. Un *wrapper* adapte l’environnement, un *callback* observe l’apprentissage ou l’arrête, un fichier conserve les poids. Après rechargement, rejouez les mêmes départs. Si vous passez à plusieurs environnements, relevez aussi combien de transitions fournit un seul appel de la boucle.

### La mémoire et le but

Dans 03, la voiture s’arrête à côté de la place demandée. Elle vient pourtant de montrer comment atteindre la place voisine. Gardez ce qu’elle a vu et fait, remplacez le but initial par un but atteint et recalculez la récompense. Ce procédé, *Hindsight Experience Replay* (HER), exige de pouvoir déterminer la récompense associée au nouveau but.

Le tampon de rejeu conserve les transitions, chacune avec l’observation de départ, l’action, la récompense, l’observation suivante et une indication de fin d’épisode. Des méthodes comme SAC et DDPG peuvent apprendre sur des données produites par une autre politique. C’est le sens de *off-policy*. Dans une méthode *on-policy* comme REINFORCE, l’estimation du gradient s’appuie sur les choix de la politique que l’on est en train d’évaluer.

### Le prix de la curiosité

Dans 04, une machine propose d’abord cinq bras. Vous ignorez lequel paie le plus souvent. Essayer un bras peu connu coûte parfois un gain immédiat. S’en tenir au meilleur résultat observé risque de vous faire passer à côté d’un bras plus généreux. La stratégie gloutonne choisit la meilleure estimation. La variante ε-gloutonne réserve une fraction des tirages à l’exploration. UCB augmente l’attrait des bras dont l’estimation reste incertaine.

![Sur dix bras, la fréquence de choix du meilleur bras atteint environ 0,8 pour la règle gloutonne. Le choix au hasard reste autour de 0,1.](assets/readme/rl4-bandits.png)

La figure passe à **dix bras**. Elle donne la fréquence de sélection du meilleur, lissée sur cinquante pas. Pour lire le regret, il faut encore connaître ce que rapporte le bras choisi. Se tromper entre deux bras presque équivalents coûte moins cher que de choisir le dernier du classement.

| # | Carnet | Durée indicative | Expérience |
|---|---|---|---|
| 04b | [Quand le meilleur bras change](RL-04b-Bandits-Terrain-Collectif-Python.ipynb) · [C#](RL-04b-Bandits-Terrain-Collectif-CSharp.ipynb) | 25 à 30 min | Déplacer le meilleur bras par sauts ou par dérive, puis comparer un collectif d’imitateurs à un agent qui traite les tirages par lots. |

Une règle qui a cessé d’explorer peut conserver une excellente estimation du monde d’hier. Pour comparer le collectif à l’agent seul, comptez chaque tirage payé par chaque membre. À nombre de tirages égal, une décision prise après tout un lot dispose en outre d’informations différentes de celles d’un agent qui peut réagir après chaque tirage.

### Du bras à la case suivante

Sur le lac de 05, un geste détermine aussi l’endroit d’où vous jouerez le coup suivant. Dans un **processus de décision markovien** (MDP), l’état courant et l’action suffisent à décrire la loi de la prochaine transition et de sa récompense. La valeur optimale d’une case tient compte de toutes les cases où le geste peut conduire.

$$
V^*(s)=\max_a \sum_{s'} P(s'\mid s,a)\left[R(s,a,s')+\gamma V^*(s')\right].
$$

Lisez la formule de droite à gauche. Actualisez la valeur de la destination avec le facteur $\gamma$, ajoutez la récompense du pas, puis faites la moyenne en tenant compte des probabilités de glisser. Choisissez enfin la direction qui donne la meilleure moyenne. Choisir la meilleure destination avant de faire la moyenne reviendrait à laisser le joueur décider du sens de la glissade.

Sur le lac de départ de 05, le déplacement est déterministe. Dans la variante glissante, il faut pondérer plusieurs destinations possibles pour une même commande. Le [carnet RL-05 de la grille incertaine](RL-05-MDP-Programmation-Dynamique-Q-Learning-Python.ipynb) obtient la même politique par les deux méthodes. L’itération de valeurs affiche 19 balayages des valeurs. L’itération de politiques affiche 4 cycles d’amélioration de la politique, chacun pouvant exiger plusieurs balayages. Les deux routes du service vivent dans ce carnet ; le [README de la passerelle](gateway/README.md) ne garde que le lancement. Pour comparer leurs coûts, commencez par choisir une unité commune. Pour vérifier le résultat local, lisez aussi `converged`. Avec Kernel Gateway 3.0.1, les routes de démonstration peuvent répondre HTTP 200 sans appliquer le calcul au modèle envoyé.

![Sur FrozenLake, la récompense moyenne sur cinq cents épisodes d’entraînement augmente par paliers et avoisine 0,9 en fin de courbe.](assets/readme/rl5-mdp-qlearning.png)

Le Q-learning estime la valeur de chaque couple état-action à partir des transitions rencontrées. La courbe suit l’agent **pendant** l’apprentissage, quand il essaie encore des actions. Pour évaluer la politique obtenue, figez la table et rejouez des parties sans exploration.

Sur la falaise de *CliffWalking*, inspectez l’action utilisée pour estimer la suite. SARSA utilise celle que le joueur a choisie. Le Q-learning retient la meilleure valeur disponible et Expected SARSA fait la moyenne sous la politique. La fonction Python `n_step_sarsa` amorce sur l’action jouée. Le carnet C# ajoute la variante qui amorce sur le maximum. À un pas, l’évaluation gloutonne des politiques apprises donne un retour de −17 avec l’amorçage sur l’action jouée et de −13 avec l’amorçage sur le maximum. Expected SARSA obtient lui aussi −17.

### L’acteur et le critique

À mesure que le nombre d’états grandit, il devient utile de partager ce qu’on apprend entre des états voisins. Dans 06, DQN remplace la table par un réseau. Il apprend sur des transitions tirées de sa mémoire et utilise un second réseau pour fixer temporairement les cibles. REINFORCE agit sur un autre objet. Il augmente ou diminue directement la probabilité des gestes en fonction du retour de la partie.

| # | Carnet | Durée indicative | Expérience |
|---|---|---|---|
| 06b | [Acteur et critique avec A2C](RL-06b-Actor-Critic-Python.ipynb) · [C#](RL-06b-Actor-Critic-CSharp.ipynb) | 45 à 50 min | Apprendre une valeur de référence et examiner la variabilité du gradient de l’acteur. |
| 06c | [Construire PPO](RL-06c-PPO-Depuis-Zero-Python.ipynb) · [C#](RL-06c-PPO-Depuis-Zero-CSharp.ipynb) | 45 à 50 min | Estimer l’avantage puis étudier l’effet de l’écrêtage du rapport de probabilités. |

Un geste est suivi d’un retour de 100 points. Est-ce une bonne surprise ? Tout dépend de ce qu’on pouvait espérer avant de le choisir. Le **critique** estime cette valeur de référence. L’**acteur** utilise l’écart, appelé avantage, pour modifier ses probabilités. L’estimation généralisée de l’avantage (GAE) combine les erreurs de prédiction sur plusieurs horizons.

PPO compare la probabilité d’un geste sous la nouvelle politique à celle qu’il avait lors de la collecte. Pour un avantage positif, l’écrêtage cesse de récompenser une augmentation excessive de ce rapport. Pour un avantage négatif, c’est la diminution qui finit par ne plus rapporter de gain dans l’objectif. Que devient la mise à jour si l’on retire cette précaution ? Regardez les résultats par graine avant de comparer les médianes.

### Le pendule et le portefeuille

| # | Carnet | Durée indicative | Expérience |
|---|---|---|---|
| 06d | [Construire Soft Actor-Critic](RL-06d-SAC-Depuis-Zero-Python.ipynb) | 45 à 50 min | Appliquer un couple continu au pendule avec une politique gaussienne, deux critiques et une température apprise. |
| 06e | [Construire GRPO](RL-06e-GRPO-Depuis-Zero-Python.ipynb) | 45 à 50 min | Situer chaque allocation d’un portefeuille synthétique parmi les autres essais du groupe. |
| 06f | [SAC avec Stable-Baselines3](RL-06f-SAC-Reel-Comparaison-Python.ipynb) | 30 à 35 min | Comparer l’implémentation de la bibliothèque à celle de 06d en comptant les interactions et les paramètres. |

SAC tient compte de l’entropie de la politique pour conserver une diversité d’actions. Sur *Pendulum*, les deux implémentations ont le même pendule, mais leurs mesures finales répondent à deux questions. En 06d, on lit les derniers épisodes d’entraînement d’une politique qui tire ses actions au hasard selon les probabilités apprises. En 06f, on évalue séparément la politique en mode déterministe. Les budgets diffèrent également, avec 40 000 pas puis 12 000. La version de la bibliothèque apprend 201 988 paramètres, contre 13 636 pour le jouet. Elle tourne à 17,06 s pour 1 000 pas et prend au plus 236,7 s par graine. Pour comparer la vitesse d’apprentissage, il faudrait évaluer les deux à intervalles communs, dès le début.

GRPO (*Group Relative Policy Optimization*) change la référence de l’avantage. On compare chaque résultat aux autres membres de son groupe sans entraîner un critique séparé. Sur les trois graines du portefeuille simulé, l’écart de ratio de Sharpe avec une allocation uniforme reste positif. L’intérêt de l’expérience est de suivre la construction du signal de mise à jour. Pour retrouver la même idée sur des réponses à une question, rejoignez [GRPO minimal](PostTraining/RLPT-02-GRPO-Minimal-Python.ipynb).

La lignée de 06 continue vers la [sous-série PostTraining](PostTraining/README.md) (RLPT-00 à 04) : reward model, PPO-RLHF, GRPO, DPO. C’est la transposition du gradient de politique et de GRPO à l’alignement des modèles de langue, dès ce palier.

### Deux joueurs qui apprennent

Au morpion de 07, l’agent évalué contre un adversaire aléatoire gagne 97,1 % des parties quand il joue en premier et 82,5 % quand il joue en second dans l’essai Python. Jouer les deux couleurs fait déjà apparaître une différence que masquerait une moyenne. Que se passe-t-il quand l’autre joueur apprend en même temps ?

| # | Carnet | Durée indicative | Expérience |
|---|---|---|---|
| 07b | [Se coordonner dans le Climbing Game](RL-07b-Sur-Generalisation-Climbing-Game-Python.ipynb) · [C#](RL-07b-Sur-Generalisation-Climbing-Game-CSharp.ipynb) · [Rust](RL-07b-Sur-Generalisation-Climbing-Game-Rust.ipynb) | 40 à 45 min | Examiner les gains communs, puis ralentir les mises à jour provoquées par une déception. |

Dans ce jeu, les deux partenaires gagnent 11 en jouant A ensemble. Le risque d’un mauvais accord peut pourtant dissuader chacun de choisir A. Quand chacun apprend indépendamment par Q-learning, 19 des 20 essais se terminent sur C/C. La variante hystérétique, qui donne moins de poids aux mauvaises surprises, finit sur A/A dans les 20 essais.

Vérifiez maintenant C/C dans la matrice. Si l’autre conserve C, le premier joueur gagne 6 en passant à B au lieu des 5 qu’il recevait. Cette observation suffit à exclure un équilibre de Nash. Le point d’arrivée d’un apprentissage de durée finie et un équilibre du jeu demandent deux vérifications différentes.

### Le plan et les traces

Dans 08, l’agent mémorise le résultat de ses déplacements. Il peut ensuite choisir un couple état-action déjà rencontré et simuler sa conséquence. Sans simulation, la longueur moyenne d’un trajet passe sous 25 pas à l’épisode 26 de l’expérience Python. Avec cinq mises à jour simulées par déplacement, ce seuil est franchi à l’épisode 5. Avec cinquante, il l’est au troisième. Combien d’interactions a-t-on économisées et combien de calculs a-t-on ajoutés ?

Quand un mur se déplace, les souvenirs peuvent entretenir une erreur. Dyna-Q+ accorde un bonus aux actions qu’on n’a pas réessayées depuis longtemps. C’est une raison de retourner vérifier sur place. L’agent de 09 n’a plus cette liberté. Il doit apprendre sur des trajets déjà enregistrés.

Regardez la case `(3, 4)` du labyrinthe de 09. Les déplacements vers le bas, la gauche et la droite ont chacun une valeur estimée à −1. La montée, jamais observée dans cette case, conserve sa valeur initiale de zéro. **Le maximum récompense ici une lacune du dossier.** Sur 35 états visités par l’expert, la politique gloutonne du Q-learning naïf choisit 33 fois une action absente des données pour cet état.

Le clonage de comportement reprend l’action la plus fréquente. La variante tabulaire BCQ-lite utilise encore les valeurs pour choisir, en limitant les actions admissibles d’après les observations. Elle peut donc recomposer une route à partir de fragments de plusieurs trajets. Comparez les résultats sur les données de l’expert, puis sur celles du voyageur aléatoire.

### Aider sans changer la destination

Pour faciliter la traversée de 10, on peut rapprocher le départ du but et allonger progressivement le trajet. On peut aussi conserver le départ et accorder un bonus pour le progrès accompli. Un **potentiel** $\Phi$ associe un nombre à chaque case. Le bonus du pas de $s$ vers $s'$ vaut $\gamma\Phi(s')-\Phi(s)$.

Sur deux pas, le premier bonus contient $+\gamma\Phi(s_1)$. Le suivant, actualisé à son tour, contient $-\gamma\Phi(s_1)$. Les termes intermédiaires s’annulent. Pour un trajet qui se termine avec un potentiel nul, il reste à soustraire la même valeur de départ à tous les retours. Leur classement est préservé.

![La moyenne mobile des retours franchit le seuil de −30 plus tôt avec les deux bonus que dans l’expérience de référence, et plus tard avec les départs progressifs.](assets/readme/rl10-reward-shaping.png)

Dans la sortie Python, les deux bonus franchissent le seuil dès la première fenêtre complète de cinquante épisodes, soit environ 850 pas d’environnement. Les départs progressifs le franchissent à l’épisode 576, après la référence (épisode 190), mais avec à peu près autant de pas d’environnement (environ 11 050 contre 11 400) : leurs épisodes sont plus courts. Le bonus heuristique paraît tout aussi rapide. Pourrait-on lui appliquer le même raisonnement d’annulation ?

Les actions tirées des tables apprises diffèrent au départ, même avec le potentiel. Le calcul de référence en C# retrouve pourtant les mêmes ensembles d’actions optimales. Une estimation encore imparfaite peut départager deux directions dont les valeurs exactes sont égales.

### Le tigre derrière la porte

Un trésor rapporte 10, le tigre coûte 100. Sans information, une ouverture donne en moyenne $(10-100)/2=-45$. Dans le premier tableau Python de 11, la moyenne observée pour l’ouverture immédiate vaut −45,6. Ce calcul très court se retrouve dans la [figure de comparaison](assets/readme/rl11-pomdp.png), qui affiche −45,6 à cet endroit.

Écouter coûte un point. Le grondement indique la bonne direction dans 85 % des cas. S’il vient de gauche, la probabilité que le tigre soit à gauche passe de 0,5 à 0,85. Un grondement à droite la ramène à 0,5. Deux nouvelles indications à gauche la portent à environ 0,97. La suite des observations se résume ici par une **croyance** sur la position cachée. On parle de processus de décision partiellement observable (POMDP).

Après une seule écoute, ouvrir du côté opposé au bruit donne en espérance $-1+0{,}85\times10-0{,}15\times100=-7{,}5$. Avant de payer une deuxième écoute, il faut comparer l’utilité de l’information supplémentaire à son coût. Dans le premier tableau, le hasard obtient −45,1, une écoute avant d’ouvrir −7,7 et deux écoutes −8,0.

Q-MDP combine les valeurs associées aux positions possibles du tigre en les pondérant par la croyance. Dans le premier tableau, le retour de −11,7 provient des derniers épisodes d’entraînement, où l’agent fait encore des essais aléatoires. Le retour de Belief Q, −10,6, est mesuré de la même façon. Dans le contrôle apparié, l’agent choisit la meilleure action estimée, sans exploration. À la même fiabilité de 85 %, il atteint +5,3 sur les épisodes d’évaluation. Belief Q, à −3,1 en moyenne, passe lui aussi devant l’écoute fixe (−7,7). **Le changement de protocole suffit à changer la lecture du résultat.**

### Deux sortes de dispersion

Dans 12, C51 représente le retour futur associé à une action par des masses de probabilité sur 51 valeurs fixes, de 0 à 200 par pas de 4. Imaginez que la cible calculée après un pas vaille 10. En plaçant la moitié de la masse sur 8 et l’autre sur 12, on préserve à la fois la masse et la moyenne. Que devient cette propriété si la cible sort de la grille ?

![Les retours de CartPole fluctuent fortement entre épisodes. La moyenne sur vingt épisodes monte vers 130 aux environs de l’épisode 220, puis redescend vers 80.](assets/readme/rl12-distributional.png)

Sur cette courbe, la politique change pendant l’entraînement. Les pics bleus appartiennent à des parties successives. La distribution apprise par le réseau répond à une autre question. Pour un état donné et une action donnée, quels retours peut-on attendre sous la politique considérée ? L’exercice sur la CVaR invite à décider d’après les issues les moins favorables de cette distribution.

### Aller plus loin en une décision

Dans 13, une petite récompense est disponible tout près du départ. Pour découvrir le gain le plus élevé, il faut s’en éloigner longtemps. La *Random Network Distillation* (RND) fixe un réseau aléatoire et apprend à prédire ses sorties. Une grande erreur de prédiction ajoute un bonus à la visite d’un état encore peu familier.

![Dans cet essai, la récompense de l’agent curieux approche 1. Ses visites se répartissent le long de la chaîne, tandis que l’autre joueur revient surtout au départ.](assets/readme/rl13-curiosity.png)

Lisez l’histogramme de droite avant la courbe de gauche. Il montre comment l’agent a pu découvrir la récompense éloignée. Certaines initialisations de l’expérience C# le laissent pourtant à 0,1. En Python, sur dix graines, RND réussit sept fois et l’agent ε-glouton aucune. Pour juger de la régularité de la découverte, comptez les réussites sur plusieurs graines.

Dans les quatre pièces de 14, on peut aussi fournir une **option** qui mène jusqu’à une porte. Elle spécifie où elle peut commencer, quelle politique suivre en chemin et quand s’arrêter. Si elle dure $k$ pas, la valeur de la suite intervient avec un facteur $\gamma^k$. Les récompenses du trajet restent à compter, chacune à sa date.

Avec les options, le premier épisode est déjà un succès sur les quatre graines. Sans elles, la médiane des épisodes précédant le premier succès vaut 12,5 en Python et 8,5 en C#. Les options disposent dès le départ de chemins calculés sur la carte par parcours en largeur. À qui attribueriez-vous le mérite du premier passage de porte ?

## Installation et prérequis

Les sorties se lisent sans lancer de noyau. Pour les premières expériences, il suffit de savoir lire une boucle, un tableau et une fonction de probabilité. La partie sur les réseaux suppose quelques notions de dérivation et de calcul sur les tenseurs. Pour un premier contact sans code, essayez [le jeu de l’aspirateur autonome](../../GenAI/activites/Activites-Vulgarisation.md#8-processus-de-décision-de-markov-de-laspirateur-autonome).

- **Python.** Dans un environnement dédié à la série, ouvrez un terminal à côté de ce README et installez les [dépendances](requirements.txt) avec `python -m pip install -r requirements.txt`. Sélectionnez le noyau `python3` correspondant dans Jupyter. Le fichier indique des versions minimales. Comparez les versions installées à celles des cellules d’environnement, en particulier pour PyTorch et TRL.
- **C#.** Utilisez le noyau `.net-csharp` de .NET Interactive. Les premières expériences avec Stable-Baselines3 utilisent Python.NET et demandent aussi l’environnement Python. Pour la vectorisation, le carnet 02 en C# utilise `DummyVecEnv`. Le socle tabulaire de 05 reconstruit les grilles dans la bibliothèque standard .NET. En 06, le réseau C# est écrit à la main. Les variantes acteur-critique et PPO utilisent TorchSharp.
- **Fichiers à conserver ensemble.** Ouvrez les carnets depuis leur répertoire. Pour les bandits, gardez [le module Python](rl04_bandits.py) et [le script C#](rl04_bandits.csx) à côté des carnets. Pour 20, gardez le dossier [PostTraining](PostTraining/README.md) et les sorties qui y sont enregistrées.
- **Ressources particulières.** La vérification des règles avec SWI-Prolog demande Docker. Le comparatif complet de 15 demande un GPU CUDA. Pour passer aux soustractions sur Qwen3.5-0.8B, consultez les prérequis du [parcours de post-entraînement](PostTraining/README.md), dont le noyau `coursia-ml-training` et les poids locaux. La synthèse de 20 se lit et se recalcule sans entraîner de modèle.

## Pour aller plus loin — Recherche

### Quand payer les points

Dans 15, une partie de cent pas peut rapporter un point à chaque pas ou cent points d’un coup à la fin. Le score total est le même. Pour une méthode qui actualise les récompenses futures, pourtant, le centième point a moins de poids que le premier au moment d’évaluer le geste de départ.

| Paiement sur CartPole | PPO | GRPO | Différence GRPO moins PPO |
|---|---:|---:|---:|
| Un point par pas | 357,19 | 170,69 | −186,50 |
| Total à la fin | 25,59 | 170,69 | +145,10 |

Pour chaque graine, le carnet prend la moyenne des trente derniers épisodes d’entraînement. Le tableau rassemble les six graines appariées. À chaque fois, le classement s’inverse. Les deux tests bilatéraux de Wilcoxon donnent chacun une valeur p voisine de 0,031. Le budget est fixé en épisodes. Un agent qui maintient la perche plus longtemps recueille davantage de transitions.

Pourquoi le résultat de GRPO reste-t-il identique jusque dans les lignes par graine ? Dans cette implémentation, le signal relatif dépend du **total** de chaque trajectoire par rapport au groupe. PPO reconstruit ses avantages à partir de la suite des récompenses et des valeurs prédites au fil des pas. Décaler le paiement change cette suite. Pour éprouver cette explication, les exercices proposent de faire varier le groupe. On peut aussi conserver les trajectoires et recalculer leurs avantages sous les deux règles de paiement.

### Le coût du rejeu

Dans 16, un programme propose un placement de cercles. Les essais successifs forment un arbre. On peut tester une autre façon de choisir les branches en relisant les résultats enregistrés, sans refaire chaque évaluation. L’expérience initiale a eu un coût et le journal ne connaît que les branches essayées.

Si une politique demande une branche absente, son trajet de relecture s’arrête. L’autre politique peut continuer longtemps parmi les solutions connues. Dans la comparaison Python sur douze mondes simulés, le rejeu brut l’emporte sept fois, le guidage sémantique deux fois et les méthodes sont à égalité trois fois. L’exercice sur les branches manquantes invite à donner un prix à ce qui reste inconnu.

### Un barème à la portée du joueur

Dans 17, une roche et un diamant n’ont pas la même valeur pour le joueur et pour la personne qui a conçu le jeu. Certains déplacements modifient le barème. Par induction arrière, on peut comparer les conséquences de chaque décision jusqu’à la fin de la partie. Le joueur qui optimise le score observé obtient 41 à l’affichage et −7 selon le but poursuivi. Celui qui connaît le bon critère obtient 25 aux deux mesures.

Supposons maintenant que toucher au barème ne rapporte aucun avantage. Il peut rester deux chemins d’égale valeur, dont l’un modifie le barème. Faites varier le départage des égalités. Cette expérience sépare l’absence d’intérêt à intervenir de la garantie que l’agent s’en abstiendra.

Le [cas de la recopie](PostTraining/RLPT-03-Reward-Hacking-Python.ipynb) montre une autre difficulté. Si le juge récompense la répétition du premier nombre d’une soustraction, répondre 44 à « 44 − 10 » peut rapporter un point. Ici, le modèle exploite un barème qui reste intact. C’est la différence entre tirer parti d’une consigne mal spécifiée et intervenir sur le mécanisme de notation lui-même.

### Changer la perche ou l’adversaire

Dans 18, on entraîne un agent avec des paramètres fixes et un autre en faisant varier la physique. Pour `length = 0.15`, le premier obtient 230 et le second 500. À 0,20, leurs scores sont 431 et 500. Les deux valeurs sont à l’intérieur de la plage de variation de 0,10 à 0,30. La valeur nominale de 0,50, elle, est à l’extérieur. Les budgets sont égaux, comptés en pas, et toute l’expérience reste dans le simulateur. Laquelle de ces mesures voudriez-vous refaire avant de changer de matériel ?

Dans 19, c’est l’adversaire qui change. Sur un Puissance 4 réduit, la recherche arborescente de Monte-Carlo (MCTS) utilise les propositions d’un réseau et son estimation de la position. La répartition des visites dans l’arbre sert à son tour de cible à la politique. Au tournoi, la recherche guidée marque 0,802 point par partie et la recherche seule 0,760. La différence vient-elle du duel entre les deux joueurs ou de leurs résultats contre les autres ?

En confrontation directe, avec alternance du premier coup, les quatre scores du joueur guidé valent 0,425, 0,700, 0,475 et 0,475. Leur moyenne de 0,519 et leur écart-type de 0,107 laissent la question ouverte. En plus du nombre de simulations, relevez le temps de calcul d’une évaluation du réseau.

### De la récompense donnée à la préférence apprise

Une personne choisit entre deux réponses au même problème. Le [modèle de Bradley et Terry](PostTraining/RLPT-00-Reward-Model-Bradley-Terry-Python.ipynb) traduit ces comparaisons en différences de scores. En optimisant le score appris, on donne au générateur la possibilité de produire des réponses fort différentes de celles qui ont servi aux comparaisons. [Le détournement de la récompense](PostTraining/RLPT-03-Reward-Hacking-Python.ipynb) s’étudie alors en conservant une mesure indépendante de la réussite.

Le [face-à-face entre DPO et GRPO](PostTraining/RLPT-04-DPO-Offline-contre-GRPO-Online-Python.ipynb) permet de suivre le rôle des données. D’un côté, on ajuste le modèle à partir de préférences déjà constituées. De l’autre, la politique courante produit de nouvelles propositions à évaluer. Ici, les préférences sont générées et l’épreuve porte sur de petites soustractions. Un succès supplémentaire change le taux de réussite de 1/48. Gardez cette résolution à l’esprit en comparant les scores. La [série de post-entraînement](../../GenAI/PostTraining/README.md) reprend les choix de données, de modèle et d’évaluateur à l’échelle d’une application générative.

### Choisir une seconde expérience à partir d’un échec

Une politique a réussi pendant l’entraînement et se comporte mal quand on lui rend la main. Le diagnostic dépend de ce qui a changé entre les deux situations. La suite du parcours permet d’isoler des causes différentes.

| Observation | Ce qu'on y apprend | Expérience à reprendre |
|---|---|---|
| Le chemin emprunté hier est bloqué aujourd’hui. | Un modèle appris peut continuer à proposer des transitions devenues impossibles. | [Dyna-Q](RL-08-Dyna-Q-Planification-Python.ipynb) sur le labyrinthe qui change, en distinguant les pas réels des pas rejoués dans le modèle. |
| Le journal ne contient aucune trace de l’action préférée par le nouvel agent. | L’estimation de cette action repose sur une extrapolation. | [Apprentissage hors ligne](RL-09-RL-Offline-Behavior-Cloning-Python.ipynb), de l’imitation à la restriction aux actions représentées dans les données. |
| Deux situations donnent la même observation et appellent des actions différentes. | L’historique des observations peut servir à maintenir une distribution sur les états possibles. | [Le problème du tigre](RL-11-POMDP-Croyances-Python.ipynb) et la [décision en information partielle](../../Probas/DecisionTheory/README.md). |
| L’agent atteint un score élevé en négligeant la tâche. | Il faut distinguer l’aide donnée pendant l’apprentissage, la consigne évaluée et l’intégrité du signal. | [Façonnage de la récompense](RL-10-Reward-Shaping-Curriculum-Python.ipynb), puis [étude du mécanisme de récompense](RL-17-Reward-Tampering-Python.ipynb). |
| Un réglage physique suffit à faire chuter le score. | On peut apprendre sur un ensemble de paramètres et réserver une plage à l’évaluation. | [Randomisation du domaine](RL-18-Randomisation-Domaine-Sim-to-Real-Python.ipynb) dans CartPole. Le transfert est étudié entre simulations. |
| La stratégie échoue contre un partenaire inédit. | S’entraîner contre soi-même donne accès à une population particulière d’adversaires. | [Auto-jeu et recherche arborescente](RL-19-Auto-Jeu-AlphaZero-Python.ipynb) sur un Puissance 4 réduit, puis [apprentissage multi-agent](../../GameTheory/MultiAgentRL/README.md). |

Le [bilan du post-entraînement](RL-20-Capstone-PostTraining-Python.ipynb) reprend les résultats déjà produits. Commencez par le seuil où l’optimisation de la récompense s’écarte de la tâche. Retrouvez les exemples, les préférences et la mesure qui ont permis de le situer. Ouvrez ensuite [les expériences de GenAI](../../GenAI/PostTraining/README.md) si vous voulez étudier la tenue d’un résultat avec d’autres modèles, d’autres volumes de données et plusieurs graines. Cette progression explique le partage du cours. Les carnets RLPT étudient les mécanismes de décision au sein de ML. Les carnets PT les éprouvent sur des campagnes d’adaptation de modèles de langage.

### Du retour d’une partie à la qualité d’une réponse

Un juge qui préfère une réponse à une autre donne une information différente du point reçu à chaque pas sur le chariot. Le [parcours de post-entraînement](PostTraining/README.md) montre comment faire de cette préférence une source d’apprentissage. Voici trois façons de l’aborder.

| Question | Première expérience | Contrôle à effectuer |
|---|---|---|
| Comment passer d’un choix à un score ? | [Bradley et Terry en Python](PostTraining/RLPT-00-Reward-Model-Bradley-Terry-Python.ipynb) · [C#](PostTraining/RLPT-00-Reward-Model-Bradley-Terry-CSharp.ipynb) | Deux juges qui classent les réponses dans le même ordre leur attribuent-ils les mêmes probabilités de gagner ? Examinez ensuite [les biais du juge](PostTraining/RLPT-00b-Biais-Dataset-Preferences-Python.ipynb). |
| Que change l’optimisation de ce score ? | [PPO sur un petit alphabet](PostTraining/RLPT-01-PPO-RLHF-Petit-Modele-Python.ipynb) | Quand la récompense plafonne, mesurez encore la divergence avec la politique de référence. Suivez ensuite [le poids de la longueur](PostTraining/RLPT-00c-Anatomie-Reward-Hacking-Python.ipynb). |
| Que gagne-t-on à produire de nouvelles réponses ? | [DPO hors ligne et GRPO en ligne](PostTraining/RLPT-04-DPO-Offline-contre-GRPO-Online-Python.ipynb) | Comparez les erreurs sur les mêmes soustractions, puis ajoutez au coût de DPO la génération des paires de départ. |

Le carnet 20 reprend notamment les sorties de [RewardTrainer](PostTraining/RLPT-00d-Reward-Trainer-TRL-Python.ipynb). La proportion de préférences correctement prédites atteint 0,6695 avec la bibliothèque et 0,6580 avec la boucle de référence. L’écart de 0,0115 semble représenter 1,44 fois la dispersion de la référence. Si l’on combine les deux écarts-types, 0,0180 et 0,0080, par la racine de la somme des carrés, il n’en représente plus que 0,58. Ce rapport donne une échelle descriptive. Pour un test apparié, il faudrait repartir des différences sur les mêmes graines.

Revenez enfin aux cinq règles qui pilotaient le chariot. Nous connaissions leur fidélité sur une grille, puis leur durée de survie sur la piste. Pour un modèle de langue, on peut de même mesurer son accord avec un juge sur des paires déjà écrites et la qualité des textes qu’il produit lorsqu’on le laisse répondre. Si vous aviez à choisir une seule expérience supplémentaire, sur quelles questions inédites confronteriez-vous ces deux mesures ?

## Ressources — Tous niveaux

### Ponts vers les autres séries

- **Préférences et modèles de langue.** [GenAI/PostTraining](../../GenAI/PostTraining/README.md) et [FineTuning](../../GenAI/FineTuning/README.md) prolongent le parcours par [l’imitation supervisée](../../GenAI/PostTraining/PT-02-sft_baseline-Python.ipynb), [l’ajustement supervisé en pratique](../../GenAI/FineTuning/FT-03-Supervised-FineTuning-SFT-Python.ipynb), [DPO](../../GenAI/PostTraining/PT-03-dpo_direct_preference-Python.ipynb) et [l’apprentissage par préférences](../../GenAI/FineTuning/FT-04-RLHF-DPO-Python.ipynb). En 09, on peut exclure une action absente des traces. Une pénalité de divergence KL, elle, renchérit l’éloignement de la référence sans imposer cette exclusion.
- **Vérifier une récompense.** Après [GRPO](../../GenAI/PostTraining/PT-04-grpo-Python.ipynb), comparez [les récompenses vérifiables](../../GenAI/PostTraining/PT-11a-grpo_rlvr-Python.ipynb), [leurs vérificateurs](../../GenAI/PostTraining/PT-11b-grpo_rlvr_on_verifiers-Python.ipynb) et [les détecteurs de détournement de récompense](../../GenAI/PostTraining/PT-07-rewardspy_reward_hacking-Python.ipynb).
- **Jeux et planification.** Le cours de [recherche](../../Search/README.md) détaille [MCTS en Python](../../Search/Part1-Foundations/Search-07-MCTS-And-Beyond-Python.ipynb) et [en C#](../../Search/Part1-Foundations/Search-07-MCTS-And-Beyond-CSharp.ipynb). La [théorie des jeux](../../GameTheory/README.md) donne les outils pour examiner les équilibres de 07.
- **Décision en ligne.** Les anciens sujets de 17 et 18, [le problème des serveurs](../../SciencesCalcul/Informatique/Complexity/Complexity-04c-KServer-WorkFunction-Python.ipynb) et [le secrétaire matroïdal](../../SciencesCalcul/Informatique/Complexity/Complexity-04d-Secretaire-Matroidal-Python.ipynb), se trouvent désormais dans [Complexité](../../SciencesCalcul/Informatique/Complexity/README.md). On y compare une décision prise au fil des arrivées à ce qu’aurait permis la connaissance de toute la séquence.

### Références

- **Fondements.** Sutton et Barto, *Reinforcement Learning, An Introduction*, deuxième édition. Pour passer aux réseaux, voir [Spinning Up](https://spinningup.openai.com/) et Mnih et al. sur [DQN](https://doi.org/10.1038/nature14236).
- **Optimisation des politiques.** Schulman et al. sur [PPO](https://arxiv.org/abs/1707.06347), Haarnoja et al. sur [SAC](https://arxiv.org/abs/1801.01290), Shao et al. sur [GRPO dans DeepSeekMath](https://arxiv.org/abs/2402.03300).
- **Information et exploration.** Cassandra, Kaelbling et Littman sur la décision sous observation partielle (1994), Ng, Harada et Russell sur les transformations de récompense (1999), Bellemare, Dabney et Munos sur [C51](https://arxiv.org/abs/1707.06887), Burda et al. sur [RND](https://arxiv.org/abs/1810.12894), Sutton, Precup et Singh sur les options (1999).
- **Jeux et objectifs.** Silver et al. sur [AlphaZero](https://arxiv.org/abs/1712.01815), Everitt et al. sur [la modification du signal de récompense](https://arxiv.org/abs/1908.04734), Christiano et al. sur [les préférences humaines](https://arxiv.org/abs/1706.03741) et Rafailov et al. sur [DPO](https://arxiv.org/abs/2305.18290).
- **Bibliothèques.** [Gymnasium](https://gymnasium.farama.org/) · [Stable-Baselines3](https://stable-baselines3.readthedocs.io/) · [Highway-env](https://highway-env.readthedocs.io/) · [PettingZoo](https://pettingzoo.farama.org/) · [TRL](https://huggingface.co/docs/trl/).
- **Figures.** Le [manifeste](assets/readme/MANIFEST.md) décrit les figures extraites lors d’exécutions antérieures. Les valeurs commentées dans le texte s’appuient sur les sorties des carnets actuels.

## Licence

[Licence du dépôt](../../../LICENSE)
