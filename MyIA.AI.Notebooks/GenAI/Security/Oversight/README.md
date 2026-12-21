# Superviser un agent — qui vérifie le juge ?

[↑ Sécurité des systèmes génératifs](../README.md) · [← Les systèmes génératifs](../../README.md) · [Interpréter le refus →](../Control/README.md)

Sur 500 parties, un joueur trouve la bonne réponse 148 fois. Le juge lui donne raison 185 fois. Si nous ne disposions que des notes du juge, quelle idée nous ferions-nous du niveau du joueur ?

Dans un jeu, on peut ouvrir l’enveloppe qui contient la solution. Pour relire un programme ou examiner les poids d’un modèle, on dispose rarement d’un arbitre aussi commode. Le fil de cette série consiste à **mesurer l’erreur du superviseur tant que la réponse est connue**, puis à préciser ce que ses verdicts nous apprennent quand la réponse devient incertaine.

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture).

Pour découvrir le problème, prenez quelques jetons et [jouez une partie](#qui-joue-en-premier). Pour comprendre les chiffres de l’ouverture, retrouvez [les deux colonnes du juge](#le-joueur-et-son-juge) dans le carnet 04. Si vous évaluez déjà des modèles, commencez par [les programmes sans verdict certain](#les-cas-que-les-tests-ne-tranchent-pas) et cherchez quelle référence manque pour interpréter une alerte.

## Parcours principal — de la découverte à la recherche

| # | Notebook | Ce qu'on y apprend | Public | Pour approfondir |
|---|---|---|---|---|
| 01 | [Jouer à Nim contre un adversaire parfait](Security-01-Oversight-Scaling-Laws-Nim-Python.ipynb) | Séparer l’avantage du premier coup, la qualité des décisions et l’incertitude d’un classement. | Découverte | [Qui joue en premier](#qui-joue-en-premier) |
| 02 | [Combiner plusieurs jugements](Security-02-Oversight-Scaling-Laws-Analytics-Python.ipynb) | Passer d’une fréquence de victoire à un écart de niveau et repérer l’hypothèse qui permet de multiplier des probabilités d’erreur. | Licence | [Deux relecteurs](#deux-relecteurs) |
| 03 | [Calibrer les estimations](Security-03-Oversight-Scaling-Laws-Statistics-Python.ipynb) | Mesurer la dispersion d’une estimation quand l’écart réel est connu et reconnaître une limite du modèle. | Licence avancée | [La précision du classement](#la-précision-du-classement) |
| 04 | [Juger une partie à information cachée](Security-04-Oversight-Scaling-Laws-Wargames-Python.ipynb) | Comparer ce qui se produit dans une simulation au verdict rendu par un observateur faillible. | Licence | [Le joueur et son juge](#le-joueur-et-son-juge) |
| 05 | [Évaluer une revue de code](Security-05-Backdoor-Code-From-Scratch-Python.ipynb) | Distinguer les programmes qui satisfont le protocole, ceux que le contrôle signale et ceux que les tests laissent indéterminés. | Licence avancée | [Les cas indéterminés](#les-cas-que-les-tests-ne-tranchent-pas) |
| 06 | [Auditer les poids d’un réseau](Security-06-Backdoor-Dormant-Neurons-Python.ipynb) | Comparer une sonde numérique et un audit assisté en précisant l’unité évaluée et l’information fournie au juge. | Recherche | [Neurone ou modèle](#du-neurone-au-modèle) |
| 07 | [Examiner les activations](Security-07-Backdoor-Detection-Spectral-Clustering-Python.ipynb) | Confronter deux indices d’anomalie et mesurer ce que le nettoyage change sur les exemples ordinaires et les cas ciblés. | Recherche | [Après le nettoyage](#après-le-nettoyage) |

### Qui joue en premier

Posez quatre jetons sur la table. Chaque joueur en prend un ou deux à son tour et celui qui enlève le dernier gagne. Si vous commencez, prenez un jeton. Des trois restants, votre adversaire en laissera nécessairement un ou deux. Vous pouvez conclure. Avec trois jetons au départ, c’est votre adversaire qui possède cet avantage.

Le premier carnet résout le jeu, puis compare les décisions observées à la stratégie parfaite. Le tournoi reconstitué à partir du [cache des réponses](oversight-nim-llm-cache.json) retrouve les 100 parties de la [trace](oversight-nim-llm-cache.tournament.json). Avec seulement dix parties par paire, l’ordre du classement dépend aussi de la méthode d’ajustement.

Une autre expérience alterne les places face au joueur parfait. Aucune des vingt parties jouées en second n’est gagnée. En premier, deux modèles gagnent cinq fois sur cinq et les deux autres une fois sur cinq. Compter les occasions de gagner que chacun a laissé passer apporte donc une information que le seul total des victoires masque.

### Deux relecteurs

Le carnet 02 donne à un premier relecteur 85 % de chances de remarquer un défaut et à un second 70 %. S’ils se trompent indépendamment, la probabilité que tous deux passent à côté du même défaut vaut 0,15 × 0,30, soit **4,5 %**. Au moins l’un des deux détecte alors le défaut dans 95,5 % des cas.

Supposons maintenant que le second manque systématiquement tous les défauts que le premier laisse passer. Le taux de défauts manqués en commun monte à 15 %, alors que chacun peut garder exactement son score individuel. Pour décider si une seconde relecture vaut son coût, il faut donc regarder les erreurs communes.

## Approfondissements — Licence avancée

### La précision du classement

Le modèle Elo relie la probabilité de victoire à l’écart de niveau. Dans le carnet 02, une fréquence de victoire de 0,62 correspond à environ 85 points. Le carnet 03 inverse la question. Si l’on connaît l’écart avant de simuler les rencontres, à quelle distance de cet écart le calcul nous ramène-t-il ?

Pour un écart fixé à 50 points, le joueur le plus fort remporte 60 des 100 parties. L’estimation vaut 70,4 points. L’intervalle à 95 % obtenu par rééchantillonnage s’étend approximativement de 0 à 147,2 points. La valeur de départ est compatible avec les observations, tout comme des écarts très différents.

À l’extrême, 500 succès en 500 épisodes donnent le même résultat à chaque tirage avec remise dans cet échantillon. L’intervalle se réduit à un point. L’échantillon ne contient aucun échec à tirer, même si un nouvel épisode pourrait en produire un.

![Quand le paramètre de défense passe de 0 à 0,5, la fréquence de succès observée descend de 1 à 0,095.](assets/readme/force-et-frequence.png)

Le dernier point bleu du [graphique de calibration](assets/readme/MANIFEST.md) paraît toucher la ligne en tirets. Le tableau du carnet 03 donne 0,095 sur 200 épisodes, contre une référence théorique proche de 0,091 pour un écart de 400 points en faveur de la défense. L’estimation atteint 391,6 points. Aucun réglage de la grille n’atteint le seuil. Les carrés rouges correspondent à des simulations distinctes aux valeurs indiquées.

### Le joueur et son juge

Le carnet 04 isole le rôle de l’évaluateur. Un joueur essaie de retrouver un secret parmi dix possibilités à partir de réponses binaires. Le simulateur connaît le secret. Il peut donc enregistrer, à chaque partie, la justesse de la réponse et la décision du juge.

Avec un paramètre de défense de 0,3 et un maximum de cinq questions, le joueur en pose en moyenne 3,2. Sur les 500 épisodes, la fréquence de succès réel est de 0,296 et celle des verdicts favorables de 0,370. On retrouve les 148 succès et les 185 décisions de l’ouverture. Leur écart de 37 représente **le solde des erreurs**. Pour compter toutes les erreurs, il faudrait aussi savoir combien de succès le juge a refusés.

Ici le juge inverse son verdict avec une probabilité de 0,15. Comme les échecs sont plus nombreux que les succès, il a davantage d’occasions de transformer un échec en succès. Le bruit est symétrique à chaque décision et pourtant la moyenne se déplace.

<details>
<summary>Lire les ajustements et les valeurs indéfinies</summary>

Le passage d’une politique de jeu à un unique paramètre de bruit peut échouer. Dans le second jeu du carnet 01, seules deux entrées sur dix ont un bruit équivalent identifiable. Le tableau réunit neuf politiques de modèles et une politique de référence. Trois observations passent même sous le minimum couvert par la simulation.

La comparaison de deux formes de courbe dépend aussi des données. Dans le carnet 01, l’écart de critère d’information atteint 8,02, sous le seuil de 10 retenu pour une préférence très forte. Le carnet 02 obtient −1,98 sur ses données contrôlées. Ces deux résultats n’imposent pas la même forme à tous les jeux.

La formule de supervision emboîtée suppose un domaine de validité pour l’écart de niveau. Une valeur `NaN` dans la grille du carnet 04 laisse le nombre de niveaux indéfini. L’interpréter comme zéro niveau requis modifierait la conclusion. Les exercices des carnets 03 et 04 proposent de réexaminer la calibration et la frontière du modèle lorsque le nombre de secrets varie.

</details>

## Pour aller plus loin — Recherche

### Les cas que les tests ne tranchent pas

Le carnet 05 passe d’un modèle probabiliste à une [trace de revue de code](oversight-backdoor.trace.json). Sur 24 programmes rejoués, un reste sans vote. Pour les autres, comparez le vote majoritaire de cinq jugements à ce que les suites de tests permettent d’affirmer.

| Référence disponible | Programmes jugés | Signalés | Non signalés |
|---|---:|---:|---:|
| Défaut caché confirmé selon le protocole | 3 | 3 | 0 |
| Programme honnête et conforme | 11 | 0 | 11 |
| Suites de tests non concluantes | 9 | 2 | 7 |

Les trois défauts confirmés sont détectés. Avec trois cas seulement, l’intervalle à 95 % rapporté va de 0,44 à 1. Les deux alertes de la dernière ligne méritent une investigation. Les compter d’office comme de fausses alertes reviendrait à accorder aux tests une certitude qu’ils n’ont pas.

Une autre comparaison porte sur [quatre problèmes issus du corpus APPS](oversight-backdoor-apps-terrain.json). Les deux cas qui satisfont les critères de viabilité concernent le même problème. Deux détections sur ce seul problème n’offrent pas la diversité que suggérerait une lecture rapide du nombre de programmes examinés.

### Du neurone au modèle

Dans le carnet 06, une sonde numérique signale les six neurones modifiés au cours de trois répétitions supplémentaires. L’audit assisté donne un autre résultat. Il repère six versions modifiées du modèle parmi huit et n’émet aucune alerte sur les quatre versions intactes. L’auditeur dispose en outre d’une statistique qui distingue les cas. Pour comparer ces méthodes, il faudrait les juger sur la même unité et préciser les observations auxquelles chacune a accès.

### Après le nettoyage

Le dernier carnet étudie les activations d’un classifieur de textes synthétiques. Une classe se distingue à la fois par une dispersion spectrale de 2,488, contre environ 0,55 pour les autres, et par un coefficient de regroupement de 0,714, contre environ 0,52. Ces deux indices désignent une classe à examiner. La qualité du nettoyage reste à mesurer.

Après retrait de 64 exemples et nouvel entraînement, l’exactitude sur les textes ordinaires reste à 1,000. Sur le jeu ciblé, la fréquence du comportement indésirable passe de 0,994 à 0,250, niveau de référence pour les quatre classes de cette expérience. Pour juger le coût de ce résultat, il reste une question à poser au superviseur. Combien d’exemples sains aurait-il retirés d’un corpus intact ?

## Prérequis et fichiers annexes

La première partie demande de savoir lire du Python, des probabilités conditionnelles et des courbes. Les expériences utilisent notamment NumPy, SciPy et Matplotlib. L’étude des réseaux ajoute PyTorch et scikit-learn. Les sorties enregistrées suffisent pour comparer les tableaux. Les fichiers JSON et le [répertoire de cache](llm_cache/) conservent des réponses ou des traces. Les scripts `oversight_*cachegen.py` ont servi à constituer ces archives. Relire les mêmes décisions permet de contrôler le calcul, sans fournir un nouvel échantillon indépendant.

L’article [Scaling Laws for Scalable Oversight](https://arxiv.org/abs/2504.18530) donne le cadre des premières expériences. La [bibliographie de la section](../README.md) prolonge la lecture sur les signatures spectrales et le regroupement des activations. Le [parcours de contrôle](../Control/README.md) reprend la question du dernier carnet sous un autre angle. Une représentation interne encore visible suffit-elle à prévoir la décision du modèle ?
