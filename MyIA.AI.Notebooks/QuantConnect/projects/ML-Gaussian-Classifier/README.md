# ML-Gaussian-Classifier — Une même journée, plusieurs prévisions

Imaginez deux valeurs technologiques. La première monte pendant que la seconde baisse. Pour prévoir la direction de chacune, faudrait-il ne regarder que sa propre histoire ? Dans ce projet, les deux modèles voient les fluctuations des deux titres. Ce qui change de l’un à l’autre, c’est la question posée à ces données communes.

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture).

Pour découvrir le classifieur, suivez [la construction d’une observation](#objectif--un-tableau-commun-une-cible-par-titre). Pour comprendre ce que signifie « hausse », comparez [les deux calendriers](#quelles-ouvertures-comparer). Pour essayer le programme, commencez par [les paramètres et les données](#exécution).

## Objectif — Un tableau commun, une cible par titre

Au début de la semaine de marché, l’algorithme classe les valeurs du secteur technologique par capitalisation. Avec les paramètres d’origine, il conserve jusqu’à dix titres. Pour chacun, il mesure chaque jour le rendement entre ouverture et clôture. Un titre qui ouvre à 100 et clôture à 102 apporte ainsi une variation de 2 %.

Lorsqu’une nouvelle séance arrive, sa variation prend la première place dans une fenêtre qui en conserve quatre. Le programme juxtapose ces fenêtres. Si les dix titres sont prêts et disposent des mêmes dates, une seule observation contient donc quarante valeurs. On peut y lire à la fois le passé récent d’une action et celui des autres titres du secteur.

Pour entraîner le modèle du premier titre, on associe ce tableau au signe de son rendement futur. Pour le deuxième, on reprend les mêmes colonnes et on change la série des réponses. Chaque `GaussianNB` estime, classe par classe, une moyenne et une variance pour chaque variable. Il combine les informations en supposant les variables indépendantes une fois la classe connue. Cette hypothèse mérite examen quand les actions du même secteur évoluent ensemble.

### Quelles ouvertures comparer

Dans [main.py](main.py), suivez le chemin d’une séance depuis `_warm_up` jusqu’à `_consolidation_handler`. Les deux méthodes cherchent le signe d’une variation de cours entre deux ouvertures. Elles ne datent pas cette variation de la même façon.

| Étape | Départ du rendement | Arrivée | Date qui reçoit la réponse |
|---|---|---|---|
| Constitution de l’historique à la date t | Ouverture en t+1 | Ouverture en t+22 | t |
| Mise à jour à la date du jour | Dernière ouverture disponible remontant à au moins trente jours civils | Ouverture du jour | Date de l’ouverture de départ |

Les jours fériés font varier le nombre de séances comprises dans trente jours civils. Même avec un calendrier régulier, la première méthode commence à l’ouverture qui suit la date de l’observation. La seconde associe la réponse au jour de départ lui-même. Pour comparer leurs résultats, relevez les trois dates du tableau pour un même titre.

<details>
<summary>Vérifier le démarrage sur un historique court</summary>

Une fois les quatre variations réunies, la méthode de mise à jour cherche une ouverture assez ancienne. Si elle n’en trouve aucune, elle quitte la fonction avant d’ajouter celle du jour à `previous_opens`.

Essayez deux historiques fictifs de quatre puis trente séances de semaine consécutives, sans jours fériés, suivies d’une nouvelle séance. Dans le premier cas, aucune ouverture ne remonte à trente jours civils. Dans le second, on peut dater une réponse et enregistrer l’ouverture courante. Sur un titre récemment introduit, suivez donc séparément la progression des variables et celle des réponses disponibles.

Le chargement initial demande des prix en mode `SCALED_RAW`. L’univers reçoit ensuite les cours en mode `RAW`. En cas de division d’action, `on_splits` réinitialise l’historique du titre. Vérifiez la continuité des rendements de part et d’autre de cette date.

</details>

## Fichiers — De la sélection aux ordres

Le programme Python réunit la recherche de titres, l’apprentissage et les ordres. Pour retrouver les étapes de l’exemple 15 de la section 06 de *Hands-On AI Trading*, ouvrez directement [le fichier de stratégie](main.py).

1. `_is_ready` demande, par défaut, 132 observations de variables par titre. `_train` conserve les dates communes aux variables et aux réponses de tous les titres prêts. Il faut encore au moins vingt dates communes pour ajuster les modèles.
2. En début de semaine, l’apprentissage est programmé à 9 h. Deux minutes après l’ouverture, `_trade` rassemble les observations les plus récentes et interroge chaque modèle disponible.
3. Les titres dont la classe prédite vaut +1 se partagent le capital à parts égales. Trois réponses positives conduisent à un tiers par titre. Sans réponse positive, le programme demande la liquidation des positions.

La fréquence quotidienne décrit donc l’arrivée des données. La décision de portefeuille suit le calendrier hebdomadaire.

## Mesures — Ce que l’on peut rapprocher du programme

Les valeurs historiques rapportées pour cet exemple sont un Sharpe de **0,361**, une croissance annualisée de **12,49 %** et un recul maximal de **47,4 %**. Aucune période ni référence de simulation ne les accompagne. Le programme indique comme bornes le 1er janvier 2015 et le 1er janvier 2026. Pour attribuer ces chiffres à cette fenêtre, il faudrait retrouver la simulation et ses paramètres.

## Exécution

Avec [LEAN et les données journalières](../../GETTING-STARTED.md), lancez depuis la racine du dépôt la commande suivante.

```bash
lean backtest "MyIA.AI.Notebooks/QuantConnect/projects/ML-Gaussian-Classifier"
```

Sur QuantConnect Cloud, copiez `main.py` dans un projet Python, compilez, puis lancez le backtest.

Prévoyez les données fondamentales de secteur et de capitalisation pour la sélection. Vérifiez que `days_per_sample`, `samples` et `universe_size` sont bien des entiers si vous remplacez les valeurs par défaut de 4, 100 et 10. En mode réel, le code prévoit aussi une sauvegarde sous la clé `gnb_models.pkl`. La simulation historique peut entraîner ses modèles localement.

[Retrouver les projets](../README.md) · [Comparer avec un modèle commun à plusieurs fonds](../ML-SVM/README.md)
