# Du signal au portefeuille — Que se passe-t-il au milieu du mois ?

[↑ Cours de trading quantitatif](../../README.md) · [Ouvrir le programme](main.py)

Nous sommes le 15 du mois. Une action vient de retrouver un momentum positif. Le programme prévoit un rééquilibrage mensuel. Faut-il attendre le mois prochain pour que le modèle signale la hausse ? Et si ce signal apparaît aujourd’hui, à quel moment le verra-t-on dans le portefeuille ?

Dans le [premier gabarit](../starter/README.md), la comparaison des moyennes et la demande d’achat tiennent dans la même fonction. Ici, plusieurs modules se partagent la décision. Le meilleur moyen de comprendre cette architecture est de suivre un titre, de son entrée dans l’univers jusqu’à l’ordre exécuté.

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture).

- **Pour suivre un titre**, commencez par le filtre sur les composantes de SPY.
- **Pour comprendre les dates**, comparez l’instant où le signal est émis à son échéance et au calendrier de construction du portefeuille.
- **Pour vérifier le résultat**, relevez dans une simulation les cibles et les ordres associés à un seul symbole.

## Parcours principal — Découverte

| Étape dans [main.py](main.py) | Ce qu'on y apprend |
|---|---|
| `filter_universe` | Écarter les poids absents ou non positifs, trier les autres par ordre décroissant et conserver jusqu’à 100 composantes. |
| `on_securities_changed` | Associer à chaque titre entrant un indicateur de variation relative du cours sur 90 périodes quotidiennes. Retirer du dictionnaire les indicateurs des titres sortants. |
| `MomentumAlphaModel.update` | Émettre un signal haussier, appelé `Insight`, quand le titre dispose d’une barre de prix, que son indicateur est prêt et que sa variation est positive. |
| `EqualWeightingPortfolioConstructionModel` | Transformer les signaux en cibles de même poids, avec une règle de calendrier en début de mois. |
| `TrailingStopRiskManagementModel` | Réexaminer les positions à partir d’un seuil de protection suiveuse de 5 %. |
| `ImmediateExecutionModel` | Transmettre les ajustements nécessaires pour rejoindre les cibles retenues. |

Le classement initial repose sur la pondération dans le fonds, même si un commentaire évoque le volume échangé. Ce poids décide quels titres le modèle peut observer. L’équipondération intervient plus tard, lorsque le portefeuille répartit l’exposition entre les titres sélectionnés.

## Approfondissements — Trois dates à ne pas confondre

Reprenons notre action au milieu du mois. Supposons que l’indicateur soit prêt et qu’une barre soit disponible à chaque appel.

| Appel | Momentum | Nouveau signal produit par le modèle |
|---|---:|---|
| 14 du mois | −1 % | Aucun |
| 15 du mois | +2 % | Hausse, échéance en fin de mois |
| 16 du mois | +2 % | Nouvelle indication de hausse, même échéance |
| 17 du mois | 0 % | Aucun |

La méthode `update` examine le signe du momentum à chaque appel. Elle peut donc répéter un signal positif. À zéro ou en dessous, elle n’émet aucun nouveau signal. Pour connaître le sort de la position le 17, examinez les signaux encore actifs, puis les cibles et la décision du module de risque.

L’échéance `Expiry.END_OF_MONTH` borne la durée de validité du signal. Le constructeur de portefeuille reçoit pour sa part une règle de début de mois liée à SPY. Enfin, trente minutes après l’ouverture de la première séance du mois, `trigger_rebalance` active un indicateur que `on_data` remet à zéro après avoir compté les positions. Seule la méthode `on_data` lit ce drapeau, pour alimenter le journal. Le modèle de signaux ne le consulte pas et le constructeur de portefeuille reçoit sa propre règle de calendrier.

## Installation — Retrouver les décisions dans LEAN

Créez un projet Python de simulation dans l’environnement du cours et utilisez [main.py](main.py). Vérifiez la disponibilité des compositions historiques de SPY et des prix quotidiens de ses composantes. Le scénario demande la période du 1er janvier 2021 au 31 décembre 2024, un capital de 100 000 et un compte sur marge simulé.

La préparation dure 100 jours calendaires. Un indicateur sur 90 observations de marché peut encore manquer de données à l’issue de cette période, surtout pour un titre qui vient d’entrer dans l’univers. Contrôlez `is_ready` avant d’interpréter une absence de signal.

Pour vérifier le calendrier, notez séparément la date du premier signal positif, sa date d’expiration, la première cible non nulle et l’heure du premier ordre exécuté. Le message mensuel indique combien de positions sont actives. Seule la trace des cibles et des ordres permet de reconstituer les changements intervenus entre deux messages. Le gabarit ne fournit aucune trace historique de référence.

## Pour aller plus loin — Recherche

Dans une copie, conditionnez explicitement l’émission des signaux à la première séance du mois. Conservez les mêmes données et paramètres. Comparez le nombre de signaux, les changements de cibles et la rotation du portefeuille. Une réduction du nombre de signaux entraîne-t-elle une réduction proportionnelle des transactions ? Reprenez ensuite l’expérience avec une autre durée de momentum.

## Ressources — Tous niveaux

- Le [cours sur les modèles alpha](../../../Python/QC-Py-13-Alpha-Models-Python.ipynb) détaille les propriétés d’un signal et le partage des rôles entre modules.
- Le [cours sur le risque](../../../Python/QC-Py-10-Risk-Portfolio-Management-Python.ipynb) permet de retrouver le lien entre exposition et protection.
- Le projet [Momentum sectoriel](../../examples/Sector-Momentum/README.md) ajoute une sélection par secteur et une construction par parité de risque. Le [gabarit avancé](../advanced/README.md) pose à son tour la question des dates, cette fois au moment de l’apprentissage.
