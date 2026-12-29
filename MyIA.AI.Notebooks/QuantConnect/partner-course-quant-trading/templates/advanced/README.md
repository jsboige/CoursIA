# Template Avancé - Machine Learning sur BTC

Le cours valait 100 hier. Il clôture aujourd'hui à 102. Si vous donnez au modèle le rendement de +2 % et lui demandez si le cours a progressé aujourd'hui, il possède déjà la réponse. Vous pouvez aussi lui demander dès maintenant si la hausse va se poursuivre demain : pour vérifier cette prévision, il faudra attendre une observation de plus. Cette différence d'une journée change le sens de toute l'expérience. Le gabarit permet de suivre le chemin d'une observation à travers une forêt aléatoire, de comprendre ce que mesure le score affiché et de préparer une évaluation où la réponse est encore inconnue au moment de la décision.

## Description

Ce template implémente une stratégie de trading algorithmique sur BTCUSDT utilisant un modèle de Machine Learning (RandomForestClassifier) pour prédire la direction du prix. Le modèle est entraîné directement dans l'algorithme et ré-entraîne mensuellement pour s'adapter aux conditions de marché.

## Pipeline ML

```
Donnees de marche (BTCUSDT Daily)
        |
        v
Feature Engineering
  - SMA(20) ratio : prix / SMA (tendance)
  - RSI(14) normalise : 0-1 (momentum)
  - EMA(10)/EMA(50) ratio : croisement (signal)
  - DailyReturn : rendement journalier (volatilite)
        |
        v
Entrainement (RandomForestClassifier)
  - 100 arbres, profondeur max 5
  - Fenetre glissante de 252 jours (~1 an)
  - Re-entrainement automatique chaque mois
        |
        v
Prediction quotidienne
  - 1 = hausse prevue -> Position longue (100%)
  - 0 = baisse prevue -> Cash (flat)
        |
        v
Execution sur Binance Cash
```

## Suivre le code, étape par étape

| Étape dans [main.py](main.py) | Ce qu'on y apprend |
|---|---|
| `Initialize` | Suivre BTCUSDT à la journée, préparer les indicateurs et rechercher un modèle sauvegardé. |
| `BuildFeatures` | Décrire la clôture avec quatre valeurs numériques calculées à partir des prix. |
| `OnData` | Former un exemple, le conserver dans une fenêtre glissante et traduire la classe prédite en décision de portefeuille. |
| `TrainModel` | Ajuster une forêt de 100 arbres de profondeur maximale 5, puis mesurer son exactitude sur les observations utilisées pour l'ajustement. |
| `RetrainModel` et `SaveModel` | Planifier un nouvel apprentissage en début de mois et conserver le modèle pour une utilisation ultérieure. |

Le vecteur d'entrée commence par le rapport du prix à sa moyenne simple sur 20 jours. Viennent ensuite le RSI à 14 périodes divisé par 100, le rapport des moyennes exponentielles à 10 et 50 périodes, puis le rendement depuis la clôture précédente.

La ligne `label = 1 if features[-1] > 0 else 0` donne la classe 1 quand cette dernière valeur est positive, et la classe 0 quand le cours baisse ou reste inchangé. Pour retrouver la classe du jour, une simple comparaison à zéro suffit déjà : la forêt peut apprendre cette règle sans rien découvrir sur la clôture suivante.

## Dater les exemples

Supposons que les indicateurs aient déjà tout l'historique nécessaire. Concentrons-nous sur les dernières observations.

| Jour | Clôture | Rendement disponible à la clôture | Classe du code actuel | Classe du lendemain, connue après coup |
|---|---:|---:|---:|---:|
| Lundi | 100 | Non fourni | — | 1 |
| Mardi | 102 | +2,00 % | 1 | 0 |
| Mercredi | 99 | −2,94 % | 0 | Inconnue |

Dans la version à horizon d'un jour, les caractéristiques du mardi reçoivent la classe 0 quand la clôture du mercredi devient disponible. Le mercredi, on peut donc compléter l'exemple du mardi et produire une prévision pour jeudi. On ne peut pas encore noter cette dernière.

```python
clotures = [100, 102, 99]
for jour in range(1, len(clotures) - 1):
    rendement = clotures[jour] / clotures[jour - 1] - 1
    classe_actuelle = int(rendement > 0)
    cible_suivante = int(clotures[jour + 1] > clotures[jour])
    print(f"{rendement:.2%}", classe_actuelle, cible_suivante)
```

Le résultat `2.00% 1 0` résume le décalage. Le code de cet exercice reconstitue les cibles après coup. Dans une simulation chronologique, gardez le dernier vecteur en attente jusqu'à ce que sa cible soit observable.

## Persistance du modèle (ObjectStore)

Le modèle entraîné est sauvegardé dans l'ObjectStore de QuantConnect via `pickle`. Cela permet de :

- **Reprendre** un backtest sans ré-entraîner depuis zéro
- **Deployer** un modèle entraîné en backtest vers le live trading
- **Sauvegarder automatiquement** à la fin du backtest et à chaque ré-entraînement

## Repartir d'un modèle daté

L'exemple précédent n'utilise que Python. Pour simuler le programme complet, préparez un projet Python LEAN avec NumPy, scikit-learn et les prix quotidiens de BTCUSDT. Le programme demande la période du 1er janvier 2022 au 31 décembre 2024, 10 000 USDT et un compte au comptant.

Pendant les 60 observations de préchauffage, le programme actualise la clôture précédente. Il commence à remplir les listes d'apprentissage après le préchauffage, une fois les indicateurs prêts. En l'absence de modèle sauvegardé, il attend au moins 50 exemples avant le premier ajustement. Les listes conservent ensuite au plus 252 observations.

Le stockage `ObjectStore` utilise la clé `advanced_ml_model.pkl`. Pour un essai indépendant, choisissez une clé neuve dans une copie du projet. Si vous reprenez un modèle, vérifiez sa provenance et la date de sa dernière observation avant de le charger : un modèle entraîné à la fin d'une simulation antérieure peut avoir déjà vu les dates du nouvel essai. Ne chargez que des fichiers `pickle` de confiance.

## Concepts clés abordés

| Concept | Description |
|---------|-------------|
| **Feature engineering** | Transformation d'indicateurs techniques en features ML normalisées |
| **sklearn dans QC** | Utilisation de RandomForestClassifier dans l'environnement QuantConnect |
| **ObjectStore** | Persistance de modèles sérialisés entre exécutions |
| **Ré-entraînement programmé** | `Schedule.On` pour adapter le modèle au régime de marché |
| **Warmup** | Période d'initialisation des indicateurs avant le trading |

## Modifications suggérées

Pour aller plus loin, les étudiants peuvent :

1. **Ajouter des features** : ADX, ATR, Bollinger Bands, volume, volatilité historique
2. **Essayer d'autres modèles** : `XGBClassifier` (xgboost), `SVC` (sklearn), ou un ensemble de modèles
3. **Ajouter des positions short** : Vendre à découvert quand la prédiction est baissière (nécessite Margin account)
4. **Walk-forward optimization** : Entraîner sur les N derniers mois, tester sur le mois suivant, puis avancer la fenêtre
5. **Gestion du risque** : Stop-loss, take-profit, taille de position variable selon la confiance du modèle
6. **Décalage temporel** : Predire le label de J+1 avec les features de J (voir avertissement ci-dessous)

## Évaluer hors échantillon

Le journal d'entraînement affiche `model.score(X, y)` sur les données qui ont servi à ajuster les arbres. Même après décalage de la cible, ce score reste une mesure d'apprentissage. Le dossier ne fournit aucune performance hors échantillon.

Pour en obtenir une :

1. Réservez un mois entier, sans l'inclure dans l'apprentissage.
2. Ajustez le modèle sur les seuls exemples dont la cible est connue avant ce mois.
3. Conservez chaque prévision avant de lire la clôture suivante.
4. Faites avancer la fenêtre, puis comparez les prévisions à une règle simple, par exemple répéter le signe du dernier rendement.

Pour évaluer le portefeuille, précisez aussi le premier prix auquel une décision calculée après la clôture peut être exécutée, et incluez les frais.

## Avertissements importants

**Overfitting** : Un modèle trop complexe (trop d'arbres, profondeur illimitée) apprendra le bruit du marché plutôt que les vrais signaux. La performance en backtest sera excellente mais catastrophique en live. Toujours valider sur des données hors échantillon.

**Lookahead bias** : Dans ce template simplifié, les features et le label sont calculés à partir des mêmes données du jour J. En production, il faut s'assurer que la prédiction utilise uniquement des données disponibles AVANT la prise de decision. Décaler les labels d'un jour (prédire J+1 avec les features de J) est la correction standard. La section « Dater les exemples » montre ce décalage sur trois clôtures.

**Data snooping** : Tester de nombreuses combinaisons de features/hyperparamètres sur le même jeu de données augmente le risque de trouver des patterns aléatoires. Utiliser un jeu de validation séparé. La section « Évaluer hors échantillon » décrit un protocole qui répond à cette exigence.

## Ressources

- Le projet [Sector-Momentum](../../examples/Sector-Momentum/README.md) applique un momentum dual sur les actions du S&P 500, avec une construction de portefeuille par parité de risque : un autre exemple de décision fondée sur la tendance.
- Les prérequis sont les notebooks `QC-Py-18` (feature engineering) et `QC-Py-19` (classification), annoncés dans le [README du cours](../../README.md).
