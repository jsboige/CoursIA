# ML-DeepLearning — Prévoir le rendement d'ETF avec un LSTM (Keras et PyTorch)

Ce projet QuantConnect prévoit des rendements quotidiens d'ETF avec un réseau LSTM. Un carnet QuantBook en TensorFlow/Keras étudie SPY, puis QQQ, IWM et TLT ; l'algorithme LEAN entraîne en PyTorch un modèle par fonds pour SPY, QQQ et IWM et rééquilibre chaque lundi. Dans le carnet, le LSTM trouve le signe du rendement de SPY dans 51,52 % des cas sur un découpage en deux blocs et 52,42 % en fenêtres glissantes ; le relevé du backtest LEAN 2018-2025 donne un Sharpe de −0,028.

**Classe d'actifs :** actions US (SPY, QQQ, IWM — TLT s'ajoute dans le quantbook)
**Cloud project ID :** `null` dans `config.json` ; un essai Cloud existe au projet `35167247` (Sharpe −0,028, 707 ordres, voir [Trois modèles pour trois fonds](#trois-modèles-pour-trois-fonds))

## Quatre fonds, une seule prévision

Un portefeuille passe de 100 000 à 130 182,58 dollars. Le réseau a-t-il su choisir entre SPY, QQQ, IWM et TLT ? Avant de lire la courbe, arrêtez-vous à l’instruction qui prépare la prévision de chaque fonds. Dans la simulation du [carnet](quantbook.ipynb), le nom du fonds change à chaque tour de boucle. Les données soumises au réseau restent identiques.

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture).

Partez des [vingt séances de SPY](#objectif--prévoir-le-rendement-suivant), puis essayez [le changement d’ordre des fonds](#mesures--un-test-pour-distinguer-prévision-et-classement). Le [programme LEAN](#trois-modèles-pour-trois-fonds) propose une autre manière de produire des prévisions distinctes.

## Description

Prévision des rendements quotidiens par deep learning avec un **vrai LSTM** : TensorFlow/Keras dans le quantbook, PyTorch dans `main.py`. Le carnet entraîne un modèle sur les rendements historiques de SPY et mesure aussi son exactitude directionnelle ; l’algorithme Lean entraîne un modèle distinct pour chaque ETF et sélectionne les positions à partir des rendements prédits. Les deux parcours sont décrits séparément ci-dessous. L’ancien libellé « Ridge as LSTM proxy » décrivait une itération antérieure du projet.

## Parcours de recherche : `quantbook.ipynb`

Le [carnet `quantbook.ipynb`](quantbook.ipynb) développe la partie expérimentale du projet dans QuantConnect Research. Il télécharge l'historique quotidien de SPY, QQQ, IWM et TLT, construit des variables à partir des rendements, du momentum, de la volatilité, du RSI et des variations de volume, puis forme des séquences de 20 jours. Le modèle Keras est un LSTM à deux couches récurrentes (64 puis 32 unités), avec dropout et une sortie de régression du rendement de SPY.

Le carnet sépare ensuite les séquences dans l'ordre temporel pour une validation train/test, mesure l'erreur quadratique moyenne et l'exactitude directionnelle, trace les prédictions, puis propose une validation walk-forward et une simulation de portefeuille avec réentraînement périodique. Il contient aussi une architecture GRU illustrative et des pistes d'extension. Ces étapes servent à explorer et à comparer des choix de modélisation ; les chiffres affichés sont ceux du carnet lorsqu'il est exécuté dans son environnement de recherche.

`main.py` est l'algorithme destiné à Lean : il implémente la stratégie en PyTorch. Le carnet, lui, est un support de recherche TensorFlow/Keras ; ses cellules ne constituent pas l'exécution de l'algorithme Lean et leur simulation de portefeuille ne remplace pas un backtest de production.

### Prérequis et limites du carnet

Le carnet attend un environnement QuantConnect Research fournissant `QuantBook` et l'accès aux historiques, ainsi que Python avec TensorFlow/Keras, scikit-learn, pandas, NumPy et matplotlib. Le chemin indiqué ci-dessous concerne Lean CLI ; `config.json` ne porte pas d'identifiant Cloud, mais un essai Cloud existe au projet `35167247` (Sharpe −0,028, 707 ordres, voir [Trois modèles pour trois fonds](#trois-modèles-pour-trois-fonds)).

La validation présentée reste pédagogique : le découpage principal ajuste le `StandardScaler` avant le split train/test, ce qui fait entrer des statistiques de la période de test dans la normalisation. Dans la simulation, le même modèle entraîné sur SPY est appliqué aux quatre fonds : les quatre scores sont à égalité et le tri conserve l'ordre de la liste de départ ; aucun fonds n'est donc classé (voir [Mesures — Un test pour distinguer prévision et classement](#mesures--un-test-pour-distinguer-prévision-et-classement)). Elle ne modélise pas les coûts de transaction. Les résultats ne démontrent donc pas une performance exploitable en trading. Le carnet documente une fenêtre d'historique ancrée à `qb.Time` (initialisé à `StartDate`) ; ses contrôles d'intégrité signalent des historiques incomplets ou une fin de série plate, mais ne certifient ni la fraîcheur des données ni la validité hors échantillon.

## Objectif — Prévoir le rendement suivant

Un réseau récurrent LSTM lit les observations une à une. À chaque séance, il met à jour une mémoire qui peut retenir une partie du mouvement amorcé plusieurs jours auparavant. À la fin de la séquence, on lui demande un rendement. Pour vérifier le sens de la prévision, il suffit ensuite de comparer son signe à celui du rendement réalisé.

La première expérience du carnet porte sur SPY. QuantBook affiche une période configurée de 2020 à 2024, mais la requête historique remonte depuis le début de cette période. La sortie couvre le **28 septembre 2012 au 31 décembre 2019**. Les 1 825 séances donnent 1 805 séquences de vingt jours. Chacune comporte huit variables par jour, dont les rendements, la volatilité, le RSI et la variation du volume. La cible est le rendement de la séance qui suit.

Le réseau Keras fait passer la séquence par deux couches LSTM, de 64 puis 32 unités. Le premier essai utilise 1 444 séquences pour apprendre et 361 pour tester. Les prévisions ont un écart-type de 0,0012, contre 0,0092 pour les rendements observés. Même lorsqu’il trouve le bon signe, le réseau peut donc sous-estimer l’amplitude du mouvement.

| Expérience sur SPY | Erreur quadratique moyenne en test | Direction correcte |
|---|---:|---:|
| Découpage chronologique en deux blocs | 0,000086 | 51,52 % |
| Fenêtres glissantes | 0,000727 | 52,42 % |

Le premier essai ajuste la normalisation avant de séparer les blocs. Les moyennes et dispersions des variables contiennent donc déjà de l’information sur la période de test. La validation glissante réestime ces quantités à partir des 252 séances d’apprentissage, puis construit les séquences du bloc suivant de 63 séances. Les deux colonnes du tableau évoluent en sens contraire. Gagner en exactitude sur le signe peut aller de pair avec une erreur plus grande sur la valeur.

## Mesures — Un test pour distinguer prévision et classement

Dans `backtest_lstm_strategy`, l’entrée s’élargit aux 32 variables des quatre fonds. Le réseau apprend toujours à prévoir le rendement de SPY. À chaque arbitrage, la boucle transmet quatre fois au même modèle le même tableau de vingt séances et trente-deux variables. Les quatre scores sont donc à égalité. Le tri conserve l’ordre de la liste de départ.

Si la prévision est positive, SPY et QQQ prennent chacun la moitié du portefeuille. Sinon, le portefeuille reste en liquidités. Le gain total de **30,18 %** décrit cette alternance sans frais. Pour en vérifier le mécanisme, inversez seulement l’ordre de parcours des fonds, à modèle et colonnes inchangés. Quand le signal est positif, TLT et IWM arrivent alors en tête.

<details>
<summary>Repérer les deux calendriers de la simulation</summary>

L’arbitrage a lieu toutes les cinq séances. L’ajustement intervient au premier arbitrage puis lorsque le compteur d’arbitrages est multiple de 25. Entre deux ajustements, la fenêtre présentée au modèle avance alors que ses poids restent fixes. La valeur finale comprend les titres encore détenus, évalués au dernier cours disponible.

</details>

## Trois modèles pour trois fonds

Dans [main.py](main.py), SPY, QQQ et IWM ont chacun leur réseau PyTorch. Une seule couche LSTM de 32 unités traite vingt rendements standardisés. Avec 252 clôtures et le premier rendement remplacé par zéro, `PrepareSequences` produit 232 exemples. Chaque mois, le programme entraîne les modèles sur processeur pendant vingt époques.

Le lundi, trente minutes après l’ouverture, chaque prévision supérieure à 0,1 % donne au fonds un poids de `0,95 / 3`. Un seul candidat mobilise donc environ 31,7 % du capital. Vérifiez aussi le nombre de modèles disponibles. Sans modèle pour un titre, `Predict` renvoie zéro. Une exception pendant la prévision peut écarter un candidat et, si aucune prévision n’aboutit, l’arbitrage s’arrête avant liquidation.

Le [relevé de simulations](../../../../docs/qc/qc-strategies-status.md) rapporte pour le projet `35167247` et l’essai `deeplearning-2018-2025-status25` un Sharpe de −0,028, un rendement annualisé de 3,22 %, un recul maximal de 16,1 % et 707 ordres. La [configuration locale](config.json) laisse l’identifiant Cloud vide.

## Paramètres de l’algorithme Lean

| Paramètre | Valeur |
|--------|-------|
| Modèle | LSTM (TensorFlow/Keras dans le quantbook, PyTorch dans `main.py`) |
| Univers Lean | SPY, QQQ, IWM |
| Rééquilibrage | Chaque lundi |
| Seuil d'entrée | prévision de rendement supérieure à 0,1 %, poids `0,95 / 3` par fonds retenu |
| Réentraînement | début de chaque mois, 20 époques sur processeur |
| Période et capital | 2018-01-01 → 2025-01-01, 100 000 dollars |

## Fichiers

- [`quantbook.ipynb`](quantbook.ipynb) — exploration et validation du modèle LSTM dans QuantConnect Research
- [`main.py`](main.py) — stratégie Lean (`MLDeepLearningAlgorithm`)
- [`config.json`](config.json) — configuration du projet (identifiant Cloud vide)
- [`ARCHIVE.md`](ARCHIVE.md) — ancienne régression Ridge

Ouvrez [quantbook.ipynb](quantbook.ipynb) pour comparer les prévisions aux observations. L’architecture GRU de fin de carnet est un exemple imprimé. [L’archive](ARCHIVE.md) décrit une ancienne régression Ridge. Le réseau actuel de [main.py](main.py) se lit dans `SimpleLSTM` et `TrainLSTM`.

## Exécution

**Lean CLI :** `lean backtest "MyIA.AI.Notebooks/QuantConnect/projects/ML-DeepLearning"`
**QC Cloud :** `config.json` ne porte pas d'identifiant Cloud ; un essai existe au projet `35167247` (Sharpe −0,028, 707 ordres, voir [Trois modèles pour trois fonds](#trois-modèles-pour-trois-fonds)). Pour lancer l'algorithme dans un nouveau projet QC Cloud, copier les fichiers.

Avec [LEAN et les données journalières](../../GETTING-STARTED.md), lancez depuis la racine du dépôt la commande suivante.

```bash
lean backtest "MyIA.AI.Notebooks/QuantConnect/projects/ML-DeepLearning"
```

La simulation nécessite PyTorch et va du 1er janvier 2018 au 1er janvier 2025. Pour la recherche, utilisez QuantBook avec TensorFlow, Keras, scikit-learn, pandas, NumPy et Matplotlib. Vérifiez les quatre historiques et leurs dates avant de calculer les séquences.

[Retrouver les projets](../README.md) · [Comparer avec un LSTM qui prévoit un prix](../DL-LSTM/README.md)
