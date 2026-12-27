# ML-Regression — Classer vingt actions par rendement prévu avec une régression Ridge

Ce projet LEAN estime chaque jour, avec une régression Ridge réentraînée le lundi, le rendement du lendemain de vingt grandes capitalisations américaines, puis achète au plus dix titres dont la prévision dépasse 0,5 %. Le [carnet de recherche](quantbook.ipynb) mesure l'effet des frais sur cette rotation quotidienne : la croissance annualisée passe de 5,5 % avant frais à 2,5 % après frais, et le carnet conclut `NO BEATS`.

**Classe d'actifs :** Actions US (20 grandes capitalisations)
**ID projet Cloud :** `35167238` d'après le [relevé Cloud](../../../../docs/qc/qc-strategies-status.md) (essai `regression-2018-2025-status25`) — backtest Cloud : Sharpe −0,125, rendement annualisé 1,47 %, recul maximal 27,0 %, 9 754 ordres, verdict `BROKEN`

## Ce que coûtent cinq points de base

La stratégie engage en moyenne 22 % de son capital. En un an, elle en échange pourtant 58 fois la valeur. Comment un portefeuille si peu investi peut-il être aussi actif ? Une action achetée le lundi puis revendue le mardi occupe peu de place dans le temps. Elle coûte deux passages sur le marché.

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture).

Le [carnet de régression](quantbook.ipynb) permet de partir de la prévision d’un rendement et d’en suivre le résultat net. Pour comprendre la facture, allez à [la rotation du portefeuille](#mesures--la-rotation-du-portefeuille). Pour transposer l’expérience, vérifiez [les dates des variables](#les-mêmes-cours-vus-depuis-deux-dates).

## Objectif — Donner une amplitude à la prévision

La [classification](../ML-Classification/README.md) pose la question du signe. Ici, prévoir une hausse de 0,2 % ou de 0,8 % conduit à deux décisions différentes. La stratégie demande un rendement supérieur à 0,5 % pour acheter. Chaque jour, elle classe les titres qui franchissent le seuil.

Le carnet suit vingt actions américaines de janvier 2020 à décembre 2025. Après alignement, chaque exemple associe à un titre et à une date onze variables et le rendement du lendemain. Sur les 29 740 observations exploitables, le programme de recherche en affecte 23 760 à l’apprentissage et 5 960 au test. Il laisse une séance entre les deux blocs pour que le dernier rendement appris soit connu avant la première prévision évaluée.

La régression Ridge ajuste les coefficients en pénalisant leur amplitude. Sur le test du 22 octobre 2024 au 30 décembre 2025, son R² atteint 0,0062, contre −0,0001 pour une prévision égale à la moyenne d’apprentissage. Elle retrouve le signe dans 52,3 % des cas. Annoncer systématiquement une hausse aurait donné 52,5 %. La régression réduit légèrement l’erreur quadratique tout en se trompant un peu plus souvent sur le signe.

## Mesures — La rotation du portefeuille

Le carnet change ensuite de protocole. Toutes les vingt séances, il réestime le modèle sur les soixante précédentes. Chaque soir, il attribue 9,5 % du portefeuille à chacun des dix meilleurs titres au maximum, sous réserve qu’ils franchissent le seuil. Quand deux titres seulement passent, l’exposition atteint 19 %.

Un achat de 9,5 % suivi d’une vente complète ajoute 19 % à la somme des variations absolues de poids. À cinq points de base par unité échangée, une rotation annuelle de 58 représente un coût simple de **58 × 0,0005 = 2,9 % du capital**. Cette approximation explique l’ordre de grandeur de l’écart observé entre les croissances composées.

| Du 7 août 2020 au 31 décembre 2025 | Croissance annualisée | Sharpe du carnet | Recul maximal |
|---|---:|---:|---:|
| Ridge avant frais | 5,5 % | 0,202 | 16,1 % |
| Ridge après frais | 2,5 % | −0,042 | 18,6 % |
| Panier équipondéré des vingt titres, sans frais | 19,2 % | 0,679 | 42,1 % |
| SPY conservé, sans frais | 15,8 % | 0,747 | 24,5 % |

Pourquoi un Sharpe négatif avec une croissance positive ? La fonction `perf_stats` retire 3 % à la croissance annualisée avant de la diviser par la volatilité annualisée. La stratégie nette reste sous cette référence et sous les deux portefeuilles témoins. Le verdict enregistré est `NO BEATS`.

<details>
<summary>Comparer les réglages sur la même période</summary>

Le [graphique de sensibilité](ml_regression_analysis.png) juxtapose régularisation, seuil et durée d’apprentissage. À gauche, les courbes des différentes pénalités restent proches. À droite, changer la longueur de la fenêtre les sépare davantage. La trajectoire rouge en tirets correspond à SPY.

| Paramètre modifié seul | Valeurs essayées dans l’ordre | Sharpe net dans le même ordre |
|---|---|---|
| Pénalité Ridge | 0,1 · 1 · 10 | −0,048 · −0,042 · −0,080 |
| Seuil prévu | 0,3 % · 0,5 % · 1 % | −0,030 · −0,042 · −0,773 |
| Fenêtre en séances | 30 · 60 · 90 | −0,362 · −0,042 · −0,220 |

Abaisser le seuil à 0,3 % rapproche le Sharpe de zéro, tandis que le recul maximal passe à 31,8 %. Le choix d’un seuil dépend donc aussi du risque accepté. Pour évaluer un choix fait sur ces courbes, il faudrait réserver une autre période.

</details>

## Description — Vingt titres classés chaque jour

Stratégie de régression Ridge prédisant les rendements du jour suivant sur un univers de 20 actions. Elle utilise onze variables techniques — RSI, ratio EMA20/EMA50, rendements décalés (1/5 j), volatilité glissante (5/20 j), rapport du volume à sa moyenne sur 20 j, momentum (5/10 j) et distance aux moyennes mobiles EMA20 et EMA50 — comme variables explicatives. Le portefeuille est rééquilibré chaque jour de marché et le modèle est réentraîné chaque lundi. La stratégie sélectionne les meilleures actions selon le rendement prédit : au plus dix (`max_positions`), parmi celles dont la prévision dépasse 0,5 %.

## Paramètres de l'algorithme LEAN

| Paramètre | Valeur |
|----------|--------|
| Modèle | Régression Ridge (`alpha=1.0`) |
| Univers | 20 grandes capitalisations, données journalières |
| Historique d'apprentissage | 60 séances (`lookback`) |
| Rééquilibrage du portefeuille | Chaque jour de marché, 30 minutes après l'ouverture |
| Réentraînement du modèle | Chaque lundi |
| Seuil d'achat | Rendement prévu supérieur à 0,5 % |
| Positions | Au plus 10, à 10 % chacune, après `Liquidate` |
| Période et capital | Du 1er janvier 2018 au 1er janvier 2025, 100 000 dollars sur marge |

## Fichiers — Du carnet au programme LEAN

Dans [main.py](main.py), `MLRegressionAlgorithm` demande soixante séances d’historique, réentraîne le modèle le lundi et rééquilibre chaque jour de marché, trente minutes après l’ouverture. Il appelle `Liquidate` avant de reconstruire les positions avec un poids cible de 10 % par titre. Le carnet facture les écarts entre deux répartitions successives. Refaire la simulation LEAN demande donc de suivre les ordres effectivement exécutés, y compris pour les titres retenus deux jours de suite.

- `main.py` — Stratégie (`MLRegressionAlgorithm`)
- `quantbook.ipynb` — QuantBook de recherche : régression appliquée à la prévision des rendements
- `ml_regression_analysis.png` — graphique de sensibilité produit par le carnet
- `README.en.md` — version anglaise de cette fiche

### Les mêmes cours vus depuis deux dates

La valeur déclarée dans `self.features` est 15. Les fonctions `PrepareFeatures` et `GetPredictionFeatures` produisent toutes deux onze valeurs. Comparez-les sur une même date en conservant la séance suivante uniquement pour calculer la cible d’apprentissage.

| Variable | Ligne d’apprentissage datée de t | Prévision arrêtée en t |
|---|---|---|
| `Returns_1` | Rendement journalier en t−1 | Rendement journalier en t |
| `Returns_5` | Rendement journalier en t−5 | Rendement journalier en t−4 |
| `Price_Momentum_5` | Prix en t rapporté à celui de t−5, moins un | Même calcul depuis t−4 |
| `Price_Momentum_10` | Prix en t rapporté à celui de t−10, moins un | Même calcul depuis t−9 |

Le dernier prix occupe la position `iloc[-1]`. Pour remonter de cinq intervalles, il faut donc atteindre `iloc[-6]`. Ce contrôle à date fixe permet de distinguer un changement de définition d’un changement de modèle.

## Exécution

Avec [LEAN et les données journalières](../../GETTING-STARTED.md), lancez depuis la racine du dépôt la commande suivante.

```bash
lean backtest "MyIA.AI.Notebooks/QuantConnect/projects/ML-Regression"
```

Le programme local couvre par défaut le début de 2018 au début de 2025. Son journal affiche le R² sur les données qui viennent de servir à l’ajustement. Pour retrouver les mesures hors échantillon ci-dessus, utilisez le protocole du carnet.

**QC Cloud :** le projet `35167238` cité plus haut (backtest Cloud : Sharpe −0,125, rendement annualisé 1,47 %, recul maximal 27,0 %, 9 754 ordres, verdict `BROKEN`) ; pour une copie personnelle, copier les fichiers dans un nouveau projet QC Cloud.

[Retrouver les projets](../README.md) · [Comparer avec une régression par arbres](../ML-XGBoost/README.md)
