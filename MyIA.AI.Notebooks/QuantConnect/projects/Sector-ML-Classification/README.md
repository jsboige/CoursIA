# Sector-ML-Classification — Quand peut-on connaître la réponse ?

Le 30 décembre 2022, toutes les clôtures de l’année sont connues. Peut-on entraîner le modèle sur chacune d’elles pour choisir les secteurs de janvier ? Pour savoir si un achat fin décembre aura gagné plus de 2 % en vingt séances, il faut déjà avoir vu une partie de janvier. En retirant les exemples qui empruntent ainsi au futur, le [carnet](research.ipynb) modifie la sélection de huit mois sur trente-six.

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture).

Suivez [la frontière entre apprentissage et test](#objectif--dater-la-réponse-autant-que-la-question), puis [le calendrier des ordres](#du-classement-aux-ordres). Les [mesures](#mesures--deux-contrôles-sur-deux-calendriers) permettent de distinguer l’effet de cette frontière de celui d’une correction du RSI.

## Objectif — Dater la réponse autant que la question

Pour chaque fonds sectoriel, une forêt aléatoire apprend à distinguer trois issues à partir des prix passés. Dans le carnet, le rendement à vingt séances détermine la classe. Au-dessus de 2 %, elle vaut `BUY`, sous −1 %, `AVOID`, entre les deux, `HOLD`. La date de la réponse est donc celle du dernier cours nécessaire au calcul de ce rendement.

Sur les onze fonds étudiés dans le carnet, la dernière observation admissible pour apprendre avant 2023 remonte au **1er décembre 2022**. La restriction retire 220 exemples et en laisse 20 331 pour ajuster la normalisation et la forêt. Le modèle utilise sept variables. À chaque fin de mois, on classe les secteurs prédits `BUY` par probabilité d’achat décroissante, puis on complète si nécessaire avec les `HOLD`, dans la limite de trois fonds. Un mois sans candidat compte dans la simulation avec un rendement nul.

## Du classement aux ordres

[Le programme LEAN](main.py) raccourcit l’horizon à dix séances et déplace les bornes à −0,8 % et +1,2 %. Dans le code, les trois classes portent les numéros 2 pour `BUY`, 0 pour `AVOID` et 1 pour `HOLD`. Il classe les candidats sur la seule probabilité de `BUY`. En régime ordinaire, au plus quatre des huit fonds sectoriels SPDR se partagent le capital à parts égales. Seules les lignes qui sortent de la sélection sont liquidées. Quand SPY passe sous sa moyenne à 200 séances, seuls XLU, XLP et XLV restent en lice. Le programme retient au plus deux fonds. Si le meilleur score reste sous 0,35 en régime baissier, le portefeuille revient en liquidités. Si aucun score n’est calculable, le programme conserve les positions en cours, quel que soit le régime. SPY sert de repère et de filtre : le programme le déclare comme référence avec `set_benchmark` et ne le détient jamais.

<details>
<summary>Retrouver les fonds, les variables et l’ordre des opérations</summary>

| Symbole | Secteur | Défensif |
|--------|---------|----------|
| XLK | Technologie | |
| XLF | Finances | |
| XLV | Santé | oui |
| XLE | Énergie | |
| XLY | Consommation discrétionnaire | |
| XLP | Consommation de base | oui |
| XLI | Industrie | |
| XLU | Services publics | oui |

Après 220 séances de mise en route, le programme rééquilibre trente minutes après l’ouverture, le premier jour de bourse du mois et quatorze séances plus tard (`month_start("SPY")` pour la première date, `month_start("SPY", 14)` pour la seconde). Il programme l’apprentissage mensuel soixante minutes après la première ouverture. Le premier arbitrage peut donc encore utiliser le modèle précédent. Si aucun modèle n’est disponible, `rebalance` tente d’en ajuster un sur place.

L’historique s’arrête quinze jours avant le calcul. `timedelta` remonte de 1 008 jours **civils**, soit environ 2,8 ans. Cette durée vient de la constante `TRAIN_LOOKBACK_DAYS = 252 * 4` : le commentaire du code annonce une fenêtre de quatre ans, mais la valeur est passée à `timedelta` en jours civils. Le programme prélève un exemple toutes les cinq séances. Après standardisation, par un `StandardScaler`, il ajuste cent arbres de profondeur maximale cinq, avec un minimum de dix exemples par feuille et la graine 42. La classe `RandomForestClassifier` de la bibliothèque `scikit-learn` reçoit ces réglages sous la forme `RandomForestClassifier(n_estimators=100, max_depth=5, min_samples_leaf=10, random_state=42)`. La graine est fixée : deux exécutions du même code sur les mêmes données donnent les mêmes ordres.

Les onze entrées combinent les rendements à 5, 10, 20 et 50 séances, la volatilité sur 20 séances, le RSI à 14 séances recentré et divisé par 50, le rapport des moyennes à 20 et 50 séances, la position dans l’intervalle des 20 dernières séances, le prix rapporté au sommet sur 52 semaines et deux rendements relatifs à SPY sur 5 et 10 séances.

</details>

## Mesures — Deux contrôles sur deux calendriers

**Frontière temporelle du carnet.** De janvier 2023 à décembre 2025, la rotation bat SPY quatorze mois sur trente-six. La baisse est mesurée entre fins de mois. Un creux suivi d’une reprise avant la clôture mensuelle lui échappe.

| Portefeuille | Rendement annualisé | Sharpe | Recul maximal en fin de mois |
|---|---:|---:|---:|
| Rotation avec les étiquettes qui débordent sur 2023 | 14,8 % | 1,042 | 11,9 % |
| Rotation après retrait de ces étiquettes | 13,1 % | 0,898 | 12,9 % |
| Panier des onze secteurs | 13,3 % | 1,134 | 9,2 % |
| SPY | 22,9 % | 1,795 | 8,3 % |

Sur les 8 052 exemples de test, la forêt trouve la bonne classe dans 39,39 % des cas. Répondre toujours `BUY`, classe majoritaire de l’apprentissage, donne 41,49 %. Le carnet explore cinq graines sur cette même période. Pour juger la stabilité dans le temps, il faudrait changer aussi les mois observés.

**Calcul du RSI dans LEAN.** La simulation Cloud du 4 novembre 2026 compare deux versions sur la période 2015–2024 avec 100 000 de capital initial sur marge, les paramètres par défaut et le modèle de courtage du code (`set_brokerage_model`, chez Interactive Brokers). La fenêtre codée va du 1er janvier 2015 au 31 décembre 2024. Les deux versions ne diffèrent que par le calcul du RSI d’entraînement. Le RSI historique, autrefois constant, utilise désormais la moyenne simple des hausses et des baisses. C’est l’objet du correctif de la [pull request #23329](https://github.com/jsboige/CoursIA/pull/23329). L’indicateur de prédiction conserve le lissage de Wilder.

| Variante | Simulation | Sharpe (QC) | CAGR | Pire baisse | Ordres |
|------|----------|-------------|------|-------------|--------|
| Code actuel, RSI d'entraînement corrigé | `7ae7eab21fb1455fa56f4f051d714ed0` | 0,382 | 9,57 % | 35,3 % | 1033 |
| Ancien RSI constant | `c9ba4426833348253d1b31b2285b99a3` | 0,46 | 11,20 % | 35,3 % | 1024 |
| SPY détenu seul | `6c2bce7882ff4af927e3bd67fc84847b` | 0,535 | 12,99 % | 33,5 % | 1 |

Le Sharpe après déduction du taux sans risque baisse avec la correction. Sur cette fenêtre, aucune des deux versions ne fait mieux que SPY détenu seul, et le correctif n’améliore pas la mesure : rendre au modèle une variable informative ne suffit donc pas ici. Une fenêtre et une graine ne suffisent pas à déterminer si la variable est utile en général : l’écart entre les deux versions, qui porte sur une seule variable sur onze, n’est pas une preuve que cette variable nuit. Les versions v2b à v5 commentées dans le code portent sur d’autres périodes, jusqu’en 2026. Ce journal d’itération a été mesuré avant le correctif du RSI, sur des fenêtres qui ne sont plus celle du code, et le code actuel ne le reproduit pas. Ces chiffres décrivent une stratégie de recherche ; ils ne valent pas recommandation.

## Fichiers

Cette rotation reprend le thème du chapitre sur la classification de *Hands-On AI Trading*. Comparez `get_features_historical` et `get_features_live` dans [main.py](main.py), puis consultez [la configuration](config.json) et les [tests du RSI](test_historical_rsi.py). Dans [research.ipynb](research.ipynb), reprenez la comparaison des deux échantillons et repérez le premier remplacement de secteur en janvier 2023.

## Exécution

Avec [LEAN et les données journalières](../../GETTING-STARTED.md), lancez depuis la racine du dépôt la commande suivante.

```bash
lean backtest "MyIA.AI.Notebooks/QuantConnect/projects/Sector-ML-Classification"
```

Dans le dossier du projet, `python -m unittest test_historical_rsi` vérifie sans moteur de marché le calcul de l’indicateur et l’insensibilité des variables aux cours futurs. Pour retrouver les tableaux mensuels, ouvrez le carnet dans QuantBook.

[Retrouver les projets](../README.md) · [Étudier la classification supervisée](../../Python/QC-Py-19-ML-Supervised-Classification-Python.ipynb) · [Comparer deux régimes de marché](../ML-Reversion-Trending/README.md)
