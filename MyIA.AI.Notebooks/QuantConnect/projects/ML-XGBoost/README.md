# ML-XGBoost — Du rendement prévu au poids d’une action

Une action devrait gagner 0,2 % en dix séances, une autre 3 %. Toutes deux figurent parmi les neuf premières du classement. Quels poids leur attribuer ? Le programme vise 10 % du portefeuille pour chacune. La différence entre les prévisions a servi à les ordonner. Une fois la sélection arrêtée, elle disparaît de la répartition du capital.

À quel moment cette différence aurait-elle pu changer le portefeuille ? Suivre la valeur prédite, de l’apprentissage jusqu’à l’ordre, permet de le voir. Il faut d’abord identifier le modèle qui la produit. Le nom du dossier convient au carnet QuantBook, tandis que le programme LEAN utilise une autre implémentation du gradient boosting.

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture).

Pour découvrir les arbres ajustés successivement, commencez par [la construction du score](#objectif--corriger-les-erreurs-des-arbres-précédents). Pour reproduire une expérience, [choisissez le fichier selon la cible](#fichiers--trois-expériences-à-distinguer). Pour évaluer le portefeuille, examinez [le changement de période](#mesures--quand-le-classement-se-renverse) et [l’historique des cours](#deux-simulations-aux-mêmes-dates).

## Objectif — Corriger les erreurs des arbres précédents

Une [forêt aléatoire](../ML-RandomForest/README.md) agrège les estimations de nombreux arbres. Ici, chaque nouvel arbre apprend à corriger ce que les précédents ont laissé inexpliqué. Pour une perte quadratique, on peut lire cette correction comme une prévision du résidu. Le taux d’apprentissage règle la fraction ajoutée à chaque étape.

Dans [main.py](main.py), un seul `GradientBoostingRegressor` de scikit-learn apprend sur quinze grandes capitalisations américaines. Sa cible est le rendement à dix séances. Le premier lundi programmé, il ajuste ses arbres. Le lundi suivant, il classe les titres et envoie les ordres. Les deux opérations alternent ensuite.

Le seuil de `0.001` représente un rendement prévu de **0,1 %**. Un titre qui l’atteint exactement reste à l’écart. Au-dessus, le rang décide de l’admission dans la limite de neuf titres. Pour un seul titre retenu, le portefeuille vise 10 % d’exposition. Pour neuf, il en vise 90 %. Dans [ML-SVM](../ML-SVM/README.md), le seul fonds retenu recevrait à lui seul ces 90 %.

<details>
<summary>Suivre les données d’apprentissage et vérifier le calcul des poids</summary>

Les quinze symboles sont AAPL, MSFT, GOOGL, AMZN, NVDA, META, TSLA, JPM, V, WMT, DIS, NFLX, PYPL, ADBE et CRM. Leur choix rétrospectif favorise des titres dont la trajectoire est déjà connue.

Le programme demande jusqu’à 180 séances pour en retenir 90 par titre. Les 23 variables décrivent les rendements, le volume, la tendance, la position du cours dans sa plage récente et la volatilité. Les indicateurs indisponibles ou infinis sont remplacés par zéro. En revanche, le rendement futur des dix dernières séances reste manquant jusqu’à `dropna()`. Ces observations quittent l’apprentissage.

Le régresseur utilise cent arbres de profondeur maximale cinq, dix observations au moins par feuille, un pas de 0,03 et une fraction de 0,8 des observations à chaque étape. La graine 42 fixe un seul tirage. Au moment du classement, le programme redemande soixante séances par titre pour construire la dernière observation.

La [fiche de la simulation historique](c799-cloud-id-29434753.json) indique à la fois 90 % à répartir, neuf places et 11,11 % par place. Le calcul du programme tranche cette ambiguïté. `position_size = 0.90 / self.max_positions` donne bien 10 % par titre, quel que soit le nombre effectivement retenu.

</details>

## Fichiers — Trois expériences à distinguer

| Support | Modèle et horizon | Question |
|---|---|---|
| [QuantBook](quantbook.ipynb) | `XGBRegressor` de la bibliothèque `xgboost`, une séance | Le modèle prévoit-il les rendements de dates qu’il n’a pas vues ? |
| [Recherche sur cours ajustés](research.ipynb) | `GradientBoostingRegressor`, dix séances | La trajectoire résiste-t-elle à un changement de réglage ? |
| [Stratégie LEAN](main.py) | `GradientBoostingRegressor`, dix séances | Que rapporte le classement une fois traduit en ordres ? |

### Prévoir le rendement du lendemain

QuantBook initialise une période de 2020 à 2024. Les dates effectivement utilisées pour les exemples vont du 28 septembre 2012 au 30 décembre 2019. Quatorze titres sont disponibles. Chaque observation associe un titre et une date à 24 variables. La séparation chronologique réserve quatorze observations à la frontière entre apprentissage et test pour éviter qu’un rendement traverse la coupure.

Le R² passe de 0,200 en apprentissage à **−0,014** sur les 5 110 observations de test. Sur les 20 398 prédictions de la validation glissante, il atteint **−0,107**. Un R² négatif signifie ici que les erreurs quadratiques dépassent celles que donnerait la moyenne des réponses de la période évaluée. Cette moyenne, connue après coup, sert de repère statistique.

Le carnet simule aussi une sélection de cinq titres au maximum au-dessus de 0,2 %. Il affiche +193,04 % contre +871,00 % pour la détention équipondérée. Avant d’interpréter l’écart, inspectez `bfill()`. Pour un titre dont les premières données manquent, cette opération peut reporter vers le passé un cours observé plus tard. Refaire la comparaison en attendant le premier cours disponible de chaque titre permettrait d’évaluer cet effet.

### Modifier un réglage à la fois

Le carnet de recherche utilise `yfinance` du 2 janvier 2018 au 31 décembre 2025, soit 2 011 séances. Son message d’initialisation annonce 24 variables, mais le tableau construit par sa fonction en contient 23. On retrouve ces mêmes noms dans le programme LEAN.

Les valeurs suivantes viennent des sorties du carnet. Les liens ouvrent les graphiques historiques décrits dans le [manifeste](assets/readme/MANIFEST.md). Les deux séries de résultats diffèrent. Par exemple, pour un pas de 0,03, la figure affiche un Sharpe de 0,564 et le carnet 0,509.

| Expérience | Valeurs essayées dans l’ordre | Sharpe du carnet dans cet ordre |
|---|---|---|
| [Taux d’apprentissage](assets/readme/xgb-h1-learningrate.png) | 0,01 · 0,03 · 0,10 | 0,596 · 0,509 · 0,462 |
| [Nombre d’arbres](assets/readme/xgb-h2-nestimators.png) | 50 · 100 · 200 | 0,529 · 0,509 · 0,531 |
| [Seuil de rendement](assets/readme/xgb-h3-threshold.png) | 0 % · 0,1 % · 1 % | 0,502 · 0,509 · 0,485 |
| [Nombre maximal de positions](assets/readme/xgb-h4-maxpositions.png) | 3 · 7 · 12 | 0,427 · 0,524 · 0,569 |
| [Fraction des observations](assets/readme/xgb-h5-subsample.png) | 0,6 · 0,8 · 1 | 0,592 · 0,509 · 0,661 |

Dans ces essais, le Sharpe de SPY atteint 0,778. La quatrième expérience ne teste même pas la limite de neuf titres de la stratégie LEAN. Sur la [figure des importances](assets/readme/xgb-synthese.png), la volatilité à vingt séances arrive en tête. Dans la sortie du carnet, son importance moyenne atteint 0,1265. Pour savoir si elle améliore les prévisions, comparez deux ajustements qui ne diffèrent que par la présence de cette variable, sur une période tenue à part.

## Mesures — Quand le classement se renverse

Le contrôle sur le [projet Cloud 29434753](config.json) donne, de 2015 à 2024, un Sharpe QC de 0,752, une croissance annualisée de 18,70 % et un recul maximal de 40,6 %. Pour juger de la sélection, comparons la stratégie à SPY, à une allocation de 60 % en SPY et 40 % en BND et à un panier `ew15` qui détient à parts égales les quinze titres proposés au modèle.

La trace quotidienne `shadow` permet d’aligner les quatre portefeuilles sur les mêmes ouvertures et de recalculer les Sharpe à taux sans risque nul. Dans le tableau suivant, chaque référence donne son Sharpe, puis entre parenthèses l’écart de la stratégie à la référence et les valeurs p avant et après correction.

| Fenêtre | Séances | Stratégie | SPY détenu (écart, p brute, p corrigée) | 60/40 (écart, p brute, p corrigée) | Verdict |
|---|---|---|---|---|---|
| 2015-01-02 → 2024-12-31 | 2516 | 1,010 | 0,786 (+0,224 · 0,249 · 0,995) | 0,802 (+0,208 · 0,317 · 0,995) | `INCONCLUSIVE` |
| 2025-01-02 → 2026-07-23 | 389 | −0,239 | 1,047 (−1,286 · 0,036 · 0,170) | 1,157 (−1,396 · 0,034 · 0,170) | `NO BEATS` |

Sur la décennie, le modèle devance les deux références en Sharpe, sans avantage statistiquement établi. Sur la période suivante, son rendement annualisé tombe à −4,8 %, contre +18,4 % pour SPY et +12,7 % pour le 60/40. Le protocole conclut `NO BEATS` dès que le Sharpe de la stratégie passe sous celui de SPY. Ce verdict décrit le sens de l’écart. Les valeurs p corrigées de 0,170 invitent à rester prudent quant à son ampleur sur d’autres périodes.

### Ce que rapporte le choix préalable des titres

Que se serait-il passé en conservant simplement les quinze actions ? Leur panier partage le biais de sélection initial. Il enlève le classement du régresseur et modifie aussi les poids, le calendrier des achats et les liquidités.

| Fenêtre | Stratégie | `ew15` | Corrélation journalière | Écart | p brute | p corrigée (3 tests) |
|---|---|---|---|---|---|---|
| 2015-01-02 → 2024-12-31 | 1,010 | 1,181 | 0,869 | −0,171 | 0,280 | 0,464 |
| 2025-01-02 → 2026-07-23 | −0,239 | 0,224 | 0,859 | −0,463 | 0,335 | 1,0 |

Le panier devance la stratégie sur les deux fenêtres. La première fois, le rendement annualisé de la trace atteint 28,2 % contre 18,8 %. Sur la période suivante, le panier gagne encore 2,5 % par an alors que la stratégie perd 4,8 %. Aucun écart de Sharpe contre ce panier ne franchit le seuil de 5 % après correction.

<details>
<summary>Reconstituer les comparaisons et distinguer rendement moyen et Sharpe</summary>

Le [programme statistique](../Paradox46Benchmarks/significance.py) apparie les rendements et mesure l’écart de Sharpe, sa stabilité par rééchantillonnage stationnaire et la différence des moyennes journalières. La correction de Holm porte sur les six tests face à SPY et au 60/40. Le diagnostic contre `ew15` regroupe séparément trois tests. Le verdict `BEATS` exigerait un avantage de Sharpe positif avec une valeur p corrigée inférieure à 0,05 contre chacune des deux références principales.

De 2015 à 2024, l’avantage moyen sur le 60/40 atteint 0,041 % par séance. La valeur p passe de 0,0049 à 0,030, contre 0,150 puis 0,752 face à SPY. À l’inverse, le panier des quinze titres gagne en moyenne 0,034 % de plus par séance que la stratégie. La valeur p de cette dernière différence passe de 0,019 à 0,058.

Sur la fenêtre suivante, les intervalles de rééchantillonnage à 95 % des écarts de Sharpe face aux références principales excluent zéro. Après correction pour les six tests, même la plus petite valeur p, 0,123 pour la différence de moyennes face à SPY, reste supérieure à 0,05.

</details>

<details>
<summary>Lire les risques sur les traces et les résultats des simulations complètes</summary>

Les premières séances en liquidités précèdent les premiers ordres du 12 janvier 2015. Sur la seconde fenêtre, les simulations démarrent le 1er novembre 2024. La comparaison retient les traces à partir du 2 janvier 2025 et s’arrête au dernier point disponible, le 23 juillet 2026, malgré une demande allant jusqu’au 21 octobre.

| Mode | Fenêtre | Volatilité | Rendement annualisé | Recul maximal |
|---|---|---|---|---|
| stratégie | 2015-2024 | 18,9 % | 18,8 % | 40,6 % |
| SPY détenu | 2015-2024 | 17,6 % | 13,0 % | 33,7 % |
| 60/40 | 2015-2024 | 10,9 % | 8,5 % | 21,7 % |
| `ew15` | 2015-2024 | 23,4 % | 28,2 % | 43,5 % |
| stratégie | 2025-01 → 2026-07-23 | 15,5 % | −4,8 % | 20,1 % |
| SPY détenu | 2025-01 → 2026-07-23 | 17,6 % | 18,4 % | 18,7 % |
| 60/40 | 2025-01 → 2026-07-23 | 10,8 % | 12,7 % | 11,2 % |
| `ew15` | 2025-01 → 2026-07-23 | 21,0 % | 2,5 % | 24,1 % |

La trace reste inchangée sur 90 des 2 515 rendements de la décennie (3,6 %) et sur 27 des 388 suivants (7,0 %). Une variation sur 96,4 % des premières séances suggère une présence fréquente sur le marché. Pour savoir si neuf titres étaient effectivement détenus, il faudrait examiner les positions.

Les rapports QC couvrent chaque simulation complète. La seconde comprend donc aussi novembre et décembre 2024. Le Sharpe QC retranche un taux sans risque. Sur la décennie, cette déduction pèse davantage sur le 60/40, moins volatil, et intervertit sa place avec celle de SPY.

| Mode | Simulation | Sharpe QC | Croissance annualisée | Recul maximal | Ordres |
|---|---|---|---|---|---|
| stratégie | 2015-2024 | 0,752 | 18,70 % | 40,6 % | 2009 |
| SPY détenu | 2015-2024 | 0,533 | 12,97 % | 33,7 % | 1 |
| 60/40 | 2015-2024 | 0,442 | 8,41 % | 21,7 % | 201 |
| `ew15` | 2015-2024 | 0,962 | 28,01 % | 43,5 % | 1060 |
| stratégie | 2024-11 → 2026-07-23 | −0,341 | −1,33 % | 20,1 % | 342 |
| SPY détenu | 2024-11 → 2026-07-23 | 0,606 | 17,41 % | 18,7 % | 1 |
| 60/40 | 2024-11 → 2026-07-23 | 0,479 | 11,79 % | 11,2 % | 31 |
| `ew15` | 2024-11 → 2026-07-23 | 0,132 | 7,18 % | 24,5 % | 206 |

L’ajout de la trace a conservé les 2 009 ordres du contrôle, comparés par date, symbole et quantité, ainsi que les 27 statistiques QC. Tous ces ordres ont été exécutés.

</details>

### Deux simulations aux mêmes dates

Le [relevé de juillet 2026](c799-cloud-id-29434753.json) et le contrôle d’octobre portent sur les mêmes 2 516 séances de 2015 à 2024. Leurs chiffres diffèrent pourtant. Pour chercher l’origine de l’écart, remontez des statistiques aux quantités achetées, puis aux cours auxquels ces achats ont été exécutés.

| Relevé | Sharpe QC | Croissance annualisée | Recul maximal | Sharpe probabiliste | Ordres |
|---|---:|---:|---:|---:|---:|
| Juillet, reproduit en août | 0,787 | 19,49 % | 35,90 % | 15,40 % | 1 994 |
| Contrôle d’octobre | 0,752 | 18,70 % | 40,6 % | 12,89 % | 2 009 |

<details>
<summary>Remonter jusqu’aux cours ajustés</summary>

La simulation `9cc2bcb4809c514efb84e3cdaf89d610` du 22 juillet est reproduite le 6 août par `3649d90f`, avec les mêmes quantités et les mêmes prix. La fiche de juillet indique un rendement net de 494,3 % et un gain de 497 083,44 dollars pour 100 000 dollars initiaux. Ces deux champs ne coïncident pas par conversion directe.

Le 21 octobre, la simulation `82416fb2` avec la version antérieure de la requête d’historique redonne les ordres du contrôle. Le 25 octobre, `c19f5417` les retrouve aussi. Demander davantage d’historique avant de garder les 90 dernières séances ne suffit donc pas à expliquer le changement.

Entre août et octobre, les prix exécutés le même jour pour un même titre diffèrent d’un facteur presque constant pour dix titres sur quinze. Les facteurs relevés vont de 1,00064 pour GOOGL à 1,00499 pour JPM, sur 91 à 154 exécutions par titre. ADBE, AMZN, DIS, NFLX et TSLA gardent les mêmes prix. Ce motif indique une révision des historiques ajustés. Les dates de détachement nécessaires pour attribuer chaque changement à un dividende précis ne sont pas fournies.

Dès le 12 janvier 2015, les huit titres choisis coïncident mais deux quantités diffèrent d’une action. Les sélections divergent le 18 mai. Seuls 195 ordres sont communs aux deux simulations sur l’ensemble de la période. Outre les quantités, quatre variables dépendent directement du niveau de prix, `atr`, `macd`, `macd_signal` et `macd_hist`.

La [notice anglaise](README.en.md) conserve un autre repère, un Sharpe de 0,566, une croissance annualisée d’environ 14,8 % et un recul de 38,6 %. La fiche rattache cet essai à une période prolongée en 2026, sous la référence `7aefec67e21b48d5d39cbd604ff6d1eb`.

</details>

## Exécution

Avec [LEAN et les données journalières](../../GETTING-STARTED.md), lancez depuis la racine du dépôt la commande suivante.

```bash
lean backtest "MyIA.AI.Notebooks/QuantConnect/projects/ML-XGBoost"
```

Par défaut, `mode=strategy` couvre du 1er janvier 2015 au 31 décembre 2024. Pour changer la période, renseignez `start_date` et `end_date` au format `AAAAMMJJ`. Relancez chaque référence avec `mode` réglé sur `spy`, `6040` ou `ew15`. Seules les références prévoient un préchauffage de soixante séances. Elles se rééquilibrent le premier jour de cotation du mois, une minute après l’ouverture. Pour relire `shadow`, réunissez les séries `e0` à `e4` dans l’ordre des dates.

## Références

*Greedy Function Approximation: A Gradient Boosting Machine* (2001) présente le principe du modèle de la stratégie. *XGBoost: A Scalable Tree Boosting System* (2016) décrit la bibliothèque du carnet QuantBook. La section 06 de *Hands-On AI Trading* replace ces deux approches dans la construction d’un portefeuille.

[Retrouver les projets](../README.md) · [Comparer avec la régression Ridge](../ML-Regression/README.md)
