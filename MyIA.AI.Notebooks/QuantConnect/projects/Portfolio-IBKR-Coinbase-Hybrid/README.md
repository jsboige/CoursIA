# Portefeuille hybride IBKR et Coinbase — Où se cache le risque commun ?

[↑ Projets](../README.md) · [QuantConnect](../../README.md) · [Répéter un rééquilibrage](paper_harness/README.md)

Le [carnet du portefeuille](quantbook.ipynb) annonce qu’il a chargé six cryptoactifs. Deux cellules plus loin, il n’en reste qu’un dans la table des cours. Que mesure alors la corrélation entre une stratégie de tendance, un panier de devises et une règle qui ajuste l’exposition à la volatilité ?

Toutes trois travaillent sur le bitcoin. Elles peuvent encore produire des rendements différents, selon les jours où elles investissent et les montants qu’elles engagent. Mais que se passerait-il si elles achetaient en même temps ? Avant de compter les stratégies, il vaut la peine d’additionner ce qu’elles demandent de détenir.

Le projet associe un portefeuille de fonds cotés à des positions au comptant en cryptoactifs. Vous allez le reconstruire à trois moments différents. Dans les carnets, on mesure comment les rendements évoluent ensemble. Dans le simulateur, on transforme des signaux en positions et on en paie les frais. Dans le programme local, on examine si une suite d’ordres serait réalisable avec la trésorerie disponible.

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture).

- **Pour une première lecture**, ouvrez [les deux carnets](#fichiers--deux-recherches-sur-des-univers-différents) et cherchez les dates et les colonnes réellement utilisées. Les sorties enregistrées suffisent.
- **Pour comprendre le modèle**, refaites [le calcul du poids du bitcoin](#la-part-du-portefeuille-qui-dépend-du-bitcoin) avant de lire les résultats. Il faut savoir calculer une moyenne mobile et un écart-type.
- **Pour juger une performance**, choisissez une période et un témoin. Suivez ensuite [la comparaison à frais égaux](#ce-que-coûte-le-changement-de-place).
- **Pour étudier l’exécution**, partez d’un [plan à blanc](#exécution--quand-un-poids-devient-un-ordre) et cherchez ce qui empêcherait le dernier achat. Les tests locaux utilisent des comptes fictifs.

## Objectif — Mesurer la diversification obtenue

Le partage initial réserve la moitié du capital à chaque volet. C’est une répartition de **budgets**. Le poids effectivement investi dépend des signaux et la part de chaque actif dans le risque dépend aussi de sa volatilité et de ses liens avec les autres actifs.

Trois objectifs guidaient la recherche initiale. Un ratio de Sharpe net entre 1 et 1,3, une baisse maximale depuis un sommet de l’ordre de 22 % et une corrélation moyenne entre stratégies inférieure à 0,3. Le Sharpe rapporte un rendement moyen à sa dispersion. La baisse maximale, ou *drawdown*, demande combien on aurait perdu entre un sommet et le creux qui le suit. La corrélation porte sur les mouvements simultanés. Il est possible d’améliorer l’une de ces mesures en dégradant une autre.

## Fichiers — Deux recherches sur des univers différents

| Support | Ce qui entre dans le calcul | Ce qu’on peut en tirer |
|---|---|---|
| [Recherche sur les cryptoactifs](research.ipynb) | Paires en USDT sur Binance, de septembre 2020 à décembre 2025 après préparation. | Comparer les règles sur le même historique et les combiner. |
| [Recherche sur le portefeuille entier](quantbook.ipynb) | Fonds cotés et BTCUSDT, rendements mensuels nets d’août 2018 à décembre 2025 dans la sortie. | Distinguer corrélation au sein d’un volet et corrélation entre volets. |
| [Algorithme LEAN](main.py) | Cours quotidiens, choix du marché et de la devise, frais et glissement. | Simuler les positions agrégées au début de chaque mois. |
| [Programme local et tests](paper_harness/README.md) | Cours, positions, liquidités, état des protections et contraintes du courtier. | Construire un plan, contrôler son financement et retrouver son état au cycle suivant. |

Dans `research.ipynb`, les historiques de BTC, ETH, SOL, ADA, LTC et XRP alimentent des stratégies de tendance, de momentum et de ciblage de volatilité. Le tableau final porte sur 1 944 observations. Il donne une corrélation moyenne entre stratégies de 0,579 et un Sharpe de 0,971 pour leur combinaison. Cette recherche porte entièrement sur les cryptoactifs.

Dans `quantbook.ipynb`, comparez les noms des abonnements au contenu des tables qui reviennent de la requête historique. Les sorties indiquent dix séries de fonds cotés et une seule série de cryptoactif. Le fonds obligataire IEF manque dans `Available equity columns`. Plusieurs règles lui réservent pourtant une part du capital. Faute de cours, `strategy_returns` ne crédite aucun rendement à cette part et le carnet omet le témoin 60/40 SPY–IEF. Le Sharpe de 0,899 mesure donc un portefeuille dont la protection obligataire diffère de celle de `main.py`.

Le commentaire final évoque une fenêtre commune commençant en novembre 2020. L’index imprimé au-dessus de la matrice et le tableau des résultats couvrent bien 89 mois à partir d’août 2018. En cas de reprise, conservez l’index obtenu avec les résultats.

### Relire la matrice plutôt que sa moyenne

Cachez les lignes du bas et retrouvez la moyenne de chaque groupe de cases. Chaque paire ne doit compter qu’une fois.

| Stratégies comparées | Paires distinctes | Corrélation moyenne |
|---|---:|---:|
| Entre règles sur les fonds cotés | 10 | 0,417 |
| Entre règles sur les cryptoactifs | 3 | 0,806 |
| Une règle de chaque volet | 15 | 0,189 |
| Toutes les paires | 28 | 0,337 |

Le 0,189 est la moyenne des quinze cases qui relient les deux groupes. Pour calculer la corrélation des deux portefeuilles, il faudrait d’abord agréger les rendements dans chacun, avec ses propres poids, puis corréler ces deux séries. Et même si cette corrélation était faible, la case qui relie le panier crypto à la règle de volatilité resterait à 0,922 dans la matrice observée.

Le portefeuille combiné du carnet affiche un Sharpe de 0,899, un rendement annualisé composé de 22,0 % et une baisse maximale de 31,8 %. Le code annualise le rapport de la moyenne mensuelle à l’écart-type en le multipliant par la racine de douze. Une chute suivie d’une reprise à l’intérieur d’un même mois peut échapper au calcul de la baisse.

## Structure — Des budgets aux positions

Dans [`main.py`](main.py), `ibkr_alloc` fixe le budget des fonds cotés. Le reste revient aux cryptoactifs. Les coefficients ci-dessous s’appliquent **à l’intérieur** de chaque volet. La dernière colonne donne la part du capital total réservée à la règle pour le partage initial.

| Règle dans le code | Signal utilisé au rééquilibrage | Part du volet | Budget total |
|---|---|---:|---:|
| `TrendWeather` | Si SPY dépasse sa moyenne sur 200 séances et que sa volatilité reste contenue, partager entre SPY et GLD. Sinon, entre IEF et GLD. | 30 % | 15 % |
| `EMATrend` | Comparer les moyennes exponentielles de SPY sur 50 et 200 séances pour choisir SPY ou IEF. | 25 % | 12,5 % |
| `SectorMomentum` | Répartir entre les trois meilleures hausses sectorielles au maximum sur 126 séances. Sans hausse, revenir à IEF. | 20 % | 10 % |
| `AllWeather` | Répartir entre SPY, IEF, GLD et XLP dans les proportions 30, 40, 15 et 15 %. | 15 % | 7,5 % |
| `EMA-Cross-Alpha` | Détenir SPY si la moyenne exponentielle courte dépasse la longue, sinon conserver des liquidités. | 10 % | 5 % |
| `EMA-Cross-Crypto` | Comparer sur BTC les moyennes **simples** sur 20 et 50 observations. Détenir BTC si la courte est supérieure. | 50 % | 25 % |
| `Crypto-MultiCanal` | Répartir à parts égales entre les cryptoactifs pour lesquels on obtient des cours récents. | 30 % | 15 % |
| `HAR-RV-VolTarget` | Ajuster la part de BTC à la volatilité réalisée sur les 22 derniers rendements. | 20 % | 10 % |

Les noms renvoient à des stratégies du cours. Les fonctions locales en donnent des versions simplifiées. Par exemple, `_crypto_multicanal` répartit le budget entre les actifs disponibles. `_har_rv_voltarget` calcule un rapport de volatilités sans entraîner de modèle de prévision. Suivez les opérations de ces fonctions avant de transférer à ce portefeuille un résultat obtenu ailleurs.

### La part du portefeuille qui dépend du bitcoin

Supposez que BTC et ETH aient des cours disponibles, que la moyenne courte de BTC dépasse la longue et que sa volatilité annualisée vaille 30 %. La fonction `rebalance` additionne les contributions par symbole.

| Origine de la cible | BTC | ETH |
|---|---:|---:|
| Tendance favorable | 25 % | 0 % |
| Panier équipondéré | 7,5 % | 7,5 % |
| Cible de volatilité, `10 % × min(15 % / 30 %, 1)` | 5 % | 0 % |
| Total en proportion du portefeuille entier | **37,5 %** | **7,5 %** |

Le volet crypto laisse cinq points de capital en liquidités. Si seule la tendance devient défavorable, la cible de BTC retombe à 12,5 %. Si seule la volatilité double, elle descend à 35 %. Si l’historique d’ETH manque, que devient la contribution du panier à BTC ?

Ces montants décrivent des cibles avant exécution. Le programme utilise un écart-type d’échantillon annualisé par la racine de 252 pour la règle de volatilité. Il demande la liquidation des symboles absents ou dont le poids ne dépasse pas 0,1 %, puis appelle `set_holdings` pour les autres. Une règle qui reste en liquidités ne cède pas automatiquement son budget à ses voisines.

## Mesures — Ce que la fenêtre change au verdict

Les mesures suivantes proviennent des simulations historiques du projet. Les identifiants courts permettent de retrouver les comparaisons dans [le relevé détaillé](https://github.com/jsboige/CoursIA/blob/69e58fcc6b172622655b6e424f0ff408aca56e34/MyIA.AI.Notebooks/QuantConnect/projects/Portfolio-IBKR-Coinbase-Hybrid/README.md). Les baisses sont exprimées en valeur absolue. La colonne « croissance » donne le taux de croissance annuel composé, ou CAGR.

| Début de la fenêtre, fin au 1ᵉʳ juin 2025 | Portefeuille | Sharpe | Croissance | Baisse maximale | Référence |
|---|---|---:|---:|---:|---|
| Janvier 2018 | Fonds cotés seuls | 0,288 | 7,5 % | 19,3 % | `bfd0101f` |
| Janvier 2018 | Partage 50/50 | 0,648 | 21,0 % | 40,2 % | `ebe12706` |
| Janvier 2018 | Volet crypto seul | 0,681 | 29,8 % | 64,7 % | `7deee9e0` |
| Janvier 2018 | BTC conservé, sans frais | 0,694 | 31,7 % | 79,9 % | `7995aecc` |
| Janvier 2023 | Fonds cotés seuls | 0,495 | 13,5 % | 11,8 % | `aaa80999` |
| Janvier 2023 | Partage 50/50 | 1,038 | 33,2 % | 19,2 % | `affc6d09` |
| Janvier 2023 | Volet crypto seul | 1,076 | 51,0 % | 33,0 % | `2e952776` |
| Janvier 2023 | BTC conservé, sans frais | 1,924 | 113,2 % | 28,1 % | `92dcbc1b` |

Sur la fenêtre longue, le volet crypto réduit de 15,2 points la baisse maximale par rapport au bitcoin conservé. Sur la fenêtre récente, il perd 4,9 points de plus que lui au pire moment de sa propre trajectoire. Les creux ne tombent pas nécessairement le même jour. Lequel des deux jugements auriez-vous porté en ne regardant que la période réservée au test ?

Le partage 50/50 amortit les baisses du volet crypto sur les deux fenêtres. Sur la longue, porter la part des fonds cotés de 40 % à 60 % réduit la baisse de 45,9 % à 34,5 % tandis que le Sharpe passe de 0,656 à 0,637. On peut ainsi préférer un mélange pour la baisse qu’il limite sans lui attribuer une meilleure performance ajustée du risque.

### La performance sur les fenêtres glissantes

Découpez la période en fenêtres glissantes et gardez le partage initial. Les résultats utilisent les cours en USD, le couple BTC/ETH et le modèle natif de frais crypto.

| Fenêtre | Sharpe | Baisse maximale | Référence |
|---|---:|---:|---|
| 2019–2021 | 1,705 | 32,6 % | `d6ec3484` |
| 2020–2022 | 0,771 | 38,7 % | `6f07bf2b` |
| 2021–2023 | 0,628 | 38,7 % | `4caa60a4` |
| 2022–2024 | 0,319 | 33,1 % | `fa20d544` |

La moyenne de ces Sharpe vaut 0,856 et leur écart-type d’échantillon 0,597. Deux fenêtres voisines partagent deux années. Leur dispersion aide à repérer une dépendance à la période. Elle ne fournit pas quatre répétitions indépendantes. La période 2023–2025, présentée comme hors échantillon dans le projet, recoupe elle aussi les dernières fenêtres.

Le **verdict du projet reste `NO BEATS`**. Sur l’historique long, le portefeuille manque ses deux objectifs de rendement ajusté du risque et de baisse maximale. Sur la période récente, il les atteint, dans un marché où le témoin BTC seul a lui aussi fortement progressé. Pour conclure à un avantage durable, il faudrait définir à l’avance un critère, un témoin avec des frais comparables et une nouvelle période de test.

### Migration MiCA, sleeve crypto Binance → Coinbase (2026-06-28)

Le changement de place a aussi changé la cotation, les cours disponibles et les commissions. Des résultats plus anciens du projet donnent un Sharpe de 0,916 sur la fenêtre longue et de 1,321 sur la récente. Ils concernent la version initiale sur Binance. Les commentaires historiques de `main.py` et les carnets en gardent la trace.

La première comparaison après migration donnait seulement 0,362 pour le portefeuille complet. Avant d’accuser le changement de marché, essayez une stratégie dont on connaît à l’avance le nombre d’achats souhaités. Acheter une fois un bitcoin, puis le conserver.

<details>
<summary>Retrouver l’effet de la devise du compte</summary>

Dans le diagnostic sans frais, pour une paire BTCUSD et un départ en janvier 2018, le compte en USD enregistre un ordre (`7995aecc`). Le compte en USDT n’en enregistre aucun (`6bf2e9ab`). En repoussant le départ à janvier 2022, il en enregistre un (`033d2c7b`). La disponibilité tardive d’un taux de conversion est une explication compatible avec ces observations. Il faudrait vérifier les séries de conversion et les rejets du moteur pour l’établir directement.

Sur le volet BTC/ETH sans frais, changer la devise de compte de USD à USDT fait passer le nombre d’ordres de 174 à 95 et le Sharpe de 0,734 à 0,298. Une autre anomalie apparaît sur le panier élargi à six paires, même en USD. Le test `ac5e57c2` ne produit aucun ordre. Commencez par vérifier la disponibilité de chaque historique.

Un ancien outil d’extraction a aussi renvoyé un compteur nul pour des simulations dont les relevés contenaient des ordres. Pour trancher, comparez le journal d’ordres et les positions du moteur avec la sortie de l’outil.

</details>

### Ce que coûte le changement de place

Un point de base représente 0,01 %. Le test intermédiaire conserve les données de Coinbase en réduisant les commissions crypto de 80 à 10 points de base. On peut alors lire les lignes deux à deux.

| Données et barème crypto | Sharpe depuis 2018 | Sharpe depuis 2023 | Références |
|---|---:|---:|---|
| Coinbase, modèle natif au tarif preneur du test | 0,648 | 1,038 | `69b934e7` · `6e53d0fe` |
| Coinbase, commission fixée à 10 points de base | 0,684 | 1,100 | `f755c218` · `8404cc79` |
| Binance, commission de 10 points de base | 0,815 | 1,105 | `22e815d4` · `d79ccb3e` |

Depuis 2023, le changement de barème représente 0,062 sur un écart total de 0,067. Depuis 2018, il représente 0,036 sur 0,167. Quel sens aurait une explication unique sur les deux périodes ? À commissions égales, l’écart résiduel inclut encore le passage de la cotation USD à la cotation USDT. Une simulation par configuration ne permet pas de départager les places avec précision.

## Exécution — Quand un poids devient un ordre

### Refaire une simulation historique

Les carnets utilisent l’environnement de recherche QuantConnect avec `AlgorithmImports`, QuantBook et les données des marchés étudiés. Pour la simulation LEAN, sélectionnez [`main.py`](main.py) et relevez les paramètres avant de changer une hypothèse. La préparation utilise 252 barres quotidiennes. Le rééquilibrage est programmé à 9 h 31 au début du mois selon le calendrier de SPY. Les historiques d’actions et de cryptoactifs ne suivent pas le même calendrier.

| Paramètre | Valeur de départ | Une variation à essayer |
|---|---|---|
| `start` et `end` | `2018-01-01` et `2025-06-01` | Repartir du `2023-01-01` en conservant la date finale. |
| `ibkr_alloc` | `0.50` | Isoler chaque volet avec 0 puis 1. |
| `crypto_market` | `coinbase` | Comparer avec `binance` en relevant la devise de cotation. |
| `account_currency` | Devise de cotation de la place | Vérifier les conversions nécessaires avant d’imposer une autre devise. |
| `crypto_universe` | `btceth` | Vérifier les historiques du panier `basket6`. |
| `crypto_fee_bps` | Si omis, modèle natif de Coinbase ou forfait de 10 points de base sur Binance | Essayer `10` pour comparer à frais égaux. |

Pour les fonds cotés, la simulation applique cinq points de base de commission. Elle ajoute cinq points de base de glissement aux deux volets. Ces paramètres représentent les hypothèses du test. Ils n’engagent aucun courtier sur un tarif ou un prix d’exécution.

### Essayer le programme local sans compte

Dans le simulateur, le modèle de courtage par défaut permet de réunir les deux classes d’actifs. Le modèle IBKR utilisé lors des essais refusait les cryptoactifs. La [préparation locale des ordres](paper_harness/README.md) sépare donc les volets. Le cycle sur fonds européens utilise une règle de pondération inverse de la volatilité. Pour comparer ce cycle au portefeuille du début, il faudrait d’abord aligner les stratégies, les instruments et les devises.

Depuis ce dossier, dans un environnement Python isolé, on peut tester les calculs, les contrôles et les adaptateurs sur des doubles de test.

```bash
python -m pip install pytest pandas ib_insync
python -m pytest -q -rs paper_harness/tests
```

Aucun identifiant de courtage n’est nécessaire pour ces tests. Le [modèle de configuration](.env.template) décrit les paramètres des essais connectés. Conservez toute valeur privée hors du dépôt. Les indications de configuration seules ne garantissent pas qu’une plateforme est isolée du marché réel.

Suivez un cycle dans [`orchestrator.py`](paper_harness/orchestrator.py). Le [planificateur](paper_harness/rebalance.py) arrondit les quantités, prévoit les ventes avant les achats et tient compte des frais. Une position légèrement trop grande peut rester dans sa bande de tolérance. Si le plan exige le produit de sa vente pour financer un achat, quelle règle faut-il réexaminer ?

La [protection contre les pertes](paper_harness/risk.py) peut bloquer les achats tout en permettant les ventes qui réduisent le risque. Le seuil de baisse maximale peut imposer une sortie complète. Les tests de [persistance de l’état](paper_harness/tests/test_risk_state.py) et de [reprise du cycle](paper_harness/tests/test_orchestrator.py) permettent de vérifier ce qui survit à un redémarrage.

La notice locale rapporte une lecture de compte simulé et un plan à blanc côté IBKR. Le dossier ne fournit ni preuve d’un cycle complet exécuté sur les deux plateformes ni bilan de trente jours d’ordres simulés. Pour établir un tel bilan, il faudrait rapprocher chaque cible du plan, le plan des ordres acceptés et ces ordres des quantités effectivement exécutées.

## Pour aller plus loin — Recherche

Dans le [parcours de recherche quantitative](../../ML-Training-Pipeline/README.md), comparez la [prévision HAR-RV-J](../../ML-Training-Pipeline/QCPipeline-15-M12-HAR-RV-J-Research-Python.ipynb) à la volatilité réalisée qu’utilise ici le programme. Construisez les deux prévisions à la même date, sur le même passé, puis évaluez séparément l’erreur de prévision, les changements de position et le rendement net. La règle actuelle est déterministe. Répéter son calcul en changeant une graine ne mesure aucune incertitude sur les marchés. Pour un modèle entraîné avec une composante aléatoire, fixez les fenêtres puis comparez plusieurs initialisations.

## Références — Tous niveaux

[Catalogue QuantConnect](../../README.md) · [Correspondance avec le manuel](../../BOOK_MAPPING.md) · [Modèles de volatilité](../../ML-Training-Pipeline/docs/M_NEXT_VOL_PROPOSAL.md) · [Critères de validation](../../../../.claude/rules/pr-review-discipline.md)
