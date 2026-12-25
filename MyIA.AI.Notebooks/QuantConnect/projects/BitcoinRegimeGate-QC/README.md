# BitcoinRegimeGate-QC — entre le signal de bitcoin et l’achat de QQQ

Le lundi 4 janvier 2016, à 8 h à New York, l’algorithme sait quel fonds il veut détenir. Dans la variante à achat différé, il envoie l’ordre le mardi à la clôture. L’achat se réalise le mercredi. À quel portefeuille faut-il attribuer le rendement du lundi au mercredi ?

Bitcoin se négocie le week-end. Un changement de tendance peut ainsi être visible avant la réouverture des actions américaines. Pour savoir si cette avance est utile, il faut suivre le signal jusqu’à la position effectivement détenue, y compris les jours où le portefeuille reste en liquidités.

Le projet distille l’article de recherche QC « Bitcoin Regime Signal for Growth Equities » (Derek Melchin, publié en août 2026). Il a été porté dans le dépôt pour l’issue #18576, qui reprenait la lecture #12748 : les deux motifs du verdict IGNORE d’alors, l’article non publié et l’absence de source primaire, sont tombés avec la version publiée.

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture).

Commencez par [la règle](#objectif--lire-un-marché-pour-investir-sur-un-autre), puis comparez [les deux façons de passer les ordres](#exécution--la-disponibilité-des-fonds). Si vous connaissez déjà la stratégie, [déplacez le jour de décision](#le-choix-du-jour) et cherchez ce qui change en 2022. Les tableaux dépliables conservent les expériences et leurs témoins.

## Objectif — lire un marché pour investir sur un autre

Le premier jour de bourse de la semaine, à 8 h, la stratégie pose deux questions. Le dernier prix disponible de BTCUSD dépasse-t-il sa moyenne mobile à 50 jours ? Sa variation sur 20 jours est-elle positive ? Le cours suivi est celui de BTCUSD sur le marché Bitfinex, ouvert 24 h sur 24 et 7 jours sur 7. Lorsque les indicateurs sont prêts, deux réponses positives conduisent à **QQQ**, un fonds d’actions. Dans tous les autres cas, la cible est **SHY**, un fonds d’obligations du Trésor américain à court terme. L’égalité à l’un des seuils suffit donc à retenir SHY.

Bitcoin ne figure jamais dans les achats. Ce choix sépare deux hypothèses. Les variations de volatilité de marchés différents peuvent être liées. Il reste à établir qu’un signal tiré de l’un aide à mieux investir sur l’autre, une fois les délais et les frais pris en compte.

## Mesures — quel rendement pour quel risque ?

Du 4 janvier 2016 au 30 juin 2026, la simulation hebdomadaire de référence subit un recul maximal de 15,21 % contre 34,89 % pour QQQ conservé. En contrepartie, sa croissance annualisée (CAGR) atteint 16,54 % contre 20,56 %. Le rapport entre rendement et volatilité lui est favorable. Quelle confiance accorder à cet écart ?

| Version | Sharpe | CAGR | Recul maximal |
|---|---|---|---|
| **gate** (candidat) | **1,3139** | 16,54 % | **-15,21 %** |
| hold-qqq (QQQ détenu) | 0,9608 | 20,56 % | -34,89 % |
| spy (SPY détenu) | 0,8838 | 15,16 % | -33,59 % |
| sixty40 (60 % SPY / 40 % IEF) | 0,9350 | 9,68 % | -21,14 % |

Les quatre simulations du 8 octobre 2026 (mesure #19929) partagent 2 637 valeurs de clôture, soit 2 636 rendements (fin de période demandée, aucune troncature J-90). Le Sharpe du tableau suppose un taux sans risque nul. Celui de l’interface QC, 0,894 pour `gate`, retranche un taux sans risque. Le portefeuille 60/40 détient 60 % de SPY et 40 % d’IEF avec un rééquilibrage mensuel.

**Aucun avantage statistiquement établi (`NO BEATS`).** Pour QQQ, l’écart estimé de Sharpe vaut +0,353. Son intervalle de confiance va de −0,1968 à +0,8754. Les deux autres comparaisons laissent elles aussi ouverte la possibilité d’un écart nul. Le gate devance pourtant les trois références en Sharpe estimé (+0,35, +0,43, +0,38) avec une pire baisse nettement plus faible : l’écart reste dans le bruit d’échantillonnage, et l’avantage descriptif de la mesure du 30 septembre 2026 n’est pas reproduit comme significatif.

<details>
<summary>Examiner le test apparié et ses trois références</summary>

Le rééchantillonnage prélève les mêmes blocs circulaires de 21 séances dans chaque paire de séries. Il conserve ainsi les chocs communs aux deux portefeuilles et une partie de la dépendance temporelle. Les 10 000 tirages utilisent la graine 18921. La correction de Holm porte sur les trois comparaisons. La grandeur testée est l’écart de Sharpe `gate − référence`.

| Référence | Différence de Sharpe | p brut | p corrigée | IC 95 % |
|---|---|---|---|---|
| hold-qqq | +0,353 | 0,1058 | 0,2952 | [-0,1968 à 0,8754] |
| spy | +0,430 | 0,0984 | 0,2952 | [-0,2085 à 1,0137] |
| sixty40 | +0,379 | 0,1237 | 0,2952 | [-0,2585 à 0,9665] |

Les corrélations hebdomadaires avec la stratégie valent respectivement 0,567, 0,497 et 0,516. Le protocole réservait le balayage des moyennes à 30 et 70 jours (`gate_sma30`, `gate_sma70`), des variations à 10 et 30 jours (`gate_roc10`, `gate_roc30`), la revue mensuelle (`gate_monthly`) et les frais doublés (`gate_fees2`) au cas d’un résultat significatif. Ces essais n’ont donc pas été lancés.

</details>

<details>
<summary>Retrouver les chiffres de l’article et la comparaison par sous-période</summary>

L’article d’origine explore plusieurs couples de fenêtres.

| Résultat publié (2014-2026) | Valeur |
|---|---|
| Sharpe stratégie | 0,838 (contre QQQ 0,682, SPY 0,564) |
| Grille 30-70 j × 10-30 j | 25/25 > SPY, 23/25 > QQQ, médiane 0,812 |

Le 30 septembre 2026, quatre simulations du projet 37168922 ont comparé le filtre à QQQ sur une première période (IS) puis sur une période ultérieure (OOS). La dernière colonne donne le Sharpe probabiliste.

| Essai | Période | Sharpe | CAGR | Recul maximal | PSR |
|---|---|---|---|---|---|
| **Gate IS** | 2016-01 → 2021-12 | **1,133** | 18,51 % | **14,40 %** | 56,4 % |
| QQQ détenu IS | 2016-01 → 2021-12 | 0,961 | 24,74 % | 28,20 % | 36,0 % |
| **Gate OOS** | 2022-01 → 2026-06 | **0,640** | 14,87 % | **15,20 %** | 14,3 % |
| QQQ détenu OOS | 2022-01 → 2026-06 | 0,426 | 15,25 % | 34,70 % | 5,9 % |

Sur la seconde période, le Sharpe estimé augmente d’environ 50 % et l’amplitude du recul est divisée par 2,3. Mais le Sharpe probabiliste n’atteint que 14,3 % pour le filtre : cette valeur est la probabilité que le vrai Sharpe dépasse 1 ([lire le PSR](../../../../docs/qc/qc-comparative-backtests.md#lire-le-psr)), et non la probabilité qu’il dépasse zéro. Comparer les niveaux affichés ne dit pas avec quelle précision on estime leur différence. Le test apparié sur la période commune répond à cette question.

**Lecture descriptive historique, remplacée par le test apparié** : sur ce découpage IS/OOS et sans test d’inférence, le gate domine le buy-and-hold QQQ en risque-ajusté sur les deux fenêtres (Sharpe OOS +50 %, pire baisse OOS divisée par 2,3 — 15,2 % contre 34,7 %, en couvrant l’année 2022) pour un CAGR égal. Cette lecture est descriptive et historique ; elle est remplacée par le test de différence #19929, qui mesure l’écart apparié sur la période commune et conclut `NO BEATS`. Réserve conservée : la cohorte BTC tranche 11 du dépôt avait mesuré zéro avantage crypto → crypto ; l’avantage revendiqué vivait sur la face crypto → equity. Le statut `Alive` que ce projet portait reposait sur ce découpage IS/OOS, sans test de différence ; le [registre des stratégies](../../../../docs/qc/qc-strategies-status.md) le classe `NO BEATS`, d’après le test apparié.

</details>

## Exécution — la disponibilité des fonds

Dans [main.py](main.py), `execution=base` enchaîne `liquidate()` et `set_holdings()`. À 8 h, la vente demandée avant l’ouverture n’a pas encore libéré le pouvoir d’achat nécessaire. Sur 250 ordres, 233 ont abouti et **17 achats ont été refusés** pour cette raison, dont 8 de SHY et 9 de QQQ. Le journal des ordres (`orders.json`) donne pour chacun le motif « Insufficient buying power », et les dix-sept refus sont tous soumis à 8 h, l’heure du rééquilibrage hebdomadaire. La vente a ensuite laissé le portefeuille liquide jusqu’à une nouvelle décision. Ces refus touchent environ 12,7 % des 134 tentatives, réparties également entre les deux cibles (67 vers QQQ, 67 vers SHY). Le comportement de base est préservé tel quel ; aucune correction n’est revendiquée ici, c’est une hypothèse à éprouver par une expérience dédiée, pas un résultat mesuré. Les chiffres ci-dessus sont ceux du code tel qu’il est implémenté, pas d’une bascule parfaite entre QQQ et SHY.

Avec `execution=settled`, le moteur mémorise la cible et demande la vente. Pour acheter, il lui faut une barre de la cible à une date ultérieure, une quantité nulle de l’autre fonds et aucun ordre ouvert sur les deux fonds. Il efface l’intention avant de soumettre l’achat. Si la vente échoue, seule une prochaine revue peut la relancer.

| Exécution | Sharpe à taux nul | CAGR | Pire baisse | Exposition moyenne | Rotation annuelle |
|---|---|---|---|---|---|
| `base` | 1,3139 | 16,54 % | −15,21 % | 0,966 | 22,154 |
| `settled` | 1,3283 | 16,22 % | −16,28 % | 0,908 | 22,554 |

Le 9 octobre 2026 (exécution séparée #20006), les cinq simulations de même empreinte `a73a6fe144a7` ont reproduit les 17 refus de `base` et enregistré **237 ordres exécutés sur 237** sous `settled`, avec zéro refus et zéro annulation. La disparition des refus s’accompagne de 238 clôtures sans position. Les 119 demandes d’achat ont attendu en moyenne 1,3 jour avant soumission, puis 1,009 jour supplémentaire avant exécution. Le rendement mesure ce délai journalier, pas un échange instantané. Le premier achat du mois de janvier illustre ces deux attentes : la première décision du 4 janvier 2016 à 8 h mène à une soumission le 5 à la clôture, puis à un remplissage le 6 à la clôture.

<details>
<summary>Distinguer la réparation des ordres et le test de performance</summary>

Les 134 tentatives de `base` incluent les nouvelles demandes après un refus. Les 119 achats différés respectent tous les conditions de sortie et d’absence d’ordre ouvert. Aucun ne conduit à une position courte. Le second délai varie de 1 à 2,125 jours. Les frais annuels de `base` représentent 0,101 % de la valeur du portefeuille.

Le mode `base` reste le défaut et conserve la mesure précédente. Les 119 tentatives de `settled` ne doivent pas être comparées aux 134 de `base` comme si le signal avait changé : `base` retente aussi après ses passages en cash. Le balayage de grille et les frais doublés ne sont pas lancés, leur condition de significativité n’étant pas satisfaite ; aucun choix de performance n’est tiré de cette correction mécanique.

Validation : 46 tests dans `tests/test_execution_settled.py` (25 lors de la mesure #20006), compilation QC réussie et cinq exécutions complètes. Le premier lancement a échoué à l’initialisation parce que `self.execution` collisionnait avec la propriété native de Lean `Execution` ; l’état privé s’appelle `_execution_mode`, avec une garde dans les tests. Le lancement échoué est conservé, pas assimilé à une mesure. Les fenêtres 2016-2019, 2020-2022 et 2023-2026 sont des découpages descriptifs : ni le signal publié ni la réparation choisie après constat du défaut ne constituent une validation prospective indépendante.

Traces : `G:\\Mon Drive\\MyIA\\IA\\QC-traces\\20006-bitcoin-settled\\run2` (plans, identifiants, empreintes, séries, ordres, `results_settled.json`, `execution_audit.json`).

Sur les 2 636 rendements communs, le même test apparié conduit à nouveau à `NO BEATS`.

| Référence | Écart de Sharpe `settled − référence` | p corrigée | IC 95 % |
|---|---|---|---|
| QQQ détenu | +0,3675 | 0,2907 | [−0,1997 à +0,9175] |
| SPY détenu | +0,4445 | 0,2907 | [−0,2086 à +1,0519] |
| 60/40 SPY/IEF | +0,3933 | 0,2907 | [−0,2527 à +1,0136] |

La comparaison complémentaire `settled − base` donne +0,0145 de Sharpe, avec un intervalle à 95 % de −0,1701 à +0,2079 et une valeur p unilatérale de 0,45, hors correction multiple. Elle ne démontre ni supériorité ni non-infériorité. Les découpages 2016–2019, 2020–2022 et 2023–2026 restent descriptifs.

</details>

<details>
<summary>Vérifier le calendrier du portefeuille 60/40</summary>

Un avis de dividende à minuit pouvait déclencher le rééquilibrage du mois avant la première cotation. Le code attend désormais une barre de SPY ou d’IEF (correction du calendrier des références détenues, #20264). Les modes `spy` et `sixty40` ne souscrivent pas Bitcoin : ils quittent l’initialisation avant l’ajout de BTCUSD. Dans `sixty40`, les avis de dividende d’IEF pouvaient donc consommer la garde de mois avant la première barre. Voici les simulations du [protocole de contrôle](https://github.com/jsboige/CoursIA/issues/20264#issuecomment-6204828547), frais inclus.

| Fenêtre `sixty40` | Variante | Ordres émis à minuit NY | Sharpe QC | CAGR | Recul maximal | Ordres | Backtest |
|---|---|---|---|---|---|---|---|
| 2016-01-01 → 2024-12-31 | avant | 161 | 0,487 | 9,042 % | 21,1 % | 179 | `c7d868b6a8d2dd9b42f151287f2fd37b` |
| | après | 0 | 0,493 | 9,096 % | 21,1 % | 186 | `ddef3d6d07b7a6fa96f1bdafeb23eee2` |
| 2025-01-01 → 2026-06-30 (fenêtre distincte) | avant | 27 | 0,590 | 13,284 % | 10,5 % | 29 | `c5c2ee8e1c15d07559021593d05aacec` |
| | après | 0 | 0,589 | 13,256 % | 10,5 % | 30 | `b8497e2c7c2019ef7abfe1bda808e948` |

Le Sharpe QC de ce tableau déduit un taux sans risque : il ne se compare pas directement au Sharpe à taux nul du tableau de la mesure #19929. Les écarts de Sharpe QC de +0,006 et −0,001 restent sous le seuil descriptif fixé à 0,05. Aucun ordre corrigé ne part à minuit et aucun n’est refusé ; le code du signal `gate` et celui du bras `settled` sont inchangés. Ces fenêtres ont déjà été observées : la seconde est distincte de la première, pas un échantillon neuf de sélection. Sur SPY seul, les trois ordres restent identiques du 1er janvier 2016 au 30 juin 2026, avec un Sharpe QC de 0,598, un CAGR de 15,130 % et un recul de 33,6 % (`84f525aacb41ec2a7af2c74dd9444866` et `fed61744a1585055fe540df1ae33ef62`).

Les tests de différence présentés plus haut utilisent l’ancienne référence 60/40. Ils n’ont pas été recalculés avec ce calendrier corrigé : le verdict historique `NO BEATS` n’est pas remplacé par un nouveau verdict statistique. Il s’agit d’une correction de calendrier, pas d’une amélioration de stratégie démontrée : une émission à minuit n’est pas ici une preuve de lecture du futur, elle mélangeait des décisions prises sur des cours précédents avec celles prises sur la première clôture du mois.

</details>

## Le choix du jour

En 2022, la décision hebdomadaire du mercredi conduit à une perte de 27,6 %. Celle du lundi limite la perte à 1,1 % et celle du vendredi donne un gain de 5,9 %. La règle et les données sont communes. À quelques séances d’écart, la stratégie traverse pourtant des semaines entières dans un autre fonds.

Les onze simulations du 7 décembre 2026 (projet 40610653) ont été pré-inscrites dans #31049 avant tout lancement ; elles reprennent la fenêtre déjà examinée et l’exécution `base`, avec ses risques de refus. Les Sharpe à taux nul, les CAGR et les pires baisses viennent des statistiques `strategy_metrics`. Entre les cinq jours, le Sharpe à taux nul va de 1,118 à 1,427. La corrélation quotidienne la plus faible, entre mardi et jeudi, atteint encore 0,771. Choisir le vendredi après lecture du tableau reviendrait à sélectionner sur les données qui servent à juger la règle.

<details>
<summary>Comparer les cinq jours, les sorties quotidiennes et les tranches</summary>

Les variantes `w` changent le jour de revue. Les variantes `x` autorisent en plus une sortie quotidienne vers SHY. La variante `d` réexamine les deux directions chaque jour. Les tranches combinent cinq portefeuilles de poids initiaux égaux, sans rééquilibrage entre eux.

| Bras | Sharpe à taux nul | CAGR | Pire baisse | Bascules / an | Frais cumulés / capital de départ |
|---|---|---|---|---|---|
| `w0` lundi (publié) | 1,314 | 16,53 % | −15,21 % | 12,8 | 2,42 % |
| `w1` mardi | 1,121 | 14,84 % | −19,59 % | 12,5 | 1,86 % |
| `w2` mercredi | 1,118 | 14,10 % | −31,90 % | 13,1 | 2,06 % |
| `w3` jeudi | 1,323 | 17,12 % | −14,82 % | 11,6 | 2,10 % |
| `w4` vendredi | 1,427 | 18,10 % | −16,15 % | 11,5 | 2,25 % |
| `x0` lundi + sortie quotidienne | 1,206 | 13,49 % | −16,10 % | 16,0 | 2,55 % |
| `x1` mardi + sortie | 1,183 | 14,08 % | −20,15 % | 17,0 | 2,70 % |
| `x2` mercredi + sortie | 1,133 | 13,14 % | −20,68 % | 17,0 | 2,59 % |
| `x3` jeudi + sortie | 1,215 | 13,87 % | −15,04 % | 17,0 | 2,68 % |
| `x4` vendredi + sortie | 1,238 | 13,98 % | −13,70 % | 15,8 | 2,66 % |
| `d` revue quotidienne | 1,330 | 17,08 % | −15,24 % | 23,2 | 4,38 % |
| Tranches `w0`-`w4` | 1,358 | 16,23 % | −13,90 % | — | — |
| Tranches `x0`-`x4` | 1,237 | 13,72 % | −16,48 % | — | — |

Le témoin `w0` retrouve 134 bascules, un Sharpe de 1,3138, un CAGR de 16,535 % et un recul de 15,21 %. Les frais cumulés représentent 2,420 % du capital initial contre 2,408 % précédemment.

- **Jour de revue.** L’étendue du CAGR atteint 3,99 points avant arrondi, au-dessus du seuil de 2 points, avec un écart-type de 1,64. L’étendue du Sharpe vaut 0,310 et celle du recul maximal atteint 17,08 points. Les écarts de rendement annuel existent aussi en 2019 (+9,6 % à +22,4 %) et en 2025 (+16,9 % à +35,0 %).
- **Sorties supplémentaires.** Selon le jour, 53 à 72 sorties ramènent l’étendue du CAGR à 0,94 point et l’écart-type à 0,39. La perte maximale la plus profonde passe de 31,90 % à 20,68 % ; elle est prise comme la plus profonde des cinq pires baisses de chaque famille. Le retour en actions attend la prochaine revue, au risque de manquer la reprise. Le CAGR médian descend de 16,53 % à 13,87 % et le Sharpe médian de 1,314 à 1,206.
- **Répartition des décisions.** Les tranches hebdomadaires affichent un CAGR de 16,23 %, à 0,31 point de la médiane avant arrondi, et un recul de 13,90 %, moindre que pour chacun des cinq jours ; leur Sharpe de 1,358 dépasse la médiane des jours (1,314). La revue quotidienne coûte 4,38 % du capital initial en frais cumulés contre environ 2,1 % pour un seul jour. La moyenne des courbes normalisées ignore le surcoût éventuel de commissions minimales sur cinq petits comptes.

Le [script d’analyse](../../ML-Training-Pipeline/scripts/gate_review_day.py) documente ces calculs. Les séries et journaux d’ordres complets des expériences sont conservés hors du projet, dans `G:\\Mon Drive\\MyIA\\IA\\QC-traces\\31049-gate-review-day` (plans, identifiants, séries, statistiques brutes, `measure.json`).

**Biais et limites.** Une seule fenêtre, déjà observée par #19929 et #20006 : ces chiffres décrivent un passé déjà observé, ils ne valident rien de prospectif. Les cinq jours partagent le signal, ce ne sont pas cinq échantillons indépendants. Le mode `base` garde ses achats refusés, et les onze bras les partagent.

</details>

## Fichiers et paramètres

Le [programme LEAN](main.py) applique directement la règle. Il n’y a pas de modèle à entraîner, contrairement à `DynamicVIXSpyRegime-QC` et son overlay RandomForest : le distillat est le filtre lui-même. Dans un projet [configuré pour LEAN](../../GETTING-STARTED.md), fournissez **`start` et `end`** au format `AAAA-MM-JJ`. Pour la comparaison principale, utilisez `2016-01-04` et `2026-06-30` et faites varier un paramètre à la fois.

| Paramètre | Expérience |
|---|---|
| `mode` | `gate` par défaut, puis `hold-qqq`, `spy` et `sixty40` pour les témoins |
| `execution` | `base` par défaut ou `settled` pour différer l’achat |
| `sma_window`, `roc_window`, `fee_mult` | 50, 20 et 1 par défaut, capital initial de 100 000 |
| `frequency` | `weekly` par défaut, ou `monthly`, `daily` |
| `review_day` | De 0 à 4 à partir du premier jour de bourse de la semaine, décalage réservé à `weekly` |
| `exit_daily` | 0 par défaut, 1 pour autoriser une sortie à 8 h 01 sans doubler une décision du jour : une sortie seule vers SHY quand le régime passe à risque nul en cours de semaine, qui ne fait jamais entrer dans QQQ et attend la fin des ordres ouverts ; uniquement en `gate` et `base` avec revue non quotidienne |

Les [tests de transitions](tests/test_execution_settled.py) permettent de suivre une vente partielle, annulée ou refusée et la réception d’une barre sans cotation pertinente. Ces cas simulés complètent les observations du journal d’ordres. Les tests couvrent aussi une tranche vide suivie d’une barre, une barre hors univers et l’unicité de la décision mensuelle.

## Sources et prolongements

L’étude [Bitcoin Regime Signal for Growth Equities](https://www.quantconnect.com/research/21195/bitcoin-regime-signal-for-growth-equities/) rapproche le filtrage par moyenne mobile (SSRN 962461), le risque systématique des cryptoactifs (RFS, 34(6), 2021) et les transmissions de volatilité (GFSN 2022/001). Ces trois travaux sont ceux de Faber (2007), de Liu et Tsyvinski (2021) et d’Iyer (2022). La part de variation de volatilité des actions attribuée à bitcoin dans cette dernière étude, de 14 à 18 % et environ 17 % pour le S&P 500, ne mesure pas un rendement exploitable.

[Comparer avec un régime fondé sur le VIX](../DynamicVIXSpyRegime-QC/README.md) · [Retrouver les projets](../README.md)
