# Dual Momentum sans TLT — combien coûte la concentration ?

Que gagne-t-on à ne posséder que deux fonds parmi cinq ? Sur la décennie 2015–2024, la sélection mensuelle rapporte 10,05 % par an, contre 9,85 % en détenant les cinq à parts égales. La différence la plus visible apparaît ailleurs. La volatilité annuelle passe de 8,7 % à 12,2 % quand on concentre le portefeuille. Pour juger la sélection, il faut comparer les risques supportés pour obtenir ces deux rendements voisins.

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture).

[Construisez la sélection](#objectif--deux-places-un-seuil) puis regardez les colonnes réellement chargées dans le [carnet](quantbook.ipynb). Pour comprendre pourquoi une règle mensuelle peut produire 1 410 ordres en dix ans, suivez [les deux programmes](#fichiers--du-signal-à-la-vente). Les [mesures](#mesures--que-vaut-la-sélection-) séparent l’effet du choix des titres de celui de l’exécution.

## Objectif — deux places, un seuil

Le premier jour de cotation du mois, [main.py](main.py) compare SPY, QQQ, IEF, GLD et XLP. Il écarte les titres dont la variation est nulle ou négative entre les clôtures de rangs `-252` et `-1`. C’est le filtre absolu. Le classement relatif départage ensuite les candidats sur cette même variation à douze mois.

- **Deux candidats ou davantage** donnent deux lignes de 50 % pour les premiers.
- **Un seul candidat** reçoit la totalité du capital.
- **Des scores disponibles, tous nuls ou négatifs**, conduisent à vendre les lignes détenues et à conserver les liquidités.
- **Aucun score calculable** laisse les positions en place. La décision du mois a déjà été consommée.

Écarter TLT supprime l’exposition directe de ce portefeuille aux obligations du Trésor de plus de vingt ans, un titre qui a perdu environ 40 % durant le cycle de hausses de taux de 2020 à 2023. IEF, de maturité intermédiaire (sept à dix ans), reste sensible aux variations de taux. La rotation renonce aussi aux hausses éventuelles des obligations longues quand les actions baissent. Dans [DualMomentum](../DualMomentum/README.md), un candidat unique reçoit 25 % et BND absorbe le solde. Les deux programmes diffèrent donc bien au-delà de la présence de TLT.

## Fichiers — du signal à la vente

La version autonome ajuste directement les quantités : c’est une version `QCAlgorithm` qui rééquilibre les positions une fois par mois, sans passer par des insights. Dans la variante [Framework](main_framework.py), [DualMomentumAlpha](alpha_model.py) émet chaque mois des signaux d’une durée de 30 jours. Le constructeur `InsightWeightingPortfolioConstructionModel` en déduit des cibles et `ImmediateExecutionModel` transmet les ordres. Pour vérifier ce mécanisme, suivez une ligne qui passe du deuxième au troisième rang.

Un signal `FLAT` dépourvu de poids est ignoré par le constructeur. L’ancienne cible d’achat `UP` demeure alors active. Avant correction, les cinq titres étaient encore présents juste avant 104 émissions sur 120. Le compte sur marge permettait cette accumulation jusqu’à 1,71 fois les fonds propres, avec 282 achats refusés. Désormais, **`FLAT` porte un poids explicite de zéro** (`weight=0`) pour les sortants, correctif de #20388.

Les deux versions corrigées aboutissent à des Sharpe QC proches, 0,442 pour le Framework et 0,446 en direct : le docstring de la variante Framework vise un « Sharpe within ±15 % du standalone », et l’écart mesuré après #20388 est de 1 %. En revanche, le constructeur ramène chaque jour les lignes vers leurs poids cibles. Dans la simulation sur dix ans, environ 90 % de ses ordres tombent en dehors des jours d’émission. Il passe 1 410 ordres pour 1 606 dollars de frais, contre 239 ordres et 434 dollars en direct. Donner au constructeur une fonction de rééquilibrage mensuelle reste un exercice non mesuré ici.

<details>
<summary>Comparer les positions avant et après correction du Framework</summary>

Les [mesures du Framework](https://github.com/jsboige/CoursIA/issues/20388#issuecomment-6201190294) incluent les frais et le taux sans risque du moteur. Les positions sont reconstituées à partir des ordres exécutés juste avant chaque émission. La trésorerie reconstituée omet les dividendes, ce qui donne une borne haute de l’exposition.

| Fenêtre | Variante | Sharpe | CAGR | Recul maximal | Ordres | Refusés | Lignes détenues | Exposition brute | Backtest |
|---|---|---|---|---|---|---|---|---|---|
| 2015-01-01 → 2024-12-31 (codée) | avant | 0,633 | 16,89 % | 34,4 % | 2225 | 282 | 5 avant 104 émissions sur 120 | 1,71 en fin de période | `0f8e0f58df1b2dc01eeb20d35cde65f9` |
| | après | 0,442 | 10,00 % | 21,5 % | 1410 | 0 | 2 au plus | 0,998 au plus | `02551c21423f1aa958678303eca6ec2b` |
| 2025-01-01 → 2026-07-10 (hors échantillon) | avant | 1,17 | 35,03 % | 16,0 % | 396 | 0 | 4 dans 16 émissions sur 19 | 1,68 au plus | `36c1d64eef77b6a5552ae4616d56e240` |
| | après | 1,20 | 29,94 % | 13,9 % | 374 | 0 | 2 | 0,998 au plus | `c0081f5801967cd1880997c1c67f5b1e` |

La croissance de 16,89 % incorporait un emprunt involontaire. La correction ramène le recul maximal de 34,4 % à 21,5 %. Sur la fenêtre codée, le témoin SPY détenu de la mesure #21669 fait 12,97 % par an : la variante Framework ne le dépasse ni en rendement (10,00 %) ni en Sharpe (0,442 contre 0,533). Hors échantillon, la correction abaisse aussi le CAGR, de 35,03 % à 29,94 %, pour la même raison, et le Sharpe ne baisse pas (1,17 puis 1,20). Le PSR rapporté de 1,4 % ne permet pas à lui seul d’établir une capacité prédictive. Cette valeur est la probabilité que le vrai Sharpe dépasse 1 annualisé ([lire le PSR](../../../../docs/qc/qc-comparative-backtests.md#lire-le-psr)) : ce chiffre ne teste pas un Sharpe nul. Un ancien relevé distinct du 6 août 2026 comptait 2 238 ordres, 16,91 % de croissance et 34,50 % de recul au lieu des 2 225 ordres de la première ligne. L’origine de cet écart reste indéterminée. Ces mesures ont été encadrées par sept prédictions [fixées avant les backtests](https://github.com/jsboige/CoursIA/issues/20388#issuecomment-6200954314), toutes tenues.

</details>

### Quand commence réellement le mois ?

Une annonce de dividende, par exemple sur IEF, peut arriver seule à minuit. Il suffit que le programme y enregistre le changement de mois pour que la première clôture soit ignorée. Dans les deux versions, au moins une barre de l’univers doit désormais accompagner la décision (correctif [#20264](https://github.com/jsboige/CoursIA/issues/20264)). Le programme autonome envoie ses ordres à la première clôture mensuelle, en général à 16 h à New York, pour l’ouverture suivante.

Les 3 juillet 2017 et 2023, cette clôture tombait à 13 h. L’historique demandé à cette heure revenait amputé d’environ 21 barres. Les cinq titres étaient alors écartés. Le programme demande désormais le double de l’historique et garde les cours récents. En 2017, seules les quantités de QQQ et SPY changent. En 2023, l’or est vendu un mois plus tôt au profit de ces deux fonds.

<details>
<summary>Retrouver les mesures des tranches de minuit et des demi-séances</summary>

Avant la [garde de présence d’une barre](https://github.com/jsboige/CoursIA/issues/20264#issuecomment-6115262186), 109 des 120 décisions mensuelles tombaient à minuit. Plusieurs ordres peuvent provenir d’une même décision.

| Fenêtre | Variante | Ordres de minuit | Sharpe | CAGR | Recul maximal | Ordres | Backtest |
|---|---|---|---|---|---|---|---|
| 2015-01-01 → 2024-12-31 (codée) | avant | 210 (101 jours) | 0,339 | 8,08 % | 23,6 % | 233 | `a09a48809bcb4dc878e84f511dc00d65` |
| | après | 0 | 0,441 | 9,96 % | 21,4 % | 234 | `b2ff070974e440f64029c69473bb7af7` |
| 2025-01-01 → 2026-07-10 (hors échantillon) | avant | 38 (17 jours) | 1,094 | 28,02 % | 14,1 % | 42 | `a5a68f401f9cca13dda2a39dfd02d416` |
| | après | 0 | 1,203 | 30,23 % | 14,0 % | 42 | `bbf5126ce1eac446800cedc56c04f546` |

La [demande d’historique doublée](https://github.com/jsboige/CoursIA/issues/20286#issuecomment-6131650205) reprend la configuration corrigée du tableau précédent. Les ordres restent identiques jusqu’au 30 juin 2017. Le gain de 0,005 de Sharpe QC reste sous le seuil de 0,05 prévu pour le contrôle. Aucun premier jour de mois écourté ne figure dans les 19 mois suivants. Les quatre prédictions du contrôle tiennent : les deux lundis de juillet ont leur ligne `REBAL` après correction, et ce sont les seules dates ajoutées ; hors échantillon, le résultat est identique au centime, mêmes ordres et mêmes statistiques. Le protocole et les prédictions de chacune des deux mesures ont été fixés avant les backtests.

Ces chiffres portent sur la variante autonome. Ils ne sont pas un verdict de stratégie : ce sont deux défauts corrigés, mesurés sur des fenêtres déjà vues. La variante Framework (`alpha_model.py`) a reçu les deux mêmes correctifs dans #20388, mesurés avec celui des insights `FLAT` dans le tableau du haut. Hors échantillon, la règle fixée d’avance ne donne pas de dégradation.

| Fenêtre | Variante | Mois rééquilibrés | Sharpe | CAGR | Recul maximal | Ordres | Backtest |
|---|---|---|---|---|---|---|---|
| 2015-01-01 → 2024-12-31 (codée) | avant | 118 / 120 | 0,441 | 9,96 % | 21,4 % | 234 | `b2ff070974e440f64029c69473bb7af7` |
| | après | 120 / 120 | 0,446 | 10,05 % | 21,4 % | 239 | `a32a1a24f317c96e5d0fe2bbb00ca583` |
| 2025-01-01 → 2026-07-10 (hors échantillon) | avant | 19 / 19 | 1,203 | 30,23 % | 14,0 % | 42 | `bbf5126ce1eac446800cedc56c04f546` |
| | après | 19 / 19 | 1,203 | 30,23 % | 14,0 % | 42 | `91eae7e7741ff46af96b5cd83dbccc5a` |

</details>

## Mesures — que vaut la sélection ?

Le protocole compare le programme autonome à SPY et à un portefeuille de 60 % SPY et 40 % BND. Il a été écrit dans #21669 avant le premier backtest, sur le modèle de #21329 et #21594. La trace `shadow` enregistre à chaque ouverture de SPY la valeur du compte, répartie sur `e0` à `e4`. Les Sharpe sont recalculés à taux nul sur ces séries.

| Fenêtre | Séances | Sharpe stratégie (taux nul) | SPY détenu (taux nul) | 60/40 (taux nul) | p Holm (LW, SPY / 60/40) | Verdict |
|---|---|---|---|---|---|---|
| Codée, 2015-01-02 → 2024-12-31 | 2516 | 0,730 | 0,786 | 0,802 | 1,0 / 1,0 | **NO BEATS** |
| Hors échantillon, 2025-01-02 → 2026-07-22 | 388 | 1,558 | 1,063 | 1,180 | 1,0 / 1,0 | **INCONCLUSIVE** |

Le premier verdict découle du seul classement sous SPY. La deuxième période renverse cet ordre, mais ses 388 séances ne suffisent pas à établir l’avantage. Demandée jusqu’au 20 octobre 2026, la simulation s’arrête le 22 juillet : les nœuds QC utilisés coupent les backtests environ 90 jours avant la date du jour. Aucun paramètre n’a été réglé sur cette période. Les comparaisons mécaniques précédentes s’arrêtent, elles, le 10 juillet.

Le portefeuille `ew5` sert à isoler l’intérêt de la sélection dans le même univers. Sur la décennie, son Sharpe à taux nul atteint 0,957 contre 0,730 pour la rotation. Selon la règle écrite avant la mesure, un Sharpe inférieur à celui de `ew5` suffit à conclure que la sélection n’ajoute rien de mesurable. Ensuite, les deux résultats sont presque confondus (1,550 et 1,558). L’apport de la concentration reste indémontré.

<details>
<summary>Examiner les incertitudes, les expositions et les séries du moteur</summary>

Les [tests](../Paradox46Benchmarks/significance.py) portent sur l’écart de Sharpe (LW), un rééchantillonnage stationnaire et l’écart de moyennes corrigé de la dépendance temporelle. La correction de Holm regroupe six tests par fenêtre et trois autres séparément pour `ew5`. `BEATS` demande deux écarts positifs avec p corrigée LW inférieure à 0,05. Le protocole réserve `NO BEATS` au passage sous SPY et classe les autres situations `INCONCLUSIVE`.

Sur 2015–2024, les probabilités brutes face à SPY et au 60/40 valent 0,77 et 0,72. Les intervalles à 95 % vont de −0,45 à +0,28 et de −0,48 à +0,28. Ensuite, ces probabilités valent 0,49 et 0,60, avec un intervalle de −1,05 à +1,88 face à SPY. Contre `ew5`, l’écart de −0,227 donne un intervalle de −0,60 à +0,11 et une p corrigée de 0,631. Sur la seconde fenêtre, l’écart de +0,008 donne 1,0.

Le moteur calcule pour sa part les statistiques suivantes avec son taux sans risque et ses propres observations. Leurs Sharpe ne se comparent pas à ceux du tableau de verdict : le moteur retranche un taux sans risque non nul et part de ses propres séries quotidiennes, alors que le protocole prend un taux nul sur la valeur du portefeuille à l’ouverture. Le verdict se lit sur le premier tableau.

| Fenêtre | Mode | Sharpe QC (taux de QC, autre échelle) | CAGR | Pire baisse | Écart-type annuel | Ordres | Backtest |
|---|---|---|---|---|---|---|---|
| Codée | stratégie | 0,446 | 10,05 % | 21,4 % | 0,122 | 239 | `2bb5cfd719626bf4252a4833f4feaf96` |
| Codée | SPY détenu | 0,533 | 12,97 % | 33,7 % | 0,146 | 1 | `4435593eb600049559cad42ed343f1c7` |
| Codée | 60/40 | 0,442 | 8,41 % | 21,7 % | 0,090 | 201 | `20df703f10f503d24122776e7c609ede` |
| Codée | cinq titres à poids égal | 0,569 | 9,85 % | 19,3 % | 0,087 | 413 | `31518a3b58f0320aa90e08676b4cc037` |
| Hors échantillon | stratégie | 1,103 | 27,96 % | 14,0 % | 0,142 | 42 | `60c267120580e1ad4bdf04cf86bc46b4` |
| Hors échantillon | SPY détenu | 0,646 | 18,37 % | 18,7 % | 0,145 | 2 | `9d779079ddb90e09ca96bce567b16c38` |
| Hors échantillon | 60/40 | 0,546 | 12,68 % | 11,2 % | 0,089 | 30 | `5976aca33047764d68a33189a99e2538` |
| Hors échantillon | cinq titres à poids égal | 0,899 | 17,47 % | 8,8 % | 0,090 | 70 | `b167db74c6736815fbcf55c6b44ff73d` |

La stratégie reste liquide du 2 mars au 4 avril 2023. Après la fenêtre codée, elle ne l’est que les tout premiers jours, avant le premier remplissage. Son exposition brute culmine à 1,0089 en janvier 2019 et dépasse un sur 182 des 3 654 points du graphique. Dans la fenêtre suivante, le maximum atteint 1,0006 en avril 2025, avec 30 dépassements sur 569 points. Le contrôle d’innocuité est tenu : l’ajout des témoins au projet 38183910 reproduit les 239 ordres et 27 statistiques du contrôle 38183905 (`b91de30a86a6396f2782b7e56a86a0ea`), sans écart de date, de symbole ni de quantité. Les ordres de la stratégie sont soumis à la clôture de la première séance du mois : 16 h, heure de New York, et 13 h les deux jours de demi-séance (3 juillet 2017 et 3 juillet 2023, cf. #20286). Lean les passe en ordres au marché à l’ouverture, remplis à la séance suivante ; aucun n’est passé à minuit.

</details>

## Exécution et portée du carnet

Après la [configuration de LEAN](../../GETTING-STARTED.md), lancez la version autonome depuis la racine du dépôt.

```bash
lean backtest "MyIA.AI.Notebooks/QuantConnect/projects/DualMomentumNoTLT"
```

| Paramètre | Valeurs | Défaut | Rôle |
|---|---|---|---|
| `mode` | `strategy`, `spy`, `6040`, `ew5` | `strategy` | `strategy` garde la décision du code · `spy` détient SPY à 100 % · `6040` détient SPY à 60 % et BND à 40 % · `ew5` détient les cinq titres de l'univers à poids égal. Les références sont rééquilibrées au début de chaque mois, une minute après l'ouverture |
| `start_date` | date `%Y%m%d` | 20150101 | début de la fenêtre |
| `end_date` | date `%Y%m%d` | 20241231 | fin de la fenêtre |

En mode référence, `on_data` sort aussitôt : la stratégie ne décide rien. BND n’est abonné qu’en mode `6040`. Les quatre modes tracent chaque jour la valeur du portefeuille à l’ouverture de SPY (graphique `shadow`, séries `e0` à `e4`).

Pour le Framework, copiez `main_framework.py` sous le nom `main.py` à côté de `alpha_model.py` dans un projet distinct. Vérifiez la [configuration](config_framework.json) et le contenu du projet avant de comparer les résultats. Le projet historique `31244186` désignait une version antérieure à la correction.

Dans [quantbook.ipynb](quantbook.ipynb), les 7 741 observations chargées donnent 3 717 dates communes du 23 mars 2011 au 31 décembre 2025 pour **QQQ et SPY seulement**. Les cinq derniers scores affichés sont tous nuls. Le carnet rapporte un Sharpe de 0,499, une croissance de 10,2 % et un recul de 30,9 %. La sélection y utilise la clôture du jour et reçoit immédiatement le rendement de ce jour. Il faut donc décaler les poids avant d’évaluer la règle à l’ouverture suivante et vérifier la présence des trois fonds absents avant toute comparaison avec le portefeuille complet.

## Concepts enseignés

- **Rotation contre bascule défensive** : comparer le recul de 21,5 % de cette stratégie, en rotation pure, à celui du Trend-Following (15 %, avec bascule vers un refuge explicite en régime baissier) isole la valeur de l’overlay défensif.
- **Compromis du diversifiant** : un même actif, ici TLT, peut nuire dans un régime (hausses de taux) et servir de refuge dans un autre (flight-to-quality). Retirer un diversifiant est un pari sur le régime futur.
- **Ratio de Sharpe probabiliste** : la probabilité que le vrai Sharpe dépasse 1, et non zéro (1,4 % ici). Un Sharpe positif ne prouve pas à lui seul une compétence.

## Références

*Dual Momentum Investing* (2014) expose le principe des deux filtres. [La figure d’analyse](dual_momentum_notl_analysis.png), [la version anglaise](README.en.md) et [l’index des projets](../README.md) complètent la lecture.
