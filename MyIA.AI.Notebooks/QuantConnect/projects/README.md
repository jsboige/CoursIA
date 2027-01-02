# Projets QuantConnect — Du signal à la position

[↑ QuantConnect](../README.md) · [Visite guidée](../QUICK_TOUR.md) · [Première simulation](../GETTING-STARTED.md)

Deux stratégies se partagent un portefeuille de 100 000 dollars. La première dispose de 60 000 dollars et les répartit également entre un fonds d’actions américaines, SPY, et un fonds obligataire, IEF. La seconde consacre 70 % de ses 40 000 dollars à SPY et le reste à QQQ. **Combien devrait-on retrouver sur la ligne SPY ?**

Dans [SharedPCM](SharedPCM/README.md), avec `additive=True`, le programme retrouve les deux prévisions encore actives sur SPY. La cible vaut 30 000 + 28 000, soit **58 000 dollars**. Avec `additive=False`, il s’en tient aux instructions que lui transmet LEAN. Si celles-ci comprennent les demandes sur IEF et QQQ mais seulement la seconde demande sur SPY, la première stratégie réserve tout son budget à IEF. La cible sur SPY tombe à **28 000 dollars**. Dans les deux cas, les cibles totalisent 100 % du capital.

En regardant seulement le total, on passerait à côté de la différence. Elle devient évidente dès qu’on demande **qui a choisi le titre, à quelle date et pour quel montant**. Les projets de ce répertoire permettent de suivre ces décisions dans un carnet de recherche, de les traduire en ordres dans le simulateur LEAN et d’évaluer ce qu’elles changent face à une règle plus simple.

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture).

- **Pour découvrir le sujet**, refaites la première ligne du [parcours](#parcours-principal--de-la-découverte-à-lexpérimentation) avec une calculatrice. Les guides et les sorties enregistrées suffisent.
- **Pour préparer une séance de travaux pratiques**, partez d’une question dans les [approfondissements](#approfondissements--licence-et-master). Dépliez le tableau correspondant. Chaque ligne mène au guide du projet et aux fichiers utiles pour reprendre le calcul.
- **Pour reproduire une expérience**, vérifiez [les prérequis](#installation-et-prérequis), puis choisissez [ce qui doit rester fixe](#pour-aller-plus-loin--recherche) avant de modifier le programme.

## Parcours principal — De la découverte à l’expérimentation

| # | Notebook ou série | Ce qu'on y apprend | Public | Pour approfondir |
|---|---|---|---|---|
| 1 | [Actions et obligations](ThreeZone781Benchmarks/README.md) | Retrouver la vente d’actions qu’impose le retour aux poids de départ, même sans signal de baisse. | Découverte | [Choisir un témoin](#choisir-un-témoin) |
| 2 | [Deux moyennes sur SPY](EMA-Cross-Index/README.md) | Distinguer le jour où la moyenne rapide repasse au-dessus de la lente du jour où le programme peut racheter. | Découverte | [Suivre une tendance](#suivre-une-tendance) |
| 3 | [Bitcoin ou ether](BTC-ETH-Rotation/README.md) | Comprendre comment une devise peut gagner le classement tout en perdant de la valeur. | Licence | [Changer de portefeuille](#changer-de-portefeuille) |
| 4 | [Un titre, deux budgets](Framework_Composite_MomentumRegime/README.md) | Additionner les parts de SPY avant de transmettre une cible unique au simulateur. | Licence | [Combiner les stratégies](#combiner-les-stratégies) |
| 5 | [Un plafond commun](RiskKernel/README.md) | Réduire les montants demandés sans changer leur rapport, puis suivre les ventes de protection. | Licence | [Limiter le risque](#limiter-le-risque) |
| 6 | [Le choix des secteurs](Sector-ML-Classification/README.md) | Écarter de l’apprentissage les exemples dont la réponse arrive après la date de décision. | Master | [Dater la décision](#dater-la-décision) |
| 7 | [La clôture de demain](DL-LSTM/README.md) | Comparer les erreurs d’un réseau à celles de la dernière clôture connue et repérer celles qui provoquent un ordre. | Master | [Prévoir une séquence](#prévoir-une-séquence) |
| 8 | [Le portefeuille hybride](Portfolio-IBKR-Coinbase-Hybrid/README.md) | Retrouver ce que plusieurs stratégies apparemment distinctes ont en commun une fois les positions additionnées. | Master | [Répéter un rééquilibrage](Portfolio-IBKR-Coinbase-Hybrid/paper_harness/README.md) |

<a id="livrables-en-attente-de-classement-présents-sur-disque-non-encore-départis-par-robustesse" name="livrables-en-attente-de-classement-présents-sur-disque-non-encore-départis-par-robustesse"></a>

## Approfondissements — Licence et master

Les tableaux réunissent les projets par question, y compris les études pour lesquelles la comparaison reste ouverte. **Étude** renvoie au carnet de recherche, **QuantBook** au carnet qui utilise l’environnement de données de QuantConnect. La colonne **Code** mène au point d’entrée ou au module partagé. Un tiret indique qu’aucun fichier de ce type n’est proposé ici.

Pour retrouver une expérience, partez de ce que vous voulez faire varier.

- **Les données** — [calendrier](#dater-la-décision), [univers de titres](#reconstituer-un-univers), [publications](#lire-une-publication).
- **La décision** — [tendance](#suivre-une-tendance), [classement](#classer-les-candidats), [rotation](#changer-de-portefeuille), [rebond](#chercher-un-rebond), [régime](#changer-de-régime).
- **Le portefeuille** — [témoins](#choisir-un-témoin), [budgets](#combiner-les-stratégies), [risque](#limiter-le-risque), [options](#protéger-une-position), [contrats à terme](#dimensionner-un-contrat).
- **Le modèle** — [sélection](#apprendre-à-sélectionner), [séquences](#prévoir-une-séquence), [apprentissage par renforcement](#apprendre-à-décider).

### Choisir un témoin

Revenir à 60 % d’actions après une hausse oblige à en vendre. On peut calculer cette vente sur le papier ou demander au simulateur de la passer. Le relevé du compte permet alors de savoir à quel prix elle a eu lieu et combien elle a coûté. Dans [FourSleeve774Benchmarks](FourSleeve774Benchmarks/main.py), commencez par le mode `spy`, puis remplacez-le par `6040`. Vérifiez le fonds obligataire retenu. Ici, les 40 % vont à IEF. D’autres projets les confient à BND.

<details>
<summary>Distinguer ce que le modèle demande de ce que le compte détient</summary>

| Guide du projet | Expérience à refaire | Carnet | Code |
|---|---|---|---|
| [ThreeZone781Benchmarks](ThreeZone781Benchmarks/README.md) | Faire gagner 10 % à la part en actions d’un portefeuille de 100 000 dollars investi à 60/40. Retrouver la vente de 2 400 dollars. | — | [Python](ThreeZone781Benchmarks/main.py) |
| [AllWeather](AllWeather/README.md) | Retrouver dans le code la répartition 30/30/30/10, puis distinguer la révision trimestrielle du contrôle mensuel de dérive. | [QuantBook](AllWeather/quantbook.ipynb) · [Étude](AllWeather/research.ipynb) | [Python](AllWeather/main.py) |
| [ThreeZone781Correlation](ThreeZone781Correlation/README.md) | Expliquer le double coefficient de 0,7395 en comparant les poids hebdomadaires des paniers théoriques. | — | [Python](ThreeZone781Correlation/main.py) |
| [Paradox46Benchmarks](Paradox46Benchmarks/README.md) | Retirer la valeur du mardi d’une des deux courbes. Pourquoi la comparaison des rendements quotidiens échoue-t-elle malgré des soldes finaux identiques ? | — | [Python](Paradox46Benchmarks/main.py) |
| [Paradox46Correlation](Paradox46Correlation/README.md) | À cheval sur deux mois, retrouver la baisse fictive de 2,91 % en suivant le budget affecté à chaque fonds du panier. | — | [Python](Paradox46Correlation/main.py) |
| [Alpha-Correlation-Analysis](Alpha-Correlation-Analysis/README.md) | Rechercher pourquoi la paire la moins corrélée obtient le meilleur Sharpe combiné et seulement le troisième rang. | [QuantBook](Alpha-Correlation-Analysis/quantbook.ipynb) | — |

</details>

### Dater la décision

Un ordre à la clôture peut devoir partir vingt minutes avant que le cours de clôture soit connu. L’apprentissage pose la même difficulté avec un délai plus long. Dans le [carnet de sélection sectorielle](Sector-ML-Classification/research.ipynb), la réponse arrive vingt séances après l’observation. À la fin de 2022, retirer les 220 exemples dont la réponse empiète sur 2023 change la sélection de huit mois sur les trente-six du test. Le programme LEAN du même dossier travaille sur dix séances. Il faut donc refaire le calendrier en changeant de fichier.

<details>
<summary>Examiner les calendriers et les coûts d’attente</summary>

| Guide du projet | Expérience à refaire | Carnet | Code |
|---|---|---|---|
| [OpeningRangeBreakout](OpeningRangeBreakout/README.md) | Comparer les volumes des cinq premières minutes à ceux des ouvertures précédentes. À quel instant la sélection devient-elle possible ? | — | [Python](OpeningRangeBreakout/main.py) |
| [OvernightAnomaly-QC](OvernightAnomaly-QC/README.md) | Séparer le rendement de clôture à ouverture de celui de la séance suivante. Imputer les frais à chaque aller-retour. | [Étude](OvernightAnomaly-QC/research.ipynb) | [Python](OvernightAnomaly-QC/main.py) |
| [TurnOfMonth](TurnOfMonth/README.md) | Compter les jours civils et les séances de bourse autour d’une fin de mois qui tombe le week-end. Comparer les dates d’entrée. | [QuantBook](TurnOfMonth/quantbook.ipynb) · [Étude](TurnOfMonth/research.ipynb) | [Python](TurnOfMonth/main.py) |
| [HalloweenIndicator-QC](HalloweenIndicator-QC/README.md) | Dater les sorties de mai et les retours de novembre, puis comparer les deux semestres à la détention continue de SPY. | — | [Python](HalloweenIndicator-QC/main.py) |
| [BitcoinRegimeGate-QC](BitcoinRegimeGate-QC/README.md) | Attribuer les rendements entre la décision du lundi et l’achat différé du mercredi. | — | [Python](BitcoinRegimeGate-QC/main.py) |
| [Cloud-RiskParity-Composite](Cloud-RiskParity-Composite/README.md) | Rejouer le choix du fonds EEM avec les prix disponibles à l’avis de dividende, puis à la clôture. | — | [Python](Cloud-RiskParity-Composite/main.py) |
| [Crypto-MultiCanal](Crypto-MultiCanal/README.md) | Dater le creux et le rebond qui permet de le confirmer. Refaire le tracé en arrêtant la série la veille. | [QuantBook](Crypto-MultiCanal/quantbook.ipynb) · [Étude](Crypto-MultiCanal/research.ipynb) | [Python](Crypto-MultiCanal/main.py) |
| [Sector-ML-Classification](Sector-ML-Classification/README.md) | Retirer les exemples dont la réponse à vingt séances empiète sur le test. Retrouver les huit sélections mensuelles qui changent. | [Étude](Sector-ML-Classification/research.ipynb) | [Python](Sector-ML-Classification/main.py) |
| [TradingCosts-Optimization](TradingCosts-Optimization/README.md) | Comparer une sortie horaire sur BTCUSDC à une sortie différée par l’arbre de régression. Relever les frais et le glissement de prix. | — | [Python](TradingCosts-Optimization/main.py) |

</details>

### Suivre une tendance

Sur un graphique de prix, le croisement de deux moyennes occupe un instant. L’inégalité entre ces moyennes peut durer des semaines. Si une vente de protection intervient entre les deux croisements, une règle fondée sur l’inégalité peut racheter dès la séance suivante. Cherchez d’abord ce qui l’en empêche.

<details>
<summary>Comparer les règles de sortie et de retour</summary>

| Guide du projet | Expérience à refaire | Carnet | Code |
|---|---|---|---|
| [EMA-Cross-Index](EMA-Cross-Index/README.md) | Comparer le premier retour possible sur SPY après les trois jours d’attente au retour immédiat autorisé sur le bitcoin. | [QuantBook](EMA-Cross-Index/quantbook.ipynb) · [Étude](EMA-Cross-Index/research.ipynb) | [Python](EMA-Cross-Index/main.py) |
| [EMA-Cross-Crypto](EMA-Cross-Crypto/README.md) | Rejouer les cours 100, 120, 108, 109. La clôture à 108 déclenche une demande de liquidation. Quelle condition permet de racheter dès le lendemain ? | [QuantBook](EMA-Cross-Crypto/quantbook.ipynb) · [Étude](EMA-Cross-Crypto/research.ipynb) | [Python](EMA-Cross-Crypto/main.py) |
| [Multi-Layer-EMA](Multi-Layer-EMA/README.md) | Suivre une position qui franchit son seuil de vente le jour où la volatilité interdit les achats. Le programme examine-t-il encore le stop ? | [QuantBook](Multi-Layer-EMA/quantbook.ipynb) · [Étude](Multi-Layer-EMA/research.ipynb) | [Python](Multi-Layer-EMA/main.py) |
| [CSharp-BTC-EMA-Cross](CSharp-BTC-EMA-Cross/README.md) | Chercher les croisements de moyennes à 18 et 23 jours que la marge de 0,1 % laisse passer sans ordre. | [Sensibilité](CSharp-BTC-EMA-Cross/QCProjet-01-Research-Robustness-Python.ipynb) | [C#](CSharp-BTC-EMA-Cross/Main.cs) |
| [CSharp-BTC-MACD-ADX](CSharp-BTC-MACD-ADX/README.md) | Combiner MACD et percentiles de l’ADX, puis mesurer l’effet d’une date de fin qui change entre deux essais. | [Étude](CSharp-BTC-MACD-ADX/Research.ipynb) · [Sensibilité](CSharp-BTC-MACD-ADX/QCProjet-01-Research-Robustness-Python.ipynb) | [C#](CSharp-BTC-MACD-ADX/Main.cs) |
| [CSharp-CTG-Momentum](CSharp-CTG-Momentum/README.md) | Suivre les indicateurs personnalisés jusqu’à la taille de position et comparer les univers d’actions. | [Sensibilité](CSharp-CTG-Momentum/QCProjet-01-Research-Robustness-Python.ipynb) | [C#](CSharp-CTG-Momentum/Main.cs) |
| [EMA-Cross-Stocks](EMA-Cross-Stocks/README.md) | Remplacer les cinq actions fixes par les grandes capitalisations connues chaque mois pour mesurer ce que la liste initiale devait au recul. | [QuantBook](EMA-Cross-Stocks/quantbook.ipynb) | [Python](EMA-Cross-Stocks/main.py) |
| [EMA-Cross-Alpha](EMA-Cross-Alpha/README.md) | Expliquer pourquoi le poids d’AAPL double quand seule la prévision sur MSFT change. | [QuantBook](EMA-Cross-Alpha/quantbook.ipynb) | [Python](EMA-Cross-Alpha/main.py) |
| [TrendStocksLite](TrendStocksLite/README.md) | Faire passer une seule action à travers les deux filtres, puis comparer la cible à l’exposition effectivement observée. | [Étude](TrendStocksLite/research.ipynb) | [Python](TrendStocksLite/main.py) |
| [TrendStocks-Alpha](TrendStocks-Alpha/README.md) | Retirer les filtres et conserver les quinze actions à parts égales. Que reste-t-il du gain observé face à SPY ? | [QuantBook](TrendStocks-Alpha/quantbook.ipynb) | [Python](TrendStocks-Alpha/main.py) |
| [IchimokuEnergySector-QC](IchimokuEnergySector-QC/README.md) | Reconstituer le franchissement du nuage Ichimoku et mesurer ce que le portage ajoute à la détention du fonds sectoriel XLE. | — | [Python](IchimokuEnergySector-QC/main.py) |
| [FuturesTrend](FuturesTrend/README.md) | Suivre la sortie d’un canal de Donchian sur les six ETF du programme et tenir compte des ordres en attente avant de réajuster la cible. | [QuantBook](FuturesTrend/quantbook.ipynb) · [Étude](FuturesTrend/research.ipynb) | [Python](FuturesTrend/main.py) |

</details>

### Classer les candidats

Le momentum mesure la progression passée d’un cours. Pour classer deux fonds, on peut diviser cette progression par la volatilité, une mesure de la dispersion des rendements. Un gain de 6 % pour une volatilité de 2 % donne 3. Un gain de 4 % pour 1 % donne 4. Le deuxième fonds passe devant. Il reste à décider combien lui confier.

<details>
<summary>Mesurer le mouvement qui donne le premier rang</summary>

| Guide du projet | Expérience à refaire | Carnet | Code |
|---|---|---|---|
| [BTC-ETH-Rotation](BTC-ETH-Rotation/README.md) | Identifier le gagnant d’une comparaison sur 28 barres quand les deux cours baissent. | — | [Python](BTC-ETH-Rotation/main.py) |
| [Crypto-Momentum-TopN](Crypto-Momentum-TopN/README.md) | Appliquer le filtre de hausse après le classement et calculer la part restée en dollars pour chaque place libre. | — | [Python](Crypto-Momentum-TopN/main.py) |
| [ForexCarry](ForexCarry/README.md) | Inverser le signal sur USDJPY pour classer le yen face au dollar. Le programme mesure le momentum corrigé du risque. | [QuantBook](ForexCarry/quantbook.ipynb) · [Étude](ForexCarry/research.ipynb) | [Python](ForexCarry/main.py) |
| [FiftyTwoWeekHigh-QC](FiftyTwoWeekHigh-QC/README.md) | Comparer les titres proches de leur plus haut sur un an au même univers à poids égaux pour isoler l’effet du classement. | — | [Python](FiftyTwoWeekHigh-QC/main.py) |
| [MultiHorizonMomentum676](MultiHorizonMomentum676/README.md) | Modifier la clôture d’hier. Les cinq rendements ignorent les 21 dernières séances, mais la volatilité qui fixe les poids les inclut. | — | [Python](MultiHorizonMomentum676/main.py) |
| [Paradox46VolScaledMomentum](Paradox46VolScaledMomentum/README.md) | Diviser la hausse par la volatilité, puis appliquer la pénalité du RSI. Quel calcul choisit le gagnant et lequel fixe la taille de l’ordre ? | — | [Python](Paradox46VolScaledMomentum/main.py) |

</details>

### Changer de portefeuille

Le dernier candidat encore en hausse pourrait recevoir tout le capital. Dans [DualMomentum](DualMomentum/README.md), il en reçoit un quart. Un deuxième candidat se qualifie et les trois quarts jusque-là réservés au fonds obligataire BND quittent le refuge. Comparez les ordres juste avant et juste après le franchissement de ce seuil.

<details>
<summary>Chercher où va le capital en attente</summary>

| Guide du projet | Expérience à refaire | Carnet | Code |
|---|---|---|---|
| [DualMomentum](DualMomentum/README.md) | Faire franchir les deux seuils à un second fonds. Que deviennent les 75 % placés en BND quand un seul fonds passe ? | [QuantBook](DualMomentum/quantbook.ipynb) · [Étude](DualMomentum/research.ipynb) | [Python](DualMomentum/main.py) |
| [DualMomentumNoTLT](DualMomentumNoTLT/README.md) | Sur 2015–2024, chiffrer le surcroît de volatilité que coûtent les 0,20 point de rendement annuel gagnés en retenant deux fonds sur cinq. | [QuantBook](DualMomentumNoTLT/quantbook.ipynb) | [Python](DualMomentumNoTLT/main.py) |
| [Trend-Following](Trend-Following/README.md) | Distinguer le rôle de TLT dans le classement de celui de BND dans l’emploi du solde quand peu de fonds montent. | [QuantBook](Trend-Following/quantbook.ipynb) | [Python](Trend-Following/main.py) |
| [SectorMomentum](SectorMomentum/README.md) | Dater la sortie de SPY sur sa moyenne à 200 séances et le prochain choix mensuel entre actions, obligations et or. | [QuantBook](SectorMomentum/quantbook.ipynb) · [Étude](SectorMomentum/research.ipynb) | [Python](SectorMomentum/main.py) |
| [Cloud-SectorRotation-Momentum](Cloud-SectorRotation-Momentum/README.md) | Combiner tendance et variation à six mois, puis retrouver la destination du capital quand la sélection se vide. | — | [Python](Cloud-SectorRotation-Momentum/main.py) |
| [MomentumStrategy](MomentumStrategy/README.md) | Expliquer pourquoi deux premières séances de juillet écourtées privent la rotation sectorielle de son historique habituel. | [QuantBook](MomentumStrategy/quantbook.ipynb) · [Étude](MomentumStrategy/research.ipynb) | [Python](MomentumStrategy/main.py) |
| [ThreeZoneSPYDrawdownRotation](ThreeZoneSPYDrawdownRotation/README.md) | Faire reculer SPY de 500 à 465 dollars. Où va la moitié libérée si aucune action ne passe le filtre de dividende ? | — | [Python](ThreeZoneSPYDrawdownRotation/main.py) |
| [AssetClassMomentum-QC](AssetClassMomentum-QC/README.md) | Calculer l’exposition brute et l’exposition nette après l’ajout d’une position vendeuse aux quatre fonds détenus. | — | [Python](AssetClassMomentum-QC/main.py) |
| [LeveragedETFMomentum-QC](LeveragedETFMomentum-QC/README.md) | Rejouer le week-end du 13 mars 2020. Pourquoi la vente de TECL le lundi laisse-t-elle trop peu de marge pour acheter UVXY ? | — | [Python](LeveragedETFMomentum-QC/main.py) |

</details>

### Chercher un rebond

Acheter après un repli suppose de préciser vers quoi le prix devrait revenir et combien de temps on accepte d’attendre. Avec deux titres, la grandeur étudiée devient l’écart entre leurs cours après ajustement. Deux cours peuvent monter ensemble pendant des années tandis que cet écart continue de se creuser.

<details>
<summary>Passer du repli d’un cours au retour d’un écart</summary>

| Guide du projet | Expérience à refaire | Carnet | Code |
|---|---|---|---|
| [TrendFilteredMeanReversion](TrendFilteredMeanReversion/README.md) | Compter les jours passés en liquidités pour comprendre comment 59 gains sur 84 opérations peuvent laisser la stratégie loin derrière SPY. | [Étude](TrendFilteredMeanReversion/research.ipynb) | [Python](TrendFilteredMeanReversion/main.py) |
| [Cloud-MeanReversion-Sectors](Cloud-MeanReversion-Sectors/README.md) | Comparer le RSI seul, le filtre de tendance et le stop. Suivre une ligne qui sort et redevient éligible le même jour. | — | [Python](Cloud-MeanReversion-Sectors/main.py) |
| [MeanReversion](MeanReversion/README.md) | Rapprocher le registre des positions de la vente de 1 606 parts de XLF suivie du rachat de 21 parts. Où se crée l’écart ? | [QuantBook](MeanReversion/quantbook.ipynb) · [Étude](MeanReversion/research.ipynb) | [Python](MeanReversion/main.py) |
| [Crypto-ShortTermReversion](Crypto-ShortTermReversion/README.md) | Opposer la sortie sur reprise du RSI à la durée limite de détention, week-end compris. | — | [Python](Crypto-ShortTermReversion/main.py) |
| [PairsTrading](PairsTrading/README.md) | Étendre la période d’observation au-delà des années de réglage. La relation de long terme entre les deux titres subsiste-t-elle ? | [QuantBook](PairsTrading/quantbook.ipynb) · [Étude](PairsTrading/research.ipynb) | [Python](PairsTrading/main.py) |
| [ETF-Pairs](ETF-Pairs/README.md) | Examiner si l’écart entre deux fonds très corrélés revient assez régulièrement vers sa moyenne pour justifier une position. | [QuantBook](ETF-Pairs/quantbook.ipynb) | [Python](ETF-Pairs/main.py) |
| [ML-EnhancedPairs](ML-EnhancedPairs/README.md) | Retrouver la réponse déjà lisible dans les cours du jour qui permet à la forêt d’atteindre 99,4 % d’exactitude. | [QuantBook](ML-EnhancedPairs/quantbook.ipynb) | [Python](ML-EnhancedPairs/main.py) |
| [PCA-StatArbitrage](PCA-StatArbitrage/README.md) | Retirer les mouvements communs aux logarithmes des prix par analyse en composantes principales. Classer les écarts qui subsistent. | — | [Python](PCA-StatArbitrage/main.py) |

</details>

### Reconstituer un univers

Avant même de calculer un indicateur, il faut décider quelles actions ont le droit de concourir. Dans la [comparaison initiale de TrendWeather](TrendWeatherPointInTime/README.md), de janvier 2018 à septembre 2026, le ratio de Sharpe à taux nul atteint 1,22 sur la liste fixe et 1,05 quand on reconstitue la liste de chaque mois. La pire baisse passe aussi de 27,6 % à 24,3 %. Laquelle des deux listes aurait-on pu constituer en janvier 2018 ?

<details>
<summary>Séparer la sélection des titres de la pondération</summary>

| Guide du projet | Expérience à refaire | Carnet | Code |
|---|---|---|---|
| [TrendWeatherPointInTime](TrendWeatherPointInTime/README.md) | Retrouver le premier mois où NVDA entre dans la sélection reconstituée et le comparer à sa présence dès janvier 2018 sur la liste fixe. | — | [Python](TrendWeatherPointInTime/main.py) |
| [FamaFrench](FamaFrench/README.md) | Donner aux fonds VLUE et QUAL des scores de 0,3 et 0,1. Vérifier pourquoi le portefeuille peut se partager à parts égales. | [QuantBook](FamaFrench/quantbook.ipynb) · [Étude](FamaFrench/research.ipynb) | [Python](FamaFrench/main.py) |
| [Clustering-Fundamentals-ML](Clustering-Fundamentals-ML/README.md) | Suivre la normalisation des ratios financiers et leur agrégation dans le score de sélection. | — | [Python](Clustering-Fundamentals-ML/main.py) |
| [PuppiesOfTheDow-QC](PuppiesOfTheDow-QC/README.md) | Remplacer `total_yield` par le rendement du dividende. Quels titres changent de rang avant la sélection des cinq cours les plus bas ? | — | [Python](PuppiesOfTheDow-QC/main.py) |
| [Dividend-Harvesting-ML](Dividend-Harvesting-ML/README.md) | Relier la prévision de l’arbre de régression au poids du titre et à la date où le dividende devient observable. | — | [Python](Dividend-Harvesting-ML/main.py) |
| [HighBookToMarketFScore-QC](HighBookToMarketFScore-QC/README.md) | Comparer la sélection à score de qualité élevé sur la fenêtre de la fiche puis sur huit ans en gardant la même version du programme. | — | [Python](HighBookToMarketFScore-QC/main.py) |
| [InvestmentPayoff-MidCaps](InvestmentPayoff-MidCaps/README.md) | Distinguer les entreprises qui investissent beaucoup de celles qui en tirent déjà un bénéfice. Retirer les cinq premiers contributeurs au résultat. | — | [Python](InvestmentPayoff-MidCaps/main.py) |
| [ShortUnprofitableIntl-QC](ShortUnprofitableIntl-QC/README.md) | Décomposer le résultat entre les ventes à découvert de titres étrangers et la position acheteuse sur SPY. Quelle exposition subsiste ? | — | [Python](ShortUnprofitableIntl-QC/main.py) |
| [CAPMAlphaRankingDow30-QC](CAPMAlphaRankingDow30-QC/README.md) | Inverser le sens de la régression entre une action et SPY, puis comparer les deux titres retenus. | — | [Python](CAPMAlphaRankingDow30-QC/main.py) |
| [LowBeta-Industries-QC](LowBeta-Industries-QC/README.md) | Rapprocher le bêta de 0,76 et le recul maximal de 36 %. Quelle mesure traduit la perte subie depuis un sommet ? | — | [Python](LowBeta-Industries-QC/main.py) |
| [MAXEffect-VIXLeverage-QC](MAXEffect-VIXLeverage-QC/README.md) | Retirer le levier piloté par le VIX pour mesurer séparément l’apport du classement selon les plus fortes hausses quotidiennes. | — | [Python](MAXEffect-VIXLeverage-QC/main.py) |

</details>

### Lire une publication

Une entreprise annonce une opération, le fournisseur la publie et la stratégie reçoit un avis. Ces dates peuvent différer. Commencez par retrouver la donnée que lit le programme. Dans certains projets, le nom du phénomène étudié désigne une hypothèse que l’on approche à l’aide des seuls cours.

<details>
<summary>Remonter du signal à la source de l’information</summary>

| Guide du projet | Expérience à refaire | Carnet | Code |
|---|---|---|---|
| [Congress-Trades-Copy](Congress-Trades-Copy/README.md) | Dater la publication des achats et vérifier l’accès aux données avant d’interpréter un univers vide. | [Étude](Congress-Trades-Copy/research.ipynb) | [Python](Congress-Trades-Copy/main.py) |
| [Positive-Negative-Splits-ML](Positive-Negative-Splits-ML/README.md) | Repérer l’avis de division d’une action et la date de sortie prévue. Vérifier sur quels cours la régression apprend le rendement. | — | [Python](Positive-Negative-Splits-ML/main.py) |
| [SplitEventsLongOnly](SplitEventsLongOnly/README.md) | Désactiver les ventes à découvert et examiner les cours de part et d’autre d’un regroupement de titres. | — | [Python](SplitEventsLongOnly/main.py) |
| [CausalEventAlpha](CausalEventAlpha/README.md) | Examiner ce que mesure le programme lorsqu’il assimile une avance de plus de deux points sur le marché à une surprise de résultats. | — | [Python](CausalEventAlpha/main.py) |
| [Filing-Language-Stability](Filing-Language-Stability/README.md) | Dater les rapports financiers accessibles au modèle. Une sélection vide peut signaler une source de textes inaccessible. | [Étude](Filing-Language-Stability/research.ipynb) | [Python](Filing-Language-Stability/main.py) |
| [ML-TextClassification](ML-TextClassification/README.md) | Ouvrir la fonction `GetSentimentFeatures` du programme et repérer ce qui vient des prix et des volumes. Où interviennent les textes ? | [QuantBook](ML-TextClassification/quantbook.ipynb) | [Python](ML-TextClassification/main.py) |
| [ML-LLM-Summarization](ML-LLM-Summarization/README.md) | Comparer le nombre demandé au modèle de langue à la note que la règle par mots-clés tire du même article. | — | [Python](ML-LLM-Summarization/main.py) |
| [ML-FinBERT-Sentiment](ML-FinBERT-Sentiment/README.md) | Compter les textes classés neutres par FinBERT avant et après réentraînement, puis suivre la pondération des articles récents. | [Étude](ML-FinBERT-Sentiment/research.ipynb) | [Python](ML-FinBERT-Sentiment/main.py) |

</details>

### Combiner les stratégies

Une poche est la part du capital confiée à une stratégie. Pour refaire l’expérience d’ouverture, suivez le couple formé par le nom du modèle et le symbole du titre dans [le module de répartition](SharedPCM/pouches_pcm.py). Avec `additive=True`, une nouvelle prévision sur SPY remplace celle du même modèle. Celle de l’autre modèle continue de compter tant qu’elle reste active.

<details>
<summary>Suivre le budget de chaque modèle</summary>

| Guide du projet | Expérience à refaire | Carnet | Code |
|---|---|---|---|
| [SharedPCM](SharedPCM/README.md) | Conserver la provenance des deux demandes sur SPY. Quand la première change, quelle contribution faut-il remplacer ? | — | [Module](SharedPCM/pouches_pcm.py) |
| [Framework_Composite_<wbr>MomentumRegime](Framework_Composite_MomentumRegime/README.md) | Reconstituer la cible de 88 000 dollars sur SPY en ajoutant aux 60 000 de la première poche 70 % du budget de 40 000 de la seconde. | [QuantBook](Framework_Composite_MomentumRegime/quantbook.ipynb) | [Python](Framework_Composite_MomentumRegime/main.py) |
| [MomentumRegime-AdaptiveWeights](MomentumRegime-AdaptiveWeights/README.md) | Retrouver les 85 % de la première poche dans l’exposition du compte quand le compteur de ses signaux reste à zéro. | — | [Python](MomentumRegime-AdaptiveWeights/main.py) |
| [Framework_Composite_<wbr>EMATrend](Framework_Composite_EMATrend/README.md) | Retrouver la part d’une action commune aux deux sélections quand seule la stratégie quotidienne renouvelle sa prévision. | [QuantBook](Framework_Composite_EMATrend/quantbook.ipynb) | [Python](Framework_Composite_EMATrend/main.py) |
| [Framework_Composite_<wbr>FamaFrenchAllWeather](Framework_Composite_FamaFrenchAllWeather/README.md) | Parcourir les 343 ordres de la simulation où les fonds factoriels sont absents. Que devient le cinquième du capital qui leur était réservé ? | [QuantBook](Framework_Composite_FamaFrenchAllWeather/quantbook.ipynb) | [Python](Framework_Composite_FamaFrenchAllWeather/main.py) |
| [Framework_Composite_<wbr>TrendWeather](Framework_Composite_TrendWeather/README.md) | Partager 75 % du capital au prorata de progressions de 12 % et 8 %, puis retrouver où le carnet s’écarte de cette règle. | [QuantBook](Framework_Composite_TrendWeather/quantbook.ipynb) | [Python](Framework_Composite_TrendWeather/main.py) |
| [composite-c1-multiasset](composite-c1-multiasset/README.md) | Réserver un tiers à chacun des trois modèles. Quels signaux réapparaissent lorsque les croisements du MACD cessent de dominer ? | — | [Python](composite-c1-multiasset/main.py) |
| [composite-c2-equityfactor](composite-c2-equityfactor/README.md) | Comparer le portefeuille au momentum seul, puis retrouver les titres dont le poids change lorsque la valorisation et la qualité interviennent. | — | [Python](composite-c2-equityfactor/main.py) |
| [FourSleeve774](FourSleeve774/README.md) | Chercher les arbitrages qu’imposent, sur un compte au comptant, la réserve de liquidités et l’achat d’actions entières. | — | [Python](FourSleeve774/main.py) |
| [AdaptiveAssetAllocation](AdaptiveAssetAllocation/README.md) | Expliquer comment un des quatre fonds les mieux classés peut recevoir un poids nul après le calcul de covariance. | [QuantBook](AdaptiveAssetAllocation/quantbook.ipynb) | [Python](AdaptiveAssetAllocation/main.py) |
| [Portfolio-Optimization-ML](Portfolio-Optimization-ML/README.md) | Sur les quinze actions, comparer les poids issus de la covariance empirique à ceux de l’estimateur régularisé de Ledoit et Wolf. | [Étude](Portfolio-Optimization-ML/research.ipynb) | [Python](Portfolio-Optimization-ML/main.py) |
| [BlackLitterman-Momentum](BlackLitterman-Momentum/README.md) | Reconstituer les quantités d’un rééquilibrage quand les ventes attendent encore la clôture. | — | [Python](BlackLitterman-Momentum/main.py) |
| [Sparse-Index-Tracking-QC](Sparse-Index-Tracking-QC/README.md) | Répliquer SPY avec six, huit puis dix actions. Que garantit la recherche exhaustive quand elle commence après une présélection de douze titres ? | [Étude](Sparse-Index-Tracking-QC/research.ipynb) | [Python](Sparse-Index-Tracking-QC/main.py) |

</details>

### Changer de régime

Lorsque le marché devient défensif, que faire des achats de la veille ? Tracez les positions conservées et les ordres en attente avant d’ajouter les refuges. Un modèle peut reconnaître le bon régime et engager davantage de capital au moment même où il cherche à réduire le risque.

<details>
<summary>Reconstituer la transition entre deux allocations</summary>

| Guide du projet | Expérience à refaire | Carnet | Code |
|---|---|---|---|
| [RegimeSwitching](RegimeSwitching/README.md) | Conserver 70 % du capital sur QQQ et ajouter deux refuges à parts égales. Quel budget faut-il partager pour éviter une exposition de 170 % ? | [QuantBook](RegimeSwitching/quantbook.ipynb) | [Python](RegimeSwitching/main.py) |
| [GlobalMacro-Regime](GlobalMacro-Regime/README.md) | Suivre le passage des actifs en tendance au panier BND, TLT et GLD. Comment la volatilité intervient-elle dans la nouvelle répartition ? | — | [Python](GlobalMacro-Regime/main.py) |
| [MacroFactorRotation-QC](MacroFactorRotation-QC/README.md) | Comparer la rotation de l’arbre de décision au choix entre SPY et BIL fondé sur la croissance des ventes, à dates et coûts communs. | — | [Python](MacroFactorRotation-QC/main.py) |
| [Markov-Regime-Detection](Markov-Regime-Detection/README.md) | Retirer l’indice de sentiment du marché et observer quand la stratégie bascule entre SPY et TLT avec sa poche d’or. | — | [Python](Markov-Regime-Detection/main.py) |
| [HMM-KMeans-Voting](HMM-KMeans-Voting/README.md) | Calculer la position finale si la vente en attente et l’ordre de rééquilibrage partent ensemble. Refaire le calcul après correction. | — | [Python](HMM-KMeans-Voting/main.py) |
| [DynamicVIXSpyRegime-QC](DynamicVIXSpyRegime-QC/README.md) | Repérer la dernière valeur du VIX disponible à la décision et refaire le calcul de Sharpe à taux nul. | [Étude](DynamicVIXSpyRegime-QC/research.ipynb) | [Python](DynamicVIXSpyRegime-QC/main.py) |
| [LongShortHarvest-QC](LongShortHarvest-QC/README.md) | Repérer les positions que le carnet sur SPY, GLD et le VIX laisse de côté avant de le comparer au portefeuille acheteur et vendeur. | [Étude](LongShortHarvest-QC/research.ipynb) | [Python](LongShortHarvest-QC/main.py) |
| [VIX-TermStructure](VIX-TermStructure/README.md) | Relier la structure à terme du VIX à la volatilité réalisée de SPY. Que reste-t-il du signal après la période de réglage ? | [QuantBook](VIX-TermStructure/quantbook.ipynb) · [Étude](VIX-TermStructure/research.ipynb) | [Python](VIX-TermStructure/main.py) |

</details>

### Limiter le risque

Le [plafond de RiskKernel](RiskKernel/risk_kernel.py) multiplie deux demandes de 80 % et 40 % par le même rapport, 90/120. Les cibles deviennent 60 % et 30 %. Si les pertes diminuent, quelle part du résultat tient simplement aux montants réduits ? Pour le savoir, comparez les protections à un portefeuille qui applique déjà ce plafond.

<details>
<summary>Comparer la cible au montant réellement engagé</summary>

| Guide du projet | Expérience à refaire | Carnet | Code |
|---|---|---|---|
| [RiskKernel](RiskKernel/README.md) | Ramener deux cibles de 80 % et 40 % à un total de 90 % en gardant leur proportion. Tester ensuite la protection de chaque ligne. | — | [Module](RiskKernel/risk_kernel.py) |
| [DeterministicRiskKernel-QC](DeterministicRiskKernel-QC/README.md) | Reprendre les mêmes tirages de fonds et réduire l’exposition du témoin pour isoler l’effet des protections. | — | [Python](DeterministicRiskKernel-QC/main.py) |
| [Cloud-VolTargeting](Cloud-VolTargeting/README.md) | Après une vente de protection, comparer les conséquences d’un retour hebdomadaire ou mensuel. | — | [Python](Cloud-VolTargeting/main.py) · [Module](Cloud-VolTargeting/risk_kernel.py) |
| [BTC-VolTarget-QC](BTC-VolTarget-QC/README.md) | Distinguer le poids visé de l’ordre envoyé quand la position reste dans la bande de tolérance. | — | [Python](BTC-VolTarget-QC/main.py) |
| [RiskParity](RiskParity/README.md) | Suivre un achat refusé à la clôture jusqu’à la séance suivante. Comparer les positions obtenues à celles de la simulation du carnet. | [QuantBook](RiskParity/quantbook.ipynb) · [Étude](RiskParity/research.ipynb) | [Python](RiskParity/main.py) |
| [Vol-GARCH-Target](Vol-GARCH-Target/README.md) | Suivre une nouvelle observation dans la récurrence GARCH corrigée et retrouver son effet sur la cible de volatilité de 10 %. | [Étude](Vol-GARCH-Target/research.ipynb) | [Python](Vol-GARCH-Target/main.py) |
| [Vol-Ensemble-Conservative](Vol-Ensemble-Conservative/README.md) | Retenir la plus haute des prévisions GARCH et HAR, puis dater la première position possible avec les 500 rendements exigés. | [Étude](Vol-Ensemble-Conservative/research.ipynb) | [Python](Vol-Ensemble-Conservative/main.py) |
| [VolTarget-Momentum](VolTarget-Momentum/README.md) | Retrouver comment le risque mesuré sur BND en janvier 2015 peut conduire à demander 150 % du capital sur SPY et TLT en février. | — | [Python](VolTarget-Momentum/main.py) |
| [HAR-RV-Kelly](HAR-RV-Kelly/README.md) | Deux estimations du risque donnent des poids de 45 % et 80 %. Rechercher ce qui les rend indiscernables dans le journal des ordres. | [Étude](HAR-RV-Kelly/research.ipynb) | [Python](HAR-RV-Kelly/main.py) · [Module](HAR-RV-Kelly/risk_kernel.py) |
| [HAR-RV-J-Kelly](HAR-RV-J-Kelly/README.md) | Comparer deux règles de taille sur les cryptomonnaies en attendant le produit des ventes avant de financer les achats. | — | [Python](HAR-RV-J-Kelly/main.py) |
| [Adaptive-Conformal-Risk](Adaptive-Conformal-Risk/README.md) | Fixer les quinze actions et comparer la pondération à parts égales à celle qui pénalise les prévisions incertaines. | — | [Python](Adaptive-Conformal-Risk/main.py) |
| [Portfolio-IBKR-Coinbase-Hybrid](Portfolio-IBKR-Coinbase-Hybrid/README.md) | Suivre les six cryptoactifs annoncés jusqu’à la table de cours de QuantBook. Que mesure la corrélation des stratégies quand seul le bitcoin reste ? | [QuantBook](Portfolio-IBKR-Coinbase-Hybrid/quantbook.ipynb) · [Étude](Portfolio-IBKR-Coinbase-Hybrid/research.ipynb) | [Python](Portfolio-IBKR-Coinbase-Hybrid/main.py) |

</details>

### Protéger une position

Au seuil d’un stop de vente au marché, l’ordre devient exécutable au prix disponible. Une option de vente, ou *put*, donne le droit de vendre au prix convenu. Dans l’[exemple de couverture](Stoploss-Put-Hedge/README.md), deux contrats standards couvrent 200 actions sur 250. Pour les cinquante restantes, la question du prix de sortie reste entière. Pour les autres, il faut encore vérifier que les deux contrats ont bien été achetés.

<details>
<summary>Passer du seuil de vente à la couverture par options</summary>

| Guide du projet | Expérience à refaire | Carnet | Code |
|---|---|---|---|
| [Stoploss-Benchmark-FixedPercentage](Stoploss-Benchmark-FixedPercentage/README.md) | Comparer vingt seuils de sortie sur KO. Réserver une seconde période pour évaluer celui que la première a fait choisir. | — | [Python](Stoploss-Benchmark-FixedPercentage/main.py) |
| [Stoploss-Volatility-ML](Stoploss-Volatility-ML/README.md) | Passer d’une ouverture à 100 et d’un creux prévu à −2 % au seuil de 97,99 dollars. Dans quelle unité s’exprime la marge ? | [Étude](Stoploss-Volatility-ML/research.ipynb) | [Python](Stoploss-Volatility-ML/main.py) |
| [Stoploss-Put-Hedge](Stoploss-Put-Hedge/README.md) | Compter les actions couvertes par deux puts standards sur une position de 250 titres et dater l’achat de la protection. | — | [Python](Stoploss-Put-Hedge/main.py) |
| [Option-Wheel](Option-Wheel/README.md) | Partir de la vente d’un put sur SPY. Retrouver les parts reçues à l’assignation qui permettent ensuite de vendre un call couvert. | [QuantBook](Option-Wheel/quantbook.ipynb) · [Étude](Option-Wheel/research.ipynb) | [Python](Option-Wheel/main.py) |
| [OptionsIncome](OptionsIncome/README.md) | Chercher les deux calls que couvrent 200 parts de SPY. Que faire si la chaîne ne contient aucun contrat au delta visé ? | [QuantBook](OptionsIncome/quantbook.ipynb) · [Étude](OptionsIncome/research.ipynb) | [Python](OptionsIncome/main.py) |
| [Dynamic-Options-Wheel](Dynamic-Options-Wheel/README.md) | Suivre le choix du prix d’exercice d’une option sur SPY quand la volatilité implicite change de rang. | — | [Python](Dynamic-Options-Wheel/main.py) |
| [Options-VGT](Options-VGT/README.md) | Choisir deux actions technologiques et comparer leurs seuils de prix d’exercice et les liquidités nécessaires à une assignation. | [QuantBook](Options-VGT/quantbook.ipynb) | [Python](Options-VGT/main.py) |
| [Markov-Regime-Detection-Equity-Options](Markov-Regime-Detection-Equity-Options/README.md) | Suivre la décision de régime jusqu’à la combinaison d’un put et d’un call sur SPY de même échéance et de même prix d’exercice. | — | [Python](Markov-Regime-Detection-Equity-Options/main.py) |
| [Markov-Regime-Detection-Index-Options](Markov-Regime-Detection-Index-Options/README.md) | Reprendre la combinaison sur SPX en tenant compte du capital initial, de l’exercice européen et du règlement en espèces. | — | [Python](Markov-Regime-Detection-Index-Options/main.py) |

</details>

### Dimensionner un contrat

À un cours de 200 avec un multiplicateur de 50, un contrat représente 10 000 de valeur sous-jacente. Le dépôt de marge ne représente qu’une fraction de cette somme. Retrouvez la quantité commandée, puis refaites le calcul quand le contrat arrive à échéance et qu’il faut passer au suivant.

<details>
<summary>Relier le prix affiché à la valeur engagée</summary>

| Guide du projet | Expérience à refaire | Carnet | Code |
|---|---|---|---|
| [InverseVolatility-Rank](InverseVolatility-Rank/README.md) | Convertir le poids en contrats à l’aide du multiplicateur. Rechercher pourquoi les prévisions sur les céréales laissent les ordres aux indices. | [Étude](InverseVolatility-Rank/research.ipynb) | [Python](InverseVolatility-Rank/main.py) |
| [TermStructureCommodities-QC](TermStructureCommodities-QC/README.md) | Comparer le contrat proche au contrat lointain, puis recalculer l’exposition à partir du notionnel de chaque position. | — | [Python](TermStructureCommodities-QC/main.py) |
| [ShortTermReversalFutures-QC](ShortTermReversalFutures-QC/README.md) | Former séparément les groupes d’après le volume et les positions ouvertes. Quels contrats entrent dans leur union et lesquels dans leur intersection ? | — | [Python](ShortTermReversalFutures-QC/main.py) |

</details>

### Apprendre à sélectionner

Une forêt reconnaît treize hausses sur 324 et classe correctement plus de 40 % des séances. Pour comprendre ce résultat, séparez les jours de hausse des jours de baisse dans la [matrice de confusion](ML-Classification/README.md). Pour savoir ce que la forêt apporte à l’investisseur, il faut encore une autre comparaison. Que se serait-il passé en conservant simplement les titres qu’on lui a donnés à classer ?

<details>
<summary>Contrôler la cible, le seuil et la rotation</summary>

| Guide du projet | Expérience à refaire | Carnet | Code |
|---|---|---|---|
| [ML-FeatureEngineering](ML-FeatureEngineering/README.md) | Passer de 100 à 105 en vingt séances. Combien d’informations apportent les trois premières colonnes du classement ? | [QuantBook](ML-FeatureEngineering/quantbook.ipynb) | [Python](ML-FeatureEngineering/main.py) |
| [ML-Classification](ML-Classification/README.md) | Reconstituer les 42,62 % de bonnes réponses d’une forêt qui ne reconnaît que treize des 324 hausses. | [QuantBook](ML-Classification/quantbook.ipynb) | [Python](ML-Classification/main.py) |
| [ML-Reversion-Trending](ML-Reversion-Trending/README.md) | Comparer un saut de 100 à 104 à une hausse régulière de même amplitude. Lequel des deux trajets reçoit l’étiquette de tendance ? | [Étude](ML-Reversion-Trending/research.ipynb) | [Python](ML-Reversion-Trending/main.py) |
| [ML-Trend-Scanning](ML-Trend-Scanning/README.md) | Soumettre les cours entiers de 100 à 162 au vote des cinq horizons. Que devient une pente estimée sans aucune erreur ? | — | [Python](ML-Trend-Scanning/main.py) |
| [ML-Gaussian-Classifier](ML-Gaussian-Classifier/README.md) | Aligner les deux ouvertures utilisées pour étiqueter une séance pendant l’initialisation puis en cours de simulation. | — | [Python](ML-Gaussian-Classifier/main.py) |
| [Gaussian-Direction-Classifier](Gaussian-Direction-Classifier/README.md) | Estimer ce que coûte le remplacement du troisième titre par le quatrième quand leurs probabilités de hausse se croisent. | [Étude](Gaussian-Direction-Classifier/research.ipynb) | [Python](Gaussian-Direction-Classifier/main.py) |
| [ML-SVM](ML-SVM/README.md) | Suivre le poids d’un fonds quand les trois autres repassent sous le seuil et lui laissent les 90 % disponibles. | [QuantBook](ML-SVM/quantbook.ipynb) | [Python](ML-SVM/main.py) |
| [ML-FX-SVM-Wavelet](ML-FX-SVM-Wavelet/README.md) | Sur une paire de devises, suivre le passage des cours filtrés par ondelettes aux entrées de la régression à vecteurs de support. | — | [Python](ML-FX-SVM-Wavelet/main.py) |
| [SVM-Wavelet-Forecasting](SVM-Wavelet-Forecasting/README.md) | Arrêter la série EUR/USD à une date choisie. Vérifier quelles données la décomposition en ondelettes utilise pour prévoir le rendement suivant. | — | [Python](SVM-Wavelet-Forecasting/main.py) |
| [ML-RandomForest](ML-RandomForest/README.md) | Remplacer le choix mensuel de la forêt par la détention à parts égales des dix actions candidates. Quel avantage subsiste ? | [QuantBook](ML-RandomForest/quantbook.ipynb) · [Étude](ML-RandomForest/research.ipynb) | [Python](ML-RandomForest/main.py) |
| [ML-XGBoost](ML-XGBoost/README.md) | Distinguer la prévision XGBoost à une séance de QuantBook de celle à dix séances du régresseur par gradient dans LEAN. | [QuantBook](ML-XGBoost/quantbook.ipynb) · [Étude](ML-XGBoost/research.ipynb) | [Python](ML-XGBoost/main.py) |
| [ML-Regression](ML-Regression/README.md) | Retrouver comment un portefeuille investi à 22 % en moyenne peut échanger 58 fois sa valeur en un an. | [QuantBook](ML-Regression/quantbook.ipynb) | [Python](ML-Regression/main.py) |
| [ML-Ensemble](ML-Ensemble/README.md) | Prendre la moyenne d’un rendement de −1 % et de deux probabilités de hausse de 48 %. Pourquoi le programme achète-t-il ? | [QuantBook](ML-Ensemble/quantbook.ipynb) | [Python](ML-Ensemble/main.py) |
| [BTC-ML](BTC-ML/README.md) | Rétablir les sorties les jours de forte volatilité, puis isoler l’effet de la correction de l’indicateur de tendance ADX. | [QuantBook](BTC-ML/quantbook.ipynb) · [Étude](BTC-ML/research.ipynb) | [Python](BTC-ML/main.py) |
| [Corrective-AI](Corrective-AI/README.md) | Calculer ce qu’aurait rapporté une vente d’euros rejetée par le filtre sans créditer ce gain au portefeuille. | [Étude](Corrective-AI/research.ipynb) | [Python](Corrective-AI/main.py) |

</details>

### Prévoir une séquence

Dans [DL-LSTM](DL-LSTM/quantbook.ipynb), le réseau se trompe en moyenne de 9,94 dollars sur la clôture suivante de SPY. Recopier la dernière clôture donne une erreur absolue moyenne de 3,63 dollars. Comment la simulation du réseau obtient-elle pourtant un ratio de Sharpe de 1,691 à taux nul ? Sous le seuil qui provoquerait un ordre, une erreur peut changer la note du modèle sans changer le portefeuille. Relevez les jours où le seuil est franchi.

<details>
<summary>Distinguer l’erreur de prévision du résultat du portefeuille</summary>

| Guide du projet | Expérience à refaire | Carnet | Code |
|---|---|---|---|
| [DL-LSTM](DL-LSTM/README.md) | Comparer le LSTM à la simple reconduction du cours et repérer les erreurs qui modifient vraiment la position. | [QuantBook](DL-LSTM/quantbook.ipynb) | [Python](DL-LSTM/main.py) |
| [ML-DeepLearning](ML-DeepLearning/README.md) | Expliquer comment la boucle consacrée à quatre fonds dans le carnet peut soumettre quatre fois la même question au réseau. | [QuantBook](ML-DeepLearning/quantbook.ipynb) | [Python](ML-DeepLearning/main.py) |
| [LSTM-Forecasting](LSTM-Forecasting/README.md) | Retrouver le perceptron du programme et la valeur de remplacement qui peut attribuer la moitié du capital à un fonds sans prévision. | [Étude](LSTM-Forecasting/research.ipynb) | [Python](LSTM-Forecasting/main.py) |
| [ML-Temporal-CNN](ML-Temporal-CNN/README.md) | Sur une fenêtre de quinze séances, compter les clôtures futures qu’il faut encore attendre pour donner une classe à l’exemple. | — | [Python](ML-Temporal-CNN/main.py) |
| [Temporal-CNN-Prediction](Temporal-CNN-Prediction/README.md) | Repérer le rendement déjà intégré au signal dans les 67,47 % affichés. Décaler l’évaluation jusqu’à la première séance encore inconnue. | [Étude](Temporal-CNN-Prediction/research.ipynb) | [Python](Temporal-CNN-Prediction/main.py) |
| [ML-HeadShoulders-CNN](ML-HeadShoulders-CNN/README.md) | Partir des figures synthétiques, puis expliquer pourquoi sept détections journalières sur USD/CAD ne donnent que trois ventes sans chevauchement. | [Étude](ML-HeadShoulders-CNN/research.ipynb) | [Python](ML-HeadShoulders-CNN/main.py) |
| [Chronos-Foundation-Forecasting](Chronos-Foundation-Forecasting/README.md) | Distinguer l’étude de Chronos et les prévisions combinées d’arbres et de régression Ridge du programme. | [Étude](Chronos-Foundation-Forecasting/research.ipynb) | [Python](Chronos-Foundation-Forecasting/main.py) |
| [ML-Chronos-Foundation](ML-Chronos-Foundation/README.md) | Vérifier dans quelles circonstances le momentum remplace Chronos T5. Comparer ensuite les erreurs avant et après réentraînement. | — | [Python](ML-Chronos-Foundation/main.py) |
| [Crypto-LSTM-Prediction](Crypto-LSTM-Prediction/README.md) | Confronter LSTM et DLinear sur les dates communes. Un classement correct peut accompagner une perte. | [Étude](Crypto-LSTM-Prediction/research.ipynb) | [Python](Crypto-LSTM-Prediction/main.py) |
| [TFT-Crypto-Ranking](TFT-Crypto-Ranking/README.md) | Sur les cours 100, 110, 99 du bitcoin face à un ether stable, dater le rendement qui détermine la classe et celui qui rémunère la position. | [Étude](TFT-Crypto-Ranking/research.ipynb) | — |
| [Ensemble-DLinear-TFT](Ensemble-DLinear-TFT/README.md) | Faire varier le poids de DLinear face à TFT-Lite, puis comparer chaque combinaison aux modèles seuls et à la détention après frais. | [Étude](Ensemble-DLinear-TFT/research.ipynb) | — |
| [Mamba-Crypto-Ranking](Mamba-Crypto-Ranking/README.md) | Garder le modèle retenu sur la validation. Le confronter sur le test à une répartition quotidienne moitié bitcoin, moitié ether. | [Étude](Mamba-Crypto-Ranking/research.ipynb) | — |
| [GraphSAGE-MultiAsset-Ranking](GraphSAGE-MultiAsset-Ranking/README.md) | Reconstruire le voisinage de chaque action avec les seules corrélations de la période d’apprentissage de chaque pli. | [Étude](GraphSAGE-MultiAsset-Ranking/research.ipynb) | — |

</details>

### Apprendre à décider

En apprentissage par renforcement, la règle de décision dépend de la récompense accordée aux actions successives. Une référence peut parfois s’écrire dans le langage même de l’agent. Dans l’expérience de couverture, maintenir l’action à 1 reproduit l’ajustement quotidien au delta de l’option, sa sensibilité au prix du sous-jacent. L’agent peut-il réduire davantage la dispersion du résultat après frais ?

<details>
<summary>Comparer la récompense et la protection obtenue</summary>

| Guide du projet | Expérience à refaire | Carnet | Code |
|---|---|---|---|
| [Reinforcement-Learning-Trading](Reinforcement-Learning-Trading/README.md) | Dans cet exemple pédagogique sur SPY, retrouver la récompense accordée à une séance sans position et son effet sur la décision suivante. | [Étude](Reinforcement-Learning-Trading/research.ipynb) | [Python](Reinforcement-Learning-Trading/main.py) |
| [RL-Portfolio](RL-Portfolio/README.md) | Partir du Q-learning des carnets et retrouver dans le programme la case de la table que met à jour une récompense. | [QuantBook](RL-Portfolio/quantbook.ipynb) · [Étude](RL-Portfolio/research.ipynb) | [Python](RL-Portfolio/main.py) |
| [RL-DQN-Trading](RL-DQN-Trading/README.md) | Suivre l’estimation de la valeur d’une décision par le perceptron. Que gagne-t-on à partager ses paramètres entre plusieurs états ? | — | [Python](RL-DQN-Trading/main.py) |
| [RL-Options-Hedging](RL-Options-Hedging/README.md) | Fixer l’action à 1 pour retrouver la couverture delta, puis comparer la dispersion des résultats sur les mêmes trajectoires simulées. | [Étude](RL-Options-Hedging/research.ipynb) | [Python](RL-Options-Hedging/main.py) |

</details>

## Installation et prérequis

**Pour lire les résultats**, ouvrez le guide puis la sortie de la cellule qu’il commente. Relevez les symboles chargés, la première date utilisable et l’unité de la réponse. Les carnets de recherche peuvent employer une autre source de cours que le programme LEAN.

**Pour travailler dans un carnet**, consultez [la prise en main](../GETTING-STARTED.md). Pour une étude locale, créez un environnement Python isolé et vérifiez les imports du carnet choisi. Une étude sur des cours journaliers et l’entraînement d’un réseau ont des besoins différents. Pour un carnet QuantBook, vérifiez l’accès aux historiques demandés. Une chaîne d’options vide ou une série de rapports financiers absente peut suffire à expliquer une simulation sans ordre.

**Pour rejouer une stratégie**, utilisez le projet complet avec ses modules et sa configuration. Dans un espace LEAN local configuré, depuis le répertoire qui contient le dossier du projet, la commande suivante lance la comparaison sur actions et obligations.

```bash
lean backtest "ThreeZone781Benchmarks"
```

Relevez le mode actif. Le programme utilise `spy` par défaut. Reprenez les mêmes dates et les mêmes frais avec `mode=6040`, puis comparez les positions après la première révision mensuelle. Sur la plateforme, utilisez un projet de simulation distinct et vérifiez la version des fichiers chargés.

Les dossiers suivent presque tous le même plan. Tous n’ont pas les deux carnets.

```text
MonProjet/
  README.md          # guide du projet, mesures et limites
  main.py ou Main.cs # algorithme exécuté par LEAN
  alpha.py, ...      # modules auxiliaires
  research.ipynb     # étude sur des cours téléchargés
  quantbook.ipynb    # étude sur les données de QuantConnect
```

[Research-Executor](Research-Executor/README.md) propose un autre exercice. Le [programme](Research-Executor/main.py) imite certains services de QuantBook avec `MockQB` et enregistre des sorties dans l’Object Store. Les deux jours réservés à l’exécution du programme ne mesurent pas la durée de l’étude. Comparez le [carnet de rotation macroéconomique](Research-Executor/QCExecutor-05-Macro-Factor-Rotation-Python.ipynb) et le [carnet de lancement](Research-Executor/runner.ipynb) pour retrouver d’où viennent les séries.

## Pour aller plus loin — Recherche

**Une économie de frais suffit-elle à rendre une stratégie intéressante ?** Dans [ML-Regression](ML-Regression/quantbook.ipynb), la stratégie investit en moyenne 22 % de son capital. Elle échange pourtant 58 fois sa valeur en un an. À cinq points de base par unité échangée, le coût simple vaut environ 58 × 0,0005, soit **2,9 % du capital par an**. Du 7 août 2020 au 31 décembre 2025, la croissance annualisée du carnet passe de 5,5 % avant frais à 2,5 % après frais.

Le ratio de Sharpe rapporte l’excédent de rendement à sa volatilité. Ici, le carnet retranche 3 % à la croissance annualisée. Le ratio passe donc de 0,202 à −0,042 alors même que le capital progresse. Les simulations à taux nul et les rapports de la plateforme emploient d’autres conventions.

Pour éprouver une explication, construisez une comparaison où **une seule hypothèse change**.

1. Gardez les mêmes titres et les mêmes dates. Remplacez la sélection par des poids égaux pour distinguer l’apport du modèle de celui de l’univers choisi.
2. Revenez à la sélection initiale. Conservez les ordres et recalculez les coûts. Si les frais modifient à leur tour les quantités finançables, rejouez les ordres et relevez la première divergence.
3. Fixez la règle et le critère de réussite avant d’ouvrir une période encore inutilisée. Comparez les rendements des mêmes séances, les frais et la pire baisse depuis un sommet. Un résultat incertain laisse la question ouverte.

La [campagne comparative de 2018 à 2025](../../../docs/qc/qc-comparative-backtests.md) fournit des cas à reprendre. Pour [PuppiesOfTheDow-QC](PuppiesOfTheDow-QC/README.md), la fiche de la bibliothèque annonce un ratio de Sharpe de 1,99 sur une seule année ; de 2018 à 2025, le dépôt mesure 0,30. Les [fiches détaillées](STRATEGIES_DETAIL.md) rassemblent d’autres écarts. Quand la période, le programme et le courtage changent ensemble, l’écart entre deux chiffres ne suffit plus à chiffrer le coût des transactions. Dans [HighBookToMarketFScore-QC](HighBookToMarketFScore-QC/README.md), commencez par retrouver la fenêtre de la fiche d’origine avant de passer à huit années de données.

## Ressources — Tous niveaux

- [Fiches détaillées](STRATEGIES_DETAIL.md), [catalogue des simulations](../docs/qc_strategies_catalog.md) et [index JSON](catalog.json) pour retrouver une expérience par son nom. Rapprochez chaque chiffre de la version et de la période consignées dans le dossier du projet.
- [Notes des projets](_docs/), [analyse des régimes](_docs/REGIME_ANALYSIS.md) et [outils de volatilité](_docs/Volatility-Kit-README.md) pour explorer les hypothèses communes à plusieurs stratégies.
- [Retours d’expérience sur LEAN](../../../docs/qc/quantconnect.md) et [chaîne d’apprentissage](../ML-Training-Pipeline/README.md) pour passer du premier essai à une comparaison reproductible.
- [Laboratoire QuantConnect](https://www.quantconnect.com/terminal) · [Documentation](https://www.quantconnect.com/docs) · [Forum](https://www.quantconnect.com/forum)
