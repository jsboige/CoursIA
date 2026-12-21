# Trading quantitatif avec QuantConnect — Du premier ordre à la soutenance

<!-- CATALOG-STATUS
series: QuantConnect-partner-course-quant-trading
pedagogical_count: 0
breakdown: 
maturity: 
-->

[↑ QuantConnect](../README.md) · [Cours Python](../Python/README.md) · [Inscription et accès](#installation-et-prérequis) · [Version anglaise antérieure](README.en.md)

Votre algorithme vient d’écrire `ACHAT` dans le journal. Vous ouvrez la liste des ordres et le prix que vous y trouvez diffère de celui du message. Lequel des deux allez-vous montrer à la soutenance ?

Gardez les deux. L’un vous aide à expliquer pourquoi le programme a voulu acheter du bitcoin à cette heure précise. L’autre vous dit à quel prix le simulateur lui a permis de le faire. Entre ces deux instants se joue une bonne partie du cours des écoles partenaires.

Vous partirez d’une règle assez courte pour en prévoir le comportement à la main. Puis vous répartirez le travail entre un modèle qui propose des titres, un autre qui leur attribue du capital et un dispositif qui peut réduire les positions. Quand vous confierez enfin la prévision à un modèle appris, vous aurez une question de plus à lui poser. **Que pouvait-il savoir au moment de la décision ?**

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture).

- **Pour préparer le premier TP**, ouvrez le [gabarit de départ](templates/starter/README.md) et jouez [la première heure](#la-première-heure) sur papier. Savoir lire une condition en Python suffit pour commencer.
- **Pour monter un projet en équipe**, choisissez un gabarit dans le tableau et une étude qui pourrait mettre votre idée en défaut. Préparez [la soutenance](#défendre-un-résultat) dès que vous avez choisi votre témoin.
- **Pour reprendre une expérience**, commencez par [les relevés du cours](#retrouver-une-expérience-du-cours), puis examinez [le test chronologique](#placer-la-frontière-au-bon-jour). Il faut connaître les rendements composés, la validation hors échantillon et les bases de scikit-learn.

## Parcours principal — De la découverte à l’expérimentation

| # | Notebook ou série | Ce qu'on y apprend | Public | Pour approfondir |
|---|---|---|---|---|
| 01 | [Une règle horaire sur le bitcoin](templates/starter/README.md) | Distinguer une tendance déjà installée, un croisement et une demande d’achat. | Découverte | [Programme](templates/starter/main.py) · [Indicateurs](../Python/QC-Py-11-Technical-Indicators-Python.ipynb) |
| 02 | [Construire un portefeuille d’actions](templates/intermediate/README.md) | Suivre une opinion haussière jusqu’à son expiration et retrouver la cible après contrôle du risque. | Licence | [Programme](templates/intermediate/main.py) · [Modèles alpha](../Python/QC-Py-13-Alpha-Models-Python.ipynb) |
| 03 | [Apprendre le sens du mouvement](templates/advanced/README.md) | Dater les variables, la réponse attendue et le modèle chargé avant de croire un score. | Licence avancée | [Programme](templates/advanced/main.py) · [Classification](../Python/QC-Py-19-ML-Supervised-Classification-Python.ipynb) |
| 04 | [Tracer des canaux sur le bitcoin](examples/Crypto-MultiCanal/README.md) | Déterminer quand un sommet devient observable et sur quelle période conserver le bitcoin sert de témoin. | Licence | [Recherche sur les canaux](examples/Crypto-MultiCanal/research.ipynb) |
| 05 | [Suivre une tendance](examples/Trend-Following/README.md) | Vérifier qu’un enchaînement de conditions peut réellement provoquer une vente. | Licence | [Logique de décision](examples/Trend-Following/main.py) |
| 06 | [Changer de secteur](examples/Sector-Momentum/README.md) | Reconstruire la valeur du compte et comparer une grille de paramètres à une épreuve sur plusieurs périodes. | Licence avancée | [Étude de robustesse](examples/Sector-Momentum/research_robustness.ipynb) |
| 07 | [Passer des prévisions au portefeuille](kit-transitoire/README.md) | Distinguer la chance de gagner, le gain prévu et le montant qu’on accepte d’investir. | Master | [Le seuil de décision](#un-bon-pronostic-peut-rester-sans-ordre) |
| 08 | [Présenter son projet](templates/student-presentation/README.md) | Défendre une hypothèse, un résultat et ses limites en dix minutes. | Tous niveaux | [Support Slidev à compléter](templates/student-presentation/slides.md) |

## Approfondissements — Licence et master

### La première heure

Le programme de départ suit la paire BTCUSDT heure par heure. Sa moyenne mobile exponentielle rapide donne plus de poids aux cours récents que sa moyenne lente. Une fois les indicateurs prêts, la rapide vaut 101 et la lente 100. Le compte ne détient encore aucun bitcoin. Avez-vous vu les deux courbes se croiser ?

Il manque l’heure précédente. Pourtant `OnData` demande déjà d’investir tout le portefeuille. Le test `fast > slow` décrit la situation présente. Pour repérer un passage au-dessus, il faudrait aussi avoir observé `fast <= slow` à l’heure précédente.

Supposez que la première demande soit entièrement exécutée avant la deuxième observation. Voici ce que vous devriez retrouver dans le journal de décision pour ces valeurs fictives.

| Heure | EMA sur 12 heures | EMA sur 26 heures | Position à l’arrivée du cours | Demande du programme |
|---|---:|---:|---|---|
| 10 h | 101 | 100 | Aucune | Viser 100 % en BTC |
| 11 h | 100 | 100 | BTC | Aucune |
| 12 h | 99 | 100 | BTC | Liquider la position |

Le prix affiché à côté de `ACHAT` est la clôture de la bougie qui a déclenché la décision. Le programme écrit aussi un message dans `OnOrderEvent` lorsque l’état vaut `Filled`. C’est là que vous trouverez le prix et la quantité de l’exécution qui termine l’ordre. En cas d’exécutions partielles, reprenez le détail des événements pour reconstituer le prix moyen.

**Première variante.** Exigez un croisement observé et conservez les périodes 12 et 26. Comment traitez-vous la toute première observation ? Écrivez votre convention, comparez le premier achat des deux versions, puis mesurez le temps passé en bitcoin. Gardez pour un autre essai le changement des périodes ou l’ajout d’un filtre RSI. Vous pourrez alors attribuer la différence à une règle précise.

### Une opinion peut survivre au signal

Le [gabarit intermédiaire](templates/intermediate/main.py) part des composants du fonds SPY, qui suit le S&P 500. Lisez `filter_universe`. Malgré le commentaire sur le volume échangé, le tri porte sur le **poids dans le fonds** et retient jusqu’à cent constituants. À quelle date cette composition était-elle connue ?

Prenez un titre retenu dont l’indicateur de variation sur 90 séances est prêt. Les 15 et 16 du mois, les variations sont de +3 % puis +2,5 %. Le 17, elles retombent à zéro. Le modèle émet une opinion haussière, appelée `Insight`, à chacun des deux premiers appels. Le troisième appel n’en produit aucune. Les opinions précédentes ont pour échéance la fin du mois. Ce silence suffit-il à demander la vente du titre ?

Suivez les décisions dans l’ordre où elles sont prises.

1. Relevez les opinions encore valides. Une période de préparation de cent jours calendaires peut laisser certains titres sans les 90 séances nécessaires.
2. Cherchez quelle cible l’équipondération attribue au titre. Le constructeur reçoit un calendrier de début de mois. Le drapeau levé trente minutes après l’ouverture sert au message de suivi. Il ne commande pas l’émission des opinions.
3. Vérifiez si le stop suiveur de 5 % modifie la cible avant l’exécution immédiate. Même une opinion haussière valide peut coïncider avec une demande de liquidation.

Pour votre variante, faites passer la fenêtre de 90 à 60 séances. Si le premier ordre arrive plus tôt, vérifiez d’abord quand l’indicateur est devenu disponible. Vous éviterez de prêter au nouveau signal le simple effet d’une préparation plus courte.

### Prédire le mercredi avec les cours du mardi

Le [gabarit avancé](templates/advanced/main.py) revient au bitcoin, cette fois à la journée. Imaginez trois clôtures successives de 100, 102 et 99. Mardi soir, `BuildFeatures` ajoute le rendement de +2 % aux variables de la forêt aléatoire. Le programme prend le signe de cette même variable pour construire la classe à apprendre. Un test sur la dernière colonne suffirait pour répondre juste.

| Question posée avec les variables du mardi | Quand connaît-on la réponse ? | Classe |
|---|---|---:|
| Le cours a-t-il monté depuis lundi ? | Mardi, à 102 | 1 |
| Le cours montera-t-il d’ici mercredi ? | Mercredi, à 99 | 0 |

Pour étudier la seconde question, gardez le vecteur du mardi en attente. Mercredi, associez-lui la classe 0, puis mettez de côté le vecteur du mercredi. La toute dernière ligne n’aura pas de réponse avant la prochaine clôture. C’est précisément celle pour laquelle vous aimeriez obtenir une prévision.

Le score `model.score(X, y)` du journal porte sur les exemples qui viennent de servir à l’ajustement. Conservez les prévisions émises avant chaque nouvelle clôture et notez leur réussite à mesure que les réponses arrivent. Comparez-les à une règle qui prévoit toujours la classe majoritaire de l’échantillon d’apprentissage.

### Trois façons de mettre une idée à l’épreuve

**Peut-on tracer la figure le jour où l’on veut s’en servir ?** Dans [Crypto-MultiCanal](examples/Crypto-MultiCanal/README.md), trois sommets régulièrement espacés valent 100, 105 et 102. La droite qui relie le premier au dernier passe à 101 au milieu. Le prix l’a déjà dépassée. Même une droite acceptable à la fin de la période peut avoir été impossible à tracer au moment de l’achat, car il faut attendre un retournement pour confirmer le dernier sommet. Datez la confirmation sur le graphique. Faites ensuite démarrer la stratégie et l’achat conservé à la même date. Les deux valeurs finales de 18 478,67 et 18 523,23 USDT consignées dans l’étude proviennent de fenêtres différentes.

**La règle peut-elle se déclencher ?** Dans [Trend-Following](examples/Trend-Following/README.md), suivez le vote des indicateurs de Bollinger et MACD quand `trend` reste fixé à 1. Chacune de ces fonctions renvoie au plus 1 alors que le test de vente attend 2. Une vente observée malgré tout pourrait venir du stop fondé sur l’amplitude des mouvements du marché, mesurée par l’ATR. Inscrivez la cause de chaque sortie dans le journal. Le dossier permet de vérifier les conditions dans le code, mais ne livre aucun relevé qui établirait la performance de cette version.

**Le solde annoncé peut-il être juste ?** Dans [Sector-Momentum](examples/Sector-Momentum/README.md), partez de 100 et appliquez successivement +10 % puis −10 %. Il reste 99. Une addition des rendements ferait disparaître la perte. La [grille de recherche](examples/Sector-Momentum/deep_research_optimization.ipynb) affiche une baisse de 120,7 %. Avant de retenir le meilleur réglage, reprenez le calcul de la richesse et l’exposition des positions simultanées. Sur 410 semaines, l’étude de robustesse des fonds sectoriels à exposition double donne un ratio de Sharpe de 0,697 et une baisse maximale de 45,8 %. Le programme de simulation peut, lui, acheter des actions au sein des secteurs. Que faudrait-il maintenir identique pour mesurer l’effet du choix des titres ?

### Un bon pronostic peut rester sans ordre

Dans le [kit de rotation sectorielle](kit-transitoire/README.md), la forêt aléatoire essaie de dire si un fonds montera sur vingt séances. Elle atteint 59,86 % de bonnes réponses en validation croisée sur les données d’apprentissage. Le découpage en plis laisse des séances futures dans l’apprentissage de certaines prévisions. Ce score risque donc de surestimer la justesse des prévisions à venir. En répondant toujours « hausse » sur l’échantillon du carnet, on obtient déjà 58,88 %. Avant de chercher un arbre de plus, demandez ce que rapportent les bonnes réponses et ce que coûtent les erreurs.

La régression estime directement l’amplitude du mouvement. Le 31 décembre 2024, le [carnet de régression](kit-transitoire/02-ML-XGBoost/research.ipynb) affiche `BUY` pour XLI, le fonds industriel. Sa prévision de +0,39 % dépasse zéro. Présentée telle quelle au [programme](kit-transitoire/02-ML-XGBoost/main.py), elle échouerait au seuil de 1 %. Pour reproduire cet exemple, cherchez `GradientBoostingRegressor` de scikit-learn derrière le nom historique `XGBoost` du dossier.

Il reste à partager le capital. Dans le [programme composite](kit-transitoire/03-Framework-Composite/main.py), XLU peut servir à la fois de pari sur le secteur des services aux collectivités et de protection contre une baisse du marché. Si deux fonds se partagent les 70 % du budget sectoriel et trois les 30 % de la défense, XLU peut prétendre à 35 % + 10 %. Que devient la première part si le constructeur ne reçoit que la consigne défensive ? Les modes `base` et `intent` permettent de suivre cette différence jusqu’aux ordres et aux frais.

### Défendre un résultat

Préparez votre [présentation](templates/student-presentation/README.md) autour d’une décision que vos camarades pourront reconstruire. Montrez le cours disponible, l’indicateur, le poids demandé et l’exécution. Revenez ensuite à l’ensemble de la période. Placez la valeur du compte et celle du témoin sur une même échelle, puis montrez la baisse depuis le dernier sommet. À quel moment auriez-vous eu le plus de mal à tenir la règle ?

Le ratio de Sharpe rapporte le rendement excédentaire moyen à sa dispersion. Indiquez la fréquence des observations, le taux sans risque et l’annualisation employés. Accompagnez-le du rendement annuel composé et de la baisse maximale. Terminez par une expérience où votre explication risquait d’échouer. Si elle a échoué, montrez exactement ce que vous avez appris sur la règle.

## Installation et prérequis

1. Créez un compte sur [QuantConnect](https://www.quantconnect.com) avec votre adresse d’école et transmettez votre nom d’utilisateur à l’enseignant. L’organisation du cours donne accès aux ressources du niveau *Trading Firm* dans le cadre du partenariat. Attendez l’invitation et vérifiez les données accessibles dans votre organisation.
2. Suivez le [guide de démarrage](../GETTING-STARTED.md), puis les carnets [QC-Py-01](../Python/QC-Py-01-Setup-Python.ipynb) à [QC-Py-04](../Python/QC-Py-04-Research-Workflow-Python.ipynb). Créez un projet Python personnel dans QC Lab et copiez-y le `main.py` choisi. L’environnement Cloud fournit le moteur de simulation LEAN. Un carnet de recherche s’ouvre dans QuantBook.
3. Vérifiez la période, le capital, la devise du compte et les abonnements. Le gabarit de départ demande BTCUSDT à l’heure sur 2023–2024. L’intermédiaire utilise la composition historique de SPY et les cours journaliers des actions sur 2021–2024. L’avancé revient à BTCUSDT au jour sur 2022–2024, avec NumPy et scikit-learn.
4. Lancez une simulation historique du gabarit inchangé dans votre projet et conservez le rapport, les ordres et le journal avec la version du code et les paramètres. Pour l’avancé, réservez une clé `ObjectStore` propre à l’expérience. Chargez uniquement un modèle de provenance sûre dont l’entraînement s’arrête avant le test. Un ancien fichier `advanced_ml_model.pkl` peut donner à une simulation passée un modèle déjà instruit de son avenir.

Pour l’intermédiaire, poursuivez de [QC-Py-13](../Python/QC-Py-13-Alpha-Models-Python.ipynb) à [QC-Py-15](../Python/QC-Py-15-Parameter-Optimization-Python.ipynb). Pour l’avancé, travaillez de [QC-Py-18](../Python/QC-Py-18-ML-Features-Engineering-Python.ipynb) à [QC-Py-21](../Python/QC-Py-21-Portfolio-Optimization-ML-Python.ipynb). Le support de soutenance se prépare séparément dans une copie de `templates/student-presentation` avec Node.js et `npx slidev slides.md`.

## Pour aller plus loin — Recherche

### Placer la frontière au bon jour

Reprenez la forêt sectorielle du kit. Vous souhaitez estimer sa justesse à partir du premier jour de janvier. La dernière observation de décembre est bien antérieure au test. Mais son étiquette à vingt séances utilise déjà des cours de janvier. Reculez la fin de l’apprentissage jusqu’à ce que chaque réponse soit connue avant le premier test. Gardez tous les fonds d’une même séance du même côté de la frontière et ajustez la normalisation et la sélection des variables sur le passé seul.

Faites avancer cette frontière, rassemblez les prévisions émises sur les blocs de test et déduisez le coût des changements de position. Que reste-t-il de l’écart de 0,98 point entre la forêt et la réponse majoritaire ? Dans les simulations du kit, écarter les réponses encore inconnues améliore le Sharpe pour trois graines sur cinq. Corriger la datation s’impose même quand la correction n’améliore pas la performance à chaque essai.

Le [pipeline de recherche](../ML-Training-Pipeline/README.md) fournit des cas plus difficiles où la même question a conduit à réviser des conclusions publiées.

- **Choisir une exposition à partir de la volatilité.** Les tests initiaux de M12 et M15 reposaient sur les signes de différences entre configurations. La nouvelle évaluation de [HAR-RV-J](../ML-Training-Pipeline/QCPipeline-15-M12-HAR-RV-J-Research-Python.ipynb) ne retient aucun des sept actifs. Pour le [LSTM de taille cachée 32](../ML-Training-Pipeline/QCPipeline-16-M15-LSTM-RV-Research-Python.ipynb), 44 écarts de Sharpe positifs sur 84 ne suffisent pas à établir un avantage. Les exemples [HAR-RV-Kelly](../projects/HAR-RV-Kelly/README.md) (31456164), [Vol-GARCH-Target](../projects/Vol-GARCH-Target/README.md) (31456084) et [Vol-Ensemble-Conservative](../projects/Vol-Ensemble-Conservative/README.md) (31456204) permettent de suivre le passage d’une prévision à une taille de position.
- **Identifier une période de stress.** Un régime estimé en lissant tout un bloc bénéficie des observations de fin de bloc. En ajustant le modèle sur le passé et en décalant la décision, l’avantage de S3 disparaît. Pour S4, qui combine allocation inverse à la volatilité et régression Ridge, le gain de Sharpe estimé à 0,24 reste incertain après correction de Holm (p = 0,38). Comparez [le modèle de régime](../ML-Training-Pipeline/scripts/s3_hmm_regime.py) et [l’allocation](../ML-Training-Pipeline/scripts/s4_inverse_vol_ridge_v2.py).
- **Apprendre à décider directement.** Dans le [Decision Transformer](../ML-Training-Pipeline/QCPipeline-07-L4-Decision-Transformer-Python.ipynb), quel rendement futur peut-on fournir comme objectif sans connaître la suite du test ? Une première version utilisait le rendement effectivement réalisé. Dans la sortie corrigée du carnet, le modèle dépasse en moyenne l’achat conservé sur cinq des 25 symboles mesurés. Aucun ne satisfait le critère statistique retenu. Le plan de départ en prévoyait 26.

### Retrouver une expérience du cours

Les noms du cours ont parfois survécu à plusieurs versions du code. Pour retrouver un essai, demandez son identifiant de simulation, sa période et sa révision. L’identifiant du projet Cloud seul peut conduire à un programme plus récent. Les accès dépendent de l’organisation du cours.

Le tableau conserve les **relevés historiques de l’enseignant**. Les fenêtres, l’exposition et les frais ne sont pas harmonisés. La croissance annuelle composée et la perte maximale depuis un sommet sont exprimées en pourcentage. La dernière colonne donne la perte en valeur absolue.

| Projet | Identifiant Cloud | Sharpe | Croissance annuelle | Perte maximale |
|---|---:|---:|---:|---:|
| Sector-Momentum | 20216980 | 2,530 | 66,1 % | 5,6 % |
| Trend-Following | 20216930 | 2,157 | 136,0 % | 20,5 % |
| Multi-Layer-EMA | 20216947 | 1,891 | 120,9 % | 54,4 % |
| CSharp-BTC-MACD-ADX | 19898232 | 1,224 | 38,1 % | 48,8 % |
| CSharp-BTC-EMA-Cross | 19050970 | 1,094 | 36,2 % | 40,7 % |
| Options-VGT | 21113806 | 0,892 | 25,3 % | 15,6 % |
| Option-Wheel-Strategy | 20216898 | 0,524 | 12,7 % | 26,4 % |
| CSharp-CTG-Momentum | 19225388 | 0,507 | 17,7 % | 36,1 % |

Pourquoi la première ligne donne-t-elle 2,530 quand le carnet de robustesse donne 0,697 ? Commencez par retrouver la courte fenêtre de 2024, puis vérifiez l’univers, les règles de sélection et le levier avant d’attribuer l’écart à la durée. Pour Trend-Following, il faudrait également retrouver la version exacte du programme qui a produit le relevé.

Les [instructions de relance](BACKTEST_INSTRUCTIONS.md) proposent encore d’autres variantes. Pour BTC-MACD-ADX, elles visent un Sharpe voisin de 0,35 après changement de fenêtre et de percentiles. Pour ETF-Pairs-Trading (19865767), elles visent 0,3 à 0,7 avec un filtre de demi-vie. Pour Sector-Momentum, elles visent 0,8 à 1,0 avec filtre de volatilité et levier de 1,5. Les colonnes de mesures sont à remplir. Fixez votre propre critère avant de lancer un essai dans une copie personnelle.

<details>
<summary>Repères Cloud pour retrouver les recherches et les anciens essais du kit</summary>

| Projet de recherche | Identifiant | Expérience à retrouver |
|---|---:|---|
| Multi-Layer-EMA-Researcher | 28433748 | Périodes, filtre RSI et stop sur BTC, ETH et LTC |
| BTC-ML-Researcher | 28433750 | Sélection des variables et seuil de confiance sur des fenêtres successives |
| MomentumStrategy-Researcher | 28657837 | Taille du panier, horizon, volatilité et régime |
| AllWeather-Researcher | 28657833 | Partage entre SPY, IEF, GLD et XLP |
| Sector-Momentum-Researcher | 28433643 | Rotation entre SPY, TLT et GLD |

Les projets ML-RandomForest (29686996) et Framework-Composite (29687005) constituent d’autres points de repère de l’enseignant. Pour les essais sectoriels de 2015–2024, l’ancienne fiche du kit indiquait les valeurs suivantes.

| Modèle | Sharpe | Croissance annuelle | Perte maximale |
|---|---:|---:|---:|
| Forêt aléatoire | 0,556 | 11,43 % | 17,2 % |
| Régression par arbres | 0,521 | 12,81 % | 39,1 % |
| Portefeuille composite | 0,376 | 7,60 % | 20,6 % |

L’[historique du kit](kit-transitoire/README.md) détaille les reprises par graine, seuil et mode de construction. Par exemple, la reprise de la forêt à la graine 42 avec les anciennes étiquettes retrouve la perte de 17,2 %, mais donne 0,604 de Sharpe. Retrouver un chiffre laisse encore à expliquer les autres.

</details>

## Ressources — Tous niveaux

- [Série Python](../Python/README.md) et [catalogue des projets](../projects/README.md) pour trouver une stratégie témoin et son implémentation.
- [Validité d’un test historique](../Python/QC-Py-12b-Backtest-Validity-Python.ipynb) et [liquidité et frais d’exécution](../Python/QC-Py-14b-Liquidity-Execution-Costs-Python.ipynb) pour préparer le protocole de comparaison.
- [Documentation QuantConnect](https://www.quantconnect.com/docs), [ouvrage *Hands-On AI Trading*](https://www.hands-on-ai-trading.com) et [code compagnon](https://github.com/QuantConnect/HandsOnAITradingBook).
