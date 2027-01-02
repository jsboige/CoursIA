---
pagetitle: "QuantConnect ML Training Pipeline — Carnets de recherche"
---

<!-- CATALOG-STATUS
series: QuantConnect-ML-Training-Pipeline
pedagogical_count: 18
breakdown: ML-Training-Pipeline=18
maturity: BETA=14, DRAFT=3, TEMPLATE=1
-->

# Apprentissage sur les marchés — Que gagne-t-on à mieux prévoir ?

[↑ QuantConnect](../README.md) · [Études de marché](../research/README.md) · [Programmes et verdicts](docs/PIPELINE_DETAIL.md) · [Registre des expériences](REGISTRY.md) · [Version anglaise antérieure](README.en.md)

Vous confiez le même historique du bitcoin à deux modèles. L’un résume les fluctuations du dernier jour, de la dernière semaine et du dernier mois. L’autre apprend comment pondérer une séquence de valeurs passées. Vous leur demandez de prévoir les fluctuations à dix jours. La seconde méthode réduit l’erreur de 38 %. Laquelle choisiriez-vous ?

Dans le [carnet de comparaison](QCPipeline-17-M4-DLinear-Vol-SC-Validation-Python.ipynb), on peut prendre trois fois cette décision. À la première lecture, le test ne permet de retenir aucun horizon (`NO BEATS`). À la deuxième, la nouvelle méthode l’emporte sur tous les horizons. À la troisième, la question reste ouverte à dix jours. Les cours du bitcoin n’ont pas changé. C’est en regardant de près **ce qu’on appelle une erreur** qu’on comprend comment ces trois réponses ont été obtenues.

Ce parcours relie la préparation des données à l’évaluation de décisions d’investissement. Vous apprendrez à construire un témoin qu’il est intéressant de battre, à repérer les informations dont il disposait et à suivre une prévision jusque dans les frais de transaction. Les carnets se lisent avec leurs sorties enregistrées. Les programmes de recherche s’exécutent localement. Une simulation dans le moteur LEAN et un suivi sur des séances encore inconnues posent ensuite d’autres questions.

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture).

- **Pour une première visite**, partez d’une position qui passe de 20 à 21 % dans [le calcul des frais](#le-montant-échangé). Suivez ensuite [une même stratégie au fil des mois](#après-le-choix). La lecture des tableaux suffit.
- **Pour un TP de licence ou de master**, construisez [vos premières séquences](#installation-et-prérequis) en Python. Choisissez une cible dans le carnet 03, puis comparez votre règle à une décision qui se passerait d’apprentissage.
- **Pour examiner un résultat de recherche**, refaites [la comparaison à dix jours](#trois-lectures-dune-même-prévision) avec les carnets 11 et 17. Reprenez ensuite le carnet 18 avec un calendrier sous les yeux. Une familiarité avec les séries temporelles et les tests d’hypothèses est utile.

## Parcours principal — De la découverte à l’expérimentation

| # | Notebook ou série | Ce qu'on y apprend | Public | Pour approfondir |
|---|---|---|---|---|
| 01 | [Monter une expérience](QCPipeline-01-ML-Research-Template-Python.ipynb) | Suivre les prix synthétiques jusqu’aux variables, à l’ajustement et à la recherche d’un modèle sauvegardé. | Licence | [Lanceurs et dimensions](scripts/launchers/README.md) |
| 02 | [Distinguer hausses et baisses dans la variance](QCPipeline-02-M16-HAR-Asymmetric-Semivariance-Python.ipynb) | Tester si la taille des mouvements passés apporte une information différente selon leur signe. | Master | [Le témoin HAR](scripts/har_model.py) |
| 03 | [Que peut-on espérer prédire ?](QCPipeline-03-What-DL-Can-Predict-Python.ipynb) | Passer d’une revue de la littérature à une hypothèse sur une grandeur mesurable. | Licence | [Modèles de référence](scripts/baselines.py) |
| 04 | [Suivre la tendance de chaque actif](QCPipeline-04-L1-TSMOM-Python.ipynb) | Faire varier la durée d’observation et le coût de chaque changement d’exposition. | Licence | [Protocole et frais](docs/L1_tsmom.md) |
| 05 | [Classer les actifs puis filtrer les perdants](QCPipeline-05-L2-Dual-Momentum-Python.ipynb) | Comparer le premier du classement à un placement d’attente. | Licence | [Double momentum](docs/L2_dual_momentum.md) |
| 06 | [Prévoir une direction à long terme](QCPipeline-06-L3-Trend-Python.ipynb) | Chercher ce qui distingue un cas favorable parmi les horizons et titres examinés. | Master | [LSTM de tendance](docs/L3_trend_long_horizon.md) |
| 07 | [Apprendre directement une décision](QCPipeline-07-L4-Decision-Transformer-Python.ipynb) | Vérifier si le rendement visé par un Decision Transformer était disponible au moment du choix. | Master | [Protocole causal](docs/L4_decision_transformer.md) |
| 08 | [Étudier les périodes de test sur XRP](QCPipeline-08-XRP-DT-Foldwise-Research-Python.ipynb) | Construire deux politiques opposées qu’une mesure de perte confond. | Recherche | [Évaluation par période](scripts/validate_xrp_dt_foldwise.py) |
| 09 | [Inférer un régime de marché](QCPipeline-09-HMM-Alpha-Research-Python.ipynb) | Relier des états cachés à une position et diagnostiquer une transition jamais observée. | Master | [Modèle de régime](scripts/train_regime_classifier.py) |
| 10 | [Éprouver le signal de régime](QCPipeline-10-HMM-Alpha-DM-Research-Python.ipynb) | Comparer la dispersion entre initialisations et l’incertitude sur un écart de Sharpe mesuré jour après jour. | Recherche | [Test de Ledoit–Wolf](scripts/c875_hmm_alpha_dm_validation.py) |
| 11 | [Prévoir la variance avec DLinear](QCPipeline-11-M4-DLinear-Vol-Research-Python.ipynb) | Séparer l’effet de l’actif de celui de la longueur d’historique. | Master | [Modèle linéaire](scripts/dlinear_vol.py) |
| 12 | [Adapter HAR au régime](QCPipeline-12-M5-HMM-Regime-Research-Python.ipynb) | Repérer à quel horizon le changement de régime cesse d’aider. | Master | [Extension à plusieurs actifs](docs/M5_HMM_REGIME.md) |
| 13 | [Lire la courbe d’apprentissage du TFT](QCPipeline-13-M9-TFT-Vol-Research-Python.ipynb) | Comparer la direction prévue par le réseau à la classe majoritaire au fil des fenêtres. | Master | [Découpage temporel](scripts/walk_forward.py) |
| 14 | [Assembler des règles de placement](QCPipeline-14-M11e-Ensemble-Research-Python.ipynb) | Comparer les membres et leur moyenne dans les mêmes conditions de marché. | Master | [Ensemble et pondération](docs/M11e_ENSEMBLE.md) |
| 15 | [Isoler les sauts de cours](QCPipeline-15-M12-HAR-RV-J-Research-Python.ipynb) | Lire ensemble l’erreur de prévision et le rendement ajusté du risque. | Recherche | [HAR-RV-J](docs/M12_HAR_RV_J.md) |
| 16 | [Prévoir la variance par mémoire récurrente](QCPipeline-16-M15-LSTM-RV-Research-Python.ipynb) | Examiner où le LSTM améliore le portefeuille tout en dégradant la précision. | Master | [Programme du LSTM](scripts/m15_lstm_rv.py) |
| 17 | [Reprendre le test de DLinear](QCPipeline-17-M4-DLinear-Vol-SC-Validation-Python.ipynb) | Distinguer une erreur moyenne signée, une erreur quadratique et un avantage qui survit à la correction du biais. | Recherche | [Résultats appariés par date](scripts/results/m4_dlinear_vol_cluster_aligned.json) |
| 18 | [Reprendre le test du LSTM](QCPipeline-18-M15-LSTM-RV-SC-Validation-Python.ipynb) | Exiger la même cible, puis vérifier jusqu’à quel jour chaque modèle a pu observer le passé. | Recherche | [Version C#](QCPipeline-18-M15-LSTM-RV-SC-Validation-CSharp.ipynb) et [résultats appariés par date](scripts/results/m15_lstm_rv_cluster_aligned.json) |

## Approfondissements — Licence et master

### Le montant échangé

Votre portefeuille vaut 10 000 euros. Vous détenez 2 000 euros d’un fonds et le modèle en demande 2 100. Pour un coût de dix points de base, soit 0,1 % du montant négocié, quel montant allez-vous facturer ?

- Si vous complétez la position, vous achetez pour 100 euros et payez 0,10 euro.
- Si vous liquidez toute la ligne avant de la reconstituer, vous négociez pour 4 100 euros et payez 4,10 euros.

Cet exemple laisse de côté les variations de prix, les arrondis et les commissions minimales. Il suffit pourtant à expliquer pourquoi on veut voir **les quantités échangées** avant de juger une règle qui ajuste souvent ses positions.

Dans le [carnet 04](QCPipeline-04-L1-TSMOM-Python.ipynb), le momentum temporel privilégie un actif quand sa tendance passée est favorable. Sur la fenêtre de 126 jours, son ratio de Sharpe vaut 0,490 avant frais. Le témoin, un panier acheté à parts égales puis conservé, atteint 1,130. Le carnet calcule ensuite les frais de deux façons, **sur les mêmes positions**.

| Facture appliquée à 126 jours | Sharpe brut | Sharpe net | Témoin |
|---|---:|---:|---:|
| Chaque ligne modifiée compte comme un aller-retour complet | 0,490 | −5,074 | 1,130 |
| Seule la variation de la position est facturée | 0,490 | 0,245 | 1,130 |

Chaque jour, environ 18 positions sur 20 bougent, mais souvent de peu. À 126 jours, elles déplacent au total 8 % du capital. La première convention facture donc des montants que personne n’a échangés. La règle reste derrière son témoin dans les deux cas, aux quatre durées essayées. Ce qui change, c’est la prochaine question à poser. Un Sharpe de −5 invite à abandonner la règle. Un Sharpe qui perd un quart de point à cause des frais invite à chercher comment échanger moins souvent. Le [compte rendu de l’expérience](docs/L1_tsmom.md) donne les quatre durées et l’effet d’un coût plus élevé.

Le [carnet 05](QCPipeline-05-L2-Dual-Momentum-Python.ipynb) pose justement une autre question. Pourquoi s’intéresser à la hausse d’un actif pris isolément si l’on peut choisir parmi tous ceux du panier ? Il classe les titres et en retient cinq. La variante de double momentum ajoute une condition de performance absolue et peut attendre sur SHY, un fonds de titres du Trésor à court terme. À 252 jours, le classement seul atteint 0,828 de Sharpe net et la variante filtrée 0,814, pour un témoin à 1,142. Les deux méthodes, essayées à 63, 126 et 252 jours, restent toutes deux sous le témoin, et le filtre ne déplace jamais le résultat de plus de 0,023. Combien de fois a-t-il réellement envoyé une ligne vers SHY ? Comptez ces mois avant de conclure sur son utilité. Les [archives des expériences](scripts/_archive/README.md) indiquent quels calculs ont été repris et quelles pistes se sont arrêtées là.

### Le titre que l’on aurait choisi après coup

Une fois les résultats du [LSTM directionnel](QCPipeline-06-L3-Trend-Python.ipynb) affichés, il est tentant de retenir TLT à 252 jours. Pour ce fonds obligataire, le gain moyen de Sharpe atteint 0,465. Il dépasse deux fois la dispersion entre initialisations. Voilà précisément le résultat qu’on aurait aimé prévoir avant de regarder le tableau.

C’est la seule combinaison sur 75 qui franchisse le seuil. Pour cette ligne, le modèle classe correctement 46,3 % des mouvements, contre 55,1 % pour la réponse majoritaire. Des réponses moins souvent justes peuvent rapporter davantage si elles tombent sur les grands mouvements. Pour le vérifier, séparez les séances selon l’amplitude des rendements et regardez la position détenue la veille. Le verdict enregistré reste `INCONCLUSIVE`. Le protocole exigeait au moins 25 combinaisons favorables.

Et si l’on apprenait directement à acheter, attendre ou vendre ? Le [Decision Transformer](QCPipeline-07-L4-Decision-Transformer-Python.ipynb) imite une politique de tendance en tenant compte d’un objectif de rendement. À la date du choix, on peut fixer un objectif. Lui fournir à la place le rendement qui sera effectivement réalisé d’ici la fin du test lui révélerait une partie de l’avenir.

La reprise avec un objectif disponible à temps distingue les 26 symboles prévus des 25 réellement mesurés. Aucune graine n’a donné de modèle entraîné pour le VIX. Sur les autres symboles, la moyenne des Sharpes du réseau dépasse celle de l’achat conservé dans cinq cas. Aucun ne franchit le seuil de dispersion retenu. Le [cas de XRP](QCPipeline-08-XRP-DT-Foldwise-Research-Python.ipynb) permet de pousser le doute plus loin. Prenez les rendements d’une politique gagnante, changez tous leurs signes et comparez les carrés à ceux du témoin. La statistique de test reste à 0,758 pour les deux politiques. Que faudrait-il mettre au carré pour mesurer une erreur de direction ?

### Reconnaître un marché agité

Le [carnet 09](QCPipeline-09-HMM-Alpha-Research-Python.ipynb) cherche des régimes cachés dont les transitions expliqueraient les observations. Avant de donner un nom à un état, vérifiez combien de fois le modèle en est sorti. Sur le bitcoin avec quatre états, le journal signale des lignes de la matrice de transition de somme nulle et un ajustement invalide. Augmenter le nombre d’états peut laisser trop peu de transitions observées pour en estimer la fréquence.

Le [carnet 10](QCPipeline-10-HMM-Alpha-DM-Research-Python.ipynb) reprend le signal de régime. Son tableau oppose une règle fondée sur la variabilité entre graines à un test statistique. Son titre annonce un test de Diebold–Mariano, qui compare des erreurs de prévision. Le calcul effectué est celui de Ledoit et Wolf. Il porte sur la **différence des ratios de Sharpe** entre la stratégie et l’achat conservé, et tient compte de la dépendance entre les jours successifs. La règle entre graines ne retient aucune configuration. Avec dix points de base de frais, le test retient ETH avec trois états et SOL avec quatre, et laisse les sept autres cas indécis. Portez les frais à cinquante points de base : ETH redevient indécis (p = 0,35) et seul SOL passe encore. Une faible dispersion entre initialisations ne renseigne guère sur ce que donnerait une autre période de marché. Un test sur un seul historique non plus, surtout après neuf essais.

### Prévoir le risque plutôt que le sens

Un cours peut finir près de son point de départ après une journée agitée. En additionnant les carrés des variations logarithmiques observées à l’intérieur de la journée, on obtient une mesure de cette agitation, la [variance réalisée](scripts/realized_variance.py). Les variations de signes opposés s’y ajoutent. La volatilité en est la racine carrée.

Le modèle autorégressif hétérogène, ou **HAR**, résume la persistance du risque à plusieurs échelles. La [mise en œuvre](scripts/har_model.py) travaille sur le logarithme de la variance et mobilise les horizons d’un, cinq et vingt-deux jours. Le [carnet 02](QCPipeline-02-M16-HAR-Asymmetric-Semivariance-Python.ipynb) sépare les contributions des mouvements à la hausse et à la baisse. Sur BTC, après correction du biais des deux prévisions, l’erreur quadratique augmente de 0,52 % à un jour et diminue de 3,42 % à cinq jours et de 5,10 % à dix jours. Les deux derniers horizons passent le test. Répéter une régression déterministe par moindres carrés avec quatre graines ne fournit qu’un seul ajustement par fenêtre.

Le [carnet 12](QCPipeline-12-M5-HMM-Regime-Research-Python.ipynb) propose de changer de coefficients avec le régime. Lisez la figure de gauche à droite. Au-dessus de zéro, le modèle de régime réduit l’erreur du HAR ordinaire. En dessous, il l’augmente.

[![Pour BTC et ETH, les barres sont positives à un jour, négatives à cinq jours et plus négatives encore à dix jours, jusqu’à −53 % pour ETH.](assets/readme/mltp-hmm-regime.png)](QCPipeline-12-M5-HMM-Regime-Research-Python.ipynb)

Sur un horizon court, détecter un épisode turbulent peut être utile. Sur dix jours, il faut aussi anticiper combien de temps il durera. L’[étude élargie](docs/M5_HMM_REGIME.md) retrouve un gain de précision à un jour sur six actifs parmi sept après correction du biais. Pourtant, dans [l’essai de portefeuille](docs/M5_STRATEGY_VOLTARGET.md), un signal témoin vieux de cinq jours bat lui aussi la référence dans un des essais. Ce contrôle invalide l’attribution du gain à la fraîcheur de l’information.

Dans le [carnet 13](QCPipeline-13-M9-TFT-Vol-Research-Python.ipynb), la grandeur mesurée change encore. Le *Temporal Fusion Transformer* est jugé sur sa capacité à prévoir une direction. La ligne à zéro marque l’égalité avec une règle qui répond toujours la classe majoritaire.

[![Écart de justesse du TFT par rapport à la classe majoritaire. Les courbes démarrent sous zéro et se rapprochent du témoin lorsque la taille d’apprentissage augmente.](assets/readme/mltp-tft-vol.png)](QCPipeline-13-M9-TFT-Vol-Research-Python.ipynb)

Entre la première et la dernière fenêtre, l’apprentissage passe de 708 à 2 832 exemples pour le bitcoin, et l’écart moyen des six configurations de −5,69 à +0,39 points de pourcentage. La période évaluée a changé en même temps. Pour isoler le rôle de la taille, gardez la dernière période de test et raccourcissez progressivement l’historique disponible en amont. Dans le tableau publié, les six comparaisons restent indécises.

## Installation et prérequis

### Un premier essai local

Partez du dossier `MyIA.AI.Notebooks/QuantConnect/ML-Training-Pipeline/`. Dans un environnement Python isolé, installez les dépendances de la classification. Le premier essai utilise des cours générés sur place.

```bash
python -m pip install numpy pandas scikit-learn joblib
python scripts/validate_training_package.py --script train_classification.py --verbose
```

Le [validateur](scripts/validate_training_package.py) contrôle les imports, appelle le programme avec `--dry-run` et examine la sauvegarde la plus récente. Il lit `metadata.json` et cherche un fichier `model.*`. Il reste à recharger les poids et à vérifier une prévision. Dans cet essai, le journal de classification indique que sur les 500 observations synthétiques, 352 servent à ajuster le modèle et 89 à le tester. Cherchez à quelle étape disparaissent les autres. Vérifiez la présence d’un nouveau dossier horodaté sous `checkpoints/classification/`. Un ancien modèle resté sur le disque pourrait autrement prêter à confusion.

Ouvrez maintenant le [carnet 01](QCPipeline-01-ML-Research-Template-Python.ipynb). Sa sortie part de 3 000 observations et affiche une table de 2 800 lignes et 38 colonnes après transformation. Dans la dernière étape, le carnet n’a trouvé aucun modèle sauvegardé à évaluer. Les fichiers de votre propre essai et le répertoire depuis lequel vous ouvrez le carnet déterminent ce que vous y verrez.

### Vos premières séquences

Pour isoler l’effet des indicateurs, ouvrez Python dans [`scripts/`](scripts/) et ne changez ni les prix ni la longueur des séquences.

```python
from data_utils import generate_synthetic_data
from features import FeatureEngineer
from sequence_utils import build_sequences

prix = generate_synthetic_data(500)
groupes = FeatureEngineer.ALL_INDICATORS
for choix in (groupes[:9], groupes):
    table = FeatureEngineer(lookback=20, indicators=choix).transform(prix)
    X, y, noms = build_sequences(table, seq_len=30)
    print(table.shape, X.shape)
```

| Indicateurs | Table avec la cible | Séquences, pas de temps, variables |
|---|---|---|
| Neuf premiers groupes | `(440, 19)` | `(410, 30, 18)` |
| Tous les groupes | `(300, 38)` | `(270, 30, 37)` |

Les [indicateurs](scripts/features.py) de rendement, de volume, de volatilité et de tendance n’ont pas tous la même mémoire. En ajouter élimine des lignes au début de la série. La [construction des séquences](scripts/sequence_utils.py) réserve ensuite une colonne à la cible et trente lignes de passé à chaque exemple. Si un modèle enrichi fait mieux, a-t-il bénéficié des nouvelles variables ou de l’absence des 140 premières séquences ? Recommencez sur les seules dates communes.

### Des cours réels à la sauvegarde

Revenez au dossier du pipeline. Vérifiez le format des cours d’ouverture, de plus haut, de plus bas, de clôture et des volumes avec [le lecteur de données](scripts/data_utils.py). Pour une étude sur SPY, placez les CSV `SPY_*.csv` dans `../datasets/yfinance/` et contrôlez les dates en double, la période couverte et les ajustements de prix. Pour la variance réalisée, le [lecteur intrajournalier](scripts/intraday_loader.py) donne accès à une autre fréquence. Les caches Parquet demandent un moteur de lecture tel que `pyarrow` ou `fastparquet`.

Sur une machine personnelle disposant des fichiers voulus, voici le passage à la classification sur historique. Conservez une copie des données et réservez une période finale qui n’intervient dans aucun réglage.

```bash
python scripts/train_classification.py --data-dir ../datasets/yfinance --symbol SPY --start 2010-01-01
```

Avec PyTorch installé, `python scripts/validate_training_package.py --verbose` appelle également les essais courts du [LSTM](scripts/train_lstm.py), du [Transformer](scripts/train_transformer.py) et de [l’agent DQN](scripts/train_dqn_rl.py). Ces essais réalisent de véritables calculs et écrivent des fichiers. Les dépendances varient ensuite avec la méthode, notamment `arch` pour GARCH et `hmmlearn` pour les modèles de Markov cachés.

Sur une machine partagée, lisez d’abord [le guide des lanceurs](scripts/launchers/README.md). Sur `ai-01`, utilisez le superviseur commun pour chaque entraînement, même court. Contrôlez séparément la mémoire système, la mémoire vidéo et la température. Les chemins des données, l’interpréteur et la sélection du GPU dépendent de l’hôte. Vérifiez dans le journal que le processus d’entraînement lui-même reste supervisé.

<details>
<summary>Retrouver les programmes par expérience et les traces à conserver</summary>

| Question | Où regarder |
|---|---|
| Quelles informations circulent entre actifs ? | [Construction du panier](scripts/build_dataset_v2.py), [réseaux sur graphes](scripts/train_gnn.py), [graphe multivarié](scripts/train_mtgnn.py) et [attention spatio-temporelle](scripts/train_stgat.py) |
| Comment représenter une série ? | [PatchTST](scripts/train_patchtst.py) découpe les séries en segments, [iTransformer](scripts/train_itransformer.py) rapproche les variables, [Mamba](scripts/train_mamba.py) maintient un état. |
| Peut-on changer de modèle avec le marché ? | [Experts par régime](scripts/train_moe_regimes.py), [régime de volatilité](scripts/train_volatility_regime.py) et [évaluation par régime](scripts/eval_finstsb.py) |
| Comment établir un témoin de risque ? | [GARCH réajusté](scripts/garch_baseline.py), [HAR](scripts/train_har_baseline.py), [variance et sauts](scripts/m12_har_rv_j.py), [changement de régime](scripts/m13_ms_har.py) et [HEAVY](scripts/m14_heavy.py) |
| Comment convertir la prévision en exposition ? | [Simulation HAR et Kelly](scripts/simulate_har_kelly.py), [prise en compte des frais](scripts/m11g_fee_aware_kelly.py) et [test de différence de Sharpe](scripts/m11c_sharpe_test.py) |
| Que reste-t-il à tester sur un modèle déjà ajusté ? | [Évaluation des sauvegardes](scripts/eval_existing_checkpoints.py), [Decision Transformer](scripts/eval_rl_dt.py), [Chronos-Bolt](scripts/eval_chronos_bolt.py) et [Kronos](scripts/eval_kronos_zeroshot.py) |

- **Pour reprendre un calcul**, cherchez sous `checkpoints/` le dossier horodaté, les paramètres dans `metadata.json` et les poids dans `model.pt` ou `model.joblib` selon la famille. Gardez aussi l’ordre des variables, la normalisation, la graine et l’empreinte des données. Ne chargez que des fichiers de provenance sûre. Le [module de sauvegarde](scripts/checkpoint_utils.py) détaille les champs PyTorch.
- **Pour expliquer une exécution**, rapprochez les paramètres annoncés des dimensions, des avertissements et de la durée consignés dans les journaux sous `outputs/` quand le lanceur les produit.
- **Pour citer une mesure**, retrouvez la ligne du [registre](REGISTRY.md), la version du protocole et le fichier de résultats correspondant. Beaucoup d’expériences ont un dossier sous [`scripts/results/`](scripts/results/). D’autres y conservent un manifeste et laissent les séries volumineuses hors dépôt.

</details>

## Pour aller plus loin — Recherche

### Trois lectures d’une même prévision

Revenons au bitcoin. Le [premier essai de DLinear](QCPipeline-11-M4-DLinear-Vol-Research-Python.ipynb) compare un modèle linéaire à la référence HAR. La barre du bitcoin est de loin la plus haute. C’est aussi l’actif pour lequel la série est la plus longue.

[![Réduction moyenne de l’erreur quadratique par actif. BTC dépasse 27 % sur 2 278 jours. Les autres barres restent sous 8 %, avec 1 495 jours pour ETH et 725 pour les séries les plus courtes.](assets/readme/mltp-dlinear-vol.png)](QCPipeline-11-M4-DLinear-Vol-Research-Python.ipynb)

Si la longueur était décisive, que devrait-il arriver quand on ramène BTC à la fenêtre commune ? Le graphique suggère cette expérience sans en donner le résultat. Avant de la mener, il reste à décider ce que signifierait « battre HAR ».

Imaginez deux erreurs successives de +3 et −3 pour un modèle, de +1 et +1 pour un autre. Le premier se trompe en moyenne de zéro si l’on conserve les signes. En moyenne des carrés, il perd par 9 contre 1. Le second présente un biais constant qu’on pourrait chercher à estimer sur le passé. Si l’on retire la moyenne de chacune des deux séries d’erreurs, il ne reste plus aucune dispersion dans la seconde. Ces calculs répondent à trois questions différentes.

Voici les lectures successives du [carnet 17](QCPipeline-17-M4-DLinear-Vol-SC-Validation-Python.ipynb) sur BTC. Les pourcentages indiquent la réduction de l’erreur quadratique de DLinear par rapport au témoin de la ligne. Le test porte sur la perte nommée dans la première colonne.

| Perte comparée au fil des dates | Un jour | Cinq jours | Dix jours | Résultat du test combiné |
|---|---:|---:|---:|---|
| [Erreur signée](scripts/results/m4_dlinear_vol_btc_sc.json) | 15,3 % | 28,3 % | 38,3 % | Aucun horizon retenu |
| [Carré de l’erreur](scripts/results/m4_dlinear_vol_btc_sc_mse.json) | 15,3 % | 28,3 % | 38,3 % | Les trois horizons passent |
| [Erreurs recentrées, témoin corrigé](scripts/results/m4_dlinear_vol_btc_sc_debiased_recentered.json) | 10,1 % | 7,3 % | 3,7 % | Un et cinq jours passent, dix jours reste indécis |

**Les deux premières lignes ont les mêmes erreurs quadratiques.** La première soumet au test statistique les erreurs signées, dont les moyennes renseignent sur le biais. La deuxième teste les carrés et répond à la question de précision. La troisième examine la part qui résiste au retrait du biais. À dix jours, l’erreur quadratique moyenne de HAR passe de 0,571 à 0,368. Une part importante de l’avance apparente s’expliquait donc par un défaut du témoin.

La dernière cellule de calcul du carnet vérifie le verdict directement sur les lignes par graine. Elle rejette d’abord une configuration si le test centré donne le modèle perdant pour une graine. Pour établir un gain, elle demande ensuite une réduction moyenne au moins égale à deux fois son écart-type entre graines et une valeur p médiane inférieure à 0,05. À dix jours, cette dernière vaut 0,102. C’est ce qui manque au gain de 3,7 %. En appliquant la [comparaison par date sur sept actifs](scripts/results/m4_dlinear_vol_cluster_aligned.json), seuls les résultats à un et cinq jours sur BTC résistent au contrôle du biais.

Le recentrage sur les erreurs observées permet de diagnostiquer l’origine d’un écart. Pour corriger effectivement la prévision du lendemain, il faudra encore estimer le biais à partir de réponses déjà connues à la date du calcul.

### Deux méthodes peuvent viser des jours différents

Le même problème de comparaison se pose pour les méthodes qui cherchent à isoler les sauts de cours ou à mémoriser les fluctuations passées. Dans les deux figures suivantes, l’abscisse augmente quand **l’erreur augmente** par rapport à HAR. L’ordonnée augmente quand **le Sharpe s’améliore**. Cherchez d’abord les points en haut à droite.

[![HAR-RV-J face à HAR. Plusieurs points à dix jours se trouvent au-dessus de zéro malgré de fortes hausses de l’erreur quadratique.](assets/readme/mltp-har-rv.png)](QCPipeline-15-M12-HAR-RV-J-Research-Python.ipynb)

Dans [HAR-RV-J](QCPipeline-15-M12-HAR-RV-J-Research-Python.ipynb), séparer les sauts du reste de la variation peut modifier le poids investi aux dates les plus importantes pour le portefeuille. Les points bleus invitent à examiner ces dates. La [reprise par actif](docs/M12_HAR_RV_J.md) ne retient toutefois aucun des sept actifs selon son critère de supériorité.

[![LSTM face à HAR. Le nuage s’étend surtout du côté des erreurs plus fortes, avec des écarts de Sharpe tantôt positifs, tantôt négatifs.](assets/readme/mltp-lstm-vol.png)](QCPipeline-16-M15-LSTM-RV-Research-Python.ipynb)

Dans le [carnet 16](QCPipeline-16-M15-LSTM-RV-Research-Python.ipynb), la couche cachée du LSTM a une largeur de 32. Avec les frais de 50 points de base du protocole, 44 des 84 écarts de Sharpe sont positifs. Le test de signe donne p = 0,372. À un jour, le test sur les erreurs quadratiques donne une valeur p médiane de 0,027, cette fois **en défaveur du LSTM**. Plusieurs lignes partagent le même actif et les mêmes jours. Compter les lignes ne suffit pas à compter les expériences indépendantes.

Le [carnet 18](QCPipeline-18-M15-LSTM-RV-SC-Validation-Python.ipynb) étudie une largeur de 64. Son [premier tableau en perte quadratique](scripts/results/m15_lstm_rv_btc_sc_mse/results.json) retient cinq et dix jours sur BTC. La suite montre pourquoi il faut revenir aux dates.

Imaginez qu’une période de test se termine un vendredi. Un programme retire les dernières prévisions dont la réponse dépasserait cette limite. L’autre recommence une nouvelle série à la période suivante. En décalant une liste d’une ligne, vous risquez de comparer le dernier jour disponible d’une période au premier de la suivante. Vérifiez pour chaque prévision les trois dates suivantes.

1. Jusqu’à quel jour le modèle disposait-il des observations ?
2. À quelle date commence la fenêtre à prévoir ?
3. À quelle date se termine-t-elle et quelle valeur a-t-on finalement mesurée ?

La [reprise appariée](scripts/results/m15_lstm_rv_cluster_aligned.json) retrouve les origines communes dans le calendrier complet et vérifie l’égalité des cibles. À chaque couple actif et horizon, le rapport des variances d’erreur LSTM sur HAR dépasse un. Il s’étend de 1,12 à 1,34. Les deux anciens gains disparaissent. Il reste pourtant un jour à expliquer. Pour une fenêtre commençant au jour `t`, HAR exploite les données jusqu’à `t−1` et le LSTM jusqu’à `t−2`. Pour isoler la contribution de l’architecture, donnez-leur ensuite le même dernier jour d’information.

### Ce que rapporte une combinaison

Le [carnet 14](QCPipeline-14-M11e-Ensemble-Research-Python.ipynb) réunit plusieurs règles d’investissement. L’ensemble équipondéré améliore le Sharpe de la règle K60 dans 20 cas sur 35. L’écart médian, +0,023, suffit à faire afficher `HELPS` au programme. Le test de signe donne p = 0,250. Aucune des 35 comparaisons à K60 ne passe au seuil de 5 %.

[![Distributions du Sharpe. La médiane de K30 est plus haute que celle de K60. Celle de l’ensemble se situe près du ciblage de volatilité et de l’achat conservé.](assets/readme/mltp-ensemble.png)](QCPipeline-14-M11e-Ensemble-Research-Python.ipynb)

La médiane de K30 atteint −0,380, celle de K60 −0,633 et celle de l’ensemble −0,802. Comment l’ensemble peut-il devancer K60 dans la majorité des cas et avoir une médiane plus basse ? Classez chaque colonne séparément, puis calculez les différences ligne par ligne avant de les classer. Les observations centrales n’ont aucune raison de tomber sur les mêmes marchés.

La [décomposition de la stratégie composite](docs/L5_vol_targeted_composite.md) offre une autre manière de juger un assemblage. Retirez tour à tour le filtre de tendance et l’ajustement de l’exposition au risque. Dans cet essai, le portefeuille complet L5 réalise une volatilité de 10,3 % pour une cible de 10 %, contre 16,6 % pour la référence S4. Sans filtre de tendance, la différence de Sharpe avec S4 se réduit à −0,025. Pour qui cherche à limiter le risque, cet écart a un sens même si le Sharpe ne s’améliore pas.

### Que reste-t-il d’un entraînement terminé ?

Dans les expériences de renforcement DAPO et GRPO, le modèle produit des réponses sous une limite de longueur. Si les réponses tronquées sont masquées dans le calcul de la perte, une exécution peut aller à son terme avec très peu de mises à jour utiles. Le [diagnostic de saturation](scripts/analyse_dapo_saturation.py) se refait directement sur les journaux enregistrés.

```bash
python scripts/analyse_dapo_saturation.py scripts/results/m19_minicpm5_grpo/*_seed*.json scripts/results/m19_minicpm5_grpo/summary.json
```

Le programme sépare les fichiers par modèle et met de côté le résumé, qui ne correspond à aucune graine. Sur les essais `minicpm5` avec une limite de 384 jetons, seules deux étapes sur cent ont un gradient non nul pour une graine, une pour l’autre. Avant de comparer les gains d’évaluation, demandez combien de fois chaque modèle a réellement pu apprendre.

Le [tableau par modèle](scripts/results/m19_minicpm5_grpo/saturation_par_bras.json) applique le seuil inclusif de 95 % de saturation. À effectif pair, il retient le verdict le moins sévère des deux graines centrales une fois leurs verdicts ordonnés. Le gain par étape prend la médiane des rapports calculés par graine. Lorsque le nombre médian d’étapes avec gradient est inférieur à un, ce gain reste indéterminé.

### Après le choix

Supposons que vous ayez retenu un modèle, une règle d’exposition et une convention de frais. À quelle date ont-ils cessé de changer ? Le [suivi en ombre](shadow/README.md) commence à cette date de gel. On rejoue ensuite le code fixé sur un historique qui s’allonge. Pour examiner les relevés disponibles sans solliciter un marché, utilisez cette commande depuis le dossier du pipeline.

```bash
python scripts/shadow_replay.py --registry shadow/registry.json --csv shadow/passes.csv validate
```

Retrouvez `levetf-base` dans [les passages acceptés](shadow/passes.csv). Les trois premières lectures portent sur 3, 14 puis 35 rendements. La dernière contient les premiers. Additionner leurs rendements compterait plusieurs fois les mêmes jours. Pour juger la variante que la première baisse vous aura inspirée, il faudra inscrire une autre règle, lui donner sa propre date de départ et lui laisser rencontrer des séances que vous ne connaissez pas encore.

## Ressources — Tous niveaux

- [Programmes, commandes et verdicts](docs/PIPELINE_DETAIL.md) pour retrouver le tableau des résultats carnet par carnet, la liste des programmes d’entraînement, les indicateurs, le format des sauvegardes et les commandes prévues pour une carte graphique.
- [Manifeste des figures](assets/readme/MANIFEST.md) pour retrouver le carnet et la cellule à l’origine de chaque diagnostic.
- [Plan d’apprentissage](CURRICULUM.md) et [analyse des expériences](docs/Curriculum_V2_Meta_Analysis.md) pour retrouver l’ordre des hypothèses. Certaines conclusions ont évolué depuis. Recherchez les nouvelles évaluations dans le [registre](REGISTRY.md) et comparez les manifestes associés.
- [État des stratégies](../../../docs/qc/qc-strategies-status.md), [série Python](../Python/README.md) et [projets](../projects/README.md) pour passer de l’expérience locale à la simulation d’ordres avec un univers, des horaires et des coûts explicites.
- [Catalogue des cours](../../../COURSE_CATALOG.generated.md) pour situer la série dans le parcours général.
