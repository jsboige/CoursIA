<!-- CATALOG-STATUS
series: QuantConnect-research
pedagogical_count: 0
breakdown: 
maturity: 
-->

# Recherche quantitative — que reste-t-il du signal après le test ?

[↑ QuantConnect](../README.md) · [← Cours Python](../Python/README.md) · [→ Entraînement des modèles](../ML-Training-Pipeline/README.md)

Ce laboratoire réunit des recherches quantitatives en Python : simulations synthétiques, études locales sur données de marché et carnets QuantBook exécutés dans l'environnement QuantConnect. Il couvre notamment les facteurs, l'allocation, la volatilité et l'apprentissage par renforcement ; les verdicts sont à lire avec leurs données, leurs témoins et leurs frais.

## Que reste-t-il du signal après le test ?

Sur une séance de marché fictive, vous avez introduit vous-même une oscillation de trente minutes. Allez-vous la retrouver dans le bruit ? Dans le premier carnet, en [Python](QCResearch-01-Intraday-Volume-Periodicity-Python.ipynb) ou en [Rust](QCResearch-01-Intraday-Volume-Periodicity-Rust.ipynb), à l'amplitude 0,25, cette fréquence arrive en tête onze fois sur vingt. Vous savez pourtant qu'elle est présente à chaque essai. Retirez-la et rejouez les mêmes tirages de bruit. Elle n'arrive plus jamais en tête. Le [script de simulation](intraday_volume_periodicity.py) permet de refaire ce contrôle sans ouvrir le carnet.

Sur les cours historiques, vous perdez ce privilège. Même quand une régularité apparaît, il reste à établir qu'on aurait pu la reconnaître à temps, puis qu'elle aurait justifié les transactions nécessaires. C'est le trajet du laboratoire, des effets de calendrier aux décisions d'un agent qui apprend à répartir un portefeuille.

## Comment lire ce README — Découverte

Suivez [votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture). Pour un premier essai sans données de marché, ouvrez **01**. Pour apprendre à lire un résultat incertain, rapprochez **02**, **06** et **14**. Si vous travaillez sur la volatilité, lisez **15 à 18** ensemble. Pour étudier l'apprentissage par renforcement, commencez par la dernière table de diagnostic de **21**, puis remontez jusqu'au choix des actions.

### Objectifs d'apprentissage

1. **Construire** une variable à partir de l'information disponible à la date de décision.
2. **Comparer** une règle à un témoin sur des périodes ultérieures, avec les mêmes frais.
3. **Expliquer** ce qui, dans un résultat, dépend de l'échantillon, de la mesure choisie ou de la manière de décider.

## Parcours principal — Licence

Les carnets sont en Python ; le premier existe aussi en Rust. La dernière colonne indique la provenance des données ou le calcul à examiner de près. Le [guide d'exécution](#données-et-environnement) précise ce qu'il faut réunir pour reproduire une expérience.

| # | Notebook | Ce qu'on y apprend | Public | Pour approfondir |
|---|---|---|---|---|
| 01 | [Le volume au fil de la séance](QCResearch-01-Intraday-Volume-Periodicity-Python.ipynb) · [jumeau Rust](QCResearch-01-Intraday-Volume-Periodicity-Rust.ipynb) | Retrouver la période injectée par transformée de Fourier, puis retirer le signal pour compter les fausses détections. | Initiation | Simulation sur CPU |
| 02 | [Le jour de la semaine](QCResearch-02-Day-Of-Week-Python.ipynb) | Choisir le jour sur le passé et comparer la règle à la détention continue après frais. | Initiation | [Le coût des allers-retours](#le-prix-dune-régularité) |
| 03 | [Le mois de l'année](QCResearch-03-Month-Of-Year-Python.ipynb) | Déplacer la fenêtre d'apprentissage et voir le meilleur mois changer. | Initiation | Données téléchargées |
| 04 | [Le changement de mois](QCResearch-04-Turn-Of-Month-Python.ipynb) | Délimiter les séances de fin et de début de mois, puis chiffrer le coût des entrées et sorties. | Licence | Données téléchargées |
| 05 | [Le sommet des 52 dernières semaines](QCResearch-05-Fifty-Two-Week-High-Python.ipynb) | Classer des titres selon leur distance au sommet. Les titres sont une liste fixe, choisie aujourd'hui. | Licence | Comparaison entre titres |
| 06 | [La volatilité propre à chaque actif](QCResearch-06-Idio-Vol-Anomaly-Python.ipynb) | Retirer la composante de marché et comparer les groupes extrêmes à des portefeuilles tirés au hasard. | Licence | [Test par permutation](#le-prix-dune-régularité) |
| 07 | [Qualité et faible volatilité](QCResearch-07-Quality-Lowvol-Python.ipynb) | Demander si le classement mensuel justifie de s'écarter d'une répartition à parts égales. | Licence | Panier local |
| 08 | [Répartir le risque](QCResearch-08-Risk-Parity-Python.ipynb) | Pondérer selon l'inverse de la volatilité et identifier ce qui manque pour égaliser les contributions au risque. | Licence | Rôle des corrélations |
| 09 | [Combiner facteurs et allocation](QCResearch-09-Composite-FF-AW-Python.ipynb) | Varier les poids du mélange et repérer les essais qui reproduisent exactement le même résultat. | Licence | CSV ou téléchargement |
| 10 | [Tendance et régime de marché](QCResearch-10-Composite-Mom-Regime-Python.ipynb) | Déterminer ce qu'un filtre de régime apporte à une règle fondée sur les rendements passés. | Licence | CSV ou téléchargement |
| 11 | [Quand une paire change de régime](QCResearch-11-Regime-Pairs-Python.ipynb) | Comparer un modèle à deux régimes à un écart standardisé sur les cinq paires retenues. | Master | Résultat incertain après frais |
| 12 | [La prime de volatilité](QCResearch-12-VRP-Putwrite-Python.ipynb) | Passer d'un écart de volatilité à une simulation où l’on vend une protection contre la baisse. | Licence | Primes modélisées |
| 13 | [Rang de volatilité et prix d'exercice](QCResearch-13-IV-Rank-Strike-Clusters-Python.ipynb) | Distinguer le calcul local fondé sur le VIX des résultats rapportés sur des chaînes d'options. | Master | Extension avec QuantBook |
| 14 | [Le retournement à court terme](QCResearch-14-ST-Reversal-Python.ipynb) | Vérifier si les perdants récents rebondissent assez pour couvrir la rotation du portefeuille. | Licence | Cinq fenêtres successives |
| 15 | [Volatilité réalisée et sauts](QCResearch-15-M12-HAR-RV-J-Python.ipynb) | Ajouter des sauts au modèle autorégressif HAR et comparer ses prévisions à plusieurs horizons. | Master | QuantBook, données horaires |
| 16 | [Passer à la minute](QCResearch-16-M12-HAR-RV-J-Minute-Python.ipynb) | Lire le protocole de collecte à plus haute fréquence. Les cellules de calcul sont sans sortie. | Master | QuantBook, données minute |
| 17 | [Deux résolutions sur le bitcoin](QCResearch-17-M12-HF-BTC-Local-Python.ipynb) | Vérifier si l'écart entre les deux fréquences persiste quand on retire les sauts du modèle. | Master | [Historiques locaux](#la-cible-de-la-prévision) |
| 18 | [Comparer les erreurs de prévision](QCResearch-18-M12-HF-DM-Test-Python.ipynb) | Apparier les jours et rééchantillonner par blocs pour tenir compte de la dépendance temporelle. | Master | [Choix de la cible](#la-cible-de-la-prévision) |
| 19 | [Prévoir la direction du bitcoin](QCResearch-19-BTC-ML-Python.ipynb) | Confronter la proportion de prévisions justes d'une forêt aléatoire au rendement de la règle qui les utilise. | Licence | QuantBook |
| 20 | [Combiner des prévisions](QCResearch-20-M11ef-Ensemble-Python.ipynb) | Voir pourquoi trois succès sur quatre actifs laissent une grande incertitude sur la fréquence des succès. | Master | QuantBook, test des signes |
| 21 | [Une table de décisions](QCResearch-21-RL-Intro-Python.ipynb) | Repérer l'action que choisit le Q-learning devant une situation inconnue. | Licence | [Les états inconnus](#quand-la-table-est-vide) |
| 22 | [Apprendre une politique avec PPO](QCResearch-22-RL-PPO-Python.ipynb) | Remplacer la table par un réseau en NumPy et comparer plusieurs initialisations. | Licence | Panier local |
| 23 | [Que faut-il récompenser ?](QCResearch-23-RL-Reward-Shaping-Python.ipynb) | Changer l'objectif à données fixes et observer ce qui reste du meilleur essai après répétition. | Master | Téléchargement et PyTorch |
| 24 | [Répartir entre plusieurs actifs](QCResearch-24-RL-Multi-Asset-Python.ipynb) | Produire des poids dont la somme vaut un et contrôler les dates vues pendant l'apprentissage. | Master | [Frontière du test](#quand-la-table-est-vide) |
| 25 | [Corriger une allocation existante](QCResearch-25-RL-Tactical-Overlay-Python.ipynb) | Mesurer ce que rapporte une correction tactique après avoir payé les rééquilibrages. | Master | Panier local et PyTorch |
| 26 | [Comparer des actions par groupe](QCResearch-26-RL-GRPO-Python.ipynb) | Calculer un avantage relatif avec GRPO et confronter la politique à l'équipondération. | Master | Panier local et PyTorch |
| 27 | [Les états de corrélation](QCResearch-27-Correlation-States-Python.ipynb) | Regrouper les matrices qui se ressemblent puis tester séparément la prévision du risque et son usage dans une allocation. | Master | [Du diagnostic à la décision](#du-diagnostic-à-la-décision) |

### Repères de verdict et de provenance

Ces repères complètent le parcours sans remplacer les diagnostics de chaque carnet. `NO BEATS` signifie que le témoin n'est pas battu selon le protocole étudié ; `INCONCLUSIVE` ne prouve ni gain ni absence générale d'effet. Les nombres d'inventaire actuels appartiennent au catalogue généré.

| Carnets | Type et données | Résultat ou statut dans les carnets |
|---|---|---|
| 01 | Local, simulation NumPy | Illustration synthétique, sans verdict de marché. |
| 02 à 05 | Local, cours téléchargés avec `yfinance` | Effets calendaires 02–04 et sommet à 52 semaines 05 : `NO BEATS` net de coûts. |
| 06 | Local, panier CSV | Volatilité idiosyncratique : `INCONCLUSIVE`. |
| 07 à 10, 12 | Local, panier ou cours téléchargés selon le carnet | Facteurs, allocation et composites : `NO BEATS` pour 07 à 10 ; Put-Write de 12 : `NO BEATS`. |
| 11 | Local, cours téléchargés | Paires et régimes : `INCONCLUSIVE` net de 10 points de base. |
| 13 | Local, VIX/SPY et résultats QuantConnect rapportés | Facteurs étudiés : `NO BEATS`. |
| 14 | Local | `NO BEATS` sur les cinq fenêtres de test, avec les frais du carnet. |
| 15, 16, 19, 20 | QuantBook, données crypto QuantConnect | 15 : `NO BEATS` ; 16 présente des cellules de calcul sans sortie ; 20 : `NO BEATS` à 50 points de base. |
| 17, 18 | Local, historiques bitcoin possédés | Comparaison minute/horaire et test des erreurs : lire aussi les limites de cible ci-dessous. |
| 21 à 26 | Local, panier ou téléchargement selon le carnet | Prototypes RL ; `NO BEATS` pour chacun, sous le protocole du carnet. |
| 27 | Local, cours téléchargés | États de corrélation : `NO BEATS` net de coûts pour l'allocation étudiée. |

## Approfondissements — Licence avancée

### Le prix d'une régularité

Dans **02**, le mardi arrive en tête sur chacune des cinq périodes d'apprentissage. Le choix du jour est remarquablement stable. Pourtant, sur les périodes qui suivent, le ratio de Sharpe net vaut −1,023 pour la règle et 0,863 pour la détention continue. Ce ratio rapporte l'excédent de rendement à sa variabilité. Pour mesurer la part des frais, le carnet fixe ensuite une autre règle, acheter le lundi, sur tout l'historique. Son ratio passe de 0,379 à −0,850 quand le coût passe de zéro à dix points de base, soit 0,10 %.

Dans **06**, le portefeuille qui achète un groupe et vend l'autre affiche bien un ratio net positif de 0,183. Reste à savoir si le classement des titres y est pour quelque chose. Sur 132 mois, le test de Newey-West donne p = 0,45 ; le test de randomisation donne une valeur p de 0,158 sur cent permutations. Cette étude de volatilité idiosyncratique (IVOL) reste `INCONCLUSIVE`. Dans **14**, aucune des cinq fenêtres de test ne place la règle devant son témoin après frais. La mention `NO BEATS` se lit toujours avec le témoin et les critères du carnet.

Les effets calendaires de **02–04** se lisent brut et net de coûts de transaction, en *walk-forward* avec un test de significativité, notamment Diebold-Mariano (DM) pour **04**. En **05**, l'étude porte sur le plus-haut à 52 semaines, thème de George et Hwang, *The 52-Week High and Momentum Investing* (2004). En **11**, 55 grandes capitalisations liquides hors Mag7 servent à comparer hors échantillon un modèle de Vasicek à deux régimes et filtre de Hamilton à un z-score classique ; le résultat rapporté reste `INCONCLUSIVE` après 10 points de base de coûts (voir l'[article QuantConnect Research 21678](https://www.quantconnect.com/research/21678/)). En **13**, les résultats rapportés sur IV-Rank et disponibilité des prix d'exercice renvoient à l'[article QuantConnect Research 18766](https://www.quantconnect.com/research/18766/).

### La cible de la prévision

Le modèle de **15** résume les fluctuations passées sur plusieurs durées. Faut-il en extraire les mouvements brusques ? Sur les données horaires de QuantBook, la variante avec sauts devance le modèle simple dans sept comparaisons sur vingt et une. Pour la version minute, **16** signale un incident de transfert. On peut en étudier le code. Pour lire une comparaison effectivement calculée, passez au bitcoin de **17**.

En passant de l'heure à la minute, soit de 24 à 1 440 barres par jour, l'écart médian de Sharpe vaut +0,5477 avec les sauts et +0,5496 sans eux. [QCResearch-17](QCResearch-17-M12-HF-BTC-Local-Python.ipynb) cite Andersen, Bollerslev, Diebold et Labys (2003), *Modeling and Forecasting Realized Volatility*, pour la variance réalisée qu'il compare aux prévisions. Les historiques commencent à des dates différentes. **18** retient les jours communs et demande aux deux modèles de prévoir la même cible, la variance réalisée calculée à la minute. À l'horizon d'un jour, les erreurs quadratiques moyennes valent respectivement 0,409 et 0,867 pour les prévisions minute et horaire. Dans **18**, le test de Diebold-Mariano avec variance HAC affiche une p-valeur arrondie à 0,0000 ; cet affichage ne signifie pas une probabilité exactement nulle. Le test sur les écarts de perte et le rééchantillonnage par blocs concordent. Cette cible peut favoriser le modèle qui utilise la même fréquence. Si l'on compte plutôt les victoires sur cinq fenêtres successives, cinq succès sur cinq ne donnent encore qu'une valeur p de 0,0625 au test bilatéral des signes. Que donnerait la comparaison avec une troisième fréquence de référence ?

### Quand la table est vide

Dans **21**, sur les 846 journées de test, 745 conduisent à un état que l'agent n'a jamais rencontré. Il prend chaque fois une position vendeuse. Avant d'interpréter cette apparente conviction, regardez dans quel ordre les actions figurent dans la table et laquelle l'emporte lorsque tous les scores sont nuls.

**Exercice.** Remplacez cette décision par une position neutre pour les seuls états inconnus. Gardez les dates, les frais et les autres actions fixes. Quelle part du changement de résultat peut-on attribuer à cette seule convention ?

En **23**, la récompense fondée sur le ratio de Sharpe devance le témoin pour une seule des quatre initialisations. En **24**, vérifiez aussi les observations utilisées. La première démonstration entraîne la politique sur tout `returns_arr`, période de test comprise. Pour une comparaison hors échantillon, lisez la boucle qui entraîne chaque politique sur `train_data`. Le ratio moyen y atteint 1,741 contre 1,743 à parts égales.

### Intégrité de la récompense multi-actifs

Dans [QC-Py-33](../Python/QC-Py-33-RL-PPO-Trading-Python.ipynb), la correction [#3359](https://github.com/jsboige/CoursIA/issues/3359) porte sur la récompense et le *critic* au niveau du portefeuille : diviser la récompense par le nombre d'actifs affaiblissait le signal transmis aux transitions par actif. [QC-Py-34](../Python/QC-Py-34-RL-SAC-A2C-Trading-Python.ipynb) traite séparément la granularité d'évaluation avec le correctif [#3360](https://github.com/jsboige/CoursIA/issues/3360). Sur la fenêtre de validation, avec une seule graine, les ratios de Sharpe affichés pour A2C et SAC valent respectivement 0,942 et 0,777 ; le graphique y étiquette 0,657 comme une référence DQN historique. Ces chiffres dépendent du protocole et de l'univers étudiés : corriger un défaut ne démontre pas à lui seul la robustesse d'une stratégie.

## Du diagnostic à la décision

Le carnet **27** reprend de Münnix et al., *Identifying States of a Financial Market* (2012), le regroupement des matrices de corrélation par k-means : il confronte ensuite les états à un modèle de Markov caché (HMM), puis utilise la covariance conditionnée pour une allocation à contributions au risque égales (ERC). L'indice de Rand ajusté entre les partitions vaut +0,0069 pour le HMM à deux états et −0,0018 pour celui à trois états : leur accord est proche de zéro, sans que cela démontre leur indépendance.

Les corrélations entre secteurs changent autour de certaines crises. Le [module de calcul](correlation_states.py) permet de retrouver ces périodes dans des groupes de matrices construits sur l'échantillon entier. Une alerte en temps réel demanderait de former les groupes avec le seul passé. Pour utiliser les groupes, il faut encore améliorer la prévision de la covariance, puis transformer cette prévision en poids de portefeuille. Ici, le test sur les erreurs de prévision reste indécis (p = 0,416). Après frais, le ratio de Sharpe de l'allocation conditionnée par l'état atteint 0,7799, contre 0,7841 à parts égales, et l'intervalle de confiance de l'écart contient zéro : aucune des deux n'est démontrée meilleure.

Pour prolonger l'enquête, reprenez les mélanges de **09** (FamaFrench + AllWeather) et **10** (Momentum + régime). Plusieurs initialisations produisent des résultats identiques et la colonne `Edge` affiche `nan`. Quelle information gagnerait-on en déplaçant la date de départ ? La [validité des simulations historiques](../Python/QC-Py-12b-Backtest-Validity-Python.ipynb) donne un autre moyen d'étudier l'effet de la sélection du meilleur résultat.

## Données et environnement

Les résultats cités proviennent des sorties enregistrées. Les prix disponibles, les corrections de cours et la composition des paniers peuvent changer. Pour comparer deux essais, conservez la même copie des données et notez les dates de séparation entre apprentissage et test.

Pour préparer une base locale pour les études qui utilisent ces bibliothèques :

```bash
python -m pip install yfinance pandas matplotlib scikit-learn
```

Cette commande ne fournit ni les fichiers locaux, ni QuantBook, ni toutes les dépendances spécialisées : compléter l'environnement selon le tableau et les instructions de chaque carnet.

| Point de départ | À prévoir |
|---|---|
| 01, puis les études sur cours téléchargés | Python avec NumPy pour la simulation. Les études de marché mobilisent selon le cas `pandas`, `yfinance`, `matplotlib`, `scipy` et `scikit-learn`. |
| 06, 07, 21, 22 et 24 à 26 | Fichier local `../datasets/panier/panier_close_all.csv`, non versionné. À construire en quelques secondes, depuis la racine du dépôt : `python scripts/datasets/build_panier_anti_bias.py --start 2015-01-01 --end 2026-05-04`. La date de fin est exclue ; pour 21 et 22, mettez `2026-05-06`. La commande écrase le fichier précédent. Les carnets 09 et 10 prévoient un téléchargement de secours. |
| 15, 16, 19 et 20 | Environnement de recherche QuantConnect avec `QuantBook` et accès aux historiques demandés. |
| 17 et 18 | Cours horaires du bitcoin versionnés dans `../datasets/crypto/`, transactions minute à fournir (`bitstampUSD.csv.gz`, absent du dépôt, dossier désigné par `TRADING_DATA_ROOT`) et modules du [pipeline d'entraînement](../ML-Training-Pipeline/README.md). |
| 21 à 26 | NumPy pour 21 et 22. Les suivants utilisent PyTorch, avec CUDA dans les sorties enregistrées. Le 23 télécharge ses propres cours. |
| 27 | Noyau `coursia-ml-training`, cours téléchargés par `yfinance` et modules de recherche et de détection des régimes du dépôt. |

Les historiques crypto natifs de **19** comprennent BTCUSDT sur Binance ; **20** utilise les données QuantBook Coinbase et Bitfinex. La majorité des sujets permettent une idéation locale indépendante de la plateforme ; cette indépendance ne dispense ni des données spécifiques ni de QuantBook pour les carnets qui l'emploient.

## Conclusion / Prochaines étapes

### Ce que vous avez appris

Avant de transporter une idée dans une autre période, écrivez la phrase qui pourrait la réfuter. Précisez les données dont vous disposeriez ce jour-là, la décision de référence et le coût du changement. L'ancien parcours classait **15**, HAR-RV-J, parmi quatre `KEEPER` du curriculum `ML-V2` : ce classement historique n'a pas tenu. Le carnet conclut `NO BEATS` sur QC Cloud et rapporte le même verdict pour la revalidation locale du 13 septembre 2026 ([détail](../ML-Training-Pipeline/docs/M12_HAR_RV_J.md)).

### Prochaines étapes

Les [travaux de recherche du cours Python](../Python/research/README.md) permettent de poursuivre sur un exemple guidé. Dans les [projets de stratégies](../projects/), cherchez ensuite où cette décision devient un ordre dans `main.py` et à quel prix il aurait pu être exécuté. Un résultat local doit être re-validé sur QC Cloud avec ses coûts de transaction avant une conclusion de robustesse ; les cours téléchargés peuvent différer des données natives par leurs ajustements et leur profondeur.
