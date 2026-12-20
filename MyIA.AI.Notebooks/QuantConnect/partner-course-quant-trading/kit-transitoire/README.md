# Rotation sectorielle · De la prévision au portefeuille

[↑ Cours de trading quantitatif](../README.md) · [QuantConnect](../../README.md) · [Version anglaise antérieure](README.en.md)

Le 31 décembre 2024, le carnet de régression affiche `BUY` pour XLI, le fonds qui suit le secteur industriel. Il prévoit une hausse de 0,39 % sur vingt séances. Le programme qui construit le portefeuille laisserait pourtant passer cette occasion si on lui présentait exactement cette prévision. Il exige plus de 1 %.

Entre un prix observé et un ordre, quelqu’un a donc dû décider ce qu’on cherche à prévoir, quelle prévision mérite une position et quelle part du capital lui consacrer. Ce kit vous propose de refaire le chemin. Vous commencerez par estimer la probabilité d’une hausse, puis son ampleur. Vous verrez enfin ce qui se passe quand deux règles d’investissement réclament une part du même fonds.

Pour entrer dans le parcours, sachez lire un tableau de prix en Python et calculer un rendement. Une première rencontre avec les arbres de décision aide à comprendre les modèles. Les sorties de recherche se lisent directement dans les carnets. Pour simuler des ordres et en mesurer les coûts, vous utiliserez les programmes associés.

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture).

- **Découverte** — Suivez XLI dans le [carnet de régression](02-ML-XGBoost/research.ipynb), puis XLU dans le [partage du capital](#un-fonds-deux-rôles).
- **Licence** — Parcourez la table de haut en bas. Pour chaque ligne, confrontez la dernière cellule de calibration au programme qui applique la décision.
- **Recherche** — Reprenez les [mesures historiques](#mesures-historiques) et concevez un test chronologique qui sépare l’effet d’une règle de celui d’un changement de paramètres.

## Parcours principal — Licence

| # | Notebook | Ce qu'on y apprend | Public | Pour approfondir |
|---|---|---|---|---|
| 01 | [Une forêt pour prévoir le sens du mouvement](01-ML-RandomForest/research.ipynb) | Former les étiquettes à vingt séances et comparer le classifieur à la réponse majoritaire. | Licence | [Étiquettes](#les-vingt-dernières-séances) · [Programme](01-ML-RandomForest/main.py) |
| 02 | [Estimer le rendement futur](02-ML-XGBoost/research.ipynb) · [English](02-ML-XGBoost/research_en.ipynb) | Mesurer l’erreur d’une régression et traduire une prévision en règle de sélection. | Licence | [Seuil](#du-rendement-au-seuil) · [Programme](02-ML-XGBoost/main.py) |
| 03 | [Assembler deux stratégies](03-Framework-Composite/research.ipynb) | Distinguer une corrélation entre paniers, un signal actif et une cible de portefeuille. | Licence avancée | [Partage](#un-fonds-deux-rôles) · [Programme](03-Framework-Composite/main.py) |

## Approfondissements — Licence avancée

Les carnets partent de neuf fonds indiciels cotés (ETF), chacun associé à un secteur, et de SPY comme référence du marché. La période demandée couvre 2015 à 2024. Les premières cotations de XLRE n’arrivent que le 8 octobre 2015 dans l’historique chargé. En alignant les prix avant de calculer les rendements, on obtient 2 322 rendements journaliers communs. Cette date de départ compte dès que vous comparez deux chiffres annualisés.

### Les vingt dernières séances

Pour chaque séance, le carnet 01 demande si le cours sera plus élevé vingt séances plus tard. Placez-vous au dernier jour d’apprentissage. Que répondre pour la veille ? Le prix qui tranchera la question est encore dans le futur. Si l’on compare directement le rendement manquant à zéro, Python renvoie `False` pour `NaN > 0`. On vient de créer artificiellement une observation de la classe « pas de hausse ».

Le mode `forward`, utilisé par défaut dans le [programme de classification](01-ML-RandomForest/main.py), écarte ces observations. Sur la dernière fenêtre du carnet, chaque fonds fournit 1 008 séances. En soustrayant les vingt dates sans réponse pour chacun, il reste $9 \times (1\,008-20)=8\,892$ exemples, dont 5 236 hausses. Répondre toujours « hausse » suffit pour obtenir 58,88 % de réponses justes.

![Le rapport des moyennes à 20 et 50 séances arrive en tête, suivi du rendement à 50 séances et de la volatilité à 20 séances.](assets/readme/foret.png)

La forêt de 200 arbres de profondeur maximale six atteint 59,86 % en validation à cinq plis. Le gain est de 0,98 point. Serait-il préférable de ne garder que les variables les plus importantes sur le graphique ? En retenant onze variables sur quatorze et en réduisant aussi la profondeur à quatre, le carnet obtient 59,35 %. Les deux modifications simultanées laissent à faire l’essai qui isolerait l’effet de chacune.

Le programme réentraîne la forêt chaque mois et retient les probabilités strictement supérieures à 0,55, dans la limite de quatre fonds. Quand SPY passe sous sa moyenne mobile à 200 séances, la limite tombe à deux. Le programme répartit toujours 95 % du capital entre les fonds retenus s’il y en a. À quatre positions, cela donne 23,75 % par fonds. À deux, 47,5 %. Le filtre peut donc **augmenter la concentration**. La cellule de calibration du carnet mentionne encore une enveloppe de 90 %.

### Du rendement au seuil

Dans le dossier historique `02-ML-XGBoost`, les deux versions du carnet et le [programme de régression](02-ML-XGBoost/main.py) utilisent `GradientBoostingRegressor` de scikit-learn. Les arbres se succèdent pour corriger les erreurs du modèle déjà construit. La cible conserve cette fois l’amplitude et le signe du rendement futur.

Sur trois années de données par secteur, il reste 6 624 observations après retrait des dernières séances. Avec 100 arbres, une profondeur de quatre et un taux d’apprentissage de 0,05, la racine de l’erreur quadratique moyenne atteint 5,53 points de rendement. L’écart-type de la cible elle-même vaut 5,64 points. Cette proximité invite à regarder comment la prévision sera utilisée.

![Dans le modèle de régression, le rapport des moyennes à 10 et 50 séances devance de peu atr_ratio et mom_50.](assets/readme/regression.png)

La seconde variante garde huit variables sur vingt et modifie aussi le nombre d’arbres, le taux d’apprentissage et la fraction de données utilisée à chaque étape. Le $R^2$ moyen sur les plis passe de 0,0425 à −0,0230. C’est pourtant cette seconde variante que le carnet interroge pour son dernier jour. Il marque `BUY` dès qu’une estimation est positive. Voilà pourquoi XLI apparaît dans sa liste.

Dans le programme, les lundis de traitement alternent apprentissage et rééquilibrage. Le seuil est de 0,01, soit 1 %, et les limites de positions et d’allocation rejoignent celles de 01. Le tableau de calibration conserve cinq positions et 90 %. Pour reconstituer un ordre, relevez le modèle, la date du rééquilibrage, le seuil et le rang du fonds parmi ses concurrents.

### Un fonds, deux rôles

La stratégie 03 sépare la production des signaux, la construction du portefeuille, la gestion du risque et l’exécution. Le premier modèle privilégie les secteurs au-dessus de leur moyenne à 200 séances avec un mouvement positif sur sa fenêtre de 126 séances. Le second active TLT, GLD et XLU quand SPY est sous sa moyenne. Le fonds des services aux collectivités, XLU, appartient aux deux univers.

![Matrice des corrélations entre les rendements des fonds sectoriels, des actifs défensifs et de SPY. La ligne XLU figure une seule fois.](assets/readme/correlations.png)

Dans le carnet, la corrélation entre les rendements des deux paniers équipondérés vaut 0,254 en régime haussier et 0,501 en régime baissier. Dans cet échantillon, la liaison linéaire se renforce donc au moment où l’on attend une protection.

Chaque jour, le carnet applique aux rendements moyens des paniers des poids fixés par le régime de marché. En période baissière, il transfère la moitié de la part sectorielle à la défense. Une répartition de 70/30 devient ainsi 35/65. Le meilleur ratio de Sharpe du tableau revient au partage initial 80/20, avec 1,1732 contre 1,1630 pour 70/30. Ce calcul laisse de côté les frais et la sélection des signaux actifs. On ne peut donc pas comparer directement ces ratios à ceux des simulations d’ordres.

Le [programme composite](03-Framework-Composite/main.py) suit une autre règle. Il réserve des enveloppes fixes de 70 % et 30 % et partage chacune à parts égales entre ses signaux actifs.

Supposez que seuls XLK et XLU soient retenus côté secteurs et que les trois fonds défensifs soient actifs. Le constructeur reçoit une seule consigne par titre, celle de la défense pour XLU dans cet exemple.

| Mode de construction | XLK | XLU | TLT | GLD |
|---|---:|---:|---:|---:|
| `base`, consigne défensive conservée pour XLU | 70 % | 10 % | 10 % | 10 % |
| `intent`, contributions additionnées par titre | 35 % | 45 % | 10 % | 10 % |

En mode `base`, XLK reçoit toute la tranche sectorielle. En mode `intent`, le constructeur retrouve la dernière consigne active de chaque source pour chaque titre. XLU reçoit alors 35 % du côté sectoriel et 10 % du côté défensif. Le nom de la source qui transmet la cible peut rester identique alors que le poids a changé.

Enfin, le coupe-circuit demande la liquidation des positions quand la perte depuis le sommet suivi dépasse 15 %, puis réinitialise ce sommet. Des pertes successives peuvent donc porter la baisse cumulée au-delà de 15 %. Le graphique de baisse du carnet porte sur SPY. Il ne donne pas le nombre de déclenchements du programme.

## Installation — tous niveaux

Ouvrez le carnet choisi dans un environnement de recherche QuantConnect disposant de `QuantBook`, de `AlgorithmImports` et des historiques journaliers. Les analyses utilisent pandas, NumPy et Matplotlib, ainsi que scikit-learn pour 01 et 02. Exécutez les cellules dans l’ordre pour construire les tableaux réutilisés par les graphiques.

Pour un test historique dans LEAN, créez un projet Python distinct par stratégie, chargez le `main.py` correspondant et vérifiez les dates du 1ᵉʳ janvier 2015 au 31 décembre 2024. Conservez les paramètres, la version des données, les ordres et les frais avec le rapport. Pour 01, réglez `label_mode` et `rf_seed`, par défaut `forward` et `42`. Pour 03, `pcm_mode` vaut `base` par défaut. L’option `trace=1` ajoute le suivi quotidien du portefeuille et de SPY au graphique `shadow`.

## Pour aller plus loin — Recherche

### Mesures historiques

Les relevés ci-dessous proviennent des simulations sur QuantConnect Cloud. Les traces complètes des campagnes sont conservées hors dépôt. Les cellules des carnets permettent d’étudier les hypothèses, tandis que les résultats des simulations incluent les décisions et les ordres. Le CAGR désigne le taux de croissance annuel composé. La baisse maximale est donnée en valeur absolue.

**01 · Sensibilité à la graine.** Le 25 octobre 2026, les deux règles d’étiquetage ont été comparées à graine identique. Sur l’ensemble des réentraînements, 21 300 exemples sur 1 054 312 n’avaient pas de rendement futur connu. Leur retrait a fait passer la proportion de hausses de 61,35 % à 62,62 %.

| Graine | Sharpe QC `legacy` | Sharpe QC `forward` | CAGR `legacy` | CAGR `forward` | Baisse `legacy` | Baisse `forward` |
|---|---:|---:|---:|---:|---:|---:|
| 0 | 0,245 | 0,423 | 6,76 % | 10,73 % | 50,7 % | 46,5 % |
| 1 | 0,634 | 0,334 | 12,51 % | 8,86 % | 17,9 % | 46,5 % |
| 7 | 0,275 | 0,453 | 7,46 % | 11,52 % | 50,7 % | 46,5 % |
| 42 | 0,604 | 0,387 | 12,25 % | 9,92 % | 17,2 % | 46,6 % |
| 99 | 0,223 | 0,368 | 6,30 % | 9,50 % | 50,7 % | 46,5 % |

La différence médiane de Sharpe est de +0,145. Elle est positive pour trois graines sur cinq. Le critère fixé avant l’essai exigeait le même signe partout. Le gain de performance reste donc indéterminé, même si les étiquettes inconnues doivent être écartées. À la graine 42, la reprise de `legacy` retrouve la baisse de 17,2 % publiée précédemment, mais les anciens Sharpe de 0,556 et CAGR de 11,43 % restent inexpliqués.

**02 · Sensibilité aux constantes.** Lors de la [comparaison du 25 octobre 2026](https://github.com/jsboige/CoursIA/issues/22429#issuecomment-6403738439), la version courante avait été retenue avant d’examiner les résultats.

| Limite de positions, enveloppe et seuil hors régime baissier | Sharpe QC | CAGR | Baisse maximale | Ordres |
|---|---:|---:|---:|---:|
| 4 fonds, 95 %, 0,01 | 0,660 | 16,21 % | 24,7 % | 837 |
| 5 fonds, 90 %, 0,005 | 0,532 | 12,81 % | 36,0 % | 1 109 |

En régime baissier, le seuil passe à 0,01 dans les deux cas. Pour la configuration à cinq fonds, le relevé antérieur indiquait un Sharpe de 0,521 et une baisse de 39,1 %. L’écart sur la baisse atteint donc 3,1 points. L’ancien relevé du code courant, avec un Sharpe de 0,442 et une baisse de 37,9 %, n’a pas davantage été reproduit. Une simulation par configuration, avec trois constantes modifiées ensemble, laisse ouverte la contribution de chacune.

**03 · Sensibilité au partage de XLU.** Le relevé initial indiquait un Sharpe de 0,376, un CAGR de 7,60 % et une baisse maximale de 20,6 %. Le 10 octobre 2026, le programme d’origine (`orig`) a donné 0,377, 7,59 % et 20,6 %. Le mode `base` a reproduit à l’identique les 2 149 ordres et les 27 statistiques de cet essai. Le passage à `intent` a porté ce nombre à 2 320 et les frais cumulés de 3,0 à 3,3 % du capital initial. Les Sharpe affichés par la plateforme valaient 0,377 et 0,366. Recalculés sur les rendements journaliers avec un taux sans risque nul et 252 séances par an, ils valaient 0,72 et 0,71. Pour cette seconde convention, un rééchantillonnage circulaire par blocs de 21 séances donne un intervalle descriptif à 95 % de −0,21 à +0,19 pour la différence. Son signe change selon la sous-période.

La [mesure du 11 novembre 2026](https://github.com/jsboige/CoursIA/issues/20188#issuecomment-6809425031) permet de retrouver le changement de cible à décisions identiques. Sur 1 038 appels, les deux tranches retiennent XLU ensemble 114 fois, le secteur seul 588 fois et la défense seule 77 fois. Sur les 259 autres appels, aucune ne le retient.

| Mesure de novembre | `base` | `intent` |
|---|---:|---:|
| Cible moyenne de XLU | 1,84 % | 10,52 % |
| Sharpe QC | 0,377 | 0,365 |
| CAGR | 7,596 % | 7,434 % |
| Baisse maximale | 20,7 % | 21,9 % |
| Capital final pour 100 000 dollars au départ | 208 071,56 | 204 939,90 |

Le poids moyen est multiplié par 5,7. Le changement de répartition est net. La faible différence de Sharpe sur cette fenêtre ne permet pas de prédire laquelle des deux règles résistera le mieux sur une autre période.

### Une épreuve chronologique

Dans 01 et 02, les lignes sont assemblées par fonds et la normalisation précède la validation à cinq plis. La sélection des variables de la seconde variante utilise elle aussi l’échantillon complet. Pour simuler la connaissance disponible à une date donnée, gardez tous les fonds d’une séance dans le même groupe. Écartez de l’apprentissage les dates dont la cible à vingt séances empiète sur la période de test. Ajustez ensuite la normalisation et la sélection sur les seules données d’apprentissage. Que reste-t-il du gain de 0,98 point observé en 01 ? Quelle part survit aux frais et aux changements de portefeuille ?

## Ressources — tous niveaux

- [Provenance des figures](assets/readme/MANIFEST.md) et [parcours QuantConnect](../../README.md).
- [Recherche avec QuantBook](https://www.quantconnect.com/docs/v2/research-environment) et [construction d’un portefeuille avec LEAN](https://www.quantconnect.com/docs/v2/writing-algorithms/algorithm-framework/portfolio-construction/key-concepts).
- [Validation chronologique dans scikit-learn](https://scikit-learn.org/stable/modules/generated/sklearn.model_selection.TimeSeriesSplit.html) pour organiser les fenêtres après regroupement par séance.
