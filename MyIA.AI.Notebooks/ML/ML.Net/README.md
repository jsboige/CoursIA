# ML.NET — De la première prédiction à la décision

<!-- CATALOG-STATUS
series: ML-ML.Net
pedagogical_count: 31
breakdown: ML.Net=31
maturity: BETA=29, ALPHA=2
-->

[← Apprentissage automatique](../README.md) · [AgentsDonnees (06, Python) →](../AgentsDonnees/README.md) · [Inférence probabiliste](../../Probas/Infer/README.md)

Sur un enregistrement de 128 001 mesures, deux points sont marqués comme anormaux. Une simple règle de surveillance les retrouve tous les deux. Elle déclenche aussi 1 567 fausses alertes. Et pourtant, le score qui sert à les classer frôle la perfection, avec une aire sous la courbe ROC de 0,998. Si vous deviez examiner ces alertes une à une, quel chiffre voudriez-vous connaître avant de mettre le détecteur en service ?

Pour comprendre comment ces résultats peuvent coexister, on commence par une maison dont on connaît la surface. En C#, quelques lignes suffisent à estimer son prix. Le vrai travail commence quand on veut savoir de combien on risque de se tromper, sur quelles maisons, et par rapport à quelle estimation plus simple. Ces questions guident la construction d’une chaîne de traitement dans **ML.NET**, depuis la lecture d’une ligne de données jusqu’à l’appel d’un modèle depuis une application. Elles reviennent sous des formes nouvelles quand on prévoit les ventes de demain, qu’on recommande un produit encore sans avis ou qu’on surveille un capteur.

ML.NET permet de construire et d’utiliser des modèles dans une application .NET ; ONNX sert notamment de format d’échange avec des modèles entraînés dans d’autres écosystèmes. Les jumeaux Python proposent un autre chemin pour les mêmes concepts, sans garantir des résultats identiques.

Pour démarrer, il suffit d’être à l’aise avec les classes, les collections et LINQ en C#, et de savoir lire une moyenne et un graphique. Vous pouvez aussi entrer par Python avec quelques notions de NumPy et de pandas. Comptez 30 à 40 minutes pour une première expérience en 01. Gardez une séance entière pour refaire une comparaison en changeant une seule hypothèse.

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture).

- **Vous découvrez l’apprentissage automatique.** Suivez le [parcours principal](#parcours-principal--licence) de 01 à 04 dans votre langage, puis choisissez une application.
- **Vous voulez comprendre un résultat.** Les [approfondissements](#approfondissements--licence-avancée) reprennent chaque expérience au moment où il faut décider quoi mesurer. Pour étudier la prévision en détail, commencez par le [socle statistique de 05](#approfondissement-05-series-temporelles).
- **Vous concevez une expérience.** Partez des [questions de recherche](#pour-aller-plus-loin--recherche) et fixez votre critère de réussite avant d’ouvrir les sorties.

## Parcours principal — Licence

| # | Notebook | Ce qu'on y apprend | Public | Pour approfondir |
|---|---|---|---|---|
| 01 | Estimer un prix et classer une transaction · [C#](ML-01-Introduction-CSharp.ipynb) · [Python](ML-01-Introduction-Python.ipynb) | Ajuster une droite, lire une erreur en unités monétaires, passer d’un prix à une probabilité. | Découverte | [Lire la droite](#autour-de-01--lire-une-prédiction) |
| 02 | Construire les variables · [C#](ML-02-Data-Features-CSharp.ipynb) · [Python](ML-02-Data-Features-Python.ipynb) | Encoder les catégories et suivre une valeur manquante jusqu’au vecteur fourni au modèle. | Licence | [Une course de taxi](#autour-de-02--la-valeur-absente) |
| 03 | Entraîner et choisir · [C#](ML-03-Entrainement-AutoML-CSharp.ipynb) · [Python](ML-03-Entrainement-AutoML-Python.ipynb) | Comparer un modèle linéaire et des arbres, puis confier la recherche à AutoML en C#. | Licence | [Changer de terrain](#autour-de-03--le-choix-du-modèle) |
| 04 | Évaluer une prédiction · [C#](ML-04-Evaluation-CSharp.ipynb) · [Python](ML-04-Evaluation-Python.ipynb) | Séparer entraînement et test, varier les découpages et mesurer l’effet d’une permutation. | Licence | [04b](#approfondissement-04-evaluation) |
| 05 | Prévoir les ventes · [C#](ML-05-TimeSeries-CSharp.ipynb) · [Python](ML-05-TimeSeries-Python.ipynb) | Dater chaque prévision et la comparer à une règle simple au même horizon. | Licence avancée | [05b en préalable](#approfondissement-05-series-temporelles) |
| 06 | Transporter un modèle avec ONNX · [C#](ML-06-ONNX-CSharp.ipynb) · [Python](ML-06-ONNX-Python.ipynb) | Examiner les entrées du graphe, exécuter une inférence et vérifier les probabilités après export. | Développement | [Deux fichiers Iris](#autour-de-06--deux-fichiers-iris) |
| 07 | Recommander un produit · [C#](ML-07-Recommendation-CSharp.ipynb) · [Python](ML-07-Recommendation-Python.ipynb) | Factoriser une matrice de notes et repérer ce qui manque pour conseiller un nouvel article. | Licence | [07b](#approfondissement-07-recommandation) · [07c](#générer-puis-reclasser) |
| 08 | Segmenter une clientèle · [C#](ML-08-Clustering-CSharp.ipynb) · [Python](ML-08-Clustering-Python.ipynb) | Choisir les échelles, former des groupes avec K-means et discuter leur nombre. | Licence | [Le coude](#autour-de-08--combien-de-groupes) |
| 09 | Détecter une anomalie · [C#](ML-09-Anomaly-Detection-CSharp.ipynb) · [Python](ML-09-Anomaly-Detection-Python.ipynb) | Apprendre la structure des observations ordinaires par analyse en composantes principales et fixer un seuil. | Licence avancée | [09b](#approfondissement-09-detection-anomalies) · [09c](#une-forme-inhabituelle) |
| 10 | TP de prévision des ventes · [C#](ML-10-Prevision-Ventes-CSharp.ipynb) | Interpréter une évaluation sur peu de données et préparer une extension bayésienne avec Infer.NET. | Synthèse | [Deux exemples de test](#autour-de-10--deux-exemples-de-test) |

Les deux carnets d’une ligne posent la même question : le jumeau Python est co-localisé, sous la forme `*-Python.ipynb`, à côté du carnet `*-CSharp.ipynb`. En 07, `MatrixFactorization` en C# et `NMF`, la factorisation non négative en Python, abordent la recommandation ; en 09, `RandomizedPca` en C# et `PCA` de scikit-learn en Python utilisent un résidu de reconstruction pour détecter les anomalies, sans employer la même implémentation. Avant de rapprocher deux scores, regardez ce qu’ils partagent. En 02, même le jeu de données change. En 05, les ventes sont les mêmes et les dates auxquelles on interroge le modèle diffèrent. Dans le socle statistique de 05, le code C# appelle directement les routines Python. Ces trois façons de lire les carnets en parallèle donnent des comparaisons très différentes.

## Approfondissements — Licence avancée

### Autour de 01 — Lire une prédiction

![Quatre points bleus servent à ajuster une droite verte. Les carrés orange s’en éloignent pour les grandes surfaces. Une étoile rouge marque la prédiction à 2,5.](assets/readme/ml-regression.png)

La droite est ajustée sur quatre maisons et évaluée sur quinze maisons de test. L’étoile se trouve entre les maisons qui ont servi à ajuster la droite. Pour 2 500 pieds carrés, le modèle Python estime le prix à 276 000 dollars. Déplacez maintenant le regard vers la droite du graphique. Les grandes maisons du jeu de test se vendent systématiquement au-dessus de la droite. Le coefficient de détermination $R^2 = 0{,}852$ résume la qualité de l’ajustement sur le test. La position des carrés orange vous dit où chercher une meilleure variable ou une autre forme de courbe.

Avec les douze transactions artificielles de la seconde expérience, les deux classifieurs trouvent toutes les bonnes étiquettes. En C#, réentraînez le modèle et comparez les probabilités avant de les convertir en décisions. Elles peuvent bouger sans qu’une seule transaction change de classe. C’est une première piste pour comprendre le détecteur du début.

### Autour de 02 — La valeur absente

Dans ML.NET, une ligne de la table `IDataView` décrit une course. Le modèle reçoit un vecteur numérique, `Features`. Suivez le trajet d’une catégorie que l’encodage transforme en indicateurs, puis celui d’une mesure inconnue. Dans l’exemple C#, un `NaN` devient zéro. Dans l’exemple Python, la moyenne comble le manque avant la standardisation. Que comprendrait un modèle d’une course dont la distance enregistrée serait nulle ?

Le C# charge le fichier des taxis. Le Python permet de faire le calcul à la main avec huit courses de synthèse et neuf variables après transformation. Un $R^2$ de 1 sur ces huit lignes d’entraînement laisse entière la question de la neuvième course. Pour l’évaluer, réservez-la avant d’estimer les moyennes et les échelles.

### Autour de 03 — Le choix du modèle

En C#, sur la relation linéaire simulée, la racine de l’erreur quadratique moyenne (RMSE) vaut environ 2,92 pour le modèle linéaire et 119,86 pour LightGBM. Sur la relation non linéaire, l’ordre s’inverse, avec 74,34 et 8,70. Le carnet Python retrouve ce renversement avec un autre générateur. Essayez de dessiner la fonction qui produit les observations avant d’examiner les erreurs. Vous verrez quelle forme chaque famille de modèles doit apprendre.

Le carnet distingue aussi le surapprentissage, où le modèle s’adapte trop aux données d’entraînement, du sous-apprentissage. AutoML dispose ici de trente secondes pour rechercher des entraîneurs et des hyperparamètres. La validation croisée Python compare des candidats sur cinq découpages. En relançant la recherche, consignez les candidats effectivement essayés, le temps dont ils ont disposé et les données gardées à l’écart jusqu’au choix final.

<a id="approfondissement-04-evaluation"></a>

### Autour de 04 — Ce que vaut un écart

En C#, 04 présente la validation croisée, les métriques R², MAE et RMSE, l’importance par permutation (`PermutationFeatureImportance`) et le calcul des contributions des variables (`CalculateFeatureContribution`).

Sur douze courses de test simulées en Python, la régression linéaire se trompe en moyenne de 1,62 dollar en valeur absolue. La RMSE monte à 2,05 dollars parce que les grandes erreurs pèsent davantage. Si l’on mélange les distances entre les courses, la prédiction se dégrade plus que si l’on mélange les durées. C’est une mesure de la dépendance de ce modèle à une information. Elle ne permet pas de déduire ce que coûterait un détour réel.

**04b · Comparer deux modèles** · [C#](ML-04b-ModelComparison-Validity-CSharp.ipynb) · [Python](ML-04b-ModelComparison-Validity-Python.ipynb). Une fois la validation croisée comprise, reprenez le problème avec les données Diabetes. Pour chaque patient, on cherche à prévoir la progression de la maladie un an plus tard. Deux méthodes peuvent être comparées sur les mêmes patients en soustrayant leurs scores pli par pli. Mais les ensembles d’entraînement se recouvrent, ce qui rend ces écarts dépendants.

Dans les 25 découpages du carnet Python, la régression linéaire arrive en tête 23 fois et la forêt aléatoire deux fois : un seul découpage peut changer le classement. La taille d’effet complète la significativité, tandis que la correction de Bonferroni tient compte des comparaisons multiples.

Pour la forêt aléatoire face aux arbres renforcés par gradient, la sortie Python donne une valeur $p$ unilatérale de 0,0375 en traitant les écarts comme indépendants. Avec la correction approchée qui tient compte du recouvrement, elle passe à 0,0993. Au seuil de 5 %, l’avantage reste donc à établir. Le bootstrap apparié pose une question plus étroite. Il rééchantillonne les observations d’un même jeu de test en gardant les deux modèles fixes. L’intervalle à 95 % obtenu pour la différence de $R^2$ contient lui aussi zéro, sans inclure la variabilité liée au réentraînement. Pour comparer les langages, vérifiez aussi les estimateurs utilisés. Partager les données et les plis ne suffit pas à construire les mêmes arbres.

<a id="approfondissement-05-series-temporelles"></a>

### Autour de 05 — Ce que savait le modèle hier

![Les ventes oscillent autour d’un niveau croissant. Une ligne rouge sépare 2023 de 2024.](assets/readme/ml-ts-series.png)

La série quotidienne couvre les années 2023 et 2024 ; le trait rouge marque le 1er janvier 2024 et l’axe des ordonnées va de 50 à 250 ventes par jour. Placez-vous sur ce trait. Vous disposez de 365 jours de ventes. Devez-vous annoncer d’un coup les 366 valeurs de l’année suivante ou refaire chaque matin la prévision de la semaine à venir ? Dans le second cas, les ventes de janvier pourront déjà aider à prévoir celles de février.

**05b · Séries temporelles classiques** · [C#](ML-05b-Series-Temporelles-Classiques-CSharp.ipynb) · [Python](ML-05b-Series-Temporelles-Classiques-Python.ipynb). Prévoyez environ 90 minutes pour ce préalable au parcours avancé de 05. À partir de la notion de corrélation, examinez les dépendances à différents retards, puis ce qu’il en reste après différenciation. Les fonctions d’autocorrélation simple et partielle aident à examiner les ordres `p` et `q` des termes autorégressifs et de moyenne mobile, sans déterminer à elles seules un ordre certain. Le test ADF examine une racine unitaire ; sa conclusion porte sur la stationnarité, et son non-rejet ne prouve pas l’hypothèse nulle. Le carnet étudie aussi la différence première et un AR(2) synthétique, puis présente les lissages simple, Holt et Holt-Winters. Les deux langages appellent ici statsmodels. Le carnet illustre aussi `seasonal_decompose` sur une série synthétique et sur les ventes quotidiennes.

![Sur les ventes de 2023, la décomposition STL isole une tendance montante, une oscillation de période sept jours et un résidu irrégulier.](assets/readme/ml-ts-stl.png)

Cette figure Python de 05 montre l’observation et les trois composantes STL : tendance, saisonnalité et résidu. La tendance illustrée croît d’environ 105 à 155 ventes sur 2023 ; le cycle a une période de sept jours. Elle ne représente pas une sortie de `ForecastBySsa` en C#.

Retirez la tendance et le cycle hebdomadaire comme dans cette décomposition de 05. Pourrait-on encore exploiter le passé pour prévoir ce qui reste ? Dans le diagnostic du modèle saisonnier de 05b, le test de Ljung–Box sur les résidus donne $p = 0{,}109$ jusqu’au retard 5 et $p = 0{,}031$ jusqu’au retard 10, avec le paramétrage du carnet. Le choix du retard mérite donc d’être annoncé avant de regarder le résultat.

Sur douze fenêtres d’apprentissage de plus en plus longues, on prévoit chaque fois les sept jours suivants. Répéter la dernière vente donne une erreur absolue moyenne en pourcentage de 15,98 %. Le lissage saisonnier et SARIMA donnent tous deux 5,82 % après arrondi. Ouvrez le détail par semaine avant de les déclarer interchangeables.

**Revenez à 05.** En Python, répéter la dernière semaine de 2023 pendant toute l’année 2024 donne une RMSE de 28,60 ventes, contre 10,60 pour SARIMA. En C#, `ForecastBySsa` extrait des motifs de la série par analyse spectrale singulière. Sur 2 534 couples formés d’une date de prévision et d’un horizon d’un à sept jours, son erreur absolue moyenne vaut 10,44 contre 26,86 pour la dernière observation reportée. Pour départager SSA et SARIMA, il faudrait d’abord leur poser la même question aux mêmes dates.

![Sur les 90 premiers jours de 2024, les ventes en bleu s’écartent par endroits de la prévision orange et de la bande tracée autour d’elle.](assets/readme/ml-ts-forecast.png)

Cette figure montre la prévision SARIMA de statsmodels, et non la sortie SSA de ML.NET ; les 90 premiers jours de 2024 y sont accompagnés d’un intervalle à 95 %. Un seul ajustement ne démontre pas la robustesse sur d’autres découpages.

En 05 C#, l’évaluation compare l’erreur par horizon à la persistance et à la recopie de la semaine précédente ; elle mesure aussi la couverture des intervalles et compare les configurations `windowSize` et `seriesLength`. Ces figures de ventes illustrent une exécution antérieure. Pour contrôler la couverture de la bande à 95 %, comptez les observations qui y tombent à chaque horizon dans votre propre exécution. Dans l’exercice de simulation en fin de carnet C#, les erreurs initialisées à zéro attendent encore le calcul du modèle.

### Autour de 06 — Deux fichiers Iris

Un modèle quitte le carnet. Que faut-il transmettre avec lui pour que le programme qui le charge comprenne ses réponses ? Commencez par l’ordre des quatre mesures d’une fleur, le type numérique des entrées et la correspondance entre indices et espèces.

En Python, la forêt entraînée sur 105 fleurs est exportée dans `iris_model_python.onnx`. Sur les 45 fleurs de test, ONNX Runtime conserve toutes les classes prédites et l’écart maximal entre probabilités vaut environ $1{,}19 \times 10^{-7}$. En C#, on importe le [graphe livré](iris_model.onnx), préparé par un [script distinct](../../../scripts/ml/generate_iris_onnx.py). Les mesures `[5.1, 3.5, 1.4, 0.2]` donnent une fleur de classe 0, *setosa*. Pour vérifier un transfert entre langages, faites ensuite lire **le même fichier** aux deux programmes et comparez leurs sorties sur le même lot. L’export depuis ML.NET reste expérimental dans cette leçon : la cellule d’export est commentée et tous les opérateurs ne sont pas exportables. Un exercice propose aussi `mlContext.Model.Save()` pour le format natif, distinct d’ONNX. Le carnet C# donne aussi l’exemple de modèles Hugging Face prêts à l’emploi, `bert-base-uncased` et `distilbert-base-uncased` pour la classification et `whisper-small` pour la reconnaissance vocale, avec la commande de conversion `transformers-cli export --model <nom> --onnx`. Son résumé décrit le circuit complet : recherche en Python, export avec `skl2onnx` ou `torch.onnx`, import par `ApplyOnnxModel`, puis déploiement en .NET.

<a id="approfondissement-07-recommandation"></a>

### Autour de 07 — Une note inconnue

Une case vide peut signifier que le client n’a jamais vu le produit. Dans la petite matrice Python, cette case est remplie par un zéro qui participe à la factorisation non négative. Les deux notes reconstituées aux emplacements vides sont proches de zéro. Comment l’expliquer alors que la RMSE annoncée est de 0,297 ? Cette erreur porte sur les 23 notes connues qui ont déjà servi à ajuster le modèle.

Le carnet C# présente les recommandations Top-N et les métriques Precision@K, Recall@K et NDCG@K ; elles répondent à des questions distinctes sur la pertinence, la couverture et le classement. Une demande portant sur un film inconnu renvoie `NaN`. Sur les [notes de produits](product-ratings.csv), la factorisation atteint une RMSE de 0,384 contre 0,613 pour la moyenne sur le découpage du carnet. Réservez maintenant toutes les interactions d’un article. Quelles informations restent disponibles le jour de son arrivée au catalogue ?

**07b · Identifiants sémantiques** · [C#](ML-07b-SemanticIDs-Recommandation-CSharp.ipynb) · [Python](ML-07b-SemanticIDs-Recommandation-Python.ipynb). Avec des notions de projection et de distance, partez du texte qui décrit un article. Après réduction de dimension, on code le vecteur par un premier prototype, puis on code ce qu’il reste à décrire. Trois choix parmi 32 prototypes coûtent idéalement 15 bits par article, hors dictionnaires. Des articles nouveaux peuvent ainsi partager des codes avec des articles déjà appréciés.

À titre de comparaison, un vecteur de 32 composantes en float32 occuperait 1 024 bits par article, sans compter les dictionnaires des codes. Sur les articles déjà vus, le populaire dépasse le contenu de 2,62 points de rappel dans cette expérience (test de McNemar, $p = 0{,}0038$).

Dans le catalogue simulé, 15 % des articles restent sans interactions d’entraînement. Pour ces articles, le rappel parmi les vingt premiers résultats vaut 1,88 % avec le contenu et 1,63 % avec les codes dans l’expérience Python. L’intervalle de confiance de la différence va de −1,38 à +0,88 point. La compression se chiffre précisément, son effet sur la qualité du classement reste incertain : le balayage des tailles de dictionnaire ne montre pas de tendance monotone. Les trois exercices ouverts comparent deux niveaux, examinent le partage du premier code et étudient un contenu bruité. Les colonnes d’entraînement des articles froids sont vides : le score populaire y est nul, tandis que la SVD numérique peut laisser de petits résidus. Les rappels nuls observés pour ces deux modèles dépendent aussi du classement et du départage des ex æquo ; ils ne prouvent pas qu’un score nul empêche toujours un résultat pertinent.

#### Générer puis reclasser

**07c · Recommandation générative** · [C#](ML-07c-Sona-Recommandeur-Generatif-CSharp.ipynb) · [Python](ML-07c-Sona-Recommandeur-Generatif-Python.ipynb) · [Rust](ML-07c-Sona-Recommandeur-Generatif-Rust.ipynb). Après les codes de 07b, suivez le passage d’un historique à une liste de candidats, puis à un classement. Dans la simulation sur douze pistes, l’historique D donne les candidats 0, 1, 2 et le classement final 0, 2, 1. Pour A et C, la liste est vide. Même un excellent reclasseur ne peut récupérer une piste éliminée en amont. Ce petit calcul illustre l’architecture de Sona sans entraîner le modèle. Quatre démonstrations en NumPy le précèdent : un encodeur partagé entre génération et classement, l’écriture d’un identifiant sémantique par quantification résiduelle, la recherche de candidats puis leur reclassement, et le contraste entre rang généré et crédit probabiliste. Le carnet relie ces étapes à 07 et 07b, à [Infer-14](../../Probas/Infer/README.md#infer-14--systèmes-de-recommandation), à [RAG-02](../../GenAI/RAG-et-Memoire-Semantique/README.md) et à la pile Qwen-Omni locale, sans reprendre de valeur numérique du rapport.

### Autour de 08 — Combien de groupes

![À gauche, fréquence et montant des achats selon les groupes simulés. À droite, les mêmes points colorés selon le groupe attribué par K-means.](assets/readme/ml-clustering.png)

À gauche, les couleurs distinguent les trois segments simulés : dormants, réguliers et VIP. Les axes représentent la fréquence d’achat mensuelle, de 0 à 30 achats, et le montant en euros, de 0 à 700 : les dormants sont en bas à gauche, les réguliers au centre et les VIP en haut à droite. Le carnet Python tire trente clients par segment autour de trois profils : environ 2 achats par mois et 50 euros pour un dormant, 8 achats et 150 euros pour un régulier, 20 achats et 500 euros pour un VIP. À droite, l’algorithme n’a reçu que les mesures et forme trois groupes après normalisation. Les clients les plus actifs ont changé de couleur sans changer de voisins. Le numéro d’un groupe est arbitraire. En revanche, changer l’échelle des montants par rapport à celle des fréquences peut modifier les voisinages eux-mêmes. Ces groupes synthétiques bien séparés ne représentent pas nécessairement des populations réelles qui se chevauchent.

![De deux à six groupes, la distance moyenne en bleu décroît. L’indice de Davies–Bouldin en rouge passe par un minimum à trois groupes.](assets/readme/ml-coude.png)

Sur cette figure enregistrée, l’axe gauche montre l’AverageDistance, d’environ 0,26 à 0,10 entre deux et six groupes ; l’axe droit montre Davies–Bouldin, de 0,45 à 0,80 sur cette figure. Les valeurs d’une nouvelle exécution peuvent différer : le carnet actuel affiche notamment 0,0252 pour l’AverageDistance à trois groupes.

La méthode du coude cherche une cassure dans cette décroissance : avec davantage de centres, les points ont tendance à se rapprocher de leur centre le plus proche. Cette seule observation laisse le choix de leur nombre ouvert. L’indice en rouge rapporte la dispersion interne des groupes à leur séparation. Son minimum à trois groupes retrouve ici la construction de l’exemple Python. Sur des données sans étiquettes, essayez de retrouver les mêmes profils après avoir retiré une partie des clients.

<a id="approfondissement-09-detection-anomalies"></a>

### Autour de 09 — Le prix d’une alerte

Une mesure peut paraître ordinaire prise isolément et surprenante au vu des autres capteurs. L’analyse en composantes principales (ACP) apprend les directions dans lesquelles les données habituelles varient ensemble. Le carnet Python évalue le détecteur sur 120 observations normales et 40 anomalies simulées. Avec un budget de dix faux positifs, il retrouve 60 % des anomalies. Ce résultat donne une première réponse à qui devra examiner les alertes.

**09b · Éprouver un banc d’essai** · [C#](ML-09b-TSAD-Benchmark-Flaws-CSharp.ipynb) · [Python](ML-09b-TSAD-Benchmark-Flaws-Python.ipynb). Prévoyez environ 90 minutes et revoyez le calcul des taux de vrais et de faux positifs. Sur la série `tiltAPB4` de l’archive UCR, on classe les points selon leur éloignement à la moyenne, exprimé en écarts-types. L’aire sous la courbe ROC (AUC) mesure à quel point ce classement place un positif devant un négatif tirés au hasard. Les deux points anormaux se classent très haut. Au seuil de trois écarts-types, ils se retrouvent pourtant parmi 1 569 points signalés. La précision tombe à **deux alertes justifiées sur 1 569**, soit environ **0,13 %**.

Le calcul utilise la moyenne et la dispersion de toute la série. Le réseau de prévision utilise des fenêtres de 20 points, une cible décalée de deux pas, 32 neurones et au plus 1 200 itérations. Son standardiseur et lui apprennent sur la première moitié des fenêtres, mais son AUC est calculée sur la série entière, y compris un début où les scores valent zéro. Pour mesurer la détection en temps réel, il faut préciser quand chaque valeur devient disponible. Sur `WalkingAceleration5`, le seul rang chronologique d’un point donne déjà une AUC de 0,894, car l’anomalie survient tard. Décaler artificiellement les étiquettes de 0, 30 ou 120 points permet aussi de mesurer la sensibilité du résultat à leur position, sans démontrer une erreur réelle d’annotation. En présence des deux classes, un score constant donne une AUC de 0,5, même si une règle constante peut avoir une exactitude élevée quand les anomalies sont rares.

Deux sections éprouvent ensuite ce banc d’essai. La première confronte l’AUC écrite à la main à `roc_auc_score` de scikit-learn, sur les scores réels des séries : les deux voies donnent le même résultat à la précision machine. La seconde ajoute le profil matriciel de 09c (`stumpy.stump`) comme troisième détecteur, sans apprentissage. Là où le score global passe sous le hasard, le profil retrouve les points étiquetés ; sur `tiltAPB4`, son AUC dépend de la convention qui attribue à un point le score d’une fenêtre.

#### Une forme inhabituelle

**09c · Profils matriciels** · [C#](ML-09c-MatrixProfile-Multidim-CSharp.ipynb) · [Python](ML-09c-MatrixProfile-Multidim-Python.ipynb). Après les fenêtres temporelles de 05 et les distances de 08, faites glisser une fenêtre le long du signal. Pour chacune, cherchez ailleurs la séquence qui lui ressemble le plus. Une grande distance à ce voisin révèle une forme rare, même si aucune mesure ne franchit le seuil de surveillance.

Sur le signal simulé à trois capteurs, le paramètre $K$ de mSTAMP fixe le nombre de dimensions étudiées ensemble. Avec une ou deux dimensions, la rupture arrive au premier rang pour les cinq tirages. En imposant les trois dimensions, elle sort des quinze premières places. Une seconde expérience fait varier le rang $k$ du voisin recherché. On fait apparaître deux fois le même accident. Chaque occurrence trouve alors dans l’autre un voisin rassurant. Dans cet exemple, les profils `k=2` et `k=3` font réapparaître l’alerte masquée pour `k=1`.

### Autour de 10 — Deux exemples de test

Le TP revient aux ventes d’assurance, cette fois avec quinze exemples embarqués. Sur treize exemples d’entraînement, le modèle linéaire obtient un $R^2$ de 0,939. Sur les deux qui restent, il descend à −0,091. Dans ce calcul, prédire la moyenne des deux cibles de test aurait donné une erreur quadratique plus faible. Cette moyenne n’est connue qu’après coup. Pour juger de l’utilité du modèle, proposez une référence que vous auriez réellement pu calculer le jour de la prévision.

Le [module de cache Infer.NET](Infer.NETCacheHelper.cs) prépare l’emplacement du code et du modèle compilé. La régression bayésienne reste à construire dans les exercices. Pour la comparer à la prédiction ponctuelle, définissez la quantité dont vous voulez exprimer l’incertitude, puis demandez quelle part des ventes futures devrait tomber dans vos intervalles.

### Comparer les jumeaux 04b, 05b et 07b

En 04b, les mêmes observations Diabetes et les mêmes indices de découpage sont utilisés des deux côtés. Le C# calcule les moindres carrés avec MathNet et entraîne les arbres ML.NET FastForest et FastTree ; leurs algorithmes et hyperparamètres ne reproduisent pas exactement ceux de scikit-learn. Le bootstrap apparié, le test corrigé de Nadeau–Bengio et la correction de Bonferroni répondent à des questions distinctes : incertitude sur un test fixe, dépendance des plis et comparaisons multiples.

En 05b, le C# orchestre les données, diagnostics ADF/ACF/PACF, modèles ARIMA/SARIMA, lissages et fenêtres expansives, en appelant les routines statsmodels par Python.NET. L’expérience compare seize configurations SARIMA par AIC et douze fenêtres expansives de sept jours pour le naïf, Holt-Winters et SARIMA ; le diagnostic des résidus inclut le test de Ljung–Box. SSA en 05 est un autre modèle. Le non-rejet d’une hypothèse et l’égalité de deux scores après arrondi ne démontrent pas leur équivalence statistique. Le port C# ne remplace pas un modèle en échec par une prévision naïve.

En 07b, le C# construit le corpus, les scores PMI, les classements et le bootstrap ; il appelle les routines SVD et KMeans de scikit-learn et confronte le test de McNemar MathNet à SciPy. La SVD collaborative est calculée en float32, puis ses facteurs sont multipliés en double côté C#. Les générateurs aléatoires C# et NumPy diffèrent : les scores des jumeaux ne sont donc pas censés être identiques. Les 15 bits comptent les codes idéaux, sans dictionnaires ni coût de stockage réel.

Pour situer ces exemples, les sorties enregistrées du 05b C# indiquent notamment CPython 3.13.18, statsmodels 0.14.6 et Python.NET 3.1.0.0 ; celles du 07b C# indiquent CPython 3.13.18, NumPy 2.5.2, scikit-learn 1.6.1, SciPy 1.18.1 et Python.NET 3.1.0.0. Ce sont des environnements observés, pas des versions imposées à tous les postes.

### Situer Sona et les profils matriciels

Le *Sona Technical Report* de la Sona Team présente un recommandeur génératif pour Yandex Music : un encodeur traite l’historique chronologique, puis un décodeur autorégressif et un module de classement utilisent sa représentation partagée. Les deux carnets 07c illustrent cette organisation sans entraîner le modèle de production. La copie consultée est archivée sous `G:\Mon Drive\MyIA\IA\Bibliographie IA\MachineLearning\Agents and ML Engineering\2026 - Sona Team et al - Sona Technical Report - arXiv 2608.11015.pdf`.

Dans 09c, `stumpy.stump` mesure la distance à un voisin sans phase d’entraînement paramétrique ; `stumpy.mstump` étudie plusieurs dimensions. Le carnet compare aussi les condensations par minimum et maximum, l’ACP et une carte de contrôle : sur la première série, celle-ci signale les écarts absolus supérieurs à trois écarts-types autour de la moyenne (`|z| > 3`). La condensation agrège des profils univariés dont les voisins peuvent différer selon le capteur ; mSTAMP impose au contraire un voisin commun aux dimensions retenues. Une fenêtre de longueur `m` peut chevaucher un événement en commençant jusqu’à `m-1` points avant lui : sa date de début n’est pas nécessairement celle de l’accident. Même sans apprentissage paramétrique, le choix des fenêtres et du protocole peut conduire au surajustement.

## Installation — tous niveaux

### Prérequis et durées indicatives

Les exemples C# utilisent notamment les classes, les génériques, LINQ et parfois `async/await`. Une connaissance élémentaire de Jupyter suffit pour commencer ; les carnets peuvent aussi être ouverts dans VS Code avec l’extension Polyglot Notebooks. Les durées suivantes sont des estimations pédagogiques, pas des mesures d’exécution :

| Étape | Estimation |
|---|---|
| 01 | 30–40 min |
| 02 | 40–50 min en C# ; 35–45 min en Python |
| 03 | 45–60 min |
| 04 | 40–50 min |
| 04b | environ 90 min |
| 05 | 45–60 min |
| 05b | environ 90 min |
| 06 et 07 | 45–60 min chacun |
| 07b | environ 90 min |
| 07c, 08 et 09 | 45–60 min chacun, estimations du guide précédent |
| 09b et 09c | environ 90 min chacun |
| 10 | 45–60 min |

Le guide précédent indiquait 60–75 min pour 05b et 45–60 min pour 04b, 07b et 09c ; les estimations de 90 min ci-dessus suivent les indications des carnets. À titre d’orientation, un débutant C# peut suivre 01 → 02 → 03 → 04 → 10 (environ 3 h 20 à 4 h 20), un développeur expérimenté 01 → 04 → 05 → 06 → 07 (3 h 25 à 4 h 30), et un data scientist .NET 03 → 04 → 06 → 07 (2 h 55 à 3 h 50). Ces totaux additionnent les estimations des étapes et ne comprennent pas les approfondissements.

### Vocabulaire et correspondances

`MLContext` est le point d’entrée ML.NET ; un *trainer* ajuste un modèle et un *transformer* applique une transformation. En 02, `TextLoader` charge un CSV selon un schéma dans un `IDataView` colonnaire ; `OneHotEncoding`, `ReplaceMissingValues` et `Concatenate` préparent le vecteur de variables. En 03, SDCA (*Stochastic Dual Coordinate Ascent*) et LightGBM sont deux entraîneurs comparés. En classification, une matrice de confusion permet de distinguer les types d’erreurs. `ClusteringCatalog` regroupe les opérations de clustering ; `AnomalyDetectionCatalog` propose notamment la détection par ACP aléatoire. Le carnet 09 utilise les noms de métriques `AreaUnderRocCurve` et `DetectionRateAtFalsePositiveCount`.

| Concept scikit-learn | Correspondance ML.NET à examiner |
|---|---|
| `fit()` | `Fit()` sur le pipeline |
| `predict()` | `CreatePredictionEngine().Predict()` |
| `train_test_split()` | `mlContext.Data.TrainTestSplit()` |
| `cross_val_score()` | `mlContext.Regression.CrossValidate()` |
| Pipeline | `EstimatorChain` |
| `OneHotEncoder` | `OneHotEncodingEstimator` |
| `StandardScaler` | Normalisation ML.NET, notamment `NormalizeMeanVariance` ou `NormalizeMinMax` selon le choix |

Ces opérations jouent des rôles voisins : la normalisation min–max n’est pas équivalente à une standardisation par moyenne et variance, et les estimateurs des deux bibliothèques ne sont pas nécessairement identiques.

### Choisir le noyau

Ouvrez Jupyter dans `MyIA.AI.Notebooks/ML/ML.Net`. Gardez les chemins relatifs du dépôt pour que les carnets trouvent les fichiers de données et les modules communs. Dans un terminal où Jupyter est disponible, vérifiez la présence du SDK .NET 9 ou ultérieur et des noyaux.

```bash
# Le SDK .NET 9 ou ultérieur se télécharge sur https://dotnet.microsoft.com/download
dotnet --version
jupyter kernelspec list
```

Si `.net-csharp` manque, installez .NET Interactive puis enregistrez le noyau. Si l’outil est déjà installé, seule la seconde commande est nécessaire.

```bash
dotnet tool install --global Microsoft.dotnet-interactive --version 1.0.712001
dotnet interactive jupyter install
```

Pour mettre à jour une installation existante vers la version indiquée, utilisez `dotnet tool update --global Microsoft.dotnet-interactive --version 1.0.712001`, puis relancez `dotnet interactive jupyter install` et `jupyter kernelspec list`.

En C#, exécutez les cellules `#r` dans l’ordre pour restaurer les paquets NuGet. Le début du parcours utilise `#r "nuget: Microsoft.ML, 5.0.0"` ; après entraînement, un `PredictionEngine` permet une prédiction individuelle. Les carnets chargent ensuite leurs extensions, notamment AutoML et LightGbm en 03, TimeSeries en 05, OnnxRuntime en 06, Recommender en 07 et les paquets Probabilistic en 10. Si un entraîneur manque en 03, vérifiez la restauration de `Microsoft.ML.LightGbm` avant de relancer la recherche.

### Paquets et dépannage .NET

Les cellules de référence des carnets indiquent les paquets nécessaires à chaque expérience. En C#, ils s’installent par ces cellules `#r` dans les carnets, sans `pip`. Par exemple, si la cellule correspondante de 03 n’a pas été exécutée, le paquet LightGBM se référence ainsi dans le noyau C# :

```csharp
#r "nuget: Microsoft.ML.LightGbm"
```

Le parcours utilise aussi `Microsoft.Data.Analysis` pour les tableaux, `Microsoft.ML.OnnxTransformer` pour ONNX, et `Microsoft.ML.Probabilistic.Compiler` pour le dernier carnet. Les versions observées dans les cellules des carnets respectifs sont 0.23.0, 5.0.0 et 0.4.2504.701. Si une référence ne se restaure pas, vérifiez l’accès au registre NuGet et exécutez à nouveau les cellules `#r` dans l’ordre ; pour un fichier introuvable, contrôlez d’abord le répertoire courant du noyau. Si le noyau n’apparaît toujours pas, vérifiez aussi que `dotnet` est dans le `PATH` et redémarrez le terminal.

Le carnet 03 indique pour LightGBM une dépendance OpenMP : `sudo apt install libgomp1` sous Linux ou `brew install libomp` sur Mac Intel. Il signale aussi que le paquet NuGet utilisé ne fournit pas de version ARM64. Pour interpréter une évaluation, un R² négatif signifie que le modèle fait moins bien que la prédiction par la moyenne constante ; vérifiez le découpage et l’adéquation des transformations sans mélanger les données futures dans l’entraînement.

Pour Python, installez le socle dans l’environnement du noyau, puis les compléments des expériences choisies.

```bash
python -m pip install numpy pandas scipy matplotlib scikit-learn
python -m pip install xgboost shap       # modèles et interprétation
python -m pip install statsmodels       # séries temporelles
python -m pip install onnx skl2onnx onnxruntime  # échange de modèles
python -m pip install stumpy            # profils matriciels
```

Depuis la racine du dépôt, installez aussi les dépendances déclarées des jumeaux Python :

```bash
python -m pip install -r MyIA.AI.Notebooks/ML/ML.Net/requirements.txt
```

Sous Debian ou Ubuntu, si `ForecastBySsa` signale l’absence de `libiomp5`, installez `libomp-dev` avec `sudo apt install libomp-dev`. Le calcul utilise Intel MKL ; le carnet signale aussi son absence sur ARM64.

Les carnets C# 04b, 05b, 07b, 09b et 09c utilisent aussi CPython via Python.NET. Installez les bibliothèques de l’expérience dans l’interpréteur correspondant. Pour le désigner explicitement, faites pointer `PYTHONNET_PYDLL` vers sa bibliothèque partagée (`libpython…so`, `libpython…dylib` ou `python…dll`) avant de démarrer le noyau. Le [chargeur commun](../../Config/PythonNetLoader.cs), utilisé par ces cinq carnets, prend cette variable en priorité si elle désigne un fichier ; sinon, il cherche un interpréteur compatible qui importe le module demandé.

### Retrouver les données

- **02 et 04 en C#.** Le CSV des taxis n’est pas suivi dans le dépôt : un clone ne le contient pas. Dans une cellule C#, `Directory.GetCurrentDirectory()` indique le répertoire de travail du noyau ; depuis ce répertoire, le code cherche d’abord `data/taxi-fare.csv`, puis `taxi-fare.csv`. À défaut, il télécharge ce dernier depuis la branche [main du jeu d’exemples](https://github.com/dotnet/csharp-notebooks/blob/main/machine-learning/data/taxi-fare.csv). Cette solution suppose un accès réseau et un répertoire accessible en écriture. Le message affiché parle du dossier du carnet ; c’est pourtant le répertoire courant qui fixe le chemin.
- **05 à 07.** Les [ventes quotidiennes](daily-sales.csv), le [modèle Iris](iris_model.onnx) et les [notes de produits](product-ratings.csv) sont fournis. En cas d’erreur de lecture, comparez le répertoire courant du noyau à l’emplacement de ces fichiers.
- **09b.** Le [lecteur UCR](ucr_anomaly_fetch.py) récupère par plages HTTP les cinq séries du [manifeste](ucr_anomaly_manifest.json) et vérifie leur taille et leur empreinte, y compris lors de la relecture du cache local `data/tsad`. Prévoyez un accès réseau au premier passage. Les [tests du lecteur](tests/test_ucr_anomaly_fetch.py) précisent les cas de refus. Les séries elles-mêmes restent hors du dépôt.

### Accéder à `taxi-fare.csv` (ML-02 et ML-04 C#)

Pour reproduire la lecture des taxis hors ligne, préparez à l’avance cet exemplaire de 25 143 609 octets dans le répertoire de travail du noyau. Vérifiez d’abord qu’un autre exemplaire sous `data/` ne prendra pas la priorité et que vous pouvez écrire le fichier de destination. Le téléchargement automatique vise la branche `main` du dépôt d’exemples, qui peut évoluer ; la commande ci-dessous fixe un commit.

```bash
# Depuis le répertoire de travail indiqué par Directory.GetCurrentDirectory()
curl -fL 'https://raw.githubusercontent.com/dotnet/csharp-notebooks/7203f0e9cf6d36325f51a72190acd1386cc914db/machine-learning/data/taxi-fare.csv' -o taxi-fare.csv
printf '%s  %s\n' '7945053060b903642a2ca5484a7edd0457ab4c01b4c9ac8f7d9df18d7bfd1b5c' 'taxi-fare.csv' | sha256sum -c -
```

## Pour aller plus loin — Recherche

**Combien d’alertes peut-on examiner par jour ?** Reprenez 09b en vous interdisant d’utiliser les observations futures. Estimez le niveau de référence sur une période initiale, fixez le seuil sur une deuxième période, puis réservez la fin à l’évaluation. Décidez aussi si dix mesures consécutives au-dessus du seuil constituent dix alertes ou un seul incident. Cette convention change à la fois la charge de travail et la manière de compter les détections. Rapportez ensemble la précision, le rappel, le délai de détection et le nombre d’incidents examinés.

**Où se perd une recommandation ?** Dans 07c, mesurez d’abord la proportion de pistes pertinentes qui parviennent au reclasseur. Évaluez ensuite leur rang final. Le même découpage entre recherche de candidats et reclassement se retrouve dans [RAG-02](../../GenAI/RAG-et-Memoire-Semantique/README.md). Pour modéliser explicitement ce que l’on ignore des préférences d’un utilisateur, poursuivez avec [Infer-14](../../Probas/Infer/README.md#infer-14--systèmes-de-recommandation).

**Que peut-on décider à une date donnée ?** Transposez les fenêtres de 05b à une stratégie de [trading quantitatif](../../QuantConnect/). Notez à quelle date une information est publiée, quand elle entre dans le calcul et quand une décision devient exécutable. Une prévision peut être juste et arriver trop tard.

## Ressources — tous niveaux

- [Documentation ML.NET](https://learn.microsoft.com/dotnet/machine-learning/) · [Exemples exécutables](https://github.com/dotnet/machinelearning-samples) · [Référence des API](https://learn.microsoft.com/dotnet/api/microsoft.ml)
- [AgentsDonnees (06)](../AgentsDonnees/README.md) pour les agents de données · [OrchestrationAgents (07)](../OrchestrationAgents/README.md) pour orchestrer une analyse en Python · [IA générative](../../GenAI/README.md) pour prolonger la génération de candidats
- [Hands-On AI Trading](https://www.hands-on-ai-trading.com/) pour les applications financières · [Licence du dépôt](../../../LICENSE)
