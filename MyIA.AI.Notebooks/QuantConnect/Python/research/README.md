# QuantBook — du cours de clôture au modèle que l’on peut relire

[↑ Parcours QC-Py](../README.md) · [QuantConnect](../../README.md) · [Projets](../../projects/) · [Recherche sur données locales](../../research/README.md)

La forêt d’arbres reconnaît 51 hausses sur 80. À première vue, elle sait donc quelque chose du lendemain. Pour en juger, il manque une ligne au bilan. Que se passe-t-il les jours où le marché ne monte pas ? Sur 66 de ces journées, la forêt annonce encore 53 hausses. Au total, **répondre systématiquement « hausse » aurait donné davantage de bonnes réponses** sur le test du carnet.

Les travaux pratiques qui accompagnent [QC-Py-19](../QC-Py-19-ML-Supervised-Classification-Python.ipynb) et [QC-Py-22](../QC-Py-22-Deep-Learning-LSTM-Python.ipynb) suivent une prévision de sa naissance dans un historique de marché jusqu’à son enregistrement pour un algorithme. Dans le premier, on prédit un sens de variation. Dans le second, on vise un prix. Chaque changement de cible oblige à choisir une autre façon de mesurer le succès et à préciser ce que le modèle pouvait savoir le jour de la prévision.

Pour commencer, il suffit de savoir lire une série chronologique avec pandas et distinguer apprentissage et test. La seconde expérience suppose quelques notions sur les tenseurs et les réseaux récurrents.

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture). Chaque carnet prolonge directement son chapitre de cours.

- **Découvrir** · Retrouvez votre chapitre dans le [parcours principal](#parcours-principal--licence) et lisez la figure correspondante.
- **Approfondir** · Refaites le décompte des [erreurs de direction](#autour-de-01--lire-les-quatre-cases) ou repérez le premier instant auquel la [normalisation des prix](#autour-de-02--dater-chaque-prévision) connaît le futur.
- **Explorer** · Suivez les données [du carnet au projet](#pour-aller-plus-loin--recherche) avant de tenter une simulation de stratégie.

## Parcours principal — Licence

| # | Notebook | Ce qu'on y apprend | Public | Pour approfondir |
|---|---|---|---|---|
| 01 | [Classification sur SPY](QC-Py-Research-01-Classification-Python.ipynb) | Construire les indicateurs, prédire la direction du lendemain et juger la forêt par rapport à une règle constante. | Après [QC-Py-19](../QC-Py-19-ML-Supervised-Classification-Python.ipynb) | [Matrice de confusion](#autour-de-01--lire-les-quatre-cases) |
| 02 | [Prévision de prix par LSTM](QC-Py-Research-02-LSTM-Python.ipynb) | Former des fenêtres de cours, mesurer l’erreur en dollars et retrouver les paramètres sauvegardés. | Après [QC-Py-22](../QC-Py-22-Deep-Learning-LSTM-Python.ipynb) | [Chronologie du test](#autour-de-02--dater-chaque-prévision) |

## Approfondissements — Licence avancée

### Autour de 01 — Lire les quatre cases

QuantBook demande les cours de SPY et de QQQ du 5 juin 2024 au 10 juin 2026 exclu. Le carnet isole les 504 observations de SPY parmi les 1 008 reçues. C’est à partir de cette seule série qu’il calcule quinze variables, dont les rendements passés, les moyennes mobiles et la volatilité. Les premières séances alimentent les fenêtres de calcul. Le carnet entraîne cent arbres sur les 338 premières observations utilisables et les teste sur les 146 suivantes. Le carnet effectue **une seule coupure chronologique**.

![Matrice de confusion de la forêt, avec 13 et 51 bonnes réponses sur la diagonale, 53 et 29 erreurs hors diagonale.](assets/readme/confusion.png)

Lisez la diagonale. Les 13 journées sans hausse reconnues et les 51 hausses bien prévues donnent 64 bonnes réponses sur 146, soit **43,84 %**. La règle constante aurait obtenu 80 sur 146, soit **54,79 %**. On pouvait choisir cette règle dès l’apprentissage, où les hausses étaient déjà majoritaires. La colonne de droite montre pourquoi il est si coûteux ici de se tromper en faveur de la hausse.

Il reste à vérifier ce que signifie une « vraie » baisse. Le code regroupe sous cette étiquette tout rendement qui n’est pas strictement positif. À la dernière date, le décalage d’une ligne laisse le rendement du lendemain inconnu. La comparaison à zéro fournit pourtant la classe 0. Le nettoyage ultérieur peut conserver cette ligne puisque le rendement futur a déjà disparu de la table. **À essayer** · Écartez les rendements futurs manquants avant de construire la cible, puis recalculez les deux scores sur les mêmes dates.

### Autour de 02 — Dater chaque prévision

Cette fois, QuantBook demande les **756 dernières séances** de SPY. Le calendrier se déplace avec l’exécution. Chaque exemple présente au réseau les soixante clôtures précédant celle qu’il doit prédire. La première fenêtre consomme soixante observations, ce qui laisse 696 cibles. Le réseau LSTM à deux couches apprend sur les 556 premières et réserve les 140 suivantes au test.

![Sur les trente dernières prédictions, la courbe rouge du LSTM suit la montée des cours et tarde à reproduire le décrochage final.](assets/readme/previsions.png)

À droite du graphique, le cours redescend brutalement tandis que la prévision monte encore. Un modèle qui reporte simplement le dernier cours connu aurait lui aussi suivi la tendance avec retard. La racine de l’erreur quadratique moyenne de **10,14 dollars** et l’erreur absolue moyenne en pourcentage de **1,21 %** résument le test enregistré. Pour mesurer le gain du réseau, il reste à calculer ces mêmes erreurs pour la prévision de persistance.

Un autre détail se joue avant la première fenêtre. `MinMaxScaler` apprend le minimum et le maximum sur toute la série, test compris. Une clôture future peut donc changer l’échelle des exemples passés. Reprenez l’expérience en ajustant la transformation sur la période d’apprentissage seule. Que devient un nouveau sommet quand on conserve cette échelle pendant le test ?

[Provenance des deux figures](assets/readme/MANIFEST.md)

## Installation — tous niveaux

Ouvrez le carnet dans l’environnement Research de QuantConnect en suivant le [guide de démarrage](../../GETTING-STARTED.md). Il faut un accès à QuantBook et aux historiques journaliers. Les analyses utilisent pandas, NumPy, Matplotlib et scikit-learn, avec joblib pour la forêt et PyTorch pour le réseau. La sortie du second carnet a été obtenue sur processeur.

Les dernières cellules écrivent dans l’ObjectStore. Vérifiez les clés `classification_model`, `classification_config` et `lstm_spy_model` avant de les lancer pour éviter d’écraser une expérience précédente. Si vous les personnalisez, reportez les mêmes noms dans le projet qui doit les relire. Pour travailler hors de cet environnement, le [dossier de recherche autonome](../../research/README.md) propose des expériences distinctes sur données locales.

## Pour aller plus loin — Recherche

**Une sauvegarde suffit-elle pour reproduire une décision ?** Le premier carnet enregistre la forêt et la liste ordonnée de ses variables. Le [programme de classification](../../projects/ML-Classification/main.py) va plus loin que l’extrait pédagogique et recharge le modèle avec `joblib.load`. Suivez toutefois `volatility_20d` jusqu’à sa valeur. Le carnet emploie vingt rendements. La boucle du programme en construit au plus dix-neuf et retient alors zéro. Avant toute simulation, comparez les quinze valeurs produites des deux côtés pour une même date.

Le second carnet relit 128 197 octets et affiche les clés de la sauvegarde, dont les poids et les bornes de normalisation. Mais les poids ne peuvent être repris tels quels par le [programme LSTM](../../projects/DL-LSTM/main.py). Le carnet entraîne un réseau unidirectionnel suivi d’une couche de sortie `fc` à 50 entrées. Le projet construit un réseau bidirectionnel et attend deux couches, `fc1` et `fc2`, dont la première reçoit 100 valeurs. **La clé de stockage est commune, les architectures sont incompatibles.**

Même si les options de lecture de PyTorch permettent de retrouver les scalaires NumPy de la sauvegarde, `load_state_dict` ne peut pas faire correspondre ces paramètres. Pour vérifier le transfert, commencez par reconstruire exactement le réseau du carnet et contrôlez que tous les poids ont été chargés. On peut alors comparer les prévisions avant et après sauvegarde sur une même fenêtre de soixante cours, une fois les prix revenus en dollars.

Enfin, placez sur un même calendrier les données ayant servi à ajuster le modèle et la période simulée. Avec les modèles de ces exécutions, les dates des deux projets recoupent l’apprentissage. Pour simuler une décision passée, entraînez le modèle uniquement sur les données disponibles à cette date, puis comptabilisez les coûts. Les figures mesurent ici des erreurs de prévision. La rentabilité d’une stratégie reste à évaluer.

## Ressources — tous niveaux

- [ML-Classification](../../projects/ML-Classification/README.md) aide à suivre le passage d’une probabilité de hausse à une décision.
- [DL-LSTM](../../projects/DL-LSTM/README.md) permet de retrouver la préparation des séquences et le cycle de vie du réseau dans l’algorithme.
- [Parcours Python](../README.md) situe ces travaux pratiques parmi les cours, les expériences de recherche et les projets exécutables.
