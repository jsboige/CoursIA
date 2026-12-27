# Atelier 5 — Lire un graphique, puis mettre un modèle à l'épreuve

[← Atelier 4 — Les transactions](../Lab4-DataWrangling/README.md) · [↑ Agents de données](../../../README.md) · [Atelier 6 — Le premier outil →](../Lab6-First-Agent/README.md)

La barre de l'électronique dépasse à peine 1 300. Vous aviez pourtant obtenu 1 440 dans l'atelier précédent, sur le même fichier. Avant d'interpréter le graphique, retrouvez la ligne qui a changé de valeur.

Cet atelier prolonge le travail sur les tableaux pandas. Vous apprendrez à relier une figure à ses données, puis à reconnaître le moment où il faut changer de jeu de données pour répondre à une autre question. **Décrire les ventes disponibles et mesurer la qualité d'une prédiction demandent des preuves différentes.**

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture). Pour commencer, comparez les deux figures. Pour évaluer le modèle, rejoignez [le test sur les vins](#une-erreur-sur-cinquante-quatre). Pour concevoir votre propre expérience, examinez la variable qui définit la cible.

## Parcours principal — Licence

| # | Notebook | Ce qu'on y apprend | Public | Pour approfondir |
|---|---|---|---|---|
| 05 | [De la visualisation à la classification](AgD-05-Viz-ML-Python.ipynb) | Vérifier les agrégats sous un graphique et comparer une régression logistique à une règle majoritaire. | Après l'atelier 4 | [Lire le score](#une-erreur-sur-cinquante-quatre) |

![Le chiffre d’affaires de la catégorie Électronique domine ceux des livres et de la maison.](assets/readme/categories.png)

Retournez aux [transactions](../Lab4-DataWrangling/transactions.csv). Après le retrait de la ligne sans quantité, le carnet remplace le prix manquant par la médiane de tous les prix connus, soit 75,90. L'atelier 4 prenait la moyenne des prix du produit A101, soit 120. Pour trois articles, la différence de 44,10 par unité explique l'écart de **132,30** entre les deux totaux de la catégorie Électronique.

![Le chiffre d’affaires chute le 2 octobre avant de remonter les deux jours suivants.](assets/readme/jours.png)

Le mouvement se lit aussi dans le temps. Le point le plus bas représente les trois A101 du 2 octobre, soit 227,70. Le dernier point, à 480, réapparaît grâce à la conversion des dates avec `format="mixed"`. Quatre journées suffisent pour retrouver les transactions derrière la courbe. Elles laissent peu de prise à une hypothèse de saisonnalité.

## Approfondissements — Licence avancée

### Une erreur sur cinquante-quatre

Avec six transactions, réserver 30 % des exemples au test laisserait deux cas pour départager les modèles. Le carnet passe à `load_wine`, fourni avec scikit-learn. Il s'agit de reconnaître l'une de trois classes de vins à partir de treize mesures chimiques. La séparation stratifiée conserve des proportions de classes proches dans les deux lots.

La standardisation et la régression logistique, réunies par `make_pipeline(StandardScaler(), LogisticRegression(...))`, sont ajustées ensemble sur les 124 exemples d'entraînement que `train_test_split` a séparés avec une graine fixée. Sur les 54 cas réservés, le modèle classe correctement 53 vins, contre 21 pour la règle qui choisit toujours la classe majoritaire de l'entraînement. Voilà comment lire les taux de réussite affichés, **0,981 et 0,389**. Une seule répartition entre entraînement et test ne dit pas si cet écart serait stable sur d'autres tirages. La matrice de confusion à compléter dans les exercices dira quelles classes le modèle a confondues.

## Installation — tous niveaux

Utilisez Python 3.10 ou plus récent, pandas 2 ou plus récent, Matplotlib, Seaborn et scikit-learn. Les [dépendances](../../../requirements.txt) incluent Jupyter. Conservez les dossiers des ateliers 4 et 5 côte à côte. Le jeu des vins est disponible hors ligne.

## Pour aller plus loin — Recherche

Après la démonstration, les exercices proposent de comparer les prix moyens et leur distribution (histogramme et boîte à moustaches), de produire un rapport de classification, puis de tracer une courbe ROC avec son AUC pour une nouvelle cible binaire, une teneur en alcool supérieure à la médiane. **Attention à la fuite de cible.** La liste des treize mesures suggérée dans les indices contient `alcohol`. Le modèle pourrait ainsi lire la variable qui donne directement la réponse.

Séparez d'abord les observations. Fixez le seuil sur les seules données d'entraînement et appliquez-le aux deux lots. Retirez `alcohol` des entrées. Que peut-on encore déduire des douze autres mesures ?

La suite bascule vers l'IA agentique : l'[atelier 6](../Lab6-First-Agent/README.md) construit un premier agent outillé, et l'analyse de données confiée à un agent arrive à l'atelier 7.

## Ressources — tous niveaux

[Provenance des deux figures](assets/readme/MANIFEST.md) · [Retrouver les totaux à partir des questions posées à l'agent](../Lab7-Data-Analysis-Agent/README.md)
