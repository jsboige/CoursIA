# Atelier 1 — Peut-on prévoir les ventes de mars avec les chiffres de janvier et février ?

[↑ Agents de données](../../README.md) · [Atelier 2 — L'appel d'offres →](../../Day2-Document-Agents/Labs/Lab2-RFP-Analysis/README.md)

Le modèle prévoit 214,22 ventes du Widget A le 30 mars. Comment vérifier ce chiffre quand le tableau s'arrête au dernier jour de février ?

Ce premier atelier s'adresse à qui sait lire une boucle Python et découvre l'analyse de données. On y apprend à suivre une observation depuis sa création jusqu'à la prédiction, en gardant à chaque étape la même question en tête. **Sur quelles lignes s'appuie ce résultat ?**

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture). Pour débuter, suivez le parcours jusqu'aux graphiques. Pour interpréter le score, ouvrez [les deux calendriers](#deux-calendriers). Pour mettre la prévision à l'épreuve, changez la façon de réserver les jours de test.

## Parcours principal — Licence

| # | Notebook | Ce qu'on y apprend | Public | Pour approfondir |
|---|---|---|---|---|
| 01 | [Des ventes simulées à la régression](AgD-01-PythonForDataScience-Python.ipynb) | Construire un tableau avec pandas, filtrer ses lignes, représenter des moyennes et ajuster une droite. | Premiers pas en analyse | [Deux calendriers](#deux-calendriers) |

Le carnet simule une ligne par jour et par produit. Cinq produits suivis pendant soixante jours donnent 300 observations. Le filtre `Ventes > 100` en conserve 135. Compter les lignes ainsi retenues et compter les journées où les ventes dépassent ce seuil sont déjà deux calculs différents.

![Les ventes du Widget A fluctuent sur vingt jours. La moyenne de la catégorie Premium dépasse celles des deux autres catégories.](assets/readme/ventes.png)

À gauche, chaque point représente une journée du même produit, sur les vingt premières dates. À droite, chaque barre résume toutes les lignes d'une catégorie sur les soixante jours. La catégorie Premium ne contient qu'un produit. Quel poids lui donneriez-vous pour calculer la moyenne générale ?

## Approfondissements — Licence avancée

### Deux calendriers

La régression utilise le numéro du jour pour prédire les ventes du Widget A. Sur douze jours tirés au hasard parmi les soixante, le coefficient de détermination R² vaut 0,229 et la racine de l'erreur quadratique moyenne atteint 20,66 ventes. La droite saisit une partie de la variation. Elle peut aussi avoir appris sur des dates postérieures à celles qu'on lui demande de prédire.

Le 30 mars est le jour 90 de cette année bissextile. Prolonger la droite jusque-là est une **extrapolation**. Les trois exercices invitent à grouper les ventes par produit, à combiner des filtres puis à comparer deux régressions. Repérez où se situe le jour 7 demandé dans le dernier exercice.

## Installation — tous niveaux

Ouvrez le carnet dans Jupyter avec Python 3.10 ou plus récent, NumPy, pandas, Matplotlib et scikit-learn. Les [dépendances de la série](../../requirements.txt) couvrent aussi les ateliers suivants. Le [petit CSV de ventes](sales_data.csv) offre six lignes pour s'exercer à la lecture de fichiers. Le carnet génère ses propres données avec une graine fixe.

## Pour aller plus loin — Recherche

Réservez les douze derniers jours d'un seul tenant. Comparez la droite à une prévision qui répète chaque jour la dernière vente connue au moment de la coupure. Sur quelle durée pouvez-vous maintenant défendre votre prévision ?

## Ressources — tous niveaux

[Provenance de la figure](assets/readme/MANIFEST.md) · [Nettoyer des transactions](../../Day3-Data-Agents/Labs/Lab4-DataWrangling/README.md) · [Évaluer une classification](../../Day3-Data-Agents/Labs/Lab5-Viz-ML/README.md)
