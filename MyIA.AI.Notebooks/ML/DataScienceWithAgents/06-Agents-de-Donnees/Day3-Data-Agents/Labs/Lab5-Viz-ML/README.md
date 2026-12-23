# Lab 5 : Visualisation & Machine Learning

**Objectif :** Explorer un jeu de données par la visualisation (Matplotlib / Seaborn), puis construire et évaluer un premier modèle de classification avec Scikit-Learn, en le lisant contre une référence naïve.

Ce laboratoire fait suite au [Lab 4](../Lab4-DataWrangling/README.md). Il recharge le fichier de transactions du Lab 4, rejoue le même nettoyage (quantités manquantes écartées, prix manquants remplacés par la médiane, dates harmonisées, chiffre d'affaires calculé), puis passe à l'**analyse exploratoire visuelle (EDA)** : chiffre d'affaires par catégorie, évolution journalière.

L'étape de **modélisation** change de jeu de données, et le carnet dit pourquoi : après nettoyage, il reste trop peu de transactions pour qu'une séparation entraînement / test ait un sens. La classification se fait donc sur le jeu `load_wine` de scikit-learn (trois cépages, treize mesures chimiques), avec une séparation stratifiée et une graine fixée. Le modèle est une régression logistique précédée d'une standardisation (`make_pipeline(StandardScaler(), LogisticRegression(...))`), et sa précision se lit contre celle d'une baseline qui prédit toujours la classe majoritaire.

## Objectifs d'apprentissage

À la fin de ce lab, vous saurez :

1. Mener une analyse exploratoire visuelle (EDA) avec **Matplotlib** et **Seaborn**
2. Lire un graphique pour en extraire des insights métier (catégories, tendances temporelles)
3. Reconnaître qu'un jeu trop petit ne se modélise pas, préparer features et cible, puis séparer entraînement / test (`train_test_split`, stratifié)
4. Entraîner une **régression logistique** standardisée et lire son accuracy contre la baseline majoritaire ; la matrice de confusion, le rapport de classification et la courbe ROC / AUC sont l'objet des exercices 3 et 4

## Données fournies

- Pas de fichier propre : la partie EDA réutilise `transactions.csv` du [Lab 4](../Lab4-DataWrangling/) (chemin relatif `../Lab4-DataWrangling/transactions.csv`).
- La partie modélisation charge `load_wine`, fourni par scikit-learn (aucun téléchargement).

## Prérequis

- [Lab 4 (Data Wrangling)](../Lab4-DataWrangling/README.md) : le nettoyage rejoué ici
- Python 3.10+ avec `pandas`, `matplotlib`, `seaborn`, `scikit-learn`

## Notebook

- [AgD-05-Viz-ML-Python.ipynb](AgD-05-Viz-ML-Python.ipynb) — notebook étudiant (exemple guidé + exercices : prix moyen par catégorie et classification binaire « alcool élevé », distribution des prix en histogramme et boîte à moustaches, matrice de confusion et rapport de classification, courbe ROC sur la cible binaire)

## Suite

[Lab 6 (First Agent)](../Lab6-First-Agent/README.md) bascule vers l'**IA agentique** : il construit un premier agent LangChain sur un outil volontairement minimal, pour en isoler les composants. L'analyse de données confiée à un agent arrive au [Lab 7](../Lab7-Data-Analysis-Agent/README.md).

## Navigation

[<- Index 06-Agents-de-Donnees](../../../README.md) | [Lab 4 <<](../Lab4-DataWrangling/README.md) | [>> Lab 6](../Lab6-First-Agent/README.md)
