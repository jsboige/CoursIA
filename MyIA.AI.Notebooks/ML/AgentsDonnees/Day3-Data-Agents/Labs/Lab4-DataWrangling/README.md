# Lab 4 : Data Wrangling avec Pandas

**Objectif :** Nettoyer, corriger et transformer un jeu de données « sale » réaliste avec Pandas, jusqu'à le rendre exploitable pour l'analyse.

Ce laboratoire ouvre la **Journée 3** côté data. Il part du constat classique — la préparation des données occupe l'essentiel du temps d'un projet de data science (la « règle des 80/20 ») — et déroule un pipeline de nettoyage complet sur un jeu de transactions commerciales. Ce fichier sert ensuite deux fois : le [Lab 5](../Lab5-Viz-ML/README.md) rejoue le même nettoyage avant son exploration visuelle, et le [Lab 7](../Lab7-Data-Analysis-Agent/README.md) le confie, nettoyé, à un agent qui l'interroge en langage naturel.

## Objectifs d'apprentissage

À la fin de ce lab, vous saurez :

1. Inspecter un jeu de données et diagnostiquer les valeurs manquantes
2. Imputer intelligemment les valeurs manquantes (au-delà du simple remplissage par zéro)
3. Corriger les types de colonnes (dates, numériques) pour fiabiliser les calculs
4. Créer des colonnes dérivées et agréger les données pour l'analyse
5. Détecter les anomalies (méthode IQR) et les doublons

## Données fournies

- `transactions.csv` : transactions commerciales brutes (colonnes `date`, `id_produit`, `categorie`, `quantite`, `prix_unitaire`), volontairement bruitées : une quantité et un prix manquants, et une date saisie entre apostrophes que la conversion en `datetime` ne sait pas lire. Le fichier ne contient aucun doublon : l'exercice 3 en ajoute un à une copie du DataFrame pour tester la fonction de détection.

## Prérequis

- [Lab 1 (Day 1)](../../../Day1-Foundations/Labs/README.md) : bases Pandas (chargement, filtrage)
- Python 3.10+ avec `pandas`

## Notebook

- [AgD-04-DataWrangling-Python.ipynb](AgD-04-DataWrangling-Python.ipynb) — notebook étudiant (5 étapes guidées + 3 exercices : analyse temporelle, détection d'anomalies par méthode IQR, correction de doublons)

## Suite

[Lab 5 (Visualisation & ML)](../Lab5-Viz-ML/README.md) rejoue ce nettoyage pour l'exploration visuelle (Matplotlib / Seaborn), puis passe sur un jeu plus grand pour sa première classification : le fichier nettoyé ici est trop petit pour qu'un modèle s'y évalue.

## Navigation

[<- Index 06-Agents-de-Donnees](../../../README.md) | [Lab 3 <<](../../../Day2-Document-Agents/Labs/Lab3-CV-Screening/README.md) | [>> Lab 5](../Lab5-Viz-ML/README.md)
