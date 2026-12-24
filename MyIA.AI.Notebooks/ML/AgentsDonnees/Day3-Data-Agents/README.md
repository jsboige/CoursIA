# Journée 3 — Des transactions au premier agent d’analyse

[← Journée 2 · Les documents](../Day2-Document-Agents/README.md) · [↑ Agents de données](../README.md) · [Orchestration avec Google ADK →](../../OrchestrationAgents/README.md)

Le service commercial demande le chiffre d’affaires réalisé du 1er au 4 octobre. Vous additionnez les ventes jour par jour et trouvez **1 359,80**. Votre collègue lit **1 707,50** sur ses graphiques. L’agent répond **1 839,80**. Vous êtes pourtant partis du même fichier.

Pour départager ces réponses, on peut commencer par poser une autre question. Combien d’articles de jardin l’entreprise a-t-elle vendus ? Dans [le fichier brut](Labs/Lab4-DataWrangling/transactions.csv), le produit D404 a un prix et une date. La case de la quantité est vide. Dans les tableaux préparés pour l’analyse, la ligne entière a disparu. Même la plus grande des trois sommes ne suffit donc pas à établir le chiffre d’affaires réel.

Au fil de la journée, vous allez confier au modèle une part croissante du calcul. Votre premier travail sera de produire vous-même des résultats auxquels comparer ses réponses. C’est la dernière journée du parcours LangChain ; elle suppose la [journée 2](../Day2-Document-Agents/README.md) suivie.

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture).

- **Pour retrouver les montants**, suivez les transactions A101 du 2 et du 4 octobre, puis consultez [les trois calculs](#trois-sommes-pour-un-même-fichier).
- **Pour évaluer un modèle**, ouvrez l’atelier 5 à sa partie classification, sur le jeu `load_wine` : un score s’y lit contre celui d’une baseline qui répond toujours la classe majoritaire. [Le passage aux vins](#changer-de-données-pour-évaluer-un-modèle) explique ce que les ventes permettent de mesurer.
- **Pour construire un agent**, comparez [la réponse finale de l’atelier 6 et la trace d’appel de l’atelier 7](#la-trace-du-calcul). Vous pouvez les lire sans lancer de code.

## Parcours principal — De la découverte à l’expérimentation

| # | Notebook ou série | Ce qu'on y apprend | Public | Pour approfondir |
|---|---|---|---|---|
| 04 | [Préparer les transactions](Labs/Lab4-DataWrangling/README.md) | Suivre une ligne quand on remplace un prix, convertit une date et regroupe les ventes avec pandas. | Bases de Python | [Carnet de préparation](Labs/Lab4-DataWrangling/AgD-04-DataWrangling-Python.ipynb) |
| 05 | [Lire une figure et tester une prédiction](Labs/Lab5-Viz-ML/README.md) | Refaire le calcul sous une courbe, puis comparer un classifieur à une règle simple sur des exemples réservés. | Après l’atelier 4 | [Carnet de visualisation et de classification](Labs/Lab5-Viz-ML/AgD-05-Viz-ML-Python.ipynb) |
| 06 | [Donner un outil au modèle](Labs/Lab6-First-Agent/README.md) | Décrire une fonction, construire une boucle ReAct avec LangGraph autour des quatre composants de l’agent (LLM, outils, prompt, exécuteur) et savoir où la trajectoire des appels est conservée. | Chaînes LangChain de la journée 2 | [Carnet du premier agent](Labs/Lab6-First-Agent/AgD-06-First-Agent-Python.ipynb) |
| 07 | [Interroger le tableau en français](Labs/Lab7-Data-Analysis-Agent/README.md) | Appliquer ces composants aux transactions, lire l’expression Python écrite par le modèle, vérifier sa valeur et préciser la portée de la réponse. | Après les ateliers 4 et 6 | [Carnet de l’agent analyste](Labs/Lab7-Data-Analysis-Agent/AgD-07-Data-Analysis-Agent-Python.ipynb) |

## Approfondissements — Licence et master

### Trois sommes pour un même fichier

En repartant du tableau de l’atelier 4, regroupez le chiffre d’affaires par date. Dans le fichier brut, le 4 octobre est entouré d’apostrophes sur la ligne de quatre A101. La conversion donne `NaT`, la valeur manquante pour les dates. Par défaut, `groupby` écarte cette clé. Les quatre articles à 120 comptent toujours dans la catégorie Électronique.

| Calcul | Prix des trois A101 du 2 octobre | Vente de 480 du 4 octobre | Somme |
|---|---:|---|---:|
| Regroupement par date à essayer après l’atelier 4 | 120,00 | Écartée du regroupement | 1 359,80 |
| Courbe de l’atelier 5 | 75,90 | Rattachée au 4 octobre | 1 707,50 |
| Somme de la colonne par l’agent de l’atelier 7 | 120,00 | Incluse dans la colonne | 1 839,80 |

Prenez la dernière ligne comme point de départ. Retirez 480 et vous retrouvez la première. Revenez maintenant au prix du 2 octobre. La moyenne des prix connus de ce produit vaut 120. La médiane de tous les prix renseignés après filtrage vaut 75,90. L’écart de 44,10 sur trois unités explique les **132,30** qui séparent les deux dernières lignes.

L’atelier 7 reprend la moyenne par produit du 4 et le mode de lecture des dates du 5, `format="mixed"`. On retrouve quatre dates distinctes dans la trace. Pour contrôler le total, on peut aussi additionner les résultats par catégorie, soit 1 440 en électronique, 248 en livres et 151,80 pour la maison.

### Changer de données pour évaluer un modèle

Les six transactions conservées suffisent à repérer une anomalie sur une courbe. Si l’on en réservait 30 % pour évaluer un modèle, une seule erreur ferait basculer le score de cinquante points de pourcentage.

L’atelier 5 passe donc à `load_wine`, un jeu de données fourni avec scikit-learn. Le modèle apprend à distinguer trois classes de vins à partir de mesures chimiques. Sur les 54 vins réservés au test, la régression logistique en classe correctement 53. Prédire systématiquement la classe la plus fréquente de l’entraînement donne 21 bonnes réponses. Les deux règles ont répondu aux mêmes questions. Il reste à voir si l’écart se maintient sur d’autres répartitions des vins.

### La trace du calcul

À la [journée précédente](../Day2-Document-Agents/README.md), le programme fixait l’ordre des appels. Dans l’atelier 6, vous décrivez au modèle une fonction de calcul de racine carrée. La consigne encourage son utilisation et le graphe ReAct de LangGraph exécute les appels demandés. Le carnet affiche le dernier message, qui donne 16 pour la racine de 256. Pour savoir si la fonction a servi, cherchez dans `result["messages"]` la demande d’appel et le retour de l’outil.

Avec l’agent de l’atelier 7, on peut lire toute la séquence. Le modèle propose `df['chiffre_affaires'].sum()`, l’outil `python_repl_ast` renvoie `1839.8` et le modèle rédige la réponse. Cette trace établit la somme de la colonne. Pour savoir ce que vaut la colonne, il fallait remonter jusqu’à la ligne sans quantité.

## Installation et précautions

Les sorties se lisent sans clé. Pour refaire les calculs des ateliers 4 et 5, utilisez Python 3.10 ou plus récent, pandas 2 ou plus récent et les [dépendances de la série](../requirements.txt). Conservez les dossiers côte à côte et ouvrez chaque carnet depuis son propre répertoire. Les ateliers 5 et 7 relisent le CSV du 4.

Les ateliers 6 et 7 appellent `gpt-5-mini` avec `OPENAI_API_KEY`. Les appels peuvent être facturés. **L’atelier 7 autorise l’exécution de Python généré** avec les droits du noyau. Utilisez un environnement isolé, sans fichiers personnels, accès internes ni autres secrets, avec les données fictives et un accès au modèle limité à l’exercice. La vérification manuelle des calculs se fait hors ligne.

## Pour aller plus loin — Recherche

Avant de changer de modèle comme le proposent les exercices, gardez la question et l’agent fixes. Modifiez une seule règle de préparation à la fois. Prévoyez l’effet sur le total, les catégories et le nombre de jours, puis comparez vos prévisions à la trace. Quel contrôle détecte une date perdue quand le total général reste inchangé ?

Dans [l’atelier 9](../../07-Orchestration-d-Agents/Day4-Foundations/OA-09-First-ADK-Agent-Python.ipynb), les fonctions sont écrites à l’avance. Ses fonctions portent sur un autre fichier de ventes. Que peut répondre l’agent quand aucune d’elles ne correspond à la question posée ?

La [suite du parcours](../../07-Orchestration-d-Agents/README.md) passe à Google ADK : fondations et premier agent à outils typés (ateliers 8 et 9), système multi-agents DS-STAR, recherche de solutions MLE-STAR, puis mise en production.

## Ressources — Tous niveaux

[Transactions originales](Labs/Lab4-DataWrangling/transactions.csv) · [ReAct](https://arxiv.org/abs/2210.03629) · [CodeAct](https://arxiv.org/abs/2402.01030) · [Suite du parcours avec Google ADK](../../OrchestrationAgents/README.md)
