# Lab 6 : Construire son premier Agent

**Objectif :** Comprendre et construire les 4 composants fondamentaux d'un agent d'IA avec LangChain : le **LLM**, les **Outils**, le **Prompt**, et l'**Exécuteur**.

Après avoir utilisé des chaînes LangChain "fil tendu" dans les Labs 2 et 3, ce laboratoire passe à l'**agent** au sens strict : un programme qui utilise un LLM pour **raisonner**, **choisir** des actions parmi un ensemble d'outils, et **itérer** jusqu'à atteindre un objectif. C'est le pivot conceptuel de la Journée 3.

Le carnet le dit en ouvrant : au Lab 5, vous avez écrit l'analyse à la main ; ici, vous vous placez du côté de l'orchestrateur. Pour que les composants restent lisibles, l'outil de départ est volontairement minimal — une racine carrée décorée par `@tool` — et l'analyse de données par agent n'arrive qu'au [Lab 7](../Lab7-Data-Analysis-Agent/README.md). L'exécuteur est le graphe ReAct que construit `create_react_agent` de LangGraph, à partir d'un prompt de messages (`ChatPromptTemplate` et `MessagesPlaceholder`).

## Objectifs d'apprentissage

À la fin de ce lab, vous saurez :

1. Assembler les 4 piliers d'un agent LangChain / LangGraph (LLM, Tools, Prompt, Executor)
2. Créer un outil personnalisé avec le décorateur `@tool`, dont la docstring est ce que le LLM lit pour choisir l'outil
3. Configurer un prompt template pour agent REACT
4. Orchestrer l'exécution avec `create_react_agent` de LangGraph

Les exercices ajoutent un outil de conversion de température, un outil de statistiques descriptives à combiner avec les précédents, un prompt système pédagogique et un outil de puissance.

## Prérequis

- [Lab 5 (Viz + ML)](../Lab5-Viz-ML/README.md) : bases de Machine Learning (scikit-learn)
- [Lab 2 / 3](../../../Day2-Document-Agents/Labs/) : LangChain de base
- Clé API OpenAI dans la variable d'environnement `OPENAI_API_KEY`

## Notebook

- [AgD-06-First-Agent-Python.ipynb](AgD-06-First-Agent-Python.ipynb) - notebook étudiant, committé avec les sorties de son exécution (version exécutée de référence)

## Suite

[Lab 7](../Lab7-Data-Analysis-Agent/README.md) réutilise ce pattern et l'applique à un agent **spécialisé data science** capable de manipuler un DataFrame Pandas en langage naturel.

## Navigation

[<- Index 06-Agents-de-Donnees](../../../README.md) | [Lab 5 <<](../Lab5-Viz-ML/README.md) | [>> Lab 7](../Lab7-Data-Analysis-Agent/README.md)
