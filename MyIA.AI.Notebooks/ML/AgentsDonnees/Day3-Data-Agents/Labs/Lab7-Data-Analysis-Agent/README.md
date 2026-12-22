# Lab 7 : L'Agent d'Analyse de Données

**Objectif :** Construire un agent d'IA capable de comprendre et de répondre à des questions en langage naturel sur un DataFrame Pandas.

Ce laboratoire **fusionne les deux mondes** explorés précédemment : la **Data Science** (Pandas, Labs 1 / 4 / 5) et l'**IA Agentique** (LangChain, Labs 2 / 3 / 6). On obtient un agent spécialisé capable d'exécuter du code Pandas à la volée pour répondre à une question métier formulée en français.

Le carnet recharge les transactions du [Lab 4](../Lab4-DataWrangling/README.md) et les nettoie de nouveau, en imputant cette fois le prix manquant par la moyenne du même produit. L'agent reçoit ce DataFrame et un seul outil, `python_repl_ast`, qui exécute le code Pandas qu'il écrit lui-même : c'est le motif dit **CodeAct**, où l'action de l'agent est du code. Chaque question laisse une trace lisible (outil invoqué, requête exacte, valeur renvoyée), ce qui permet de vérifier que la réponse finale habille une valeur calculée par l'outil, et non un chiffre deviné par le modèle.

## Objectifs d'apprentissage

À la fin de ce lab, vous saurez :

1. Créer un agent spécialisé avec `create_pandas_dataframe_agent` de LangChain
2. Exposer un DataFrame en entrée d'un agent et contrôler son périmètre
3. Dialoguer en langage naturel avec un agent pour obtenir des insights
4. Comprendre comment un LLM raisonne pour utiliser des outils (code Python/Pandas), et lire sa trace pour le vérifier

Les exercices font formuler ses propres questions (filtrage, analyse temporelle, question complexe), comparer les réponses de deux modèles OpenAI sur la même question, puis confier à l'agent un nouveau DataFrame synthétique.

> **Note :** le carnet crée l'agent avec `allow_dangerous_code=True`. Selon le commentaire de la cellule de création, ce paramètre est requis pour autoriser l'exécution du code Python que l'agent génère.

## Prérequis

- [Lab 4 (Data Wrangling)](../Lab4-DataWrangling/README.md) : Pandas manipulation
- [Lab 6 (First Agent)](../Lab6-First-Agent/README.md) : pattern LLM + Tools + Executor
- Clé API OpenAI dans la variable d'environnement `OPENAI_API_KEY`

## Notebook

- [AgD-07-Data-Analysis-Agent-Python.ipynb](AgD-07-Data-Analysis-Agent-Python.ipynb) - notebook étudiant, committé avec les sorties de son exécution (version exécutée de référence)

## Suite et transition

Le Lab 7 termine la sous-série [06-Agents-de-Donnees](../../../README.md). La suite logique est la sous-série [07-Orchestration-d-Agents](../../../../DataScienceWithAgents/07-Orchestration-d-Agents/README.md), qui passe à **Google ADK** (Agent Development Kit). Son Lab 9 confie une analyse de ventes à un agent ADK muni de fonctions Pandas typées, plutôt que d'un exécuteur de code libre, et compare explicitement les deux surfaces d'action : bornée aux outils déclarés d'un côté, exécution Python à encadrer de l'autre.

## Navigation

[<- Index 06-Agents-de-Donnees](../../../README.md) | [Lab 6 <<](../Lab6-First-Agent/README.md) | [>> 07-Orchestration-d-Agents](../../../../DataScienceWithAgents/07-Orchestration-d-Agents/README.md)
