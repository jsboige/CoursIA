# Journée 3 — Data wrangling & premiers agents autonomes

[← 06-Agents-de-Donnees (track)](../README.md) | [← Journée 2](../Day2-Document-Agents/README.md) | [07-Orchestration-d-Agents (Google ADK) →](../../DataScienceWithAgents/07-Orchestration-d-Agents/README.md)

La **Journée 3** clôt le track LangChain en deux temps. D'abord les données, à la main : nettoyer un jeu de transactions sales (Lab 4), l'explorer visuellement et entraîner un premier classifieur (Lab 5). Ensuite l'agent : en assembler les composants autour d'un outil minimal (Lab 6), puis lui confier un DataFrame qu'il interroge en écrivant son propre code Pandas (Lab 7). L'ordre est voulu : on ne juge la réponse d'un agent d'analyse que si l'on sait faire soi-même l'analyse qu'on lui délègue.

## Labs

| Lab | Sujet | Concept-phare |
|-----|-------|---------------|
| [Lab 4 — Data Wrangling](Labs/Lab4-DataWrangling/AgD-04-DataWrangling-Python.ipynb) | nettoyer un jeu de données « sale » réaliste | Pandas au service de la robustesse |
| [Lab 5 — Viz & ML](Labs/Lab5-Viz-ML/AgD-05-Viz-ML-Python.ipynb) | exploration visuelle des transactions, puis classification scikit-learn sur `load_wine` | un modèle se lit contre la baseline majoritaire |
| [Lab 6 — First Agent](Labs/Lab6-First-Agent/AgD-06-First-Agent-Python.ipynb) | construire son premier agent LangChain / LangGraph | les 4 composants : LLM, Outils, Prompt, Exécuteur |
| [Lab 7 — Data Analysis Agent](Labs/Lab7-Data-Analysis-Agent/AgD-07-Data-Analysis-Agent-Python.ipynb) | agent répondant en langage naturel sur un DataFrame | l'agent écrit et exécute le code, sa trace se vérifie |

## Enchaînement

Les labs de la journée se suivent, et chacun part de ce que le précédent a construit :

| Depuis | Vers | Ce qui est repris |
|---|---|---|
| Lab 4 — Data Wrangling | [Lab 5 — Viz & ML](Labs/Lab5-Viz-ML/AgD-05-Viz-ML-Python.ipynb) | le fichier de transactions et son nettoyage, rejoué avant l'exploration visuelle ; la classification passe sur `load_wine`, le fichier nettoyé étant trop petit pour qu'un modèle s'y évalue |
| Lab 5 — Viz & ML | [Lab 6 — First Agent](Labs/Lab6-First-Agent/AgD-06-First-Agent-Python.ipynb) | le changement de posture : l'analyse était écrite à la main, on passe du côté de l'orchestrateur ; l'outil de l'agent reste volontairement minimal (une racine carrée) |
| Lab 6 — First Agent | [Lab 7 — Data Analysis Agent](Labs/Lab7-Data-Analysis-Agent/AgD-07-Data-Analysis-Agent-Python.ipynb) | les quatre composants de l'agent, appliqués aux transactions du Lab 4 nettoyées de nouveau |

## Prérequis

- Avoir suivi la [Journée 2](../Day2-Document-Agents/README.md) (analyse documentaire par chaînes LCEL).
- **LangChain** + clé API OpenAI dans la variable d'environnement `OPENAI_API_KEY` (les labs 6 et 7 appellent un LLM).

## Suite

Le workshop se poursuit avec le track **Google ADK** dans [`07-Orchestration-d-Agents`](../../DataScienceWithAgents/07-Orchestration-d-Agents/README.md) : fondations ADK et premier agent à outils typés (Labs 8 et 9), système multi-agents DS-STAR, recherche de solutions MLE-STAR, puis mise en production.
