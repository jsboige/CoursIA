# AgentsDonnees (06) — Agents de données avec LangChain et LangGraph

[← ML (famille parente)](../README.md) | [OrchestrationAgents (07, Google ADK) →](../OrchestrationAgents/README.md)

Le track **LangChain** du workshop. Il mène de la prise en main des outils data science (Journée 1) à un agent qui répond à une question métier en écrivant et en exécutant lui-même son code Pandas (Journée 3). C'est le compagnon opérationnel des fondations [`PythonDonnees (01)`](../PythonDonnees/README.md) et [`02-ML-Cours`](../DataScienceWithAgents/02-ML-Cours/README.md) : on y apprend à orchestrer un LLM pour qu'il accomplisse des tâches data science concrètes — analyser un appel d'offres, pré-qualifier des CVs fictifs, interroger un DataFrame en langage naturel — sans jamais perdre la capacité de vérifier ce qu'il a fait.

## Pourquoi cette série — découverte

Le fil conducteur du workshop est un **changement de paradigme** : passer de *l'écriture* du code data science à *l'orchestration* d'agents LLM qui le produisent. Ce track introduit ce saut par paliers, en laissant chaque fois un peu plus de liberté au modèle, et en montrant chaque fois comment le contrôler.

- **La chaîne** (Labs 2 et 3) : `prompt | llm` en LCEL. Le chemin est écrit d'avance, le modèle remplit chaque étape ; le contrôle est la sortie structurée, relue par un humain.
- **L'agent à outils** (Lab 6) : le modèle choisit l'outil et itère, dans le graphe ReAct de `create_react_agent` (LangGraph). L'outil est volontairement minimal, pour que les quatre composants — LLM, outil, prompt, exécuteur — restent lisibles ; le contrôle est la docstring de l'outil, que le modèle lit pour décider.
- **L'agent qui écrit du code** (Lab 7) : `create_pandas_dataframe_agent` lui donne un interpréteur Python sur le DataFrame. C'est le motif CodeAct, où l'action est du code ; le contrôle est la trace — outil invoqué, requête exacte, valeur renvoyée — qui montre que la réponse habille un calcul et non un chiffre deviné.

Les Labs 1, 4 et 5 restent écrits à la main, sans LLM. Ce n'est pas un détour : on ne juge la réponse d'un agent d'analyse que si l'on sait faire soi-même l'analyse qu'on lui délègue.

## Comment lire ce README — découverte

Le principe [« Choisir sa vitesse de lecture »](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture) distingue parcours principal, approfondissements et prolongements de recherche.

- **Vous découvrez** : suivez le parcours principal du Lab 1 au Lab 7, dans l'ordre. Chaque lab a son propre README (objectifs, données fournies, exercices, suite), lié depuis la colonne « Notebook ».
- **Vous creusez un lab** : « Approfondissements » donne les exercices de chaque lab et ce que les autres sous-séries de la famille ML ajoutent à chacun.
- **Vous enseignez** : le track est découpé en journées, une par dossier (`Day1-Foundations`, `Day2-Document-Agents`, `Day3-Data-Agents`), chacune avec son README ; « Installation » dit quels labs demandent une clé API.

## Parcours principal — découverte et Licence

Les numéros suivent l'ordre du workshop ; chaque lab suppose les précédents.

| Lab | Notebook | Ce qu'on y apprend | Ce qui passe au lab suivant |
|-----|----------|--------------------|-----------------------------|
| 1 | Journée 1 — [Bases data science](Day1-Foundations/Labs/AgD-01-PythonForDataScience-Python.ipynb) · [README](Day1-Foundations/Labs/README.md) | Construire un DataFrame de ventes synthétiques (graine fixée), le décrire, le filtrer, tracer ses tendances avec Matplotlib, puis une première régression linéaire évaluée sur un jeu de test. Aucune expérience préalable requise. | le socle Pandas que les Labs 4, 5 et 7 reprennent |
| 2 | Journée 2 — [RFP Analysis](Day2-Document-Agents/Labs/Lab2-RFP-Analysis/AgD-02-RFP-Analysis-Python.ipynb) · [README](Day2-Document-Agents/Labs/Lab2-RFP-Analysis/README.md) | Deux chaînes LCEL enchaînées sur un appel d'offres en texte libre : extraire les besoins, puis rédiger une proposition technique à partir de l'extraction. | le motif `prompt \| llm` et la sortie structurée |
| 3 | Journée 2 — [CV Screening](Day2-Document-Agents/Labs/Lab3-CV-Screening/AgD-03-CV-Screening-Python.ipynb) · [README](Day2-Document-Agents/Labs/Lab3-CV-Screening/README.md) | Le même motif sur des CVs fictifs comparés à une offre : grille de notation à critères explicites, résumé pour le recruteur, humain dans la boucle pour la décision. | la limite du motif : le chemin est fixé d'avance, le modèle ne choisit aucune action |
| 4 | Journée 3 — [Data Wrangling](Day3-Data-Agents/Labs/Lab4-DataWrangling/AgD-04-DataWrangling-Python.ipynb) · [README](Day3-Data-Agents/Labs/Lab4-DataWrangling/README.md) | La règle des 80/20 de la préparation : diagnostiquer et imputer les manquants, corriger les types (dont une date mal saisie), créer des colonnes dérivées, repérer anomalies (IQR) et doublons. | le fichier de transactions et son nettoyage |
| 5 | Journée 3 — [Viz & ML](Day3-Data-Agents/Labs/Lab5-Viz-ML/AgD-05-Viz-ML-Python.ipynb) · [README](Day3-Data-Agents/Labs/Lab5-Viz-ML/README.md) | Explorer les transactions nettoyées avec Seaborn ; puis, le fichier étant trop petit pour qu'un modèle s'y évalue, classer les vins de `load_wine` par régression logistique standardisée et lire sa précision contre la baseline majoritaire. | l'analyse écrite à la main, dont on va déléguer l'exécution |
| 6 | Journée 3 — [First Agent](Day3-Data-Agents/Labs/Lab6-First-Agent/AgD-06-First-Agent-Python.ipynb) · [README](Day3-Data-Agents/Labs/Lab6-First-Agent/README.md) | Les quatre composants d'un agent : le LLM, un outil `@tool` minimal (racine carrée), un prompt de messages, et le graphe ReAct de `create_react_agent`, qui laisse le modèle choisir l'outil et itérer. | le motif agent, prêt à recevoir un outil de données |
| 7 | Journée 3 — [Data Analysis Agent](Day3-Data-Agents/Labs/Lab7-Data-Analysis-Agent/AgD-07-Data-Analysis-Agent-Python.ipynb) · [README](Day3-Data-Agents/Labs/Lab7-Data-Analysis-Agent/README.md) | Un agent `create_pandas_dataframe_agent` sur les transactions du Lab 4 : il écrit son code Pandas, l'exécute par `python_repl_ast` (d'où `allow_dangerous_code=True`), et sa trace se lit pour vérifier chaque réponse. | vers [07](../OrchestrationAgents/README.md) : la même délégation avec des outils typés (Lab 9) |

## Approfondissements — Licence et lectures avancées

### Les exercices de chaque lab

Chaque lab se termine par des exercices à compléter, écrits comme des gabarits (`# TODO`, `# Indice`, `# Etape N`) ; les solutions ne sont pas dans le carnet.

- **Lab 1** : statistiques par produit, filtrage conditionnel, prédictions par produit.
- **Lab 2** : estimer un budget à partir de l'appel d'offres, comparer deux appels d'offres, écrire sa propre chaîne d'extraction.
- **Lab 3** : grille d'analyse à cinq critères, email de retour personnalisé, classement automatique de plusieurs candidats.
- **Lab 4** : analyse temporelle, détection d'anomalies par IQR, détection d'un doublon ajouté à une copie du DataFrame.
- **Lab 5** : prix moyen par catégorie et classification binaire « alcool élevé », distribution des prix (histogramme, boîte à moustaches), matrice de confusion et rapport de classification, courbe ROC sur la cible binaire.
- **Lab 6** : outil de conversion de température, outil de statistiques descriptives combiné aux précédents, prompt système pédagogique, outil de puissance.
- **Lab 7** : formuler ses propres questions (filtrage, analyse temporelle, question complexe), comparer deux modèles OpenAI sur la même question, confier à l'agent un nouveau DataFrame synthétique.

### Ce que les autres sous-séries ajoutent à ce track

- **Le nettoyage du Lab 4** se fait sur un fichier jouet. Le carnet [1.5 — Exploration et nettoyage de données réelles](../PythonDonnees/notebooks/PyDS-05-Exploration_Nettoyage_Donnees_Reelles-Python.ipynb) mène le même geste sur un jeu réel, avec un journal de nettoyage qui garde la trace de chaque décision.
- **La classification du Lab 5** est lue contre une seule référence, la baseline majoritaire. Le socle [02-ML-Cours](../DataScienceWithAgents/02-ML-Cours/README.md) dit pourquoi elle ne suffit pas toujours : [MLC-01](../DataScienceWithAgents/02-ML-Cours/MLC-01-Workflow-ML-Python.ipynb) montre pourquoi l'on sépare entraînement et test — le surapprentissage n'apparaît qu'en comparant les deux scores —, [MLC-05](../DataScienceWithAgents/02-ML-Cours/MLC-05-Biais-Variance-CV-ROC-Python.ipynb) la validation croisée et le coût du seuil derrière la courbe ROC des exercices, [MLC-12](../DataScienceWithAgents/02-ML-Cours/MLC-12-Donnees-Desequilibrees-Python.ipynb) la précision qui ment quand une classe est rare.
- **La notation du Lab 3** est une décision automatisée sur des personnes. [MLC-05c — Équité par sous-groupe](../DataScienceWithAgents/02-ML-Cours/MLC-05c-Equite-Sous-Groupes-Python.ipynb) montre qu'un score global peut masquer des écarts entre groupes, et [MLC-15 — La donnée comme responsabilité](../DataScienceWithAgents/02-ML-Cours/MLC-15-Donnee-Comme-Responsabilite-Python.ipynb) ce qu'un modèle entraîné laisse fuir de ses données (inférence d'appartenance) et comment s'en protéger (confidentialité différentielle, datasheet, model card).
- **L'agent du Lab 7** exécute un code qu'il écrit lui-même. Dans [OrchestrationAgents (07)](../OrchestrationAgents/README.md), le [Lab 9](../OrchestrationAgents/Day4-Foundations/OA-09-First-ADK-Agent-Python.ipynb) remplace cet interpréteur par des fonctions Pandas typées et compare les deux surfaces d'action ; le [Lab 11](../OrchestrationAgents/Day5-DS-Star/OA-11-Planner-Coder-Loop-Python.ipynb) ajoute un vérificateur qui juge le résultat exécuté au regard de la question et renvoie le code au raffinement, puis contrôle la réponse par un calcul déterministe.

## Objectifs d'apprentissage

À l'issue du track, l'apprenant sait :

1. Charger, nettoyer, visualiser et modéliser des données avec Pandas / Matplotlib / Seaborn / scikit-learn, et lire un modèle contre une baseline (Labs 1, 4, 5).
2. Orchestrer un LLM avec des chaînes LCEL pour extraire une information structurée d'un texte libre (Labs 2, 3).
3. Assembler les **4 composants** d'un agent (LLM, Outils, Prompt, Exécuteur) et l'armer d'outils, jusqu'à l'interpréteur Pandas (Labs 6, 7).
4. Lire la trace d'un agent pour vérifier sa réponse, et distinguer les tâches où un agent apporte un gain réel de celles qu'il vaut mieux coder à la main.

## Prérequis — découverte

- Fondations [`PythonDonnees (01)`](../PythonDonnees/README.md) (NumPy/Pandas) et idéalement [`02-ML-Cours`](../DataScienceWithAgents/02-ML-Cours/README.md) (workflow scikit-learn). Le Lab 1 suffit à démarrer sans expérience préalable en data science.
- Une clé API OpenAI pour les labs qui appellent un LLM (voir « Installation »).

## Installation — pratique, tous niveaux

- Dépendances : `pip install -r requirements.txt` depuis ce dossier. Le [manifeste](requirements.txt) ne contient que ce que les labs du track importent : LangChain (`langchain`, `langchain-core`, `langchain-openai`, `langchain-community`, `langchain-experimental`), LangGraph, pandas, NumPy, scikit-learn, Matplotlib, Seaborn et Jupyter.
- Noyau : Python 3 standard (`python3`).
- Clé API : les Labs 2, 3, 6 et 7 lisent la variable d'environnement `OPENAI_API_KEY` et utilisent `gpt-5-mini` par défaut. Définissez-la dans votre environnement avant de lancer Jupyter ; ne l'écrivez jamais dans un carnet et ne la committez pas. Les Labs 1, 4 et 5 n'appellent aucun LLM.

## Suite logique

Une fois le track mono-agent LangChain maîtrisé, la formation monte vers les **systèmes multi-agents** : [`OrchestrationAgents (07)`](../OrchestrationAgents/README.md) (Google ADK, outils typés, boucle planner-coder-vérificateur, DS-STAR / MLE-STAR, simulateur de compétition Kaggle, mise en production). Les questions transverses de conception des systèmes d'agents (désignation, handoff, vérification) sont traitées dans [AgentSystems](../../cross-series/AgentSystems/README.md), la série transverse qui documente ces contrats.
