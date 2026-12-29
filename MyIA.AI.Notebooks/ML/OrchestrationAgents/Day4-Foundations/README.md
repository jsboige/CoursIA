# Journée 4 — Le framework ADK et le premier agent à outils

[← Journée 3 · Des transactions au premier agent](../../AgentsDonnees/Day3-Data-Agents/README.md) · [↑ Orchestration avec Google ADK](../README.md) · [Journée 5 · DS-STAR →](../Day5-DS-Star/README.md)

À la [journée 3](../../AgentsDonnees/Day3-Data-Agents/README.md), le graphe ReAct de LangGraph décidait d’appeler une fonction de calcul. Vous changez ici de framework — Google ADK — et passez d’un agent qui appelle une fonction à un agent qui choisit parmi des outils pandas typés.

La différence se lit dans la sortie. Interrogé sur les composants principaux d’un agent ADK, le modèle du Lab 8 cite le modèle, les instructions et les outils, et omet les sessions et la mémoire que la documentation du framework énumère. **Une réponse plausible n’est pas une source** : sur un framework récent, elle se confronte au texte qui fait foi. Au Lab 9, le même réflexe sert autrement : les chiffres rendus par l’agent — le revenu par région, le classement des produits — sortent d’un calcul pandas déterministe que vous pouvez refaire pour vérifier.

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture).

- **Pour comprendre l’architecture**, lisez la comparaison entre ADK et LangChain dans l’[introduction](OA-08-ADK-Introduction-Python.ipynb), puis la section « Une réponse n’est pas une source » ci-dessous.
- **Pour écrire un agent**, suivez le [premier agent ADK](OA-09-First-ADK-Agent-Python.ipynb) et repérez comment un outil documenté se présente au modèle.
- **Pour vérifier un résultat**, lisez la section « Un calcul qui se vérifie » : les quatre totaux par région et le classement des produits se recalculent avec pandas.

## Parcours principal — De la découverte à l’expérimentation

| # | Notebook ou série | Ce qu'on y apprend | Public | Pour approfondir |
|---|---|---|---|---|
| 08 | [Introduction au framework ADK](OA-08-ADK-Introduction-Python.ipynb) | Configurer un environnement multi-provider (`ACTIVE_PROVIDER` dans `.env`), obtenir un client LLM unifié et comparer des réponses sur un même prompt ; distinguer un LLM d’un agent. | Connaissance de base des LLMs | [Carnet d’introduction](OA-08-ADK-Introduction-Python.ipynb) |
| 09 | [Premier agent ADK pour la data science](OA-09-First-ADK-Agent-Python.ipynb) | Déclarer des outils pandas typés (`revenu_par_region`, `top_produits`, `get_dataset_info`), construire l’agent et vérifier que l’outil a réellement été appelé. | Après le Lab 8 | [Carnet du premier agent](OA-09-First-ADK-Agent-Python.ipynb) |

## Approfondissements — Licence et master

### Une réponse n’est pas une source

Au Lab 8, la question porte sur les composants principaux d’un agent ADK. La réponse énumère « Le modèle », « Les instructions » et « Les outils (Tools) ». Or la section 1 du carnet documente quatre familles — Agents, Tools, Sessions, Memory — et la réponse ne mentionne ni les sessions ni la mémoire. Une cellule voisine, interrogée sur l’architecture d’ADK, nomme des sous-agents, des outils externes, un *runner* qui orchestre l’exécution, puis « les sessions, événements et mécanismes de mémoire ». Rien dans cette sortie ne permet pourtant de dire si le modèle décrit ADK de première main ou le reconstruit à partir d’autres frameworks d’agents.

Le réflexe à garder : une réponse plausible et partielle ne se valide pas elle-même. Sur un framework récent, la sortie se confronte à la documentation du framework — ici la section 1 du carnet et la référence officielle [Google ADK](https://google.github.io/adk-docs).

### Un calcul qui se vérifie

Le Lab 9 ne donne pas le tableau de données au modèle. Le contexte passé à l’agent porte l’instruction et les descriptions des outils ; les outils pandas travaillent sur le DataFrame puis transmettent leur retour structuré. La cellule d’appel affiche trois informations : la réponse rédigée par le modèle, `Outils invoqués: True` et `Événements: 3`.

Le jeu de test est le fichier [sales_data.csv](sales_data.csv) versionné dans ce dossier : 100 ventes, 6 colonnes, où `revenue` vaut `quantity × price` (32 × 11,49 = 367,68 sur la première ligne). Le revenu par région sort dans cet ordre : Est 44 451,45 ; Sud 40 079,60 ; Nord 33 944,31 ; Ouest 32 673,99. Le classement des produits commence par Gadget Y (45 784,80), Widget B (44 180,95) et Gadget X (33 934,75).

Ces valeurs se recalculent directement avec pandas (`df.groupby('region')['revenue'].sum()`, puis `df.groupby('product')['revenue'].sum().nlargest(3)`) et se comparent à la réponse. Le LLM choisit l’outil et rédige ; le calcul métier reste dans une fonction typée et testable.

### Une session ne suffit pas à prouver le souvenir

Au Lab 8, deux tours partagent un identifiant de session. Au second, la réponse reprend la question courante — « Tu as dit : … » — sans rappeler le contenu du premier tour. Le partage d’un `session_id` ne suffit donc pas, à lui seul, à démontrer que l’agent exploite l’historique : il faut examiner les réponses et le fonctionnement du service de session.

Au Lab 9, la même trace sépare ce qui a été calculé de ce qui a été raconté : un tour sans outil affiche `Outils invoqués: False` et `Événements: 1` ; le tour suivant, où la région Est est demandée, repasse à `Outils invoqués: True` et `Événements: 3`.

## Installation et prérequis

La série exige Python 3.13, déclaré dans [`../pyproject.toml`](../pyproject.toml) ; installez les [dépendances de la série](../requirements.txt). Créez un fichier `.env` dans le dossier `OrchestrationAgents` à partir du modèle `.env.example` qu’il contient, puis définissez `ACTIVE_PROVIDER` ainsi que la clé du provider choisi. Les sorties enregistrées de cette journée ont été produites avec le provider `openai` et le modèle `gpt-5.6-sol` ; vos propres réponses dépendront de votre configuration.

Les appels au modèle passent par une API : ils peuvent être facturés et transmettent vos textes à un service distant. Le Lab 9 lit `sales_data.csv` dans son propre dossier ; ouvrez chaque carnet depuis ce dossier.

## Pour aller plus loin — Recherche

Les exercices du Lab 8 proposent de comparer plusieurs providers sur un même prompt, d’écrire une conversation à plusieurs tours et d’explorer la température et la longueur maximale de réponse. Au Lab 9, l’exercice porte sur un outil `detect_outliers` à ajouter à l’agent, puis sur la robustesse de l’agent face à une requête mal formulée.

Pour prolonger la question de la source : demandez au modèle une affirmation précise sur un framework que vous connaissez, puis cherchez la phrase équivalente dans la documentation. À quelle condition une réponse devient-elle une preuve ?

## Ressources — Tous niveaux

[Documentation Google ADK](https://google.github.io/adk-docs) · [Xi et al., *The Rise and Potential of Large Language Model Based Agents*](https://arxiv.org/abs/2309.07864) · [Wang et al., *Executable Code Actions Elicit Better LLM Agents* (CodeAct)](https://arxiv.org/abs/2402.01030) · [Journée 5 · DS-STAR](../Day5-DS-Star/README.md)
