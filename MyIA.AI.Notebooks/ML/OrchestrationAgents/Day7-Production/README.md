# Journée 7 — Production : l’agent de data science et le pipeline complet

[← Journée 6 · MLE-STAR : chercher, ablater, raffiner](../Day6-MLE-Star/README.md) · [↑ Orchestration avec Google ADK](../README.md)

La [journée 6](../Day6-MLE-Star/README.md) cherchait des modèles et raffinait du code. Vous terminez ici par deux figures de mise en production : un **agent de data science** qui route une question vers SQL ou vers Python, et le **pipeline DS-STAR complet** qui réunit quatre agents ADK et deux composants déterministes.

Les deux carnets apprennent surtout à lire une limite rendue honnêtement. Sans identifiants GCP, le Lab 16 affiche `BQ_CREDENTIALS_MISSING`, un verdict `RECOVERABLE-USER-HAND` et un plan d’action en six étapes — aucune ligne de faux BigQuery. Au Lab 17, à `max_iterations=1`, le pipeline rend `[PLANNER] 0 etapes` puis `[VERIFIER] needs_refinement`, et le rapport généré ne contient aucun chiffre du dataset : le prompt du reporter ne reçoit pas les sorties de l’Executor. Le point faible est nommé, et son correctif fait l’objet de l’exercice.

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture).

- **Pour comprendre le routage**, lisez le [Lab 16](OA-16-Data-Science-Agent-Python.ipynb) : le mode `auto` laisse le modèle choisir entre SQL et Python, et chaque transfert est tracé.
- **Pour voir le pipeline complet**, lisez le [Lab 17](OA-17-Final-Project-Python.ipynb) et sa section « Un rapport sans ancrage » : le reporter rédige une structure plausible sans avoir reçu de valeur.
- **Pour vérifier une limite**, comparez la sortie du Lab 16 sur les credentials absents et celle du Lab 17 sur `0 etapes` : dans les deux cas le carnet dit ce qu’il ne peut pas prouver.

## Parcours principal — Router, puis intégrer

| # | Notebook ou série | Ce qu'on y apprend | Public | Pour approfondir |
|---|---|---|---|---|
| 16 | [Data Science Agent avec BigQuery (GCP)](OA-16-Data-Science-Agent-Python.ipynb) | Construire un orchestrateur ADK (`nl2sql_agent` + `nl2py_agent`), le laisser router en mode `auto`, et rendre honnêtement la frontière BigQuery quand les credentials manquent. | Après le Lab 15 | [Carnet du Data Science Agent](OA-16-Data-Science-Agent-Python.ipynb) |
| 17 | [Projet final — pipeline DS-STAR complet](OA-17-Final-Project-Python.ipynb) | Réunir FileAnalyzer, Planner, Coder, Executor, Verifier et Reporter, exécuter le pipeline sur un CSV de 200 ventes, et analyser ce qui manque au rapport. | Après les Labs 8 à 16 | [Carnet du projet final](OA-17-Final-Project-Python.ipynb) |

## Approfondissements — Licence et master

### Router une question : SQL ou Python

Le [Lab 16](OA-16-Data-Science-Agent-Python.ipynb) définit un `DataScienceAgent` ADK avec deux sous-agents : `nl2sql_agent` traduit une question en requête BigQuery, `nl2py_agent` la traduit en code pandas. En mode `sql`, la question « Quel est le revenu total par region? » rend `SUM(revenue) AS total_revenue` sur `sales`, avec `GROUP BY region` et `ORDER BY region` — un événement ADK, agent final `nl2sql_agent`. En mode `python`, « Calcule la moyenne des revenus par mois » rend un bloc pandas qui convertit `date` puis regroupe par période mensuelle — un événement, agent final `nl2py_agent`.

En mode **`auto`**, personne ne choisit à la place du modèle : la sortie affiche `Voie choisie par l'agent: python` et `Transferts ADK: [('data_science_agent', 'nl2py_agent')]`. Le runtime prévient que sans `context_cache_config` chaque transfert change l’instruction système et le jeu d’outils, donc le préfixe de requête, et que le prompt entier est renvoyé sans cache : le routage a un coût réel. La jambe BigQuery, elle, s’arrête net sans credentials — `BQ_CREDENTIALS_MISSING`, verdict `RECOVERABLE-USER-HAND`, six étapes pour créer le projet GCP, activer l’API, créer le service account, télécharger la clé JSON, définir les deux variables, relancer.

### Un rapport sans ancrage

Le [Lab 17](OA-17-Final-Project-Python.ipynb) assemble `DSStarPipeline` : **4 agents ADK** (planner, coder, verifier, reporter) et **2 composants déterministes** (`FileAnalyzer`, `Executor`). Le dataset de test est un `sales.csv` de 200 lignes écrit dans un répertoire temporaire. Avec `max_iterations=1`, la course s’arrête après un passage : le Planner extrait 0 étape — le parseur ne lit que les lignes **suivant** `STEPS:`, alors que la réponse du modèle a pu tout mettre sur une seule ligne —, l’Executor rend `OK`, le Verifier conclut `needs_refinement` et la boucle n’a pas eu le droit de retenter.

Le `ReportGenerator` produit alors un rapport Markdown structuré (titre, `## Contexte`, `## Méthodologie` numérotée) mais **aucune valeur réelle du dataset** n’y figure : le prompt du reporter ne transmet ni les sorties de l’Executor ni un seul chiffre. Le défaut observable est l’absence d’ancrage — et sur un autre tour, la même lacune peut inviter le modèle à inventer des chiffres. Le levier est nommé : injecter les résultats réels dans le prompt du rapport, objet de l’exercice `SafeReportGenerator`.

## Installation et prérequis

La série exige Python 3.13, déclaré dans [`../pyproject.toml`](../pyproject.toml) ; installez les [dépendances de la série](../requirements.txt). Créez un fichier `.env` dans le dossier `OrchestrationAgents` à partir du modèle `.env.example` qu’il contient, puis définissez `ACTIVE_PROVIDER` ainsi que la clé du provider choisi. Les sorties enregistrées de cette journée ont été produites avec le provider `openai` et le modèle `gpt-5.6-sol` ; vos propres réponses dépendront de votre configuration.

Le Lab 16 exécute de vrais tours ADK (les appels peuvent être facturés) ; BigQuery reste inactif sans identifiants GCP, et le carnet le dit. Le Lab 17 appelle le modèle pour le Planner, le Coder, le Verifier et le Reporter, et exécute le code généré localement. Le chemin `GOOGLE_APPLICATION_CREDENTIALS` est optionnel.

## Pour aller plus loin — Recherche

Le Lab 16 laisse deux exercices ouverts : un benchmark NL2SQL contre NL2Py sur les cinq niveaux de questions du carnet (SQL OK / Python OK, encore marqués `?`), et la validation puis correction automatique du SQL généré. Le Lab 17 propose un benchmark du pipeline sous trois configurations (« conservateur », « équilibré », « créatif ») et le `SafeReportGenerator` anti-hallucination.

La question à garder : un rapport bien structuré qui ne cite aucune valeur du dataset est-il un résultat, ou une mise en forme ? Comment le rendre vérifiable sans rendre au modèle ce qu’il n’a pas reçu ?

## Ressources — Tous niveaux

[Nam et al., *DS-STAR* (arXiv:2509.21825)](https://arxiv.org/abs/2509.21825) · [Yu et al., *Spider* (arXiv:1809.08887)](https://arxiv.org/abs/1809.08887) · [Ji et al., *Survey of Hallucination in Natural Language Generation* (arXiv:2202.03629)](https://arxiv.org/abs/2202.03629) · [Index de la série OrchestrationAgents](../README.md) · [Journée 4 · Foundations](../Day4-Foundations/README.md)
