# Journée 6 — MLE-STAR : chercher, ablater, raffiner

[← Journée 5 · DS-STAR : planifier, coder, vérifier](../Day5-DS-Star/README.md) · [↑ Orchestration avec Google ADK](../README.md) · [Journée 7 · Production →](../Day7-Production/README.md)

La [journée 5](../Day5-DS-Star/README.md) construisait un pipeline qui analyse un fichier. Vous passez ici à l’agent d’**ingénierie** ML **MLE-STAR** (Google Research, arXiv:2506.15692) : plutôt que de puiser dans la connaissance paramétrique du modèle, il recherche des publications, en extrait des modèles candidats, génère un squelette de code, puis raffine là où l’ablation désigne le plus fort levier.

Les trois carnets séparent ce qui est mesuré de ce qui est suggéré. Le retrieval de publications n’est pas un leaderboard : sur la requête *image classification imagenet*, dix résultats tombent et l’extracteur retient trois candidats (DeiT III, BEiT-3, LookupViT) — sans qu’aucune métrique comparée ait été lue. Le Lab 15, lui, exécute pour de bon : le code généré obtient **AUC-ROC 0,9624** sur un jeu simulé seedé, et l’ablation désigne `contract_type` comme feature dominante (retirer la colonne fait chuter le score à 0,7989, delta −0,1635).

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture).

- **Pour comprendre la recherche de modèles SOTA**, lisez le [Lab 13](OA-13-Web-Search-SOTA-Python.ipynb) et sa section « Un retrieval n’est pas un leaderboard ».
- **Pour comprendre le raffinement**, suivez le [Lab 14](OA-14-Ablation-Refinement-Python.ipynb) : l’importance des blocs est estimée par le LLM, pas mesurée par ablation.
- **Pour voir la boucle complète sur un score réel**, lisez le [Lab 15](OA-15-Kaggle-Challenge-Python.ipynb) : le code généré est exécuté, son score capturé, et l’ablation recalculée.

## Parcours principal — De la recherche SOTA au challenge Kaggle

| # | Notebook ou série | Ce qu'on y apprend | Public | Pour approfondir |
|---|---|---|---|---|
| 13 | [Recherche web des modèles SOTA](OA-13-Web-Search-SOTA-Python.ipynb) | Interroger la vraie API arXiv et la recherche Hugging Face Papers, extraire des modèles candidats par LLM et générer un squelette de code Python non validé. | Après le Lab 12 | [Carnet de la recherche web](OA-13-Web-Search-SOTA-Python.ipynb) |
| 14 | [Ablation et raffinement ciblé](OA-14-Ablation-Refinement-Python.ipynb) | Découper un pipeline en blocs logiques (`CodeBlockAnalyzer`), estimer leur importance (`AblationStudy`), puis raffiner le bloc prioritaire (`TargetedRefiner`). | Après le Lab 13 | [Carnet de l’ablation](OA-14-Ablation-Refinement-Python.ipynb) |
| 15 | [Challenge Kaggle avec MLE-STAR](OA-15-Kaggle-Challenge-Python.ipynb) | Faire tourner `MLEStarAgent` (Understand → SearchSOTA → TemplateCode → EvalScore) sur une compétition simulée, mesurer l’AUC-ROC et ablater les features une à une. | Après le Lab 14 | [Carnet du challenge](OA-15-Kaggle-Challenge-Python.ipynb) |

## Approfondissements — Licence et master

### Un retrieval n’est pas un leaderboard

Dans le [Lab 13](OA-13-Web-Search-SOTA-Python.ipynb), `WebSearcher` appelle deux API réelles : le flux Atom d’arXiv et la recherche Hugging Face Papers. La sortie commitée compte dix résultats, cinq de chaque source : les cinq titres arXiv sont adjacents à la tâche (décolorisation d’images, radiographies d’épaule, revue de textures), les cinq titres Hugging Face Papers sont des travaux de vision par Transformer. `ModelExtractor` retient trois candidats — **DeiT III**, **BEiT-3**, **LookupViT** — tous issus des seconds, aucun des premiers.

Ce choix n’est pas un classement : aucun leaderboard n’a été interrogé, et le nom `search_papers_with_code` survit seulement pour la compatibilité. Le squelette que `SOTACodeGenerator` produit n’est pas exécuté dans ce lab : le carnet le dit lui-même. Le mélange est instructif — le nom du modèle vient du retrieval, la structure du script (docstring, `argparse`, valeurs par défaut) vient du prompt et de la connaissance paramétrique du modèle. Une panne des API donne une liste vide et un message explicite, jamais des résultats fabriqués.

### Une importance estimée n’est pas une ablation mesurée

Le [Lab 14](OA-14-Ablation-Refinement-Python.ipynb) découpe un pipeline en blocs logiques (`CodeBlockAnalyzer` en trouve 5) puis `AblationStudy` note chacun de 0.0 à 1.0 — **via le LLM**. La hiérarchie rendue pour un pipeline RandomForest : « Entraînement et évaluation » 1.00, « Séparation des variables explicatives et de la cible » 0.95, « Chargement et feature engineering » 0.90, « Définition du modèle » 0.85, « Importation des dépendances » 0.40. Le bloc de tête est le même sous deux libellés voisins (« Modèle et entraînement » 1.00 dans le second exemple) : c’est lui que `TargetedRefiner` cible.

Le code raffiné introduit `ExtraTreesClassifier` (`random_state=42`), une validation stratifiée `StratifiedKFold(n_splits=5, shuffle=True, random_state=42)` et une `GridSearchCV` sur `n_estimators`, `max_depth`, `min_samples_leaf` et `max_features`. La limite est écrite dans le carnet : l’importance est estimée, pas testée par retrait de bloc ; une vraie ablation exige d’exécuter le code.

### Un score exécuté, pas supposé

Le [Lab 15](OA-15-Kaggle-Challenge-Python.ipynb) tourne par défaut en mode déterministe (aucun appel externe) sur une compétition simulée « Tabular Playground Series » : **300 observations × 8 features**, cible déséquilibrée 213/87, tirage seedé (`default_rng(42)`). `MLEStarAgent` enchaîne `[UNDERSTAND]`, `[SEARCH]`, puis `[EVAL]` — et `evaluate_code` exécute réellement le code généré dans un namespace isolé pour capturer le score : **AUC-ROC 0,9624** sur le test, avec un XGBoost à 200 arbres et arrêt précoce. Le correctif #13037 a remplacé une cible tirée au hasard (tout AUC ≈ 0,5) par une règle de churn interprétable : au moins 2 des 3 conditions — contrat mois-à-mois, charges élevées, ancienneté courte — plus 5 % de bruit.

L’ablation mesurée sur ce jeu donne la table suivante : `contract_type` 0,7989 (−0,1635), `monthly_charges` 0,9083 (−0,0540), `tenure` 0,9248 (−0,0376), `total_charges` 0,9542 (−0,0082), `age` 0,9596 (−0,0027), `internet_service` 0,9617 (−0,0007). La seconde compétition, à cible aléatoire, rend honnêtement **AUC-ROC 0,5589** — proche du hasard, et affiché tel quel.

## Installation et prérequis

La série exige Python 3.13, déclaré dans [`../pyproject.toml`](../pyproject.toml) ; installez les [dépendances de la série](../requirements.txt). Créez un fichier `.env` dans le dossier `OrchestrationAgents` à partir du modèle `.env.example` qu’il contient, puis définissez `ACTIVE_PROVIDER` ainsi que la clé du provider choisi. Les sorties enregistrées de cette journée ont été produites avec le provider `openai` et le modèle `gpt-5.6-sol` ; vos propres réponses dépendront de votre configuration.

Le Lab 13 appelle des services externes (arXiv, Hugging Face Papers) à chaque exécution : la liste des résultats varie d’un run à l’autre. Le Lab 15 exécute du code généré (XGBoost, scikit-learn) dans un namespace isolé et n’a pas besoin de clé externe en mode déterministe.

## Pour aller plus loin — Recherche

Les exercices du Lab 13 portent sur une comparaison multi-source pour validation croisée et sur l’évaluation statique de la qualité du code ML généré. Le Lab 14 propose une ablation guidée sur le feature engineering et une comparaison de stratégies d’ensemble par ablation. Le Lab 15 demande l’exploration du dataset simulé, l’évaluation et la comparaison de modèles.

La question à garder : un squelette de code plausible et un score obtenu sur un autre jeu que le vôtre disent deux choses différentes. Laquelle des deux pouvez-vous vérifier vous-même ?

## Ressources — Tous niveaux

[Chan, Chowdhury, Jaffe et al., *MLE-bench* (arXiv:2410.07095)](https://arxiv.org/abs/2410.07095) · [Lewis et al., *Retrieval-Augmented Generation for Knowledge-Intensive NLP Tasks* (arXiv:2005.11401)](https://arxiv.org/abs/2005.11401) · [Meyes et al., *Ablation Studies in Artificial Neural Networks* (arXiv:1901.08644)](https://arxiv.org/abs/1901.08644) · [MLE-STAR, arXiv:2506.15692](https://arxiv.org/abs/2506.15692) · [Journée 7 · Production](../Day7-Production/README.md)
