# Journée 5 — DS-STAR : planifier, coder, vérifier

[← Journée 4 · Le framework ADK et le premier agent](../Day4-Foundations/README.md) · [↑ Orchestration avec Google ADK](../README.md) · [Journée 6 · MLE-STAR →](../Day6-MLE-Star/README.md)

La [journée 4](../Day4-Foundations/README.md) construisait un agent à outils typés. Vous assemblez ici le pipeline **DS-STAR** : un `FileAnalyzer` déterministe profile le fichier CSV, un Planner ADK consulte ce profil par outil, un Coder ADK écrit le code pandas, un Executor local l’exécute, un Verifier ADK rend son verdict — et un calcul pandas indépendant recoupe le résultat.

La question de fond est celle de la preuve. Au Lab 12, le Verifier répond `SUCCESS` et le recalcul donne le même chiffre : **Gadget X**, 59 242,44 de revenu. Les totaux mensuels suivent, 33 626,92 en janvier 2024 jusqu’à 30 531,25 en mai. Quand les deux sources concordent, le résultat tient ; quand elles divergent, c’est le calcul qui fait foi, pas la phrase du modèle.

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture).

- **Pour comprendre le pipeline**, lisez le [profil de fichier](OA-10-File-Analyzer-Python.ipynb), puis la [boucle Planner-Coder-Verifier](OA-11-Planner-Coder-Loop-Python.ipynb), puis le [workshop complet](OA-12-DS-Star-Workshop-Python.ipynb).
- **Pour vérifier un résultat**, lisez la section « Le verdict n’est pas la preuve » : les montants sont recalculés hors pipeline et comparés à la sortie de l’Executor.
- **Pour les contrats d’orchestration**, les quatre carnets 12b à 12e traitent chacun un contrat précis (ordre posé, transfert, consommation, persistance) ; leurs noms complets sont dans les « Approfondissements ».

## Parcours principal — Du profil au pipeline vérifié

| # | Notebook ou série | Ce qu'on y apprend | Public | Pour approfondir |
|---|---|---|---|---|
| 10 | [Analyse de fichier (FileAnalyzer)](OA-10-File-Analyzer-Python.ipynb) | Produire une `FileMetadata` structurée depuis un CSV : schéma typé, statistiques par colonne, taux de manquants ; prouver l’appel d’outil par les compteurs d’événements ADK. | Après le Lab 9 | [Carnet du File Analyzer](OA-10-File-Analyzer-Python.ipynb) |
| 11 | [Boucle Planner-Coder-Verifier](OA-11-Planner-Coder-Loop-Python.ipynb) | Décomposer une question en 3 à 5 étapes, générer le code, l’exécuter en espace isolé, et laisser le Verifier rendre `SUCCESS`, `NEEDS_REFINEMENT` ou `FAILED`. | Après le Lab 10 | [Carnet de la boucle](OA-11-Planner-Coder-Loop-Python.ipynb) |
| 12 | [Workshop DS-STAR complet](OA-12-DS-Star-Workshop-Python.ipynb) | Assembler le pipeline de bout en bout sur un CSV de 150 ventes, avec un oracle pandas indépendant qui recoupe chaque verdict. | Après les Labs 10 et 11 | [Carnet du workshop](OA-12-DS-Star-Workshop-Python.ipynb) |

## Approfondissements — Licence et master

### Un profil qui se calcule, pas qui se devine

Le [Lab 10](OA-10-File-Analyzer-Python.ipynb) ne demande pas au modèle de décrire un fichier : `FileAnalyzer` produit une `FileMetadata` à huit champs (`filename`, `format`, `size_bytes`, `num_rows`, `num_columns`, `columns`, `statistics`, `sample_data`) et c’est cette structure, jamais le fichier brut, qui alimente la suite. Sur `products.csv` (graine 42, 100 lignes, 5 colonnes), le profil se lit colonne par colonne : `price` de 13,6 à 484,9 pour une moyenne de 230,7, `qty` de 1,0 à 49,0 pour une moyenne de 24,4.

Le taux de manquants est calculé lui aussi : 0,0 % sur `id`, `product`, `category` et `qty`, mais **6,0 % sur `price`**. La preuve qu’un vrai agent ADK est passé par là tient dans des compteurs — 5 événements, deux appels d’outil nommés `dataset_profile`, deux réponses d’outil du même nom, un aller-retour `True`. Le modèle interprète le profil, il ne le recalcule pas.

### Le verdict n’est pas la preuve

Le [Lab 12](OA-12-DS-Star-Workshop-Python.ipynb) illustre la leçon. Sur la première question, le Planner ADK consulte le schéma (`get_file_schema`), le Coder produit un `groupby`, l’Executor rend `Gadget X: 59242.44` et le Verifier conclut `SUCCESS`. Le même chiffre est recalculé par pandas dans la cellule, à 0,02 près : la sortie du modèle et la référence déterministe coïncident. La seconde analyse suit l’axe temporel avec cinq totaux recalculés hors LLM : 33 626,92 (2024-01), 30 399,24 (2024-02), 38 575,22 (2024-03), 32 180,79 (2024-04), 30 531,25 (2024-05). Le mois le plus rentable est mars, et cela ne se déduit pas d’une tendance.

Dans la [boucle du Lab 11](OA-11-Planner-Coder-Loop-Python.ipynb), le même soupçon s’exerce autrement : trois questions guidées sur un jeu de 10 patients finissent deux fois à `success: False` après deux itérations — le code s’exécute sans lever, c’est le résultat qui ne convainc pas le Verifier. Seul le Planner déclare et appelle l’outil `get_dataset_schema` ; le Coder et le Verifier n’en déclarent aucun.

### Quatre contrats d’orchestration au-dessus d’ADK

La série épingle `google-adk==2.17.1` et chaque carnet 12b à 12e mesure un contrat du registre EPITA (#14058) sans restaurer l’ancien moteur SK :

- **[OA-12b-Sequential-Orchestration-Python.ipynb](OA-12b-Sequential-Orchestration-Python.ipynb) — contrat C4, la désignation séquentielle.** L’ordre est une donnée posée avant le premier appel LLM : le plan affiché est `('planner', 'coder', 'executor', 'verifier')`, les mains exécutées sont exactement les mêmes. Réduire le plan à `('planner', 'verifier')` ne coûte qu’une donnée — et les appels d’outils tombent à « aucun », faute de Coder dans la chaîne. La mémoire est commune à l’intérieur d’une chaîne (7 auteurs) et cloisonnée entre chaînes.
- **[OA-12c-Agent-Handoff-Python.ipynb](OA-12c-Agent-Handoff-Python.ipynb) — contrat C5, le transfert natif.** Ici c’est le modèle qui décide de passer la main pendant un tour : `transfer_to_agent` est injecté par ADK dès que la hiérarchie existe (`coder` possède le sous-agent `verificateur`). La trace montre les passages de main, l’agent final, et quinze transferts au premier tour ; les tours suivants n’en enregistrent plus aucun.
- **[OA-12d-Token-Usage-Python.ipynb](OA-12d-Token-Usage-Python.ipynb) — contrat C6, la consommation observable.** Un tour laisse trois snapshots d’appels LLM (176, 286 et 358 jetons pour un cumul de 820). Le prompt croît de tour en tour (359, 605, 841 ; cumul de conversation 416, 1085, 1989) : la mémoire se paie. `RunConfig` n’offre aucun champ de budget, alors le plafond est posé au-dessus : à 448 jetons, le tour 2 s’arrête sur un verdict typé `BUDGET_EXCEEDED`, cumul 710.
- **[OA-12e-Session-Persistence-Python.ipynb](OA-12e-Session-Persistence-Python.ipynb) — contrat C1b, la persistance d’état.** Deux tours isolés ne partagent rien : au tour 2, l’agent répond qu’il n’a pas accès au dataset. Avec `ConversationRunner`, un seul service de session et un seul identifiant : le tour 2 rappelle `patients-2026`, 240 lignes et 12 colonnes, le tour 3 recalcule le total à partir de cet historique. La session retient 14 événements et le marqueur `secret-alpha` posé dans la conversation A ne fuit pas dans B.

## Installation et prérequis

La série exige Python 3.13, déclaré dans [`../pyproject.toml`](../pyproject.toml) ; installez les [dépendances de la série](../requirements.txt). Créez un fichier `.env` dans le dossier `OrchestrationAgents` à partir du modèle `.env.example` qu’il contient, puis définissez `ACTIVE_PROVIDER` ainsi que la clé du provider choisi. Les sorties enregistrées de cette journée ont été produites avec le provider `openai` et le modèle `gpt-5.6-sol` ; vos propres réponses dépendront de votre configuration.

Plusieurs laboratoires (11, 12 et les contrats 12b à 12e) exécutent de vrais tours LLM : le résultat est stochastique d’une exécution à l’autre, seul l’oracle déterministe reste fixe. Ces appels transmettent vos textes à un service distant et peuvent être facturés.

## Pour aller plus loin — Recherche

Les exercices du Lab 10 portent sur un résumé LLM guidé par une question métier et sur l’extension multi-format du `FileAnalyzer` — JSON, Markdown et texte sont déclarés dans `SUPPORTED` mais non implémentés par `analyze()`. Le Lab 11 demande d’améliorer le prompt et le parseur du Planner, puis d’écrire un analyseur d’erreurs pour l’Executor. Le Lab 12 propose un `BusinessVerifier` à critères métier et la génération automatique d’un rapport Markdown.

La question à garder : si le Verifier et le calcul pouvaient tomber d’accord parce qu’ils partagent la même source, le test ne prouverait rien. Pourquoi le montant attendu est-il recalculé hors du pipeline ?

## Ressources — Tous niveaux

[Nam et al., *DS-STAR* (arXiv:2509.21825)](https://arxiv.org/abs/2509.21825) · [Xi et al., *The Rise and Potential of Large Language Model Based Agents* (arXiv:2309.07864)](https://arxiv.org/abs/2309.07864) · [Yao et al., *ReAct* (arXiv:2210.03629)](https://arxiv.org/abs/2210.03629) · [Shinn et al., *Reflexion* (arXiv:2303.11366)](https://arxiv.org/abs/2303.11366) · [Journée 6 · MLE-STAR](../Day6-MLE-Star/README.md)
