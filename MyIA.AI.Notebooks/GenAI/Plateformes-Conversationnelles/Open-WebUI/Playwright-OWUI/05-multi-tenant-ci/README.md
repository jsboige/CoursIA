# Playwright 05 — Que partagent réellement deux instances ?

[← 04 — Documents et outils](../04-rag-tools-avances/README.md) · [↑ Playwright et Open WebUI](../README.md) · [06 — Mémoire et dossiers →](../06-nouveautes-v0.10/README.md)

Une classe dispose des modèles A et B. Une autre voit B et C. Les deux listes ont la même longueur, elles contiennent chacune un modèle en commun et pourtant un élève de la première classe ne peut pas reproduire tous les exercices de la seconde.

Ce dernier module du [parcours principal](../00-Parcours-QA-OWUI.ipynb) apprend à rendre cette différence mesurable. Vous passez de l'écran à l'API pour comparer les ressources de deux espaces de travail, appelés ici *tenants*. La première décision consiste à dire quelles ressources devraient être communes et lesquelles devraient rester propres à chaque espace.

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture). Résolvez d'abord le cas A, B, C sur papier. Pour comprendre un rapport, suivez [les conditions de réussite](#une-liste-non-vide). Pour préparer une campagne régulière, décidez quelles absences de résultat doivent être signalées.

## Parcours principal — Licence

| # | Notebook | Ce qu'on y apprend | Public | Pour approfondir |
|---|---|---|---|---|
| 05 | [Comparer des instances par API et préparer l'intégration continue](05-Multi-Tenant-CI-QA-OWUI.ipynb) | Choisir entre l'API et le navigateur, comparer des ensembles et préciser la portée d'un bilan de tests. | Après les premiers scénarios Playwright | [Lire une assertion](#une-liste-non-vide) |

Le navigateur répond à la question « le bloc de code est-il lisible dans le chat ? ». L'API convient mieux pour obtenir les identifiants des modèles disponibles. Playwright fournit les deux moyens d'observation dans le même projet.

## Approfondissements — Licence avancée

### Une liste non vide

La première partie du [fichier TypeScript](05-api-multi-tenant.spec.ts) ouvre une session par API pour le groupe de tests. Le contrôle initial examine la forme du jeton reçu. Le suivant demande au moins un modèle et vérifie les identifiants. Les inventaires de bases de connaissances et de fonctions peuvent être marqués `skipped` si leur lecture échoue.

La deuxième partie compare deux instances. Les assertions sur les listes vérifient que chacune contient des éléments. Les deux classes de l'ouverture satisferaient cette condition. Pour répondre à la question de l'élève, cherchez plutôt les éléments de la première liste absents de la seconde.

```python
classe_1 = {"A", "B"}
classe_2 = {"B", "C"}
print(sorted(classe_1 - classe_2))
print(sorted(classe_2 - classe_1))
```

Le premier calcul donne `['A']` et le second `['C']`. Reprenez cet exemple dans l'exercice Python sur les modèles. Pour les données privées, la question est différente. Dans le dernier scénario, le résultat du contrôle d'accès entre instances est consigné dans le journal. Ce résultat ne commande pas le verdict du test. Un rapport vert ne suffit donc pas à établir l'isolation.

## Installation et intégration continue — tous niveaux

Prévoyez trois à quatre heures. La sortie du carnet recense les huit scénarios et la préparation commune. Le bilan à quatre réussites et quatre sauts est une simulation sur une seule instance. Il laisse ouverte toute la comparaison entre instances.

Depuis le dossier de la série, une première étape d'intégration continue peut vérifier les types et la découverte des scénarios sans compte de cours.

```bash
npm ci
npm run typecheck
npx playwright test 05-multi-tenant-ci --list
```

Pour une campagne réelle, le [projet](../playwright.config.ts) conserve une préparation de session par navigateur, même pour ce module centré sur les requêtes. Après [installation de Chromium](../01-decouverte/README.md), configurez l'instance principale et le compte de test. La comparaison exige aussi les trois [paramètres du second espace](../.env.example). Réservez `npm run test:module5` à ces environnements de cours. En intégration continue, injectez les paramètres depuis le gestionnaire de secrets et limitez l'accès au rapport et aux traces.

## Pour aller plus loin — Recherche

Préparez deux jeux de listes fictives. Dans le premier, une ressource commune manque par erreur. Dans le second, les différences de catalogue sont voulues. Quelle information sur les règles de partage faut-il joindre au rapport pour que le même écart conduise à deux décisions différentes ?

## Ressources — tous niveaux

[Accès aux données](../helpers/api.ts) · [Commandes de la série](../package.json) · [Diagnostic d'une exécution](../TRIAGE-INFRA-VS-TEST.md) · [Notes de version 0.11](../WHATS-NEW-v0.11.md)
