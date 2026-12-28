Grain: DEEP/research-code — lane myia-po-2026:CoursIA-2 — prev: MED/notebook-python #33075

Succède à #33089 (compte masqué).

## Résumé
Ajoute un carnet pédagogique français sur MORPH, compilateur de fragments de preuve Python vers Lean et décompilateur Lean vers discours structuré. Le carnet exécute la reproduction sur le commit MORPH épinglé, vérifie les sorties avec Lean, puis recalcule et contextualise les mesures brutes. Le lanceur place le clone et les artefacts sous `.tmp/`, hors du dépôt suivi, et refuse les états qui ne correspondent pas au pin attendu.

See #31491. Part of #20403.

## Contenu livré
- Préparation, vérification et exécution MORPH par `scripts/notebook_tools/morph_reproduction.py`; tests unitaires couvrant les refus fail-closed et le stockage des artefacts.
- Compilation, décompilation `--level audit`, roundtrip, lecture d’un résultat négatif et analyse du transfert de coût `mathCost` / `adminCost`.
- Recalcul depuis les données brutes des médianes, ratios, intervalles de Wilson et tests appariés. Les résultats restent qualifiés comme pilote de développement, issus d’une suite non indépendante et de très petits effectifs MORPH par bras; ils ne démontrent pas une amélioration générale.
- Discussion du lien avec le « troisième problème de traduction » cité dans le carnet 16 et des limites de cette démonstration.

## Validation
- Exécution Papermill du notebook : 13/13 cellules de code réussies, 0 échec; les sorties correspondantes sont commitées.
- Tests du lanceur : 14 passed.
- Hooks de pré-commit applicables : passés (dont gitleaks, encodage, rendu Markdown, sorties/exécution et parsing des cellules).
- `check_pr_exercises.py` : 1 notebook, 0 sous-seuil, 0 erreur de parsing, 0 perte d’exemples crédités.
- `check_notebook_nav_chain.py` : 0 finding; `check_outputs_text_fragmentation.py` : 0 finding; fuite de chemins Papermill après normalisation : 0 finding.
- Clone MORPH à `b9a4f44055598431c87953fa69edf35ad45aa1d2`, hors dépôt; aucun code tiers vendored.
- SOTA-OK pour la reproduction et l’instanciation pédagogique présentées, pas pour valider les performances revendiquées par le projet.

## Limites
Le benchmark source est un pilote informé par le développement, non indépendant, avec une seule graine et seulement un cas supporté par bras MORPH dans les comparaisons concernées. Les résultats sont présentés comme signal exploratoire à confirmer, non comme preuve généralisable. L’environnement d’origine des mesures diffère de celui de la reproduction locale.

## Périmètre
Le grain B de #31491 est livré; le grain A est déjà traité séparément par #32057. Cette PR ne ferme pas #31491.

🤖 Generated with [Claude Code](https://claude.com/claude-code)
