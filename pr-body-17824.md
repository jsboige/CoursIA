Grain: MED/notebook-python — lane myia-po-2025:CoursIA — prev: MED/notebook-python #24653

## Résumé

- Corrige l'interprétation d'une implication stricte : elle ne rend pas certaine la conclusion lorsque son antécédent reste incertain. Le graphique compare désormais les modèles pondérés à la marginale calculée avec la règle stricte.
- Corrige les exercices et les explications sur les pingouins et les reasoners sans imposer de résultat non démontré.
- La portée est limitée au carnet Python ; le jumeau C# est traité séparément.

See #17824

## Vérification

- Papermill synchrone : 9 cellules exécutées sur 9, aucune erreur, 11,97 s le 11 novembre 2026 ; sorties réelles incluses.
- `validate_pr_notebooks.py` : 1/1 carnet, 9 cellules validées. Les contrôles de perte de sortie, perte de source et erreurs dans les sorties trouvent 0 régression sur 1 carnet.
- Figure vérifiée visuellement : référence stricte 0,8573 et courbe pondérée à 5 de 0,8535.
- Validation générale : zéro erreur ; deux avertissements sur l'équilibrage LaTeX dans les cellules 3 et 6, sans modification de ces cellules.
- Le mode Papermill asynchrone a expiré séparément ; sa réparation reste ouverte et n'est pas revendiquée par cette PR.

🤖 Generated with [Claude Code](https://claude.com/claude-code)
