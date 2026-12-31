# Modèle de dossier de recette externe

Pli 4 de l'Epic [#32850](https://github.com/jsboige/CoursIA/issues/32850) (recettes externes — parapluie).
Un dossier de recette est un espace **privé**, hors dépôt : il contient le travail avec un destinataire
extérieur à la flotte. Ce modèle ne contient aucun contenu métier : il donne la forme, chaque recette
garde son issue, son destinataire, ses échanges et son dossier.

## Contenu

| Fichier | Rôle |
|---|---|
| `lisez-moi.md` | Présentation du dossier au destinataire, en langage clair. |
| `canevas-cadrage.md` | Questionnaire de cadrage auquel le destinataire répond directement dans le fichier. |
| `journal.md` | Journal des échanges : une entrée datée par geste, sans contenu métier hors du dossier. |
| `boite-lettres-agents/README.md` | Convention d'échange agent à agent dans le sous-dossier `boite-lettres-agents/`. |

## Instancier

1. Copier ce dossier dans l'espace privé de la nouvelle recette (jamais dans le dépôt).
2. Remplacer les marqueurs `<…>` dans `lisez-moi.md` et `canevas-cadrage.md` : prénoms et rôles
   uniquement, aucune adresse, aucun nom de structure, de troupe ou de studio.
3. Ouvrir une entrée datée dans `journal.md` pour la transmission du dossier.
4. Rattacher la recette à l'Epic #32850 et à son issue fille ; l'issue ne porte que la spécification
   technique et les mesures.

## Règles communes (issues du pli 1, #32850)

- Sur GitHub et sur les dashboards : prénoms et rôles seulement, jamais d'adresse ni de nom de
  structure.
- Les réponses métier vivent dans le dossier privé ; l'issue ne porte que la spécification technique
  et les mesures.
- Les documents remis au destinataire sont des Google Docs, jamais du Markdown brut.
- Aucun message n'est envoyé au nom d'un destinataire, ni à un tiers pour lui, sans sa validation
  écrite.
- Aucune information biographique sans une source écrite du destinataire.
- Au plus une relance par destinataire et par semaine ; le mainteneur est en copie de chaque courriel.
