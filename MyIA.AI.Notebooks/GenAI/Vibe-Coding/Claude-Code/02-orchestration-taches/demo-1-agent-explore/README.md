# Explore — Dessiner une architecture que l’on peut vérifier

[← Orchestration des tâches](../README.md) · [Projet de départ](../../01-decouverte/demo-2-references-contexte/ressources/projet-exemple/README.md) · [Construire un plan →](../demo-2-agent-plan/README.md)

Sur le schéma que l’on vous remet, une flèche relie le programme principal à un modèle d’utilisateur. Vous ouvrez le projet. Quel fichier justifie cette flèche ? Et si vous trouvez l’import, mais aucune définition de la classe, que dessinez-vous ?

C’est une bonne première mission pour **Explore**, un sous-agent de Claude Code spécialisé dans la recherche au sein d’un projet. Laissez-lui le soin de repérer les relations entre les fichiers. Gardez à côté de la carte un relevé des endroits où vous pouvez contrôler chaque relation. En une quarantaine de minutes, vous aurez de quoi expliquer à une autre personne où commencer sa lecture et où s’arrête votre connaissance du programme.

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture).

- **Vous découvrez le projet.** Ouvrez les fichiers du [parcours](#parcours-principal--découverte) dans l’ordre et esquissez votre propre carte.
- **Vous connaissez déjà le code.** Passez au [contrôle des dépendances](#approfondissements--une-source-pour-chaque-flèche). Cherchez une relation oubliée ou ajoutée à tort.
- **Vous préparez un atelier.** Vérifiez [le dossier de départ](#installation--délimiter-le-terrain), puis choisissez [un autre trajet](#pour-aller-plus-loin--recherche) à faire suivre au groupe.

## Parcours principal — Découverte

| Question | Où regarder | Ce qu'on y apprend |
|---|---|---|
| Par où entre-t-on ? | [Programme principal](../../01-decouverte/demo-2-references-contexte/ressources/projet-exemple/src/main.py) | Le bloc de fin appelle `main()`. Les imports du début doivent avoir réussi pour que le programme l’atteigne. |
| Qui prépare la fiche ? | [Utilitaires](../../01-decouverte/demo-2-references-contexte/ressources/projet-exemple/src/utils.py) | Le programme utilise `format_name` et `calculate_age`. Il n’appelle pas directement `validate_email`. |
| Que couvrent les tests ? | [Tests des fonctions](../../01-decouverte/demo-2-references-contexte/ressources/projet-exemple/tests/test_utils.py) | Les tests importent les trois fonctions. Ils suivent un autre chemin que celui qui mène à l’affichage. |
| Quelle dépendance manque ? | [Inventaire et essais](../../01-decouverte/demo-2-references-contexte/ressources/projet-exemple/README.md) | `main.py` demande `User` à `models.user`. Aucune définition de ce module ne figure dans le dossier. |

Pour une première passe, demandez la carte avant de donner votre diagnostic.

> Utilise Explore si cette session le permet. Limite la recherche au dossier du projet. Repère les points d’entrée, les fichiers de test et les modules importés. Rends une première carte dans la conversation. Indique les fichiers que tu as effectivement ouverts.

Des outils comme `Glob` pour repérer les chemins, `Grep` pour rechercher un symbole et `Read` pour lire sa définition peuvent se compléter. Leur ordre dépend de la question. Pour un emplacement déjà connu, une référence telle que `@src/main.py` suffit souvent.

## Approfondissements — Une source pour chaque flèche

Demandez une seconde passe plus étroite.

> Compare les imports de @src/main.py et de @tests/test_utils.py. Pour chacun, indique le symbole utilisé, la ligne où il intervient et le fichier qui le définit, si tu l’as trouvé. Distingue une définition manquante d’un fichier que tu n’as pas consulté.

Voici une restitution possible pour le seul dossier de démonstration. La flèche en pointillé marque une dépendance demandée dont la cible reste introuvable dans ce périmètre.

```mermaid
flowchart LR
    Tests["tests/test_utils.py"] -->|src.utils| Fonctions["src/utils.py"]
    Entree["src/main.py"] -->|utils| Fonctions
    Entree -.->|User| Absent["models.user absent du dossier"]
```

Le schéma explique comment les tests peuvent réussir avant que le programme ne démarre. Il montre aussi deux chemins d’import vers le même fichier. Ouvrez les sources avant d’en conclure que les deux commandes bénéficient du même contexte d’exécution.

### Rédiger la carte de transmission

Préparez `ARCHITECTURE.md` dans votre copie de travail. Réunissez-y la finalité du projet, le périmètre examiné, les responsabilités des fichiers, le diagramme Mermaid, un trajet commenté et les questions ouvertes. Les [tâches 1 et 2](../taches-demo.md) utilisent le nom `architecture.md`. Convenez d’une seule graphie pour le document remis.

Relisez chaque flèche. Un second lecteur doit pouvoir en retrouver l’origine sans rouvrir votre conversation. Si vous souhaitez faire écrire le fichier par l’assistant principal, autorisez cette étape après la revue de la carte.

## Installation — Délimiter le terrain

Ouvrez une copie du [projet Python](../../01-decouverte/demo-2-references-contexte/ressources/projet-exemple/README.md), au niveau où figurent `src/` et `tests/`. Vous pouvez faire l’exercice à la main. Pour essayer la délégation, préparez [Claude Code](../../docs/INSTALLATION-CLAUDE-CODE.md) et un accès au modèle, puis lancez `claude` depuis cette copie.

Dans un grand dépôt, précisez le dossier, la question et la profondeur souhaitée. Un répertoire ignoré, une permission de lecture manquante ou une limite de contexte peuvent laisser une partie du projet hors de la carte. Vérifiez dans le déroulé de la session si une délégation a effectivement eu lieu.

## Pour aller plus loin — Recherche

Le [carnet Vibe-04](../../notebooks/Vibe-04-Claude-CLI-Agents-Python.ipynb) illustre une demande d’exploration sur un [programme de statistiques](../../notebooks/examples/sample_project/main.py). La cellule invite la CLI à travailler avec les outils de lecture `Read`, `Glob` et `Grep`. Retrouvez les appels à `calculate_statistics` et `format_report` dans ce programme, puis leurs définitions dans [les utilitaires](../../notebooks/examples/sample_project/utils.py). Quelles observations suffisent pour établir le trajet des données ? Lesquelles permettraient de savoir si un sous-agent natif est intervenu ?

Pour étudier une requête HTTP, changez de terrain. Sur une application [Flask](https://github.com/pallets/flask) ou [Express](https://github.com/expressjs/express), fixez une révision et choisissez une route. Suivez la requête depuis son enregistrement jusqu’à la réponse et relevez le premier endroit où une erreur modifie ce trajet.

## Ressources — Tous niveaux

- La [documentation des sous-agents](https://code.claude.com/docs/en/sub-agents) et l’[aide-mémoire](../../docs/CHEAT-SHEET.md) permettent de situer les outils employés.
- Le [guide de séance](docs/guide-agent.md) fournit des questions de relance.
- Le [mode Plan](../demo-2-agent-plan/README.md) transforme une question ouverte en proposition de modification.
