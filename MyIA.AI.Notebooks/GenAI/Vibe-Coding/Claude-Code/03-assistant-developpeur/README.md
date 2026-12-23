# Atelier 03 — Claude Code comme assistant de développement

[← Orchestration des tâches](../02-orchestration-taches/README.md) · [Claude Code](../README.md) · [Création de code →](../04-creation-code/README.md)

Cet atelier porte sur la revue des changements Git, le débogage, la refactorisation et l’analyse de code avec Claude Code. Vous apprendrez à isoler une anomalie, à vérifier une correction par des tests et à préparer un commit dont le contenu correspond au message.

« J’ai corrigé la sauvegarde. » Pour accepter cette phrase dans l’historique d’un projet, que voudriez-vous voir ? Un fichier JSON apparaît bien sur le disque. Encore faut-il l’ouvrir, retrouver la tâche que vous aviez confiée au programme et pouvoir lui ajouter une voisine sans changer son identité.

Le [gestionnaire de tâches fourni](demo-2-debug-refactor/ressources/projet-buggy/app.py) donne à cette question une réponse surprenante. Il peut créer un fichier illisible. Et si on lui donne à lire un fichier parfaitement valide, il peut oublier une partie de son contenu. C’est en séparant ces deux expériences que vous apprendrez à **définir ce qu’une modification doit garantir**, puis à rendre cette garantie visible dans la revue.

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture).

- **Vous débutez avec Git.** Faites d’abord la revue d’une calculatrice. Vous apprendrez à choisir la version exacte du fichier sur laquelle demander un avis.
- **Vous cherchez une panne.** Préparez [une copie](#installation--une-copie-pour-les-essais) et partez des étiquettes. Il suffit de quelques appels en mémoire pour reproduire le premier défaut.
- **Vous conduisez la revue.** Réservez environ trois heures, exercices compris. Confrontez les priorités proposées par deux lecteurs après [l’essai de sauvegarde](#démo-3--analyser-les-risques-de-perte-de-données-à-la-sauvegarde).

## Objectifs pédagogiques

- Préparer un commit Git descriptif et vérifier ce que fait `/commit` si cette commande est disponible
- Analyser les changements de code avec Git et, si elle est disponible, la commande `/review`
- Déboguer efficacement avec l'aide de Claude Code
- Refactorer du code ancien de manière sécurisée
- Analyser les dépendances et la qualité du code

## Prérequis

- Ateliers 01 et 02 complétés
- Git installé et configuré
- Un projet avec historique Git (ou en créer un)

## Durée estimée

**3 heures**

## Parcours principal — Structure de l’atelier

| # | Démonstration et durée | Ce qu'on y apprend | Public | Pour approfondir |
|---|---|---|---|---|
| 01 | [Commits et revue](demo-1-commit-review/README.md) · 45 min | Distinguer une modification en cours de la version qui entrera dans l’historique. | Découverte | [Revue des changements et de l’index Git](#démo-1--revue-des-changements-et-de-lindex-git) |
| 02 | [Débogage et refactorisation](demo-2-debug-refactor/README.md) · 50 min | Réduire une anomalie à un exemple reproductible puis protéger le comportement choisi par un test. | Licence | [Déboguer le partage des étiquettes entre tâches](#démo-2--déboguer-le-partage-des-étiquettes-entre-tâches) |
| 03 | [Analyse de code](demo-3-analyse-code/README.md) · 40 min | Relier la structure du programme au risque encouru par la personne qui l’utilise. | Licence et recherche | [Analyser les risques de perte de données à la sauvegarde](#démo-3--analyser-les-risques-de-perte-de-données-à-la-sauvegarde) |

## Concepts clés

### Commandes de revue et de commit

| Commande dans Claude Code | Usage à vérifier sur votre installation |
|---|---|
| `/review` | Demander la revue des changements ou d’une PR. Préciser si l’on examine l’index, le répertoire de travail ou une révision publiée. |
| `/commit` | Préparer ou créer un commit avec un message descriptif. Confirmer l’effet de la commande avec `git show -1`. |

### Étapes du développement assisté

```
Modifier → /review → Ajuster → /commit → Pousser
```

Dans le dépôt d’exercice, utilisez `/review` d’abord. Comparez les remarques de Claude Code avec `git diff` et `git diff --cached`. Après les ajustements, rejouez les tests et relisez l’index avant de lancer `/commit`. Vérifiez la révision avec `git show -1` et ne poussez que si le projet le prévoit. Si une commande manque dans votre session, demandez la même analyse en toutes lettres et effectuez les opérations Git dans le terminal.

Pour travailler seulement la rédaction, demandez à l’assistant une proposition de titre, de périmètre et de description sans exécuter de commande.

## Approfondissements — Démos et exercices

### Démo 1 — Revue des changements et de l’index Git

Relisez la modification et ses tests avant de demander un titre et un message de commit. Expliquez pourquoi ce changement mérite une entrée distincte dans l’historique.

Vous venez de créer `calculatrice.py`. La commande `git diff` ne montre rien. Vous ajoutez le fichier à l’index. La même commande ne montre toujours rien. Pourtant, le contenu du prochain commit a changé. Retrouvez le fichier dans `git status --short` puis lisez `git diff --cached`. Après une nouvelle retouche, comparez les deux différences.

Faites préciser à l’assistant quelle version il examine. Demandez-lui de choisir un appel ordinaire et un cas limite pour la fonction de moyenne. Quand la liste est vide, le calcul déclenche une division par zéro. Quelle réponse l’application devrait-elle donner ? Convenez de la règle et placez le test qui la manifeste dans la même révision que la correction.

**Commande à essayer après relecture de l’index, si elle existe dans votre session**

```text
/commit
```

### Démo 2 — Déboguer le partage des étiquettes entre tâches

Commencez par un exemple qui reproduit l’anomalie. Une fois la cause racine identifiée, corrigez-la et rejouez les tests pour détecter toute régression avant de modifier la structure du code.

Dans `app.py`, créez deux tâches sans fournir de liste d’étiquettes. Ajoutez `urgent` à la première. La seconde porte maintenant la même étiquette. Comparez les listes avec `is`. Ce qui ressemblait à deux résultats identiques vient d’une seule liste, déjà créée au moment où le constructeur la reçoit comme valeur par défaut.

> Propose un test qui échoue sur cette version. Explique ensuite ce que devrait faire le constructeur si l’appelant lui confiait sa propre liste.

Faire naître une liste à chaque construction traite le cas par défaut. La seconde question engage un autre choix, celui de partager ou de copier une liste reçue. Gardez cette décision dans la revue. Elle vous permettra de relire une future réorganisation du constructeur sans avoir à retrouver la conversation.

**Variante pour une fonction qui traite des listes vides dans un fichier de votre choix**

```text
@buggy.py Ce code lève une erreur sur les listes vides. Corrige le bug.
```

### Démo 3 — Analyser les risques de perte de données à la sauvegarde

Dressez la carte des dépendances et localisez les responsabilités qui se recouvrent. Pour chaque anomalie de conception, indiquez une mesure, un risque et une amélioration à tester.

Comparez les métriques de qualité, comme la complexité cyclomatique, aux indices de mauvaise conception (*code smells*) repérés en lisant le code. Une méthode courte peut-elle à elle seule mettre vos données en danger ?

Suivez maintenant une tâche jusqu’au disque. `Task.to_dict` conserve des dates Python. `save_to_file` ouvre le fichier en écriture avant que `json.dump` ne rencontre la date qu’il ne sait pas encoder. Au moment où l’exception apparaît, le fichier peut déjà avoir perdu son contenu précédent.

Pour examiner la lecture séparément, préparez un JSON valide avec une tâche terminée, un identifiant connu et deux dates distinctes. Après chargement, le statut est repris, mais l’identifiant et la date d’achèvement valent `None`. Que se passe-t-il si vous ajoutez une autre tâche ? Votre essai de sauvegarde peut désormais exiger qu’un échec préserve le fichier précédent et qu’une réussite permette de poursuivre le travail.

**Variante pour un projet organisé sous src/**

```text
Analyse la qualité de @src/ et identifie les points d'amélioration.
```

## Installation — Une copie pour les essais

Après les ateliers de [découverte](../01-decouverte/README.md) et d’[orchestration](../02-orchestration-taches/README.md), préparez Git avec une identité locale, Python 3 et un dépôt d’exercice. Copiez [`app.py`](demo-2-debug-refactor/ressources/projet-buggy/app.py) dans un dossier vide. Lancez `python app.py` depuis ce dossier. Le programme ouvre `tasks.json` en écriture dans le répertoire courant. N’y placez aucune donnée à conserver.

Pour la partie assistée, ouvrez [Claude Code](../docs/INSTALLATION-CLAUDE-CODE.md) sur des exemples fictifs. Vérifiez avec `/help` la disponibilité et la portée de `/review` et `/commit`. Si vous travaillez le titre, demandez une proposition sans exécution. Le [carnet Vibe-05](../notebooks/Vibe-05-Claude-CLI-Automatisation-Python.ipynb) montre un message proposé. `git show -1` permet de retrouver la dernière révision effectivement enregistrée.

## Conventions de commits

Pour cet atelier, demandez à Claude Code de suivre Conventional Commits. Dans un autre dépôt, vérifiez la convention retenue par le projet et indiquez-la à l’assistant. Le périmètre entre parenthèses, le corps et le pied de message sont facultatifs.

```
<type>(<scope>): <description>

[body]

[footer]
```

### Types courants

| Type | Description |
|------|-------------|
| `feat` | Nouvelle fonctionnalité |
| `fix` | Correction de bug |
| `refactor` | Refactoring sans changement fonctionnel |
| `docs` | Documentation |
| `test` | Ajout/modification de tests |
| `chore` | Maintenance, dépendances |

### Exemples

Ces deux exemples utilisent des références fictives. Le délai de sept jours pour le jeton et le choix de renvoyer zéro pour une liste vide sont des décisions propres aux exemples. Vérifiez le comportement prévu par votre projet avant de reprendre le message.

```
feat(auth): add JWT refresh token support

Implement refresh token mechanism with:
- 7-day expiry for refresh tokens
- Automatic rotation on use
- Secure storage recommendations

Closes #123
```

```
fix(api): handle empty list in calculate_average

The function now returns 0 for empty lists instead of
raising ZeroDivisionError.

Fixes #456
```

Sur GitHub, `Closes` et `Fixes` dans le message d’un commit demandent la fermeture de l’issue liée quand le commit rejoint la branche par défaut. Si le changement ne réalise qu’une partie du travail, écrivez par exemple `Part of #123`. Pour un simple renvoi, utilisez `See #456`. Ces deux dernières formulations laissent l’issue ouverte.

## Bonnes pratiques

### Pour les commits

1. **Un commit = un changement logique**
2. **Message descriptif** · Expliquez le "pourquoi".
3. **Revue avant commit** · Utilisez `/review` d’abord. Relisez l’index avec `git diff --cached`.
4. **Tests inclus** · Commitez code et tests ensemble.

### Pour le débogage

1. **Reproduire d'abord** · Comprenez le problème.
2. **Isoler** · Identifiez le code fautif.
3. **Corriger minimalement** · Ne touchez que le nécessaire.
4. **Tester** · Validez la correction.

### Pour la refactorisation

1. **Tests en place** · Avant de refactorer.
2. **Petites étapes** · Un changement à la fois.
3. **Valider souvent** · Tests après chaque étape.
4. **Documenter** · Expliquez les changements majeurs.

## Commandes essentielles

Depuis le terminal du projet, lancez la session.

```bash
claude
```

Les fichiers `buggy.py`, `fichier.py`, `legacy.py` et le dossier `src/` dans les exemples sont à adapter à la copie de travail. Pour le gestionnaire de tâches fourni, le fichier s’appelle `app.py`. Le numéro de PR est fictif. Vérifiez la disponibilité et l’effet des commandes dans `/help` avant tout essai.

```text
/commit
```

```text
/review
```

```text
/review #123
```

```text
@fichier.py Ce code ne fonctionne pas quand X, corrige-le
```

```text
@legacy.py Refactore ce code en appliquant le pattern Repository
```

```text
Analyse la complexité cyclomatique de @src/
```

## Checklist de validation

- [ ] J’ai comparé le message proposé pour le commit avec le contenu de l’index.
- [ ] J’ai relu les changements avant le commit et indiqué ce que la revue couvrait.
- [ ] J’ai reproduit puis isolé un défaut avec l’assistant.
- [ ] J’ai exécuté les tests avant et après chaque étape de refactorisation.
- [ ] Je peux expliquer la mesure de qualité retenue et sa limite sur ce projet.

## Pour aller plus loin — Interpréter les mesures de qualité

Rédigez le `quality-report.md` demandé dans les [exercices](taches-demo.md). Comparez la boucle de recherche, dont la complexité dépend du mode de comptage, et la courte méthode de sauvegarde. Pour chaque constat, donnez l’emplacement, le mode de mesure, la conséquence possible et un essai qui vous ferait revoir votre priorité. Quelle intervention passerait en tête si les données étaient jetables et les filtres utilisés en permanence ?

## Ressources — Tous niveaux

La [documentation de Git](https://git-scm.com/book/en/v2) détaille les comparaisons. Si le projet emploie [Conventional Commits](https://www.conventionalcommits.org/), distinguez une correction (`fix`), un changement de structure à comportement constant (`refactor`) et un ajout de tests (`test`). Dans [l’atelier 04](../04-creation-code/README.md), vous déciderez des vérifications avant de faire écrire le programme.

Voir aussi le [catalogue des techniques de refactorisation](https://refactoring.guru/).
