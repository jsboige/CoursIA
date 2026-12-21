# Commits et revue — Quelles lignes allez-vous enregistrer ?

[← Assistant développeur](../README.md) · [Exercices](../taches-demo.md) · [Débogage et refactorisation →](../demo-2-debug-refactor/README.md)

Vous venez d’écrire votre première calculatrice en Python. Vous demandez une revue de `git diff`. Le résultat est vide. Faut-il conclure que tout est prêt ?

Le fichier est peut-être encore inconnu de Git. Ou bien vous l’avez déjà ajouté à l’index. Dans les deux cas, vous pouvez obtenir une différence vide, mais le prochain commit aura un contenu bien différent. Pendant ces 45 minutes, vous allez choisir ce que le lecteur doit examiner, vérifier deux cas limites et construire un historique dont chaque étape raconte une décision.

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture).

- **Pour explorer Git**, préparez [un dépôt local](#installation--un-dépôt-pour-les-essais) et suivez le [parcours](#parcours-principal--découverte).
- **Pour pratiquer la revue**, passez aux [deux cas limites](#approfondissements--une-revue-qui-se-vérifie). Prédisez le résultat avant de consulter l’assistant.
- **Pour préparer une contribution**, essayez [le découpage en commits](#pour-aller-plus-loin--recherche) sur votre propre module de tâches.

## Parcours principal — Découverte

Créez `calculatrice.py` dans le dépôt d’essai, avec ce contenu.

```python
def additionner(a, b):
    return a + b


def soustraire(a, b):
    return a - b
```

| État du fichier | Observation à faire | Ce qu'on y apprend |
|---|---|---|
| Vous venez de le créer | `git status --short` affiche `??` devant son nom. `git diff` reste vide. | Git signale un nouveau fichier sans en inclure le contenu dans la différence ordinaire. |
| Vous exécutez `git add -- calculatrice.py` | Ouvrez `git diff --cached`. | L’index contient maintenant les lignes proposées pour le premier commit. |
| Vous retouchez une ligne après cet ajout | Comparez `git diff` et `git diff --cached`. | Le fichier de travail et la version retenue pour le commit peuvent déjà différer. |

Vérifiez les fonctions avec `additionner(2, 3)` et `soustraire(3, 2)`. Si vous avez retouché le fichier, décidez quelle version conserver et ajoutez de nouveau le chemin si nécessaire. Relisez le contenu de l’index avant de l’enregistrer localement.

```bash
git diff --cached
git diff --cached --check
git commit -m "feat(calcul): ajouter les opérations de base"
git show --stat -1
```

Le contrôle `--check` peut signaler un problème d’espacement ou des marques de conflit. Il ne vous dira rien du calcul effectué par les fonctions.

## Approfondissements — Une revue qui se vérifie

Ajoutez ces fonctions à la suite du même fichier, puis examinez `git diff -- calculatrice.py`.

```python
def diviser(a, b):
    return a / b


def moyenne(nombres):
    return sum(nombres) / len(nombres)
```

Dans Claude Code, demandez une revue ciblée.

> Relis uniquement les changements non indexés de calculatrice.py. Propose pour chaque fonction un appel ordinaire et un cas limite. Sépare ce qui se produit en Python de ce que l’interface devrait promettre. Ne modifie rien.

Testez d’abord `diviser(6, 2)` et `moyenne([2, 4])`. Les deux appels donnent 3. Essayez ensuite `diviser(6, 0)` et `moyenne([])` séparément. Python lève `ZeroDivisionError` dans les deux cas. Qui doit expliquer à l’appelant qu’une liste vide ne permet pas de définir une moyenne ? Choisissez l’exception attendue, écrivez un test et demandez une correction limitée à cette règle.

### Lire la proposition de l’assistant

La [référence des commandes](https://code.claude.com/docs/en/commands) décrit `/review` comme un alias de `/code-review`. Consultez `/help` dans votre installation pour connaître la portée exacte de la revue. Si `/commit` y figure, lisez sa description avant de l’utiliser. Pour travailler seulement le message, demandez explicitement une proposition sans exécution de Git.

Le [carnet Vibe-05](../../notebooks/Vibe-05-Claude-CLI-Automatisation-Python.ipynb) soumet une différence au modèle et reçoit un titre commençant par `fix(utils)` à propos d’une liste vide. Ce que la cellule affiche est un message proposé. Pour vérifier ce qui a réellement été enregistré, consultez `git log -1` et `git show -1` dans votre dépôt.

Après correction, sélectionnez les fichiers et leurs tests. Si deux intentions se mêlent dans un fichier déjà suivi, `git add -p -- calculatrice.py` permet d’examiner les fragments séparément. Par exemple, la gestion d’un diviseur nul peut se relire indépendamment de l’ajout d’une fonction de puissance. Deux changements voisins peuvent apparaître dans un même bloc. Avant chaque commit, relisez `git diff --cached` et vérifiez que la version retenue reste cohérente.

## Installation — Un dépôt pour les essais

Dans un espace personnel, à l’écart de vos projets en cours, créez un nouveau dossier vide. Prévoyez Git, une identité de commit configurée et Python 3.

```bash
mkdir atelier-calcul
cd atelier-calcul
git init
git status
```

Pour la partie assistée, ouvrez [Claude Code](../../docs/INSTALLATION-CLAUDE-CODE.md) dans ce dossier. Le travail Git reste local. Une demande à un modèle peut transmettre du contenu à un service. Employez uniquement des exemples fictifs et relisez les différences avant de les partager. Le contrôle pédagogique du carnet repère un motif de clé et un import générique dans un exemple. Une alerte absente ne garantit pas la confidentialité du reste du fichier.

## Pour aller plus loin — Recherche

Remettez un module `todo.py` fonctionnel et un historique local de trois ou quatre commits. Commencez par l’ajout, la suppression et la clôture d’une tâche. Introduisez ensuite le filtrage par état, la sauvegarde JSON et la recherche, avec les essais associés. Relisez `git log --oneline`, puis choisissez une révision. À la seule lecture du titre, pouvez-vous prédire quel comportement et quel test vous retrouverez dans la différence ?

## Ressources — Tous niveaux

- La documentation de [`git diff`](https://git-scm.com/docs/git-diff) et de [`git add`](https://git-scm.com/docs/git-add) précise les deux comparaisons et la sélection interactive.
- Les [tâches 1 et 2](../taches-demo.md) et le [guide de séance](docs/guide-agent.md) proposent d’autres exercices de revue.
- Le [gestionnaire de tâches de la séance suivante](../demo-2-debug-refactor/README.md) permet de pratiquer la revue sur un programme qui échoue pendant sa sauvegarde.
