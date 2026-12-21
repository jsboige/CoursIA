# Atelier 02 — Orchestrer une enquête sur le code

[← Découverte](../01-decouverte/README.md) · [Claude Code](../README.md) · [Assistant développeur →](../03-assistant-developpeur/README.md)

Les tests passent. Au premier lancement, le programme s’arrête sur un import. Un collègue vous conseille de lancer les tests autrement. Avant de lui répondre, pourriez-vous montrer sur le même dessin le chemin suivi par les tests et celui que prend le programme ?

Dans le [petit projet Python de l’atelier précédent](../01-decouverte/demo-2-references-contexte/ressources/projet-exemple/README.md), il suffit de quelques fichiers pour faire cette enquête. C’est aussi un bon terrain pour apprendre à déléguer. Quand vous confiez une recherche à un agent, **quelle pièce de sa réponse pourrez-vous donner à la personne qui poursuivra le travail** ? Une carte sert à localiser une décision. Un plan donne à cette décision la forme d’un test. Une source extérieure aide à départager les explications qui restent en concurrence.

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture).

- **Pour découvrir**, dessinez les chemins d’import en suivant [la première enquête](#deux-chemins-vers-les-utilitaires). Vous pouvez le faire hors ligne.
- **Pour pratiquer**, consacrez deux à trois heures aux démonstrations et à la relecture des documents produits. Gardez une copie du projet dans son état initial.
- **Pour animer la séance**, faites circuler les cartes et les plans sans les conversations qui les ont produits. Demandez à chaque groupe de retrouver un fait et de contester une hypothèse.

## Parcours principal — De la découverte à l’expérimentation

| # | Notebook ou série | Ce qu'on y apprend | Public | Pour approfondir |
|---|---|---|---|---|
| 01 | [Explore](demo-1-agent-explore/README.md) · 40 min | Délimiter une recherche et justifier chaque relation du diagramme par une lecture du code. | Découverte | [Deux chemins vers les utilitaires](#deux-chemins-vers-les-utilitaires) |
| 02 | [Mode Plan](demo-2-agent-plan/README.md) · 40 min | Transformer une décision sur un formulaire en un changement minimal accompagné de tests. | Licence | [La règle du formulaire](#la-règle-du-formulaire) |
| 03 | [Recherche web](demo-3-recherche-web/README.md) · 30 min | Retrouver la portée d’un conseil technique dans sa documentation et l’éprouver dans le projet. | Licence | [Ce que la commande change](#ce-que-la-commande-change) |

## Approfondissements — Licence et recherche

### Deux chemins vers les utilitaires

Le [programme principal](../01-decouverte/demo-2-references-contexte/ressources/projet-exemple/src/main.py) a besoin de fonctions de présentation et d’une classe `User`. Les [tests](../01-decouverte/demo-2-references-contexte/ressources/projet-exemple/tests/test_utils.py) importent directement des fonctions de `src.utils`. Sur la carte, les chemins se rejoignent dans le fichier des utilitaires. Un seul passe par `models.user`. L’import figure bien dans le programme, mais le module manque au dossier livré.

Demandez à Explore de produire la carte avec une liste des fichiers effectivement lus. Pour vérifier une flèche, retrouvez son origine avec `Grep`, repérez les fichiers candidats avec `Glob` et lisez la définition avec `Read`. Une flèche en pointillé peut alors exprimer une information précise. On sait qui demande `User` et on cherche encore qui le fournit.

### La règle du formulaire

En chemin, vous découvrez que [`validate_email`](../01-decouverte/demo-2-references-contexte/ressources/projet-exemple/src/utils.py) refuse `a@b` et accepte `a@b.`. Cette observation pose une autre question. Que demande le formulaire ? Pour l’exercice, convenez de refuser un domaine terminé par un point. Un bon plan permet au relecteur de prévoir ce qui va se passer avant même d’ouvrir un éditeur.

> Décris le test qui échouera d’abord, celui qui doit continuer à passer et les fichiers à modifier. Laisse la question du démarrage dans une entrée distincte.

L’adresse `a@b.c` sert de témoin. Si le changement la fait rejeter, le formulaire a perdu une possibilité que vous vouliez conserver. La carte vous aide aussi à écarter du plan une réparation de `models.user` qui mérite sa propre enquête.

### Ce que la commande change

Revenez au conseil de départ. Avec `WebSearch`, cherchez la page consacrée au lancement de pytest. Avec `WebFetch` ou votre navigateur, ouvrez [la documentation de la commande](https://docs.pytest.org/en/stable/how-to/usage.html). Relevez le passage sur `sys.path`. L’invocation par `python -m` ajoute le répertoire courant au chemin de recherche. Elle peut donc rendre un fichier existant accessible. Dans la copie fournie, où trouverait-elle la classe absente ?

Depuis la racine du projet d’exemple, avec pytest installé, comparez les deux observations.

```bash
python -m pytest -q tests/
python src/main.py
```

Dans un environnement isolé, les tests des utilitaires réussissent et le démarrage échoue sur `models`. La page explique le mécanisme de recherche de Python. La carte explique pourquoi ces résultats sont compatibles.

## Installation — Préparer la délégation

Après la [découverte](../01-decouverte/README.md), ouvrez le projet dans [Claude Code configuré](../docs/INSTALLATION-CLAUDE-CODE.md). Consultez `claude --help` puis essayez `claude --permission-mode plan`. Le mode de la session encadre les actions autorisées. Le sous-agent Plan peut contribuer à la conception. Vérifiez dans le déroulé de la session quelles délégations ont eu lieu et quelles pages ont été consultées. L’accès au modèle et au web dépend de votre configuration.

## Pour aller plus loin — Recherche

Les [tâches de démonstration](taches-demo.md) étendent l’enquête à une application web. Planifiez un cache pour des fiches utilisateur, puis imposez que deux processus lisent la même fiche après une modification. Quel essai distinguerait une réponse rapide d’une réponse encore valable ? Confrontez le plan aux sources d’une veille technique. Conservez avec chaque recommandation la version étudiée et l’observation qui vous ferait changer d’avis.

## Ressources — Tous niveaux

Le [carnet Vibe-04](../notebooks/Vibe-04-Claude-CLI-Agents-Python.ipynb) illustre la recherche de symboles dans un autre programme. Comparez sa simulation aux appels visibles dans votre session et à la [documentation des sous-agents](https://code.claude.com/docs/en/sub-agents). Dans [l’atelier suivant](../03-assistant-developpeur/README.md), c’est une modification réelle que votre collègue devra pouvoir relire.
