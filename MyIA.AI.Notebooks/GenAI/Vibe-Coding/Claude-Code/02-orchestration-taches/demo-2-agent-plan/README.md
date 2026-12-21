# Mode Plan — Décider ce que le prochain test doit prouver

[← Explorer le projet](../demo-1-agent-explore/README.md) · [Orchestration des tâches](../README.md) · [Recherche documentaire →](../demo-3-recherche-web/README.md)

La fonction `validate_email` refuse `a@b` et accepte `a@b.`. Faut-il corriger le programme, étendre les tests ou commencer par demander quelles adresses l’application doit accepter ?

Un plan utile rend cette décision visible assez tôt pour que l’on puisse encore changer d’avis. Pendant cette séance d’environ 40 minutes, vous allez partir du comportement observé, choisir une règle, puis relire une proposition de travail comme si vous deviez la confier à quelqu’un d’autre.

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture).

- **Pour préparer une première modification**, suivez le [parcours](#parcours-principal--découverte) avec le projet Python.
- **Pour relire un plan**, soumettez-le à [un changement de contrainte](#approfondissements--prévoir-une-panne-du-cache).
- **Pour conduire la séance**, ouvrez [le mode Plan](#installation--séparer-la-proposition-de-la-réalisation), puis préparez [le livrable](#pour-aller-plus-loin--recherche).

## Parcours principal — Découverte

| Étape | Observation ou décision | Ce qu'on y apprend |
|---|---|---|
| Décrire l’existant | Dans [`src/utils.py`](../../01-decouverte/demo-2-references-contexte/ressources/projet-exemple/src/utils.py), cherchez le test de présence d’un point dans le domaine. | Une condition peut être satisfaite même si la dernière partie du domaine est vide. |
| Examiner les exemples | Dans [les tests](../../01-decouverte/demo-2-references-contexte/ressources/projet-exemple/tests/test_utils.py), retrouvez le domaine sans point et le domaine absent. | Un exemple proche du problème peut laisser le cas précis sans réponse. |
| Fixer le besoin | Pour cet exercice, décidez de refuser un domaine qui se termine par un point. | La règle choisie concerne le formulaire de l’application. Elle ne prétend pas résoudre toute la validation des adresses électroniques. |
| Prévoir la vérification | Conservez une adresse déjà acceptée et ajoutez un cas terminé par un point. | Un test doit rendre le défaut visible avant la correction et garder un témoin après celle-ci. |

Dans une copie du [projet d’exemple](../../01-decouverte/demo-2-references-contexte/ressources/projet-exemple/README.md), formulez cette demande.

> Prépare un plan sans modifier le projet. Le formulaire doit refuser un domaine terminé par un point. Appuie-toi sur @src/utils.py et @tests/test_utils.py. Donne les premiers tests, les résultats attendus avant et après correction, le changement minimal et le moyen de revenir à l’état initial. Signale les décisions encore ouvertes.

### Relire la réponse dans l’ordre où vous la vérifieriez

1. **État initial.** Les tests des utilitaires passent. Le programme principal échoue séparément à l’import de `models.user`. Demandez au plan de préserver cette distinction.
2. **Cas témoin.** Le test proposé avec `a@b.` doit d’abord échouer si vous exigez un refus. Le cas `a@b.c` doit rester accepté.
3. **Périmètre.** Demandez quelle exigence justifierait une dépendance supplémentaire ou une modification du programme principal. En l’absence de besoin, gardez le travail centré sur les utilitaires et leurs tests.
4. **Retour arrière.** Repérez les changements propres à cette intervention et la commande de vérification à rejouer après leur retrait. Préservez les modifications antérieures de la copie.

La commande `python -m pytest -q tests/` fournit un critère observable. « Le code sera plus robuste » laisse encore au lecteur le soin de deviner ce qui devrait changer.

## Approfondissements — Prévoir une panne du cache

La [troisième tâche de l’atelier](../taches-demo.md) change d’échelle. Imaginez maintenant une API Flask qui expose des fiches utilisateur. Ce scénario suppose une application web distincte du petit programme Python. Les mêmes lectures reviennent souvent. Vous envisagez un cache pour accélérer les requêtes GET.

> Compare un cache en mémoire, un fichier local et Redis pour des lectures fréquentes. Précise ce qui se passe quand une fiche change, quand la durée de conservation expire et quand le cache est indisponible. Pour chaque option, indique comment vérifier qu’une réponse reste correcte.

Reprenez la proposition en imposant deux processus applicatifs. Qui voit la mise à jour d’une fiche ? Demandez un scénario où un processus écrit et où l’autre lit aussitôt. Un taux élevé de réponses servies depuis le cache peut coexister avec des données périmées. Ajoutez un contrôle de fraîcheur et un essai d’indisponibilité avant de choisir la solution.

## Installation — Séparer la proposition de la réalisation

Depuis une copie du projet, vérifiez que [la CLI est installée](../../docs/INSTALLATION-CLAUDE-CODE.md) et que votre configuration permet d’interroger un modèle. Consultez les options de votre version puis ouvrez une session en mode Plan.

```bash
claude --help
claude --permission-mode plan
```

Le mode de permissions encadre les actions possibles. Une phrase comme « propose un plan » décrit ce que vous souhaitez obtenir. Vérifiez le mode actif et les fichiers effectivement examinés. Le sous-agent Plan, que Claude Code peut consulter pour préparer une proposition, est encore un autre mécanisme.

L’exercice peut se terminer avec le plan relu. Si vous passez à la réalisation, choisissez explicitement les permissions adaptées et demandez d’abord le seul test qui révèle le défaut. Lisez la différence et le résultat du test avant d’autoriser la suite.

## Pour aller plus loin — Recherche

Préparez `plan-authentification.md` pour une API de démonstration. Prévoyez l’inscription, la connexion, une route protégée et le renouvellement des jetons. Le cahier des charges suppose une base de données, un hachage des mots de passe avec bcrypt et une durée de validité configurable pour les jetons JWT.

Dans le document, distinguez les composants existants de ceux à créer. Justifiez les dépendances, ordonnez les étapes et associez à chacune un essai, un risque et un moyen de revenir en arrière. Faites relire le cas d’un jeton expiré. Gardez les questions de la revue, les changements apportés et la version finale du plan. Quels choix auraient été difficiles à revoir si vous aviez commencé par écrire les routes ?

## Ressources — Tous niveaux

- Le [guide de séance](docs/guide-agent.md) fournit une trame de revue et l’[aide-mémoire](../../docs/CHEAT-SHEET.md) rassemble les options courantes.
- La [référence de la CLI](https://code.claude.com/docs/en/cli-reference) et la [documentation des sous-agents](https://code.claude.com/docs/en/sub-agents) distinguent mode de session et délégation.
- La [recherche documentaire](../demo-3-recherche-web/README.md) aide à trancher une hypothèse que le dépôt seul ne permet pas de vérifier.
