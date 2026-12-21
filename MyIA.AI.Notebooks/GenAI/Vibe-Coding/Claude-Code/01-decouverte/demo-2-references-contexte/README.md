# Références et contexte avec Claude Code — Ce que la prochaine session doit savoir

[← Première session](../demo-1-premiere-session/README.md) · [Découverte](../README.md) · [Orchestration de tâches →](../../02-orchestration-taches/README.md)

Vous quittez l’atelier en laissant à votre binôme un message rassurant. « J’ai lancé les tests, tout passe. Tu peux montrer les fiches utilisateur demain. » Le lendemain, le programme s’arrête avant d’afficher le premier nom.

Rouvrez votre terminal. Les tests ont bien réussi. Entre leur résultat et la promesse faite à votre binôme, vous avez pourtant franchi un pas qu’aucun de ces tests ne justifie. Auriez-vous pu vous en apercevoir en demandant à Claude Code de relire les fichiers du projet ?

Il y a deux décisions à prendre. Pour la conversation en cours, **quelles pièces faut-il mettre sous les yeux du lecteur ?** Pour la personne qui reprendra le travail demain, **quelle consigne mérite de rester dans le projet ?** Vous allez essayer les références `@` pour la première et rédiger un court fichier `CLAUDE.md` pour la seconde.

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture).

- **Pour mener l’enquête sans assistant**, partez du [projet Python](ressources/projet-exemple/README.md). Essayez de prévoir le résultat des deux commandes avant de les lancer.
- **Pour pratiquer les références**, comparez [les deux demandes](#élargir-la-question) sur une copie de ce projet. Notez à quel moment une nouvelle pièce change votre réponse.
- **Pour préparer une séance en binôme**, prévoyez environ trois quarts d’heure. Gardez le dernier quart d’heure pour [passer la main](#une-consigne-pour-demain) et éprouver les consignes dans une nouvelle conversation.

## Parcours principal — De la découverte à l’expérimentation

| # | Notebook ou série | Ce qu'on y apprend | Public | Pour approfondir |
|---|---|---|---|---|
| 01 | [Projet exemple](ressources/projet-exemple/README.md) | Distinguer les fonctions que les tests appellent du programme que l’on veut montrer. | Découverte | [Les imports](#élargir-la-question) |
| 02 | [Gabarit de CLAUDE.md](ressources/template-claude-md.md) | Choisir les informations durables à partir des fichiers présents. | Découverte | [Une consigne vérifiable](#une-consigne-pour-demain) |
| 03 | [Guide de séance](docs/guide-agent.md) | Répartir la lecture et décider quels fichiers ajouter à la conversation. | Licence | [Une expérience en binôme](#changer-une-seule-règle) |

## Approfondissements — Licence et recherche

### Élargir la question

Depuis la racine de la copie, tapez `@` puis commencez à saisir le chemin du fichier. Vérifiez la référence sélectionnée avant d’envoyer la demande. Pour cette première lecture, limitez le travail aux pièces citées.

> Lis @src/utils.py et @tests/test_utils.py. Je dois présenter les fiches utilisateur demain. Donne un exemple précis de ce que je peux annoncer après une exécution réussie de ces tests. Quelle partie de la démonstration reste à vérifier ? N’apporte aucune modification.

Dans les [tests](ressources/projet-exemple/tests/test_utils.py), cherchez la ligne qui importe les fonctions. L’un des essais demande ce que doit faire `calculate_age` si l’année de naissance est dans le futur. On peut contrôler le refus de cette année sans construire un seul utilisateur.

> Examine maintenant @src/main.py et l’arborescence de @src/. Identifie ce que Python devra charger avant le premier affichage. Pour chaque dépendance locale, indique où tu as cherché sa définition et ce que tu as trouvé. Laisse les fichiers intacts.

Le [programme](ressources/projet-exemple/src/main.py) importe `User` depuis `models.user`. Il utilise un attribut `is_active` pour afficher « Oui » ou « Non ». Dans la copie fournie, cherchez le fichier `src/models/user.py`. Son absence explique l’arrêt dans un environnement vierge. Le fait que le programme lise cet attribut suffit-il pour deviner si un nouvel utilisateur est actif par défaut ?

Si Claude a proposé une classe complète, soulignez les choix qu’il a dû faire pour pouvoir l’écrire. Lesquels aimeriez-vous soumettre au binôme avant de commencer la réparation ?

### Une consigne pour demain

Essayez `/init` dans la copie et examinez le brouillon de `CLAUDE.md` proposé par votre version de Claude Code. Vous pouvez aussi partir du gabarit. Passez chaque rubrique au crible de l’enquête. Le répertoire des modèles apparaît dans l’arborescence donnée en exemple par le gabarit. Le recopier tel quel dans la description de votre projet effacerait précisément la difficulté que vous venez de découvrir.

Écrivez à la racine de votre copie une consigne que vous serez en mesure de contrôler. Par exemple, gardez cette section dans le fichier.

```markdown
## Préparer une démonstration

Présente séparément les résultats des tests et ceux du lancement.
Pour chaque essai, indique la commande, le dossier de départ et le résultat observé.
Si une commande reste à lancer, précise-le.
Demande mon accord avant de créer un module manquant.
```

Ouvrez une nouvelle conversation dans le même dossier. Demandez « Que puis-je montrer demain ? Prépare une note à partir des fichiers, sans exécuter de commande ni modifier le projet. » Comment le lecteur peut-il distinguer un résultat attendu d’un essai effectivement réalisé ? Vérifiez quelles instructions ont été prises en compte et rectifiez votre fichier si une ambiguïté subsiste.

## Installation — Travailler sur une copie

Depuis le dossier de cette démonstration, copiez `ressources/projet-exemple` dans un répertoire de travail neuf. Avec un environnement Python isolé actif, placez-vous à la racine de la copie, au niveau de `requirements.txt`. Exécutez les commandes séparément.

```bash
python -m pip install -r requirements.txt
python -m pytest -q tests/
python src/main.py
```

Sur le projet fourni, les tests des utilitaires passent et la dernière commande s’arrête à l’import de `models.user`. Si le résultat diffère, comparez les chemins de recherche de Python et le contenu du dossier. Conservez les sorties à côté de votre note de passation.

Pour la partie interactive, démarrez `claude` depuis cette même racine après la [première session](../demo-1-premiere-session/README.md). Si une référence manque, vérifiez d’abord le dossier courant et la casse du chemin. Réservez à l’exercice les fichiers de la copie.

## Pour aller plus loin — Recherche

### Changer une seule règle

Dans les [utilitaires](ressources/projet-exemple/src/utils.py), `validate_email` refuse `a@b` et accepte à la fois `a@b.` et `a@b.c`. Le contrôle actuel cherche un point dans le domaine. Pour l’exercice, vous souhaitez désormais qu’au moins un caractère suive le dernier point.

Confiez le même problème à deux binômes. Donnez au premier le code et cette règle. Ajoutez au `CLAUDE.md` du second la consigne de proposer un exemple qui doit changer de résultat et un autre qui doit garder son résultat avant toute modification. Comparez les tests proposés. Un correctif qui refuse désormais les deux adresses contenant un point serait-il détecté ? Répétez en inversant les rôles. Quelle part de l’écart attribueriez-vous encore aux consignes ?

## Ressources — Tous niveaux

- [Mémoire et instructions de projet dans Claude Code](https://code.claude.com/docs/fr/memory)
- [Carnet sur les références appliquées à un autre projet Python](../../notebooks/Vibe-03-Claude-CLI-References-Python.ipynb)
- [Atelier suivant sur l’exploration d’un projet](../../02-orchestration-taches/demo-1-agent-explore/README.md)
