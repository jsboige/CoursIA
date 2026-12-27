# Découverte de Roo Code — Conversation et analyse d’images

[↑ Roo Code](../README.md) · [Orchestrer des tâches →](../02-orchestration-taches/README.md)

Ce dossier présente les premières utilisations de Roo Code, un assistant intégré à VS Code. La démonstration de conversation apprend à formuler une demande et à la préciser pour une tâche personnelle ou professionnelle. Celle de vision montre comment interroger une image, décrire ses éléments et vérifier une interprétation sur un diagramme.

Vous avez dix jours, 1 500 € et trois villes italiennes en tête. L’assistant vous propose de dépenser 150 € par jour. Vous êtes sur le point de lui demander le nom d’un hôtel quand une question vous vient. D’où part le train ?

Pour découvrir Roo Code, gardez cette hésitation en mémoire. Elle va vous servir une seconde fois, devant le dessin d’une bibliothèque. Vous y lirez le nombre maximal d’emprunts associé à un compte. Saurez-vous pour autant lui dire si son compte lui permet de réserver le prochain ?

Ces deux séances apprennent à **relancer une conversation à l’endroit précis où l’on cesse de pouvoir vérifier la réponse**. Dans la première, vous détenez un renseignement qui manque à l’assistant. Dans la seconde, vous avez sous les yeux le même document que lui et vous pouvez confronter vos lectures.

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture).

- **Pour essayer Roo**, ouvrez les [premiers pas](premiers-pas.md) et choisissez dans la vie quotidienne une question dont vous connaissez bien les contraintes.
- **Pour travailler sans extension**, prenez une feuille et lisez les [questions du voyage](../Corrections/01-decouverte/demo-1-conversation/mes_questions.md). Soulignez ce que vous pourriez déjà chiffrer. Entourez ce que vous demanderiez au voyageur.
- **Pour travailler à deux**, ouvrez le [dessin de la bibliothèque](#démo-2--lire-les-relations-dans-un-diagramme-de-classes). Comparez d’abord vos conclusions, puis les indices qui vous y ont conduits.

## Parcours principal — Présentation des démos disponibles

### Liste des démos

| # | Démonstration ou atelier | Ce qu'on y apprend | Public | Pour approfondir |
|---|---|---|---|---|
| 01 | [Conversation](demo-1-conversation/README.md) | Comparer deux formulations d’une demande, reconnaître une hypothèse et observer ce qui change quand on la précise. | Découverte | [Le billet de train](#démo-1--préciser-une-demande-de-voyage) |
| 02 | [Vision](demo-2-vision/README.md) | Lire un diagramme avec un assistant, retrouver la source d’une affirmation et repérer une règle absente du dessin. | Découverte | [Un trait entre deux cases](#démo-2--lire-les-relations-dans-un-diagramme-de-classes) |

## Approfondissements — Du conseil à la vérification

### Démo 1 — Préciser une demande de voyage

Commencez par « Aide-moi à préparer mes vacances ». Dans une autre conversation, précisez la durée du séjour, les villes, la saison et le budget, trajets compris. Demandez un tableau des étapes. Avant de comparer la qualité des suggestions, cherchez dans chaque échange le moment où la ville de départ devient nécessaire.

Supposons pour l’exercice que l’aller-retour depuis votre domicile coûte 300 €. Il reste 1 200 €, soit **120 € par jour en moyenne** pour le logement, les repas, les visites et les déplacements entre les villes. Vous disposez maintenant d’une relance courte.

> Dans ton itinéraire, à quel poste as-tu compté le trajet entre Florence et Venise ? Montre-moi comment le retrouver dans le total.

La réponse peut faire apparaître un oubli, un double compte ou un choix de présentation parfaitement défendable. Gardez dans `mes_questions.md` la ligne qui vous a fait hésiter et le calcul qui permet de trancher. Pour transposer l’exercice au travail, demandez un brouillon de report de réunion. Quelle formulation transformerait un créneau proposé en rendez-vous confirmé ?

### Démo 2 — Lire les relations dans un diagramme de classes

![Diagramme de la bibliothèque. À gauche, Book et Book Item. À droite, Account et ses états possibles.](demo-2-vision/ressources/uml-class-diagram.webp)

[Ouvrir le dessin en taille réelle](demo-2-vision/ressources/uml-class-diagram.webp)

Le titre du roman figure dans `Book`, le code-barres dans `Book Item`. Pour retrouver le volume que tient un lecteur, le second rectangle est donc particulièrement intéressant. Mais que signifie le petit `[0..1]` à côté de `barcode` ? Le dessin admet qu’un exemplaire puisse en être dépourvu.

Depuis `Account`, suivez maintenant les traits noirs `borrowed` et `reserved`. À l’autre extrémité, vous lisez `0..12` et `0..3`. Un lecteur ayant déjà douze emprunts et deux réservations pourrait encore inscrire une réservation dans ces limites. Si son compte est dans l’état `Frozen`, la bibliothèque l’y autorise-t-elle ? Il faut ici consulter les règles de prêt. Le dessin énumère les états du compte sans détailler les droits associés.

## Installation — Préparer une séance

Pour dialoguer avec l’assistant, utilisez VS Code avec Roo Code configuré et un modèle accessible. Ouvrez un dossier d’essai, choisissez le mode **Ask** si votre installation le propose et commencez par le texte. Pour la seconde séance, choisissez un modèle qui accepte les images et joignez le fichier WebP. Vérifiez la présence de la pièce jointe. Dans ce dossier, le fichier portant l’extension `.jpg` contient lui aussi une image WebP.

En atelier collectif, le script de préparation ([PowerShell](../Scripts/prepare-workspaces.ps1) ou [Bash](../Scripts/prepare-workspaces.sh)) crée les copies sous `Roo-Code/workspaces/<identifiant>/`. Le paramètre `-UserName` (`--user-name` en Bash) désigne cet espace. **Sauvegardez vos travaux ailleurs avant toute nouvelle préparation avec le même identifiant.** Le script peut supprimer ou remplacer des dossiers existants. Les [exercices](taches-demo.md) peuvent aussi se faire dans un dossier neuf préparé à la main.

### Structure des démos

Ouvrez d’abord le README de la démonstration choisie. Le dossier `ressources/` contient les entrées de l’exercice. Dans `docs/`, les guides pour [la conversation](demo-1-conversation/docs/guide-agent.md) et [l’analyse d’image](demo-2-vision/docs/guide-agent.md) précisent le rôle de l’assistant. Gardez les originaux à leur place pour pouvoir refaire l’essai.

### Comment utiliser ces démos

Pour préparer les copies, ouvrez PowerShell (Windows) ou un terminal (Linux, macOS) à la racine de `Roo-Code/`. Remplacez `VotreNom` par un identifiant réservé à cet essai. Vérifiez que vous avez sauvegardé ce que vous voulez conserver si vous réutilisez un identifiant.

```powershell
# Windows
./Scripts/prepare-workspaces.ps1 -UserName "VotreNom"
```

```bash
# Linux / macOS
./Scripts/prepare-workspaces.sh --user-name "VotreNom"
```

Ouvrez ensuite la copie de la démonstration dans `workspaces/VotreNom/01-decouverte/`. Suivez ses consignes et gardez-y vos essais. Avant de recommencer, copiez ailleurs les réponses et les fichiers à comparer d’une séance à l’autre.

## Pour aller plus loin — Recherche

Le [corrigé d’analyse visuelle](../Corrections/01-decouverte/demo-2-vision/analyse_image.md) contient lui-même une hypothèse à examiner. Cherchez le triangle vide qui relie `Book Item` à `Book`. Quel symbole trouve-t-on entre `Patron` et `Account` ? Donnez le schéma à une autre personne sans lui montrer le corrigé. Si vos conclusions diffèrent, comparez les extrémités des traits et distinguez les annotations rouges des relations du modèle.

## Ressources — Tous niveaux

Les [commandes de conversation](commandes-basiques.md) et les [exemples de questions](exemples-questions.md) permettent de varier les relances.

### Prochaines étapes

L’[orchestration](../02-orchestration-taches/README.md) reprend cette habitude pour préparer une décision à plusieurs étapes. Vous la retrouverez ensuite dans [les travaux professionnels](../03-assistant-pro/README.md), [la création de contenu](../04-creation-contenu/README.md) et [les projets avancés](../05-projets-avances/README.md).
