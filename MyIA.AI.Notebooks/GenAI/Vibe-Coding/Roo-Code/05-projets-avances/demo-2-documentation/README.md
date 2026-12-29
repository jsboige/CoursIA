# Demo 2: Documentation technique

[↑ Projets avancés](../README.md) · [← Concevoir l’architecture](../demo-1-architecture/README.md)

« Enregistrez vos modifications. » La consigne tient sur une ligne. Pour la personne qui vient de changer le titulaire d’une tâche, le plus difficile arrive juste après. Comment savoir si le changement a été accepté ? Que faire si quelqu’un a modifié la tâche entre-temps ?

Vous allez choisir une action dans un projet que vous connaissez, en écrire le mode d’emploi avec Roo, puis vous taire pendant que quelqu’un l’essaie. Le premier moment où vous avez envie d’intervenir vous indiquera souvent quelle phrase manque au guide.

Cette démo vous montre comment utiliser Roo pour créer une documentation technique complète et structurée.

## Objectif

Apprendre à utiliser Roo pour:
- Créer différents types de documentation technique
- Structurer efficacement la documentation
- Adapter le contenu à différents publics
- Maintenir la cohérence et la clarté dans la documentation

## Instructions

1. Ouvrez le répertoire `workspace` de cette démo
2. Demandez à Roo de vous aider à créer une documentation technique pour un projet de votre choix
3. Précisez le type de documentation souhaité (guide utilisateur, documentation API, documentation interne, etc.)
4. Laissez Roo vous guider dans la création d'une documentation claire et structurée
5. Explorez les différentes approches de documentation que Roo peut vous proposer

## Exemples de requêtes

- "Aide-moi à créer une documentation technique pour une API REST de gestion d'utilisateurs"
- "J'ai besoin d'un guide d'utilisation pour une application de gestion de tâches"
- "Crée une documentation d'architecture pour un système de e-commerce"
- "Aide-moi à rédiger une documentation d'onboarding pour les nouveaux développeurs de mon projet"

## Fonctionnalités mises en avant

- **Structure claire**: Organisation logique et navigation intuitive
- **Adaptation au public**: Contenu adapté aux besoins spécifiques des lecteurs
- **Documentation complète**: Couverture de tous les aspects pertinents
- **Clarté et précision**: Explications claires avec exemples concrets

Consultez le dossier `ressources` pour des modèles de documentation et des bonnes pratiques.

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture).

- **Pour une première page**, choisissez un lecteur et donnez-lui un résultat qu’il pourra reconnaître.
- **Pour une relecture**, essayez le parcours sur une copie propre et notez le premier écart.
- **Pour entretenir le guide**, rattachez les exemples à une version et à un essai que vous pourrez refaire.

## Parcours principal — Découverte

| Étape | Support | Ce qu'on y apprend | Résultat |
|---|---|---|---|
| Choisir le lecteur | [Guide de rédaction](docs/guide-agent.md) | Délimiter les connaissances supposées et les droits nécessaires. | Une tâche et son point de départ. |
| Préparer l’essai | [Gabarits de documentation](ressources/modeles-documentation.md) | Choisir entre guide utilisateur, référence d’API et documentation de développement. | Une première page utilisable seule. |
| Éprouver le texte | [Scénario de réattribution](../demo-1-architecture/README.md) | Décrire une réussite et une difficulté que le lecteur peut rencontrer. | Une page corrigée après essai. |

### Partir de la dernière phrase

Écrivez d’abord comment reconnaître la réussite. Dans le scénario de gestion des tâches, la personne qui reprend le dossier doit pouvoir rouvrir la tâche et retrouver son nom. Cette phrase suggère déjà de préparer un exemple que les deux personnes ont le droit de consulter.

> Rédige une page de prise en main pour le lecteur décrit dans mes notes. Appuie chaque commande et chaque libellé sur les pièces fournies. Signale à part ce que je dois encore vérifier. Termine par une façon de constater le résultat et une marche à suivre si le changement est refusé.

Comparez le brouillon aux écrans, au code ou aux tests de la version visée. Une maquette permet de repérer une étape oubliée. Pour citer le texte exact d’un message ou garantir qu’une commande fonctionne, il faut pouvoir les retrouver dans le projet.

### Observer la première hésitation

Donnez la page et les données de départ à une personne qui découvre le projet. Notez la phrase qu’elle vient de lire, ce qu’elle tente et ce qu’elle obtient. Si elle cherche un bouton invisible avec ses droits, où fallait-il préciser le rôle requis ? Corrigez la page à cet endroit et recommencez avec les mêmes conditions de départ.

## Installation — Choisir les pièces à fournir

Créez un dossier de travail pour Roo Code. Placez-y une copie des documents utiles, un exemple sans données personnelles et la référence de la version étudiée. Pour tester une commande, utilisez un environnement d’essai du projet. Les modèles du dossier illustrent notamment la présentation d’une API. Ils ne fournissent aucun service à démarrer.

Vous pouvez aussi poursuivre la démonstration d’architecture sur papier. Distinguez alors, dans vos notes, les réponses prévues par le scénario de celles que vous aurez pu observer dans une application.

## Approfondissements — Deux lecteurs devant le même refus

Pour la personne qui utilise l’application, expliquez comment retrouver l’attribution actuelle avant de choisir de nouveau. Pour celle qui intègre une API, ouvrez le gabarit de référence et cherchez où documenter la requête, la réponse d’erreur et les conditions d’un nouvel essai. Vérifiez le code de réponse dans la version étudiée avant de le citer.

Relisez les deux pages côte à côte. Si l’une recommande de répéter immédiatement l’action et l’autre demande de relire la tâche, revenez à la règle métier. Ce désaccord peut révéler une décision que l’équipe n’a jamais prise.

## Pour aller plus loin — Recherche

Lors du prochain changement de version, refaites l’essai avec l’ancien guide. Relevez les passages devenus faux et ceux qui restent exacts mais entraînent une hésitation. Lesquels un test automatique des exemples aurait-il permis de repérer ? Prévoyez une relecture humaine pour les autres.

## Ressources — Tous niveaux

- [Exemples de dialogue sur l’authentification et les erreurs](docs/guide-agent.md)
- [Plans pour l’accueil des développeurs et la documentation d’architecture](ressources/modeles-documentation.md)
- [Vérifier les renvois dans un rapport technique](../analyse-documents/README.md)
