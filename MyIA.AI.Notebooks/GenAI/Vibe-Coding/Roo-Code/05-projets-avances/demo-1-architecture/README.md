# Demo 1: Conception d'architecture

[↑ Projets avancés](../README.md) · [Documenter le parcours obtenu →](../demo-2-documentation/README.md)

Deux membres d’une équipe ouvrent la même tâche. Chacun la confie à une personne différente. Le premier voit sa modification confirmée. Le second aussi. Quand ils reviennent à la liste, un seul nom apparaît. Que doit raconter l’historique ?

Avant de dessiner des composants, il faut décider si la seconde modification est légitime. Une réponse à cette petite question engage déjà la façon de lire, d’écrire et de confirmer un changement. C’est à partir de cette règle que vous allez comparer deux architectures avec Roo.

Cette démo vous montre comment utiliser Roo pour concevoir l'architecture d'une application.

## Objectif

Apprendre à utiliser Roo pour:
- Analyser les besoins fonctionnels et non-fonctionnels d'un projet
- Concevoir une architecture logicielle adaptée
- Définir les composants et leurs interactions
- Documenter les choix technologiques et leurs justifications

## Instructions

1. Ouvrez le répertoire `workspace` de cette démo
2. Demandez à Roo de vous aider à concevoir l'architecture d'une application de votre choix
3. Précisez le type d'application (web, mobile, desktop, etc.) et ses fonctionnalités principales
4. Laissez Roo vous guider dans la conception de l'architecture et la documentation des choix techniques
5. Explorez les différentes approches architecturales que Roo peut vous proposer

## Exemples de requêtes

- "Aide-moi à concevoir l'architecture d'une application de gestion de tâches avec authentification et partage d'équipe"
- "J'ai besoin de définir l'architecture d'un site e-commerce avec panier, paiement et gestion des stocks"
- "Conçois l'architecture d'une application mobile de suivi fitness avec synchronisation cloud"
- "Aide-moi à choisir les technologies et l'architecture pour un système de gestion de contenu personnalisé"

## Fonctionnalités mises en avant

- **Analyse des besoins**: Identification des exigences fonctionnelles et non-fonctionnelles
- **Conception modulaire**: Organisation en composants et services bien définis
- **Choix technologiques**: Sélection des technologies adaptées aux besoins spécifiques
- **Documentation technique**: Création de diagrammes et documentation claire

Consultez le dossier `ressources` pour des modèles d'architecture et des exemples de diagrammes.

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture).

- **Pour cadrer la demande**, lisez le dialogue proposé dans le guide et formulez la réponse attendue à l’écran.
- **Pour concevoir**, suivez la réattribution d’une tâche dans deux diagrammes de séquence.
- **Pour choisir**, reprenez les diagrammes au moment précis où une écriture peut échouer.

## Parcours principal — Découverte

| Étape | Support | Ce qu'on y apprend | Trace à conserver |
|---|---|---|---|
| Interroger le besoin | [Guide de conception](docs/guide-agent.md) | Distinguer une règle métier d’une contrainte de déploiement. | Deux scénarios acceptés par l’équipe. |
| Dessiner le trajet | [Styles architecturaux](ressources/modeles-architecture.md) | Situer la responsabilité de chaque écriture. | Une séquence par proposition. |
| Mettre le choix à l’épreuve | [Modèles et pratiques de conception](ressources/modeles-architecture.md) | Relier la gestion d’un échec aux garanties promises. | Une décision motivée et ses limites. |

### Une règle que chacun peut vérifier

Pour cet exercice, retenez la règle suivante. Lorsqu’une tâche a changé depuis son ouverture, la personne qui la modifie doit revoir sa décision. L’attribution précédente et la nouvelle doivent rester consultables dans l’historique. Une tentative refusée ne doit jamais y apparaître comme un changement de titulaire.

> Décris la réattribution quand une seule personne intervient, puis quand deux personnes partent de la même version. Donne pour chaque geste ce que l’on voit, ce qui doit être enregistré et ce qui reste à décider. Pose-moi les questions qui changeraient ta proposition.

Faites préciser qui peut réattribuer une tâche, combien de temps conserver l’historique et à quel moment celui-ci doit être visible. Ajoutez une contrainte d’exploitation, par exemple la possibilité pour une petite équipe de livrer l’application en une seule opération.

### Deux dessins pour une même promesse

Essayez d’abord un monolithe modulaire. Un module reçoit la demande et peut enregistrer dans une même transaction le nouveau titulaire et l’entrée d’historique. Sur le dessin, marquez où la version lue est comparée à la version courante. Que se passerait-il si une autre demande pouvait s’intercaler entre cette comparaison et l’écriture ?

Séparez ensuite la gestion des tâches et la consultation de l’historique en deux services. Comment le second apprend-il qu’un changement a eu lieu ? Inscrivez sur chaque flèche la donnée transportée et entourez l’étape à partir de laquelle l’interface annonce une réussite. Si le premier service confirme avant que le second ait reçu la nouvelle, le lecteur peut trouver un historique en retard sur la liste.

## Installation — Préparer le dossier de décision

Créez un répertoire de travail et ouvrez-le dans Roo Code. Copiez-y les deux supports ou donnez à Roo les passages choisis. Un fichier Markdown par scénario et des diagrammes en texte suffisent. Le dossier fournit des modèles pour raisonner sur une application que vous définissez vous-même.

## Approfondissements — Une réponse qui se perd

Imaginez que le changement soit enregistré mais que la réponse se perde. Sur chaque dessin, faites repartir la même demande depuis le navigateur. Quel élément permettrait de reconnaître cette tentative ? Vérifiez que le second envoi ne crée pas une nouvelle attribution et que l’utilisateur peut retrouver le résultat du premier.

Rédigez une courte décision d’architecture. Rappelez la règle de départ, le compromis accepté et le coût de la solution écartée. Si votre choix repose sur la charge attendue, indiquez quelle mesure permettrait de le réexaminer. Un diagramme peut montrer une attente entre deux services. Sa durée reste à mesurer.

## Pour aller plus loin — Recherche

Reprenez la seconde proposition en autorisant un retard d’affichage de l’historique. Préparez une expérience où vous faites varier le délai de livraison des changements et leur ordre d’arrivée. Quelles observations permettraient de distinguer un retard encore acceptable d’une attribution définitivement absente ?

## Ressources — Tous niveaux

- [Questions de cadrage et exemple de réponse](docs/guide-agent.md)
- [Architectures en couches, hexagonale et événementielle, diagrammes et décisions](ressources/modeles-architecture.md)
- [Examiner les conditions d’exécution d’une suite d’actions](../integration-outils/README.md)
