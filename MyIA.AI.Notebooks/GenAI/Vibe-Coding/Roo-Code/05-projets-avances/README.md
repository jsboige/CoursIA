# Projets avancés avec Roo

Bienvenue dans la section dédiée aux projets avancés avec Roo. Cette thématique vous permettra de découvrir comment Roo peut vous accompagner dans la réalisation de projets complexes nécessitant une expertise technique approfondie.

## Démos disponibles

### [Demo 1: Conception d'architecture](./demo-1-architecture/README.md)
Découvrez comment Roo peut vous aider à concevoir l'architecture d'une application, en définissant les composants, les interactions et les choix technologiques adaptés à vos besoins.

### [Demo 2: Documentation technique](./demo-2-documentation/README.md)
Explorez les capacités de Roo pour créer une documentation technique complète et structurée, facilitant la compréhension et la maintenance de vos projets.

## Fonctionnalités mises en avant

- **Conception structurée** : Élaboration méthodique d'architectures logicielles adaptées aux besoins
- **Documentation claire** : Création de documentations techniques précises et accessibles
- **Approche systématique** : Décomposition de problèmes complexes en éléments gérables
- **Vision globale** : Maintien de la cohérence à travers les différentes parties d'un projet

Pour commencer, choisissez l'une des démos ci-dessus et suivez les instructions détaillées.

## Parcours guidé : deux fois 42 %

Sur votre bureau, un rapport technique et une synthèse de recherche. Deux équipes ont travaillé sur des sujets très différents. L’une compare les performances de deux versions d’un logiciel, l’autre étudie le temps que mettent les organisations à détecter une intrusion. Toutes deux annoncent une baisse de 42 %.

Vous demandez à Roo de préparer une diapositive avec les deux résultats. En bas de page, vous aimeriez ajouter « Calculs vérifiés ». Ouvrez les documents. Au bout de quelques minutes, vous aurez probablement envie de déplacer cette mention sous une seule des deux colonnes.

Quel travail reste-t-il à faire dans l’autre colonne ? Et si la diapositive devait être produite chaque semaine, comment lui éviter de porter cette mention le jour où une source manquerait ? Ces projets vous invitent à **concevoir la vérification en même temps que le résultat**. Vous irez du chiffre que l’on peut retrouver à la décision qu’une application doit savoir suspendre.

### Parcours principal — De la découverte à l’expérimentation

| # | Notebook ou série | Ce qu'on y apprend | Public | Pour approfondir |
|---|---|---|---|---|
| 01 | [Analyse de documents](analyse-documents/README.md) | Remonter d’un pourcentage aux en-têtes et aux unités du tableau. | Découverte | [Retrouver la mesure](#la-légende-de-la-diapositive) |
| 02 | [Assistant de recherche](assistant-recherche/README.md) | Distinguer une publication, un cas étudié et une observation. | Licence | [Organiser la recherche](assistant-recherche/methodologie-recherche.md) |
| 03 | [Conception d’architecture](demo-1-architecture/README.md) | Situer sur un diagramme le moment où un changement devient effectif. | Licence | [Deux écritures concurrentes](#deux-personnes-devant-la-même-tâche) |
| 04 | [Documentation technique](demo-2-documentation/README.md) | Rendre une règle compréhensible pour la personne qui en subit les conséquences. | Découverte | [Choisir un gabarit](demo-2-documentation/ressources/modeles-documentation.md) |
| 05 | [Automatisation](automatisation/README.md) | Comparer les pièces que produit un script et préciser ce qu’elles doivent avoir en commun. | Licence | [La durée du rendez-vous](#le-jour-où-lhoraire-change) |
| 06 | [Intégration d’outils](integration-outils/README.md) | Décider si la réponse d’un outil suffit pour autoriser l’étape suivante. | Licence | [Le moment du contrôle](#quand-faut-il-sarrêter) |

### Approfondissements — Licence et recherche

#### La légende de la diapositive

Dans la section 3.1.1 du rapport, une première table détaille les opérations de lecture et d’écriture. Laissez de côté la médiane des lectures. Dans le tableau suivant, la latence moyenne passe de 11,2 ms pour la version 3.1 à 6,5 ms pour la version 3.2. Divisez les 4,7 ms gagnées par les 11,2 ms de départ. Vous retrouvez 41,96 %, soit les 42 % du résumé après arrondi. Le calcul tient sur la diapositive. Quelle expérience faudrait-il reproduire pour vérifier aussi les mesures de départ ?

Dans la synthèse, le décompte des sources se laisse reconstituer. La dernière section range neuf sources dans la catégorie « études de cas ». La section 2.2 fait intervenir vingt-huit cas. Une publication peut décrire plusieurs déploiements, un même déploiement figurer dans plusieurs publications. Il manque la correspondance entre les deux, les durées observées et la manière dont elles ont été pondérées.

> Prépare les légendes de mes deux colonnes. Pour chacune, indique ce qui a diminué, la comparaison effectuée et le calcul que tu as pu refaire à partir des passages fournis. S’il manque une pièce, rédige la question à poser à l’équipe.

Reprenez la recommandation de mise en production à la fin du résumé du rapport. Elle renvoie à une section 3.7 que vous chercherez en vain. Si l’auteur confirme demain qu’il voulait citer la section 3.3, aurez-vous pour autant la preuve que les problèmes relevés ont été résolus ?

#### Deux personnes devant la même tâche

Confiez maintenant à deux collègues la vérification de la diapositive. Chacun ouvre la même tâche, choisit une personne différente pour la reprendre et enregistre son choix. Décidez qu’une attribution effectuée depuis une version périmée doit être réexaminée. Qu’allez-vous dire à la personne dont le changement vient d’être refusé ?

Avec les [modèles d’architecture](demo-1-architecture/ressources/modeles-architecture.md), dessinez deux solutions. Dans l’une, l’attribution et son historique sont enregistrés ensemble. Dans l’autre, un service distinct tient l’historique à jour. Faites lire la liste des tâches puis l’historique juste après la première confirmation. Les deux écrans peuvent-ils donner des noms différents ?

Échangez les dessins et les modes d’emploi. Si le guide conseille de répéter immédiatement l’action, montrez sur le dessin comment la personne découvrira qu’un collègue a déjà changé l’attribution. Corrigez la première phrase qui risque de lui faire perdre cette information.

#### Le jour où l’horaire change

Dans l’exercice d’automatisation, les pièces d’une conférence fictive ont été conservées. De l’accueil à la fin du cocktail, l’invitation couvre dix heures et demie. Le fichier de calendrier en réserve dix. Quel renseignement faut-il demander avant de convertir les heures ? Quelle différence persistera si vous appliquez le même décalage aux deux bornes ?

Avancez maintenant l’accueil d’un quart d’heure sur le papier. Laissez la fin du cocktail inchangée. Faites énumérer à Roo les documents à reprendre et la nouvelle durée attendue. Un contrôle qui se contenterait de vérifier la présence de chaque fichier remarquerait-il cet oubli ?

#### Quand faut-il s’arrêter

Dans les [exemples d’intégration](integration-outils/exemples-integration.md), une veille transmet les adresses trouvées à un outil de conversion en Markdown. Donnez-lui sur papier une page dont le titre est prometteur et le texte vide. Gardez sa référence pour une nouvelle tentative. Barrez les phrases du bulletin qui n’avaient que cette page pour source.

Dans les [bonnes pratiques](integration-outils/bonnes-pratiques.md), recherchez `step.execute` et `step.condition`. Lisez-les dans leur ordre d’apparition. À quel moment l’appel de déploiement peut-il déjà avoir eu lieu ? Remplacez-le sur votre dessin par un compteur. Quand les résultats des tests manquent ou signalent un échec, ce compteur doit rester à zéro.

### Installation — Choisir un terrain d’essai

Pour la lecture croisée, un éditeur Markdown et une calculatrice suffisent. Pour travailler avec Roo Code, ouvrez un dossier de travail séparé et copiez-y seulement les documents utiles. Les démonstrations de conception fournissent des guides et des modèles. Vous dessinerez vous-même l’application et ses écrans.

Gardez les documents de la conférence intacts. Le générateur peut remplacer le contenu de son répertoire de sortie. Les exemples d’intégration supposent des outils et des fonctions supplémentaires. Vous pouvez jouer leurs réponses à la main, sans connecter de service ni lancer de déploiement.

### Pour aller plus loin — Recherche

Reprenez les deux colonnes du début. Déplacez le tableau de performances dans une annexe, changez son titre et donnez à un autre groupe la même question. Fournissez à certains lecteurs le numéro de section seul, aux autres les noms des versions, la grandeur et l’unité. Relevez les valeurs retrouvées et les erreurs d’attribution. Quel renseignement conserveriez-vous si la prochaine édition changeait aussi les unités ?

### Ressources

- [Sujets de projets à adapter à votre équipe](taches-demo.md)
- [Guide d’analyse et de validation documentaire](analyse-documents/guide-analyse.md)
- [Préparer une présentation pour un comité](../03-assistant-pro/presentations/README.md)

> **Note sur l'intégration**: Ce projet fait partie d'un dépôt plus large. Pour plus d'informations sur l'intégration, consultez le fichier [README.md](../README.md) à la racine du sous-dossier.
