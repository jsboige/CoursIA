# Vision avec Roo — Douze livres ou douze exemplaires ?

[← Conversation](../demo-1-conversation/README.md) · [Découverte de Roo](../README.md) · [Exercices](../taches-demo.md)

Une bibliothèque possède trois exemplaires du même roman. Ils portent le même titre, mais chacun a son code-barres. Quand un lecteur en emprunte un, à quel objet rattacher le prêt ?

Regardez le dessin ci-dessous. Une réponse comme « le diagramme représente la gestion d’une bibliothèque » situe correctement le sujet. Pour retrouver le roman sur la bonne étagère ou savoir quel exemplaire doit revenir, il va falloir lire des caractères beaucoup plus petits. C’est là que la conversation avec un modèle capable de lire des images devient intéressante.

![Diagramme de classes UML de la bibliothèque. Book Item se trouve sous Book, à gauche des deux liens qui le relient à Account.](ressources/uml-class-diagram.webp)

[Ouvrir le diagramme en taille réelle](ressources/uml-class-diagram.webp)

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture).

- **Pour une première lecture**, [joignez l’image](#installation--joindre-le-diagramme) et essayez les questions du [parcours](#parcours-principal--découverte) avant de lire les réponses.
- **Pour vérifier une interprétation**, suivez [les traits du dessin](#approfondissements--un-triangle-et-un-losange) jusque dans le corrigé.
- **Pour transposer la méthode**, choisissez [une autre image](#pour-aller-plus-loin--recherche) et décidez à l’avance quelle affirmation vous pourrez contrôler.

## Parcours principal — Découverte

| Étape | Question à poser | Ce qu'on y apprend |
|---|---|---|
| Reconnaître le document | Quel système le dessin décrit-il et quels indices le montrent ? | Identifier la nature d’une représentation |
| Lire deux cases | Où se trouvent le titre et le code-barres ? | Distinguer une description commune d’un exemplaire particulier |
| Suivre deux traits | Que signifient les nombres près de `borrowed` et `reserved` ? | Lire une relation en partant du bon côté |
| Chercher une limite | Le dessin explique-t-il une recherche trop lente ? | Identifier les informations à recueillir en plus |

### La question initiale

> Je découvre la modélisation d’une bibliothèque. Décris ce document en deux phrases, puis indique les mots du dessin qui t’ont conduit à cette interprétation. Signale les libellés que tu lis mal.

Ouvrez l’original à côté de la conversation. Le nom `Library`, la classe `Catalog` et les relations d’emprunt et de réservation permettent déjà de situer l’exercice. Les rectangles et leurs attributs décrivent un diagramme de classes UML. Les flèches rouges commentent la notation. Les traits noirs relient les éléments du modèle. En confondant les deux couleurs, on pourrait prendre une annotation pédagogique pour une relation entre deux classes.

### Première relance — Où coller l’étiquette ?

> Compare les deux rectangles en haut à gauche. Recopie leur nom et un attribut de chacun. Pour trois exemplaires du même roman, quelle donnée me permettrait de reconnaître celui que je tiens ?

Dans `Book`, vous pouvez lire `title`, `ISBN` et `number of pages`. Juste en dessous, `Book Item` porte entre autres `barcode` et `tag`. Le code-barres est donc un bon candidat pour retrouver cet exemplaire. Examinez toutefois le petit `[0..1]` à côté de `barcode`. Il laisse ouverte la possibilité d’un exemplaire sans code-barres. Que proposeriez-vous alors de vérifier avant d’étiqueter les trois volumes ?

### Deuxième relance — À qui s’applique le nombre douze ?

> Pars d’un seul compte et suis les deux traits horizontaux vers les exemplaires. Recopie le nom de chaque relation et la multiplicité inscrite à l’autre bout. Que peut encore faire un lecteur qui a douze emprunts et deux réservations ?

Du côté de `Book Item`, le dessin indique `0..12` pour `borrowed` et `0..3` pour `reserved`. Pour un compte, ces deux bornes portent sur des exemplaires. Le modèle autorise jusqu’à douze emprunts et trois réservations. Dans notre scénario, une troisième réservation respecterait la multiplicité indiquée. Une treizième ligne d’emprunt dépasserait la limite.

Peut-on en déduire qu’une nouvelle réservation sera acceptée ? Regardez à droite de `Account`. L’énumération `AccountState` comprend les valeurs `Active`, `Frozen` et `Closed`. Le dessin donne les états possibles. Il faudrait consulter les règles de prêt pour savoir ce qu’un compte suspendu peut encore faire.

## Installation — Joindre le diagramme

Utilisez une installation de VS Code avec Roo Code configuré et un modèle qui accepte les images. Dans un dossier d’essai neuf, ouvrez le panneau de conversation, choisissez le mode Ask s’il est disponible et joignez le [fichier WebP](ressources/uml-class-diagram.webp). Selon la version, le sélecteur de fichier, le glisser-déposer ou le collage depuis le presse-papiers peuvent être proposés. Vérifiez la présence de la pièce jointe avant d’envoyer votre question.

Les deux noms de fichier sous `ressources/` désignent la même image WebP de 808 × 665 pixels, y compris celui qui se termine par `.jpg`. Si le client refuse le WebP, faites une véritable conversion dans une copie ou utilisez une capture lisible. Pour agrandir un détail, gardez les deux extrémités du trait dans le cadre.

L’image suffit pour l’exercice. Si un formateur utilise le [script de préparation](../../Scripts/prepare-workspaces.ps1), cherchez-la dans `Roo-Code/workspaces/<identifiant>/01-decouverte/demo-2-vision/ressources/`. Sauvegardez vos notes en dehors de cet espace avant toute réinitialisation. Pour travailler sans modèle de vision, lisez directement le schéma et examinez la réponse conservée dans le corrigé.

## Approfondissements — Un triangle et un losange

Le [corrigé d’analyse](../../Corrections/01-decouverte/demo-2-vision/analyse_image.md) suggère que `Patron` et `Librarian` héritent probablement de `Account`. Comment juger cette hypothèse sans connaître le logiciel de la bibliothèque ?

Commencez par un exemple d’héritage visible. Le trait plein qui part de `Book Item` se termine par un triangle vide pointant vers `Book`. Cherchez maintenant le même symbole entre `Patron` et `Account`. Le trait porte un losange vide du côté de `Patron`, signe d’une agrégation. Quant à `Librarian`, ses flèches en pointillé marquées `«use»` conduisent aux interfaces `Search` et `Manage`. **Aucun des deux héritages supposés n’est dessiné.**

Le corrigé rapporte aussi deux façons d’accéder à l’image, par lecture directe et par affichage dans un navigateur. Les deux peuvent donner accès au même dessin et laisser subsister la même erreur de lecture. En binôme, faites suivre les traits par une personne qui n’a pas encore vu le corrigé. Comparez ensuite les symboles qu’elle a relevés à ceux que cite la réponse.

## Pour aller plus loin — Recherche

Supposons que la recherche d’un livre ralentisse aux heures de pointe. Demandez deux causes possibles et, pour chacune, une mesure qui permettrait de l’écarter. Le diagramme aide à repérer `Search` et `Catalog`. Pour comparer une nouvelle architecture à l’existante, il faudrait encore connaître le trajet réel des requêtes, les temps de réponse et la charge. L’hypothèse d’un cache utile devient ainsi une question à instruire.

Reprenez la [tâche 4](../taches-demo.md) avec un autre document que vous êtes autorisé à partager. Sur une capture de code, confrontez une ligne retranscrite au fichier source. Sur une interface, vérifiez un parcours au clavier. Sur un graphique, relisez l’unité et l’origine de l’axe. Sur un document, retrouvez la phrase qui fixe l’échéance. Masquez les données sensibles avant l’envoi et vérifiez les conditions de conservation du service utilisé.

Gardez votre question initiale, au moins deux relances et une courte évaluation des réponses. Pour chaque affirmation discutée, indiquez où regarder dans l’image et ce qu’il faudrait consulter ailleurs pour lever le doute.

## Ressources — Tous niveaux

- [Guide d’analyse des images](ressources/guide-analyse-images.md) pour le cadrage et les questions propres à chaque type de document.
- [Exemples de questions](../exemples-questions.md) pour adapter le vocabulaire au lecteur.
- [Guide d’animation](docs/guide-agent.md) pour organiser la séance collective en utilisant le diagramme de bibliothèque fourni ici.
- [Orchestration des tâches](../../02-orchestration-taches/README.md) pour passer de l’analyse à un plan de travail.
