# Création de contenu avec Roo

[← Assistant professionnel](../03-assistant-pro/README.md) · [Roo Code](../README.md) · [Projets avancés →](../05-projets-avances/README.md)

Ce dossier montre comment utiliser Roo Code pour concevoir et développer des contenus personnels ou professionnels. Les deux démonstrations portent sur la création d’un site web et la préparation de publications pour les réseaux sociaux. Les autres ateliers couvrent le marketing, le design graphique, le multimédia et la vérification d’un site existant.

« Faut-il acheter un robot avant de venir ? » La boulangerie du quartier prépare un atelier pour apprendre à faire son premier pain. Quelqu’un vient de poser la question que vous auriez aimé entendre avant de rédiger l’affiche. Vous aviez décrit la croûte dorée, la mie encore tiède et le plaisir de rapporter un pain chez soi. Vous aviez oublié de dire que l’on pétrirait à la main.

Cette précision tient en une ligne sur l’affiche. En vidéo, on peut montrer ce que font les doigts quand la pâte colle. Sur le site, le lecteur voudra peut-être poser à son tour une question. Que se passera-t-il quand il cliquera sur « Envoyer » ?

Dans ce projet fictif, vous allez confier à Roo une partie de la rédaction, de la composition et du développement. Gardez pour vous le rôle du visiteur. **À chaque étape, que pouvez-vous désormais comprendre ou faire ?**

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture).

- **Pour visiter**, partez de la [maquette de boulangerie](site-web-simple/index.html) et suivez [le trajet d’un message](#site-vitrine--vérifier-le-formulaire-de-contact).
- **Pour concevoir**, préparez [une semaine de publications](#démo-2--calendrier-de-publication-sur-les-réseaux-sociaux), puis dessinez la page où vous aimeriez conduire le lecteur.
- **Pour évaluer**, comparez deux mises en œuvre du site ou examinez [ce que les chiffres permettent de choisir](#marketing--comparer-les-résultats-de-deux-annonces).

## Parcours principal — Démos disponibles et ateliers

| # | Démonstration ou atelier | Ce qu'on y apprend | Public | Pour approfondir |
|---|---|---|---|---|
| 01 | [Contenu marketing](contenu-marketing/README.md) | Préciser le public, la promesse et la décision à éclairer. | Découverte | [Préparer une campagne](contenu-marketing/strategie-contenu.md) |
| 02 | [Démonstration sur les réseaux sociaux](demo-2-reseaux-sociaux/README.md) | Faire progresser une idée d’une publication à la suivante. | Découverte | [Modèles de publications](demo-2-reseaux-sociaux/ressources/modeles-publications.md) |
| 03 | [Design graphique](design/README.md) | Donner un ordre de lecture à l’affiche et choisir les couleurs du texte. | Découverte | [Le bouton](#design-et-multimédia--adapter-une-affiche-à-un-écran) |
| 04 | [Multimédia](multimedia/README.md) | Décrire une retouche dont on pourra juger l’effet sur une copie. | Découverte | [La comparaison](#design-et-multimédia--adapter-une-affiche-à-un-écran) |
| 05 | [Site web simple](site-web-simple/README.md) | Suivre une saisie dans une vitrine déjà construite. | Découverte | [Le formulaire](site-web-simple/contact.html) |
| 06 | [Démonstration de création web](demo-1-web/README.md) | Assembler des pages et vérifier leurs interactions au clavier. | Licence | [Comparer les corrigés](#démo-1--comparer-deux-réalisations-du-site-web) |

## Fonctionnalités mises en avant

- **Création structurée.** Organiser les pages d’un site en HTML, définir leur présentation en CSS et vérifier les interactions JavaScript.
- **Adaptation aux formats.** Décliner une campagne selon le public et la plateforme, de la publication courte à la page de destination.
- **Cohérence visuelle et éditoriale.** Conserver une même identité dans les textes, les affiches et les images. Vérifier la lisibilité et le contraste selon le support.
- **Optimisation pour l’engagement.** Choisir l’action attendue et comparer les résultats des publications avec un dénominateur explicite avant de décider laquelle reprendre.

## Approfondissements — Licence et recherche

### Démo 2 — Calendrier de publication sur les réseaux sociaux

Donnez à Roo la fiche de l’atelier. Le matériel est fourni, les débutants sont bienvenus. Le prix et la date restent à confirmer. Les inscriptions sont fermées. Demandez une suite de brouillons avec une contrainte simple.

> Lundi, aide quelqu’un à décider s’il possède le matériel nécessaire. Mercredi, montre en quelques secondes un geste qu’il pourra essayer. Vendredi, réponds aux questions qui restent. Pour chaque publication, indique ce que le lecteur vient d’apprendre et relève toute affirmation qui manque dans ma fiche.

Étalez les images du lundi sur la table. À quel moment découvre-t-on que le robot est facultatif ? Lisez ensuite les sous-titres du mercredi en cachant l’image. Pourriez-vous retrouver le geste ? Revenez enfin aux [modèles de textes](contenu-marketing/modeles-posts.md). Si une formule invite à réserver, écrivez à sa place ce que la boulangerie peut déjà proposer.

### Design et multimédia — Adapter une affiche à un écran

Composez l’affiche « Mon premier pain » à partir des [principes de design](design/principes-design.md). Sur la [palette](design/palette-couleurs.md), essayez le blanc sur le bleu vif `#3498DB` pour un bouton « Découvrir l’atelier ». Le rapport de contraste vaut environ 3,15 à 1. Pour un texte de taille ordinaire, il reste sous les 4,5 à 1 du critère 1.4.3 des WCAG au niveau AA. Gardez le bleu vif dans l’illustration et essayez le marine sous le texte. Relisez le bouton à la largeur d’un téléphone.

Comment juger une modification plus discrète ? L’exercice de retouche propose un portrait indépendant de la campagne. La [description](multimedia/description-image.txt) évoque une version retouchée dont vous ne disposez pas. Sur une copie de l’original, atténuez le fond près de l’épaule. En passant d’une version à l’autre au même grossissement, voyez-vous encore le bord du revers ? Reprenez cette méthode pour décider si vous pouvez alléger une illustration avant de la mettre en ligne.

### Site vitrine — Vérifier le formulaire de contact

La vitrine fournie permet d’essayer le parcours avant de réaliser votre page d’atelier. Sur la page de contact, saisissez des coordonnées fictives et une question assez longue pour passer la validation. Ouvrez la console et l’onglet Réseau du navigateur. Effacez les requêtes déjà affichées, puis validez.

Le [script](site-web-simple/script.js) recopie la saisie dans la console, annonce une réussite et vide les champs. La question reste dans le navigateur. Quelle réponse attendriez-vous de la boutique en lisant la confirmation ? Réécrivez-la pour que le visiteur comprenne qu’il vient de faire un essai.

### Démo 1 — Comparer deux réalisations du site web

Les [composants web](demo-1-web/ressources/composants-web.md) sont des fragments à assembler. Préparez un accueil et une page de contact. Suivez chaque lien du menu et repérez ceux dont la destination reste à créer. À une largeur de 390 pixels, essayez de rejoindre le formulaire avec les seules touches de tabulation et d’entrée. Où se trouve le curseur après une erreur de saisie ? Pouvez-vous retrouver le champ à corriger ?

Faites le même trajet dans le [corrigé dirigé](../Corrections/04-creation-contenu/demo-1-web-orchestration-dirigee/README.md), réparti sur plusieurs pages, puis dans le [corrigé optimisé](../Corrections/04-creation-contenu/demo-1-web-orchestration-optimisee/README.md), qui réunit les sections sur une page. Notez le premier endroit où vos gestes diffèrent.

## Installation — Du brouillon au navigateur

Un éditeur de texte et un navigateur suffisent pour commencer. Gardez les publications hors ligne. Pour ouvrir la vitrine à partir d’une copie locale, suivez les [instructions du site](site-web-simple/README.md). Créez votre propre site dans un dossier vide. Vous pouvez confier les modifications à Roo dans VS Code avec un modèle configuré, puis examiner les différences avant de les accepter.

Pour la retouche, un éditeur à calques permet de travailler localement. Le script Python de l’exercice peut transmettre l’image à un service externe. Vérifiez la destination et les droits sur l’image avant tout essai.

## Pour aller plus loin — Recherche

### Marketing — Comparer les résultats de deux annonces

Supposons les inscriptions désormais ouvertes. Dans l’exercice de marketing, l’annonce sur la cuisson amène douze inscriptions confirmées pour cent vingt visites. Celle sur le pétrissage en amène neuf pour soixante visites. La première remplit davantage de places. La seconde obtient 15 % d’inscriptions par visite, contre 10 % pour la première.

Une personne peut revenir trois fois sur la page, demander le programme puis s’inscrire une fois. Quels événements conserver pour refaire le calcul par visiteur distinct ? Avant de comparer les accroches, précisez aussi comment vous attribuerez cette inscription si la personne a vu les deux annonces.

## Ressources — Tous niveaux

- [Autres propositions de création avec Roo](taches-demo.md)
- [Contraste minimal dans les WCAG 2.2](https://www.w3.org/TR/WCAG22/#contrast-minimum)
- [Préparer une présentation à partir de résultats](../03-assistant-pro/presentations/README.md)
