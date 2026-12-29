# 🌐 Création d'un Site Web Simple avec Roo

[↑ Création de contenu](../README.md) · [Concevoir votre propre site →](../demo-1-web/README.md)

Sur le site de la boulangerie fictive Le Petit Pain, vous voulez commander un gâteau. La page d’accueil vous propose de trouver la boutique. La page de contact vous invite à décrire votre demande. Sous le bouton d’envoi, une note précise que le formulaire sert à la démonstration. Dès que vous validez une saisie complète, la page vous assure pourtant que le message est parti.

Quelle phrase croiriez-vous si vous comptiez sur ce gâteau pour samedi ? Pour le savoir, vous allez suivre une action du visiteur à travers trois langages. Le HTML donne sa place au bouton, le CSS le rend visible dans la page et le JavaScript décide de ce qui se passe quand on l’active.

## Introduction

Ce guide vous montre comment utiliser Roo pour créer rapidement un site web simple mais efficace. Roo peut vous aider à générer du code HTML, CSS et JavaScript de qualité professionnelle, même si vous n'avez pas d'expérience en développement web.

## Avantages d'utiliser Roo pour le développement web

- **Rapidité de développement** : Générez une structure complète en quelques minutes
- **Code de qualité** : Obtenez du code propre, bien commenté et suivant les bonnes pratiques
- **Personnalisation facile** : Adaptez facilement les suggestions à vos besoins spécifiques
- **Apprentissage intégré** : Apprenez les concepts du développement web en même temps
- **Responsive design** : Créez des sites qui s'adaptent à tous les appareils

## Comment procéder

### 1. Définir votre projet

Avant de commencer, définissez clairement :
- L'objectif de votre site
- Le public cible
- Les fonctionnalités essentielles
- La structure des pages
- L'identité visuelle (couleurs, typographie)

Exemple de prompt :
```
Aide-moi à créer un site web simple pour présenter mon portfolio de photographe. 
Je souhaite une page d'accueil avec une galerie de photos, une page "À propos" et un formulaire de contact. 
Je préfère un design minimaliste avec des tons noir, blanc et gris.
```

### 2. Générer la structure HTML

Demandez à Roo de créer la structure HTML de base pour votre site. Précisez :
- Le nombre de pages
- Les éléments principaux (navigation, sections, pied de page)
- Les métadonnées importantes

Exemple de prompt :
```
Génère la structure HTML pour la page d'accueil de mon site de photographie. 
Elle doit inclure une barre de navigation, une section d'en-tête avec mon nom et ma spécialité, 
une galerie de photos organisée en grille, et un pied de page avec mes coordonnées.
```

### 3. Ajouter les styles CSS

Une fois la structure HTML créée, demandez à Roo de générer les styles CSS correspondants :
- Précisez votre palette de couleurs
- Mentionnez vos préférences typographiques
- Indiquez si vous souhaitez des animations ou effets spéciaux
- Demandez un design responsive

Exemple de prompt :
```
Crée les styles CSS pour mon site de photographie. Utilise une palette de couleurs noir (#000), 
blanc (#fff) et gris clair (#f0f0f0). Je souhaite une typographie élégante avec la police 'Montserrat' 
pour les titres et 'Open Sans' pour le texte. Ajoute des transitions douces pour les interactions 
et assure-toi que le design est responsive.
```

### 4. Ajouter des fonctionnalités JavaScript

Pour rendre votre site interactif, demandez à Roo d'ajouter des fonctionnalités JavaScript :
- Animations et transitions
- Validation de formulaires
- Filtres pour galeries
- Carrousels d'images
- Menus déroulants

Exemple de prompt :
```
Ajoute du JavaScript pour créer un système de filtrage dans ma galerie de photos. 
Les visiteurs devraient pouvoir filtrer les images par catégorie (nature, portrait, urbain). 
Ajoute également une fonctionnalité de zoom lorsqu'on clique sur une image.
```

### 5. Tester et améliorer

Une fois les fichiers générés, testez votre site et demandez des améliorations :
- Vérifiez la compatibilité avec différents navigateurs
- Testez la réactivité sur différents appareils
- Optimisez les performances
- Améliorez l'accessibilité

Exemple de prompt :
```
Peux-tu suggérer des améliorations pour optimiser les performances de mon site ? 
Je remarque que les images se chargent lentement et que certaines animations ne sont pas fluides.
```

## Exemples de projets

Voici quelques idées de sites web simples que vous pouvez créer avec Roo :

1. **Portfolio personnel** : Présentez vos compétences et réalisations
2. **Blog minimaliste** : Partagez vos idées et expériences
3. **Site vitrine pour petite entreprise** : Présentez vos produits ou services
4. **Landing page** : Promouvez un événement ou un produit spécifique
5. **CV interactif** : Créez une version web de votre CV

## Ressources complémentaires

Pour améliorer davantage votre site web, vous pouvez demander à Roo de vous aider avec :

- **SEO** : Optimisation pour les moteurs de recherche
- **Accessibilité** : Conformité aux normes WCAG
- **Intégration de services tiers** : Google Analytics, formulaires, etc.
- **Animations avancées** : Effets de parallaxe, transitions de page
- **Optimisation des performances** : Chargement différé, minification

## Conclusion

Avec Roo, créer un site web simple devient accessible à tous, même sans connaissances techniques préalables. Expérimentez avec les fichiers fournis dans ce répertoire (index.html, styles.css, script.js) pour comprendre les bases et personnalisez-les selon vos besoins.

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture).

- **Pour une première visite**, partez de l’accueil et cherchez comment adresser une demande à la boulangerie.
- **Pour apprendre à lire le code**, retrouvez votre message dans les outils du navigateur.
- **Pour modifier le site avec Roo**, choisissez une seule difficulté du parcours et vérifiez ensuite si elle a disparu.

## Parcours principal — Découverte

| Étape | Support | Ce qu'on y apprend | Geste à essayer |
|---|---|---|---|
| Se repérer | [Accueil](index.html) et [histoire de la boutique](about.html) | Distinguer le contenu d’une page des éléments communs de navigation. | Chercher le lien Contact depuis chacune. |
| Changer d’écran | [Styles du site](styles.css) | Retrouver la règle qui remplace la navigation large par un bouton. | Réduire la largeur et ouvrir le menu au clavier. |
| Poser une question | [Page de contact](contact.html) | Lire les obligations de saisie et la note sous le formulaire. | Essayer un message trop court. |
| Comprendre le résultat | [Script commun](script.js) | Suivre la validation et la remise à zéro des champs. | Comparer la page, la console et le réseau. |

### Sur les traces d’un message

Ouvrez les outils de développement sur la page de contact. Dans la console, vous pourrez lire ce que le programme écrit pour la personne qui le développe. L’onglet Réseau vous montrera les requêtes que le navigateur tente d’envoyer.

Remplissez les champs avec des données fictives, par exemple `essai@example.invalid` pour l’adresse. Écrivez « Bonjour » comme message. Cliquez sur « Envoyer le message » et relevez le motif du refus. Retrouvez dans `validateContactForm` la condition qui réclame au moins dix caractères. Remplacez votre texte par « Puis-je commander un gâteau pour samedi ? ». Avant de valider, videz la liste des requêtes.

Dans `initContactForm`, `preventDefault()` interrompt l’envoi habituel du navigateur. Une fois la saisie jugée valide, `console.log` recopie les valeurs dans la console, `showFormMessage` annonce une réussite et `reset()` vide le formulaire. Le navigateur a bien lu la question. Dans l’essai sur Chromium, aucune requête de transmission n’est apparue après le clic.

**Que changer en premier ?** Essayez de remplacer la confirmation par « Démonstration terminée. Votre demande n’a pas été transmise. » Demandez à une personne qui découvre le site si elle pense devoir contacter la boutique autrement. Le libellé du bouton l’avait-il déjà conduite à une autre conclusion ?

## Installation — Ouvrir la boutique en local

Copiez ce répertoire en conservant les pages et les fichiers `styles.css` et `script.js` au même niveau. Depuis la copie, lancez avec Python 3 un serveur de fichiers accessible sur votre machine.

```bash
python -m http.server 8000 --bind 127.0.0.1
```

Ouvrez `http://127.0.0.1:8000/index.html`. Arrêtez le serveur avec `Ctrl+C` après la visite. Des polices et des icônes proviennent de services externes. Si vous êtes hors ligne, vérifiez que les liens restent compréhensibles quand ces ressources manquent. La carte et les emplacements réservés aux illustrations font partie de la maquette.

## Approfondissements — Le menu que l’on entend

Réduisez la fenêtre à 390 pixels de large. Sur l’accueil, cherchez le bouton du menu avec la touche de tabulation, puis appuyez sur Entrée. Dans l’inspecteur, observez à la fois le bouton `menu-toggle` et la liste de liens. Quand la liste prend la classe `active`, l’attribut `aria-expanded` du bouton passe à `true`. Une seconde pression le ramène à `false`.

L’état est donc disponible pour un outil de lecture. Et le nom du bouton ? Dans un essai sur Chromium sans les ressources externes, l’arbre d’accessibilité indiquait simplement un bouton, sans nom. Icônes chargées, le nom relevé était `U+F0C9`, le caractère que la police d’icônes place dans le bouton. Ouvrez [le HTML](index.html) et cherchez le texte qu’un lecteur d’écran pourrait annoncer.

> Sur une copie du site, donne au bouton de navigation le nom accessible « Menu principal ». Garde le comportement au clavier et l’annonce de l’état ouvert ou fermé. Indique les pages à modifier et propose une vérification qui ne dépende pas de la présence de l’icône.

Testez la proposition sur l’accueil, la présentation et la page de contact. Notez le nom annoncé, l’état et le prochain lien atteint par tabulation. Le fait qu’un menu s’ouvre ne dit pas encore si l’on peut atteindre facilement ses liens.

## Pour aller plus loin — Recherche

Transformez la vitrine en portfolio de photographe. Conservez le menu et remplacez les produits par des séries d’images. Avant d’ajouter un filtre, choisissez ce qui doit rester visible si le visiteur ne peut pas utiliser la souris. Comparez votre choix au [portfolio du corrigé dirigé](../../Corrections/04-creation-contenu/demo-1-web-orchestration-dirigee/portfolio.html).

À quel moment faut-il quitter le cadre d’un site statique ? Dessinez le trajet d’une véritable demande de devis jusqu’à sa réception. Indiquez à quel endroit vous pourriez confirmer au visiteur que son message a été reçu, puis ce que vous lui proposeriez si le service restait indisponible.

## Ressources — Tous niveaux

- [Exemples de navigation et de formulaires](../demo-1-web/ressources/composants-web.md)
- [Contraste et composition d’un bouton](../design/README.md)
- [Un corrigé où le formulaire peut aussi simuler une erreur](../../Corrections/04-creation-contenu/demo-1-web-orchestration-dirigee/README.md)
