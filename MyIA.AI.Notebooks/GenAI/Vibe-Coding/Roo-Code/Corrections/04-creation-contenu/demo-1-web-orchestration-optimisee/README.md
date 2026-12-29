# Demo 1: Création de site web

[← Orchestration dirigée](../demo-1-web-orchestration-dirigee/README.md) · [Retrouver l’énoncé web](../../../04-creation-contenu/demo-1-web/README.md)

Le dossier de démonstration s’ouvre sur une [capture de l’accueil](screenshots/01-hero-desktop.png) annoncée pour un écran de bureau. Affichez les propriétés du fichier. Il mesure 450 pixels de large et 667 de haut. La légende, elle, indique 1 280 sur 800. À quelle largeur faut-il ouvrir la page pour refaire l’essai ?

Le nom d’une capture, la taille du fichier et la largeur de la fenêtre au moment de la prise de vue peuvent donner trois réponses différentes. Ce corrigé vous invite à retrouver les conditions qui permettent de comparer deux rendus. Vous disposez du site d’une entreprise fictive, d’un récit de sa réalisation avec Roo et des pièces qui ont servi à présenter le résultat.

Cette démo vous montre comment utiliser Roo pour concevoir et développer un site web.

## Objectif

Apprendre à utiliser Roo pour:
- Structurer et organiser un site web
- Créer des pages HTML avec un contenu adapté
- Styliser votre site avec CSS
- Ajouter des fonctionnalités interactives avec JavaScript
- Optimiser votre site pour différents appareils

## Instructions

1. Ouvrez le répertoire `workspace` de cette démo
2. Demandez à Roo de vous aider à créer un site web sur un sujet de votre choix
3. Précisez le type de site souhaité (vitrine, portfolio, blog, etc.) et son objectif
4. Laissez Roo vous guider dans la création des différentes pages et fonctionnalités
5. Explorez les différentes possibilités de personnalisation et d'amélioration de votre site

## Exemples de requêtes

- "Aide-moi à créer un site web vitrine pour un restaurant fictif"
- "J'ai besoin d'un portfolio en ligne pour présenter mes projets créatifs"
- "Crée un site web simple pour un événement à venir avec une page d'accueil et un formulaire d'inscription"
- "Aide-moi à développer un blog personnel avec plusieurs catégories d'articles"

## Fonctionnalités mises en avant

- **Structure HTML sémantique**: Organisation logique et accessible du contenu
- **Styles CSS modernes**: Design responsive et esthétique
- **Interactivité JavaScript**: Fonctionnalités dynamiques et expérience utilisateur améliorée
- **Bonnes pratiques web**: Accessibilité, performance et compatibilité multi-navigateurs

Consultez le dossier `ressources` pour des exemples de composants web et des modèles de pages.

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture).

- **Pour explorer**, passez des captures à la page d’accueil et retrouvez une même section sur deux tailles d’écran.
- **Pour expérimenter**, mesurez la largeur de la page et cherchez ce qui oblige le lecteur à la faire défiler horizontalement.
- **Pour conduire une revue**, choisissez une affirmation du rapport de conformité et décrivez l’essai qui permettrait de la vérifier à nouveau.

## Parcours principal — Découverte

| Étape | Support | Ce qu'on y apprend | À conserver |
|---|---|---|---|
| Retrouver la scène | [Présentation des captures](DEMONSTRATION_SCREENSHOTS.md) et [images](screenshots/) | Distinguer une légende, une taille en pixels et un contenu visible. | Le fichier choisi et le détail à retrouver. |
| Changer de largeur | [Page du site](index.html) et [styles](css/style.css) | Suivre la disposition d’une section lorsque ses colonnes se superposent. | La largeur de la fenêtre et celle du document. |
| Essayer une action | [Comportement du formulaire](js/script.js) | Relier la confirmation affichée à ce que le navigateur a transmis. | Le message et les requêtes observées. |
| Rendre compte | [Rapport de conformité](RAPPORT_CONFORMITE.md) | Distinguer ce que l’on peut reproduire des résultats qui exigent un nouvel audit. | Les conditions et les limites de chaque essai. |

### Suivre un visiteur sur la page

Depuis l’accueil, utilisez le menu pour atteindre les services, puis l’expertise technique. La navigation vous déplace entre les sections d’une même page. Comparez le bloc de code à la [vue de bureau](screenshots/03-expertise-desktop.png). Repérez sa position par rapport au texte et aux indicateurs. Réduisez ensuite la fenêtre jusqu’à ce qu’il passe en dessous du texte. Une fois les deux colonnes empilées, la page tient-elle en largeur ?

Lisez aussi le pied de page. Plusieurs liens portent `href="#"`. Ouvrez la console et cliquez sur le premier de ces liens. Dans l’essai sur Chromium, l’adresse reste inchangée et une erreur apparaît. Le gestionnaire de clic empêche la navigation puis transmet le caractère `#` seul à `querySelector`. Pour retrouver une section par son identifiant, que faudrait-il écrire après ce caractère ?

## Installation — Refaire la visite

Ouvrez un terminal dans le dossier contenant `index.html`. Avec Python 3, servez les fichiers localement.

```bash
python -m http.server 8000 --bind 127.0.0.1
```

Rendez-vous sur `http://127.0.0.1:8000/`. Dans les outils de développement, choisissez une largeur de fenêtre en pixels CSS et notez le niveau de zoom. Relevez aussi les polices employées. La feuille de style demande `Inter` sans la télécharger : si cette police manque sur le poste, le navigateur en emploie une autre, et la place qu’occupe une ligne de texte peut changer. Terminez par `Ctrl+C` dans le terminal.

Pour la lecture des captures, un outil qui affiche les dimensions du fichier suffit. Le [guide de déploiement](INSTRUCTIONS_DEPLOIEMENT.md) décrit des étapes supplémentaires pour publier un site. Tout l’atelier peut se faire en local.

## Approfondissements — Une mesure qui résiste au changement d’écran

### Quand la page est plus large que la fenêtre

Après le chargement, ouvrez la console du navigateur et évaluez ces expressions ensemble.

```javascript
({
  fenetre: window.innerWidth,
  document: document.documentElement.scrollWidth,
  exemple: document.querySelector(".code-content pre").scrollWidth
})
```

Dans un essai sous Chromium 148 sur Windows, une fenêtre de 390 pixels donnait un document de 399 pixels. À 480 pixels, le document occupait 480 pixels. Les valeurs sont des points de comparaison. Cherchez d’abord si la différence se produit chez vous.

Examinez la grille `.expertise-content`. Dans un bloc `pre`, le navigateur conserve normalement les sauts de ligne et les espaces du code. Une longue ligne peut donc imposer une largeur minimale à toute la colonne. Dans l’inspecteur, appliquez provisoirement la règle suivante, puis reprenez la mesure.

```css
.code-content pre {
  white-space: pre-wrap;
  overflow-wrap: anywhere;
}
```

Lors de l’essai à 390 pixels, la largeur du document est revenue à 390. Désactivez la règle et vérifiez si le décalage réapparaît. Quel prix payez-vous pour ce gain de place quand une instruction de programme se retrouve coupée sur deux lignes ? Pour conserver le code intact, essayez une colonne `minmax(0, 1fr)` dans la grille mobile et `overflow-x: auto` sur le bloc `pre`. Vérifiez alors où le défilement a lieu.

### Le temps d’attente du formulaire

En bas de page, utilisez des données fictives. Essayez d’abord de valider le formulaire vide, puis complétez les champs requis. Juste avant de cliquer, effacez l’historique de l’onglet Réseau. Le bouton annonce un envoi, puis le site promet une réponse sous vingt-quatre heures.

Dans `submitForm`, le programme attend deux secondes à l’aide de `setTimeout`, affiche le message de réussite et réinitialise les champs. L’essai local n’a déclenché aucune requête d’envoi. Cette distinction change le bilan à présenter. On peut montrer au commanditaire le retour visuel prévu pendant l’attente. La réception du message par son équipe reste à mettre en œuvre.

## Pour aller plus loin — Recherche

Le rapport mentionne des contrôles de performance et d’accessibilité. Les relevés détaillés des outils correspondants ne figurent pas dans ce dossier. Choisissez un parcours court, par exemple atteindre le formulaire au clavier, renseigner un champ incorrect et retrouver l’erreur. Documentez le navigateur, la taille de fenêtre, l’ordre des touches et la position du focus. Donnez ce protocole à une autre personne avec la [capture mobile du formulaire](screenshots/08-contact-mobile.png). Qu’a-t-elle pu déduire de l’image seule ?

Pour comparer les deux modes d’orchestration, gardez la même tâche et le même critère de réussite sur les deux sites. Revenez ensuite aux traces pour chercher quand cette vérification est intervenue. Une comparaison de durée demanderait aussi des consignes et des conditions de départ comparables.

## Ressources — Tous niveaux

- [Guide pour conduire la réalisation](docs/guide-agent.md) et [composants web proposés](ressources/composants-web.md)
- [Résumé de la séance](roo_task_sep-8-2025_1111pm_lecture_Summary.md) et [trace de travail](roo_task_sep-8-2025_1111pm.md)
- [Autre mise en œuvre du formulaire](../demo-1-web-orchestration-dirigee/js/contact.js) dans le corrigé dirigé
