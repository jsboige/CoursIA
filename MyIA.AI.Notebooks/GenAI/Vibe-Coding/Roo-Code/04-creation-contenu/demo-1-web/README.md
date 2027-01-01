# Demo 1: Création de site web

[↑ Création de contenu](../README.md) · [Un site à explorer](../site-web-simple/README.md) · [Préparer les publications →](../demo-2-reseaux-sociaux/README.md)

Une personne arrive sur votre site depuis son téléphone. Elle a entendu parler d’un atelier de fabrication du pain. Elle veut savoir si elle peut venir sans matériel et à qui poser une question. Vous avez quelques secondes pour lui montrer où chercher.

Quelle page allez-vous demander à Roo de construire en premier ? Essayez de répondre en dessinant le trajet de cette personne. Vous aurez déjà de quoi décider quels liens conserver, comment nommer les rubriques et à quel moment interrompre la génération pour ouvrir le site dans un navigateur.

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

- **Pour débuter**, construisez un accueil et une page de contact. Vous pouvez commencer avec un éditeur et un navigateur.
- **Pour apprendre à guider Roo**, arrêtez-vous après chaque étape du parcours et vérifiez ce que le visiteur peut déjà faire.
- **Pour comparer les solutions**, soumettez les sites des corrigés aux mêmes gestes que votre propre réalisation.

## Parcours principal — Découverte

| Étape | Support | Ce qu'on y apprend | Essai de passage |
|---|---|---|---|
| Décrire une visite | [Guide de cadrage](docs/guide-agent.md) | Choisir un public et une tâche réalisable. | Une autre personne sait dire où la visite doit aboutir. |
| Construire les pages | [Composants et modèles HTML](ressources/composants-web.md) | Relier la navigation, le contenu principal et un formulaire. | On peut aller au contact et revenir à l’accueil. |
| Adapter la mise en page | [Exemple de boulangerie](../site-web-simple/index.html) et [styles associés](../site-web-simple/styles.css) | Retrouver les règles qui réorganisent le menu et les cartes. | Le trajet reste possible en fenêtre étroite. |
| Ajouter une interaction | [Exemple de JavaScript](../site-web-simple/script.js) | Lire l’état d’un bouton et les conditions de validation d’un champ. | Le visiteur comprend le résultat de son action. |

### Une première commande assez petite pour être vérifiée

Choisissez les faits de votre scénario. Ici, l’atelier s’adresse aux débutants, le matériel est fourni et l’inscription n’est pas encore ouverte. Faites une première demande qui laisse à Roo la possibilité de proposer un plan et à vous celle de le corriger.

> Dessine le trajet d’une personne qui cherche la liste du matériel puis souhaite poser une question. Propose les titres et les liens de deux pages, `index.html` et `contact.html`. Sur la seconde, prévois un essai du formulaire avec des données fictives. L’utilisateur doit savoir avant de cliquer que sa question restera sur son appareil.

Dessinez les liens dans les deux sens. Si Roo propose une page « Services », donnez-lui une fonction dans ce trajet ou retirez le lien. Dans le [recueil de composants](ressources/composants-web.md), la barre de navigation contient déjà une adresse `services.html`. La copier telle quelle vous engagerait à fournir une page supplémentaire.

### Passer du modèle au site

Le recueil contient des fragments de navigation, une grille de cartes, un formulaire et des exemples de pages entières. Ces extraits font référence à des images, à des styles et à des scripts. Créez dans votre projet les fichiers dont vous avez besoin et comparez leur emplacement aux chemins écrits dans le HTML.

Demandez à Roo de commencer par les titres, le texte et les liens. Ouvrez la première page avant d’ajouter les styles. Vous devez pouvoir retrouver la réponse à la question sur le matériel et rejoindre le formulaire. Ajoutez ensuite une feuille de style. Quand le menu se replie, comment le visiteur reconnaît-il le bouton qui le remplace ?

## Installation — Un répertoire pour votre réalisation

Créez un répertoire vide et ouvrez-le comme espace de travail dans votre éditeur avec Roo Code. Gardez les ressources de la démonstration ouvertes à côté. Une fois les deux pages créées, vous pouvez les servir depuis le répertoire de votre projet avec Python 3.

```bash
python -m http.server 8000 --bind 127.0.0.1
```

Ouvrez `http://127.0.0.1:8000/index.html`. Surveillez le terminal pour repérer les chemins absents. Utilisez `Ctrl+C` pour arrêter le serveur. Il fournit les fichiers statiques. La collecte de messages demanderait un service supplémentaire.

## Approfondissements — Trois gestes avant de montrer la page

**Parcourir au clavier.** Depuis l’accueil, atteignez le lien de contact par tabulation. Vérifiez que vous voyez toujours où se trouve le focus et que le bouton du menu possède un nom accessible. Après ouverture, quel lien atteint la prochaine pression sur la touche de tabulation ?

**Réduire la largeur.** Reprenez le parcours à 390 pixels de large. Si la page déborde, cherchez l’élément qui impose sa largeur. Un exemple de code ou un long libellé suffit parfois à élargir toute une grille. Demandez à Roo de vous montrer la règle responsable avant de masquer ce qui dépasse.

**Essayer le formulaire.** Soumettez une fois des champs vides, puis une saisie fictive complète. Avant chaque essai, attendez la fin du chargement et videz le relevé de l’onglet Réseau. Observez les requêtes qui apparaissent après le clic. Le résultat annoncé doit rester cohérent avec le comportement observé. Sur une maquette, « Saisie vérifiée, aucun message transmis » apprend davantage au visiteur qu’une promesse de réponse.

Notez pour chaque essai le geste, le résultat attendu, le résultat obtenu et le fichier à revoir. Confiez ensuite le site à une personne qui n’a pas lu votre demande initiale.

## Pour aller plus loin — Recherche

Le [corrigé en orchestration dirigée](../../Corrections/04-creation-contenu/demo-1-web-orchestration-dirigee/README.md) répartit la visite entre plusieurs pages. Le [corrigé en orchestration optimisée](../../Corrections/04-creation-contenu/demo-1-web-orchestration-optimisee/README.md) présente les rubriques dans une seule page. Sur chaque site, rejoignez le contact depuis l’accueil et essayez de retrouver la rubrique précédente. Quelles informations l’adresse du navigateur conserve-t-elle sur votre trajet ?

Refaites l’exercice pour un portfolio où il faut revenir à une sélection de photographies ou pour un blog où l’on souhaite retrouver un article. Quel état faudrait-il alors conserver dans le lien que le lecteur enregistre ?

## Ressources — Tous niveaux

- [Composer une page et choisir des couleurs lisibles](../design/README.md)
- [Préparer une image pour le Web](../multimedia/instructions-traitement.md)
- [Décrire l’action attendue après un clic](../contenu-marketing/README.md)
