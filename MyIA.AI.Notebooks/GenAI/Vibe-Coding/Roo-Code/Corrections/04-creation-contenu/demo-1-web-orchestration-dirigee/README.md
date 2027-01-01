# Corrigé : Orchestration Dirigée - Création de Site Web DigitalBoost

[← Énoncé de la démonstration web](../../../04-creation-contenu/demo-1-web/README.md) · [Comparer avec l’orchestration optimisée →](../demo-1-web-orchestration-optimisee/README.md)

Vous venez de remplir le formulaire de contact d’une agence fictive. Le bouton change d’aspect, vous attendez un peu, puis la page vous remercie. Mettez le navigateur hors ligne et recommencez avec les mêmes données : cette fois, le site vous invite à réessayer. Qu’est-ce qui a changé entre les deux demandes, le message écrit ou l’état du navigateur ?

Gardez cette question en tête en ouvrant le site. Elle donne une raison de s’arrêter à un moment précis du travail de Roo, celui où il vous annonce qu’une fonctionnalité est prête. Dans une **orchestration dirigée**, vous choisissez les étapes à lui confier et les observations dont vous aurez besoin pour passer de l’une à la suivante. Ce corrigé permet de refaire le chemin en sens inverse, en partant de ce que voit le visiteur.

## 📋 Vue d'ensemble

Ce corrigé présente un exemple complet d'**orchestration dirigée** : une méthodologie où l'agent Roo est guidé étape par étape dans la création d'un site web professionnel pour l'agence fictive "DigitalBoost".

### 🎯 Objectifs pédagogiques

- Comprendre le processus d'orchestration dirigée avec un agent IA
- Observer la méthodologie itérative de développement web
- Analyser la gestion des problèmes techniques en temps réel
- Étudier l'évolution d'un projet de sa conception à sa finalisation

## 🏗️ Le concept d'orchestration dirigée

L'orchestration dirigée consiste à guider un agent IA dans l'accomplissement d'une tâche complexe en :
1. **Décomposant** le projet en étapes claires
2. **Supervisant** chaque étape avant de passer à la suivante  
3. **Corrigeant** les erreurs au fur et à mesure
4. **Validant** les résultats intermédiaires
5. **Documentant** le processus complet

Cette approche garantit un résultat de qualité tout en conservant une trace complète du processus de création.

## 📁 Structure du projet

```
demo-1-web-orchestration-dirigee/
├── index.html              # Page d'accueil
├── about.html              # Page à propos
├── services.html           # Page services
├── portfolio.html          # Page portfolio
├── contact.html            # Page contact
├── css/
│   └── style.css           # Feuille de style principale
├── js/
│   ├── main.js             # Script principal
│   ├── contact.js          # Gestion du formulaire de contact
│   └── portfolio.js        # Gestion du portfolio
├── images/
│   ├── *.svg               # Collection complète d'icônes et illustrations
│   └── [fichiers SVG]   # Logo, icônes services, clients, etc.
├── README-original.md      # Documentation originale du projet
└── roo_task_sep-8-2025_0641am.md  # Trace complète
```

## 🚀 Fonctionnalités implémentées

### Design et Interface
- **Design responsive** avec CSS Grid et Flexbox
- **Interface moderne** avec animations CSS et JavaScript
- **Palette de couleurs professionnelle** (bleus et oranges)
- **Typography cohérente** avec hiérarchie claire

### Fonctionnalités techniques
- **Navigation fluide** avec animations de scroll
- **Formulaire de contact** avec validation côté navigateur et simulation de l'envoi
- **Portfolio interactif** avec filtrage par catégories
- **Animations au scroll** pour améliorer l'expérience utilisateur
- **Code modulaire** séparé par fonctionnalités

### Contenu
- **5 pages complètes** avec contenu professionnel réaliste
- **Services détaillés** : Marketing Digital, Développement Web, Design UI/UX, etc.
- **Portfolio showcase** avec projets fictifs mais crédibles

Dans [`contact.html`](contact.html), le script [`js/contact.js`](js/contact.js) intercepte la soumission et vérifie les champs. Pour une saisie valide, il simule un délai puis affiche un succès — le message d'erreur ne s'affiche que si le navigateur est hors ligne. **Aucun message n'est transmis à un service de messagerie.** Pour observer la différence entre validation et envoi simulé, soumettez d'abord un formulaire incomplet, puis remplissez les champs obligatoires avec des données fictives. Le message affiché dans le second cas décrit le résultat de la simulation, pas une livraison.

## 📚 Processus d'orchestration observé

### Étapes de développement
1. **Analyse des besoins** - Définition de l'agence et ses services
2. **Architecture** - Planification de la structure du site  
3. **Création HTML** - Structure sémantique des pages
4. **Stylisation CSS** - Design responsive et moderne
5. **Interactivité JS** - Fonctionnalités dynamiques
6. **Optimisation** - Refinement et corrections
7. **Validation** - Tests et ajustements finaux

### Défis techniques rencontrés

#### 1. Gestion des formulaires
- **Problème** : Validation côté client insuffisante
- **Solution** : Implémentation de validations multiples avec feedback visuel
- **Apprentissage** : Importance de l'expérience utilisateur dans les formulaires

#### 2. Performance CSS
- **Problème** : Styles redondants et organisation complexe
- **Solution** : Refactorisation avec méthodologie BEM et optimisation
- **Apprentissage** : Nécessité d'une architecture CSS claire dès le début

#### 3. JavaScript modulaire
- **Problème** : Code monolithique difficile à maintenir
- **Solution** : Séparation en modules spécialisés (main.js, contact.js, portfolio.js)
- **Apprentissage** : Avantages de la modularité pour la maintenance

## 💡 Leçons apprises

### Pour l'orchestration
1. **Planification** : Une architecture claire facilite l'exécution
2. **Itération** : Les corrections en temps réel évitent l'accumulation d'erreurs
3. **Documentation** : La trace complète permet l'analyse a posteriori
4. **Validation** : Chaque étape doit être validée avant de continuer

### Pour le développement web
1. **Mobile-first** : Approche responsive dès le début
2. **Accessibilité** : Importance des attributs ARIA et de la sémantique
3. **Performance** : Optimisation du CSS et JavaScript critique
4. **UX** : Les animations subtiles améliorent l'expérience

## 🔍 Analyse de la trace complète

Le fichier `roo_task_sep-8-2025_0641am.md` contient :
- **Dialogue complet** entre l'utilisateur et l'agent Roo
- **Évolution itérative** du code avec corrections
- **Gestion d'erreurs** en temps réel
- **Processus de décision** documenté à chaque étape
- **Optimisations successives** du code

### Points saillants de la trace
- **Méthodologie structurée** : Chaque demande est analysée avant exécution
- **Gestion d'erreurs proactive** : Corrections immédiates des problèmes détectés
- **Attention aux détails** : Validation du HTML, CSS et JavaScript
- **Évolution progressive** : Du prototype à la solution finale

## 🎯 Utilisation pédagogique

### Pour les étudiants
1. **Étudier la trace** pour comprendre le processus complet
2. **Analyser le code final** pour voir les bonnes pratiques
3. **Reproduire l'exercice** avec d'autres thématiques d'agence
4. **Comprendre l'orchestration** dirigée vs autonome

### Pour les enseignants
1. **Exemple concret** d'orchestration dirigée réussie
2. **Matériel pédagogique** complet avec trace détaillée
3. **Cas d'étude** pour l'analyse des processus de développement
4. **Référence** pour d'autres exercices similaires

## 🛠️ Installation et test

```bash
# Cloner ou télécharger le répertoire
cd demo-1-web-orchestration-dirigee

# Servir localement (Python)
python -m http.server 8000

# Ou avec Node.js
npx serve .

# Accéder via http://localhost:8000
```

## 📊 Métriques du projet

- **Durée totale** : Session de travail complète (plusieurs heures)
- **Fonctionnalités** : Navigation, formulaires, animations, responsive design

## 🔗 Fichiers connexes

- `README-original.md` : Documentation technique originale du projet
- `roo_task_sep-8-2025_0641am.md` : Trace complète de l'orchestration

---

**Note** : Ce corrigé illustre parfaitement l'efficacité de l'orchestration dirigée pour des projets complexes, démontrant comment un guidage structuré peut mener à des résultats professionnels tout en conservant une trace complète du processus créatif et technique.

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture).

- **Pour découvrir**, ouvrez le site et suivez le parcours d’un client depuis la description d’un service jusqu’à la prise de contact.
- **Pour comprendre le code**, retrouvez la condition qui fait apparaître le message de réussite. Quelques notions de JavaScript suffisent.
- **Pour encadrer un atelier**, choisissez un incident dans la synthèse de la séance et rédigez la consigne qui aurait permis de le détecter plus tôt.

## Parcours principal — Découverte

| Étape | Support | Ce qu'on y apprend | Observation à rapporter |
|---|---|---|---|
| Trouver une prestation | [Accueil](index.html), [services](services.html) et [présentation de l’agence](about.html) | Vérifier qu’une promesse de la première page trouve un prolongement dans les suivantes. | Le chemin suivi pour demander un renseignement. |
| Examiner une réalisation | [Portfolio](portfolio.html) et [gestion des projets](js/portfolio.js) | Distinguer le filtrage des cartes et l’accès au détail d’un projet. | Ce que l’on peut effectivement apprendre en ouvrant la fiche. |
| Poser une question | [Contact](contact.html) et [gestion du formulaire](js/contact.js) | Suivre les données entre la saisie et la confirmation. | La ligne qui détermine l’issue de la demande. |
| Revenir sur la séance | [Synthèse de la trace](SYNTHESE_TRACE_EXECUTION.md) | Rapprocher un diagnostic ancien du comportement d’une page aujourd’hui. | Un essai à répéter après correction. |

### Le moment où il faut demander une preuve

Dans le portfolio, filtrez les réalisations par catégorie. Repérez un projet qui reste visible et demandez à en savoir plus. Dans `showProjectModal`, le programme reprend le titre de la carte et annonce que les détails viendront plus tard. Selon que la consigne était de filtrer les projets ou de consulter une étude de cas, vous aurez deux avis différents sur l’état du travail.

Reprenez la même démarche avec le formulaire. Laissez les champs vides, puis renseignez les champs obligatoires avec des données fictives et un message d’au moins dix caractères. Ouvrez l’onglet **Réseau** du navigateur. Une fois la page chargée, videz la liste des requêtes, validez et observez ce qui s’ajoute pendant l’attente.

Dans `submitForm`, le programme lit les valeurs avec `FormData`. Il laisse ensuite passer deux secondes puis interroge `navigator.onLine`. En ligne, le message de réussite s’affiche à chaque essai. L’erreur est réservée au navigateur déclaré hors ligne. Dans les deux cas, **aucune demande ne part vers un service de messagerie**. Après une réussite, le programme réinitialise le formulaire et le masque. Rechargez la page pour recommencer avec les mêmes valeurs. Pour obtenir l’autre message, réglez l’onglet **Réseau** sur « Hors ligne » avant de valider.

Demandez alors à Roo de reprendre son compte rendu.

> Décris séparément la vérification des champs, l’affichage du résultat et la remise de la demande à son destinataire. Pour chaque étape, indique le fichier à lire, le geste à faire dans le navigateur et ce qui reste à construire.

## Installation — Examiner le site localement

Conservez ensemble les pages HTML, [les images](images/), [la feuille de style](css/style.css) et [les scripts](js/). Depuis ce dossier, avec Python 3, lancez le serveur de fichiers sur la boucle locale.

```bash
python -m http.server 8000 --bind 127.0.0.1
```

Ouvrez `http://127.0.0.1:8000/`. Le terminal affiche les demandes de fichiers reçues par le serveur. Comparez-les aux requêtes que voit le navigateur. Les services externes éventuels apparaîtront seulement dans ce dernier. Arrêtez le serveur avec `Ctrl+C` à la fin de la séance.

Vous pouvez mener l’enquête avec un navigateur et un éditeur. Pour demander des modifications à Roo, travaillez sur une copie et gardez la version fournie comme point de comparaison.

## Approfondissements — Du diagnostic à la consigne suivante

### Une feuille de style bien reçue

La [synthèse de la séance](SYNTHESE_TRACE_EXECUTION.md) rapporte un incident instructif. Le navigateur recevait bien la feuille de style. Pourtant, sur un écran large, les en-têtes de certaines pages et le formulaire ne prenaient pas l’aspect attendu. Des règles étaient placées dans une condition `@media (max-width: 768px)`. Leur réception et leur application dépendaient de deux conditions différentes.

Essayez de retrouver les règles actuelles dans l’inspecteur. Choisissez un champ, relevez sa largeur calculée et le sélecteur qui la détermine. Comparez les résultats à 768 puis à 769 pixels de largeur de fenêtre. La trace décrit un état antérieur. Si le défaut a disparu, quelle règle explique le comportement actuel ? Reprenez l’essai sur une autre page pour vérifier le rôle des styles partagés.

### Décider quand poursuivre

Divisez une nouvelle réalisation en étapes courtes. Après le plan, reliez chaque besoin du visiteur à une page. Après le HTML, parcourez les liens au clavier. Une fois les styles en place, revenez sur le même trajet en fenêtre étroite. Au moment d’ajouter le JavaScript, choisissez une action qui doit réussir et une autre qui doit échouer.

Le [rapport d’orchestration](RAPPORT_MISSION_ORCHESTRATION.md) et la [trace de travail](roo_task_sep-8-2025_0641am.md) permettent d’examiner l’ordre des demandes et des corrections. Commencez par [la lecture abrégée](roo_task_sep-8-2025_0641am_lecture_Summary.md) si vous cherchez une intervention précise. Pour chaque correction, retrouvez la première observation qui justifiait de reprendre le travail.

## Pour aller plus loin — Recherche

Appliquez le même test au formulaire du [corrigé voisin](../demo-1-web-orchestration-optimisee/README.md). L’un des sites affiche une erreur lorsque le navigateur est hors ligne, l’autre annonce toujours la réussite. Lequel apporte le plus d’informations sur la réception du message ? Décrivez le test supplémentaire qu’il faudrait effectuer côté destinataire pour pouvoir conclure.

## Ressources — Tous niveaux

- [Notice technique du projet](README-original.md) et [comportements communs aux pages](js/main.js)
- [Rapport final](RAPPORT-MISSION-FINALE.md) et [essais de recherche sémantique](RAPPORT_MISSION_VALIDATION_SEMANTIQUE.md), pour distinguer la facilité à retrouver le projet de son fonctionnement.
- [Un autre formulaire de démonstration, dans une boulangerie](../../../04-creation-contenu/site-web-simple/README.md)
