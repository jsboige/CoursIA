# Démos Roo - Mini-ateliers guidés

Bienvenue dans le répertoire des mini-ateliers (`demos`) pour le framework Roo. Ces démos sont conçues pour vous guider à travers les fonctionnalités de base de Roo et vous aider à démarrer rapidement.

---

### Gestion des environnements de travail (Workspaces)

Pour une expérience d'apprentissage optimale, nous utilisons un système de workspaces personnalisés. Chaque participant doit créer son propre environnement de travail.

#### 1. Préparer votre environnement

Pour créer votre environnement personnel, ouvrez un terminal à la racine de `Roo-Code/` et exécutez le script suivant en remplaçant `"VotreNom"` par votre nom d'utilisateur ou un identifiant unique :

```powershell
# Windows
./Scripts/prepare-workspaces.ps1 -UserName "VotreNom"
```

```bash
# Linux / macOS
./Scripts/prepare-workspaces.sh --user-name "VotreNom"
```

Ce script va créer un répertoire `workspaces/VotreNom` dans ce dossier, contenant une copie des ressources nécessaires pour chaque démo. Vous travaillerez directement dans ces répertoires personnalisés.

#### 2. Nettoyer votre environnement

Une fois que vous avez terminé vos démos, vous pouvez nettoyer votre environnement de travail :

*   **Pour supprimer uniquement votre workspace personnel :**

    ```powershell
    # Windows
    ./Scripts/clean-workspaces.ps1 -UserName "VotreNom"
    ```

    ```bash
    # Linux / macOS
    ./Scripts/clean-workspaces.sh --user-name "VotreNom"
    ```

*   **Pour supprimer tous les workspaces (utilisez avec précaution) :**

    ```powershell
    # Windows
    ./Scripts/clean-workspaces.ps1
    ```

    ```bash
    # Linux / macOS
    ./Scripts/clean-workspaces.sh
    ```

    Cette commande demandera une confirmation avant de supprimer tous les répertoires d'utilisateurs sous `Roo-Code/workspaces`.

---

### Accéder aux Démos

Une fois votre environnement préparé, naviguez dans votre répertoire personnel (par exemple, `Roo-Code/workspaces/VotreNom`) et suivez les instructions spécifiques de chaque démo.

Pour un parcours d'apprentissage complet et des informations détaillées, veuillez consulter le document principal : [`docs/ROO-GUIDED-PATH.md`](docs/ROO-GUIDED-PATH.md)

## Parcours guidé : à quoi reconnaît-on un travail terminé ?

Sur une diapositive, vous avez inscrit **71 500 €**. Avant la réunion, vous demandez à votre binôme de refaire le calcul. Il vous envoie le même montant, à l’euro près. Vous vous apprêtez à le remercier quand vous lisez la fin de son message. « J’ai pris les deux valeurs du milieu. »

Vous aviez fait une addition.

Le hasard a voulu que deux fichiers de ces ateliers donnent le même nombre à deux questions différentes. Avec Roo Code, un assistant intégré à l’éditeur VS Code, vous pouvez ouvrir ces fichiers, faire écrire le calcul, préparer les diapositives et confier la relecture à un autre agent. À quel moment de ce travail auriez-vous découvert que vous ne parliez plus de la même chose ?

C’est le fil de ces ateliers. À mesure que vous déléguez une part plus grande du travail, vous apprenez à choisir ce qu’il faut encore pouvoir observer vous-même. Une phrase dans un document, une ligne dans un tableau ou un geste dans un navigateur peuvent suffire. Encore faut-il savoir où regarder, et quel résultat vous ferait changer d’avis.

### Parcours principal — De la découverte à l’expérimentation

| # | Notebook ou série | Ce qu'on y apprend | Public | Pour approfondir |
|---|---|---|---|---|
| 01 | [Découverte](01-decouverte/README.md) | Reconnaître la question à poser au voyageur ou la règle à chercher en dehors d’un diagramme. | Découverte | [Préparer le premier échange](docs/README.md) |
| 02 | [Orchestration de tâches](02-orchestration-taches/README.md) | Transmettre d’une étape à la suivante les conditions d’une décision. | Découverte | [Réserver la salle](#une-décision-qui-voyage) |
| 03 | [Assistant professionnel](03-assistant-pro/README.md) | Garder le sens d’un calcul en passant du tableur à la présentation puis au compte rendu. | Découverte | [Refaire les calculs](#deux-chemins-vers-le-même-montant) |
| 04 | [Création de contenu](04-creation-contenu/README.md) | Relire une annonce à travers ce que le visiteur peut effectivement faire sur le site. | Découverte | [Suivre le message](#derrière-le-bouton) |
| 05 | [Projets avancés](05-projets-avances/README.md) | Construire une application, une étude ou une automatisation en prévoyant comment en vérifier les résultats. | Licence | [Quand interrompre le travail](#une-décision-qui-voyage) |

### Approfondissements — Licence et recherche

#### Deux chemins vers le même montant

Donnez au premier groupe le [fichier mensuel](03-assistant-pro/analyse-donnees/exemple-dataset.csv). Pour comparer janvier et février 2024, il retient l’électronique et le mobilier dans le Nord, le Sud, l’Est et l’Ouest. La somme de janvier vaut 71 500 €. Celle de février atteint 74 800 €. Les deux mois couvrent ainsi les mêmes couples de régions et de catégories.

Le second groupe reçoit le [fichier trimestriel](Corrections/03-assistant-pro/demo-1-analyse/ressources/exemple-donnees-ventes.csv). Une ligne porte sur un produit vendu dans une région pendant un trimestre. Rangez les montants de la colonne `Ventes` par ordre croissant. Au milieu, vous trouvez 70 000 € et 73 000 €. Leur moyenne donne la médiane de la série, soit 71 500 €.

Demandez maintenant à chaque groupe de rédiger un titre qui interdise de confondre les deux résultats. Échangez les titres. Pourriez-vous retrouver le bon fichier, les lignes retenues et l’opération à effectuer ? Le [corrigé de l’analyse](Corrections/03-assistant-pro/demo-1-analyse/README.md) propose un autre piège. On peut y retrouver le meilleur trimestre. Quelle colonne manque pour désigner le meilleur mois ?

#### Une décision qui voyage

Dans le budget de la conférence, vous dégagez un excédent de 27 000 € si tous les partenariats envisagés se concrétisent. Si vous ne retenez que les partenariats confirmés et gardez les autres postes inchangés, il manque 8 000 €. La personne chargée de la salle doit surtout savoir jusqu’à quand elle peut annuler la réservation. Que lui transmettriez-vous si vous n’aviez droit qu’à une ligne ?

Poursuivez avec un autre événement, la [conférence fictive produite par un script](05-projets-avances/automatisation/README.md). L’invitation et le rendez-vous du calendrier diffèrent d’une demi-heure en durée. Le programme a pourtant écrit les deux fichiers. Avant d’autoriser une diffusion, faites préciser à Roo ce que le calendrier doit couvrir, de l’accueil à la fin du cocktail. Qui pourra confirmer ce choix ?

Ces deux séances se prêtent à une même répartition du travail. Une personne prépare la décision, une autre rédige le document qui en découle, une troisième tente d’y retrouver la condition qui autorisait à poursuivre. Recommencez en confiant la rédaction à Roo. À quelle étape la condition risque-t-elle de disparaître ?

#### Derrière le bouton

Dans la vitrine de la boulangerie, un visiteur écrit un message et reçoit une confirmation. La boutique a-t-elle reçu sa question ? Essayez ensuite les sites de deux entreprises fictives. Gardez les mêmes données de saisie et ouvrez l’onglet Réseau du navigateur juste avant de valider.

| Corrigé à examiner | Ce que voit le visiteur | Ce qui explique le résultat |
|---|---|---|
| [Orchestration dirigée](Corrections/04-creation-contenu/demo-1-web-orchestration-dirigee/README.md) | Le formulaire annonce tantôt une réussite, tantôt une erreur. | Après une attente, le navigateur tire au hasard l’issue de la simulation. |
| [Orchestration optimisée](Corrections/04-creation-contenu/demo-1-web-orchestration-optimisee/README.md) | La page promet une réponse sous vingt-quatre heures. | Un temporisateur déclenche la confirmation après validation. |

Les deux sites permettent de discuter le retour visuel que l’on voudrait donner au visiteur. Pour attester la remise du message, il faudrait aussi pouvoir observer sa réception. Revenez aux traces de travail conservées dans chaque corrigé. À quel moment auriez-vous demandé cet essai ?

#### Un mot dans un dossier

« J’ai écrit les requêtes de l’observatoire. » Dans une mission qui exige SQL, cette phrase donne envie d’en savoir plus. Vous allez voir ce que devient le mot SQL quand il passe d’une exigence à un score, d’un ensemble d’offres à un indicateur, puis d’une fiche à un texte destiné à être lu par un client.

| Atelier | Travail à essayer sur données fictives | Question à reprendre avec le corrigé |
|---|---|---|
| [Comparer une mission et des CV](ateliers-avances/01-matching-cv/README.md) | Ajoutez « en SQL » dans l’expérience du profil en laissant intacte sa liste de compétences. | [Pourquoi le score lexical reste-t-il identique ?](Corrections/ateliers-avances/01-matching-cv/README.md) |
| [Lire le marché](ateliers-avances/02-analyse-marche/README.md) | Comptez les mentions de chaque compétence, puis les offres qui la demandent. | [Comment le découpage d’une cellule fait-il réapparaître Java ?](Corrections/ateliers-avances/02-analyse-marche/README.md) |
| [Rédiger un dossier de compétences](ateliers-avances/03-generation-dc/README.md) | Reliez chaque précision du dossier à un extrait du profil. | [Comment six demandes peuvent-elles aboutir à quatre noms de fichier ?](Corrections/ateliers-avances/03-generation-dc/README.md) |

Au terme de ces exercices, reprenez la phrase de l’observatoire. Si vous ajoutez le langage employé, pouvez-vous aussi écrire que la personne a conçu seule les requêtes ? Le profil documente une expérience. La mission décrit un besoin. Le rapprochement des deux sert ici à préparer de meilleures questions.

### Installation — Choisir ce que vous confiez à Roo

Un éditeur de texte et un tableur suffisent pour commencer l’enquête sur les ventes. Pour dialoguer avec Roo, consultez le [guide d’installation](docs/INSTALLATION-ROO.md), ouvrez un dossier d’essai neuf dans VS Code et vérifiez le modèle et les opérations autorisées. Commencez par une copie des seules pièces utiles. Le travail sur image demande un modèle qui accepte les images. Les outils de recherche et les serveurs MCP se configurent séparément.

Pour les ateliers métier, partez des fiches fictives des énoncés. Avant d’utiliser un service de recherche par similarité ou de génération de texte, vérifiez quels champs lui seront transmis. Gardez les documents personnels et les clés d’accès hors de l’essai.

**Pour préparer une séance collective**, relisez le [script de préparation](Scripts/prepare-workspaces.ps1) avant d’utiliser `-UserName`. Il crée les espaces sous `Roo-Code/workspaces/` et peut remplacer des travaux associés au même identifiant. Le [script de nettoyage](Scripts/clean-workspaces.ps1) vise `Roo-Code/Scripts/workspaces/`. Le [script de sauvegarde](Scripts/save-workspace.ps1) y cherche aussi ses sources. Il copie les fichiers sous `Vibe-Coding/corriges/demo-roo-code/` et supprime le dossier de destination s’il existe déjà. Vérifiez le chemin réel et conservez une copie indépendante avant toute réinitialisation. La [note de migration](docs/MIGRATION.md) aide à reconnaître les anciens chemins dans les exemples.

### Pour aller plus loin — Recherche

Dans l’expérience des ventes, donnez à un groupe la consigne « Vérifie le montant de 71 500 € ». Demandez à un autre de retrouver la valeur à partir de la seule question de départ, sans lui indiquer le montant attendu. Fournissez les deux fichiers à chacun.

Conservez les étapes suivies, puis modifiez une vente de janvier dans une copie du fichier mensuel, par exemple celle du mobilier dans le Nord. La médiane de l’autre fichier restera la même. Retrouvez les réponses qui continuent de donner le chiffre attendu parce qu’elles ont changé de source. Si vous deviez confier la prochaine relecture à un agent, comment lui demanderiez-vous de rendre ce changement visible ?

### Ressources

- [Parcours guidé pour préparer une séance](docs/ROO-GUIDED-PATH.md)
- [Choisir la portée des instructions personnalisées](docs/CUSTOM-INSTRUCTIONS-ROO.md)
- [Explorer la même question du contexte depuis un terminal](../Claude-Code/01-decouverte/README.md)
