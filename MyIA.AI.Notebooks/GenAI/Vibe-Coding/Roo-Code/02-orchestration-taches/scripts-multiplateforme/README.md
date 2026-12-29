# 🔄 Scripts Multiplateforme avec Roo

[← Orchestration des tâches](../README.md) · [Gestion de fichiers](../gestion-fichiers/README.md) · [Guide des scripts](documentation-scripts.md)

Le journal annonce « Déplacement du fichier ». Vous ouvrez le dossier de destination et retrouvez vos notes, bien classées. À ce stade, savez-vous si vous pouvez encore les ouvrir depuis leur ancien emplacement ?

Les deux organisateurs de ce dossier, l’un en Bash et l’autre en PowerShell, permettent de mener la même expérience. Vous allez suivre un seul fichier, observer ce que laisse une simulation, puis demander à Roo de confronter les résultats aux instructions des deux programmes. À la fin, vous saurez expliquer dans quel sens les deux versions sont équivalentes et ce qui reste à tester sur chaque système.

## Introduction

Dans un environnement de développement moderne, il est courant de travailler avec des équipes utilisant différents systèmes d'exploitation. Créer des scripts qui fonctionnent de manière cohérente sur Windows et macOS/Linux peut représenter un défi. Ce guide vous présente comment utiliser Roo en mode Orchestrator pour créer et gérer des scripts multiplateforme.

## Défis de la compatibilité multiplateforme

Les principaux défis lors de la création de scripts multiplateforme incluent :

1. **Différences de syntaxe** : PowerShell vs Bash/Shell
2. **Chemins de fichiers** : Barres obliques inversées (Windows) vs barres obliques (Unix)
3. **Commandes système** : Différentes commandes pour les mêmes opérations
4. **Encodage de fichiers** : Différences dans les retours à la ligne (CRLF vs LF)
5. **Permissions d'exécution** : Gestion différente selon les systèmes

## Approches pour la compatibilité multiplateforme

### 1. Scripts parallèles

Maintenir des versions séparées mais équivalentes pour chaque plateforme :
- `script.ps1` pour Windows (PowerShell)
- `script.sh` pour macOS/Linux (Bash)

Cette approche est simple mais nécessite de maintenir plusieurs fichiers.

### 2. Scripts universels

Utiliser des langages qui fonctionnent de manière identique sur toutes les plateformes :
- Python
- Node.js
- Ruby

Cette approche nécessite l'installation de l'environnement d'exécution sur toutes les machines.

### 3. Scripts conditionnels

Créer des scripts qui détectent le système d'exploitation et exécutent le code approprié :
- Scripts Bash avec détection de plateforme
- PowerShell Core (disponible sur toutes les plateformes)

## Rôle du mode Orchestrator

Le mode Orchestrator de Roo peut vous aider à :

1. **Analyser les besoins** : Comprendre les exigences multiplateforme
2. **Concevoir la stratégie** : Choisir l'approche la plus adaptée
3. **Implémenter les scripts** : Créer des versions compatibles
4. **Tester la compatibilité** : Vérifier le fonctionnement sur différentes plateformes
5. **Documenter l'utilisation** : Créer des instructions claires pour tous les utilisateurs

## Exemples de scripts multiplateforme

Dans ce répertoire, vous trouverez des exemples de scripts équivalents pour Windows et macOS/Linux :

- [`exemple-script.ps1`](./exemple-script.ps1) : Version PowerShell pour Windows
- [`exemple-script.sh`](./exemple-script.sh) : Version Bash pour macOS/Linux

Ces scripts démontrent comment effectuer les mêmes opérations sur différentes plateformes.

## Bonnes pratiques

### Conception de scripts

1. **Privilégier la simplicité** : Plus un script est simple, plus il est facile de le rendre compatible
2. **Modulariser le code** : Séparer les fonctionnalités pour faciliter la maintenance
3. **Utiliser des variables d'environnement** : Pour les chemins et configurations spécifiques à la plateforme
4. **Documenter les différences** : Commenter les sections spécifiques à chaque plateforme

### Gestion des chemins de fichiers

1. **Utiliser des chemins relatifs** quand c'est possible
2. **Construire les chemins dynamiquement** en utilisant les séparateurs appropriés
3. **Utiliser des variables d'environnement** pour les répertoires système

### Tests

1. **Tester sur toutes les plateformes cibles**
2. **Créer des scénarios de test** couvrant les cas particuliers
3. **Automatiser les tests** si possible

## Outils utiles

### Pour Windows (PowerShell)

- **PowerShell Core** : Version multiplateforme de PowerShell
- **Windows Subsystem for Linux (WSL)** : Pour tester les scripts Linux sur Windows

### Pour macOS/Linux (Bash)

- **shellcheck** : Outil d'analyse statique pour les scripts shell
- **bash** : Disponible sur la plupart des systèmes Unix

### Outils multiplateforme

- **Git Bash** : Environnement Bash pour Windows
- **Visual Studio Code** : Éditeur avec support pour PowerShell et Bash

## Installation et prérequis

Pour plus d'informations sur l'installation des prérequis nécessaires pour exécuter les scripts multiplateforme, consultez le guide [installation.md](./installation.md).

## Conclusion

La création de scripts multiplateforme peut sembler complexe, mais avec les bonnes pratiques et outils, il est possible de maintenir des workflows cohérents sur différents systèmes d'exploitation. Le mode Orchestrator de Roo peut vous aider à naviguer dans cette complexité en coordonnant les différentes étapes du processus.

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture).

- **Pour préparer l’essai**, suivez [l’installation](#installation--un-dossier-neuf-par-essai) et choisissez la commande de votre interpréteur.
- **Pour vérifier le résultat**, utilisez le [parcours](#parcours-principal--découverte) et comparez la source, la destination et le journal.
- **Pour préparer une version portable**, explorez [les collisions et les dates](#approfondissements--deux-dossiers-un-même-nom) avant de choisir une stratégie.

## Parcours principal — Découverte

| Étape | Observation attendue | Ce qu'on y apprend |
|---|---|---|
| État initial | Un fichier à un emplacement connu | Définir les données que l’opération doit préserver |
| Simulation | Un journal et un fichier source intact | Distinguer une action annoncée d’une écriture effective |
| Classement sur copie | Un fichier lisible aux deux emplacements | Reconnaître la différence entre copier et déplacer |
| Comparaison | Deux chemins, deux contenus et un état de sortie | Préciser le comportement commun aux deux scripts |

### Prédire avant de lancer

Ouvrez [la version Bash](exemple-script.sh) ou [la version PowerShell](exemple-script.ps1). Repérez la fonction `organize_files` ou `Organize-Files`. Quel appel réalise l’opération sur chaque fichier ? À quel endroit le programme écrit-il le message contenant le mot « Déplacement » ? Remarquez la position de ce message par rapport au test du mode simulation.

Demandez ensuite une lecture croisée à Roo.

> Lis les deux scripts sans les exécuter. Pour un unique fichier `entree/atelier/notes.txt`, prédis les chemins présents après un tri par type, en simulation puis en exécution réelle. Pour chaque prédiction, cite la condition et la commande qui la justifient. Traite le journal séparément.

### Lancer la simulation

Une fois [le dossier préparé](#installation--un-dossier-neuf-par-essai), ouvrez un terminal à côté de la **copie du script**. Utilisez la variante correspondant à votre interpréteur.

Sous Bash, passez explicitement les deux valeurs booléennes en minuscules.

```bash
bash exemple-script.sh --source ./entree --destination ./classement --critere type --simulation true --rapport false
```

Dans une console PowerShell, passez des booléens PowerShell.

```powershell
./exemple-script.ps1 -SourceFolder ./entree -DestinationFolder ./classement -OrganisationCritere type -ModeSimulation $true -GenererRapport $false
```

Dans les deux cas, vous devriez retrouver `entree/atelier/notes.txt` et un fichier `OrganisationFichiers_…log` à côté du script. Le fichier `classement/Documents/notes.txt` doit être absent. Le journal peut tout de même annoncer la création du répertoire, un déplacement et un fichier traité. La version Bash prépare aussi un fichier temporaire de statistiques.

### Suivre les deux chemins

Refaites le même essai dans **un second dossier neuf**, avec les mêmes données fictives. Pour autoriser la copie, remplacez uniquement `--simulation true` par `--simulation false` sous Bash ou `-ModeSimulation $true` par `-ModeSimulation $false` sous PowerShell. Laissez le rapport désactivé.

| Chemin à ouvrir après le classement | Contenu attendu |
|---|---|
| `entree/atelier/notes.txt` | La phrase de départ |
| `classement/Documents/notes.txt` | La même phrase |

Sous Linux, cet essai donne les deux fichiers avec Bash 5.2 comme avec PowerShell 7.6.1. La commande `cp` dans le premier script et `Copy-Item` dans le second expliquent ce résultat. **Les deux versions copient le fichier et conservent l’original.** La simulation et la copie peuvent toutes deux annoncer un succès. Seule la deuxième produit le fichier classé.

## Installation — Un dossier neuf par essai

Choisissez un répertoire temporaire accessible en écriture. Copiez-y le script que vous souhaitez étudier. Dans ce répertoire, créez `entree/atelier/notes.txt` et inscrivez-y une courte phrase. Laissez le script à côté de `entree/` et laissez le programme créer `classement/` le moment venu.

```text
essai/
├── exemple-script.sh    ou exemple-script.ps1
└── entree/
    └── atelier/
        └── notes.txt
```

Gardez toujours la destination en dehors de la source. Les scripts parcourent les sous-dossiers. Une destination imbriquée risquerait de faire rentrer les copies dans l’inventaire lors d’une prochaine exécution. La simulation est désactivée par défaut. Vérifiez la commande avant de l’exécuter et réservez ces essais aux fichiers fictifs.

- **Bash** évite les tableaux associatifs, absents du Bash 3.2 de macOS : le script compte dans un fichier temporaire. Vérifiez `bash --version`. La commande `date -r` utilisée pour lire la date de modification mérite aussi un essai sur votre système, notamment entre les variantes GNU et BSD.
- **PowerShell** accepte les chemins en paramètres. Fournissez-les tous les deux. La sélection graphique de dossier emploie Windows Forms et peut manquer sur une machine sans interface graphique ou sur un autre système.
- **Roo Code** peut accompagner la comparaison dans VS Code si vous en disposez. Vous pouvez aussi effectuer chaque lecture directement dans les fichiers.

## Approfondissements — Deux dossiers, un même nom

Imaginez maintenant `entree/matin/notes.txt` et `entree/soir/notes.txt`. Avec le tri par type, les deux chemins conduisent au dossier `Documents`. Comment savoir, après classement, de quelle séance provenait chaque note ?

Les scripts prévoient un suffixe temporel lorsque le nom existe déjà. L’heure est donnée à la seconde. Avec plusieurs homonymes traités pendant la même seconde, le nom de repli peut lui aussi être occupé. Avant toute utilisation sur des documents réels, demandez une stratégie qui garantisse une destination distincte pour chaque original. Préparez un test avec trois contenus différents et vérifiez que chacun resterait identifiable.

Le critère `nom` utilise la première lettre du fichier. Le critère `date` se fonde sur la dernière modification et produit des dossiers d’année et de mois. La langue du mois peut dépendre de la machine. Pour une comparaison entre systèmes, décidez si vous exigez les mêmes noms de dossiers ou le même regroupement chronologique.

### Le rapport peut-il servir de preuve ?

Dans le script Bash, la variable `stats_file` reçoit la sortie standard de `organize_files` : le chemin d’un fichier temporaire de statistiques. Les messages de `write_log` partent sur la sortie d’erreur et dans le journal. Repérez cette séparation, puis le test `-f "$stats_file"` qui l’exploite. Dans la version PowerShell, examinez les conditions qui entourent l’écriture du rapport HTML et le message qui l’annonce. Comparez toujours le rapport aux fichiers présents.

## Pour aller plus loin — Recherche

Dans le mode Orchestrator, confiez à deux lecteurs le même jeu de cas et un interpréteur chacun. Rassemblez dans une matrice le système, la version, les arguments, l’état de sortie et l’inventaire avant et après. Ajoutez un nom accentué, un nom avec espaces et un dossier vide. Marquez les combinaisons encore à essayer.

À partir de ces observations, choisissez entre deux scripts maintenus en parallèle, un programme commun dans un langage disponible sur les postes et un programme qui adapte quelques opérations au système. Quel cas de votre matrice justifie le coût de maintenir deux implémentations ?

## Ressources — Tous niveaux

- [Installation](installation.md) pour identifier les interpréteurs et les outils de votre poste.
- [Documentation des scripts](documentation-scripts.md) pour comparer les options annoncées aux comportements observés.
- [Gestion de fichiers avec Quickfiles](../gestion-fichiers/README.md) pour examiner la portée d’une modification dans plusieurs documents.
- [Tâche 4](../taches-demo.md) pour intégrer ces observations à une proposition de classement et d’archivage.
