# Scripts multiplateformes — Où est passé le fichier original ?

[← Orchestration des tâches](../README.md) · [Gestion de fichiers](../gestion-fichiers/README.md) · [Guide des scripts](documentation-scripts.md)

Le journal annonce « Déplacement du fichier ». Vous ouvrez le dossier de destination et retrouvez vos notes, bien classées. À ce stade, savez-vous si vous pouvez encore les ouvrir depuis leur ancien emplacement ?

Les deux organisateurs de ce dossier, l’un en Bash et l’autre en PowerShell, permettent de mener la même expérience. Vous allez suivre un seul fichier, observer ce que laisse une simulation, puis demander à Roo de confronter les résultats aux instructions des deux programmes. À la fin, vous saurez expliquer dans quel sens les deux versions sont équivalentes et ce qui reste à tester sur chaque système.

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

- **Bash** utilise des tableaux associatifs, disponibles à partir de la version 4. Vérifiez `bash --version`. La commande `date -r` utilisée pour lire la date de modification mérite aussi un essai sur votre système, notamment entre les variantes GNU et BSD.
- **PowerShell** accepte les chemins en paramètres. Fournissez-les tous les deux. La sélection graphique de dossier emploie Windows Forms et peut manquer sur une machine sans interface graphique ou sur un autre système.
- **Roo Code** peut accompagner la comparaison dans VS Code si vous en disposez. Vous pouvez aussi effectuer chaque lecture directement dans les fichiers.

## Approfondissements — Deux dossiers, un même nom

Imaginez maintenant `entree/matin/notes.txt` et `entree/soir/notes.txt`. Avec le tri par type, les deux chemins conduisent au dossier `Documents`. Comment savoir, après classement, de quelle séance provenait chaque note ?

Les scripts prévoient un suffixe temporel lorsque le nom existe déjà. L’heure est donnée à la seconde. Avec plusieurs homonymes traités pendant la même seconde, le nom de repli peut lui aussi être occupé. Avant toute utilisation sur des documents réels, demandez une stratégie qui garantisse une destination distincte pour chaque original. Préparez un test avec trois contenus différents et vérifiez que chacun resterait identifiable.

Le critère `nom` utilise la première lettre du fichier. Le critère `date` se fonde sur la dernière modification et produit des dossiers d’année et de mois. La langue du mois peut dépendre de la machine. Pour une comparaison entre systèmes, décidez si vous exigez les mêmes noms de dossiers ou le même regroupement chronologique.

### Le rapport peut-il servir de preuve ?

Dans le script Bash, la variable `stats_file` reçoit la sortie de `organize_files`. Repérez les messages que `write_log` écrit sur cette même sortie. Que contient alors la variable au moment où le programme vérifie si elle désigne un fichier ? Dans la version PowerShell, examinez les conditions qui entourent l’écriture du rapport HTML et le message qui l’annonce. Comparez toujours le rapport aux fichiers présents.

## Pour aller plus loin — Recherche

Dans le mode Orchestrator, confiez à deux lecteurs le même jeu de cas et un interpréteur chacun. Rassemblez dans une matrice le système, la version, les arguments, l’état de sortie et l’inventaire avant et après. Ajoutez un nom accentué, un nom avec espaces et un dossier vide. Marquez les combinaisons encore à essayer.

À partir de ces observations, choisissez entre deux scripts maintenus en parallèle, un programme commun dans un langage disponible sur les postes et un programme qui adapte quelques opérations au système. Quel cas de votre matrice justifie le coût de maintenir deux implémentations ?

## Ressources — Tous niveaux

- [Installation](installation.md) pour identifier les interpréteurs et les outils de votre poste.
- [Documentation des scripts](documentation-scripts.md) pour comparer les options annoncées aux comportements observés.
- [Gestion de fichiers avec Quickfiles](../gestion-fichiers/README.md) pour examiner la portée d’une modification dans plusieurs documents.
- [Tâche 4](../taches-demo.md) pour intégrer ces observations à une proposition de classement et d’archivage.
