# Automatiser avec Roo — La demi-heure perdue

[↑ Projets avancés](../README.md) · [Intégration d’outils →](../integration-outils/README.md)

Sur le programme, vous avez le temps de prendre un café avant la première conférence. Dans votre calendrier, toute la journée commence à minuit. On vous assure que le décalage se résoudra quand vous aurez choisi le bon fuseau horaire. Avant de toucher aux réglages, combien de temps avez-vous réservé dans chaque cas ?

Quand un programme fabrique à la fois une invitation, un agenda et un rendez-vous, ces documents peuvent se contredire tout en étant parfaitement lisibles. Vous allez apprendre à confier à Roo un travail qui commence bien avant l’écriture du script. **Quelles relations entre les résultats faudra-t-il pouvoir vérifier après chaque exécution ?**

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture).

- **Pour mener l’enquête**, ouvrez [les pièces de la conférence](test-evenement/Conf%C3%A9rence%20Tech%202025/README.md). Un éditeur de texte suffit.
- **Pour apprendre à lire un script**, partez de [la durée du rendez-vous](#retrouver-les-minutes) et remontez aux paramètres qui la déterminent.
- **Pour comparer les plateformes**, essayez sur papier [une permutation de colonnes](#le-numéro-de-lot-entre-dans-le-calcul). Prédisez le résultat avant de regarder les fonctions de transformation.

## Parcours principal — De la découverte à l’expérimentation

| # | Notebook ou série | Ce qu'on y apprend | Public | Pour approfondir |
|---|---|---|---|---|
| 01 | [Conférence Tech 2025](test-evenement/Conf%C3%A9rence%20Tech%202025/README.md) | Confronter les documents d’un événement fictif à ce qu’un invité en déduirait. | Découverte | [Le rendez-vous](test-evenement/Conf%C3%A9rence%20Tech%202025/04-Communication/evenement.ics) |
| 02 | [Générateur de la conférence](planification-evenement.ps1) | Suivre une date jusqu’à son inscription dans un calendrier. | Licence | [La durée](#retrouver-les-minutes) |
| 03 | [Traitement par lots sous Windows](automatisation-windows.ps1) | Retrouver les données d’une ligne CSV à partir du nom des colonnes. | Licence | [Le calcul](#le-numéro-de-lot-entre-dans-le-calcul) |
| 04 | [Traitement par lots en Bash](automatisation-mac.sh) | Examiner ce qui change quand la lecture dépend de la position des champs. | Licence | [Les traces](#ce-que-le-rapport-permet-de-dire) |

## Approfondissements — Licence et recherche

### Retrouver les minutes

L’[agenda](test-evenement/Conf%C3%A9rence%20Tech%202025/03-Programme/agenda.md) et l’[invitation](test-evenement/Conf%C3%A9rence%20Tech%202025/04-Communication/modele-invitation.md) vont de 8 h 30 à 19 h le 15 septembre 2025. Le rendez-vous au format ICS va de 0 h à 10 h UTC. Appliquez le même décalage aux deux bornes. Il restera toujours une demi-heure d’écart entre les durées.

Dans le générateur, cherchez `DTSTART` et `DTEND`. Le paramètre `DurationHours` est entier. Par ailleurs, le formatage de la date ajoute le suffixe `Z`, qui désigne une heure UTC, sans convertir l’heure saisie. Corriger la durée laisserait donc une question ouverte. Dans quel fuseau l’équipe a-t-elle fixé l’accueil ?

Donnez à Roo une consigne qui laisse cette décision à l’équipe.

> Retrouve dans les fichiers les horaires de l’accueil et de la fin du cocktail. Si toute la journée doit figurer au calendrier, quelle durée en minutes faut-il obtenir ? Propose un moyen de vérifier les heures locales après import, en précisant quelle information manque encore pour faire le test.

Poursuivez avec le budget. Les 10 000 € répartis sur cinquante places donnent 200 € par place prévue. Le registre comporte déjà les lignes correspondantes, encore sans nom. Si une personne confirme sa venue, quels indicateurs de fréquentation doivent changer ? Comparez le [tableau de bord](test-evenement/Conf%C3%A9rence%20Tech%202025/tableau-de-bord.md) au modèle du générateur. Certains compteurs y sont inscrits directement.

### Le numéro de lot entre dans le calcul

Les deux autres scripts traitent des lots de fichiers. Ils permettent de reprendre la même démarche sur une opération apparemment élémentaire, l’addition de deux colonnes. Préparez deux petits fichiers CSV décrivant le même lot.

```csv
Value1,Value2,Lot
3,4,12
```

```csv
Lot,Value1,Value2
12,3,4
```

Dans `Transform-File`, la branche PowerShell lit les propriétés `Value1` et `Value2`. Dans `transform_file`, la branche Bash lit les deux premiers champs. Si l’ajout de la colonne `Total` est activé, voici les valeurs que l’on peut prévoir en suivant ces instructions.

| Ordre des colonnes | Lecture par nom | Lecture par position |
|---|---:|---:|
| Lot en dernier | 7 | 7 |
| Lot en premier | 7 | 15 |

Le premier exemple aurait pu vous convaincre que les résultats concordent. Dans le second, le numéro du lot est lui aussi un entier. Pourquoi le contrôle des chiffres laisse-t-il passer cette erreur ? Écrivez une règle qui dise si l’on doit accepter un ordre différent ou refuser explicitement le fichier. Donnez ensuite à Roo les deux exemples et demandez-lui un test de cette règle.

### Ce que le rapport permet de dire

Suivez un fichier de l’analyse à la transformation, puis à l’enrichissement et au rapport. Dans les deux scripts, le décompte des succès peut inclure un fichier marqué `Enriched`. Où vérifie-t-on que son total vaut sept ?

Le [guide des scripts](documentation-scripts.md) décrit les journaux et les rapports HTML et JSON. Pour chaque information que vous y attendez, remontez à sa source. Dans l’exemple PowerShell, si `$Config.ApiKey` est renseignée, la simulation ajoute la classification « Document » et une confiance de 0,85. Même sans clé, la fonction peut attribuer le statut `Enriched`. La fonction d’appel d’API existe, mais son invocation dans cet exemple est en commentaire. Lisez de même la notification avant de conclure qu’un courriel a été expédié.

## Installation — Préserver les pièces de comparaison

Gardez l’essai de 2025 intact. Pour expérimenter avec le générateur, travaillez sur une copie et donnez à `-OutputPath` un répertoire neuf. Une nouvelle exécution peut remplacer les fichiers du dossier de l’événement, y compris son README.

Pour le traitement par lots, le guide indique PowerShell 5.1 ou ultérieur sous Windows, ou Bash 4 au minimum avec les utilitaires Unix, `jq`, `bc` et `curl`. Vérifiez la version de Bash sur macOS avec `bash --version`. Préparez des entrées fictives et une destination distincte pour chaque essai. Commencez en mode séquentiel. Les valeurs du tableau sont des prévisions de lecture du code. Conservez les fichiers transformés pour les confronter à ce que vous obtenez réellement.

## Pour aller plus loin — Recherche

Placez deux fichiers nommés `ventes.csv` dans des sous-dossiers différents. Suivez la construction du nom temporaire `transformed_ventes.csv`. Que reste-t-il du chemin d’origine ? Avant d’activer le traitement parallèle, proposez une façon de rattacher chaque résultat à sa source, même si les tâches se terminent dans un autre ordre. Côté PowerShell, cherchez aussi ce que chaque tâche lancée par `Start-Job` reçoit comme configuration.

## Ressources — Tous niveaux

- [Comparer des documents et leurs affirmations](../analyse-documents/README.md)
- [Préparer une recherche](../assistant-recherche/README.md)
- [Définition des valeurs de date et d’heure dans iCalendar](https://www.rfc-editor.org/rfc/rfc5545#section-3.3.5)
