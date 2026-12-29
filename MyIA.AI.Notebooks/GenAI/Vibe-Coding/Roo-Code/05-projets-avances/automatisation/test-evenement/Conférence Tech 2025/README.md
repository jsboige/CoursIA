# Conférence Tech 2025

Ce dossier contient tous les documents relatifs Ã  l'organisation de l'Ã©vÃ©nement "Conférence Tech 2025" prÃ©vu le 15/09/2025.

## Structure des dossiers

- 01-Administration 
- 02-Logistique 
- 03-Programme 
- 04-Communication 
- 05-Budget 
- 06-Participants 
- 07-PrÃ©sentations 
- 08-MÃ©dias 
- 09-Ã‰valuation 
- 10-Archives 

## Documents principaux

- [Agenda](./03-Programme/agenda.md)
- [Liste des participants](./06-Participants/liste-participants.md)
- [Budget prÃ©visionnel](./05-Budget/budget-previsionnel.md)
- [Tableau de bord](./tableau-de-bord.md)

## IntÃ©gration

- [Fichier calendrier ICS](./04-Communication/evenement.ics)
- [ModÃ¨le d'email d'invitation](./04-Communication/modele-invitation.md)

## Prochaines Ã©tapes

1. ComplÃ©ter les informations manquantes dans les documents
2. RÃ©server le lieu de l'Ã©vÃ©nement
3. Contacter les intervenants potentiels
4. Ã‰tablir le programme dÃ©taillÃ©

---

*GÃ©nÃ©rÃ© automatiquement par le script de planification d'Ã©vÃ©nement le 20/05/2025*

## Étude de cas — peut-on envoyer l'invitation ?

Vous recevez le programme d’une conférence et vous ajoutez le rendez-vous à votre calendrier. Sur le programme, l’accueil commence à 8 h 30. Dans le fichier joint, la journée commence à minuit en temps universel. Le décalage vient-il seulement du fuseau horaire ?

Le 20 mai 2025, un essai du script de planification a produit les documents de cette conférence fictive du 15 septembre. Ce guide reprend le sommaire de l’essai pour vous aider à relire les pièces ensemble. À la fin du parcours, vous pourrez dire ce qui est prêt, ce qui doit être corrigé et quelles décisions appartiennent encore à l’organisation.

### Parcours principal — Découverte

| Étape | Pièces à ouvrir | Ce qu'on y apprend | Point à trancher |
|---|---|---|---|
| Lire comme un invité | [Programme](03-Programme/agenda.md) et [invitation](04-Communication/modele-invitation.md) | Retrouver les bornes de la journée et les champs à compléter. | Où et comment s’inscrire ? |
| Lire comme un calendrier | [Rendez-vous au format ICS](04-Communication/evenement.ics) | Interpréter le suffixe `Z` et calculer la durée réservée. | Quelle plage faut-il inscrire ? |
| Chiffrer l’accueil | [Budget prévisionnel](05-Budget/budget-previsionnel.md) et [registre](06-Participants/liste-participants.md) | Distinguer une place prévue d’une inscription confirmée. | Sur quel effectif le budget repose-t-il ? |
| Préparer la réunion | [Tableau de bord](tableau-de-bord.md) | Dater les indicateurs et vérifier leur origine. | Qui doit encore valider le programme ? |

#### La demi-heure que le fuseau n’explique pas

Le programme et l’invitation vont de 8 h 30 à 19 h, soit 10 h 30. Ouvrez le fichier ICS comme du texte. La ligne `DTSTART:20250915T000000Z` indique minuit UTC et `DTEND:20250915T100000Z` indique 10 h UTC. Avec un même décalage appliqué aux deux heures, la plage réservée durera toujours dix heures.

Une autre ligne mérite votre attention. Le calendrier porte déjà la mention `STATUS:CONFIRMED`, alors que le lieu et le lien d’inscription restent à renseigner dans le modèle de courrier. Qui a effectivement confirmé la tenue de l’événement ?

Demandez à la personne qui organise la conférence de préciser le lieu, le fuseau et les activités à inclure dans le rendez-vous. Si l’accueil et la fin du cocktail en font partie, convertissez ces deux horaires pour la date retenue. Sur une copie, vérifiez ensuite que le calendrier affiche bien le programme complet en heure locale.

#### Cinquante lignes pour combien de personnes ?

Le budget répartit 10 000 € entre les postes de dépense. Pour 50 personnes attendues, cela donne 200 € par personne, dont 50 € de restauration. Reprenez maintenant le registre. Les lignes sont numérotées et leur statut est déjà renseigné, mais les noms sont vides et le récapitulatif indique zéro inscription confirmée. Que diriez-vous au traiteur qui demande combien de repas sont assurés ?

### Installation — Examiner les fichiers sur une copie

Un éditeur de texte suffit pour les documents Markdown et le calendrier. Certains accents et symboles monétaires sont mal encodés dans les pièces enregistrées. Conservez les originaux pour la comparaison. Laissez le modèle d’invitation en brouillon tant que le lieu, le lien d’inscription et les coordonnées restent à renseigner.

Si vous essayez le [générateur PowerShell](../../planification-evenement.ps1), choisissez un autre répertoire de sortie avec `-OutputPath`. Le script recrée les fichiers dans le dossier portant le nom de l’événement et remplace aussi son `README.md` par un sommaire automatique.

### Approfondissements — De la date au rendez-vous

Dans le script, cherchez `DTSTART` puis remontez à la construction de `$startDate`. Le formatage ajoute la lettre `Z` sans effectuer de conversion vers UTC. Repérez aussi l’ajout d’une durée en heures entières. Où faudrait-il saisir les minutes pour pouvoir représenter toute la journée ?

Faites le même trajet depuis le tableau de bord. Sa mise à jour date du 20 mai. Certains compteurs sont inscrits directement dans le modèle. La présence d’un agenda détaillé peut ainsi coexister avec une tâche de définition du programme encore ouverte. Demandez quelle validation permettrait de marquer cette tâche comme terminée.

### Pour aller plus loin — Recherche

Préparez deux essais sur papier. Dans le premier, décalez l’accueil d’une demi-heure. Dans le second, enregistrez une confirmation fictive sans modifier la capacité d’accueil. Prédisez les documents qui devraient changer et ceux qui devraient rester identiques. Quelles comparaisons automatiseriez-vous avant la prochaine diffusion ?

### Ressources

- [Génération des documents et du sommaire](../../planification-evenement.ps1)
- [Guide des scripts d’automatisation](../../documentation-scripts.md)
- [Contrôler une chaîne d’actions avant publication](../../../integration-outils/README.md)
