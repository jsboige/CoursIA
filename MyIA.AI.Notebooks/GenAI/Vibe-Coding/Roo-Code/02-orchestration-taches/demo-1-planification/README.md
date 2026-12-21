# Planifier un événement avec Roo — Peut-on réserver la salle ?

[← Orchestration des tâches](../README.md) · [Exercices](../taches-demo.md) · [Recherche et synthèse →](../demo-2-recherche/README.md)

La salle est disponible. L’équipe attend votre feu vert et le budget prévisionnel annonce un excédent de 27 000 €. Vous relisez la colonne des recettes. Sur huit partenariats envisagés, trois seulement portent la mention « confirmé ». À quel moment aurez-vous assez d’informations pour vous engager ?

Le [plan de conférence proposé en corrigé](../../Corrections/02-orchestration-taches/demo-1-planification/plan.md) offre de quoi instruire cette décision. Vous allez apprendre à confier à Roo la construction d’un calendrier, puis à vérifier les hypothèses qui font tenir le projet.

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture).

- **Pour préparer votre première rencontre**, suivez le [parcours](#parcours-principal--découverte) avec l’un des [modèles d’événements](ressources/modeles-evenements.md).
- **Pour relire un budget**, prenez une feuille et [refaites les comptes](#approfondissements--la-marge-et-son-dénominateur) avant de consulter les calculs proposés.
- **Pour éprouver un plan**, introduisez [un changement tardif](#pour-aller-plus-loin--recherche) et retrouvez les décisions qu’il oblige à revoir.

## Parcours principal — Découverte

Choisissez une date à venir pour une conférence d’une journée destinée à 200 personnes. Décidez ce qu’elles doivent pouvoir faire en quittant la salle. Si votre objectif est que chaque participant reparte avec un premier plan de projet, il faudra du temps de travail, des tables et une façon de recueillir les productions. Le choix du lieu vient déjà de changer.

| Étape | Question à trancher | Ce qu'on y apprend |
|---|---|---|
| Cadrage | Quel résultat justifie de réunir ce public ? | Relier la forme de l’événement à un objectif observable |
| Rétroplanning | Quelles décisions doivent précéder l’ouverture des inscriptions ? | Remonter d’une échéance vers ses conditions |
| Budget | Quelle recette reste incertaine le jour de la réservation ? | Distinguer une prévision d’un engagement |
| Coordination | Qui vérifie chaque condition et à quelle date ? | Préparer une décision que l’équipe pourra réexaminer |

### Partir de la journée elle-même

> Prépare le déroulé d’une conférence de 9 h à 18 h pour 200 personnes. Chaque participant doit pouvoir rédiger un plan de projet et le faire relire. Fais apparaître l’accueil, les interventions, le travail en groupe, les transitions et les pauses. Signale les choix qui dépendent encore de la salle.

Additionnez les durées. Si dix groupes doivent chacun présenter leur travail pendant six minutes, la restitution prend déjà une heure avant la première question. Quel temps de rédaction reste-t-il ? Essayez une relecture par groupes de deux, puis demandez ce que vous perdez en renonçant à une restitution collective.

### Remonter vers la première décision

Demandez ensuite un rétroplanning. Pour chaque jalon, faites inscrire une date, un responsable, ce qui doit être obtenu auparavant et la pièce qui permettra de le vérifier. À qui revient la validation du plan de salle ? Quand faut-il connaître les conditions d’annulation ? Comment confirmer la présence des intervenants avant de diffuser le programme ?

Dans le corrigé, la conférence est datée du 15 mars 2025 et la dernière ligne situe la création du plan au 7 septembre suivant. Servez-vous de ce document comme scénario d’étude. Recalculez vos propres échéances. Une coche dans un tableau d’exercice ne réserve aucune salle.

## Installation — Préparer le dossier du projet

Ouvrez un dossier d’essai neuf dans VS Code. Gardez les [modèles](ressources/modeles-evenements.md) et le [sujet de la tâche 1](../taches-demo.md) à portée de main. Un fichier `plan.md` et un tableur suffisent pour la relecture. Pour déléguer des étapes, utilisez une installation de Roo Code configurée et le mode Orchestrator s’il est disponible.

Si vous disposez d’une copie préparée par le [script commun](../../Scripts/prepare-workspaces.ps1), cherchez-la sous `Roo-Code/workspaces/<identifiant>/02-orchestration-taches/demo-1-planification/`. Conservez votre plan ailleurs avant une réinitialisation. Tous les noms, engagements et montants de l’exercice sont à traiter comme des données de scénario. Travaillez sur des brouillons d’invitation, sans envoi ni réservation.

## Approfondissements — La marge et son dénominateur

Dans la section 5 du corrigé, recalculez les montants des deux tableaux en masquant les lignes de total.

| Poste | Calcul en euros | Résultat |
|---|---|---:|
| Inscriptions | 150 billets à 200 € | 30 000 € |
| Partenariats envisagés | 3 à 15 000 € et 5 à 5 000 € | 70 000 € |
| Ventes annexes estimées | 2 000 € | 2 000 € |
| Dépenses | 15 000 + 25 000 + 18 000 + 8 000 + 6 000 + 3 000 | 75 000 € |

Les recettes prévues atteignent **102 000 €**. Il reste bien 27 000 € après les dépenses. D’où viennent les « 36 % du CA » annoncés ? Vous retrouvez exactement 36 % en divisant 27 000 par **75 000**, le montant des dépenses. Rapporté aux recettes, l’excédent représente environ **26,5 %**.

### À quelles recettes tient l’équilibre ?

Supposez que les 150 billets prévus ont été vendus et que les ventes annexes atteignent le montant estimé. Ne retenez maintenant que les partenariats marqués comme confirmés dans le scénario, deux à 15 000 € et un à 5 000 €. Les recettes tombent à 67 000 €. À dépenses constantes, il manque **8 000 €**. Cette seule modification suffit à renverser la conclusion.

Revenez à la prévision initiale et faites varier cette fois la seule billetterie. Une baisse de 20 % ramène les ventes de 150 à 120 billets. La perte de recettes atteint 6 000 €, ce qui laisse 21 000 € d’excédent. Pour retrouver les 5 000 € du scénario défavorable du corrigé, quelles autres hypothèses aurait-il fallu préciser ? Posez la même question à propos du seuil annoncé de 125 inscriptions payantes.

## Pour aller plus loin — Recherche

Une semaine avant l’événement, un intervenant se désiste. Demandez à Roo de relever dans votre plan les horaires, dépenses, engagements et documents à mettre à jour. Distinguez les coûts encore évitables des sommes déjà engagées. Confiez à un second lecteur la vérification des totaux et de l’ordre des tâches.

Livrez le déroulé, le calendrier, le budget avec ses hypothèses, les brouillons d’invitation et les listes de vérification par phase. Terminez par une décision motivée sur la salle et le renseignement qui pourrait vous faire changer d’avis.

## Ressources — Tous niveaux

- [Modèles d’événements](ressources/modeles-evenements.md) pour passer de la conférence au séminaire, au lancement de produit ou à la rencontre professionnelle.
- [Guide d’animation](docs/guide-agent.md) pour faire comparer deux plans en groupe.
- [Recherche et synthèse](../demo-2-recherche/README.md) pour vérifier les informations qui figureront sur la page d’inscription.
