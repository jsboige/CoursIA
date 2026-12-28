# Orchestration de tâches avec Roo

[← Découverte](../01-decouverte/README.md) · [Roo Code](../README.md) · [Assistant professionnel →](../03-assistant-pro/README.md)

Ce dossier montre comment planifier, organiser et exécuter des tâches complexes avec Roo Code. Les deux démonstrations portent sur la préparation d’un événement et la recherche d’informations en vue d’un rapport. Les ateliers complémentaires approfondissent la recherche web, la gestion des fichiers et l’automatisation avec Bash et PowerShell.

La salle que vous aviez retenue pour une conférence vient de changer. Vous confiez à un assistant la mise à jour des documents. Il retrouve le nom de l’ancienne salle dans le programme, l’invitation et le compte rendu de l’an dernier. Quel résultat attendez-vous de sa prochaine recherche ?

Vous voudrez encore retrouver l’ancienne salle dans les archives. Cette précision change le travail de l’équipe. La personne qui dresse l’inventaire doit indiquer de quelle édition parle chaque document. Celle qui prépare la correction a besoin de cette information. La personne qui relit saura alors où chercher la preuve que les archives sont restées intactes.

**Orchestrer, c’est choisir ce que chaque étape doit transmettre à la suivante.** La conférence sert ici de terrain commun à la planification, à la recherche documentaire et au travail sur les fichiers. Vous pouvez distribuer les rôles entre collègues ou confier une partie des tâches à Roo.

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture).

- **Pour préparer une première décision**, ouvrez le [plan de conférence](../Corrections/02-orchestration-taches/demo-1-planification/plan.md) à la section du budget. Cherchez une recette dont le montant est affiché avant d’être acquis.
- **Pour travailler sur les sources**, examinez [le gris de la page d’inscription](#démo-2--recherche-web-et-calcul-du-contraste-wcag). Un navigateur et une calculatrice suffisent.
- **Pour organiser un atelier technique**, faites prédire [les fichiers à retrouver](#gestion-des-fichiers-et-préservation-des-archives) avant de montrer les requêtes ou les scripts.

## Parcours principal — Démos disponibles et ateliers

| # | Démonstration ou atelier | Ce qu'on y apprend | Public | Pour approfondir |
|---|---|---|---|---|
| 01 | [Planification d’un événement](demo-1-planification/README.md) | Produire un plan, des listes de tâches, un budget et un calendrier, puis vérifier les recettes qui conditionnent une réservation. | Découverte | [Les recettes attendues](#démo-1--planification-et-budget-de-la-conférence) |
| 02 | [Recherche et synthèse](demo-2-recherche/README.md) | Rechercher des informations sur le web et les synthétiser dans un rapport qui justifie un choix de mise en page. | Découverte | [Le seuil applicable](#démo-2--recherche-web-et-calcul-du-contraste-wcag) |
| 03 | [Recherche web](recherche-web/README.md) | Retrouver la version et le passage d’origine, puis confronter le texte à un calcul. | Licence | [La méthode de recherche](demo-2-recherche/ressources/methodologie-recherche.md) |
| 04 | [Gestion de fichiers](gestion-fichiers/README.md) | Lire chaque occurrence en contexte et délimiter une modification. | Découverte | [Le document à garder](#gestion-des-fichiers-et-préservation-des-archives) |
| 05 | [Scripts multiplateformes](scripts-multiplateforme/README.md) | Comparer ce que le journal annonce à ce que Bash et PowerShell laissent sur le disque. | Licence | [Les deux emplacements](#classement-des-fichiers-avec-bash-et-powershell) |

## Fonctionnalités mises en avant

- **Planification structurée.** Décomposer la préparation d’un événement en tâches, fixer les responsabilités et relier le calendrier au budget.
- **Recherche d’informations.** Définir les critères de recherche, retrouver la publication de référence et vérifier la date et la version de la source. La recherche web déléguée dépend des services configurés.
- **Organisation de l’information.** Rassembler les extraits dans un rapport structuré et distinguer, parmi les fichiers retrouvés, les documents à actualiser des archives à conserver.
- **Automatisation des tâches répétitives.** Comparer les scripts de classement Bash et PowerShell en simulation, puis vérifier les copies réellement produites sur des fichiers d’exercice.

## Approfondissements — Licence et recherche

### Démo 1 — Planification et budget de la conférence

Partez des [modèles d’événements](demo-1-planification/ressources/modeles-evenements.md). Imaginons que les participants doivent repartir avec un plan de projet relu par un autre groupe. Avant de proposer une salle, combien de temps réservez-vous à la relecture ? Dix restitutions de six minutes prennent déjà une heure. Une lecture en binômes modifie à la fois le temps disponible et la disposition des tables.

Dans le [budget du corrigé](../Corrections/02-orchestration-taches/demo-1-planification/plan.md), les partenariats envisagés rapporteraient 70 000 €. Gardez la billetterie à 30 000 €, les ventes annexes à 2 000 € et les dépenses à 75 000 €. Faites varier une seule hypothèse.

| Partenariats retenus | Recettes totales | Solde |
|---|---:|---:|
| Tous les partenariats prévus | 102 000 € | +27 000 € |
| Les seuls engagements marqués comme confirmés, deux à 15 000 € et un à 5 000 € | 67 000 € | −8 000 € |

Dans la première ligne, l’excédent représente 36 % des dépenses et environ 26,5 % des recettes. Faites préciser le dénominateur sur la note remise à l’équipe. Dans la seconde ligne, à quelle date faudrait-il connaître les conditions d’annulation de la salle ? Inscrivez la personne chargée de les obtenir et la pièce attendue dans votre calendrier.

### Démo 2 — Recherche web et calcul du contraste WCAG

La date limite d’inscription doit apparaître en caractères ordinaires de 12 points sur fond blanc. Pour le niveau AA, le [critère 1.4.3 des WCAG 2.2](https://www.w3.org/TR/2024/REC-WCAG22-20241212/#contrast-minimum) fixe ici un contraste minimal de 4,5 pour 1. Le seuil de 3 pour 1 concerne le texte de grande taille. Si une extraction de la page garde les deux nombres et perd les intertitres, que saura en faire la personne chargée des couleurs ?

Pour deux gris opaques sur blanc, le calcul donne environ 4,4781 avec `#777777` et 4,5422 avec `#767676`. À une décimale, chacun s’affiche à 4,5. Seul le second franchit le seuil. La [fiche explicative](https://www.w3.org/WAI/WCAG22/Understanding/contrast-minimum.html) permet de retrouver la règle sur l’arrondi. Conservez le titre, la version, l’adresse, la date de consultation et le passage décisif avec votre recommandation. Il restera à vérifier les couleurs effectivement appliquées dans le navigateur.

### Gestion des fichiers et préservation des archives

Préparez sur des copies les documents de l’ouverture. Demandez un relevé avant toute écriture.

> Pour chaque mention de la salle A, donne le chemin, le titre et la phrase. Indique l’édition de la conférence concernée. Laisse la décision ouverte si tu ne peux pas la dater.

Prévoyez le résultat par chemin. Le programme et l’invitation doivent mentionner la salle B, le compte rendu doit conserver la salle A. Une erreur qui échange les destinations de l’invitation et de l’archive donnerait les mêmes totaux. Comparez les phrases et leurs emplacements avec les [exemples Quickfiles](gestion-fichiers/exemples-quickfiles.md).

### Classement des fichiers avec Bash et PowerShell

Pour classer un compte rendu fictif, comparez le [programme Bash](scripts-multiplateforme/exemple-script.sh) et le [programme PowerShell](scripts-multiplateforme/exemple-script.ps1). Tous deux annoncent un déplacement dans le journal. Cherchez `cp` et `Copy-Item`, puis la condition qui précède ces appels. En simulation, le message peut apparaître sans que le fichier classé existe. Après une copie réussie, l’original reste lisible. Quel inventaire distinguerait ces deux situations si vous aviez perdu le journal ?

## Installation — Choisir les outils de la séance

Un éditeur de texte et un tableur suffisent pour le plan et la lecture croisée. Pour déléguer, ouvrez un dossier d’essai dans VS Code avec Roo Code configuré. Le mode Orchestrator peut répartir les tâches si votre installation le propose. Vérifiez séparément la disponibilité des serveurs MCP. Les guides [SearXNG](recherche-web/searxng.md) et [Jinavigator](recherche-web/jinavigator.md) décrivent des appels à des services auxquels les requêtes ou les adresses peuvent être transmises. Travaillez sur des pages publiques.

Avant tout essai de classement, consultez les [prérequis des scripts](scripts-multiplateforme/installation.md). Utilisez des fichiers fictifs, un dossier neuf par essai et une destination extérieure au dossier source. Activez explicitement la simulation pour le premier passage.

## Pour aller plus loin — Recherche

Un intervenant se désiste une semaine avant la conférence. Confiez le budget et les documents à deux groupes différents. Demandez à chacun de signaler la première décision qui dépend d’une information détenue par l’autre. Quelle pièce faudrait-il échanger pour avancer ? Relisez les invitations à l’état de brouillon et consignez les sommes déjà engagées.

## Ressources — Tous niveaux

Les [sujets de travail](taches-demo.md) permettent de constituer un dossier de séance. Pour comparer une prévision à sa source, reprenez la [synthèse proposée en corrigé](../Corrections/02-orchestration-taches/demo-2-recherche/recherche.md). Le [parcours professionnel](../03-assistant-pro/README.md) pose ensuite la question de la restitution. Comment garder les conditions d’un calcul lorsqu’il ne reste de place que pour un titre ?
