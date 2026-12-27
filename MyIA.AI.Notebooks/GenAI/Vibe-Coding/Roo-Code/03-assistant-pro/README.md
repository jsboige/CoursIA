# Assistant professionnel avec Roo

[← Orchestration](../02-orchestration-taches/README.md) · [Roo Code](../README.md) · [Création de contenu →](../04-creation-contenu/README.md)

Ce dossier présente Roo Code comme assistant pour les tâches professionnelles quotidiennes. Vous apprendrez à analyser des données, à présenter les résultats et à rédiger des courriels et des rapports adaptés à leurs destinataires. Les ateliers proposent aussi de vérifier la documentation d’une API à partir d’exemples de requêtes.

« Les ventes progressent de 4,6 %. » La diapositive est prête. Une collègue ouvre le fichier qui a servi à la préparer, additionne les ventes de janvier puis celles de février et vous demande pourquoi vous présentez une baisse comme une hausse.

Demandez-lui quelles lignes elle a retenues. Puis posez-vous la même question. Il se peut que chacune des additions soit juste et que vous ayez tous les deux du mal à retrouver, dans le titre projeté, **ce que vous avez réellement comparé**.

Le travail de cet atelier consiste à faire circuler un résultat entre des personnes qui ont besoin de détails différents. Une analyste veut pouvoir refaire le calcul. Un comité doit savoir s’il convient de prolonger l’étude. La personne qui rédige le compte rendu devra se rappeler ce que le comité a décidé. Jusqu’où pouvez-vous raccourcir le texte sans changer la réponse à l’une de ces questions ?

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture).

- **Pour une première enquête**, ouvrez le [CSV mensuel](analyse-donnees/exemple-dataset.csv) à côté des [diapositives](analyse-donnees/presentation-ventes-t1-2024.md). Essayez de retrouver les 4,6 % avant de lire [la sélection](#analyse-des-ventes-mensuelles-et-calcul-de-la-variation).
- **Pour préparer une intervention**, suivez les mêmes données de l’analyse à la présentation. Demandez à un collègue de lire les titres et de vous dire quel choix lui revient.
- **Pour pratiquer la relecture**, répartissez les [cas indépendants](#démos-1-à-3--vérifier-les-ventes-le-bilan-et-le-courriel) entre plusieurs groupes. Donnez à chacun un tableur, un calendrier ou un exemple de requête selon l’affirmation à contrôler.

## Parcours principal — Démos disponibles et ateliers

| # | Démonstration ou atelier | Ce qu'on y apprend | Public | Pour approfondir |
|---|---|---|---|---|
| 01 | [Analyse des données](analyse-donnees/README.md) | Reconstituer la sélection qui donne son sens à un pourcentage. | Découverte | [Les ventes mensuelles](#analyse-des-ventes-mensuelles-et-calcul-de-la-variation) |
| 02 | [Présentations](presentations/README.md) | Choisir le graphique selon que le lecteur compare des montants ou leurs variations. | Découverte | [La question du comité](#présentation-des-résultats-au-comité) |
| 03 | [Communication](communication/README.md) | Préserver dans le suivi d’une réunion les conditions et les responsabilités de chacun. | Découverte | [La décision écrite](#communication-professionnelle-et-suivi-de-réunion) |
| 04 | [Documentation](documentation/README.md) | Vérifier qu’un exemple permet au lecteur de reproduire la règle annoncée. | Licence | [La requête et ses filtres](#documentation-des-filtres-de-lapi) |
| 05 | [Démonstration d’analyse](demo-1-analyse/README.md) | Analyser les tendances, choisir un graphique et distinguer un classement en unités d’un classement en euros. | Licence | [Le rapport proposé](../Corrections/03-assistant-pro/demo-1-analyse/rapport_analyse.md) |
| 06 | [Démonstration de présentation](demo-2-presentation/README.md) | Structurer une présentation, justifier un titre par un tableau et répondre à une objection budgétaire. | Licence | [Le bilan à examiner](../Corrections/03-assistant-pro/demo-2-presentation/presentation.md) |
| 07 | [Démonstration de rédaction](demo-3-communication/README.md) | Rédiger un courriel professionnel et séparer une annonce collective d’une question à faire trancher par l’organisateur. | Découverte | [Le projet d’annonce](../Corrections/03-assistant-pro/demo-3-communication/email.md) |

## Fonctionnalités mises en avant

- **Analyse de données.** Repérer les tendances d’un fichier de ventes, vérifier le périmètre du calcul et choisir une visualisation adaptée.
- **Création de contenu structuré.** Organiser une présentation professionnelle ou un rapport autour d’un résultat que le lecteur peut recalculer. Relier une règle d’API à un exemple reproductible.
- **Amélioration de la communication.** Adapter la formulation d’une décision au destinataire, du courriel client au compte rendu interne.
- **Gain de temps.** Réutiliser un script pour les calculs répétitifs et réserver la relecture aux données sélectionnées, aux montants et aux échéances. Pour estimer le gain, inclure le temps de vérification.

## Approfondissements — Licence et recherche

### Analyse des ventes mensuelles et calcul de la variation

Dans le fichier mensuel, une observation associe une date, une région et une catégorie. Janvier 2024 occupe trente lignes et février douze. Une cellule vide aurait peut-être attiré votre attention. Ici, ce sont des combinaisons entières qui manquent. Avant de leur donner la valeur zéro, cherchez ce que le document dit de leur absence.

| Sélection dans le CSV | Janvier | Février |
|---|---:|---:|
| Toutes les observations disponibles chaque mois | 165 300 € | 105 000 € |
| `Electronique` (sans accent dans le CSV) et `Mobilier` pour le Nord, le Sud, l’Est et l’Ouest | 71 500 € | 74 800 € |

Sur la deuxième ligne, les deux mois décrivent les mêmes couples de régions et de catégories. La progression vaut 3 300 € sur une base de 71 500 €. Vous retrouvez les 4,6 % de l’ouverture. Vous savez maintenant comment refaire le calcul et quelle question poser à l’auteur du support. Pour quelle décision a-t-il retenu ces quatre régions ?

### Présentation des résultats au comité

Reprenez la [présentation HTML](analyse-donnees/presentation-ventes-t1-2024.html). En février, l’Électronique atteint 42 100 € et le Mobilier 32 700 €. Si vous montrez ces deux barres, votre public verra immédiatement quelle catégorie pèse le plus. Demandez maintenant au comité ce qui contribue le plus à la hausse.

| Catégorie | Janvier | Février | Variation |
|---|---:|---:|---:|
| Électronique | 41 100 € | 42 100 € | +1 000 € |
| Mobilier | 30 400 € | 32 700 € | +2 300 € |

Un graphique des variations place le Mobilier en tête. Essayez de réduire l’exposé à une phrase qui conserve la période et permet de décider s’il faut approfondir cette progression.

> Entre janvier et février, le Mobilier apporte 2 300 € sur les 3 300 € de hausse dans les quatre régions étudiées. La tendance se poursuit-elle en mars ?

Mars ajoute 80 000 € sur le même périmètre, dont 34 700 € de Mobilier. Le trimestre atteint 226 300 €. Pour garder le titre « T1 2024 », montrez aussi mars et reprenez le commentaire. Si vous gardez le graphique initial, nommez les deux mois. Le [guide des formats](analyse-donnees/presentation-README.md) aide à comparer les notes de l’orateur et ce que voit le public.

### Communication professionnelle et suivi de réunion

Appliquez le même soin à une décision conditionnelle. Dans l’exercice de [suivi de réunion](communication/README.md), l’équipe promet des nouvelles jeudi avant midi. Elle envisage une livraison vendredi si les essais sont concluants. Un destinataire qui lirait « livraison vendredi » pourrait déjà mobiliser son équipe.

> Prépare un brouillon destiné au client et un autre pour les personnes chargées du suivi. Pour chaque engagement, cite dans une note séparée la phrase qui le justifie. Signale les demandes que tu as ajoutées de ta propre initiative.

### Documentation des filtres de l’API

Ouvrez [l’exemple d’API](documentation/exemple-api.md). La requête retient les tâches en attente, de priorité 4, dont l’échéance précède le 1er juin 2025 à minuit UTC. La première tâche affichée est en cours, de priorité 3. La suivante passe les trois contrôles. Vous avez établi une incohérence dans le document. Pour juger du fonctionnement du service, il faudrait observer une réponse effective. Et pour corriger le total annoncé sur l’ensemble des pages, il faudrait connaître les autres enregistrements.

## Installation — Garder les sources à portée de main

Un éditeur de texte, un navigateur et un tableur suffisent pour la lecture. Travaillez sur des copies des exemples fictifs. L’exercice de documentation utilise Python 3.11 ou ultérieur. Pour la démonstration d’analyse, le script `analyse_ventes.py` ou son équivalent PowerShell est à écrire. Si vous utilisez Roo Code dans VS Code, donnez-lui les chemins à comparer et demandez à retrouver les filtres dans le script produit. Gardez les messages en brouillon, sans coordonnées personnelles.

## Pour aller plus loin — Recherche

### Démos 1 à 3 — Vérifier les ventes, le bilan et le courriel

Les démonstrations proposent des dossiers distincts. Pour chacune, préparez une pièce que le prochain lecteur pourra contrôler.

- Dans les [ventes trimestrielles](demo-1-analyse/ressources/exemple-donnees-ventes.csv), 125 000 € pour 500 unités donnent 250 € par unité. Que faudrait-il connaître pour calculer une dépense moyenne par client ?
- Dans le [bilan numérique](../Corrections/03-assistant-pro/demo-2-presentation/presentation.md), le chiffre d’affaires du quatrième trimestre passe de 2,1 à 2,8 M€ en un an. Ces valeurs donnent environ 33,3 %. Quels chiffres ou quelle définition permettraient de justifier les 35 % de l’accroche ?
- Dans [l’annonce de réorganisation](../Corrections/03-assistant-pro/demo-3-communication/email.md), le « vendredi 15 septembre » tombe un lundi en 2025. Le calendrier révèle l’écart. Seule la personne qui organise la rencontre peut confirmer le créneau.

## Ressources — Tous niveaux

Les [sujets de séance](taches-demo.md) et [l’analyse d’exemple](analyse-donnees/analyse-exemple.md) fournissent d’autres textes à reprendre. En [création de contenu](../04-creation-contenu/README.md), vous suivrez une promesse jusque dans le comportement d’une page web.
