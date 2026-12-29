# Atelier 1 : Matching CV / Fiche de Poste

[↑ Roo Code](../../README.md) · [Étudier le corrigé](../../Corrections/ateliers-avances/01-matching-cv/README.md) · [Compter les compétences dans les offres →](../02-analyse-marche/README.md)

« J’ai écrit les requêtes de l’observatoire. » La phrase parle de bases de données. Peut-on en déduire que la personne a utilisé SQL ? À l’inverse, que sait-on de son expérience si le mot `SQL` figure tout seul dans une liste de compétences ?

Vous allez rapprocher des écrits de nature différente. La fiche de poste décrit un travail à faire, le CV raconte une sélection de travaux passés. Demandez à Roo de retrouver les passages qui les relient. La qualité de votre rapport se jugera aussi aux questions qu’il aura su laisser ouvertes.

## 1. Contexte Métier

Le processus de recrutement chez Pauwels Consulting, comme dans de nombreuses ESN, repose sur notre capacité à identifier rapidement les bons profils pour les besoins de nos clients. Ce processus comporte plusieurs défis :
- **Hétérogénéité des descriptions :** Les fiches de poste des clients sont souvent vagues, incomplètes ou non structurées.
- **Volume de CVs :** Notre base de données interne contient de nombreux CVs qu'il est long de comparer manuellement à chaque nouvelle mission.
- **Subjectivité :** L'évaluation humaine peut introduire des biais ou manquer des correspondances subtiles.

L'objectif de cet atelier est de créer un **assistant IA capable d'automatiser et d'objectiver la première phase de qualification** pour accélérer le travail de nos recruteurs.

## 2. Objectifs Pédagogiques

À la fin de cet atelier, vous saurez utiliser l'assistant `roo` pour :
- **Analyser et structurer** un texte non formaté (une fiche de poste).
- **Comparer sémantiquement** deux documents (un CV et une fiche de poste).
- **Extraire des informations clés** et les reformuler selon un format défini.
- **Générer un rapport de synthèse** argumenté basé sur une analyse.
- **Orchestrer** plusieurs étapes de traitement de l'information.

## 3. Description du Scénario

Votre mission, si vous l'acceptez, est d'utiliser Roo pour créer un workflow qui :
1.  Prend en entrée le fichier `Base consultants.csv` contenant les profils des consultants.
2.  Prend en entrée le fichier `Fiches de poste client.csv` contenant les fiches de poste.
3.  **Analyse une fiche de poste** pour en extraire les compétences techniques, fonctionnelles, l'expérience et la séniorité requises.
4.  **Recherche dans la base consultants** les profils les plus pertinents pour cette fiche de poste.
5.  **Calcule un score de matching** pour chaque profil identifié.
6.  **Génère une note de synthèse** qui justifie le score pour les meilleurs profils, en mettant en évidence les points forts et les manques éventuels.

## 4. Données d'Entrée

Les nouvelles données métier sont disponibles directement dans le répertoire `ateliers/data_metier_csv` :
-   `Base consultants.csv`: Contient les profils des consultants.
-   `Fiches de poste client.csv`: Contient les fiches de poste des clients.

## 5. Livrables Attendus

À la fin de l'atelier, vous devrez avoir produit :
-   Un **rapport d'analyse** (au format Markdown, par exemple) contenant une liste des meilleurs profils pour une fiche de poste donnée, avec leur score de matching et une note de synthèse.
-   Une **conversation avec Roo** montrant clairement les étapes que vous avez suivies pour arriver à ce résultat.

## 6. Déroulé Suggéré

1.  **Prise en main :** Demandez à Roo de lister et de prendre connaissance des deux fichiers CSV.
2.  **Analyse d'une fiche de poste :** Choisissez une fiche de poste et demandez à Roo d'en extraire les critères clés.
3.  **Recherche et matching :** Demandez à Roo de rechercher les consultants correspondants dans la base et de calculer leur score de matching.
4.  **Synthèse :** Demandez à Roo de générer le rapport final pour les profils les plus pertinents.
5.  **(Bonus) Automatisation :** Essayez de créer une seule instruction complexe pour que Roo réalise toutes ces étapes en une seule fois pour une fiche de poste donnée.

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture).

- **Pour essayer**, utilisez la mission et les deux profils fictifs ci-dessous.
- **Pour construire le rapport**, séparez ce qui est demandé, ce qui est écrit et ce qui reste à confirmer.
- **Pour éprouver la méthode**, changez une phrase sans changer la liste de compétences, puis observez ce que devient le score.

## Parcours principal — Découverte

| Étape | Support | Ce qu'on y apprend | Résultat |
|---|---|---|---|
| Décrire le travail | [Structure des fiches de poste](../data_metier_csv/Fiches%20de%20poste%20client.csv) | Distinguer une activité, un outil et un niveau d’autonomie. | Une grille de critères. |
| Lire les profils | [Structure des fiches de profil](../data_metier_csv/Base%20consultants.csv) | Rattacher une affirmation à un champ précis. | Un extrait par critère documenté. |
| Chiffrer le rapprochement | [Méthode par mots-clés](../../Corrections/ateliers-avances/01-matching-cv/match.py) | Donner une unité au score et en expliquer les limites. | Une note de lecture par texte. |
| Rédiger | [Atelier sur les dossiers de compétences](../03-generation-dc/README.md) | Transformer les incertitudes en questions précises. | Un rapport Markdown et le dialogue qui a permis de le corriger. |

Les deux liens vers les CSV donnent accès aux fichiers complets. Pour l’exercice, seules les rubriques des en-têtes sont utiles. Reprenez `Description brute` et `Compétences clés` pour la mission, `Compétences`, `Expériences clés` et `Séniorité` pour les profils fictifs.

### La mission de l’observatoire

Un observatoire veut automatiser en Python un relevé mensuel, interroger sa base en SQL et expliquer les écarts à une équipe de terrain. Le travail doit pouvoir être mené en autonomie. La fiche ne précise aucune durée minimale d’expérience.

Créez deux profils fictifs. Tous deux indiquent « Python et Agile » dans le champ des compétences. Dans les expériences, A a « écrit les requêtes de l’observatoire » et B a « repris des fichiers mensuels et présenté les écarts aux équipes de terrain ».

> Extrais de la mission les critères techniques et fonctionnels, l’expérience demandée et le degré d’autonomie. Pour chaque profil, associe à chaque critère une citation exacte ou la mention « à préciser ». Distingue l’outil cité de l’activité décrite. Formule une question qui permettrait de lever chaque ambiguïté.

### Choisir une règle avant de compter

Pour une première mesure, comptez les noms d’outils demandés qui figurent explicitement dans le champ des compétences. Python rapporte un point et SQL un autre. Le même mot répété ne compte qu’une fois. Quel score obtiennent A et B ? Comparez ensuite les passages que cette règle laisse de côté.

Dans la note qui accompagne chaque score, citez un point étayé et une information à demander. Pour A, on pourrait demander quel langage servait à écrire les requêtes. Pour B, comment les fichiers étaient-ils préparés ? Le chiffre décrit le recouvrement entre deux listes de mots. Il ne permet pas de trancher une décision de recrutement.

## Installation — Un dossier de travail fictif

Un éditeur de texte et Roo Code suffisent. Recopiez les fiches inventées dans un dossier vide et limitez l’échange à ces documents. Les fichiers communs sont sous `ateliers-avances/data_metier_csv/`. Le dossier [data](data/) contient également les deux types de fichiers. Leurs en-têtes permettent de préparer votre exemple sans transmettre les lignes d’origine au modèle.

## Approfondissements — Une phrase qui change la lecture

Remplacez l’expérience de A par « J’ai écrit en SQL les requêtes de l’observatoire ». Laissez le champ des compétences intact. Reprenez le calcul, puis relisez la note. Si seul le commentaire évolue, montrez précisément pourquoi. Si le score bouge aussi, retrouvez à quel moment la règle a changé.

Livrez le rapport avec la règle, les citations, les calculs et les questions. Joignez le dialogue sur les cas fictifs, y compris la correction que vous avez demandée à Roo.

## Pour aller plus loin — Recherche

Essayez de réunir les étapes en une seule consigne. Sur les mêmes textes, comparez les citations absentes, les outils ajoutés sans preuve et les incertitudes préservées. Quelle étape gagnerait à rester sous le contrôle du lecteur ?

## Ressources — Tous niveaux

- [Comparer le comptage lexical et la recherche par similarité](../../Corrections/ateliers-avances/01-matching-cv/README.md)
- [Contrôler le passage d’un extrait à une conclusion](../../05-projets-avances/analyse-documents/README.md)
