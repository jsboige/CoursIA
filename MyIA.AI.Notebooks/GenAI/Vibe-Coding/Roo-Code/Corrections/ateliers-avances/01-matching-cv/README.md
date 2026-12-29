# Atelier 1 : Matching CV / Fiche de Poste

[↑ Roo Code](../../../README.md) · [Retrouver l’énoncé](../../../ateliers-avances/01-matching-cv/README.md) · [Examiner le comptage des offres →](../02-analyse-marche/README.md)

A vient de préciser que ses requêtes sont écrites en SQL. Vous relancez la comparaison avec la mission de l’observatoire. La ligne de résultat porte toujours le score 1. Où la nouvelle information s’est-elle perdue ?

Le premier programme ne lit qu’une colonne du profil pour calculer son score. Le second intègre les expériences dans un texte plus long et recherche les profils dont la représentation numérique est proche de celle de l’offre. Pour comprendre ce que change ce passage à la similarité, commencez par retrouver exactement le premier résultat.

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

- **Pour refaire le calcul**, suivez la construction des ensembles dans `match.py`.
- **Pour comparer les méthodes**, repérez les champs qui entrent dans la recherche et ceux qui identifient les lignes en sortie.
- **Pour relire une synthèse**, revenez aux extraits des deux documents avant d’accepter une justification.

## Parcours principal — Découverte

| Étape | Support | Ce qu'on y apprend | Vérification |
|---|---|---|---|
| Définir les mots retenus | [Plan initial](plan.md) et [programme lexical](match.py) | Comprendre l’effet d’un lexique limité. | Les mots trouvés dans chaque champ. |
| Lire une ligne | [Premier fichier de résultats](results.csv) | Interpréter le nombre de mots partagés. | Le sens de `match_score` et des identifiants. |
| Élargir la recherche | [Second plan](plan_v2.md) et [programme de similarité](match_v2.py) | Repérer les textes convertis en vecteurs. | La requête et le texte du profil. |
| Interpréter la sortie | [Résultats de la seconde version](results_v2.csv) | Comprendre le seuil et la limite de résultats. | Les raisons possibles d’une ligne absente. |

### Pourquoi le premier résultat reste à un

Dans `match.py`, l’offre apporte deux champs, `Description brute` et `Compétences clés`. Le programme réunit les mots du lexique trouvés dans les deux. « Analyser avec Python » et « Python et SQL » donnent ainsi l’ensemble `{python, sql}`. La répétition de Python disparaît.

Pour le profil, seul `Compétences` intervient dans la comparaison. « Python et Agile » donne `{python, agile}`. L’intersection contient un seul élément, `python`. Sur les exemples fictifs A et B, vous retrouvez donc deux scores de 1. Un troisième texte contenant uniquement « Tableur » dans ce champ disparaît du fichier, car le programme n’écrit que les scores strictement positifs.

Modifier `Expériences clés` ou `Séniorité` laisse le calcul intact. Ajoutez maintenant SQL dans `Compétences` et refaites l’intersection. Quel champ faudrait-il examiner pour comprendre ce que la personne a réellement réalisé avec cet outil ?

### Changer de représentation

Dans `match_v2.py`, le texte du profil réunit le poste, les expériences et les compétences. La requête associe le titre de la mission, sa description et ses compétences clés. La recherche demande au plus cinq résultats avec un seuil de pertinence fixé à 0,7. Le programme arrondit les valeurs qu’il écrit à quatre décimales.

La nouvelle phrase de A fait désormais partie du texte envoyé pour obtenir un vecteur. Le sens et l’amplitude d’une éventuelle variation du score restent à observer. Le seuil de 0,7 ne donne aucune probabilité de réussite dans la mission.

## Installation — Refaire le premier essai hors ligne

Dans un répertoire vide, créez `ateliers/data_metier_csv/` pour les entrées et `exercice-1-v2/` pour les résultats. Copiez `match.py` à la racine de cet essai. Utilisez Python avec pandas et créez ces deux petits fichiers UTF-8 dans le dossier des entrées.

**Base consultants.csv**

```csv
Nom,Compétences
A,Python et Agile
B,Python et Agile
C,Tableur
```

**Fiches de poste client.csv**

```csv
Titre,Description brute,Compétences clés
Observatoire,Analyser avec Python,Python et SQL
```

Exécutez `python match.py` depuis la racine de l’essai. Ouvrez `exercice-1-v2/results.csv`. Les colonnes appelées `consultant_id` et `job_id` reprennent le nom et le titre. Gardez les identifiants fictifs.

## Approfondissements — Retrouver la même paire

La seconde version cherche ses entrées dans `exercice-1-v2/data/`. Pour adapter le petit essai, il faudrait encore ajouter `Poste` et `Expériences clés` au fichier des profils. La sortie `results_v2.csv` présente les colonnes `job_id`, `consultant_id` et `score_de_similarite`. Le programme utilise la colonne `ID` quand elle existe et, à défaut, l’index de ligne. Que devient cet index si vous triez les données avant la lecture ? Préparez une correspondance stable avant de rapprocher deux résultats.

Les fichiers présents témoignent d’essais antérieurs. La seconde version suppose notamment un service de calcul de vecteurs, des paramètres d’accès et des bibliothèques compatibles. La mémoire de recherche est temporaire, mais la conversion des textes peut faire intervenir un service distant. La lecture du code suffit pour cet exercice.

## Pour aller plus loin — Recherche

Préparez une reformulation fidèle et une négation qui reprend les mêmes mots. Pour chacune, prédisez le score lexical et indiquez ce que la synthèse devrait impérativement signaler. Comment vérifieriez-vous la qualité des justifications indépendamment de l’ordre des résultats ?

## Ressources — Tous niveaux

- [Notes sur la recherche vectorielle](recherche_v2.md)
- [Énoncé et rapport argumenté attendu](../../../ateliers-avances/01-matching-cv/README.md)
- [Relier une phrase de dossier à sa source](../../../ateliers-avances/03-generation-dc/README.md)
