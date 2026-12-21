# Corrigé de la comparaison de CV — Ce que le score a lu

[↑ Roo Code](../../../README.md) · [Retrouver l’énoncé](../../../ateliers-avances/01-matching-cv/README.md) · [Examiner le comptage des offres →](../02-analyse-marche/README.md)

A vient de préciser que ses requêtes sont écrites en SQL. Vous relancez la comparaison avec la mission de l’observatoire. La ligne de résultat porte toujours le score 1. Où la nouvelle information s’est-elle perdue ?

Le premier programme ne lit qu’une colonne du profil pour calculer son score. Le second intègre les expériences dans un texte plus long et recherche les profils dont la représentation numérique est proche de celle de l’offre. Pour comprendre ce que change ce passage à la similarité, commencez par retrouver exactement le premier résultat.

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
