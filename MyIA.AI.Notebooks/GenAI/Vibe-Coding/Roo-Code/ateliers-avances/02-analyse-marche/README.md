# Atelier 2 : Analyse de la Tension du Marché de l'IT avec des Données Structurées

[↑ Roo Code](../../README.md) · [← Comparer des textes](../01-matching-cv/README.md) · [Étudier le corrigé](../../Corrections/ateliers-avances/02-analyse-marche/README.md) · [Préparer un dossier →](../03-generation-dc/README.md)

Sur trois offres, vous voyez deux mentions de Python. Le rapport en compte une seule. Avant de chercher un défaut dans le classement, vérifiez si le point-virgule est suivi d’une espace et si Python s’écrit toujours avec une majuscule.

Dans cet atelier, vous allez suivre une compétence depuis une cellule de fichier CSV jusqu’au tableau affiché dans le terminal. Vous lirez ensuite un second tableau, consacré aux missions ouvertes. Pour savoir si l’équipe peut répondre à la demande, il faudra préciser ce qui permettrait de rapprocher les deux.

## 1. Contexte Métier

Pour rester compétitives, les ESN comme Pauwels Consulting doivent avoir une compréhension fine et actualisée du marché de l'emploi IT. Croiser les **tendances du marché externe** avec nos **capacités et besoins internes** est crucial. Par exemple, savoir si nous avons les consultants disponibles pour répondre à une forte demande sur une technologie spécifique nous permet d'être plus réactifs.

L'objectif de cet atelier est d'automatiser l'analyse croisée de données de marché pré-collectées et d'indicateurs internes pour en extraire des insights stratégiques.

## 2. Objectifs Pédagogiques

À la fin de cet atelier, vous saurez utiliser un script Python avec `pandas` pour :
- **Lire et manipuler des données** depuis des fichiers CSV.
- **Nettoyer et structurer** des jeux de données hétérogènes.
- **Effectuer des analyses croisées** entre différentes sources de données.
- **Calculer des statistiques descriptives** (comptages, moyennes, etc.).
- **Générer un rapport d'analyse** synthétique directement dans la console.

## 3. Description du Scénario

Votre mission est d'utiliser le script `analyse_marche.py` pour analyser deux jeux de données :
1.  **Données du marché :** Un fichier CSV contenant des offres d'emploi scrapées.
2.  **Indicateurs internes :** Un fichier CSV listant les besoins en missions et les consultants disponibles.

Le script exécute les tâches suivantes :
- Il charge les deux jeux de données.
- Il identifie et affiche les **5 compétences les plus recherchées** sur le marché.
- Il liste les **profils pour lesquels des missions sont ouvertes** en interne.
- Il présente un résumé de ces informations pour une prise de décision rapide.

## 4. Données d'Entrée

Les fichiers de données se trouvent dans le répertoire `ateliers-avances/data_metier_csv/` :
-   [`Marché (scraping).csv`](../data_metier_csv/Marché%20(scraping).csv): Données sur les offres d'emploi du marché IT.
-   [`Indicateurs internes.csv`](../data_metier_csv/Indicateurs%20internes.csv): Données sur les missions ouvertes et les consultants disponibles.

## 5. Livrables Attendus

-   L'exécution réussie du script `analyse_marche.py`.
-   Un **rapport d'analyse affiché dans le terminal**, montrant les compétences clés du marché et les besoins internes.

## 6. Instructions d'Exécution

1.  **Assurez-vous d'avoir Python et pandas installés :**
    ```bash
    pip install pandas
    ```

2.  **Exécutez le script d'analyse :**
    Ouvrez un terminal dans le répertoire `Roo-Code/ateliers-avances/02-analyse-marche/` et exécutez la commande suivante :
    ```bash
    python analyse_marche.py
    ```

3.  **Analysez les résultats :**
    Observez le rapport généré dans la console. Il vous donnera un aperçu des tendances du marché et des besoins de l'entreprise.

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture).

- **Pour une première lecture**, faites le décompte à la main sur les trois offres fictives.
- **Pour reproduire le rapport**, préparez une copie du script et les deux fichiers d’essai.
- **Pour interpréter les résultats**, distinguez une mention, une offre et une mission ouverte.

## Parcours principal — Découverte

| Étape | Support | Ce qu'on y apprend | Résultat à observer |
|---|---|---|---|
| Lire les offres | [Fichier de marché](../data_metier_csv/March%C3%A9%20%28scraping%29.csv) | Repérer la colonne qui contient plusieurs compétences. | Les séparateurs employés. |
| Compter | [Script de l’atelier](analyse_marche.py) | Suivre le découpage puis le passage à une ligne par élément. | Les libellés les plus fréquents. |
| Filtrer | [Indicateurs internes](../data_metier_csv/Indicateurs%20internes.csv) | Appliquer une condition au nombre de missions ouvertes. | Les profils retenus et les effectifs associés. |
| Relire | [Corrigé](../../Corrections/ateliers-avances/02-analyse-marche/README.md) | Distinguer une convention de saisie d’une différence de compétence. | Une explication de l’écart de comptage. |

### Lire les trois offres à voix haute

Imaginez que les cellules de la colonne `Compétences demandées` contiennent successivement `Python; SQL`, ` python ;Java` et `SQL`. Vous reconnaissez deux mentions de Python, deux de SQL et une de Java. Écrivez ce résultat avant d’exécuter le programme.

Dans le script, `str.split('; ')` attend un point-virgule suivi d’une espace. La deuxième cellule reste d’un seul tenant. Après `explode`, qui transforme chaque élément d’une liste en ligne, le comptage retrouve deux fois SQL, une fois Python et une fois le libellé composite. Où est passé Java dans le rapport ?

### Passer de la compétence au besoin

Le tableau interne décrit des profils. Si le profil « Études » compte deux missions ouvertes pour une personne disponible et « Exploitation » aucune mission pour trois personnes disponibles, quelle ligne attendez-vous après le filtre `Missions ouvertes > 0` ?

Retrouvez les deux profils dans l’aperçu, puis cherchez-les dans la partie consacrée aux missions ouvertes. L’affichage conserve les effectifs de la ligne retenue. Aucune colonne ne permet encore de dire lesquelles de ces missions mobilisent Python.

## Installation — Reproduire le rapport dans le terminal

Utilisez Python avec pandas. Dans un répertoire d’essai, créez deux sous-dossiers voisins, `02-analyse-marche` et `data_metier_csv`. Copiez [analyse_marche.py](analyse_marche.py) dans le premier. Enregistrez les deux fichiers suivants en UTF-8 dans le second. Conservez les espaces et les guillemets de la deuxième offre.

**Marché (scraping).csv**

```csv
Compétences demandées
Python; SQL
" python ;Java"
SQL
```

**Indicateurs internes.csv**

```csv
Profil,Missions ouvertes,Consultants disponibles
Études,2,1
Exploitation,0,3
```

Depuis le répertoire d’essai, lancez les commandes suivantes. La première sert si pandas manque dans votre environnement Python.

```bash
python -m pip install pandas
python 02-analyse-marche/analyse_marche.py
```

Le programme construit les chemins à partir de son emplacement. Il travaille sur des données déjà collectées. Le livrable est le rapport affiché dans le terminal. Conservez-le avec votre décompte manuel et une explication de la ligne inattendue.

## Approfondissements — Une offre qui se répète

Ajoutez une offre dont le champ contient `SQL; SQL`. De combien le compteur de SQL augmente-t-il ? Refaites le calcul en donnant à chaque offre au plus une voix par compétence. Pour répondre à la question du titre, à quel moment faudrait-il éliminer les répétitions ?

Le classement affiche au plus cinq libellés. Si plusieurs compétences sont à égalité au dernier rang, indiquez la règle de sélection que vous souhaitez appliquer avant de présenter le résultat.

## Pour aller plus loin — Recherche

Proposez une table qui relie chaque mission aux compétences qu’elle demande et à la période concernée. Quelle autre information faudrait-il recueillir sur la disponibilité pour étudier une tension du marché ? Expliquez pourquoi deux classements côte à côte ne suffisent pas à la mesurer.

## Ressources — Tous niveaux

- [Comparer les fonctions de nettoyage et de filtrage](../../Corrections/ateliers-avances/02-analyse-marche/analyse_marche.py)
- [Contrôler la définition d’un indicateur dans un rapport](../../05-projets-avances/analyse-documents/README.md)
