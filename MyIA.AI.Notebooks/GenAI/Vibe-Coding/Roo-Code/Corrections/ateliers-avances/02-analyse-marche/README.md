# Atelier 2 : Analyse de la Tension du Marché de l'IT avec des Données Structurées

[↑ Roo Code](../../../README.md) · [Retrouver l’énoncé](../../../ateliers-avances/02-analyse-marche/README.md) · [← Lire un score](../01-matching-cv/README.md) · [Examiner les dossiers produits →](../03-generation-dc/README.md)

La seconde offre disait bien ` python ;Java`. Il a suffi de changer la manière de découper le champ pour que Java fasse son entrée dans le classement. Pourtant, à la lecture du rapport corrigé, une autre question devient plus difficile. Combien de personnes sont disponibles pour les missions ouvertes ?

La comparaison des deux programmes apprend à contrôler séparément ce qui entre dans un calcul, ce qui en sort et ce que le rapport choisit de montrer.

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

Les fichiers de données se trouvent dans le répertoire `data_metier_csv/` :
-   [`Marché (scraping).csv`](../../../ateliers-avances/data_metier_csv/March%C3%A9%20(scraping).csv): Données sur les offres d'emploi du marché IT.
-   [`Indicateurs internes.csv`](../../../ateliers-avances/data_metier_csv/Indicateurs%20internes.csv): Données sur les missions ouvertes et les consultants disponibles.

## 5. Livrables Attendus

-   L'exécution réussie du script `analyse_marche.py`.
-   Un **rapport d'analyse affiché dans le terminal**, montrant les compétences clés du marché et les besoins internes.

## 6. Instructions d'Exécution

1.  **Assurez-vous d'avoir Python et pandas installés :**
    ```bash
    pip install pandas
    ```

2.  **Exécutez le script d'analyse :**
    Ouvrez un terminal dans le répertoire `ateliers/02-analyse-marche/` et exécutez la commande suivante :
    ```bash
    python analyse_marche.py
    ```

3.  **Analysez les résultats :**
    Observez le rapport généré dans la console. Il vous donnera un aperçu des tendances du marché et des besoins de l'entreprise.

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture).

- **Pour retrouver Java**, suivez la transformation de la deuxième cellule.
- **Pour vérifier le corrigé**, appelez ses fonctions avec des tableaux en mémoire.
- **Pour concevoir un rapport utile**, cherchez les informations perdues entre les données internes et l’écran.

## Parcours principal — Découverte

| Étape | Support | Ce qu'on y apprend | Contrôle |
|---|---|---|---|
| Identifier les champs | [Plan](plan.md) et [offres](../../../ateliers-avances/data_metier_csv/March%C3%A9%20%28scraping%29.csv) | Comparer les noms prévus aux en-têtes disponibles. | `Compétences demandées` et son séparateur. |
| Nettoyer | [Version initiale](../../../ateliers-avances/02-analyse-marche/analyse_marche.py) et [corrigé](analyse_marche.py) | Distinguer découpage, retrait des blancs et passage en minuscules. | Le compte de chaque libellé. |
| Filtrer | [Indicateurs](../../../ateliers-avances/data_metier_csv/Indicateurs%20internes.csv) | Comprendre ce que deviennent les valeurs illisibles. | Les lignes retenues et les cas à examiner. |
| Présenter | [Fonction de rapport](analyse_marche.py) | Retrouver les données visibles après sélection. | Une question à laquelle la sortie ne répond plus. |

### Une cellule, deux façons de la lire

Le premier programme cherche la suite exacte `; `. Le corrigé sépare les valeurs à chaque `;`, retire les espaces aux extrémités, passe les mots en minuscules et écarte les éléments vides. Les deux écritures de Python se rejoignent et Java devient un élément distinct.

Le [plan de travail](plan.md) évoque aussi une colonne `technologies` et des termes séparés par des virgules. Pour reproduire le programme, suivez les champs de ses fonctions et les en-têtes des CSV. La virgule sépare ici les colonnes du fichier. Le point-virgule sépare des valeurs dans une même colonne.

## Installation — Tester les fonctions sans déplacer les données

Depuis ce dossier, utilisez Python avec pandas et ouvrez un interpréteur ou un carnet dont le répertoire courant contient `analyse_marche.py`. L’import permet d’essayer les fonctions sans lancer la lecture des fichiers.

```python
import pandas as pd
from analyse_marche import (
    analyser_competences_marche,
    analyser_besoins_internes,
    generer_rapport_console,
)

offres = pd.DataFrame({
    "Compétences demandées": ["Python; SQL", " python ;Java", "SQL", None]
})
interne = pd.DataFrame({
    "Profil": ["Études", "Exploitation"],
    "Missions ouvertes": [2, 0],
    "Consultants disponibles": [1, 3],
})

mentions = analyser_competences_marche(offres)
besoins = analyser_besoins_internes(interne.copy())
assert mentions.to_dict() == {"python": 2, "sql": 2, "java": 1}
assert besoins == ["Études"]
generer_rapport_console(mentions, besoins)
```

Le test accepte les deux ordres possibles entre Python et SQL. La cellule vide ne contribue à aucun compte. Le rapport affiche le nom du profil « Études ». Pour retrouver les deux missions ouvertes et la personne disponible, il faut revenir au tableau `interne`.

Si vous lancez directement le script du corrigé, `DATA_DIR` vise `Corrections/ateliers/data_metier_csv/`. Les fichiers communs sont dans [le dossier de l’énoncé](../../../ateliers-avances/data_metier_csv/). Pour un essai sur fichiers, passez explicitement les chemins de vos copies à `charger_donnees`. En cas de fichier absent, la fonction renvoie un tableau vide et le programme principal ne produit pas de rapport.

## Approfondissements — Une mission inconnue vaut-elle zéro ?

Remplacez la première valeur de `Missions ouvertes` par un point d’interrogation dans un nouveau tableau. Le programme convertit les entrées illisibles en valeurs manquantes puis les remplace par zéro. La ligne disparaît de la sélection, exactement comme celle d’un profil dont on sait qu’il n’a aucune mission ouverte.

Proposez une seconde sortie qui conserve ces cas à vérifier. Relisez aussi la fonction qui rassemble les compétences de toutes les offres en une seule chaîne. Une fois la chaîne découpée, comment reconnaître deux mentions de SQL provenant de la même offre ?

## Pour aller plus loin — Recherche

Construisez deux petits corpus qui ont les mêmes nombres de mentions mais des nombres différents d’offres mentionnant chaque compétence. Quel classement choisiriez-vous pour décrire la diffusion d’une compétence ? Indiquez l’identifiant qu’il faut conserver pendant le nettoyage pour pouvoir refaire ce calcul.

## Ressources — Tous niveaux

- [Exemple minimal et rapport attendu avant nettoyage](../../../ateliers-avances/02-analyse-marche/README.md)
- [Comparer les conséquences de deux représentations du même texte](../01-matching-cv/README.md)
