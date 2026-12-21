# Corrigé de l’analyse de marché — Quand Java réapparaît

[↑ Roo Code](../../../README.md) · [Retrouver l’énoncé](../../../ateliers-avances/02-analyse-marche/README.md) · [← Lire un score](../01-matching-cv/README.md) · [Examiner les dossiers produits →](../03-generation-dc/README.md)

La seconde offre disait bien ` python ;Java`. Il a suffi de changer la manière de découper le champ pour que Java fasse son entrée dans le classement. Pourtant, à la lecture du rapport corrigé, une autre question devient plus difficile. Combien de personnes sont disponibles pour les missions ouvertes ?

La comparaison des deux programmes apprend à contrôler séparément ce qui entre dans un calcul, ce qui en sort et ce que le rapport choisit de montrer.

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
