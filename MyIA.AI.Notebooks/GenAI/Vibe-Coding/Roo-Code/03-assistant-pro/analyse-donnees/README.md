# Analyser les ventes avec Roo — Février est-il en hausse ?

[← Assistance professionnelle](../README.md) · [Données](exemple-dataset.csv) · [Présentations →](../presentations/README.md)

Sur la deuxième diapositive, les ventes de février progressent de 4,6 %. Vous ouvrez le CSV, additionnez toutes les lignes de janvier, puis celles de février. Vous trouvez 165 300 € et 105 000 €. Comment le même fichier peut-il raconter une hausse et une baisse ?

Avant de demander un graphique à Roo, vous allez retrouver les lignes que l’auteur de la présentation a pu retenir. Puis vous examinerez ce qu’une ligne du fichier permet de dire sur les ventes et sur les personnes qui ont acheté.

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture).

- **Pour explorer le fichier**, suivez le [parcours](#parcours-principal--découverte) dans un tableur ou avec Python.
- **Pour retrouver les montants des diapositives**, préparez [votre copie](#installation--une-copie-du-csv) et [reconstituez la sélection](#approfondissements--retrouver-les-seize-lignes).
- **Pour choisir une suite à l’analyse**, partez des [questions que les données laissent ouvertes](#pour-aller-plus-loin--recherche).

## Parcours principal — Découverte

Ouvrez le [jeu de ventes](exemple-dataset.csv) à côté de la [présentation en Markdown](presentation-ventes-t1-2024.md). Une ligne décrit une date, une région et une catégorie. Elle donne aussi les ventes, un nombre de clients, le prix moyen, la marge, le coût marketing et une mesure de satisfaction.

| Étape | Contrôle à effectuer | Ce qu'on y apprend |
|---|---|---|
| Explorer | Compter les lignes et les colonnes avant tout filtre | Reconnaître la population réellement chargée |
| Préparer | Examiner les triplets date, région et catégorie | Repérer des absences que la recherche de cellules vides ignore |
| Comparer | Retenir les mêmes régions et catégories pour chaque mois | Mesurer une évolution à périmètre constant |
| Vérifier | Refaire les sommes par catégorie puis par région | Retrouver la ligne d’un rapport qui demande une correction |
| Présenter | Nommer les mois et les groupes représentés | Donner au lecteur les moyens de reproduire le résultat |

### Chercher les lignes qui manquent

Le CSV couvre six régions et cinq catégories sur l’année 2024. Un contrôle des cellules vides ne signale rien. Regardez maintenant combien de lignes portent une date de janvier. Vous en trouverez 30, contre 12 en février.

> Lis l’en-tête et donne la liste des couples région et catégorie observés en janvier, puis en février. Indique les couples absents du second mois. Laisse les données intactes et propose deux explications possibles à ces absences.

Une catégorie a pu sortir du périmètre de collecte ou n’enregistrer aucune vente. Si vous remplissiez d’office les lignes manquantes avec des zéros, vous choisiriez déjà une explication. Commencez par comparer ce que le fichier renseigne pour les deux mois.

### Faire varier le périmètre

| Lignes retenues | Janvier 2024 | Février 2024 |
|---|---:|---:|
| Toutes les lignes de chaque mois | 165 300 € | 105 000 € |
| Électronique et Mobilier, six régions | 99 500 € | 105 000 € |
| Électronique et Mobilier, Nord, Sud, Est et Ouest | 71 500 € | 74 800 € |

Sur la dernière ligne, le gain atteint 3 300 €. Divisé par les 71 500 € de janvier, il donne les **4,6 %** des diapositives. La ligne précédente montre que l’ajout du Centre et du Nord-Est change à la fois le total de départ et la croissance mesurée. Quelle comparaison présenteriez-vous à la personne chargée de ces six régions ?

## Installation — Une copie du CSV

Placez `exemple-dataset.csv` dans un répertoire d’essai neuf. Dans un tableur, indiquez la virgule comme séparateur de champs et le point comme séparateur décimal. Pour le contrôle ci-dessous, utilisez Python 3 et sa bibliothèque standard. Enregistrez le bloc dans `verifier.py` et lancez `python verifier.py` à côté du CSV.

Si vous utilisez Roo Code, ouvrez ce répertoire dans VS Code. Demandez à l’assistant de rendre les critères de sélection visibles dans le programme. L’[analyse d’exemple](analyse-exemple.md) propose des graphiques avec pandas, Matplotlib et seaborn. Ses liens vers des images d’illustration ne remplacent pas les figures que vous générerez à partir de votre copie.

## Approfondissements — Retrouver les seize lignes

Le chargement indiqué dans l’analyse d’exemple lit tout le fichier. L’aperçu reproduit dans le document se limite à deux mois et ne montre que six des neuf colonnes. Voici une sélection explicite qui retrouve les totaux des diapositives en conservant toutes les colonnes.

```python
import csv
from collections import Counter

with open("exemple-dataset.csv", encoding="utf-8-sig", newline="") as f:
    lignes = list(csv.DictReader(f))

regions = {"Nord", "Sud", "Est", "Ouest"}
categories = {"Electronique", "Mobilier"}
selection = [
    ligne for ligne in lignes
    if ligne["region"] in regions and ligne["categorie"] in categories
    and ligne["date"][:7] in {"2024-01", "2024-02"}
]

par_mois = Counter()
par_categorie = Counter()
for ligne in selection:
    montant = int(ligne["ventes"])
    par_mois[ligne["date"][:7]] += montant
    par_categorie[ligne["categorie"]] += montant

print(len(lignes), len(selection))
print(sorted(par_mois.items()))
print(sorted(par_categorie.items()))
assert sum(par_mois.values()) == sum(par_categorie.values()) == 146300
```

Le calcul donne **83 200 € en Électronique et 63 100 € en Mobilier**. Dans l’analyse d’exemple, comparez ces résultats aux lignes qui annoncent 73 200 € et 53 800 €. Les écarts atteignent respectivement 10 000 € et 9 300 €. En revanche, si vous additionnez les cases du tableau croisé situé juste en dessous, vous retrouverez les deux montants calculés par le script.

Pour le graphique, choisissez deux barres par mois, une pour chaque catégorie. Le Mobilier passe de 30 400 € à 32 700 €. Sur les 3 300 € de progression, il explique arithmétiquement 2 300 €. À ce stade, vous savez **où** se trouve la hausse. Pour savoir **pourquoi**, vous auriez besoin d’autres observations.

### Où est passé le mois de mars ?

Ajoutez `"2024-03"` à la sélection. Avant de relancer, adaptez le dernier contrôle au nouveau total. Sur les mêmes quatre régions et deux catégories, mars apporte 80 000 € et le trimestre atteint 226 300 €. Le titre « T1 2024 » prend alors son sens. Si vous gardez les deux premiers mois, donnez leurs noms dans le titre.

## Pour aller plus loin — Recherche

Sur le périmètre des diapositives, la somme de la colonne `clients` passe de 378 à 396. Pourrait-on écrire que l’entreprise a acquis 18 nouveaux clients ? Le fichier ne fournit ni identifiant individuel ni date du premier achat. Une même personne peut apparaître dans plusieurs catégories. Demandez à Roo de proposer un libellé fidèle à la mesure et le complément de données nécessaire pour étudier l’acquisition.

Avant une segmentation ou une prévision, définissez l’objet du modèle. Un regroupement de lignes décrirait des combinaisons de régions, de catégories et de dates. Pour prédire des ventes futures, réservez les dates les plus récentes à l’évaluation et contrôlez que les groupes comparés existent encore. À quelle erreur vous exposerait une séparation aléatoire des lignes d’un même mois ?

## Ressources — Tous niveaux

- [Analyse d’exemple](analyse-exemple.md) pour reprendre les regroupements, la carte thermique et le nuage de points.
- [Diapositives Markdown](presentation-ventes-t1-2024.md), [version HTML](presentation-ventes-t1-2024.html) et [guide de présentation](presentation-README.md) pour comparer les titres, les graphiques et les notes orales.
- [Analyse scriptée des ventes trimestrielles](../demo-1-analyse/README.md) pour travailler sur un autre fichier où la période disponible change.
- [pandas](https://pandas.pydata.org/docs/), [Matplotlib](https://matplotlib.org/stable/), [seaborn](https://seaborn.pydata.org/examples/index.html) et [scikit-learn](https://scikit-learn.org/stable/) pour prolonger l’exploration.
