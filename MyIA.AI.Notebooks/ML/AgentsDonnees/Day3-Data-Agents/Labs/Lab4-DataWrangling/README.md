# Atelier 4 — Où sont passées les ventes du 4 octobre ?

[← Atelier 3 — Les candidatures](../../../Day2-Document-Agents/Labs/Lab3-CV-Screening/README.md) · [↑ Agents de données](../../../README.md) · [Atelier 5 — Les graphiques →](../Lab5-Viz-ML/README.md)

Le 4 octobre, quatre articles à 120 ont été vendus. Leur montant entre dans le chiffre d'affaires de la catégorie Électronique. Si vous demandez maintenant à pandas de grouper les mêmes transactions par date, les 480 disparaissent. Comment une vente peut-elle compter dans un total et manquer dans l'autre ?

La troisième journée commence par un fichier assez petit pour refaire les calculs à la main. Si vous savez filtrer un tableau comme dans [l'atelier 1](../../../Day1-Foundations/Labs/README.md), vous pouvez suivre ici le destin de chaque ligne.

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture). Parcourez d'abord [les transactions](transactions.csv). Pour expliquer l'écart, comparez [les regroupements](#le-total-dépend-de-la-clé). Pour juger la méthode, demandez-vous quelles lignes décrivent vraiment la même vente.

## Parcours principal — Licence

| # | Notebook | Ce qu'on y apprend | Public | Pour approfondir |
|---|---|---|---|---|
| 04 | [Préparer les transactions avec pandas](AgD-04-DataWrangling-Python.ipynb) · [jumeau C#](AgD-04-DataWrangling-CSharp.ipynb) | Diagnostiquer les valeurs absentes, choisir une règle de remplacement et vérifier les agrégats après conversion. | Bases de pandas | [Retrouver les 480](#le-total-dépend-de-la-clé) |

Le carnet s'ouvre sur la « règle des 80/20 », selon laquelle la préparation des données prend l'essentiel du temps d'un projet. Ici, trois décisions transforment le tableau initial.

1. **Quantité.** La transaction D404 n'indique aucune quantité. Le carnet l'écarte. La seule ligne Jardin disparaît avec elle. Le chiffre d'affaires de cette catégorie reste inconnu.
2. **Prix.** Pour A101, les deux prix renseignés valent 120. Leur moyenne complète la vente du 2 octobre. Trois unités à ce prix ajoutent 360 au total.
3. **Date.** Deux apostrophes entourent la date de la vente de quatre A101. Avec `errors='coerce'`, la conversion du carnet inscrit `NaT`, la valeur manquante des dates. Le second `info()` compte cinq dates renseignées sur six lignes.

## Approfondissements — Licence avancée

### Le total dépend de la clé

Le carnet multiplie la quantité par le prix unitaire puis regroupe les montants par catégorie. La sortie donne 1 440 en électronique, 248 en livres et 151,80 pour la maison. Vérifiez la somme, puis changez de clé de regroupement dans une cellule libre.

```python
print(df["chiffre_affaires"].sum())
print(df.groupby("date")["chiffre_affaires"].sum().sum())
print(df.groupby("date", dropna=False)["chiffre_affaires"].sum())
```

Le premier calcul donne 1 839,80 et le deuxième 1 359,80. Le troisième rend visible le groupe sans date, pour 480. Il explique l'écart. Pour retrouver le jour de la vente, il faut encore revenir à la chaîne de caractères du fichier brut.

## Installation — tous niveaux

Ouvrez Jupyter dans le dossier du carnet avec Python 3.10 ou plus récent et pandas. Conservez [le CSV](transactions.csv) (colonnes `date`, `id_produit`, `categorie`, `quantite`, `prix_unitaire`) tel quel pour reproduire le diagnostic. Les [dépendances communes](../../../requirements.txt) servent aussi aux ateliers suivants.

## Pour aller plus loin — Recherche

Après la préparation guidée, trois exercices à compléter passent du mois de vente aux valeurs atypiques repérées par l'écart interquartile, puis aux doublons. Le fichier initial ne contient aucun doublon. Le dernier exercice crée une copie où la première transaction réapparaît avec une quantité de sept au lieu de cinq. Même produit, même jour. Quelle information permettrait de distinguer une correction de saisie d'une seconde vente ?

Le fichier nettoyé reste trop petit pour qu'un modèle s'y évalue : l'[atelier 5](../Lab5-Viz-ML/README.md) en reprend les courbes puis change de jeu pour la classification.

## Ressources — tous niveaux

[L'atelier 5 change la règle de prix](../Lab5-Viz-ML/README.md) · [L'atelier 7 confie le calcul à un agent](../Lab7-Data-Analysis-Agent/README.md)
