# ACIC 2016 — Comment évaluer un effet que l’on n’observe jamais en entier ?

[↑ Causalité](../../README.md) · [Retrouver l’expérience dans le carnet 10b](../../Causalite-10b-ML-CATE-CFRNet-TARNet-Python.ipynb)

Un modèle prédit exactement l’effet moyen d’une intervention. A-t-il aussi repéré les situations où elle change le plus le résultat ? Pour mettre les deux questions à l’épreuve, il suffit d’un modèle très simple qui donne la même réponse à tout le monde.

Le défi ACIC 2016 part de caractéristiques observées sur des données réelles. Un simulateur attribue ensuite le traitement et produit les réponses potentielles. On peut ainsi cacher une partie des réponses pendant l’apprentissage, puis ouvrir le corrigé pour mesurer les erreurs. C’est le principe de ce jeu de données semi-synthétique.

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture).

- **Pour comprendre les fichiers**, suivez une ligne de la table des caractéristiques jusqu’à la réponse visible par le modèle.
- **Pour refaire un calcul**, utilisez les espérances du simulateur et mesurez ce que coûte une prédiction constante.
- **Pour comparer les méthodes**, ouvrez la section 8 du carnet et gardez le même scénario d’une ligne à l’autre.

## Parcours principal — Découverte

| Étape | Fichier | Ce qu'on y apprend | Question à vérifier |
|---|---|---|---|
| Décrire les unités | [x.csv](x.csv) | Lire les variables numériques, binaires et catégorielles. | L’ordre des lignes a-t-il été conservé ? |
| Reconstituer la réponse | [Scénario 1](zymu_1.csv) | Choisir le résultat observable à partir du traitement reçu. | Quelle colonne faut-il masquer pour chaque ligne ? |
| Changer de simulation | [Scénario 5](zymu_5.csv) et [scénario 10](zymu_10.csv) | Faire varier le mécanisme de traitement et de réponse sur les mêmes caractéristiques. | Comment évolue la dispersion des effets ? |
| Évaluer | [Carnet sur TARNet et CFRNet](../../Causalite-10b-ML-CATE-CFRNet-TARNet-Python.ipynb) | Distinguer une erreur moyenne des erreurs commises sur les profils. | Le classement dépend-il du critère ? |

### Ce que voit le modèle

À chaque ligne de `x.csv` correspond la ligne de même position dans le fichier du scénario. Si vous mélangez les lignes pour préparer un apprentissage, appliquez la même permutation aux deux tables. Le carnet transforme les catégories de `x_2`, `x_21` et `x_24` en colonnes indicatrices.

La variable `z` indique le traitement reçu. Lorsque `z` vaut 1, conservez `y1` comme réponse observée. Sinon, conservez `y0`. Ces deux résultats potentiels contiennent du bruit. Les colonnes `mu0` et `mu1` donnent leurs espérances conditionnelles. Réservez-les à l’évaluation, avec la réponse potentielle masquée.

### Le modèle qui connaît déjà la moyenne

Calculez l’effet conditionnel de référence `tau = mu1 - mu0`. Imaginez maintenant que vous puissiez annoncer sa moyenne pour chaque ligne. L’erreur sur l’effet moyen, ou ATE, est nulle par construction. Pourtant, à chaque fois que `tau` s’écarte de cette moyenne, la prédiction se trompe.

Dans le carnet, la PEHE est la racine de la moyenne des erreurs quadratiques sur ces effets conditionnels. Si la moyenne et l’erreur sont calculées sur les mêmes lignes, la PEHE de cette constante vaut exactement l’écart-type de `tau` sur ces lignes. Pour reproduire cette référence sur les données de test du carnet, limitez les deux calculs au même échantillon de test. Cette référence utilise le corrigé du simulateur. Elle sert à comprendre la mesure d’erreur.

## Installation — Refaire le calcul avec Python

Depuis ce dossier, le module `csv` et les fonctions statistiques de Python suffisent. La fonction `pstdev` utilise le nombre de lignes comme diviseur, comme le calcul de référence du carnet.

```python
import csv
from statistics import mean, pstdev

with open("x.csv", encoding="utf-8-sig", newline="") as fichier:
    table = csv.reader(fichier)
    colonnes = next(table)
    effectif = sum(1 for _ in table)
    print(effectif, "unités et", len(colonnes), "variables")

for scenario in (1, 5, 10):
    with open(f"zymu_{scenario}.csv", encoding="utf-8-sig", newline="") as fichier:
        effets = [float(ligne["mu1"]) - float(ligne["mu0"])
                  for ligne in csv.DictReader(fichier)]
    assert len(effets) == effectif
    print(scenario, round(mean(effets), 3), round(pstdev(effets), 2))
```

| Scénario | Effet moyen de référence | PEHE de la constante |
|---|---:|---:|
| 1 | 2,128 | 3,98 |
| 5 | 3,353 | 4,53 |
| 10 | 4,223 | 6,74 |

## Approfondissements — Deux mesures, deux lectures

Dans les sorties enregistrées du scénario 1, le T-Learner obtient une PEHE médiane de 1,039 et TARNet de 1,519. Pour l’erreur médiane sur l’effet moyen, l’ordre s’inverse, avec 0,399 et 0,291. Si vous deviez estimer l’effet global d’une intervention, quel chiffre regarderiez-vous en premier ? Et si vous cherchiez à caractériser les écarts entre profils ?

Reprenez la comparaison sur le scénario 10. La dispersion des effets de référence a changé, tout comme la proportion d’unités traitées. Comparez les méthodes à l’intérieur de chaque scénario avant de tirer une conclusion sur leur régularité. Le carnet affiche les résultats obtenus pour plusieurs initialisations et les seize premiers caractères des empreintes SHA-256 des fichiers. Pour contrôler une copie complète, comparez les empreintes entières à celles des fichiers sources.

## Pour aller plus loin — Recherche

Construisez sur papier deux groupes de même taille. Surestimez l’effet de deux unités dans l’un et sous-estimez-le d’autant dans l’autre. Retrouvez l’erreur sur la moyenne et la PEHE, puis changez les tailles des groupes. Dans quelles conditions les erreurs se compensent-elles ? Ce que vous pouvez mesurer ici grâce au simulateur demanderait des hypothèses supplémentaires sur des données d’observation seules.

## Ressources — Tous niveaux

Le paquet d’origine de causallib contient dix simulations, numérotées de 1 à 10. Ce sous-ensemble rassemble les scénarios 1, 5 et 10 et leur table commune de caractéristiques. La présente notice en propose une lecture en français. Les données sont conservées à l’identique.

- [Source du sous-ensemble dans causallib](https://github.com/BiomedSciAI/causallib/tree/master/causallib/datasets/data/acic_challenge_2016) et [générateur du défi](https://github.com/vdorie/aciccomp)
- [Article de référence et attribution complète](https://doi.org/10.1214/18-STS667), *Automated versus Do-It-Yourself Methods for Causal Inference*, *Statistical Science*, 34(1), 43–68, 2019. [Notice bibliographique d’origine au format BibTeX](https://github.com/jsboige/CoursIA/blob/f8939b71f7218cc3fa7fe0ff4df139e38a7caa25/MyIA.AI.Notebooks/Probas/Causalite/data/acic2016/README.md#cite)
- [Licence Community Data License Agreement – Sharing 1.0](LICENSE). En cas de redistribution des données, conservez la licence et les crédits d’origine et indiquez les modifications éventuelles.
