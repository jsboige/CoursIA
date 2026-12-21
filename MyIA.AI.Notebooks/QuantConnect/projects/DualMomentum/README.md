# Dual Momentum — que faire quand un seul actif résiste ?

Supposons que l’or soit le dernier fonds dont le cours dépasse sa moyenne sur 200 séances et qui gagne encore du terrain sur six mois. Faut-il lui confier tout le capital ? Dans le programme de ce dossier, GLD reçoit un quart du portefeuille et BND les trois quarts restants. Qu’un deuxième fonds franchisse les deux seuils et BND disparaît entièrement. La frontière décisive se situe entre un et deux candidats.

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture).

[Suivez les poids](#objectif--filtrer-puis-classer) si vous venez pour le programme. Pour comprendre comment deux décisions successives forment un double momentum, partez de [la règle à trois fonds](#fichiers--trois-mesures-pour-trois-expériences) et lisez les [quatre figures](#lire-les-quatre-figures) du carnet de recherche. Elles éclairent aussi les limites d’une comparaison avec [la variante sans TLT](../DualMomentumNoTLT/README.md).

## Objectif — filtrer puis classer

Le premier jour de cotation du mois, trente minutes après l’ouverture, [main.py](main.py) examine SPY, EFA, EEM, TLT, GLD et DBC. Pour entrer dans la sélection, un fonds doit coter **strictement au-dessus de sa moyenne mobile sur 200 séances** et afficher une variation strictement positive sur environ six mois. Ces deux critères absolus s’appliquent séparément à chaque fonds.

La variation à douze mois donne ensuite le rang relatif. Son signe n’intervient plus dans l’admission. Un fonds qui vient de rebondir peut donc entrer malgré un bilan annuel encore négatif. La version `v6b` conserve tous les candidats et pondère selon le rang, indépendamment de la distance entre deux scores.

| Fonds admissibles | Parts des candidats par ordre décroissant | Part de BND |
|---|---|---:|
| Aucun | Aucune | 100 % |
| Un | 25 % | 75 % |
| Deux | 2/3 et 1/3 | 0 % |
| Trois | 1/2, 1/3 et 1/6 | 0 % |

Avec trois candidats, les poids suivent les proportions 3, 2 et 1. Le premier reçoit donc la moitié du capital, même s’il ne devance le deuxième que d’un centième de point. **TLT est soumis au classement. BND assure le repli.** Une obligation de longue durée peut perdre de la valeur quand les taux montent, ce qui explique l’intérêt de comparer plusieurs refuges.

## Fichiers — trois mesures pour trois expériences

Le [carnet de recherche](research.ipynb) simplifie la question. À la fin du mois précédent, il classe SPY et EFA sur douze mois. Le premier reçoit tout le capital si sa progression est positive. Sinon, le mois qui suit revient à BND. Le premier achat et chaque changement de support coûtent cinq points de base. Les données commencent en janvier 2014 pour former le premier signal et s’arrêtent le **31 décembre 2025**, malgré la mention 2026 dans les figures.

| Source et convention | Données ou période étudiée | Sharpe | Croissance annualisée | Recul maximal |
|---|---|---:|---:|---:|
| [Recherche mensuelle](research.ipynb), trois fonds | 2015–2025 | 0,460 | 7,89 % | −19,81 % |
| SPY détenu, mêmes observations mensuelles | 2015–2025 | 0,761 | 13,38 % | −23,93 % |
| [QuantBook](quantbook.ipynb), trois fonds, horizon de 252 séances | avril 2007 – décembre 2025 | 0,213 | 6,2 % | −34,1 % |
| [Programme autonome](main.py), six candidats et BND | 2015–2024 | 0,372 | 7,754 % | −15,10 % |

Les trois premières lignes proviennent des sorties enregistrées. La dernière reprend la simulation QC documentée dans le programme, sur 2 516 séances et 442 ordres. Les chiffres des essais de conception consignés dans son en-tête relèvent d’autres conditions. Le chiffre de 0,557 associé à une ancienne mesure de `v6b` ne décrit donc pas cette dernière ligne.

## Lire les quatre figures

**Partir des actifs détenus en continu.** Le capital en base un approche quatre pour SPY, deux pour EFA et un peu plus d’un pour BND. À droite, les trois volatilités augmentent au printemps 2020, à des niveaux très différents.

![À gauche, SPY en vert finit devant EFA en orange et BND en bleu. À droite, la volatilité annualisée sur 63 séances culmine près de 60 % pour SPY en 2020.](assets/readme/dm-exploration.png)

**Relier le recul à la position du mois.** Sur 131 mois, le carnet compte 93 mois en SPY, 21 en EFA et 17 en BND. Suivez la bande grise de juin 2022 à avril 2023. La courbe bleue reste longtemps sous son précédent sommet. Le recul le plus profond et le temps de récupération racontent deux aspects distincts de la perte.

![Capital de la rotation en bleu et de SPY en pointillés orange, positions mensuelles au centre puis pertes depuis le sommet. La rotation recule au pire de 19,81 % et SPY de 23,93 %.](assets/readme/dm-drawdown.png)

**Déplacer la date de départ du calcul.** Le meilleur Sharpe affiché revient à 24 mois (0,878), tandis que le recul le plus faible apparaît à trois mois (19,48 %). Le calcul exige davantage de passé quand l’horizon augmente. Avant de retenir un réglage, ramenez les séries à une même première date d’investissement.

![Pour 3, 6, 9, 12, 18 et 24 mois, les barres bleues donnent le Sharpe et les rouges l’amplitude du recul. À 18 mois, le recul atteint 27,12 %.](assets/readme/dm-h2-lookback.png)

**Regarder quand les trajectoires se séparent.** Les fenêtres glissantes montrent comment deux portefeuilles très proches en 2021 divergent ensuite. La ligne horizontale à 0,5 est un repère de lecture. Seules la rotation à trois fonds et la détention de SPY figurent ici.

![Sharpe glissant sur douze mois de la rotation en bleu et de SPY en orange. Les deux courbes dépassent quatre fin 2017 et passent sous zéro en 2022.](assets/readme/dm-sharpe.png)

Les images correspondent aux sorties des cellules 4, 14, 16 et 21 de [research.ipynb](research.ipynb), en comptant toutes les cellules depuis zéro. Le [manifeste](assets/readme/MANIFEST.md) permet de retrouver les fichiers extraits.

## Mesures — ce que change la date du signal

La recherche mensuelle retranche 2 % à la croissance annualisée avant de la diviser par la volatilité. [QuantBook](quantbook.ipynb) utilise 3 %, des rendements journaliers et aucun coût de changement. Sa comparaison des refuges donne un Sharpe de 0,213 avec BND, de 0,204 avec IEF, de 0,192 avec SHY et de 0,348 avec GLD. Les quatre reculs maximaux affichés atteignent 34,1 %.

Le carnet journalier introduit aussi un décalage important. Le premier jour coté du mois, il choisit la position à partir de la clôture du jour et lui attribue la variation qui vient de se produire. Si SPY passe de 100 à 110 ce jour-là après 252 cours à 100, cette hausse suffit à le faire choisir et les 10 % entrent aussitôt dans la performance. Pour mesurer un signal négociable, décalez la position d’une séance avant de recalculer les rendements.

## Exécution et vérifications

Après la [configuration de LEAN](../../GETTING-STARTED.md), lancez depuis la racine du dépôt la simulation autonome et cherchez les lignes `Trending` dans le journal.

```bash
lean backtest "MyIA.AI.Notebooks/QuantConnect/projects/DualMomentum"
```

Vérifiez la profondeur de l’historique avant d’interpréter une absence de signal. Le programme double la demande pour absorber les demi-séances, puis compare les clôtures de rangs `-1` et `-126` ou `-252`. Son contrôle accepte pourtant 80 % des observations attendues. Avec 101 à 125 clôtures pour le semestre ou 202 à 251 pour l’année, ce contrôle passe et l’accès à l’ancien cours lève `IndexError`. On peut le vérifier avec 112 et 225 clôtures respectivement.

## Références et comparaison

[DualMomentumNoTLT](../DualMomentumNoTLT/README.md) change à la fois l’univers, les filtres, les poids et le repli. Pour isoler l’effet de TLT, il faudrait répéter la même simulation en ne faisant varier que sa présence dans l’univers.

[Retour aux projets](../README.md)
