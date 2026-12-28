# ML-SVM — Que reçoit le seul fonds au-dessus du seuil ?

Quatre fonds se partagent 90 % du capital, soit 22,5 % chacun. Au rééquilibrage suivant, un seul franchit encore le seuil d’achat. Son poids cible passe à 90 %. Le modèle a pu lui attribuer exactement le même score lors des deux décisions. Ce sont les prévisions relatives aux autres fonds qui ont changé son poids.

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture).

Pour retrouver ce calcul, suivez [la règle de sélection](#objectif--de-la-marge-à-la-position). Pour comparer les noyaux d’une machine à vecteurs de support, ouvrez le [carnet de recherche](quantbook.ipynb). Pour interpréter le résultat financier, commencez par [identifier l’univers et les dates](#mesures--deux-expériences-sur-des-marchés-différents).

## Objectif — De la marge à la position

Un SVM linéaire cherche une frontière qui sépare deux classes en ménageant une marge autour d’elle. Ici, chaque observation résume le comportement récent d’un fonds. La classe vaut un lorsque son rendement sur les dix séances suivantes est strictement positif.

Dans [main.py](main.py), un même modèle apprend sur SPY, QQQ, IWM, DIA, XLK, XLF, XLV et XLY. L’ensemble mêle de grands indices d’actions américaines et des expositions sectorielles. Chaque mois, le programme demande 120 séances par fonds et standardise les variables avant d’ajuster `SVC` avec un noyau linéaire et `C=0.5`.

Le score signé du SVM situe un exemple par rapport à la frontière. Avec `probability=True`, une étape de calibration transforme les scores en estimations de probabilité. La stratégie classe les fonds par probabilité de hausse, en retient au plus quatre **strictement au-dessus de 0,55** et les pondère à égalité. Elle reprend la décision un lundi sur deux.

| Prévisions disponibles | Fonds retenus | Poids visé par fonds |
|---|---:|---:|
| Aucune ne dépasse 0,55 | 0 | Liquidation des positions existantes |
| Une seule dépasse 0,55 | 1 | 90 % |
| Deux dépassent 0,55 | 2 | 45 % |
| Quatre ou davantage dépassent 0,55 | 4 | 22,5 % |

Si aucune prévision n’a pu être calculée, `rebalance` quitte la fonction avant les ordres. Pour interpréter une journée sans achat, il faut ainsi distinguer une absence de données d’une sélection vide après application du seuil.

<details>
<summary>Vérifier la première et la dernière observation de chaque historique</summary>

Le vecteur d’entrée comprend le RSI, la position dans les bandes de prix, l’écart du MACD à son signal rapporté au cours, les rendements à dix et vingt séances, la volatilité à vingt séances et les écarts aux moyennes de vingt et cinquante séances. Les indicateurs encore indisponibles en début de fenêtre sont remplacés par zéro.

À l’autre extrémité, le décalage de dix séances laisse les dix derniers rendements futurs inconnus. La comparaison avec zéro les convertit en faux. Après passage en entiers, ces dix zéros restent dans le tableau malgré `dropna()`. Pour mesurer l’effet sur la fréquence de hausse apprise, comparez les effectifs avant et après exclusion des dates dont la cible manque.

</details>

## Mesures — Deux expériences sur des marchés différents

### Choisir un noyau dans le carnet

Le carnet initialise une période de 2020 à 2024. La requête d’historique remonte depuis la date de départ et la sortie affiche **du 28 septembre 2012 au 31 décembre 2019**, soit 1 825 séances. Les données portent sur SPY, QQQ, IWM, TLT et GLD. Le carnet construit treize variables par actif et étudie la direction de SPY le lendemain.

Sur les 365 observations de test, le noyau radial donne 51,78 % de bonnes réponses. Le noyau linéaire atteint 55,89 %, le polynomial 53,97 % et le sigmoïde 45,48 %. Parmi ces mêmes observations, 204 hausses sur 365 représentent déjà **55,89 %**. À cet arrondi, annoncer toujours une hausse égale donc la meilleure exactitude du tableau.

La validation glissante du noyau radial apprend sur 252 séances puis en évalue 63 à la fois. Elle atteint 53,44 % de bonnes réponses. En retenant les 929 observations sur 1 512 dont la marge absolue dépasse 0,5, ce taux passe à 53,61 %. Ce filtre porte sur une distance à la frontière de décision. La stratégie LEAN applique, elle, un seuil à une probabilité.

La simulation finale du carnet applique aux différents fonds le modèle ajusté sur SPY. Elle conserve au plus deux positions, dont la taille dépend de la marge. Ses 100 000 dollars deviennent 139 031,20 dollars, soit +39,03 %. Pour retrouver cette valeur, il faut conserver ces règles et ces cinq actifs.

### Évaluer la stratégie à huit fonds

Le code du [projet Cloud 29434752](config.json) fixe les bornes du 1er janvier 2015 au 31 décembre 2024. Le relevé du 6 août 2026 rapporte les résultats suivants, frais de courtage inclus.

| Indicateur rapporté | Valeur |
|---|---:|
| Sharpe | 0,166 |
| Croissance annualisée | 5,70 % |
| Recul maximal | 32,50 % |
| Gain net sur 100 000 dollars | 90 168 dollars, soit 90,2 % |
| Ratio de Sharpe probabiliste (PSR) | 0,028 % |
| Ordres exécutés | 841 |

**La période effective du relevé reste à confirmer.** Il mentionne 2 914 jours. Sur les dix années du code, une croissance composée de 5,70 % par an donnerait un gain de 74,1 %. Pour obtenir 90,168 % en dix ans, il faudrait environ 6,64 % par an.

La [notice anglaise](README.en.md) mentionne un Sharpe antérieur de 0,147. Une seule graine, 42, figure dans le programme. L’écart entre ces deux valeurs ne mesure donc pas la variabilité entre graines.

Le PSR dépend notamment du Sharpe de référence retenu pour le test. Le résultat rapporté appelle à la prudence. Il ne permet pas de départager une calibration inadéquate, un problème de cible et un modèle trop simple. Une première expérience consiste à regrouper les prévisions autour de 0,55 et à mesurer la proportion de hausses réellement constatées dix séances plus tard.

## Fichiers et exécution

Le [programme de la stratégie](main.py) et le [carnet](quantbook.ipynb) proposent deux usages du SVM. Pour comparer le premier à [la forêt aléatoire](../ML-RandomForest/README.md), fixez l’univers, les dates, l’horizon, les frais et la règle de pondération. En passant directement des fonds aux actions individuelles, vous changez aussi la concentration du portefeuille.

### Exécution locale

Avec [LEAN et les données journalières](../../GETTING-STARTED.md), lancez depuis la racine du dépôt la commande suivante.

```bash
lean backtest "MyIA.AI.Notebooks/QuantConnect/projects/ML-SVM"
```

## Références

*Support-Vector Networks* (1995) présente le principe de la marge. La section 06 de *Hands-On AI Trading* replace la classification dans la construction d’une stratégie.

[Retrouver les projets](../README.md) · [Étudier le passage d’une probabilité à un ordre](../ML-Classification/README.md)
