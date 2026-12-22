# ML-SVM — SVM linéaire sur ETF sectoriels (le contre-point de ML-RandomForest)

Ce projet QuantConnect prédit, pour huit ETF d'actions américaines, le signe du rendement à dix séances avec un SVM linéaire (scikit-learn `SVC`, noyau linéaire, `C=0.5`), puis investit à parts égales dans au plus quatre fonds dont la probabilité de hausse dépasse 0,55. On y apprend ce qu'un modèle linéaire capture, ou non, de variables techniques non linéaires, comment une probabilité calibrée devient une position, et pourquoi un Sharpe positif ne suffit pas à établir un avantage. Le projet forme un triptyque avec [ML-RandomForest](../ML-RandomForest/README.md) et [ML-XGBoost](../ML-XGBoost/README.md) : une même forme de chaîne, trois architectures.

**Classe d'actifs :** Actions US via ETF sectoriels (8 ETF)
**Cloud project ID :** 29434752
**Période backtestée :** 2015-01-01 → 2024-12-31 (bornes du code ; période effective du relevé à confirmer, voir [la lecture du backtest](#backtest-réel-qc-cloud-frais-ibkr-inclus))

**Version anglaise préservée** : [README.en.md](README.en.md).

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture).

Pour retrouver le calcul des poids, suivez [la règle de sélection](#du-score-à-la-position). Pour comparer les noyaux d'une machine à vecteurs de support, ouvrez le [carnet de recherche](#carnet-de-recherche--choisir-un-noyau). Pour interpréter le résultat financier, commencez par [identifier l'univers et les dates](#backtest-réel-qc-cloud-frais-ibkr-inclus), puis lisez [la lecture honnête](#lecture-honnête--plafond-structurel). Pour situer le SVM face aux deux autres architectures, allez au [triptyque](#triptyque-ml--trois-architectures-une-même-forme-de-chaîne).

## Description

Stratégie de classification par **SVM** (scikit-learn `SVC`, **noyau linéaire**, `C=0.5`) sur 8 ETF actions US (SPY, QQQ, IWM, DIA, XLK, XLF, XLV, XLY). L'ensemble mêle de grands indices d'actions américaines et des expositions sectorielles. Un seul modèle apprend sur les huit fonds, à partir de 8 variables techniques : RSI, position dans les bandes de Bollinger, écart du MACD à son signal rapporté au cours, rendements à dix et vingt séances, volatilité à vingt séances, écarts aux moyennes de vingt et cinquante séances. La classe vaut un lorsque le rendement des dix séances suivantes est strictement positif.

Entraînement mensuel, rebalancement bimensuel. Seuil 0,55, 4 positions max.

## Configuration déployée (v3, `main.py` Cloud 29434752)

| Composant | Paramètre | Rôle |
|-----------|-----------|------|
| Univers | SPY, QQQ, IWM, DIA, XLK, XLF, XLV, XLY | 8 ETF sectoriels |
| Variables | 8 (RSI, Bollinger, MACD, momentum 10 et 20, volatilité, prix/SMA 20 et 50) | Signal technique, standardisé avant l'ajustement |
| Cible | signe du rendement à 10 séances | Classification binaire (vs régression pour ML-XGBoost) |
| Noyau | `linear` | SVM linéaire (sous-ajustement — voir la lecture honnête) |
| `C` | 0,5 | Régularisation (conservatif) |
| Lookback | 120 jours | Fenêtre d'entraînement, par fonds |
| Seuil | 0,55 | Probabilité minimale, strictement dépassée, pour ouvrir |
| Positions max | 4 @ 22,5 % | Concentration (90 % du capital au total) |
| Rebalance | Bimensuel | Un lundi sur deux |
| Entraînement | Mensuel | Recalibrage en début de mois |
| Graine | `random_state=42` | **Graine unique** (voir la lecture honnête) |

### Du score à la position

Un SVM linéaire cherche une frontière qui sépare deux classes en ménageant une marge autour d'elle ; ici, chaque observation résume le comportement récent d'un fonds.

Le score signé du SVM situe un exemple par rapport à la frontière. Avec `probability=True`, une étape de calibration (Platt) transforme les scores en estimations de probabilité. La stratégie classe les fonds par probabilité de hausse, en retient au plus quatre **strictement au-dessus de 0,55** et leur répartit 90 % du capital à parts égales.

| Prévisions disponibles | Fonds retenus | Poids visé par fonds |
|---|---:|---:|
| Aucune ne dépasse 0,55 | 0 | Liquidation des positions existantes |
| Une seule dépasse 0,55 | 1 | 90 % |
| Deux dépassent 0,55 | 2 | 45 % |
| Quatre ou davantage dépassent 0,55 | 4 | 22,5 % |

Conséquence : quand quatre fonds tiennent chacun 22,5 % et qu'au rééquilibrage suivant un seul franchit encore le seuil, son poids cible passe à 90 %, alors que le modèle a pu lui attribuer exactement le même score aux deux dates. Ce sont les prévisions relatives aux autres fonds qui ont changé son poids.

Si aucune prévision n'a pu être calculée, `rebalance` quitte la fonction avant les ordres. Pour interpréter une journée sans achat, il faut donc distinguer une absence de données d'une sélection vide après application du seuil.

<details>
<summary>Vérifier la première et la dernière observation de chaque historique</summary>

Les indicateurs encore indisponibles en début de fenêtre sont remplacés par zéro.

À l'autre extrémité, le décalage de dix séances laisse les dix derniers rendements futurs inconnus. La comparaison avec zéro les convertit en faux. Après passage en entiers, ces dix zéros restent dans le tableau malgré `dropna()`. Pour mesurer l'effet sur la fréquence de hausse apprise, comparez les effectifs avant et après exclusion des dates dont la cible manque.

</details>

## Backtest réel (QC Cloud, frais IBKR inclus)

| Métrique | Valeur |
|----------|--------|
| Sharpe ratio | **0,166** |
| CAGR | **5,70 %** |
| Drawdown max | **32,50 %** |
| Rendement total net | 90,2 % (+90 168 $ sur 100 k $) |
| PSR (Probabilistic Sharpe Ratio) | **0,028 %** |
| Ordres exécutés | 841 |
| Jours tradés | 2 914 |

*Backtest via QC Cloud project 29434752 (compile `BuildSuccess`, relevé du 2026-08-06). La [notice anglaise](README.en.md) documentait un Sharpe de 0,147. Le programme ne fixe qu'une graine, 42 : l'écart entre 0,147 et 0,166 ne mesure donc pas la variabilité entre graines.*

**La période effective du relevé reste à confirmer.** Le code fixe dix années (2015-2024) et le relevé mentionne 2 914 jours. Sur dix ans, une croissance composée de 5,70 % par an donnerait un gain de 74,1 % ; pour obtenir 90,168 %, il faudrait environ 6,64 % par an.

### Lecture honnête — plafond structurel

Le README anglais disait déjà : « *Structural ceiling: SVM for ETF direction prediction has limited signal-to-noise ratio. Sharpe 0.147 reflects this ceiling, not a code issue.* » Le backtest donne un Sharpe de 0,166 et un **PSR de 0,028 %** : le Sharpe observé reste très loin du Sharpe annuel de 1 pris comme référence par LEAN. L'hypothèse d'un plafond structurel reste une interprétation, que les points suivants détaillent comme hypothèses à tester :

1. **PSR 0,028 %** : le PSR que calcule LEAN mesure la probabilité que le Sharpe vrai dépasse un Sharpe annuel de 1. À 0,028 %, le Sharpe observé (0,166) est très inférieur à ce seuil ; le PSR ne dit rien de l'écart à zéro. Le CAGR de 5,70 % reste modeste sur la décennie. Ce résultat ne départage pas à lui seul une calibration inadéquate, un problème de cible et un modèle trop simple : les trois points suivants sont des hypothèses à tester. L'absence d'avantage ne se déduit pas de ce chiffre : elle demanderait une comparaison avec SPY et le panier à poids égaux.

2. **Noyau linéaire = sous-ajustement** : un SVM linéaire ne capture que des frontières de décision *affines*. Les variables techniques (RSI, momentum) ont une relation **non linéaire** avec les rendements futurs, qu'un noyau linéaire ne peut pas exprimer. ML-RandomForest (`max_depth=5`) capture ces non-linéarités par ses arbres. Le SVM linéaire sous-ajuste là où le RF sur-ajuste : **deux échecs ML différents** (under-fit vs over-fit).

3. **Platt scaling + seuil 0,55 = décision dans le bruit de calibration** : `SVC(probability=True)` calibre les probabilités par **Platt scaling** (régression logistique sur les scores), connu pour être **bruité** loin des marges. Un seuil à 0,55 sur ces probabilités coupe au cœur de ce bruit. Une première expérience consiste à regrouper les prévisions autour de 0,55 et à mesurer la proportion de hausses réellement constatées dix séances plus tard.

4. **Univers ETF vs Mag7 (contraste avec ML-RandomForest)** : ML-RandomForest (10 actions dont 7 Mag7) atteint un CAGR de 24,25 % dans son relevé historique et de 24,10 % dans le contrôle de #21804 — mais c'est du **beta Mag7** : ses dix titres détenus à poids égaux font mieux (32,42 %). ML-SVM (8 ETF sectoriels) atteint seulement 5,70 % : l'univers ETF **dilue** l'effet de concentration Mag7 que RF exploite (XLK et QQQ portent du beta Mag7, dilué dans SPY, DIA et IWM). **Aucune des deux n'est de l'alpha** : RF sur-performe par beta Mag7, SVM sous-performe par sous-ajustement. Le duo forme un **diptyque pédagogique** sur (a) l'univers comme variable confondante et (b) le choix du modèle.

5. **Graine unique (`random_state=42`)** : la robustesse n'est pas démontrée ; une affirmation de performance exige plusieurs graines (au moins quatre) et un écart ≥ 2σ entre elles.

**Conclusion honnête** : ne PAS présenter ML-SVM comme une stratégie « qui marche moyennement ». C'est une **stratégie au plafond structurel** — SVM linéaire sur ETF avec Platt scaling, Sharpe observé de 0,166 très inférieur au seuil annuel de 1 (PSR 0,028 %). Sa **valeur pédagogique est le contre-point de ML-RandomForest** : même chaîne ML, modèle linéaire vs arbres, univers ETF vs Mag7 → résultats radicalement différents (CAGR 5,7 % vs 24,2 %), sans démonstration d’alpha : le panier équipondéré devance RF, et il manque une comparaison à une référence détenue pour le SVM.

## Triptyque ML — trois architectures, une même forme de chaîne

ML-SVM, [ML-RandomForest](../ML-RandomForest/README.md) et [ML-XGBoost](../ML-XGBoost/README.md) partagent la forme de leur chaîne : variables techniques, apprentissage périodique, classement des titres au-dessus d'un seuil, rééquilibrage un lundi sur deux. Leurs réglages, eux, diffèrent (relevés dans chaque `main.py`) :

| Projet | Modèle | Cible | Univers | Variables | Fenêtre | Sélection et poids | Mode d'échec relevé |
|---|---|---|---|---:|---:|---|---|
| ML-RandomForest | `RandomForestClassifier` (bagging) | signe du rendement du lendemain | 10 actions, dont 7 Mag7 | 12 | 120 | probabilité > 0,54, au plus 5 titres, 90 % / n | ne fait pas mieux que ses dix titres détenus à poids égaux ; optima du balayage sur-ajustés |
| **ML-SVM** | `SVC` linéaire (marge) | signe du rendement à 10 séances | 8 ETF | 8 | 120 | probabilité > 0,55, au plus 4 fonds, 90 % / n | sous-ajustement ; PSR 0,028 % (Sharpe observé < 1) |
| ML-XGBoost | `GradientBoostingRegressor` (boosting) | rendement à 10 séances (continu) | 15 actions, dont 7 Mag7 | 23 | 90 | prévision > 0,1 %, au plus 9 titres, 10 % chacun | régresseur utilisé en classement ; ne fait pas mieux que ses quinze titres détenus |

Comparer les trois résultats tels quels mélange donc l'effet de l'architecture avec ceux de l'univers, de l'horizon, des variables et de la pondération. Pour isoler l'architecture, fixez d'abord ces réglages, puis ne changez que le modèle.

## Carnet de recherche : choisir un noyau

Le [carnet](quantbook.ipynb) étudie un autre problème que la stratégie : la direction de SPY **le lendemain**, sur SPY, QQQ, IWM, TLT et GLD, avec treize variables par actif. Il initialise une période de 2020 à 2024, mais la requête d'historique remonte depuis la date de départ : la sortie affiche **du 28 septembre 2012 au 31 décembre 2019**, soit 1 825 séances.

| Noyau | Bonnes réponses (365 observations de test) |
|---|---:|
| Radial | 51,78 % |
| Linéaire | 55,89 % |
| Polynomial | 53,97 % |
| Sigmoïde | 45,48 % |

Parmi ces mêmes observations, 204 hausses sur 365 représentent déjà **55,89 %** : à cet arrondi, annoncer toujours une hausse égale la meilleure exactitude du tableau.

La validation glissante du noyau radial apprend sur 252 séances puis en évalue 63 à la fois ; elle atteint 53,44 % de bonnes réponses. En retenant les 929 observations sur 1 512 dont la marge absolue dépasse 0,5, ce taux passe à 53,61 %. Ce filtre porte sur une distance à la frontière de décision ; la stratégie LEAN applique, elle, un seuil à une probabilité.

La simulation finale du carnet applique aux différents fonds le modèle ajusté sur SPY. Elle conserve au plus deux positions, dont la taille dépend de la marge. Ses 100 000 dollars deviennent 139 031,20 dollars, soit +39,03 %. Pour retrouver cette valeur, il faut conserver ces règles et ces cinq actifs.

## Comment exécuter

**QC Cloud :** déployé comme project 29434752.

**Lean CLI :** avec [LEAN et les données journalières](../../GETTING-STARTED.md), lancez depuis la racine du dépôt :

```bash
lean backtest "MyIA.AI.Notebooks/QuantConnect/projects/ML-SVM"
```

Pour comparer ce projet à [la forêt aléatoire](../ML-RandomForest/README.md), fixez l'univers, les dates, l'horizon, les frais et la règle de pondération. En passant directement des fonds aux actions individuelles, vous changez aussi la concentration du portefeuille.

## Fichiers

- [`main.py`](main.py) — Stratégie `MLSVMAlgorithm` v3 (`SVC` linéaire).
- [`quantbook.ipynb`](quantbook.ipynb) — Recherche : comparaison des noyaux sur la direction de SPY.

## Concepts enseignés

- **SVM linéaire vs arbres (RF)** : frontière affine vs frontière par morceaux. Sur variables non linéaires, le SVM linéaire sous-ajuste (under-fit), le RF peut sur-ajuster (over-fit). Deux modes d'échec ML distincts.
- **Platt scaling (`probability=True`)** : la calibration probabiliste d'un SVM est **bruitée** loin des marges — un seuil de décision à 0,55 sur probabilités Platt = couper dans le bruit.
- **Du seuil au poids** : la pondération dépend du nombre de fonds retenus, donc des prévisions des autres fonds, pas seulement du score du fonds lui-même.
- **Exactitude et taux de base** : 55,89 % de bonnes réponses ne vaut rien quand la proportion de hausses est déjà de 55,89 %.
- **Univers comme variable confondante** : ETF sectoriels (SVM) vs actions Mag7 (RF) → dilution vs concentration du beta Mag7. Comparer les deux ne fait pas que changer l'univers : le modèle, l'horizon, les variables et la pondération changent aussi ; l'écart observé mélange ces effets.
- **Probabilistic Sharpe Ratio (PSR)** : le PSR que calcule LEAN compare le Sharpe à un Sharpe annuel de 1 ; à 0,028 %, le Sharpe observé (0,166) reste très inférieur à ce seuil, sans rien dire de l'écart à zéro.
- **Graine unique** : `random_state=42` seul ; une affirmation de performance exige plusieurs graines (au moins quatre) et un écart ≥ 2σ entre elles.
- **Diptyque ML-RF ↔ ML-SVM** : même chaîne, modèle et univers différents → résultats divergents, aucun de ces résultats ne démontre d’alpha : RF est devancé par son panier équipondéré, le SVM n’est pas évalué contre une référence détenue ; ML-XGBoost complète le triptyque.

## Références

- Vapnik (1995), *Support-Vector Networks* — le principe de la marge.
- *Hands-On AI Trading* (Jared Broad), Section 06 — la classification dans la construction d'une stratégie.
- Triptyque : [ML-RandomForest](../ML-RandomForest/README.md) (RF sur Mag7, CAGR 24 % = beta) · [ML-XGBoost](../ML-XGBoost/README.md) (régresseur utilisé en classement).

[Retrouver les projets](../README.md) · [Étudier le passage d'une probabilité à un ordre](../ML-Classification/README.md)
