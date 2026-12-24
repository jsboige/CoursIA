# MomentumRegime-AdaptiveWeights — où sont passés les 85 % du portefeuille ?

[↑ Projets QuantConnect](../README.md) · [Programme](main.py) · [Modèles de signal](alpha_models.py) · [Constructeur partagé](../SharedPCM/README.md)

Sur 403 appels, le constructeur de portefeuille voit passer 0 fois le modèle auquel on a confié 85 % du capital. Après correction, le compteur indique toujours zéro. Pourtant, l’exposition moyenne est passée de 15 % à 100 %.

Pour comprendre ce résultat, il faut suivre une instruction sur SPY depuis le modèle qui la formule jusqu’au portefeuille qui la reçoit. Un compteur placé entre les deux observe seulement une étape du calcul.

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture). [Calculez les poids sur deux lignes](#objectif--retrouver-la-part-de-chaque-modèle), puis cherchez dans [les fichiers](#fichiers--du-score-à-la-cible) le moment où les demandes se séparent. Les [résultats](#résultats--même-sharpe-deux-trajectoires) permettent de distinguer la correction du portefeuille d’un éventuel gain de performance. Les contrôles de calendrier et de migration figurent dans [les références](#références-et-contrôles-de-reproduction).

## Objectif — retrouver la part de chaque modèle

Malgré le nom du projet, **les budgets restent fixes** au cours d’une simulation. SectorMomentum dispose par défaut de 85 % du portefeuille et RegimeSwitching de 15 %. Ce qui change au fil des séances, c’est la répartition à l’intérieur de chaque budget.

Supposons que SectorMomentum choisisse SPY seul. Un peu plus tard, RegimeSwitching demande 70 % de sa part sur SPY et 30 % sur QQQ. Les deux prévisions sur SPY sont encore valides. Combien faut-il acheter ?

| Origine de la demande | SPY | QQQ |
|---|---:|---:|
| SectorMomentum | 85 % | 0 % |
| RegimeSwitching | 15 % × 70 % = 10,5 % | 15 % × 30 % = 4,5 % |
| Cible en mode `intent` | **95,5 %** | **4,5 %** |
| Cible en mode `base` | 10,5 % | 4,5 % |

À l’entrée de `determine_target_percent`, la liste filtrée par LEAN ne contient ici que la dernière prévision pour chaque titre. Le mode `base` s’en tient à cette liste : le portefeuille détient alors RegimeSwitching à 15 % et 85 % de liquidités. Le mode `intent` reprend le `MultiStrategyPCM` de #19758, qui annonce qu’il additionne les parts des deux stratégies sur les titres communs. Il consulte en plus les prévisions actives, garde la dernière de chaque couple **titre et modèle**, puis additionne les contributions par titre. Le compteur `PCM calls with SM` a déjà été mis à jour à cet instant.

Pour vérifier l’effet de cette reconstruction, observer l’exposition et comparer les rendements hebdomadaires à ceux de chaque modèle pris isolément.

| Compteur | `base` (code d’origine) | `intent` |
|----------|-------------------------|----------|
| Appels de `determine_target_percent` dont la liste reçue contient une prévision SectorMomentum (avant reconstruction) | 0 sur 403 | 0 sur 403 |
| Exposition brute moyenne | 0,15 | 1,00 |
| Corrélation hebdomadaire avec RegimeSwitching seul | 1,00 | 0,76 |
| Corrélation hebdomadaire avec SectorMomentum seul | 0,69 | 0,995 |

## Fichiers — du score à la cible

Dans [`alpha_models.py`](alpha_models.py), les deux modèles travaillent sur SPY, QQQ, IEF et GLD. Ils peuvent donc se rencontrer aussi bien sur les actions que sur les placements défensifs.

- **SectorMomentum** classe les fonds chaque mois. La variation sur 21 séances pèse autant que les variations sur 63, 126 et 252 séances réunies. Si SPY arrive en tête, son score doit être positif et son prix supérieur à sa moyenne sur 200 séances. À défaut, le modèle cherche le meilleur score disponible entre IEF et GLD. QQQ peut gagner directement sans passer ce filtre.
- **RegimeSwitching** revoit ses préférences au changement de mois ou de régime. En hausse, les actions se partagent le budget à 70/30 selon leur progression rapportée au risque. En cas de survente hors régime haussier, les titres dont le RSI est inférieur à 30 se partagent 30 % de la poche. GLD et IEF reçoivent chacun 35 %. Sans titre survendu, GLD et IEF se partagent la poche à parts égales en régime baissier, et SPY en reçoit 30 % quand le marché est sans tendance.

[`main.py`](main.py) associe ces modèles et transmet leurs budgets à [`MultiStrategyPouchesPCM`](../SharedPCM/pouches_pcm.py), le constructeur par poches canonique extrait dans #19821 (brique 1). Depuis #21140, il remplace la copie locale `portfolio_construction.py`. Le graphique `shadow` enregistre la valeur du portefeuille à chaque clôture de SPY, les frais rapportés au capital initial et la rotation cumulée. Comparer les ordres par fonds à `Gross exposure`, puis aux compteurs du constructeur.

## Résultats — même Sharpe, deux trajectoires

Les simulations QC du 8 octobre 2026 couvrent 2 895 séances du 2 janvier 2015 au 10 juillet 2026, frais de courtage compris (mesure #19759, tranche 2). Le protocole et la règle de verdict ont été fixés avant tout calcul ([#19759](https://github.com/jsboige/CoursIA/issues/19759), même règle que #19740). Les calculs sur les clôtures de `shadow` ont été réalisés hors dépôt, à taux sans risque nul ; ils diffèrent donc du Sharpe affiché par QC, qui retranche un taux sans risque. Les machines de calcul ont arrêté toutes les séries avant la fin demandée du 30 septembre : les nœuds utilisés retiennent les 90 derniers jours et ont ramené la fin au 10 juillet 2026, sans erreur. Toutes les versions ont tourné sur les mêmes nœuds, donc sur les mêmes séances.

| Version | Sharpe à taux nul | CAGR | Pire baisse | Rotation par an | Exposition brute moyenne |
|---------|--------|------|-------------|-----------------|--------------------------|
| `intent` (défaut) | 0,90 | 14,6 % | −23,4 % | 8,6 | 1,00 |
| `base` (calcul initial, code avant #19759) | 0,90 | 1,9 % | −4,4 % | 1,4 | 0,15 |
| SectorMomentum seul (`sm`) | 0,87 | 14,9 % | −26,4 % | 8,4 | 1,00 |
| RegimeSwitching seul (`rs`) | 0,91 | 12,5 % | −27,4 % | 9,5 | 1,00 |
| SPY détenu (`spy`) | 0,83 | 13,9 % | −33,7 % | 0,09 | 1,00 |
| 60 % SPY / 40 % IEF (`sixty40`) | 0,88 | 8,9 % | −21,1 % | 0,29 | 1,00 |

Quand le rendement des liquidités est nul, multiplier une série de rendements par une constante positive multiplie sa moyenne et son écart type dans le même rapport. Le Sharpe à taux nul peut ainsi rester presque identique alors que la croissance annualisée (CAGR) et le recul maximal changent fortement. `base` affiche ainsi le Sharpe de RegimeSwitching seul (0,90 contre 0,91), avec une croissance annualisée plus de six fois plus faible (1,9 % contre 12,5 %). Ici, les deux modes détiennent aussi des actifs différents. La corrélation de 0,995 rapproche `intent` de SectorMomentum, tandis que `base` suit RegimeSwitching.

**Les deux modes obtiennent `NO BEATS`.** Aucun avantage de Sharpe sur SPY ou sur le portefeuille de 60 % de SPY et 40 % d’IEF n’est établi. La correction rétablit les budgets prévus : le code devient conforme à ce qu’annonce `MultiStrategyPCM`, sans créer d’avantage démontré. La variante a de plus été choisie après observation du Sharpe hors échantillon du composite d’origine, donc en connaissant une partie de la période. Ce biais favorisait les candidates, ce qui renforce le `NO BEATS`.

<details>
<summary>Examiner les intervalles, les sous-périodes et la contribution de chaque modèle</summary>

Le test rééchantillonne les rendements par blocs circulaires de 21 séances, avec 10 000 tirages et correction de Holm sur les deux références.

| Candidate | Écart avec SPY [IC 95 %] | Écart avec le 60/40 [IC 95 %] | p Holm (SPY / 60/40) |
|-----------|--------------------------|-------------------------------|----------------------|
| `intent` | +0,08 [−0,48 à +0,59] | +0,02 [−0,50 à +0,54] | 0,83 / 0,83 |
| `base` | +0,07 [−0,30 à +0,41] | +0,02 [−0,37 à +0,38] | 0,75 / 0,75 |

Les écarts se calculent avant arrondi. Pour `intent`, ils valent +0,0761 face à SPY, +0,0357 face à `sm` et −0,0010 face à `rs`. La soustraction des Sharpes affichés à deux décimales peut donc donner un autre arrondi. En 2015–2018, `intent` est derrière les deux références (−0,21 contre SPY, −0,32 contre le 60/40). Il devance ensuite SPY de 0,11 en 2019–2022 et de 0,08 de 2023 à juillet 2026. Pour `base`, l’ordre s’inverse. La grille de paramètres et la simulation à frais doublés étaient réservées à une candidate significative : elles n’ont pas été lancées.

Les comparaisons suivantes sont descriptives, hors correction de Holm.

| Écart de Sharpe de `intent` | Estimation | Intervalle |
|---|---:|---:|
| Face à SectorMomentum seul | +0,04 | −0,02 à +0,09 |
| Face à RegimeSwitching seul | 0,00 | −0,45 à +0,45 |
| Face au [composite initial](../Framework_Composite_MomentumRegime/README.md) en mode additif | +0,08 | −0,21 à +0,38 |

La dernière ligne porte sur 2 894 séances communes jusqu’au 9 juillet 2026. Elle compare au run `intent` de #19758 (parts 0,60 / 0,40) simultanément le passage de 60/40 à 85/15 entre modèles, l’ajout de QQQ au classement et le poids accru du court terme. On ne peut en déduire l’effet isolé d’un changement : une fois les parts additionnées, les trois changements ne produisent pas d’écart mesurable. Sous `intent`, GLD fournit 50 % du résultat des positions fermées, QQQ 37 %, SPY 10 % et IEF 3 %.

</details>

## Exécution — reproduire la comparaison

Dans le projet QC `31524424` ou dans une copie, réunir `main.py` et `alpha_models.py` et [attacher la bibliothèque SharedPCM](../SharedPCM/README.md). Le capital initial vaut 100 000. Prévoir 252 séances d’initialisation. Fixer les mêmes dates pour chaque exécution et relever la dernière clôture réellement disponible.

Tous les paramètres sont facultatifs.

| Paramètre | Défaut | Rôle |
|---|---|---|
| `mode` | `intent` | Addition des contributions. Choisir `base` pour la liste filtrée, `sm` ou `rs` pour un modèle à 100 %, `spy` pour SPY détenu ou `sixty40` pour 60 % de SPY et 40 % d’IEF, ces deux témoins étant rééquilibrés à la première barre journalière de chaque mois. |
| `start`, `end` | `2018-01-01`, `2025-01-01` | Bornes de simulation |
| `sm_allocation`, `rs_allocation` | `0.85`, `0.15` | Budgets fixes des deux modèles |
| `sm_weights` | `0.5,0.2,0.2,0.1` | Poids des rendements à 1, 3, 6 et 12 mois |
| `rs_lookback` | `63` | Horizon du classement en régime haussier |
| `fee_mult` | `1` | Multiplicateur des frais |

Pour isoler la reconstruction, commencer par `base` et `intent`. Le protocole prévoyait de retenir `intent` si SectorMomentum apparaissait dans moins de la moitié des appels sous `base` ou si l’écart d’exposition dépassait dix points en faveur de `intent`. Les deux conditions sont réunies. Le compteur constate le filtrage sous `base`, mais reste à zéro dans les deux modes : il ne vérifie pas la reconstruction. La preuve qui discrimine les modes est l’exposition brute, confortée par les corrélations du tableau. Repasser ensuite les modèles seuls avant de comparer la stratégie aux témoins.

## Références et contrôles de reproduction

Le [composite à budgets 60/40](../Framework_Composite_MomentumRegime/README.md) et la section 06 de *Hands-On AI Trading* donnent le point de départ. Le témoin `sixty40` répartit, lui, le capital entre **deux fonds**. Il permet de contrôler le calendrier d’exécution indépendamment des deux modèles.

<details>
<summary>Pourquoi un avis de dividende à minuit modifiait-il les ordres des témoins ?</summary>

Le premier événement du mois peut arriver à minuit sans contenir de cours : en résolution journalière, Lean livre ainsi un avis de dividende seul. Le code initial (`bb89b25ab5`, exécuté tel quel) pouvait alors envoyer les ordres pour l’ouverture du jour même. Le programme attend maintenant une barre de cotation d’au moins un fonds de la liste de cibles du témoin, même avant le premier achat. En données journalières, l’ordre envoyé à la clôture attend l’ouverture suivante. Les modes Framework ne passent pas par ce test et ne changent pas.

Les contrôles du 11 octobre 2026 comparent d’abord les deux versions du 1ᵉʳ janvier 2018 au 1ᵉʳ janvier 2025 (correctif de la tranche de minuit, [#20264](https://github.com/jsboige/CoursIA/issues/20264)). Le protocole en a été pré-enregistré sur l’issue avant les runs (commentaire `c.6103552152`).

| | `spy` avant | `spy` après | `sixty40` avant | `sixty40` après |
|---|---|---|---|---|
| Ordres datés de minuit, heure de New York | 0 | 0 | 129, sur 67 mois | 0 |
| Ordres | 1 | 1 | 143 | 148 |
| Sharpe (QC) | 0,495 | 0,495 | 0,378 | 0,383 |
| CAGR | 13,55 % | 13,55 % | 8,42 % | 8,49 % |
| Pire baisse | −33,6 % | −33,6 % | −21,1 % | −21,1 % |
| Frais, part du capital initial | 0,002 % | 0,002 % | 0,145 % | 0,150 % |
| Backtest | `e25c80ee` | `fe88544c` | `64f22cce` | `144f700c` |

Le témoin SPY ne passe qu’un ordre, l’achat initial : un mois consommé à minuit sans écart à corriger ne laisse aucune trace dans le journal des ordres. Le zéro de cette colonne ne prouve donc pas l’absence du défaut. Pour le 60/40, l’écart de Sharpe QC de 0,005 reste sous le seuil de 0,05 fixé d’avance. Les lignes `spy` et `sixty40` de la mesure du 8 octobre, calculées avec le code d’avant le correctif, ne sont pas réécrites, et le verdict ne change pas.

La seconde fenêtre couvre 381 dates du 2 janvier 2025 au 13 juillet 2026, dernière date disponible pour les deux versions malgré la fin demandée au 30 septembre. Ce complément hors échantillon a été exigé par l’arbitrage de #20264 vers #20310 et pré-enregistré avant les runs (commentaire `c.6109598714`). Il a tourné sur les mêmes projets cloud que la mesure du 8 octobre ; les fenêtres sont passées par les paramètres `start` et `end`, le code restant inchangé.

| | `spy` avant | `spy` après | `sixty40` avant | `sixty40` après |
|---|---|---|---|---|
| Ordres | 1 | 1 | 30 | 31 |
| Ordres de minuit | 0 | 0 | 28 | 0 |
| Sharpe (QC) | 0,649 | 0,649 | 0,560 | 0,558 |
| CAGR | 18,50 % | 18,50 % | 12,82 % | 12,79 % |
| Pire baisse | −18,7 % | −18,7 % | −10,5 % | −10,5 % |
| Backtest | `ea1d1429` | `45187727` | `2a90bd34` | `d4981eef` |

Le contrôle du calendrier conclut à `NO DEGRADATION`. Les deux versions restent identiques en `spy`. Sur le 60/40, le pire écart de Sharpe vaut −0,002 et un ordre de plus part après le correctif : le mois ne se consomme plus sur la tranche de dividende. Les marges fixées d’avance sont respectées partout.

</details>

<details>
<summary>Vérifier le passage au constructeur partagé sur les mêmes ordres</summary>

Le 26 octobre 2026, la version A (`54f9b9eec1`, avec le module partagé) et la version B équipée de l’ancienne copie `portfolio_construction.py` (`fb3d05db0a^`) ont tourné aux paramètres par défaut sur 2018–2025. Les compteurs de B ont été exposés sous les mêmes noms, sans l’argument `watch_source="SectorMomentum"` absent de cette copie. L’instrumentation commune ne passe aucun ordre : elle relève la valeur du portefeuille chaque jour à minuit, initialisation de 252 séances comprise, puis calcule une empreinte SHA-256 par année des ordres (identifiant, date, titre, quantité, statut, prix) et des valeurs relevées.

| | A (module partagé) | B (ancienne copie) |
|---|---|---|
| Ordres | 376 | 376 |
| Valeurs relevées | 2 924 | 2 924 |
| Dernière valeur relevée | 183 024,44 | 183 024,44 |
| Sharpe (QC) | 0,303 | 0,303 |
| CAGR | 8,889 % | 8,889 % |
| Pire baisse | 28,0 % | 28,0 % |

Les empreintes annuelles concordent pour les ordres (8 sur 8) et les valeurs à minuit (9 sur 9). Les 27 statistiques QC, rotation comprise, et les compteurs de diagnostic concordent aussi : la migration (#20188) ne change pas le comportement du projet. Les traces `QC-traces/20188-nr/` sont conservées hors dépôt.

</details>

<details>
<summary>Interpréter le Sharpe négatif de la première comparaison</summary>

Les chiffres historiques ci-dessous n’indiquent pas leur fenêtre exacte. Un profit net de 21,1 % à 1,76 % par an correspond pourtant à environ onze ans, soit la fenêtre d’origine de 2015 à 2025. Dans les deux versions, la contribution de SectorMomentum manquait : le composite initial portait le même défaut (#19740). Attribuer le résultat à une concentration sur ce modèle ou à la rotation de QQQ supposerait que ses instructions aient été exécutées.

| Métrique | Composite initial (T60/RS40) | Cette variante (T85/RS15) | Delta |
|----------|---------------------|---------------------------|-------|
| Sharpe | 0,185 | **−0,74** | −0,925 |
| CAGR | 4,73 % | 1,76 % | −2,97 points |
| Pire baisse | - | 4,4 % | - |
| Profit net | - | 21,1 % | - |
| Beta (vs SPY) | - | 0.081 | - |
| Ordres | - | 403 | - |
| Taux de réussite | - | 71 % | - |

Sur 1 760 séances de 2018 au début de 2025, le run `readme` (`base`) donne un Sharpe QC de −0,72 contre −0,729 dans le registre, une croissance annualisée de 1,87 % contre 1,88 %, un recul de 4,4 % contre 4,3 % et 290 ordres. L’écart de PSR (0 % contre 17,4 %) reste inexpliqué. QC déduit un taux sans risque alors que les 85 % de liquidités ne rapportent rien dans cette simulation. Cette convention explique comment un portefeuille peu exposé peut afficher un Sharpe QC négatif et un Sharpe à taux nul positif (0,90 contre 0,91 pour RegimeSwitching seul) : la variante n’était investie qu’à 15 %. Le beta de 0,081 tient à cette exposition brute, pas au choix des actifs.

</details>
