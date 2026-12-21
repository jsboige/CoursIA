# HAR-RV-Kelly — quand une prévision change sans déplacer un ordre

[↑ Projets QuantConnect](../README.md) · [Changer la règle de taille](../HAR-RV-J-Kelly/README.md) · [Protéger les positions](../RiskKernel/README.md)

Le lundi, deux modèles se prononcent sur le risque d’un fonds. Le premier suggère d’y placer 45 % du portefeuille, le second 80 %. Sur le relevé des ordres, impossible de savoir lequel a servi. Les deux propositions ont rencontré la même limite de **30 % par ligne**.

À quelle fréquence perd-on ainsi l’information que l’on vient de calculer ? Dans la simulation sur six fonds, **1 213 des 1 215 poids positifs** atteignent cette limite. Le projet permet de remonter du relevé des ordres à la prévision et de découvrir à quel endroit les deux modèles deviennent indiscernables.

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture). Suivez d’abord [un lundi de décision](#objectif--suivre-un-lundi-de-décision). Pour refaire le calcul, ouvrez [le carnet et le programme](#fichiers-et-exécution). Pour interpréter le résultat, [comparez les témoins](#résultats--remplacer-la-prévision) puis examinez ce que coûte une sortie anticipée.

## Objectif — suivre un lundi de décision

SPY, EFA et EEM représentent trois marchés d’actions. TLT, GLD et DBC ajoutent les obligations longues, l’or et un panier de matières premières. Pour chaque fonds, le programme tient séparément la chronique des rendements logarithmiques et celle de leurs carrés. Un mouvement de −2 % et un mouvement de +2 % en rendement logarithmique laissent ainsi la même empreinte dans la seconde chronique.

Le modèle HAR cherche dans cette dernière trois mémoires du risque. Il associe la dernière observation aux moyennes de la semaine et du mois, sur 1, 5 et 22 séances, en logarithmes de variance. Une fois 500 observations disponibles, il ajuste la régression par moindres carrés et en renouvelle les coefficients après au moins 22 jours de données.

La direction vient des rendements. Une somme sur cinq jours négative ou nulle écarte la ligne. Si elle est positive, la moyenne des vingt derniers jours intervient encore dans la taille. Le programme retient le quart du rapport entre espérance et variance annualisées, avec un plancher à zéro et un plafond à 0,30. Quatre lignes au plafond demandent ensemble 120 %. Le programme les ramène à 25 % chacune. Deux lignes au plafond laissent 40 % en liquidités.

## Fichiers et exécution

| Point d’entrée | Ce qu'on y apprend |
|---|---|
| [Carnet de recherche](research.ipynb) | Lire les coefficients de la régression puis retrouver la prévision et le poids dans la dernière table. |
| [Algorithme](main.py) | Relier `_fit_har` et `_har_forecast` à `rebalance`, qui décide des ordres le lundi, trente minutes après l’ouverture. |
| [Protections](risk_kernel.py) | Situer le second plafond, celui du portefeuille, après la normalisation des lignes. |
| [Configuration](config.json) et [identifiant distant](cloud-id) | Distinguer l’identifiant local 230839018 du projet distant 31456164. |

**Ce que conserve le carnet.** Le chargement affiche 5 032 observations. Les tables visibles ne couvrent que SPY et EEM. Les deux régressions affichent les mêmes coefficients et un R² de −48,0000. Les prévisions et les poids s’affichent à zéro. Ces sorties ne confirment ni la plage de R² de 0,30 à 0,50 annoncée en conclusion, ni la prépondérance du terme mensuel. Avant d’interpréter un coefficient, il faut vérifier les séries réellement fournies à la régression.

### Exécution sur les mêmes dates

Dans un espace [LEAN configuré](../../GETTING-STARTED.md), lancez `lean backtest "HAR-RV-Kelly"` depuis le dossier des projets. Gardez `kernel=off` et comparez `mode=strategy` à `mode=naivevol` sur les mêmes dates. Puis fixez `mode=strategy` pour étudier les protections. Après 250 jours de préchauffage, le programme actuel démarre avec 100 000 le 1er janvier 2015 et fixe la fin au 1er juillet 2026.

## Approfondissements — Licence et Master

### Une moyenne quotidienne dans une formule de cumul

L’horizon annoncé est de cinq jours. Dans `_har_forecast`, le premier calcul `log_rv_pred` reste hors de l’historique. La boucle y ajoute quatre valeurs et le retour prend l’exponentielle de leur moyenne. On obtient une moyenne géométrique de variances journalières. L’annualisation dans `rebalance` multiplie pourtant cette valeur par 252/5. Pour une même variance quotidienne, le dénominateur du critère de Kelly est donc cinq fois plus petit qu’avec le facteur 252. Le plafond devient d’autant plus facile à atteindre.

Pour mesurer l’effet propre de cette convention, il faudrait changer le facteur, conserver les autres règles et recompter les poids plafonnés. Les simulations ci-dessous décrivent le calcul d’origine.

### Résultats — remplacer la prévision

Le témoin `naivevol` substitue au HAR la moyenne géométrique des 22 dernières variances. Les deux simulations rapportent les mêmes 1 642 ordres et les mêmes frais. Aucune des 2 889 séances comparées ne sépare leurs traces. Ce constat porte sur les décisions. Il laisse ouverte la question de la précision respective des prévisions.

La passe continue du 14 novembre 2026 sépare les clôtures de 2015 à 2024 (F1, 2 516 séances) de celles de janvier 2025 à juin 2026 (F2, 373 séances). Dans chaque fenêtre, le Sharpe des traces est calculé à taux sans risque nul sur une base de 252 séances. `spy` détient SPY, `6040` associe SPY à BND et `ew6` donne le même poids aux six fonds.

| Mode | F1 CAGR | F1 drawdown | F1 Sharpe | F2 CAGR | F2 drawdown | F2 Sharpe |
|---|---|---|---|---|---|---|
| `strategy` | 3,479 % | 15,731 % | 0,491 | 13,487 % | 6,823 % | 1,224 |
| `spy` | 13,216 % | 33,668 % | 0,794 | 19,385 % | 18,741 % | 1,080 |
| `6040` | 8,593 % | 21,694 % | 0,810 | 13,800 % | 11,247 % | 1,217 |
| `ew6` | 5,835 % | 21,480 % | 0,580 | 24,416 % | 9,176 % | 1,849 |
| `naivevol` | 3,479 % | 15,731 % | 0,491 | 13,487 % | 6,823 % | 1,224 |

Sur F1, le recul maximal est environ deux fois plus faible que celui de SPY, avec un Sharpe inférieur. Sur F2, la stratégie passe devant SPY de 0,144 en Sharpe, mais le panier équipondéré atteint 1,849. Le choix de l’univers mérite donc autant d’attention que la prévision. Aucun des écarts testés ne résiste à la correction de Holm.

<details>
<summary>Examiner les tests appariés, les ordres et les références des cinq simulations</summary>

| F1 (2516 séances) | Écart | Corrélation | p Ledoit-Wolf | IC 95 % bootstrap | p Holm |
|---|---|---|---|---|---|
| contre `spy` | −0,303 | 0,294 | 0,365 | [−0,952 ; +0,335] | 1,0 |
| contre `6040` | −0,318 | 0,330 | 0,345 | [−0,975 ; +0,313] | 1,0 |
| contre `ew6` | −0,089 | 0,501 | 0,764 | [−0,637 ; +0,469] | 1,0 |

| F2 (373 séances) | Écart | Corrélation | p Ledoit-Wolf | IC 95 % bootstrap | p Holm |
|---|---|---|---|---|---|
| contre `spy` | +0,144 | 0,374 | 0,868 | [−1,671 ; +1,725] | 1,0 |
| contre `6040` | +0,007 | 0,384 | 0,994 | [−1,745 ; +1,520] | 1,0 |
| contre `ew6` | −0,625 | 0,679 | 0,298 | [−1,777 ; +0,381] | 1,0 |

Les statistiques natives de la plateforme déduisent un taux sans risque et couvrent la passe entière. Le CAGR est le rendement annuel composé, le drawdown la plus forte baisse depuis un sommet et le PSR le ratio de Sharpe probabiliste.

| `mode` | Backtest | Ordres | Sharpe (QC) | CAGR | Drawdown max | Profit net | PSR |
|---|---|---|---|---|---|---|---|
| `strategy` | `4ba35090f1e841fe6ccb820520b55c6a` | 1642 | 0,153 | 4,706 % | 15,700 % | 69,736 % | 0,025 % |
| `spy` | `35760d7e05958612ddb3022f1d4861be` | 2 | 0,557 | 13,891 % | 33,700 % | 346,619 % | 2,620 % |
| `6040` | `426393e633ce4a28eadd0f7e34e0bcb6` | 698 | 0,468 | 9,183 % | 21,700 % | 174,790 % | 1,233 % |
| `ew6` | `2ce5cab10334be61d06565a18ffb4aaf` | 1512 | 0,379 | 7,984 % | 21,500 % | 142,007 % | 0,481 % |
| `naivevol` | `4f0cfe9d245c282e5a0318bd02937f24` | 1642 | 0,153 | 4,706 % | 15,700 % | 69,736 % | 0,025 % |

Projet 31456164, compilation `9ddf80f4c8379d0f5e78e21114f45ca0-2829b9bff149def10e9b688c3ce39622`, empreinte du programme `59654a6121d06c4d…`. Le témoin sans instrumentation `e5937392d62a1fb2c6a4277b81ac37df` retrouve les 1 358 ordres de F1. Les graphiques `shadow` puis `shadow2` répartissent les clôtures sur cinq séries, de `e0` à `e4`. La première trace figure sous `har-rv-kelly` dans [le registre des stratégies](../../ML-Training-Pipeline/shadow/league_members.json).

La mesure situe le premier calcul de poids au 4 janvier 2016, après l’accumulation des observations, et compte 145 normalisations sur 492 décisions. Les 99,8 % de poids plafonnés sont comptés avant cette opération. Le délai moyen d’exécution annoncé est de 21 534 secondes, jusqu’à la clôture du jour. Le compteur de liquidités donne 532 séances à plat sur 2 890 relevés.

</details>

### Noyau de risque déterministe (#24698)

Quand un fonds touche son seuil de vente le mardi, sa place reste libre jusqu’au lundi suivant. Les autres fonds poursuivent leur trajectoire. Le [noyau commun](../RiskKernel/README.md) permet de distinguer le coût de cette attente de celui d’une exposition initiale plus faible.

| `kernel` | Plafond d'exposition à 90 % | Stop à 2 ATR(14) | Coupe-circuit à −3 % |
|---|---|---|---|
| `off` (défaut) | non | non | non |
| `cap90` | oui | non | non |
| `kernel_nocb` | oui | oui | non |
| `kernel` | oui | oui | oui |

Le plafond réduit les cibles proportionnellement. Les cours peuvent ensuite porter l’exposition à 0,917. Le stop est replacé à deux amplitudes vraies moyennes sur 14 séances sous le prix de référence du nouvel ordre. Après une perte journalière d’au moins 3 % à la clôture, le coupe-circuit vend à l’ouverture suivante, laisse passer une séance puis reprend les cibles en vigueur. La taille reste déterminée par Kelly. La règle qui risquerait 0,5 % du capital au stop est absente.

Du 1er janvier 2015 au 1er janvier 2025, le seul plafond fait passer le recul maximal de 15,7 % à 15,5 %. Avec les stops, il descend à 12,6 %, tandis que le rendement annuel passe de 3,47 % à 2,78 %. Les 222 ventes sur seuil ajoutent 106 séances entièrement en liquidités. Deux coupures générales réduisent encore la baisse de 0,2 point. Aucune différence de Sharpe n’est établie par le test apparié.

<details>
<summary>Retrouver les mesures du 13 novembre 2026 et comparer trois portefeuilles</summary>

| `kernel` | Backtest | Ordres | Sharpe (QC) | CAGR | Drawdown max | Profit net | PSR | Stops | Coupures | Exposition max | Séances à plat |
|---|---|---|---|---|---|---|---|---|---|---|---|
| code nu | `995560424f5e0f6e18ff84a126d03bb3` | 1358 | 0,065 | 3,470 % | 15,7 % | 40,681 % | 0,018 % | — | — | — | — |
| `off` | `c700ad0175a8c8012d5865c2cb7f7379` | 1358 | 0,065 | 3,470 % | 15,7 % | 40,681 % | 0,018 % | 0 | 0 | 1,0191 | 523 / 2516 (21 %) |
| `cap90` | `be3cbb6e8e7d06918de3264259b2f049` | 1355 | 0,060 | 3,430 % | 15,5 % | 40,147 % | 0,016 % | 0 | 0 | 0,9173 | 523 / 2516 (21 %) |
| `kernel_nocb` | `021617f247331e060dcf06731c3892c2` | 2163 | −0,025 | 2,781 % | 12,6 % | 31,584 % | 0,004 % | 222 | 0 | 0,9174 | 629 / 2516 (25 %) |
| `kernel` | `5713297bb5e872b36e7b7b80d4a9090c` | 2164 | −0,022 | 2,809 % | 12,4 % | 31,945 % | 0,005 % | 222 | 2 | 0,9174 | 631 / 2516 (25 %) |

Le code de référence `0ddc1e46fd` du projet 39328653 et `off` du projet 39328660 produisent les mêmes ordres, titre, date, quantité et type compris. Les compilations sont `93edc4052254b0197f7483fb5a12f230-6725a12c2c2991872db58f69a7accbee` et `08a275404053555c3da676b2590e98d2-9889056cf07ad03339281937e1ce3e09`, avec les empreintes `c80afa6189cd…` et `706eef6cefa3…`. Une mesure antérieure indiquait 0,146 de Sharpe, 4,23 % de rendement annuel et 12,8 % de baisse. L’écart demeure inexpliqué.

Le premier ordre date du 11 janvier 2016. Sur les 395 rééquilibrages avec ordres sous `off`, l’exposition dépasse 0,95 dans 29 % des cas et se situe entre 0,85 et 0,95 dans 16 % des cas. Le décompte de `kernel_nocb` inclut 1 158 ordres ordinaires exécutés, 222 stops exécutés, 782 annulés et un encore actif. Les coupures suivent les clôtures du 11 juin 2020 et du 9 mars 2022.

| Mode contre `off` | Sharpe du mode | Sharpe `off` | Écart | Corrélation | p Ledoit-Wolf | IC 95 % bootstrap | p Newey-West | p de Holm |
|---|---|---|---|---|---|---|---|---|
| `cap90` | 0,506 | 0,491 | +0,014 | 0,999 | 0,353 | [−0,016 ; 0,043] | 0,650 | 1,0 |
| `kernel_nocb` | 0,471 | 0,491 | −0,020 | 0,906 | 0,880 | [−0,280 ; 0,239] | 0,432 | 1,0 |
| `kernel` | 0,476 | 0,491 | −0,016 | 0,906 | 0,906 | [−0,279 ; 0,244] | 0,450 | 1,0 |

Les intervalles proviennent de 2 000 rééchantillonnages stationnaires par blocs de longueur moyenne 10, graine 0. Le [programme de comparaison](../Paradox46Benchmarks/significance.py) apparie les rendements journaliers à taux nul. Pour les deux modes avec stops, la corrélation de 0,906 s’accompagne d’un intervalle large d’environ ±0,26 autour de l’écart.

| Projet | Portefeuille | Coût du stop sur le CAGR | Gain sur le drawdown |
|---|---|---|---|
| `Cloud-VolTargeting` | une ligne, rééquilibrage mensuel | lourd : CAGR divisé par deux sur 2007-2026 | 6,1 à 6,4 points |
| `HAR-RV-Kelly` | six lignes, rééquilibrage du lundi | intermédiaire : 0,7 point, un cinquième du CAGR | 3,1 points |
| `DeterministicRiskKernel-QC` | dix ETF, rééquilibrage hebdomadaire | presque nul | net |

Les univers et les calendriers diffèrent. Comparer les coûts suggère une expérience sur la durée d’attente après le stop, sans isoler encore son effet.

</details>

## Sources et prolongements

- *A Simple Approximate Long-Memory Model of Realized Volatility* (2009) pour la mémoire à plusieurs horizons.
- *A New Interpretation of Information Rate* (1956) pour le critère de taille.
- [Modèle de risque déterministe](https://arxiv.org/abs/2610.30557), [portage sur dix fonds](../DeterministicRiskKernel-QC/README.md) et [ciblage sur un seul fonds](../Cloud-VolTargeting/README.md) pour étudier la durée d’une sortie.
