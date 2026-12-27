# HAR-RV-Kelly — quand une prévision change sans déplacer un ordre

[↑ Projets QuantConnect](../README.md) · [Changer la règle de taille](../HAR-RV-J-Kelly/README.md) · [Protéger les positions](../RiskKernel/README.md)

Le lundi, deux modèles se prononcent sur le risque d’un fonds. Le premier suggère d’y placer 45 % du portefeuille, le second 80 %. Sur le relevé des ordres, impossible de savoir lequel a servi. Les deux propositions ont rencontré la même limite de **30 % par ligne**.

À quelle fréquence perd-on ainsi l’information que l’on vient de calculer ? Dans la simulation sur six fonds, **1 182 des 1 216 poids positifs** atteignent cette limite, alors même que la variance est corrigée. Le projet permet de remonter du relevé des ordres à la prévision et de découvrir à quel endroit les deux modèles deviennent indiscernables.

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture). Suivez d’abord [un lundi de décision](#objectif--suivre-un-lundi-de-décision). Pour refaire le calcul, ouvrez [le carnet et le programme](#fichiers-et-exécution). Pour interpréter le résultat, [comparez les témoins](#résultats--remplacer-la-prévision) puis examinez ce que coûte une sortie anticipée.

## Objectif — suivre un lundi de décision

SPY, EFA et EEM représentent trois marchés d’actions. TLT, GLD et DBC ajoutent les obligations longues, l’or et un panier de matières premières. Pour chaque fonds, le programme tient séparément la chronique des rendements logarithmiques et celle de leurs carrés, la variance réalisée. Un mouvement de −2 % et un mouvement de +2 % en rendement logarithmique laissent ainsi la même empreinte dans la seconde chronique.

Le modèle HAR (*Heterogeneous Autoregressive*, soit autorégressif à plusieurs horizons ; Corsi, 2009) cherche dans cette dernière trois mémoires du risque. Il associe la dernière observation aux moyennes de la semaine et du mois, sur 1, 5 et 22 séances, en logarithmes de variance. Une fois 500 observations disponibles, il ajuste la régression par moindres carrés et en renouvelle les coefficients après au moins 22 jours de données.

La direction vient des rendements. Une somme sur cinq jours négative ou nulle écarte la ligne. Si elle est positive, la moyenne des vingt derniers jours intervient encore dans la taille. Le programme retient le quart du rapport entre espérance et variance annualisées, avec un plancher à zéro et un plafond à 0,30. Quatre lignes au plafond demandent ensemble 120 %. Le programme les ramène à 25 % chacune. Deux lignes au plafond laissent 40 % en liquidités.

## Fichiers et exécution

| Point d’entrée | Ce qu’on y apprend |
|---|---|
| [Carnet de recherche](research.ipynb) | Lire les coefficients de la régression, comparer les prévisions hors échantillon et voir qui, de la variance ou du plafond, décide du poids. |
| [Prévision de variance](har_variance.py) | Comparer les calculs `legacy` et `corrected`. La stratégie et le carnet utilisent ce même module. |
| [Algorithme](main.py) | Relier `_har_fit` et `_annual_variance` à `rebalance`, qui décide des ordres le lundi, trente minutes après l’ouverture. |
| [Protections](risk_kernel.py) | Situer le second plafond, celui du portefeuille, après la normalisation des lignes. Le fichier est une copie identique de `RiskKernel/risk_kernel.py`, le module commun. |
| [Configuration](config.json) et [identifiant distant](cloud-id) | Distinguer l’identifiant local 230839018 du projet distant 31456164. |

**Ce que montre le carnet.** Les six fonds couvrent les mêmes 2 516 séances, de janvier 2015 à fin décembre 2024. Sur les 500 dernières, la régression explique moins de 4 % de la variance du logarithme. Hors échantillon, le calcul d’origine prévoit environ 4 % de la variance réalisée et le calcul corrigé 92 %. Un test de Diebold-Mariano ne sépare pas le modèle d’une moyenne sur 22 séances (p = 0,50).

### Exécution sur les mêmes dates

Dans un espace [LEAN configuré](../../GETTING-STARTED.md), lancez `lean backtest "HAR-RV-Kelly"` depuis le dossier des projets. Sur QuantConnect Cloud, ouvrez le projet, compilez-le, puis lancez le backtest. Gardez `kernel=off` et comparez `mode=strategy` à `mode=naivevol` sur les mêmes dates. Puis fixez `mode=strategy` pour étudier les protections : le code refuse un noyau actif sur un portefeuille de référence. Le préchauffage dure 250 jours. Le programme démarre avec 100 000 le 1er janvier 2015 et fixe la fin au 1er juillet 2026. Une ligne n’est négociée qu’une fois qu’elle compte 500 variances réalisées, si bien que le premier ordre tombe en janvier 2016. Le paramètre `variance` choisit le calcul de la variance prévue : `corrected` par défaut, `legacy` pour rejouer les mesures d’origine.

## Approfondissements — Licence et Master

### Une moyenne quotidienne dans une formule de cumul

L’horizon annoncé est de cinq jours. Le calcul d’origine, que `variance=legacy` rejoue, avait trois défauts. Il annualisait une variance journalière par 252/5 au lieu de 252, soit un facteur 5. Il prenait l’exponentielle de la moyenne des logarithmes prévus, une moyenne géométrique que rien ne corrigeait. Il itérait la régression sur quatre jours au lieu de cinq. Le dénominateur du critère de Kelly était donc très inférieur à la variance réalisée, et le plafond d’autant plus facile à atteindre.

Le calcul par défaut, `variance=corrected`, prend la moyenne arithmétique sur cinq jours, applique le facteur de *smearing* (la moyenne des exponentielles des résidus de la régression) et annualise par 252. La section suivante mesure ce que ce changement déplace.

### Résultats — corriger la variance (#34558)

Cinq simulations du 25 décembre 2026 couvrent la passe continue du 1er janvier 2015 au 1er juillet 2026. *Prévue / réalisée* rapporte, dans l’algorithme, la variance prévue à la moyenne des carrés des rendements des cinq séances suivantes. `voltarget` donne à chaque ligne un poids inverse de la volatilité prévue, pour une cible de 10 %, sans rendement moyen ni filtre de tendance ; `voltargetnaive` fait de même avec la moyenne des 22 dernières variances.

| `mode` / `variance` | Sharpe (QC) | CAGR | Drawdown max | Prévue / réalisée | Poids au plafond 0,30 |
|---|---|---|---|---|---|
| `strategy` / `legacy` | 0,152 | 4,698 % | 15,7 % | 0,040 | 1214/1216 |
| `strategy` / `corrected` | 0,162 | 4,794 % | 14,5 % | 0,906 | 1182/1216 |
| `naivevol` / `corrected` | 0,167 | 4,837 % | 14,7 % | 1,005 | 1184/1216 |
| `voltarget` / `corrected` | 0,197 | 4,833 % | 12,1 % | 0,906 | 2/2952 |
| `voltargetnaive` / `corrected` | 0,223 | 5,083 % | 11,3 % | 1,005 | 19/2952 |

La variance est maintenant au bon niveau, mais la règle de Kelly bouge à peine : le plafond décide toujours. Le ciblage de volatilité laisse la prévision dimensionner les lignes et réduit le drawdown. **Verdict : NO BEATS** pour les cinq simulations, toutes sous le Sharpe de 0,557 de SPY détenu. La moyenne sur 22 séances fait aussi bien ou mieux que HAR. Aucun test apparié n’a été lancé sur ces cinq simulations : leurs écarts sont des Sharpe ponctuels.

Des [cinq prédictions écrites avant les runs](https://github.com/jsboige/CoursIA/issues/34558#issuecomment-8052267726), la première est **réfutée** par son propre critère, qui excluait tout écart avec la mesure de #26329 : `legacy` rend 1 639 ordres, un Sharpe de 0,152 et un CAGR de 4,698 %, contre 1 642, 0,153 et 4,706 % ; 1 214 des 1 216 poids sont au plafond, contre 1 213 des 1 215. L’écart est petit et sa cause n’est pas établie. Les quatre autres sont tenues. Les identifiants des simulations figurent dans le [README anglais](README.en.md#variance-defect-fixed-34558).

### Résultats — remplacer la prévision

Les mesures de cette section et de la suivante datent du calcul d’origine (`variance=legacy`) : une relance avec la valeur par défaut ne les reproduit pas.

Le témoin `naivevol` substitue au HAR la moyenne géométrique des 22 dernières variances. Les deux simulations rapportent les mêmes 1 642 ordres et les mêmes frais. Aucune des 2 889 séances comparées ne sépare leurs traces. Le modèle HAR n’entre donc jamais dans le dimensionnement : gonflé par le défaut d’échelle, le Kelly dépasse le plafond sur presque tous les poids, puis la renormalisation rend le portefeuille équipondéré entre les lignes dont le momentum sur cinq jours est positif. La corrélation avec `ew6`, la plus haute des bancs (0,50 sur F1, 0,68 sur F2), confirme cette lecture. La mesure de la section précédente montre que corriger la variance ne suffit pas : la règle de taille doit changer elle aussi. Ce constat porte sur les décisions. Il laisse ouverte la question de la précision respective des prévisions.

La passe continue du 14 novembre 2026, du 1er janvier 2015 au 1er juillet 2026, suit le protocole de la ligue (#26329, protocole #21594, gabarit #22828) : les cinq modes sont choisis par le paramètre `mode` d’un seul code. Elle sépare les clôtures de 2015 à 2024 (F1, 2 516 séances, la période codée lors des mesures du noyau) de celles de janvier 2025 à juin 2026 (F2, 373 séances, hors de cette période). Dans chaque fenêtre, le Sharpe des traces est calculé à taux sans risque nul sur une base de 252 séances. `spy` détient SPY, `6040` associe SPY à BND et `ew6` donne le même poids aux six fonds. Les graphiques `shadow` puis `shadow2` répartissent les clôtures sur cinq séries, de `e0` à `e4` ; le second reprend à `e0` pour les séances de F2. La stratégie reste causale : sa trace F1 dans la passe continue est celle d’une passe arrêtée fin 2024, et l’année initiale en liquidités, avant l’accumulation de 500 variances réalisées, entre dans la mesure telle que le code la vit.

| Mode | F1 CAGR | F1 drawdown | F1 Sharpe | F2 CAGR | F2 drawdown | F2 Sharpe |
|---|---|---|---|---|---|---|
| `strategy` | 3,479 % | 15,731 % | 0,491 | 13,487 % | 6,823 % | 1,224 |
| `spy` | 13,216 % | 33,668 % | 0,794 | 19,385 % | 18,741 % | 1,080 |
| `6040` | 8,593 % | 21,694 % | 0,810 | 13,800 % | 11,247 % | 1,217 |
| `ew6` | 5,835 % | 21,480 % | 0,580 | 24,416 % | 9,176 % | 1,849 |
| `naivevol` | 3,479 % | 15,731 % | 0,491 | 13,487 % | 6,823 % | 1,224 |

Sur F1, le recul maximal est environ deux fois plus faible que celui de SPY (15,7 % contre 33,7 %), avec un Sharpe inférieur (0,491 contre 0,794) : la stratégie paie son rendement faible, pas sa protection. Sur F2, la stratégie passe devant SPY de 0,144 en Sharpe, mais le panier équipondéré atteint 1,849. La fenêtre lui donne 13,5 % par an pour 6,8 % de recul, contre 24,4 % par an pour l’univers équipondéré : elle favorise l’univers, pas le modèle. Le choix de l’univers mérite donc autant d’attention que la prévision. Aucun des écarts testés ne résiste à la correction de Holm.

**Verdict : NO BEATS sur F1**, car le Sharpe 0,491 reste sous les 0,794 de SPY détenu ; **INCONCLUSIVE sur F2**, car l’écart de +0,144 contre `spy` n’est pas significatif (p de Holm 1,0). Sur la passe continue, le Sharpe QC de 0,153 contre 0,557 confirme le NO BEATS.

<details>
<summary>Examiner les tests appariés, les ordres et les références des cinq simulations</summary>

Le [programme de comparaison](../Paradox46Benchmarks/significance.py) teste la stratégie contre `spy` et `6040` pour le verdict, contre `ew6` et `naivevol` pour le diagnostic, fenêtre par fenêtre. Il combine l’écart de Sharpe de Ledoit-Wolf, le bootstrap stationnaire, Newey-West et la correction de Holm. Les tables ci-dessous en donnent les trois comparaisons avec témoin ; `naivevol` a une trace identique à celle de la stratégie, donc un écart nul.

| F1 (2 516 séances) | Écart | Corrélation | p Ledoit-Wolf | IC 95 % bootstrap | p Holm |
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
| `strategy` | `4ba35090f1e841fe6ccb820520b55c6a` | 1 642 | 0,153 | 4,706 % | 15,700 % | 69,736 % | 0,025 % |
| `spy` | `35760d7e05958612ddb3022f1d4861be` | 2 | 0,557 | 13,891 % | 33,700 % | 346,619 % | 2,620 % |
| `6040` | `426393e633ce4a28eadd0f7e34e0bcb6` | 698 | 0,468 | 9,183 % | 21,700 % | 174,790 % | 1,233 % |
| `ew6` | `2ce5cab10334be61d06565a18ffb4aaf` | 1 512 | 0,379 | 7,984 % | 21,500 % | 142,007 % | 0,481 % |
| `naivevol` | `4f0cfe9d245c282e5a0318bd02937f24` | 1 642 | 0,153 | 4,706 % | 15,700 % | 69,736 % | 0,025 % |

Projet 31456164, compilation `9ddf80f4c8379d0f5e78e21114f45ca0-2829b9bff149def10e9b688c3ce39622` (`BuildSuccess`), empreinte du programme `59654a6121d06c4d…`. Le témoin sans instrumentation `e5937392d62a1fb2c6a4277b81ac37df` (compile `a8567b86…5a12c2c2991872db58f69a7accbee`, empreinte sha256 `c80afa6189cd5638…`) retrouve les 1 358 ordres de F1, à la date, au titre et à la quantité près : le code de mesure ne change pas la stratégie. Il retrouve aussi la mesure de #24698 (Sharpe QC 0,065, CAGR 3,470 %, drawdown 15,700 %). La première trace figure sous `har-rv-kelly` dans [le registre des stratégies](../../ML-Training-Pipeline/shadow/league_members.json).

La mesure situe au 4 janvier 2016 le premier lundi où un fonds dispose de 500 variances réalisées. Le compteur de rééquilibrages ne regarde pas si le poids calculé est nul : il en compte 492, dont 145, soit 29 %, où la somme des poids dépasse 1. Les 99,8 % de poids plafonnés sont comptés avant cette renormalisation. Les ordres partent le lundi trente minutes après l’ouverture ; le délai moyen d’exécution annoncé est de 21 534 secondes, soit environ six heures, jusqu’à la clôture du jour (#20264). Le compteur de liquidités donne 532 séances à plat sur 2 890 relevés (18 %).

**Prédictions écrites avant les runs** (body de #26329), chacune confrontée au résultat :

1. Innocuité tenue : **tenue**.
2. F1 : NO BEATS ou INCONCLUSIVE, pas de BEATS : **tenue** (NO BEATS).
3. Plus de la moitié des poids non nuls bornés à 0,30 : **tenue** (99,8 %).
4. `naivevol` : écart non significatif face à `strategy`, le plafond dominant : **tenue au-delà** — l’écart est nul, identité parfaite.
5. `ew6` : écart non significatif : **tenue**.
6. F2 : sans prédiction (INCONCLUSIVE).

**Traces et panier.** Dépôt : `G:\Mon Drive\MyIA\IA\QC-traces\26329-har-rv-kelly-held-references\` — un dossier par run (`backtest.json` relecture verbatim, `backtest_id.txt`, `chart.json` trace F1, `chart-f2.json` trace F2, `plan.json` avec empreinte du `main.py` mesuré), le témoin nu dans `control/`, `significance-f1/f2.json` (sorties de l’organe), `innocuite.txt` et les journaux d’ordres (`orders-nu.json`, `orders-strategy.json`).

Suites possibles, non mesurées : refaire l’ablation du noyau avec la variance corrigée, tester un stop plus large ou une ré-entrée dans la semaine.

</details>

### Noyau de risque déterministe (#24698)

Quand un fonds touche son seuil de vente le mardi, sa place reste libre jusqu’au lundi suivant. Les autres fonds poursuivent leur trajectoire. Le [noyau commun](../RiskKernel/README.md), qui reprend les règles de risque du système Steward décrites dans l’article cité en référence, permet de distinguer le coût de cette attente de celui d’une exposition initiale plus faible. Le projet [`DeterministicRiskKernel-QC`](../DeterministicRiskKernel-QC/README.md) en est le portage de référence dans le dépôt. Avec la valeur par défaut, `kernel=off`, le code de la stratégie est inchangé.

| `kernel` | Plafond d’exposition à 90 % | Stop à 2 ATR(14) | Coupe-circuit à −3 % |
|---|---|---|---|
| `off` (défaut) | non | non | non |
| `cap90` | oui | non | non |
| `kernel_nocb` | oui | oui | non |
| `kernel` | oui | oui | oui |

Le plafond réduit les cibles proportionnellement. Les cours peuvent ensuite porter l’exposition à 0,917. Le stop est un ordre `StopMarket` replacé à deux amplitudes vraies moyennes sur 14 séances sous le prix de référence du nouvel ordre. Après une perte journalière d’au moins 3 % à la clôture, le coupe-circuit vend à l’ouverture suivante (`MarketOnOpen`), laisse passer une séance puis reprend les cibles en vigueur. La taille reste déterminée par Kelly, bornée à 0,30. La règle qui risquerait 0,5 % du capital au stop est absente.

Du 1er janvier 2015 au 1er janvier 2025, fenêtre codée à l’époque de ces mesures, le seul plafond fait passer le recul maximal de 15,7 % à 15,5 %. Il ramène l’exposition à 0,90 les semaines où elle la dépasse : cela coûte 0,04 point de CAGR et ne gagne que 0,2 point de drawdown. Avec les stops, le recul descend à 12,6 %, tandis que le rendement annuel passe de 3,47 % à 2,78 %. Les 222 ventes sur seuil ajoutent 106 séances entièrement en liquidités et privent de bien davantage de séances les lignes isolées. Deux coupures générales réduisent encore la baisse de 0,2 point : face à `kernel_nocb`, elles apportent +0,028 point de CAGR et −0,2 point de drawdown. Aucune différence de Sharpe n’est établie par le test apparié.

**Verdict : NO BEATS** pour `kernel` et `kernel_nocb`, dont le Sharpe ponctuel est inférieur à celui de `off`. Verdict **INCONCLUSIVE** pour `cap90`, dont l’écart positif n’est pas significatif (p de Holm 1,0).

<details>
<summary>Retrouver les mesures du 13 novembre 2026 et comparer trois portefeuilles</summary>

Les cinq backtests du 13 novembre 2026 ont tourné dans l’espace de backtest du cours, sur la fenêtre codée à l’époque : du 1er janvier 2015 au 1er janvier 2025, soit 2 516 dates négociables. Le programme s’arrête maintenant au 1er juillet 2026 et ne propose aucun paramètre de dates : une relance couvre aussi les séances de F2.

| `kernel` | Backtest | Ordres | Sharpe (QC) | CAGR | Drawdown max | Profit net | PSR | Stops | Coupures | Exposition max | Séances à plat |
|---|---|---|---|---|---|---|---|---|---|---|---|
| code nu | `995560424f5e0f6e18ff84a126d03bb3` | 1 358 | 0,065 | 3,470 % | 15,7 % | 40,681 % | 0,018 % | — | — | — | — |
| `off` | `c700ad0175a8c8012d5865c2cb7f7379` | 1 358 | 0,065 | 3,470 % | 15,7 % | 40,681 % | 0,018 % | 0 | 0 | 1,0191 | 523 / 2 516 (21 %) |
| `cap90` | `be3cbb6e8e7d06918de3264259b2f049` | 1355 | 0,060 | 3,430 % | 15,5 % | 40,147 % | 0,016 % | 0 | 0 | 0,9173 | 523 / 2 516 (21 %) |
| `kernel_nocb` | `021617f247331e060dcf06731c3892c2` | 2 163 | −0,025 | 2,781 % | 12,6 % | 31,584 % | 0,004 % | 222 | 0 | 0,9174 | 629 / 2 516 (25 %) |
| `kernel` | `5713297bb5e872b36e7b7b80d4a9090c` | 2 164 | −0,022 | 2,809 % | 12,4 % | 31,945 % | 0,005 % | 222 | 2 | 0,9174 | 631 / 2 516 (25 %) |

Le run `bare`, qui exécute le `main.py` de `0ddc1e46fd` sur le projet 39328653, et `off` du projet 39328660 produisent les mêmes ordres, titre, date, quantité et type compris. Les compilations `93edc4052254b0197f7483fb5a12f230-6725a12c2c2991872db58f69a7accbee` et `08a275404053555c3da676b2590e98d2-9889056cf07ad03339281937e1ce3e09` sont `BuildSuccess`, avec les empreintes `c80afa6189cd…` et `706eef6cefa3…`. Une mesure antérieure indiquait 0,146 de Sharpe, 4,23 % de rendement annuel et 12,8 % de baisse dans le [relevé de simulations](../../../../docs/qc/qc-strategies-status.md). L’écart demeure inexpliqué.

Le premier ordre date du 11 janvier 2016. Avant cette date, une ligne n’est pas négociée tant qu’elle n’a pas 500 variances réalisées ; cette année à plat entre dans les séances à plat de tous les modes. Sur les 395 rééquilibrages avec ordres sous `off`, l’exposition dépasse 0,95 dans 29 % des cas et se situe entre 0,85 et 0,95 dans 16 % des cas. Cette exposition est relevée au prix d’exécution et rapportée à la valeur de clôture du jour. Les coupures suivent les clôtures du 11 juin 2020 et du 9 mars 2022. Les ordres comptent aussi les stops annulés : chaque rééquilibrage annule le stop d’une ligne avant de le reposer. Le décompte de `kernel_nocb` inclut 1 158 ordres ordinaires exécutés, 222 stops exécutés, 782 annulés et un encore actif. Les 222 stops se répartissent entre 16 et 36 par an.

| Mode contre `off` | Sharpe du mode | Sharpe `off` | Écart | Corrélation | p Ledoit-Wolf | IC 95 % bootstrap | p Newey-West | p de Holm |
|---|---|---|---|---|---|---|---|---|
| `cap90` | 0,506 | 0,491 | +0,014 | 0,999 | 0,353 | [−0,016 ; 0,043] | 0,650 | 1,0 |
| `kernel_nocb` | 0,471 | 0,491 | −0,020 | 0,906 | 0,880 | [−0,280 ; 0,239] | 0,432 | 1,0 |
| `kernel` | 0,476 | 0,491 | −0,016 | 0,906 | 0,906 | [−0,279 ; 0,244] | 0,450 | 1,0 |

Les intervalles proviennent de 2 000 rééchantillonnages stationnaires par blocs de longueur moyenne 10, graine 0. Le [programme de comparaison](../Paradox46Benchmarks/significance.py) apparie les rendements journaliers à taux nul. La colonne Newey-West teste l’écart des rendements moyens en tenant compte de la dépendance entre séances voisines. Pour les deux modes avec stops, la corrélation de 0,906 s’accompagne d’un intervalle large d’environ ±0,26 autour de l’écart.

| Projet | Portefeuille | Coût du stop sur le CAGR | Gain sur le drawdown |
|---|---|---|---|
| `Cloud-VolTargeting` | une ligne, rééquilibrage mensuel | lourd : CAGR divisé par deux sur 2007-2026 | 6,1 à 6,4 points |
| `HAR-RV-Kelly` | six lignes, rééquilibrage du lundi | intermédiaire : 0,7 point, un cinquième du CAGR | 3,1 points |
| `DeterministicRiskKernel-QC` (#25221) | dix ETF, rééquilibrage hebdomadaire | presque nul | net |

Les univers et les calendriers diffèrent. Comparer les coûts suggère une expérience sur la durée d’attente après le stop, sans isoler encore son effet. Ici, un stop ne vide qu’une ligne, et au plus jusqu’au lundi suivant. Une hypothèse, non mesurée, expliquerait le coût intermédiaire : le rendement de la stratégie est faible (3,5 % par an), si bien que chaque semaine perdue par une ligne stoppée en emporte une part plus grande.

**Prédictions écrites avant les runs** (commentaire `[CLAIMED]` de #24698), chacune confrontée au résultat :

1. Innocuité tenue : **tenue**.
2. Le plafond mord souvent et baisse CAGR et drawdown, sans écart de Sharpe significatif : **tenue**, avec un effet plus faible qu’attendu.
3. Le stop baisse le drawdown à CAGR proche : **en partie fausse**. Le drawdown baisse bien, mais le CAGR perd un cinquième de sa valeur.
4. Le coupe-circuit est presque inerte : **tenue**.
5. `kernel` contre `off` donne INCONCLUSIVE : **fausse**. Le Sharpe ponctuel de `kernel` est inférieur, donc NO BEATS, sans significativité dans un sens ni dans l’autre.

</details>

## Sources et prolongements

- Corsi, F. (2009), *A Simple Approximate Long-Memory Model of Realized Volatility*, Journal of Financial Econometrics, pour la mémoire à plusieurs horizons.
- Kelly, J.L. (1956), *A New Interpretation of Information Rate*, Bell System Technical Journal, pour le critère de taille.
- Feng, Y., Dai, J., Pan, L., Lau, N., Xu, J. et Liu, Y. (2026), *Governed Self-Evolution for Autonomous Investing: A Multi-Agent LLM System with an Invariant Core* ([arXiv 2610.30557](https://arxiv.org/abs/2610.30557)), pour les règles de risque du cœur déterministe du système Steward : stop, plafond d’exposition et coupe-circuit. Le [portage sur dix fonds](../DeterministicRiskKernel-QC/README.md) et le [ciblage sur un seul fonds](../Cloud-VolTargeting/README.md) permettent d’étudier la durée d’une sortie.
- [QuantConnect Documentation](https://www.quantconnect.com/docs/).
