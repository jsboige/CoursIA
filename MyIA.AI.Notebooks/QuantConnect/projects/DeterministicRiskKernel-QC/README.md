# Noyau de risque dans LEAN — que reste-t-il quand on change les titres ?

[↑ Projets QuantConnect](../README.md) · [QC-Py-26d · Expérience de départ](../../Python/QC-Py-26d-Noyau-Risque-Deterministe-Python.ipynb) · [Module partagé par deux autres stratégies](../RiskKernel/README.md)

Sur une première simulation, la pire baisse du portefeuille passe de 29,4 % à 15,7 %. On pourrait créditer les ordres de protection. Mais le portefeuille protégé engage aussi moins de capital, et la sélection des titres lui a peut-être été favorable. **Comment distinguer ces trois effets ?**

Ce projet est l’étape 2 de l’issue #24698. L’étape 1 est le carnet `QuantConnect/Python/QC-Py-26d-Noyau-Risque-Deterministe-Python.ipynb` (PR #24728), qui mesure ce noyau avec un moteur vectorisé sur des données yfinance. Le carnet et l’algorithme partagent les règles, mais ni les données ni le moteur d’exécution : ici, ce sont les données QuantConnect et le modèle d’exécution de LEAN. Ce projet sert donc de vérification indépendante du carnet, sur son chemin momentum puis sur son ablation à 50 graines d’entrées aléatoires, qui porte le verdict.

On commence par confier les mêmes dix fonds à plusieurs variantes. L’une réduit simplement son exposition. Une autre limite aussi la concentration, place des ordres de vente et interrompt les opérations après une journée de forte perte. Puis on remplace la sélection par tendance par un tirage au hasard. Pour chaque tirage, toutes les variantes reçoivent les mêmes fonds. On compare alors ce que chaque règle fait des positions qu’on lui donne.

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture). Pour voir comment se construit un portefeuille, [suivez dix lignes](#objectif--suivre-dix-lignes). Pour interpréter le résultat, [comparez les cinquante séquences de tirages](#résultats--changer-les-entrées-en-gardant-les-paires). Pour expliquer pourquoi le même calcul diffère entre deux moteurs, [suivez un stop à l’ouverture](#le-stop-à-louverture). Les tableaux détaillés sont repliés sous chaque expérience.

## Objectif — suivre dix lignes

Au début de chaque semaine de bourse, [`main.py`](main.py) classe 23 fonds cotés selon leur rendement sur 126 séances en écartant les cinq dernières. Le calcul utilise les clôtures disponibles avant l’ouverture. Il retient les dix mieux classés parmi quatre groupes, les actions américaines, les autres actions, les obligations et un groupe qui réunit matières premières et immobilier.

Imaginez que six fonds appartiennent au premier groupe et quatre au troisième. À 9 % par ligne, le premier groupe pèserait 54 %. Le noyau ramène ce groupe à 40 % et laisse le second à 36 %. Il ne redistribue pas la différence. Les cibles totalisent donc **76 %**. Le témoin à 90 % sert à mesurer l’effet d’une simple réduction d’exposition. Pour cette sélection, les deux portefeuilles n’auront pas exactement le même montant investi.

| Mode | Règle de départ | Ce qu’on y apprend |
|---|---|---|
| `nokernel` | 10 % par fonds | Suivre la sélection seule. |
| `exposure90` | 9 % par fonds | Mesurer l’effet des liquidités conservées. |
| `kernel_nocb` | 9 % par fonds, plafond de 40 % par groupe et stops | Examiner les protections individuelles et la concentration. |
| `kernel`, par défaut | Mêmes règles et coupe-circuit à −3 % sur une séance | Isoler l’interruption de tout le portefeuille en comparant avec `kernel_nocb`. |
| `kernel_sized` | Budget de risque par ligne, puis plafonds de groupe et d’exposition | Étudier des tailles qui dépendent de la volatilité du titre. |
| `spy` | Un seul achat de SPY | Situer les variations par rapport au marché conservé sur la période. |

Les modes `nokernel`, `exposure90`, `kernel_nocb` et `kernel` reprennent quatre des six variantes de la table `VARIANTES` du carnet, sous leur nom de code. Les modes `kernel_sized` et `spy` sont propres à ce projet. Au-delà du poids par ligne, le tableau ci-dessus résume les protections : `nokernel` et `exposure90` n’ont ni stop, ni plafond de groupe, ni coupe-circuit ; `kernel_nocb` a stops et plafond de groupe mais pas de coupe-circuit. Le mode `kernel_sized` ajoute le dimensionnement par risque au noyau complet ; le mode `spy` achète SPY une fois et le conserve, sans protection. Dans `kernel_sized`, chaque ligne est dimensionnée pour risquer 0,5 % du capital si son stop se déclenche : la quantité vaut 0,5 % du capital divisé par la distance au stop (2 ATR), puis l’exposition totale est plafonnée à 90 % (point 2 de #25532). Les autres modes gardent un poids fixe par ligne.

Le capital initial est de 100 000 dollars. Chaque achat ou vente coûte cinq points de base du montant échangé, appliqués par un `ProportionalFeeModel`. La quantité est entière et l’ordre `MarketOnOpen` s’exécute à l’ouverture. La cible calculée sur la clôture précédente peut donc différer du poids effectivement détenu.

## Résultats — changer les entrées en gardant les paires

Le [carnet QC-Py-26d](../../Python/QC-Py-26d-Noyau-Risque-Deterministe-Python.ipynb) fournit le protocole. Dans LEAN, le projet `39078196` rapporte 150 simulations au 8 novembre 2026, nommées `24698-<variante>-s<graine>` et exécutées dans l’espace sponsorisé ESGF_School. Pour chacune des graines 0 à 49, les trois variantes (`kernel`, `nokernel`, `exposure90`) effectuent 605 tirages de dix fonds sans remise du 2 janvier 2015 au 31 juillet 2026. Les liquidités rapportent zéro et les stops sont conservés au redimensionnement (`keep`), le traitement le plus proche du carnet.

Les mesures se calculent sur la trace `shadow` de chaque simulation. Elle enregistre la valeur du portefeuille à l’ouverture de chaque séance de SPY, au dernier prix connu, c’est-à-dire la clôture précédente. La valeur est répartie sur cinq séries `e0` à `e4`, auxquelles s’ajoutent les séries `fees` et `turnover` (contrat #18923 et #27482).

Voici les médianes de ces cinquante parcours par variante. Le CAGR est la croissance annualisée composée. Le *drawdown* mesure la perte depuis le sommet atteint jusque-là. Plus le minimum est proche de zéro, moins la pire baisse a été profonde.

| Variante | CAGR | Sharpe (taux nul) | Drawdown max |
|---|---|---|---|
| Sans noyau | +6,01 % | 0,528 | −27,7 % |
| Exposition 90 % seule | +5,49 % | 0,530 | −25,1 % |
| Noyau complet | +5,51 % | 0,632 | −16,6 % |

Pour chaque graine, soustrayez la pire baisse signée du témoin à celle du noyau. Passer de −28 % à −17 % donne un gain de 11 points. **Il faut calculer cet écart avant de résumer les cinquante parcours.** La différence des médianes de la table ne donne en général ni la moyenne ni la médiane des écarts appariés.

La pire baisse s’atténue pour les cinquante graines. Le gain moyen atteint **11,06 points** face au portefeuille sans noyau et **8,47 points** face au témoin à 90 %. Le coût en croissance reste incertain. Face au premier témoin, l’écart médian de CAGR est de −0,23 point et les quantiles à 5 % et 95 % vont de −1,32 à +0,38 point. Face au second, la médiane est de +0,34 point, avec des quantiles de −0,70 à +0,88 point.

L’expérience isole l’effet des règles sur les mêmes séquences de titres, avec le paramètre `entries=random` et la graine `seed`. Le tirage hebdomadaire appelle `np.random.default_rng(seed).choice(23, 10, replace=False)`. Chaque graine parcourt la même histoire de marché. Cinquante tirages ne fournissent donc pas cinquante histoires économiques indépendantes. La rotation hebdomadaire coûte aussi cher. Les frais cumulés médians représentent environ 39 % du capital initial pour le témoin à 90 % et 44 % pour les deux autres variantes sur toute la fenêtre.

## Approfondissements — Licence et Master

### Quand peut-on prononcer un verdict ?

Le [script d’analyse](ablation_lean.py) reprend les trois conditions de la cellule « Verdict » du carnet, sans rien y changer. Le carnet publie cette règle avant le premier calcul : le protocole a été posé sur l’issue #24698. Pour chaque paire de variantes, on vérifie successivement les points suivants.

1. Le gain moyen sur la pire baisse atteint au moins deux écarts-types entre graines et le gain est positif sur au moins 45 graines.
2. Le test de Diebold-Mariano sur les profondeurs quotidiennes de baisse, avec perte quadratique et retard de 21 séances, donne une valeur p médiane inférieure à 0,05 et un écart médian de perte négatif.
3. La différence médiane de Sharpe à taux nul reste supérieure ou égale à −0,05.

Avec les cinquante paires, les trois conditions réunies donnent `BEATS`. À défaut, un gain médian sur la pire baisse nul ou négatif, ou une dégradation du Sharpe sur au moins 48 graines, donne `NO BEATS`. Les autres cas restent `INCONCLUSIVE`. Avec moins de cinquante paires, le calcul reste partiel.

<details>
<summary>Vérifier les critères et les contrôles d’exécution des 150 simulations</summary>

| Témoin face au noyau | Gain moyen de baisse maximale, écart-type et rapport | Gains positifs | Valeur p médiane et écart médian de perte | Écart médian de Sharpe et quantiles 5 % à 95 % | Reculs du Sharpe | Valeur p au retard 252 | Verdict |
|---|---|---|---|---|---|---|---|
| Sans noyau | 11,06 points, 2,52 et 4,4 | 50/50 | 1,0e−9 et −2,4e−3 | +0,123 [+0,045 à +0,192] | 0 | 0,004 | **BEATS** |
| Exposition à 90 % | 8,47 points, 2,42 et 3,5 | 50/50 | 1,7e−7 et −1,5e−3 | +0,122 [+0,044 à +0,190] | 0 | 0,010 | **BEATS** |

Le retard de 252 séances teste la sensibilité du résultat. Le verdict s’appuie sur celui de 21 séances. Les statistiques suivantes résument les exécutions, avec leur médiane et les extrêmes disponibles.

| Variante | Stops | Stops exécutés au minimum de l’ouverture et du seuil | Coupures | Ordres invalides | Exposition max | Poids de groupe max |
|---|---|---|---|---|---|---|
| Sans noyau | — | — | — | 0 sur les 50 | 1,0147 (jusqu’à 1,0381) | 0,8006 (jusqu’à 0,9021), sans plafond |
| Exposition 90 % seule | — | — | — | 0 sur les 50 | 0,9123 (jusqu’à 0,9228) | 0,7211 (jusqu’à 0,8105), sans plafond |
| Noyau complet | 1040 (1005 à 1092) | égal au nombre de stops sur les 50 | 3 (1 à 6) | 0 sur les 50 | 0,9115 (jusqu’à 0,9492) | 0,4183 (0,4096 à 0,4482) |

Les trois premiers tirages journalisés de chacune des cinquante simulations sans noyau concordent, sur les cinquante graines, avec la règle du carnet `np.random.default_rng(graine).choice(23, 10, replace=False)`. La médiane des stops conservés lors d’un redimensionnement atteint 1 879,5 (de 1 781 à 1 963), sans refus de mise à jour. Les prix peuvent dériver entre deux rééquilibrages. Le poids d’un groupe a atteint 44,82 % et l’exposition 94,92 % malgré les plafonds appliqués aux cibles.

Sans noyau, le solde minimal de liquidités est négatif sur les cinquante parcours, à −1,6 % du capital initial en médiane et jusqu’à −4,0 %. Le décalage entre le prix du calcul et celui de l’ouverture, auquel s’ajoutent les frais, est une explication possible à vérifier.

Les 150 traces historiques possèdent chacune 2 911 dates distinctes, du 2 janvier 2015 au 31 juillet 2026. Les plus fortes variations quotidiennes se répartissent entre le 17 mars 2020 (71 traces, soit la clôture du 16 mars, jusqu’à −10,6 %), le 25 mars 2020 (59), le 13 mars 2020 (12), le 10 avril 2025 (4), le 10 mars 2020 (3) et le 19 mars 2020 (1). Une valeur relevée le 17 à l’ouverture reflète encore la clôture du 16.

</details>

### Le stop à l’ouverture

Le stop d’une ligne achetée est fixé à deux amplitudes vraies moyennes sur quatorze séances, ou ATR(14), sous son prix d’entrée. C’est un ordre `StopMarket` natif. Si l’ouverture du jour de déclenchement se trouve sous le seuil, LEAN exécute la vente au cours d’ouverture. Un stop à 96 sur un titre qui ouvre à 93 peut donc vendre à 93. La ligne reste à plat jusqu’à la prochaine sélection hebdomadaire.

La difficulté apparaît quand il faut conserver le titre mais changer la quantité. Avec `stop_handling=recreate`, le programme annule le stop avant l’ordre et le repose à l’exécution au niveau conservé. En données quotidiennes, la protection manque le jour de l’ordre. Avec `keep`, le programme essaie de redimensionner le stop existant à la quantité cible avant l’ouverture, par `UpdateOrderFields`. Si la mise à jour échoue, il revient à l’annulation suivie de la recréation. Dans les deux modes, le programme crée le stop d’une position nouvelle à l’exécution de l’achat. Avec des barres quotidiennes, ce stop ne peut plus se déclencher sur la barre qui vient de servir à l’entrée.

| `stop_handling` | Ce qui se passe |
|---|---|
| `recreate` (défaut) | Le stop est annulé avant l’ordre `MarketOnOpen` et reposé à son exécution, au même niveau. La ligne n’a pas de stop le jour de l’ordre. |
| `keep` | Le stop reste en place ; sa quantité passe à la quantité cible dès la décision, avant l’ouverture (`UpdateOrderFields`). Seule l’ouverture d’une ligne reste sans stop ce jour-là. |

En mode `keep`, le stop couvre donc la quantité cible avant l’exécution de l’ordre `MarketOnOpen`. S’il se déclenche à l’ouverture, la ligne entière est vendue, quel que soit l’ordre d’exécution des deux ordres : la position finale est nulle, comme dans le carnet.

Le coupe-circuit intervient après une perte d’au moins 3 % **sur une séance**. Une perte de 3 % depuis un sommet plus ancien ne suffit pas. Le moteur du carnet liquide à la clôture et revient à l’ouverture suivante. LEAN constate la perte à la clôture, demande la liquidation pour la prochaine ouverture et revient à celle d’après.

Ces différences expliquent le choix d’ordres `StopMarket` natifs et de quatre groupes explicites dans l’algorithme. Avec des barres quotidiennes, une décision prise seulement à la clôture ne reproduit pas l’exécution du stop à l’ouverture : un `RiskManagementModel` n’agit que sur la tranche de données de la clôture. Les modèles standards de baisse depuis le sommet et de concentration par industrie répondent eux aussi à d’autres questions. `MaximumDrawdownPercentPortfolio` mesure le recul depuis le plus haut du portefeuille, pas une séance à −3 %. `MaximumSectorExposureRiskManagementModel` groupe les titres par le code d’industrie de leurs données fondamentales (`company_reference.industry_template_code`, source LEAN lue le 5 novembre 2026) et lève une exception si aucun titre de l’univers n’en porte. Les quatre groupes du papier sont une partition d’ETF par classe d’actifs, que ce code ne représente pas. Le cadre de modèles de risque reste un outil parmi d’autres : le noyau tient en une seule classe d’algorithme.

### Écarts déclarés au carnet

Les données journalières de LEAN imposent des écarts que le carnet n’a pas. La section précédente explique ceux du stop et du coupe-circuit ; les mesures de la section suivante en montrent les effets.

| Point | Carnet QC-Py-26d | Ce projet |
|---|---|---|
| Liquidités | rendement de BIL | 0 % |
| Stop | actif tous les jours où la position est détenue, y compris le jour d’un ordre | mode `recreate` (défaut) : annulé avant chaque ordre sur la ligne et reposé à son exécution, au même niveau, donc pas de stop le jour où la ligne est ouverte, ni le jour où un rééquilibrage la redimensionne. Mode `keep` : gardé et redimensionné, seul le jour d’ouverture d’une ligne reste sans stop |
| Coupe-circuit | liquidation à la clôture de la séance à −3 %, retour à l’ouverture suivante | séance connue à la clôture, liquidation `MarketOnOpen` le lendemain, retour le surlendemain |
| Compte | sans emprunt par construction | compte sur marge par défaut. La variante sans noyau emprunte un peu : liquidités minimales négatives, exposition maximale 1,05. Cause probable, non mesurée : les ordres sont dimensionnés sur la clôture de la veille et exécutés à l’ouverture, frais en plus, sans réserve sous les 10 % par position |
| Plafond de groupe | mesuré après rebalancement | tenu au rebalancement. Le poids de groupe mesuré chaque jour monte jusqu’à 0,4198 par dérive des prix entre deux rebalancements |
| Exécution | moteur vectorisé, prix yfinance ajustés | modèle d’exécution de LEAN, données QuantConnect |
| Trace | valeur en fin de séance | valeur à l’ouverture, au dernier prix connu, c’est-à-dire la clôture précédente |

### Mesures — rapprocher le carnet et LEAN

L’écart entre moteurs se lit d’abord sur un parcours simple, celui qui retient les dix meilleures tendances. Sans noyau, le Sharpe à taux nul vaut 0,59 dans LEAN. Le passage de 100 % à 90 % de cibles conserve ce Sharpe et ramène la baisse maximale de 29,4 % à 26,7 %. Avec les protections complètes, la baisse maximale atteint 15,7 % en mode `recreate` et 14,6 % en mode `keep`. Sur ce parcours, retirer le coupe-circuit améliore à la fois la croissance et la pire baisse dans chacun des deux modes. Cette observation est propre à une sélection de titres : **aucun verdict ne se tire de ce seul parcours**. Le verdict du carnet repose sur l’ablation à 50 graines rejouée plus haut ; ici, un moteur d’exécution indépendant, sur d’autres données, reproduit seulement les lectures du carnet.

<details>
<summary>Retrouver les simulations de tendance, leurs frais et leurs contrôles</summary>

Le projet `38955440` couvre les séances du 2 janvier 2015 au 31 juillet 2026, dans l’espace sponsorisé ESGF_School. La borne finale correspond aux données accessibles lors des essais des 5 et 7 novembre 2026 : cet espace coupe les données à J−90 sans erreur, d’où la date de fin. Le carnet a été relancé sur la même fenêtre pour la comparaison. La colonne « Sharpe QC » utilise le taux sans risque de la plateforme. L’autre Sharpe rapporte la moyenne des rendements journaliers à leur écart-type et annualise ce quotient par la racine de 252, soit `moyenne / écart-type × √252`, à taux nul. Il est recalculé depuis la trace `shadow` de chaque simulation, soit 2 911 dates sur cette fenêtre.

| Variante | Backtest | CAGR | Sharpe (taux nul) | Sharpe QC | Drawdown max | Stops | Coupures |
|---|---|---|---|---|---|---|---|
| Sans noyau | `5272a10ad58c578d457ad657a04f1385` | +7,08 % | 0,59 | 0,28 | −29,4 % | 0 | 0 |
| Exposition 90 % seule | `80e96d5e1366fd1f670ec6e933875445` | +6,45 % | 0,59 | 0,25 | −26,7 % | 0 | 0 |
| Noyau sans coupe-circuit | `eb99dd2511fe8d52d70df9b8f45fc794` | +7,71 % | 0,83 | 0,40 | −13,0 % | 444 | 0 |
| Noyau complet | `0ce2bb3f21753fd513e75daf07ad12f1` | +7,35 % | 0,79 | 0,37 | −15,7 % | 453 | 6 |
| Noyau sans coupe-circuit, stop gardé (`keep`) | `6deedbc668a0cb67adca15641fc26c20` | +7,27 % | 0,80 | 0,37 | −13,3 % | 457 | 0 |
| Noyau complet, stop gardé (`keep`) | `302de9f008649c6776fe83bbb4902cfd` | +6,99 % | 0,77 | 0,34 | −14,6 % | 470 | 4 |
| SPY (référence) | `7249213e4250c71919e3a090511c01e5` | +13,57 % | 0,81 | 0,55 | −33,8 % | — | — |

Pour le moteur du carnet rejoué sur ces mêmes dates, les colonnes donnent d’abord la mesure avec liquidités à taux nul, puis entre parenthèses la mesure avec liquidités rémunérées au rendement de BIL.

| Variante | CAGR | Sharpe | Drawdown max |
|---|---|---|---|
| Sans noyau | +7,15 % | 0,60 | −29,3 % |
| Exposition 90 % seule | +6,50 % (+6,71 %) | 0,60 (0,62) | −26,7 % |
| Noyau sans coupe-circuit | +7,13 % (+7,60 %) | 0,78 (0,83) | −13,4 % (−13,3 %) |
| Noyau complet | +6,83 % (+7,31 %) | 0,75 (0,80) | −14,2 % (−14,1 %) |
| SPY | +13,69 % | 0,82 | −33,7 % |

Le compteur compare chaque prix de vente au minimum du cours d’ouverture et du seuil. Il tolère un écart absolu strictement inférieur à 0,005 dollar. Ce contrôle vérifie la règle d’exécution du papier : chaque stop s’exécute au plus bas de l’ouverture et du niveau du stop. C’est le modèle d’exécution natif de LEAN qui l’applique, sans code ajouté.

| Variante | Stops exécutés au minimum de l’ouverture et du seuil | Ordres invalides | Exposition max | Poids de groupe max |
|---|---|---|---|---|
| Sans noyau | — | 0 | 1,0517 | 0,9003 |
| Exposition 90 % seule | — | 0 | 0,9321 | — |
| Noyau sans coupe-circuit | 444 sur 444 | 0 | 0,9047 | 0,4198 |
| Noyau complet | 453 sur 453 | 0 | 0,9137 | 0,4198 |
| Noyau sans coupe-circuit, stop gardé (`keep`) | 457 sur 457 | 0 | 0,9043 | 0,4198 |
| Noyau complet, stop gardé (`keep`) | 470 sur 470 | 0 | 0,9151 | 0,4198 |

Sur cette séquence, `keep` conserve 4 365 stops sans coupe-circuit et 4 307 avec le noyau complet. Aucune mise à jour n’est refusée : le repli qui annule et repose le stop n’a donc jamais servi. Les variations les plus fortes sont de −8,0 % et −7,2 % au 10 mars 2020 pour les deux témoins, de +4,5 % au 10 avril 2025 pour les variantes protégées et de −11,0 % au 17 mars 2020 pour SPY, soit la clôture du 16 mars. Toutes tombent sur une séance connue, sans date en double. Les traces historiques ont 2 911 dates.

Ces simulations précèdent une garde ajoutée à la trace (règle 2 du suivi en ombre, #28997). Le code actuel omet un point si le contrôle ne dispose pas de barre SPY ou si une barre de SPY ou d’une ligne détenue a été recopiée de la séance précédente. `Shadow skips FF` dénombre ces omissions. La reprise du 28 novembre (`1cbb85174dedc3556dd162f74674546f`) conserve 2 910 dates. La barre du 27 janvier 2023 entraîne l’omission du 30 janvier. La garde ne touche qu’au tracé, pas aux ordres : le relevé du noyau complet indique encore 453 stops, six coupures, un Sharpe à taux nul de 0,79 et une pire baisse de 15,7 %. La croissance annualisée passe de 7,35 % à 7,34 %.

</details>

<details>
<summary>Expliquer l’écart de croissance en déplaçant le moment du stop</summary>

Le [moteur de comparaison](mesure_ecart_carnet.py) modifie séparément le calendrier des stops et celui du coupe-circuit sur les cours ajustés disponibles au 6 novembre 2026. Les liquidités sont à taux nul. Les lignes en italique donnent les essais LEAN à rapprocher de chaque réglage.

| Variante | Réglage du moteur du carnet | CAGR | Sharpe | Drawdown max | Stops | Coupures |
|---|---|---|---|---|---|---|
| Noyau sans coupe-circuit | carnet | +7,13 % | 0,78 | −13,4 % | 466 | — |
| | pas de stop le jour où la ligne est ouverte | +7,27 % | 0,79 | −13,6 % | 462 | — |
| | *backtest LEAN, mode `keep`* | *+7,27 %* | *0,80* | *−13,3 %* | *457* | — |
| | pas de stop le jour d’un ordre sur la ligne | +7,77 % | 0,83 | −12,8 % | 448 | — |
| | *backtest LEAN, mode `recreate`* | *+7,71 %* | *0,83* | *−13,0 %* | *444* | — |
| Noyau complet | carnet | +6,83 % | 0,75 | −14,2 % | 481 | 4 |
| | coupe-circuit le lendemain | +6,78 % | 0,75 | −13,8 % | 482 | 4 |
| | pas de stop le jour où la ligne est ouverte + coupe-circuit le lendemain | +6,94 % | 0,76 | −15,0 % | 475 | 4 |
| | *backtest LEAN, mode `keep`* | *+6,99 %* | *0,77* | *−14,6 %* | *470* | *4* |
| | pas de stop le jour d’un ordre sur la ligne | +7,03 % | 0,76 | −17,2 % | 462 | 5 |
| | pas de stop le jour d’un ordre + coupe-circuit le lendemain | +7,26 % | 0,78 | −16,5 % | 457 | 6 |
| | *backtest LEAN, mode `recreate`* | *+7,35 %* | *0,79* | *−15,7 %* | *453* | *6* |

En mode `recreate`, la croissance de LEAN dépasse celle du carnet à liquidités nulles de 0,5 à 0,6 point pour les deux variantes à stops. Sans coupe-circuit, retirer le stop à l’ouverture d’une nouvelle ligne fait passer la croissance annualisée de 7,13 % à 7,27 %. Le retirer aussi lors des changements de quantité la porte à 7,77 %. Le tableau conduit donc à attribuer une grande partie de l’écart à l’absence de stop le jour de chaque ordre, plutôt qu’aux seules différences de cours. Les lignes redimensionnées pèsent le plus. Sur ce parcours, l’écart de 0,64 point se réduit à 0,14 point si l’on conserve les stops lors du redimensionnement. Le mode `keep` vérifie cette cause : la ligne « pas de stop le jour où la ligne est ouverte » a été calculée avant les simulations `keep` et en prédisait le résultat. Le mode `keep` retrouve 7,27 %. Avec coupe-circuit, il donne 6,99 % pour 6,94 % prévus, à quatre coupures dans les deux cas.

Décaler seulement le coupe-circuit enlève 0,05 point de croissance au noyau complet. En combinant ce décalage et l’absence de stop le jour de chaque ordre, on retrouve six coupures, les 9 et 12 mars 2020, le 3 avril 2025, les 30 janvier, 3 mars et 5 juin 2026. Les deux modifications interagissent. Passer de quatre à six coupures n’est donc pas une troisième cause : avec le stop gardé, LEAN revient à quatre coupures, comme le carnet. Pour le noyau complet, le gain de croissance du mode `recreate` se paie par une pire baisse plus profonde : −15,7 % dans LEAN et −16,5 % dans le moteur du carnet avec les deux réglages, contre −14,2 % dans le carnet.

Une fois les calendriers rapprochés, il reste moins de 0,1 point de croissance d’écart dans les quatre comparaisons, LEAN moins moteur du carnet : +0,00 et +0,05 point en mode `keep`, −0,06 et +0,09 point en mode `recreate`. Dans les quatre cas, LEAN compte 4 ou 5 stops de moins que le réglage correspondant du moteur du carnet. Les sources de prix et l’arrondi des quantités en sont des causes possibles, non mesurées.

En mode `keep`, le reste de l’écart au carnet, de +0,14 à +0,16 point de croissance, vient du jour d’ouverture d’une ligne, qui reste sans stop : en données journalières, le stop n’est posé qu’à l’exécution de l’ordre `MarketOnOpen`, à un niveau qui dépend du prix d’entrée.

</details>

<details>
<summary>Comparer les tirages appariés avec la sortie enregistrée de QC-Py-26d</summary>

Le [carnet publié](../../Python/QC-Py-26d-Noyau-Risque-Deterministe-Python.ipynb) va jusqu’au 30 octobre 2026. Il compte 2 975 séances et 618 rééquilibrages, avec des liquidités rémunérées au rendement de BIL. La ligne « moteur du carnet, même fenêtre » utilise au contraire la fin juillet et des liquidités à taux nul pour se rapprocher de LEAN.

| Paire | Source | Écart de drawdown moyen (écart-type) | p médian | Écart de Sharpe médian | Écart de CAGR médian [5 % à 95 %] | Verdict |
|---|---|---|---|---|---|---|
| Noyau complet contre sans noyau | LEAN | +11,06 pt (2,52) | 1,0e−9 | +0,123 | −0,23 pt [−1,32 à +0,38] | BEATS |
| | moteur du carnet, même fenêtre | +11,04 pt (2,84) | 1,8e−7 | +0,096 | −0,34 pt [−1,47 à +0,33] | BEATS |
| | carnet publié | +11,17 pt (2,82) | 1e−8 | +0,138 | +0,06 pt [−0,99 à +0,69] | BEATS |
| Noyau complet contre exposition 90 % seule | LEAN | +8,47 pt (2,42) | 1,7e−7 | +0,122 | +0,34 pt [−0,70 à +0,88] | BEATS |
| | moteur du carnet, même fenêtre | +8,54 pt (2,75) | 6,6e−5 | +0,097 | +0,13 pt [−0,82 à +0,74] | BEATS |
| | carnet publié | +8,61 pt (2,72) | 4,1e−5 | +0,122 | +0,33 pt [−0,58 à +0,93] | BEATS |

Face au portefeuille sans noyau, le coût en croissance change de signe d’une source à l’autre : −0,23 point dans LEAN, −0,34 dans le moteur du carnet sur la même fenêtre, +0,06 dans le carnet publié. Les trois plages entre les quantiles à 5 % et 95 % contiennent zéro : le noyau réduit la pire baisse pour un coût en croissance qu’aucune des trois mesures ne distingue de zéro. Le gain sur la profondeur des baisses se retrouve dans les trois mesures avec beaucoup moins de variation.

Pour chaque variante, le tableau suivant donne les écarts LEAN moins moteur du carnet, graine par graine. Les crochets contiennent les quantiles à 5 % et 95 %. Le coefficient `r` mesure la corrélation entre moteurs sur les cinquante graines.

| Variante LEAN | Réglage du moteur du carnet | CAGR (pt) | Drawdown max (pt) | Sharpe |
|---|---|---|---|---|
| Sans noyau | carnet | +0,02 [−0,14 à +0,16], r = 1,00 | +0,17 [−0,74 à +0,81], r = 0,98 | +0,003 [−0,012 à +0,015], r = 1,00 |
| Exposition 90 % seule | carnet | +0,03 [−0,12 à +0,15], r = 1,00 | +0,24 [−0,55 à +0,83], r = 0,98 | +0,004 [−0,011 à +0,016], r = 1,00 |
| Noyau complet | carnet | +0,19 [−0,21 à +0,50], r = 0,96 | +0,26 [−1,45 à +1,01], r = 0,96 | +0,019 [−0,017 à +0,053], r = 0,96 |
| Noyau complet | pas de stop le jour où la ligne est ouverte + coupe-circuit le lendemain | +0,14 [−0,03 à +0,29], r = 0,99 | +0,27 [−0,03 à +0,90], r = 0,99 | +0,018 [−0,001 à +0,033], r = 0,99 |

Sans stops, les deux moteurs concordent graine par graine : corrélation de 1,00 sur la croissance, écart médian de 0,02 à 0,03 point. Sur ces deux variantes, les données QuantConnect et yfinance ne pèsent presque rien. L’écart se concentre sur le noyau, là où l’exécution diffère. Pour le noyau complet, le réglage qui reproduit le mode `keep` (pas de stop le jour où la ligne est ouverte, coupe-circuit le lendemain) resserre l’écart graine par graine : la corrélation des croissances passe de 0,96 à 0,99 et l’intervalle de la pire baisse est réduit de moitié. Il subsiste 0,14 point de croissance et 0,018 de Sharpe d’écart médian.

Le gain de Sharpe est plus net dans LEAN, +0,123 contre +0,096 dans le moteur du carnet sur la même fenêtre. Il tient à ce même écart sur le noyau, +0,019 de Sharpe graine par graine contre +0,003 sans noyau. Aucune graine ne voit le Sharpe reculer dans LEAN, une seule dans le moteur du carnet.

Pour contrôler l’effet du choix de période, regardez aussi les cinq sous-périodes de la sortie enregistrée du carnet. Sur la troisième, du 25 septembre 2019 au 2 février 2022, la baisse maximale médiane passe de 27,9 % sans noyau à 13,0 % avec le noyau. Sur la première, l’écart est plus faible, de 15,9 % à 13,3 %.

</details>

### Dimensionner une ligne d’après son risque

Dans `kernel_sized`, 0,5 % d’un capital de 100 000 dollars donne un budget de 500 dollars par ligne. Si l’ATR vaut 2 dollars, le stop se situe à 4 dollars de l’entrée. Le calcul donne 125 parts, soit 12,5 % du portefeuille au prix de 100 dollars. Les plafonds de groupe puis d’exposition totale peuvent réduire cette quantité. Une ouverture au-delà du stop peut faire perdre davantage que les 500 dollars prévus.

<details>
<summary>Comparer le poids fixe au budget de risque sur deux périodes</summary>

Ces six essais du 9 novembre 2026 utilisent `recreate` et le Sharpe de la plateforme, dans le projet `38955440`, avec les mêmes frais de cinq points de base et le même capital de départ. Les bornes vont du 1er janvier 2018 au 1er janvier 2025 et du 1er janvier 2007 au 1er janvier 2026.

| Variante | Fenêtre | CAGR | Sharpe (QC) | Drawdown max | Ordres | Séances à plat |
|---|---|---|---|---|---|---|
| `kernel` | 2018-2025 | +6,16 % | 0,24 | −15,7 % | 6 821 | 3 / 1761 |
| `kernel` | 2007-2026 | +6,54 % | 0,34 | −28,8 % | 19 411 | 6 / 4780 |
| `kernel_sized` | 2018-2025 | +5,48 % | 0,18 | −15,2 % | 7 547 | 3 / 1761 |
| `kernel_sized` | 2007-2026 | +6,85 % | 0,37 | −23,2 % | 20 620 | 6 / 4780 |
| `spy` (témoin) | 2018-2025 | +13,66 % | 0,50 | −33,8 % | 1 | 0 / 1761 |
| `spy` (témoin) | 2007-2026 | +10,65 % | 0,41 | −55,4 % | 1 | 0 / 4780 |

Sur la fenêtre longue, le dimensionnement réduit la pire baisse de 28,8 % à 23,2 %. Sur la période plus courte, la croissance recule de 6,16 % à 5,48 % et l’écart de baisse reste faible. SPY conserve la plus forte croissance et subit la baisse la plus marquée dans les deux cas : c’est la référence **sans** gestion du risque. La fenêtre longue inclut les années 2008 et 2009. Le dimensionnement par ATR réduit les positions quand la volatilité est élevée, ce qui protège alors la pire baisse.

Le noyau reste investi à environ 90 % en permanence. Les 3 et 6 séances à plat tombent toutes avant le premier rééquilibrage hebdomadaire. La part des séances à plat est donc quasi nulle ici. Celle que mesure le projet Cloud-VolTargeting de #25499 vient de son enveloppe de stratégie, pas du noyau.

Pour calculer la part des séances sans position, prenez pour dénominateur le nombre de dates négociables du calendrier boursier. Un comptage brut des séances vues par `on_data` peut gonfler sans qu’on s’en aperçoive, avec la période d’amorçage ou des dates aux bornes. Deux statistiques d’exécution ont été ajoutées pour lever la réserve du README de #25499 : `Dates vues par on_data` et `Seances a plat`. Sur les deux fenêtres du protocole #25499, le nombre de dates vues par `on_data` est strictement égal au nombre de dates négociables que QC rapporte pour la même simulation (`tradeableDates`) : 1 761 = 1 761 et 4 780 = 4 780. Il n’y a donc aucun écart entre la cadence de `on_data` et le calendrier boursier. Le compteur de séances à plat du noyau mesure l’absence de titres dans les 23 fonds. Le mode `spy` quitte `on_data` avant ce comptage. Son zéro n’a donc pas la même portée. La fenêtre longue de #25499 compte 4 946 dates négociables, contre 4 780 ici. Les deux chiffres ne se comparent donc pas à l’unité près, et ce dénominateur se lit sur les mesures propres à ce noyau (suivi #25532).

</details>

## Exécution et sources

Les paramètres **`start` et `end` sont obligatoires** au format `AAAA-MM-JJ`, lus sans défaut (contrat #27482). Depuis la racine du dépôt, après [configuration de LEAN](../../GETTING-STARTED.md), cet exemple prépare le premier tirage du noyau complet.

```bash
lean backtest "MyIA.AI.Notebooks/QuantConnect/projects/DeterministicRiskKernel-QC" --parameter start 2015-01-02 --parameter end 2026-07-31 --parameter mode kernel --parameter entries random --parameter seed 0 --parameter stop_handling keep
```

Pour une comparaison appariée, répétez avec `nokernel` puis `exposure90` en gardant la graine. La sélection appelle `np.random.default_rng(seed)` à l’initialisation, puis `choice(23, 10, replace=False)` chaque semaine dans l’ordre de `GROUPS`. Par défaut, le programme choisit `mode=kernel`, `entries=momentum` et `stop_handling=recreate`. Les paramètres `entries` et `seed` choisissent la règle d’entrée.

| `entries` | Lignes retenues chaque semaine |
|---|---|
| `momentum` (défaut) | Les 10 fonds au plus fort momentum, règle décrite plus haut. |
| `random` | 10 fonds tirés uniformément sans remise, avec le tirage du carnet : `np.random.default_rng(seed).choice(23, 10, replace=False)`, un appel par semaine, indices dans l’ordre de `GROUPS`. |

Le tirage ne dépend d’aucun état du portefeuille : à graine égale, toutes les variantes reçoivent les mêmes lignes, comme dans le carnet. Le programme journalise ses trois premiers tirages : ils servent au contrôle des tirages décrit plus haut.

### Fichiers nécessaires pour relire les simulations

Les traces des 150 simulations restent hors du dépôt. Si vous les avez exportées, rangez chaque graphique dans `traces/<variante>_s<graine>/chart.json`. La commande `ablation_lean.py --traces <dossier>` les relit sous la forme `<dossier>/<variante>_s<graine>/chart.json`. Vérifiez les dates communes en plus des longueurs. Le nouveau contrôle des barres recopiées peut enlever une date d’une série. Depuis le dossier du projet, avec NumPy, pandas, SciPy et `yfinance` installés, lancez la lecture des fichiers locaux : `python ablation_lean.py --traces <dossier> [--carnet] [--out resultats.json]`, par exemple :

```bash
python ablation_lean.py --traces traces --out resultats.json
```

[`ablation_lean.py`](ablation_lean.py) utilise [la lecture des séries quotidiennes](../../ML-Training-Pipeline/scripts/shadow_replay.py) et [le test de comparaison des pertes](../../ML-Training-Pipeline/scripts/dm_test.py). Il importe [`mesure_ecart_carnet.py`](mesure_ecart_carnet.py) dès le démarrage, copie déclarée du moteur du carnet QC-Py-26d : elle porte deux réglages qui rejouent les écarts d’exécution de LEAN, et le tirage d’entrées aléatoires du carnet. La commande `ablation_lean.py --carnet` rejoue ce moteur vectorisé sur la même fenêtre et avec les mêmes tirages, et demande les historiques de marché. Elle ajoute alors le verdict du carnet sur ces mêmes dates, à titre descriptif, et l’écart graine par graine. Lancer `python mesure_ecart_carnet.py` (NumPy, pandas, yfinance) produit la décomposition des écarts de calendrier.

### Sources du modèle

La section 5.5 et le tableau 11 de [*Governed Self-Evolution for Autonomous Investing*](https://arxiv.org/abs/2610.30557), de Feng et al., motivent les règles. Le noyau les applique avec les paramètres du papier, sans ajustement. Le [module partagé](../RiskKernel/README.md) utilisé par deux autres stratégies a sa propre logique d’exécution. Ce projet porte directement le protocole de QC-Py-26d dans [`main.py`](main.py).

L’article est archivé dans le gisement partagé, hors du dépôt : `G:\Mon Drive\MyIA\IA\Bibliographie IA\Trading\LLM Agents and AI-Assisted Trading\2026 - Feng Dai Pan Lau Xu Liu - Governed Self-Evolution for Autonomous Investing, Steward (arXiv 2610.30557).pdf`.
