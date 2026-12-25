# ThreeZoneSPYDrawdownRotation — que détient-on quand SPY perd 7 % ?

[↑ Projets QuantConnect](../README.md) · [Comparer SPY au 60/40](../ThreeZone781Benchmarks/README.md) · [Étudier les corrélations](../ThreeZone781Correlation/README.md)

SPY a culminé à 500 dollars et sa dernière clôture vaut 465 dollars. La baisse depuis le sommet atteint 7 %. Au prochain rééquilibrage, la stratégie conserve la moitié du portefeuille en SPY. Que devient l’autre moitié ?

Si dix actions satisfont les critères de dividende, chacune reçoit 5 % du portefeuille. Si aucune ne les satisfait, la moitié du capital reste disponible. La distinction paraît mince dans un programme de sélection. Dans les premières simulations, elle a suffi à faire passer une réserve de liquidités pour une protection apportée par les dividendes.

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture). Commencez par [les trois zones](#objectif--réagir-à-la-distance-au-sommet) et [le choix des actions](#quelles-actions-reçoivent-le-budget). Pour lire les chiffres, partez de [la version corrigée](#résultats--la-rotation-avec-dividendes). Les essais détaillés examinent ensuite les seuils, les frais et la stabilité au cours du temps.

## Objectif — réagir à la distance au sommet

La première séance de chaque semaine, trente minutes après l’ouverture de SPY, le programme demande 253 clôtures journalières, soit une fenêtre de 52 semaines. Il divise la dernière par le maximum de cette fenêtre, puis retranche le rapport obtenu de un. Cette mesure du recul, le *drawdown*, varie aussi lorsque l’ancien sommet sort de la fenêtre. Si moins de trente clôtures sont disponibles, la méthode renvoie zéro.

| Zone | Recul de SPY par défaut | Part SPY | Budget des actions à dividendes | Ce qu'on y apprend |
|---|---|---:|---:|---|
| Verte | Moins de 5 % | 100 % | 0 % | Une petite baisse laisse l’exposition au marché intacte. |
| Jaune | De 5 % inclus à 10 % exclus | 50 % | 50 % | Les deux types d’actions coexistent. |
| Rouge | À partir de 10 % | 0 % | 100 % | On peut rester entièrement investi en actions après une forte baisse. |

### Quelles actions reçoivent le budget

Le programme retient d’abord les 200 titres les plus échangés en valeur parmi ceux dont le prix dépasse 5 dollars et le volume quotidien en dollars dépasse 20 millions. La fiche ne précisait pas ce filtre, qui écarte les micro-capitalisations. Il exige ensuite une capitalisation d’au moins deux milliards de dollars, un rendement du dividende d’au moins 3 % et un rapport cours sur bénéfice positif.

Le taux de distribution est approché par le produit du rendement du dividende et du rapport cours sur bénéfice, parce que le champ de distribution direct n’est pas stable d’une source à l’autre. À 4 % de rendement et 15 fois les bénéfices, le produit vaut 60 %. Il entre dans l’intervalle admis de 5 % à 80 %. À 25 fois les bénéfices, le même dividende donnerait 100 % et le titre serait écarté.

Parmi les quarante meilleurs rendements restants, le programme recherche au moins un paiement dans huit des dix années civiles précédentes, soit une tolérance de deux années. L’année en cours est exclue. Le contrôle est mémorisé jusqu’au changement de mois. Le programme retient jusqu’à vingt titres admissibles et leur attribue des parts égales. Si aucun ne passe le dernier filtre, la part non affectée reste en liquidités, soit 50 % en zone jaune et 100 % en zone rouge. Une position détenue qui sort des cibles reçoit un poids nul. Un retrait de l’univers peut aussi déclencher sa liquidation entre deux revues.

## Fichiers et contexte de l’expérience

- [`main.py`](main.py) sépare le calcul du recul, le filtrage financier, la vérification des paiements et l’envoi des cibles.
- [`config.json`](config.json) conserve l’identifiant local 37317779. Les deux projets compagnons fournissent les [témoins](../ThreeZone781Benchmarks/main.py) et la [mesure des corrélations](../ThreeZone781Correlation/main.py).

Cette expérience réimplémente la description publique de la stratégie 781, *Three-Zone SPY Drawdown Rotation Strategy*, version 1.0.0 du 29 septembre 2026 (auteur affiché : Viliam Balara). Le code du projet source 37135744 n’était pas accessible pour vérifier les seuils, les conventions de distribution et les filtres de liquidité (`read_project` : « You do not own this project »). Les choix présentés ici sont ceux de la réimplémentation. Si le code source devient accessible, il servira d’oracle de vérification, écarts cités, et ne sera jamais recopié tel quel. La fiche annonçait 16,7 % de rendement annuel composé et 20,9 % de recul maximal. Ces deux chiffres n’ont pas été vérifiés, et la fiche ne publie aucun historique hors échantillon.

## Exécution et contrôles

Depuis le dossier des projets dans un [espace LEAN](../../GETTING-STARTED.md), utilisez `lean backtest "ThreeZoneSPYDrawdownRotation"`. Le compte démarre avec 100 000 dollars. Les paramètres `start_date=2018-01-01`, `end_date=2026-09-25` et `fee_mult=1` définissent la simulation de référence avec les frais IBKR (`InteractiveBrokersFeeModel`). Les autres paramètres incluent `payout_min=0.05`, `payout_max=0.80` et `div_hist_years=10`.

| Paramètre | Défaut | Valeurs étudiées |
|-----------|--------|---------------|
| `zone1_dd` | 0.05 | {0.04, 0.05, 0.07} |
| `zone2_dd` | 0.10 | {0.08, 0.10, 0.12} |
| `top_n` | 20 | {10, 20} |
| `min_yield` | 0.03 | {0.025, 0.03, 0.04} |

Pour vérifier une exécution, suivez d’abord une transition jaune ou rouge dans le journal. Cherchez ensuite les ordres sur titres individuels. Une annonce de changement de zone ne prouve pas qu’une action a été achetée. Une absence de prix à la première demande peut aussi différer l’entrée jusqu’à une revue suivante : ces messages « Backtest Handled Error : … does not have an accurate price » sont bénins, ils viennent du premier ciblage d’un titre admis avant sa première barre quotidienne.

## Résultats — la rotation avec dividendes

La simulation v4 `781-base-2018-2026-ibkr-v4-fix-dividend` (`bf0655ac`, projet 37317779), compilation `e855ce4a` sur LEAN v18155, couvre 2 195 dates. Les relevés rapportent 1 961 ordres, dont des positions individuelles sur WMB, NWL et OXY, et un profit net de 158,5 %. Le journal ne comporte plus aucune ligne d’erreur de lecture de l’historique des dividendes ; il montre des appels `set_holdings` sur des titres individuels nommés. Le ratio de Sharpe probabiliste affiché par la plateforme est de 1,69 %. Les témoins utilisent les mêmes dates et les mêmes frais.

| Portefeuille | Sharpe | CAGR | Pire baisse | Total |
|-----|--------|------|-------------|-------|
| **781 réimplémentée v4** | **0,426** | **11,48 %** | **27,7 %** | **+158,5 %** |
| SPY détenu (`43fa2e07`) | 0,499 | 13,91 % | 33,6 % | +212 % |
| 60/40 SPY/IEF (`d4a2b089`) | 0,383 | 8,86 % | 21,2 % | +110 % |

La rotation réduit la pire baisse de 5,9 points par rapport à SPY, tout en abandonnant 2,43 points de rendement annuel composé (CAGR). Face au 60/40, elle gagne 2,62 points de rendement annuel et perd 6,5 points sur la pire baisse. Le verdict du protocole est **`NO BEATS`**. Sur cette période, la rotation ne remplace aucun des deux témoins sur l’ensemble des critères. Ce verdict (point 4 du [protocole de comparaison](https://github.com/jsboige/CoursIA/issues/18905), #18905) repose sur cinq constats. Jamais SPY détenu : le meilleur point de la grille (`zone1_dd`=0.07) reste dessous. Le 60/40 est battu en Sharpe et en croissance sur toute la grille, mais jamais en pire baisse : c’est un profil de rendement supérieur à queue de risque supérieure, pas une domination. Pas de diversification : les corrélations hebdomadaires vont de 0,74 à 0,80 avec les paniers existants. Hétérogénéité temporelle : 0,332 sur la première moitié de la fenêtre contre 0,426 sur la fenêtre pleine. Enfin, le PSR affiché par la plateforme est faible (1,69 %) : valeur brute citée sans interprétation de convention.

La robustesse positive tient en trois points : peu de sensibilité aux frais (×2 → −0,010 de Sharpe), grille à un paramètre sans effondrement (pire variante à 0,406), jambe dividende vivante et vérifiée dans le journal (1 961 ordres, titres nommés).

<details>
<summary>Comprendre les 91 ordres de la première simulation et son invalidation</summary>

Dans les versions 2 et 3, `self.history(self.dividends, ...)` tentait d’accéder à un attribut absent. L’exception interceptée par le filtre rejetait chaque titre. La zone jaune laissait la moitié du portefeuille en liquidités, la zone rouge la totalité. Les journaux du 4 octobre 2026 des simulations `781-fee2-2018-2026` (projet 37317779) et `781-corr-2018-2024` (projet 37320712) signalent l’erreur de lecture. La v4 appelle `self.history(Dividend, symbol, ...)` avec le type de donnée attendu. Sur LEAN v18155, l’appel fautif levait une `AttributeError` (« object has no attribute 'dividends' »). Les journaux comptaient des centaines de lignes « dividend history error », au point d’épuiser le quota de 100 ko de journal, et affichaient « Lowest Capacity Asset : SPY », signe qu’aucun titre individuel n’était échangé.

L’ancien essai `781-base-2018-2026-ibkr-v2` (`f41b0eed`) comptait 91 ordres sur 2 195 dates. Son Sharpe de 0,404, son CAGR de 9,22 %, son recul de 16,4 %, son gain total de 116,1 % et son ratio de Sharpe probabiliste de 1,5 % décrivent cette alternance avec les liquidités. Modifier le nombre de titres ou le rendement exigé ne pouvait rien changer à un panier toujours vide. Dans cette grille, les axes `top_n` et `min_yield` restaient identiques à la base : le défaut venait du bug, pas d’un goulot du filtre. La [grille historique](https://github.com/jsboige/CoursIA/blob/cd56c2512a/MyIA.AI.Notebooks/QuantConnect/projects/ThreeZoneSPYDrawdownRotation/README.md) conserve ces essais.

</details>

## Approfondissements — Licence et Master

### Faire varier un seul paramètre

Les sept variantes de la compilation v4 changent chacune un réglage, les autres gardant leur valeur de départ. Ce plan annoncé avant les essais dans la révision `59a808dd84` ne couvre pas les 54 combinaisons possibles : le produit complet n’a pas été exécuté, le quota d’appels à la plateforme étant partagé. Il montre la sensibilité de chaque choix autour de la référence et laisse les interactions ouvertes.

| Variante | Sharpe | CAGR | Pire baisse | Ordres | Lecture |
|----------|--------|------|-------------|--------|---------|
| **base (défauts)** | **0,426** | **11,48 %** | **27,7 %** | **1961** | référence |
| `zone1_dd`=0.04 | 0,418 | 11,28 % | 27,7 % | 2193 | rendement légèrement inférieur |
| `zone1_dd`=0.07 | **0,491** | **12,91 %** | 27,7 % | 1551 | meilleur point de la grille |
| `zone2_dd`=0.08 | 0,421 | 11,37 % | 27,7 % | 2001 | faible écart |
| `zone2_dd`=0.12 | 0,424 | 11,46 % | 27,7 % | 1967 | faible écart |
| `top_n`=10 | 0,406 | 11,31 % | **30,9 %** | 1296 | panier moins diversifié |
| `min_yield`=0.025 | 0,434 | 11,64 % | 29,5 % | 2147 | panier élargi, baisse plus forte |
| `min_yield`=0.04 | 0,415 | 11,65 % | 30,4 % | 889 | panier restreint, baisse plus forte |

Porter le premier seuil de 4 % à 5 % puis 7 % retarde la sortie partielle de SPY. Le Sharpe monte de 0,418 à 0,426 puis 0,491, toujours sous les 0,499 de SPY. Le seuil de 5 % de la description n’est pas un optimum local, et aucune variante ne bat SPY détenu. Pour le second seuil, les valeurs restent entre 0,421 et 0,426. La plage de 0,317 à 0,341 de l’ancienne grille mesurait la sortie vers les liquidités.

Avec dix titres, le recul atteint 30,9 %. Modifier le rendement minimal le porte à 29,5 % ou 30,4 %. Dans tous les essais corrigés, le rendement annuel dépasse celui du 60/40, mais le recul reste plus profond. Le Sharpe de chaque variante reste au-dessus de celui du 60/40 (minimum 0,406 contre 0,383) et la croissance aussi (minimum 11,28 % contre 8,86 %), mais aucune ne fait mieux que les 21,2 % de pire baisse du 60/40 (de 27,7 % à 30,9 %). Le meilleur point de la grille a été repéré sur les mêmes données que celles qui le font ressortir.

<details>
<summary>Examiner les frais et les deux moitiés de la période</summary>

Les 1 961 ordres sur 8,73 ans correspondent à environ 224,6 ordres par an, contre 19,8 pour les 173 ordres du 60/40 et un seul ordre au total pour SPY. Cette fréquence ne donne pas les montants échangés. Le rééquilibrage hebdomadaire du portefeuille à dividendes, en zone jaune et en zone rouge, porte l’activité. La simulation `781-fee2-2018-2026-v4` (`b9f133ba`, `fee_mult=2`) double les frais IBKR sur la compilation v4.

| Mesure | base v4 | frais ×2 | Écart |
|--------|---------|----------|-------|
| Sharpe | 0,426 | 0,416 | −0,010 |
| CAGR | 11,48 % | 11,27 % | −0,21 pt |
| Pire baisse | 27,7 % | 27,7 % | — |
| Total | +158,5 % | +154,4 % | −4,1 pts |

La baisse de Sharpe de 0,010 est propre à ce modèle de coûts. La stratégie est peu sensible aux frais : l’activité, environ 225 ordres par an, porte sur des grandes capitalisations liquides dont les frais IBKR sont déjà très bas. La mesure antérieure à frais doublés (0,402 de Sharpe, 9,20 % de CAGR et 89 ordres) portait encore sur la version sans dividendes.

La coupure du 30 juin 2022 fait apparaître une différence plus forte. La première période débute le 1er janvier 2018. La seconde commence le 1er juillet 2022 et finit le 25 septembre 2026.

| Fenêtre | Sharpe | CAGR | Pire baisse | Ordres |
|---------|--------|------|-------------|--------|
| 2018-01 → 2022-06 (COVID inclus) | 0,332 | 7,87 % | 27,7 % | 1027 |
| 2022-07 → 2026-09 | 0,597 | 15,66 % | 17,4 % | 934 |

Le rendement annuel de la seconde période est presque le double de celui de la première. Les deux périodes font partie de la fenêtre d’étude initiale. Les deux lectures sur lesquelles repose le verdict ont été écrites avant la mesure de la seconde période, et ne changent pas : le verdict tient à la non-domination sur la fenêtre pleine et à la corrélation structurelle.

</details>

### Des actions différentes peuvent baisser ensemble

Sur la fenêtre commune de 2018 à 2024, [la comparaison du vendredi](../ThreeZone781Correlation/README.md) (`781-corr-2018-2024-v4-fix-dividend`, `28a33e39`, projet 37320712) donne les corrélations de Pearson suivantes, calculées sur les rendements hebdomadaires.

| Panier | Corrélation v4 | Corrélation v2 (invalidée) |
|--------|---------|---------------------|
| VT2 (SPY/QQQ/IEF/GLD, poids égaux) | **0,8025** | 0,5989 |
| AW (AllWeather v5.0) | 0,7395 | 0,5006 |
| TW (part diversifiée de TrendWeather) | 0,7395 | 0,5006 |

Les deux derniers paniers emploient exactement les mêmes poids. La simulation corrigée sur cette fenêtre compte 1 772 ordres, un Sharpe de 0,42, un gain de 110,0 % et un recul maximal de 27,7 %. Avec les actions à dividendes, les rendements restent fortement liés à ceux des paniers étudiés. La version corrigée est nettement plus corrélée aux allocations du dépôt que la version sans dividendes ne le laissait croire : la jambe à dividendes est un facteur actions long qui chute avec le marché en zone jaune et en zone rouge. À 0,80 avec VT2, la stratégie ne diversifie pas le dépôt : les ETF existants sont entre eux à 0,8-0,9, et la 781 s’y ajoute sans décorrélation. Pour mesurer la protection lors des seules semaines de baisse, il faudrait isoler ces semaines.

## Sources et limites des données

Le [protocole de comparaison](https://github.com/jsboige/CoursIA/issues/18905) prend la compilation `e855ce4a` comme référence. Le code est gelé au verdict : commit du dépôt et compilation cloud `e855ce4a` (BuildSuccess, Lean master v18155). Pour prolonger l’observation mensuellement, conservez les réglages et relevez les dates du dernier passage et de la dernière séance disponible. Comparez les ordres, le Sharpe, la croissance et les pertes sur des périodes identiques. Le rejeu passe par `create_backtest` sur cette compilation, `start_date` au dernier passage et `end_date` au dernier jour ouvré : tout écart de Sharpe, de croissance ou de perte hors des variations habituelles de la fenêtre écoulée se signale sur l’issue.

Les décisions utilisent `trailing_dividend_yield`, `pe_ratio`, `market_cap` et l’historique des paiements. Les données fondamentales viennent de la fine fundamental US (Morningstar via QuantConnect), et l’historique des dividendes du fournisseur via `history(Dividend, …)`. Les deux premiers champs se lisent `valuation_ratios.trailing_dividend_yield` et `valuation_ratios.pe_ratio`. La présence d’ordres individuels de 2018 à 2026 montre que la sélection fonctionne sur cette période. La fréquence des valeurs absentes dans chaque champ reste à mesurer.
