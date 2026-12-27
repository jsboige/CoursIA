# InverseVolatility-Rank — traduire un poids en contrats à terme

[↑ Projets QuantConnect](../README.md) · [Comparer des règles de taille](../HAR-RV-J-Kelly/README.md)

Sur douze familles de contrats à terme, trois indices américains concentrent tous les ordres. Les modèles ont pourtant produit des prévisions pour les céréales et l’énergie presque chaque semaine. Où ces marchés ont-ils disparu ?

Pour le découvrir, suivez une ligne de la prévision jusqu’au compte. Une part de 10 % du portefeuille peut désigner la valeur des actifs auxquels on s’expose ou la somme que l’on immobilise pour prendre position. En mode `fix=off`, `set_holdings` reçoit la part après division par le multiplicateur : la convention choisie change donc à la fois l’interprétation du poids et le nombre de contrats. **Le notionnel et la marge** donnent des nombres de contrats très différents.

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture). Partez [d’un contrat chiffré](#objectif--calculer-la-quantité-à-détenir). Le [carnet](research.ipynb) permet d’explorer les poids. Pour comprendre les ordres, passez au [programme et à ses paramètres](#fichiers-et-exécution), puis aux [deux fenêtres de mesure](#résultats--retrouver-les-marchés-absents).

## Objectif — calculer la quantité à détenir

Supposons un portefeuille d’un million, une part de 10 %, un cours de 200 et un multiplicateur de 50. Un contrat représente 10 000 de notionnel. La cible de 100 000 demande donc dix contrats. Si le compte en détient déjà sept, l’ordre porte sur trois.

Le programme calcule la part de chaque contrat, `(1/vol) / Σ(1/vol)`, en divisant l’inverse de sa volatilité prévue par la somme des inverses. Il limite cette part à 15 % (`max_position_pct`) sans redistribuer l’excédent. En mode `fix=on`, il divise le montant obtenu par le produit du prix et du multiplicateur, arrondit au contrat entier le plus proche puis négocie l’écart. Une ligne qui sort des cibles est liquidée. Le plafond précède l’arrondi et les cours continuent à bouger après l’ordre. La cible reste couverte par le capital : sans levier, son notionnel brut vaut 1,0 au plus.

L’ancien mode `fix=off` multiplie la part par `weight_multiplier`, égal à 2,0 par défaut, la divise par le multiplicateur du contrat et soumet le poids plafonné à `set_holdings`. Sur ces instruments, la plateforme dimensionne alors selon la marge initiale. Un gros multiplicateur peut faire disparaître une ligne. Pour d’autres, une faible marge permet de prendre beaucoup de notionnel.

## Fichiers et exécution

| Support | Ce qu’on y apprend |
|---|---|
| [Carnet de recherche](research.ipynb) | Construire des écarts types de rendements sur 60, 90 et 180 jours à partir de deux ans de données de première échéance. Comparer les poids inverses aux poids égaux et varier la profondeur d’historique. |
| [Algorithme](main.py) | Lire les facteurs, contrôler la date à laquelle la cible d’apprentissage devient disponible et retrouver les quantités dans `_rebalance_notional`. |

Les sept cellules de code du carnet ont des compteurs d’exécution, sans sortie enregistrée : il attend une exécution sur QC Cloud (projet 29463533), aucun nœud de recherche n’étant disponible le 11 mai 2026. Elles comparent des allocations et ne calculent pas la série de rendements du portefeuille nécessaire pour conclure à un meilleur Sharpe. Le multiplicateur 3 du carnet, son choix de Brent et ses trois fenêtres de volatilité diffèrent de la simulation décrite ici.

### Exécution des trois comparaisons

Dans un [espace LEAN](../../GETTING-STARTED.md), lancez `lean backtest "InverseVolatility-Rank"` depuis le dossier des projets. Depuis la racine du dépôt, la commande s’écrit `lean backtest "MyIA.AI.Notebooks/QuantConnect/projects/InverseVolatility-Rank"`. Sur QC Cloud, le projet 38690172 (« IVR-23630 ») est une copie exacte du `main.py` du dépôt. Pour refaire ses comparaisons (mesures #23630 et #23638) sur compte sur marge avec un capital de 100 millions, choisissez les mêmes `start` et `end` pour chaque essai. Les paramètres `fix`, `ref`, `universe`, `start` et `end` sont décrits en tête du fichier.

1. Gardez `universe=book` et passez de `fix=off` à `fix=on` pour isoler la conversion en contrats.
2. Conservez `fix=on` et passez à `universe=fixed`, le réglage par défaut, pour étudier le Brent et le VIX.
3. Utilisez `ref=spy` pour obtenir le témoin détenu, à la place du mode normal `ref=none`.

## Approfondissements — Licence et Master

### Prévoir six séances sans les connaître

Chaque première séance de la semaine (`date_rules.week_start`), une minute après l’ouverture de SPY, `_trade` ajuste une régression Ridge par contrat. Sur les 365 jours d’historique, deux facteurs décrivent le prix, l’écart type des rendements de clôture et l’amplitude vraie moyenne (ATR). Leurs fenêtres par défaut valent trois fois 26 observations. L’encours de contrats ouverts, lorsqu’il est disponible, apporte un troisième facteur.

La variable à prévoir est l’écart type des rendements d’ouverture sur les six séances suivantes. Une fois ces observations acquises, `_consolidation_handler` rattache le résultat à la date située six rangs en arrière. L’ajustement exige au moins vingt dates communes aux facteurs et aux cibles. Seules les prévisions strictement positives participent aux poids.

Le programme suit la première échéance, prépare les indicateurs des contrats entrants et retire ceux qui quittent la sélection. Il vérifie séparément les pertes chaque jour trente minutes après l’ouverture de SPY. Une perte strictement supérieure à 8 % par rapport au prix mémorisé déclenche une liquidation. Le mouvement entre deux contrôles peut dépasser ce seuil.

### Résultats — retrouver les marchés absents

Sur la première fenêtre, les 952 exécutions de l’ancien calcul se répartissent entre le Dow 30 (454), le Nasdaq 100 (283) et le S&P 500 (215). Le notionnel brut atteint 1,58 fois le capital en médiane et 4,67 au maximum. Le Sharpe de 0,529 publié pour ce calcul mesurait donc un portefeuille long d’indices actions américains, avec un levier de 1,6 en médiane, et non l’allocation en inverse de la volatilité. Avec le même univers et les mêmes signaux, le calcul au notionnel (#23630) négocie dix familles et détient onze contrats en médiane. Les ratios tombent à 1,02 et 1,35. Les deux calculs reçoivent les mêmes prédictions, avec des comptes par racine presque identiques : l’écart entre eux mesure le dimensionnement, pas le signal Ridge.

Pour les deux familles manquantes (#23638), les compteurs passifs des motifs de sortie de `_trade`, relevés de janvier à avril 2016 puis de janvier à avril 2025, identifient des causes différentes.

- Le Brent sous le symbole `B`, celui de l’ICE, ne fournit aucun contrat : le motif `no_contract` revient à chaque rééquilibrage. En `universe=fixed`, la souscription porte sur `BZ`, soit `Futures.Energy.BRENT_LAST_DAY_FINANCIAL`, le Brent du NYMEX. Le mode `book` conserve `B`.
- Le VIX (`VX`) reçoit ses cours, mais l’historique d’encours (`OpenInterest`) ne renvoie aucune ligne pour lui. En mode `book`, l’absence de ce troisième facteur écarte le contrat de l’ajustement et laisse le motif `no_open_interest` au compteur. Le mode `fixed` permet alors d’ajuster le modèle avec les deux seuls facteurs de prix.

En `universe=fixed`, chacune des douze racines reçoit entre 427 et 483 prévisions sur les 483 rééquilibrages de 2015 à 2024. Aucun ordre invalide n’est rapporté. La médiane atteint treize contrats et le notionnel représente 1,03 fois le capital en médiane, 1,36 au maximum. Le mode `book` reproduit les 152 ordres du contrôle de janvier à avril 2016.

<details>
<summary>Comparer les simulations du 31 octobre 2026 et les deux conventions de Sharpe</summary>

Le Sharpe à taux nul est annualisé sur 252 séances à partir des dates communes à New York. Le Sharpe natif de la plateforme déduit un taux sans risque. Le CAGR mesure le rendement annuel composé, MaxDD le recul maximal et le PSR le ratio de Sharpe probabiliste. Les mesures #23630 et #23638 du 31 octobre 2026 viennent du projet 38690172 : courtier et compte sur marge sont ceux que définit `initialize`. Les lignes `universe=book` sont celles de #23630, mesurées avant la réparation de l’univers.

| Fenêtre | Configuration | Sharpe taux nul | Sharpe QC | CAGR | MaxDD | PSR |
|---------|------|-----------------|-----------|------|-------|-----|
| 2015-01-01 → 2024-04-01 | `fix=on`, `universe=fixed` (défaut) | 0,069 | −0,104 | −0,01 % | 35,5 % | 0,003 % |
| | `fix=on`, `universe=book` | 0,229 | 0,038 | 2,37 % | 26,0 % | 0,02 % |
| | `fix=off`, `universe=book` (origine) | 0,692 | 0,522 | 14,72 % | 43,0 % | 3,18 % |
| | SPY détenu | 0,743 | 0,527 | 12,59 % | 33,6 % | 3,44 % |
| 2024-04-01 → 2026-07-15 | `fix=on`, `universe=fixed` (défaut) | 0,599 | 0,122 | 7,64 % | 12,0 % | 5,19 % |
| | `fix=on`, `universe=book` | 0,379 | −0,049 | 4,87 % | 12,5 % | 2,74 % |
| | `fix=off`, `universe=book` (origine) | 0,332 | −0,022 | 3,61 % | 26,0 % | 3,06 % |
| | SPY détenu | 1,193 | 0,694 | 19,06 % | 18,6 % | 24,58 % |

Avec l’univers d’origine, les écarts de Sharpe à taux nul face à SPY valent −0,51 et −0,81 pour le calcul au notionnel (p de 0,078 et 0,29), puis −0,05 et −0,86 pour l’ancien calcul (0,83 et 0,065).

Le 3 octobre 2026, sur le projet 37313767 (version du dépôt d’avant #23630), l’ancien calcul affichait un Sharpe natif de 0,529, un CAGR de 14,86 %, une baisse de 40,5 % et 957 ordres. L’écart avec les 952 ordres du tableau demeure inexpliqué : la réécriture des prix ajustés entre deux exécutions est une cause probable, non vérifiée. Le projet 29463533 (#19018) ne contenait pas le `main.py` du dépôt. Il utilisait un autre code, avec départ le 31 décembre 2018 et sans modèle de courtage explicite. Ses résultats étaient de 0,124, 4,13 % et 41,0 % respectivement.

</details>

Du 1er janvier 2015 au 1er avril 2024, le calcul par défaut donne **0,069 de Sharpe à taux nul contre 0,743 pour SPY**. L’écart de −0,67 est associé à une p-valeur de 0,037 dans le test de Ledoit-Wolf et à un intervalle de confiance à 95 % de −1,34 à −0,11 par bootstrap stationnaire. Du 1er avril 2024 au 15 juillet 2026, les Sharpe valent 0,599 et 1,193. Pour cet écart de −0,59, la p-valeur atteint 0,51 et l’intervalle va de −2,45 à +0,97. La seconde période laisse bien plus d’incertitude.

**Verdict : NO BEATS sur les deux fenêtres**, selon la règle fixée sur #23630 avant la mesure : le code par défaut a un Sharpe inférieur à celui de SPY détenu.

Pour comprendre le changement d’univers, on peut additionner les flux exécutés par racine et valoriser la position finale au dernier cours. Hors frais, le VIX contribue à hauteur de −27,5 % du capital initial sur la première période, puis +4,5 % sur la seconde. Le Brent apporte +5,1 % puis +1,2 %. Sur la première, les dix autres racines gardent à peu près leurs contributions d’avant la réparation : la dégradation du Sharpe vient donc du VIX. Sur la seconde, l’univers complet fait mieux que l’univers d’origine (Sharpe 0,60 contre 0,38). Le coût de renouveler une position longue quand l’échéance suivante est plus chère pourrait expliquer une partie de la perte sur le VIX. Cette attribution approximative classe les racines sans reconstituer le résultat net, et ce coût n’est pas mesuré ici.

## Sources et prolongement

*Hands-On AI Trading*, chapitre 06, exemple 11. Pour prolonger l’exercice, confrontez `predicted_roots`, `held_median` et `invalid_orders` avant de comparer les performances. Ces trois relevés distinguent la couverture du modèle, la composition du portefeuille et les échecs d’exécution.
