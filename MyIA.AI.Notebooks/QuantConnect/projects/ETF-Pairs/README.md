# ETF-Pairs — pairs trading cointégré

**Statut** : **DEFAUTS CORRIGES, RESULTAT NEGATIF** (24/12/2026) — la règle annoncée est enfin exécutée, et une fois exécutée elle **perd de l'argent** sur 2015-2024 (Sharpe -0,568). La stratégie est conservée comme contre-exemple pédagogique : cette fois, la raison est l'hypothèse elle-même.

## Ce que fait vraiment la stratégie

| Élément | Valeur |
|---------|--------|
| Univers | les **10 plus gros composants de l'ETF IYM** (iShares U.S. Basic Materials ETF) — donc des **actions de matières premières**, pas des ETF |
| Fenêtre | 2015-01-01 → 2024-12-31, données **horaires** |
| Capital | 1 000 000 $, benchmark SPY, warm-up 14 tranches |
| Choix des paires | chaque lundi : cointégration d'Engle-Granger (p < 0,05), volatilité > 0,01, demi-vie < 30 jours ; les 3 paires de p-value la plus faible sont retenues |
| Signal | z-score du spread (bêta glissant 0,9/0,1), seuil 1,5 en valeur absolue, durée = 2 × demi-vie (plafond 30 j), cooldown 2 j |
| Construction | modèle de portefeuille cointégré (lookback 120, rééquilibrage hebdomadaire, cap 20 %), stop trailing 8 % |

> Attention à la lecture du nom : « ETF-Pairs » désigne ici le **mode d'obtention de l'univers** (les constituants d'un ETF), pas des instruments négociés qui seraient des ETF.

## Mesures (QC Cloud, même projet, même fenêtre)

| Métrique | Avant (code de `main`) | Dispatch corrigé seul | **État livré (les deux correctifs)** |
|----------|------------------------|----------------------|--------------------------------------|
| Sharpe | -0,295 | +0,186 | **-0,568** |
| CAGR | -1,059 % | +4,891 % | **-0,900 %** |
| Max drawdown | 26,6 % | 13,7 % | **14,3 %** |
| Gain net | -101 052,78 $ (-10,105 %) | +612 704,86 $ (+61,27 %) | **-86 516,75 $ (-8,652 %)** |
| Ordres | 7 686 | 4 453 | 1 038 |
| Frais | -128 793,01 $ | -99 881,33 $ | -10 300,62 $ |
| Volume | 1 150 693 556,19 $ | 432 423 663,46 $ | 28 274 858,48 $ |
| PSR | — | 0,084 % | 0,000 % |
| Corrélation au benchmark | — | 0,029 | -0,086 |

Backtests QC Cloud : `c8f6616d13606199cd380272cdbb0115` (avant), `dd561c8449db28d5d29ca6b11ca18a03` (dispatch corrigé seul), `a8a6c9656af8fcde2c52026261f89562` (état livré).

Run de contrôle de reproductibilité : `1563fe2cb689f6074a3f2540a35e3f66` rejoue la colonne « avant » sur le `alpha.py` de `main` restauré à l'identique — **mêmes chiffres à l'identique** (Sharpe -0,295, CAGR -1,059 %, MaxDD 26,6 %, -101 052,78 $, 7 686 ordres, -128 793,01 $ de frais).

## Le premier défaut : la règle annoncée n'était jamais exécutée

LEAN appelle `update(self, algorithm, data)` sur le modèle alpha. La classe Python `FilteredPairsAlphaModel` (héritière de `PearsonCorrelationPairsTradingAlphaModel`) **ne redéfinissait pas** `update` : c'est la méthode de la **classe mère** — en C# — qui s'exécutait. Elle négociait la paire **la plus corrélée** de l'univers, sans test de cointégration ni de demi-vie, et `generate_insights` — c'est-à-dire toute la logique annoncée — n'était **jamais appelé**.

Conséquence mesurée : 7 686 ordres et 128 793 $ de frais sur dix ans (12,9 % du capital), pendant que la règle de cointégration ne jouait jamais.

Correctif (commit `08e426cad88ee`) : `update` délègue à `generate_insights`, et `on_securities_changed` est neutralisé — les paires viennent de l'algorithme (choix du lundi), pas du calcul de la classe mère.

Second piège corrigé au passage : un jour de dividende, `symbol in data` est vrai alors que `data[symbol].Close` vaut `None` ; la lecture plantait l'algorithme. Le code exige désormais la barre (`data.bars.contains_key`) et lit les prix en `float`.

## Le second défaut : l'alpha conservait des paires périmées

Quand la sélection hebdomadaire ne retenait **aucune** paire cointégrée, `RebalancePairs` retournait sans rien faire : l'alpha gardait les paires de la semaine précédente, et le moteur continuait de négocier un signal qui n'avait plus de fondement.

Correctif (commit `7c72f8602234a`) : les trois sorties de la méthode vident l'alpha (`update_pairs([], {})`) — moins de deux titres actifs, historique vide, aucune paire qualifiée.

**Ce correctif change le résultat, et c'est lui qui le change.** Après le seul correctif de dispatch, le tableau mesurait un Sharpe **+0,186** (4 453 ordres). Après le second, le même code affiche **-0,568** (1 038 ordres) : les ordres qui portaient le gain étaient précisément ceux qui négociaient des paires qui ne cointaient plus. Un résultat positif obtenu juste après un correctif doit être ré-audité avant d'être publié.

## Ce que disent les chiffres — et ce qu'ils ne disent pas

- La règle annoncée, une fois réellement exécutée **et** son environnement assaini, donne un résultat **négatif** sur 2015-2024 : Sharpe -0,568, CAGR -0,900 %, gain net -86 516,75 $ (-8,65 % du capital).
- Ce que la correction améliore en revanche, c'est le **risque** : le drawdown passe de 26,6 % à 14,3 %, les frais de 128 793 $ à 10 301 $, le volume négocié de 1,15 milliard à 28,3 millions. La stratégie négocie moins, et moins mal — mais elle ne gagne rien.
- Les frais ne sont plus en cause (1,03 % du capital) : c'est le **signal** qui ne produit pas de gain. La cointégration horaire sur ces dix actions de matières ne donne pas de signal exploitable sur cet univers.
- Le PSR est à 0,000 % (la PSR est bornée à 0 dès que le Sharpe est négatif) et la corrélation au benchmark est de -0,086 : aucune relation au marché, donc aucun argument de diversification non plus.

## Les chiffres publiés précédemment étaient faux

L'ancienne version de ce README annonçait Sharpe -0,706, CAGR -4,7 %, max drawdown 35,0 %, période 2020-2026. **Aucun code ne produisait ces valeurs.** La période 2020-2026 et l'univers venaient de `quantbook.ipynb`, qui analyse un tout autre ensemble d'instruments (SPY, QQQ, IWM, EFA, AGG, AAPL, MSFT, GOOGL, AMZN, NVDA) ; les trois chiffres ne correspondaient ni au code de `main`, ni à une mesure effectuée. Le tableau comparatif avec `PairsTrading` reposait sur la même base non mesurée et a été retiré.

## Leçons

1. **Un contre-exemple peut venir d'un défaut de dispatch, pas de l'hypothèse.** Avant de conclure qu'une stratégie « ne marche pas », vérifier *qui appelle quoi* : ici la méthode héritée exécutait une autre règle que celle documentée.
2. **Corriger n'est pas valider.** Le résultat obtenu après le premier correctif était positif (Sharpe +0,186) mais statistiquement faible (PSR 0,084 %) — et il était en outre un artefact du second défaut. Un chiffre positif n'est pas un verdict : il demande une contre-mesure.
3. **Un README qui publie des chiffres non mesurés est un README faux.** Période, univers et chiffres doivent venir du même code, et être citables par un identifiant de run.
4. **Une méthode héritée qui exécute une autre règle est un piège invisible** : le symptôme est un écart de comportement (7 686 ordres), pas une erreur.
5. **Ré-mesurer la colonne « après » après chaque correctif supplémentaire.** Le +0,186 n'a pas résisté à la correction suivante : sans ce re-run, ce README aurait publié un résultat faux — celui qu'il prétend corriger.

## Références

- `quantbook.ipynb` — recherche de cointégration (univers distinct : ETF larges et mega-capitalisations, 2020-2026)
- `PairsTrading/README.md` — la version sur actions, pour comparaison
- Commit `08e426cad88ee` — correctif du dispatch du modèle alpha
- Commit `7c72f8602234a` — une rebalance sans paire qualifiée vide l'alpha

---

**Note** : cette stratégie n'est pas recommandée pour le trading réel. Elle sert de contre-exemple pédagogique — et un contre-exemple au *bon* endroit : les défauts étaient dans le code, la règle écrite est maintenant réellement exécutée, et elle ne produit pas de gain. Le README le dit.
