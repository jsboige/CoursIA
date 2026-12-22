# L1b — TSMOM-CF (Baltas & Kosowski 2017), ablation à quatre configurations

Distillation de l'article QC research [#15272](https://www.quantconnect.com/research/15272/)
*« Improved momentum strategy on commodities futures »*, sous l'EPIC #11698.
Lecture analytique et verdict de différenciation : issue #14462.

## Verdict

| Instrument | Verdict |
|---|---|
| **Stratégie** (gate Sharpe, règle C) | **NO BEATS** — les quatre configurations, aux deux fréquences |
| **Estimateur de volatilité** (Diebold-Mariano) | **NON CONCLUANT** — 0 / 0 / 26 symboles, p médiane 0,597 |

Sur notre panier, aucune configuration ne fait passer le TSMOM au-dessus du
buy-and-hold. En rebalancement mensuel, la fréquence de l'article, les quatre
Sharpe sont même **négatifs, avant comme après coûts**. Aucun des trois leviers
ne change cette conclusion, et la fréquence de rebalancement non plus.

## Ce que l'article corrige, et où ça tombe dans notre code

L'article nomme trois faiblesses du TSMOM de Moskowitz-Ooi-Pedersen (2012). Elles
tombent chacune sur une ligne de notre propre baseline `L1_tsmom.py` :

| axe | `L1_tsmom.py` (Moskowitz 2012) | TSMOM-CF (l'article) |
|---|---|---|
| signal | `np.sign(past_return)`, binaire | t-stat 12 mois, capée sur [−1, +1] |
| volatilité | close-to-close, écart-type glissant | Yang-Zhang (2000), OHLC |
| allocation | equal-weight 1/N | `CF(rho) = sqrt(N / (1 + (N−1) rho))` |

Un TSMOM-CF complet qui battrait la baseline ne dirait pas **lequel** des trois
leviers porte l'effet. D'où l'ablation :

    A  sign   + close-to-close + 1/N   (les trois choix de L1)
    B  t-stat + close-to-close + 1/N   (levier 1 seul)
    C  t-stat + Yang-Zhang     + 1/N   (leviers 1+2)
    D  t-stat + Yang-Zhang     + CF    (TSMOM-CF complet)

## Méthode

- **Données** : panier anti-biais, 26 symboles à OHLC complet, 2015-01-02 → 2026-05-22.
- **Calendrier** : les 2 864 jours de bourse américains (ceux où SPY a un cours).
  Signaux, volatilités et rendements se calculent sur ces jours, pour tous les
  actifs : 252 lignes valent douze mois et l'annualisation par √252 s'applique
  aussi aux cryptos. Le mouvement d'un week-end entre dans le rendement du jour de
  bourse suivant.
- **Validation** : walk-forward expansif, écart de 21 jours. `n_splits = 5`, mais
  le découpage ne produit que **4 fenêtres de test**, environ 1 040 jours en tout.
  Pour la graine 0 : 2017-12 → 2018-12, 2019-10 → 2020-11, 2021-09 → 2022-09 et
  2023-07 → 2024-08. Rien après août 2024 n'est testé.
- **Graines** : 0, 1, 7, 42 et 99 (voir « Ce que les graines perturbent »).
- **Coûts** : proportionnels au montant échangé (`|Δposition|`). Frais explicites de
  5 bps pour les actions et 10 bps pour les cryptos, plus un terme d'impact de
  marché.
- **Référence** : buy-and-hold equal-weight, sur les mêmes actifs et les mêmes
  dates que le modèle.

## Résultats — rebalancement mensuel (la fréquence de l'article)

| config | Sharpe brut | Sharpe net | σ inter-graines | Δ vs B&H | edge | turnover/j | net (anc. conv.) | verdict |
|---|---|---|---|---|---|---|---|---|
| A `sign` + c2c + 1/N | −0,1910 | **−0,2219** | 0,1145 | −0,5438 | −2,02σ | 0,246 | −0,3754 | NO BEATS |
| B `t-stat` + c2c + 1/N | −0,2399 | **−0,2678** | 0,0922 | −0,5896 | −2,27σ | 0,200 | −0,4826 | NO BEATS |
| C `t-stat` + YZ + 1/N | −0,1941 | **−0,2269** | 0,0899 | −0,5488 | −2,12σ | 0,223 | −0,4527 | NO BEATS |
| D `t-stat` + YZ + CF | −0,1579 | **−0,1855** | 0,0956 | −0,5074 | −1,94σ | 0,268 | −0,2840 | NO BEATS |

Baseline buy-and-hold equal-weight, mêmes vues, mêmes graines :
**Sharpe 0,3219** (écart-type inter-graines 0,2431).

`net (anc. conv.)` est le **même résultat** facturé selon une convention
abandonnée : un aller-retour plein notionnel par ligne touchée, chaque jour. La
colonne reste comme diagnostic, pour que l'écart entre les deux conventions soit
**mesuré** plutôt qu'affirmé.

## Sensibilité — rebalancement journalier (la fréquence de `L1_tsmom.py`)

| config | Sharpe brut | Sharpe net | Δ vs B&H | edge | turnover/j | net (anc. conv.) |
|---|---|---|---|---|---|---|
| A | +0,0023 | **−0,1390** | −0,4609 | −1,84σ | 0,835 | −4,3667 |
| B | −0,0024 | **−0,1473** | −0,4692 | −1,89σ | 0,707 | −6,5542 |
| C | +0,0490 | **−0,1085** | −0,4304 | −1,71σ | 0,737 | −6,7471 |
| D | +0,1222 | **−0,0045** | −0,3264 | −1,23σ | 0,969 | −2,4749 |

## Trois lectures

### 1. La fréquence de rebalancement ne sauve pas la stratégie

Passer du journalier au mensuel divise le notionnel déplacé par jour par **3,3 à
3,6** (de 0,71–0,97 à 0,20–0,27). Les coûts retirent alors environ 0,03 de Sharpe,
contre 0,13 à 0,16 en journalier.

Ce gain ne suffit pas : le Sharpe **brut** est plus bas en mensuel (−0,24 à −0,16)
qu'en journalier (−0,00 à +0,12), si bien que le net mensuel (−0,27 à −0,19) reste
sous le net journalier (−0,15 à −0,00). Le résultat ne vient donc pas des coûts :
sur ces fenêtres, le signal de momentum temporel ne rapporte rien avant coûts, ou
presque rien.

Le mensuel reste le réglage par défaut, parce que le TSMOM de Moskowitz (2012)
comme celui de Baltas & Kosowski (2017) sont des stratégies à rebalancement
**mensuel**.

### 2. Les trois leviers ont des effets faibles

Effet sur le Sharpe brut, moyenne des différences appariées graine par graine (entre
parenthèses, le nombre de graines où l'effet est positif) :

| levier | mensuel | journalier |
|---|---|---|
| 1 — t-stat au lieu de `sign` (B−A) | −0,049 (1 sur 5) | −0,005 (2 sur 5) |
| 2 — Yang-Zhang au lieu de c2c (C−B) | +0,046 (5 sur 5) | +0,051 (5 sur 5) |
| 3 — CF au lieu de 1/N (D−C) | +0,036 (4 sur 5) | +0,073 (5 sur 5) |

Les leviers 2 et 3 améliorent le Sharpe brut aux deux fréquences. Le levier 1 ne
l'améliore à aucune. Ces écarts restent du même ordre que la dispersion entre
graines (environ 0,1) et bien plus petits que le retard sur le buy-and-hold : le
TSMOM-CF complet (D) est la moins mauvaise des quatre configurations, sans devenir
rentable.

### 3. Yang-Zhang est moins biaisé, pas plus précis

Test de Diebold-Mariano sur une perte de **précision** (`loss_fn="mse"`),
Yang-Zhang contre close-to-close, cible = volatilité réalisée sur les 21 jours de
bourse **suivants**, HAC à `max_lag = 20` pour couvrir le recouvrement des
fenêtres.

- **0 victoire Yang-Zhang, 0 victoire close-to-close, 26 non concluants** sur 26
  symboles ; p médiane **0,597**.
- Biais signé moyen — `mean(estimateur − réalisé)` : **YZ +0,000848**,
  **c2c +0,014883**. Yang-Zhang est environ 18 fois moins biaisé.

Les deux mesures ne disent pas la même chose et ne se remplacent pas : le DM
mesure la **précision** (l'erreur quadratique), le biais mesure le **décalage
systématique**. Yang-Zhang gagne sur le second sans gagner sur le premier — un
écart qu'un rapport ne citant que le DM effacerait, et qu'un rapport ne citant
que le biais surinterpréterait (cf #10938 / #10956 : `loss_fn="linear"` est un
contrôle de biais, jamais la jambe de précision d'un verdict).

Le DM ne dit **rien** de la stratégie. Il tranche la claim (b) de l'article, et
rien d'autre : l'estimateur de volatilité est le seul des trois leviers qui soit
une **prévision** au sens propre, donc le seul auquel un DM s'applique
honnêtement.

## Portée — ce que ce module ne teste pas

L'article backteste des **futures de matières premières** sur **janvier 2018 →
septembre 2019**, soit 20 mois, et y rapporte Sharpe 0,198 pour TSMOM-CF contre
−0,746 pour le TSMOM de base et 0,46 pour SPY sur la même fenêtre. Notre panier
anti-biais mêle actions, obligations, matières premières, cryptos et l'indice VIX
(qui ne se négocie pas tel quel), sur d'autres périodes.

Un NO BEATS ici ne réfute donc pas l'article. Il dit que les trois corrections ne
suffisent pas à rendre le TSMOM compétitif sur notre univers.

Le niveau de la barre dépend beaucoup des fenêtres de test. Sur des fenêtres qui
commencent plus tôt (début 2015, sans la chauffe de douze mois des signaux), le
même buy-and-hold rend un Sharpe de 1,39 au lieu de 0,32. Un Sharpe de ce rapport
ne se compare qu'à un Sharpe mesuré sur les mêmes dates.

À noter que l'article, dans sa propre fenêtre, ne bat pas non plus son benchmark :
0,198 contre 0,46 pour SPY.

## Ce que les graines perturbent

Une graine tire une **vue du problème**, et la même vue (mêmes actifs, mêmes dates)
sert au modèle et à sa baseline, pour une comparaison appariée :

- un sous-panier de 80 % des symboles, sans remise ;
- un décalage d'origine de 0 à 40 jours de bourse — qui décale aussi la **grille de
  rebalancement**, donc la date d'entrée.

C'est ce qui rend le σ inter-graines du gate mesurable.

## Différences avec `L1_tsmom.py`

La configuration A reprend les trois choix de L1, mais n'en reproduit pas les
chiffres (L1 à 252 jours : Sharpe net 0,80, voir [L1_tsmom.md](L1_tsmom.md)). Trois
différences, dont les parts respectives ne sont pas mesurées ici :

- L1b borne chaque position à [−1, +1] ; L1 borne seulement le facteur de
  volatilité, à [0,1 ; 3] ;
- L1b inclut le VIX dans le panier, L1 non ;
- L1b écarte la période de chauffe des signaux avant de découper les folds ; L1 ne
  l'écarte pas, et ses fenêtres de test ne tombent donc pas aux mêmes dates.

## Reproduction

```bash
# depuis la racine du dépôt : construire le panier sur la période publiée
python scripts/datasets/build_panier_anti_bias.py --start 2015-01-01 --end 2026-05-23

cd MyIA.AI.Notebooks/QuantConnect/ML-Training-Pipeline/scripts

# tests
python -m pytest tests/test_l1b_tsmom_cf.py tests/test_l1b_calendrier.py -q

# ablation à la fréquence de l'article (défaut)
python L1b_tsmom_cf.py --seeds 0 1 7 42 99

# sensibilité à la fréquence de L1_tsmom.py
python L1b_tsmom_cf.py --seeds 0 1 7 42 99 --rebalance 1 \
    --output ../checkpoints/l1b_tsmom_cf/l1b_results_daily.json
```

Exécution du 2026-12-22. Sorties dans `checkpoints/l1b_tsmom_cf/` (répertoire
gitignoré — les nombres de cette page sont donc la trace committée de la mesure).

## Script

`scripts/L1b_tsmom_cf.py` · tests `scripts/tests/test_l1b_tsmom_cf.py` et
`scripts/tests/test_l1b_calendrier.py`
