# L1b — TSMOM-CF (Baltas & Kosowski 2017), ablation à quatre configurations

Distillation de l'article QC research [#15272](https://www.quantconnect.com/research/15272/)
*« Improved momentum strategy on commodities futures »*, sous l'EPIC #11698.
Lecture analytique et verdict de différenciation : issue #14462.

## Verdict

| Instrument | Verdict |
|---|---|
| **Stratégie** (gate Sharpe, règle C) | **NO BEATS** — les quatre configurations, aux deux fréquences |
| **Estimateur de volatilité** (Diebold-Mariano) | **NON CONCLUANT** — 0 / 0 / 25 symboles, p médiane 0,625 |

Sur notre panier, aucune configuration ne fait passer le TSMOM au-dessus du
buy-and-hold : le Sharpe net reste entre 0,20 et 0,38, contre 1,10. Aucun des
trois leviers ne change cette conclusion, et la fréquence de rebalancement non
plus.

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

- **Données** : panier anti-biais sans le VIX (un indice ne s'achète pas),
  25 symboles à OHLC complet, 2015-01-02 → 2026-05-01.
- **Calendrier** : les 2 849 jours de bourse américains (ceux où SPY a un cours).
  Signaux, volatilités et rendements se calculent sur ces jours, pour tous les
  actifs : 252 séances valent douze mois et l'annualisation par √252 s'applique
  aussi aux cryptos. Le mouvement d'un week-end entre dans le rendement du jour de
  bourse suivant.
- **Évaluation** : rien n'est appris. Toutes les dates qui suivent les douze mois
  de chauffe des signaux sont donc jugées, en 5 fenêtres qui se suivent (début 2016
  au 30 avril 2026).
- **Graines** : 0, 1, 7, 42 et 99 (voir « Ce que les graines perturbent »).
- **Coûts** : proportionnels au montant échangé (`|Δposition|`). Frais explicites de
  5 bps pour les actions et 10 bps pour les cryptos, plus un terme d'impact de
  marché.
- **Référence** : buy-and-hold equal-weight, sur les mêmes actifs et les mêmes
  dates que le modèle.

## Résultats — rebalancement mensuel (la fréquence de l'article)

| config | Sharpe brut | Sharpe net | σ inter-graines | Δ vs B&H | edge | turnover/j | net (anc. conv.) | verdict |
|---|---|---|---|---|---|---|---|---|
| A `sign` + c2c + 1/N | +0,2644 | **+0,2302** | 0,0672 | −0,8717 | −9,12σ | 0,216 | +0,0735 | NO BEATS |
| B `t-stat` + c2c + 1/N | +0,2968 | **+0,2643** | 0,0804 | −0,8376 | −7,95σ | 0,172 | +0,0148 | NO BEATS |
| C `t-stat` + YZ + 1/N | +0,3433 | **+0,3068** | 0,0723 | −0,7952 | −8,01σ | 0,191 | +0,0540 | NO BEATS |
| D `t-stat` + YZ + CF | +0,2290 | **+0,2004** | 0,0920 | −0,9016 | −7,88σ | 0,226 | +0,1074 | NO BEATS |

Baseline buy-and-hold equal-weight, mêmes vues, mêmes graines :
**Sharpe 1,1020** (écart-type inter-graines 0,0680).

`net (anc. conv.)` est le **même résultat** facturé selon une convention
abandonnée : un aller-retour plein notionnel par ligne touchée, chaque jour. La
colonne reste comme diagnostic, pour que l'écart entre les deux conventions soit
**mesuré** plutôt qu'affirmé.

## Sensibilité — rebalancement journalier (la fréquence de `L1_tsmom.py`)

| config | Sharpe brut | Sharpe net | Δ vs B&H | edge | turnover/j | net (anc. conv.) |
|---|---|---|---|---|---|---|
| A | +0,4658 | **+0,3213** | −0,7807 | −5,70σ | 0,805 | −3,3373 |
| B | +0,4909 | **+0,3434** | −0,7586 | −5,72σ | 0,673 | −5,6381 |
| C | +0,5362 | **+0,3788** | −0,7232 | −5,23σ | 0,708 | −5,5812 |
| D | +0,4364 | **+0,3124** | −0,7896 | −4,67σ | 0,890 | −1,7796 |

## Trois lectures

### 1. La fréquence de rebalancement ne sauve pas la stratégie

Passer du journalier au mensuel divise le notionnel déplacé par jour par **3,7 à
3,9** (de 0,67–0,89 à 0,17–0,23). Les coûts retirent alors environ 0,03 de Sharpe,
contre 0,12 à 0,16 en journalier.

Ce gain ne se retrouve pas dans le résultat : graine par graine, le Sharpe brut
journalier dépasse le mensuel d'environ 0,2 (5 graines sur 5), et le net
journalier le dépasse de 0,07 à 0,11, un écart du même ordre que sa dispersion
(0,06 à 0,11). On ne peut pas conclure qu'une fréquence vaut mieux que l'autre
après coûts, et aucune des deux n'approche le buy-and-hold.

Le mensuel reste le réglage par défaut, parce que le TSMOM de Moskowitz (2012)
comme celui de Baltas & Kosowski (2017) sont des stratégies à rebalancement
**mensuel**.

### 2. Les leviers de l'article ne changent pas le verdict

Différence de Sharpe **net** appariée graine par graine : moyenne ± écart-type, et
nombre de graines où elle est positive.

| levier | mensuel | journalier |
|---|---|---|
| 1 — t-stat au lieu de `sign` (B−A) | +0,03 ± 0,07 (3 sur 5) | +0,02 ± 0,03 (3 sur 5) |
| 2 — Yang-Zhang au lieu de c2c (C−B) | +0,04 ± 0,03 (5 sur 5) | +0,04 ± 0,02 (5 sur 5) |
| 3 — CF au lieu de 1/N (D−C) | −0,11 ± 0,06 (0 sur 5) | −0,07 ± 0,05 (1 sur 5) |
| les trois ensemble (D−A) | −0,03 ± 0,03 (2 sur 5) | −0,01 ± 0,04 (2 sur 5) |

- **Levier 1** : l'écart est plus petit que sa dispersion. On ne peut pas conclure.
- **Levier 2** : le signe est le même pour les 5 graines, mais +0,04 reste plus
  petit que la dispersion du Sharpe entre graines (0,07 à 0,15). On ne peut pas
  en faire un gain établi.
- **Levier 3** : sur ce panier, le facteur de corrélation coûte du Sharpe en
  mensuel (environ 0,1, sur les 5 graines).
- **TSMOM-CF complet** : il ne se distingue pas de la configuration A.

Les 5 graines sont des vues du même historique (80 % des actifs, mêmes dates à
quelques semaines près) : leur dispersion sous-estime l'incertitude réelle.

### 3. Yang-Zhang est moins biaisé, pas plus précis

Test de Diebold-Mariano sur une perte de **précision** (`loss_fn="mse"`),
Yang-Zhang contre close-to-close, cible = volatilité réalisée sur les 21 jours de
bourse **suivants**, HAC à `max_lag = 20` pour couvrir le recouvrement des
fenêtres.

- **0 victoire Yang-Zhang, 0 victoire close-to-close, 25 non concluants** sur 25
  symboles ; p médiane **0,625**.
- Biais signé moyen — `mean(estimateur − réalisé)` : **YZ −0,003649**,
  **c2c +0,012638**. Yang-Zhang est environ 3,5 fois moins biaisé en valeur
  absolue, et il sous-estime là où le close-to-close surestime.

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
anti-biais mêle actions, obligations, matières premières et cryptos sur dix ans,
et son buy-and-hold rend 1,10 : la barre est bien plus haute.

Un NO BEATS ici ne réfute donc pas l'article. Il dit que les trois corrections ne
suffisent pas à rendre le TSMOM compétitif sur notre univers.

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

La configuration A reprend les trois choix de L1. En rebalancement quotidien elle
rend un Sharpe net de 0,32, contre 0,38 pour L1 à 252 jours (voir
[L1_tsmom.md](L1_tsmom.md)). Les deux calculs diffèrent encore sur deux points :

- L1b borne chaque position à [−1, +1] ; L1 borne seulement le facteur de
  volatilité, à [0,1 ; 3] ;
- L1b tire 5 graines et L1 en tire 4, chacun avec son propre tirage.

## Reproduction

```bash
# depuis la racine du dépôt : construire le panier sur la période publiée
python scripts/datasets/build_panier_anti_bias.py --start 2015-01-01 --end 2026-05-04

cd MyIA.AI.Notebooks/QuantConnect/ML-Training-Pipeline/scripts

# tests
python -m pytest tests/test_l1b_tsmom_cf.py tests/test_l1b_calendrier.py \
    tests/test_couverture_dates.py -q

# ablation à la fréquence de l'article (défaut)
python L1b_tsmom_cf.py --seeds 0 1 7 42 99

# sensibilité à la fréquence de L1_tsmom.py
python L1b_tsmom_cf.py --seeds 0 1 7 42 99 --rebalance 1 \
    --output ../checkpoints/l1b_tsmom_cf/l1b_results_daily.json
```

Exécution du 2026-12-22. Sorties dans `checkpoints/l1b_tsmom_cf/` (répertoire
gitignoré — les nombres de cette page sont donc la trace committée de la mesure).

## Script

`scripts/L1b_tsmom_cf.py` · tests `scripts/tests/test_l1b_tsmom_cf.py`,
`scripts/tests/test_l1b_calendrier.py` et `scripts/tests/test_couverture_dates.py`
