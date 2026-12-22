# L2 — Momentum cross-sectionnel et dual momentum (panier anti-biais, 25 symboles)

[English](L2_dual_momentum.en.md)

## Verdict : NO BEATS

Aucune des deux stratégies ne bat le buy-and-hold équipondéré sur le panier anti-biais de
25 symboles. Leur Sharpe net dépasse celui de L1 TSMOM, mais les deux mesures ne sont pas
faites dans les mêmes conditions (voir plus bas).

## Méthode

- **Momentum cross-sectionnel** : les actifs sont classés par rendement passé ; on achète les
  5 premiers, avec un rééquilibrage mensuel.
- **Dual momentum (Antonacci)** : la même chose, avec un filtre absolu. La part d'un actif dont
  le rendement passé est négatif va en liquidités.
- Liquidités : SHY (bons du Trésor à court terme).
- Parts égales entre les actifs retenus, sans ajustement à la volatilité.
- Jours de bourse américains seulement (`calendar="trading"`).
- Walk-forward expansif, 5 folds, écart de 21 jours, 4 seeds (0, 1, 7 et 42).
- Coûts : 5 bps pour les actions, 10 bps pour les cryptos.

## Résultats

Exécution du 2026-12-22, `python scripts/L2_dual_momentum.py`. Données : panier anti-biais sans
le VIX (25 symboles), construit du 2015-01-01 au 2026-05-04 et aligné sur les jours de bourse
américains (2015-01-02 au 2026-05-01).

| Stratégie | Horizon | Sharpe brut | Sharpe net | Buy-and-hold | Écart | Lignes modifiées | Verdict |
|-----------|---------|-------------|------------|--------------|-------|------------------|---------|
| Cross-sectionnel | 63 j | 0,887 | 0,855 | 1,163 | -0,308 | 239 | NO BEATS |
| Cross-sectionnel | 126 j | 0,892 | 0,862 | 1,163 | -0,302 | 193 | NO BEATS |
| Cross-sectionnel | 252 j | 1,134 | 1,109 | 1,163 | -0,055 | 131 | NO BEATS |
| Dual momentum | 63 j | 0,878 | 0,844 | 1,163 | -0,319 | 243 | NO BEATS |
| Dual momentum | 126 j | 0,874 | 0,843 | 1,163 | -0,321 | 195 | NO BEATS |
| Dual momentum | 252 j | 1,130 | 1,104 | 1,163 | -0,060 | 133 | NO BEATS |

## Comparaison avec L1 TSMOM

| | L1 TSMOM (252 j) | L2 cross-sectionnel (252 j) |
|---|---|---|
| Sharpe net | 0,80 | 1,11 |
| Buy-and-hold de la même exécution | 1,09 | 1,16 |
| Positions | achat ou vente, ajustées à la volatilité | achat seul, 5 lignes à parts égales |
| Rééquilibrage | quotidien | mensuel |
| Coûts | montant réellement échangé | un coût unitaire sur tout le portefeuille par rééquilibrage |
| Seeds | sous-panier et décalage tirés au hasard | 4 calculs identiques, rien n'est tiré |

On ne peut pas attribuer l'écart entre les deux Sharpe nets à la fréquence de rééquilibrage :
presque tout diffère. Les « lignes modifiées » comptent des ordres, pas des montants échangés.

## Ce qu'on en retient

1. **Le filtre absolu ne change presque rien ici** : à horizon égal, le dual momentum reste à
   moins de 0,02 de Sharpe du cross-sectionnel.
2. **L'horizon de 252 jours fait le mieux** : 1,11, contre 0,86 à 63 et 126 jours.
3. **Le buy-and-hold n'est pas battu** (1,16), même si les variantes à 252 jours s'en approchent
   à 0,06 près.
4. **L'effet de la fréquence de rééquilibrage n'est pas mesuré ici.** Il faudrait faire varier la
   seule fréquence, toutes choses égales par ailleurs.

## Script

`scripts/L2_dual_momentum.py`, qui écrit
`checkpoints/l2_dual_momentum/L2_dual_momentum_results.json`.
