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
- Le VIX, un indice qui ne s'achète pas, est exclu.
- Rien n'est appris : toutes les dates qui suivent les 252 jours de chauffe des signaux sont
  jugées, en 5 fenêtres qui se suivent (janvier 2016 au 30 avril 2026, 2595 jours). 4 seeds
  (0, 1, 7 et 42).
- Coûts : à chaque rééquilibrage qui modifie au moins une ligne, un coût unitaire est retiré une
  fois, sur tout le portefeuille. C'est la moyenne des coûts des lignes modifiées : 5 bps de
  frais pour les actions et ETF, 10 bps pour les cryptos, plus l'impact de marché.

## Résultats

Exécution du 2026-12-22, `python scripts/L2_dual_momentum.py`. Données : panier anti-biais sans
le VIX (25 symboles), construit du 2015-01-01 au 2026-05-04 et aligné sur les jours de bourse
américains (2015-01-02 au 2026-05-01).

| Stratégie | Horizon | Sharpe brut | Sharpe net | Buy-and-hold | Écart | Lignes modifiées | Verdict |
|-----------|---------|-------------|------------|--------------|-------|------------------|---------|
| Cross-sectionnel | 63 j | 0,807 | 0,779 | 1,142 | -0,363 | 543 | NO BEATS |
| Cross-sectionnel | 126 j | 0,769 | 0,746 | 1,142 | -0,396 | 405 | NO BEATS |
| Cross-sectionnel | 252 j | 0,848 | 0,828 | 1,142 | -0,314 | 275 | NO BEATS |
| Dual momentum | 63 j | 0,784 | 0,756 | 1,142 | -0,386 | 542 | NO BEATS |
| Dual momentum | 126 j | 0,765 | 0,742 | 1,142 | -0,400 | 400 | NO BEATS |
| Dual momentum | 252 j | 0,835 | 0,814 | 1,142 | -0,328 | 285 | NO BEATS |

## Comparaison avec L1 TSMOM

| | L1 TSMOM (252 j) | L2 cross-sectionnel (252 j) |
|---|---|---|
| Sharpe net | 0,38 | 0,83 |
| Buy-and-hold de la même exécution | 1,13 | 1,14 |
| Positions | achat ou vente, ajustées à la volatilité | achat seul, 5 actifs à parts égales |
| Rééquilibrage | quotidien | mensuel |
| Coûts | montant réellement échangé | un coût unitaire sur tout le portefeuille par rééquilibrage |
| Seeds | sous-panier et décalage tirés au hasard | 4 calculs identiques, rien n'est tiré |

On ne peut pas attribuer l'écart entre les deux Sharpe nets à la fréquence de rééquilibrage :
presque tout diffère. Les « lignes modifiées » comptent des ordres, pas des montants échangés.

## Ce qu'on en retient

1. **Le filtre absolu ne change presque rien ici** : à horizon égal, le dual momentum reste
   0,004 à 0,023 de Sharpe sous le cross-sectionnel.
2. **Les horizons ne se départagent pas** : 0,78 à 63 jours, 0,75 à 126 jours, 0,83 à 252 jours.
   Les 4 seeds donnent le même calcul, donc aucune dispersion ne dit si ces écarts de quelques
   centièmes veulent dire quelque chose.
3. **Le buy-and-hold n'est pas battu** (1,14) : les six variantes du tableau restent au
   moins 0,31 en dessous.
4. **L'effet de la fréquence de rééquilibrage n'est pas mesuré ici.** Il faudrait faire varier la
   seule fréquence, toutes choses égales par ailleurs.

## Script

`scripts/L2_dual_momentum.py`, qui écrit
`checkpoints/l2_dual_momentum/L2_dual_momentum_results.json`.
