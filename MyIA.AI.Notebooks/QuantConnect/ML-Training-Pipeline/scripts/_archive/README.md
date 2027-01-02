# scripts/_archive — scripts d'expériences remplacés

[↑ ML-Training-Pipeline](../../README.md) · [Synthèse des verdicts](../../docs/RECAP_KEEPERS_V2.md) · [Panier de données](../../../datasets/panier/README.md)

Consolidation #1409 (2026-06-12). Chaque fichier archivé porte un en-tête avec la date, le
successeur, l'endroit où le verdict est écrit et une table qui suit chaque fonction de l'ancien
script : son équivalent dans le successeur, numéro de ligne compris, ou la raison de son abandon.
Archiver ne remplace pas consolider : la table est la preuve que rien n'a été perdu.

## Registre

`NO BEATS` veut dire que l'expérience n'a pas atteint le critère de supériorité fixé d'avance.

| Script | Verdict | Remplacé par | Où le verdict est écrit |
|--------|---------|--------------|-------------------------|
| [`s2_vol_ensemble_dm.py`](s2_vol_ensemble_dm.py) | NO BEATS (0/84 combinaisons) | [`s2_v2_vol_ensemble_dm.py`](../s2_v2_vol_ensemble_dm.py) | `results/s2_vol_ensemble_dm/verdict.md`, [synthèse](../../docs/RECAP_KEEPERS_V2.md) |
| [`s2_gsp_cross_asset_vol.py`](s2_gsp_cross_asset_vol.py) | NO BEATS (MSE -12 %, aucun gain de Sharpe) | aucun, piste fermée | [synthèse](../../docs/RECAP_KEEPERS_V2.md) |
| [`s4_inverse_vol_ridge.py`](s4_inverse_vol_ridge.py) | NO BEATS (+0,022, perte maximale de 82,4 %) | [`s4_inverse_vol_ridge_v2.py`](../s4_inverse_vol_ridge_v2.py) (retenu, +0,325) | [synthèse](../../docs/RECAP_KEEPERS_V2.md) |
| [`l1_tsmom_baseline.py`](l1_tsmom_baseline.py) | NO BEATS (essai local du 2026-05-23) | [`L1_tsmom.py`](../L1_tsmom.py) (PR #1730) | PR #1574 et [fiche L1](../../docs/L1_tsmom.md) (essai du successeur) |
| [`l2_cross_sectional_momentum.py`](l2_cross_sectional_momentum.py) | NO BEATS (essai local du 2026-05-23) | [`L2_dual_momentum.py`](../L2_dual_momentum.py) (PR #1730) | PR #1575 et [fiche L2](../../docs/L2_dual_momentum.md) (essai du successeur) |
| [`l3_regime_trend.py`](l3_regime_trend.py) | NO BEATS (essai local du 2026-05-23) | aucun, piste fermée ; l'étape L3 a été refaite avec [`s8_trend_long_horizon.py`](../s8_trend_long_horizon.py) | en-tête du script, seule trace durable (`results/` est ignoré par Git) |

Les chiffres cités dans les en-têtes sont ceux du jour de l'archivage. L1 et L2 ont été
ré-exécutés depuis : pour une valeur actuelle, lire les fiches.

## Ce que ces essais apprennent

**Une meilleure prévision ne fait pas un meilleur portefeuille.** Le filtrage sur graphe
(`s2_gsp_cross_asset_vol.py`) réduit de 12 % l'erreur de prévision de la volatilité. Une fois les
positions dimensionnées et les frais payés, le ratio de Sharpe ne progresse pas. Entre le signal
et le rendement net, il reste le choix des poids, la fréquence des ajustements et leur coût.

**La façon de compter les frais change l'ordre de grandeur.** Quand une position passe de 20 % à
21 % du portefeuille, on peut facturer le point de pourcentage échangé ou un aller-retour complet
sur la ligne. La [fiche L1](../../docs/L1_tsmom.md) calcule les deux sur les mêmes positions :

| Tendance temporelle | Sharpe brut | Net, frais sur le montant échangé | Net, aller-retour par ligne | Achat-conservation |
|---|---|---|---|---|
| 126 jours | 0,49 | 0,25 | -5,07 | 1,13 |
| 252 jours | 0,55 | 0,38 | -5,12 | 1,13 |

Le verdict ne change pas, la stratégie reste sous l'achat-conservation dans les deux cas. Mais
-5,07 ferait croire à un signal ruineux, là où il n'est que trop faible.

**Changer deux choses à la fois empêche d'attribuer le gain.** La seconde version de S4 passe de
+0,022 à +0,325, pour un seuil de +0,10. Elle ajoute le régime de marché, et elle remplace aussi
les sept cryptoactifs par des fonds cotés : l'écart ne mesure pas l'apport du régime seul.

## Critères d'archivage

Les six fichiers ont été vérifiés le 2026-06-12 :

1. un verdict NO BEATS écrit de façon durable (`docs/RECAP_KEEPERS_V2.md`, corps d'une PR
   fusionnée et table de l'échelle (aujourd'hui dans `docs/PIPELINE_DETAIL.md`), ou en-tête de l'archive quand `results/`
   était la seule trace) ;
2. aucune référence depuis `docs/*.md`, `README.md` ou `REGISTRY.md` ;
3. aucun import depuis un autre script de `scripts/` ;
4. un successeur existe, ou la piste est explicitement fermée.

Les scripts en minuscules `l1`, `l2` et `l3` (2026-05-23, PR #1472 et #1498) écrivaient dans
`results/`. Les versions finales en majuscules (2026-05-29, PR #1730) écrivent dans `checkpoints/`
et s'appuient sur les modules partagés [`panier_loader.py`](../panier_loader.py),
[`baselines.py`](../baselines.py), [`transaction_costs.py`](../transaction_costs.py) et
[`walk_forward.py`](../walk_forward.py).

Un numéro de version dans le nom ne suffit pas pour archiver :

- [`m11c_sharpe_test.py`](../m11c_sharpe_test.py) et
  [`m11g_fee_aware_kelly.py`](../m11g_fee_aware_kelly.py) sont des **modules partagés**, importés
  par plus de quinze scripts ;
- [`m11i_per_coin_attribution.py`](../m11i_per_coin_attribution.py) et
  [`m12_per_coin_attribution.py`](../m12_per_coin_attribution.py) sont tous deux cités par la
  documentation ;
- [`s7_composite.py`](../s7_composite.py) est importé par
  [`L5_vol_targeted_composite.py`](../L5_vol_targeted_composite.py).

Ces fichiers sont gardés pour pouvoir refaire l'analyse de leur verdict, et pour cela seulement.
Ne pas les importer ni les étendre dans un nouveau travail. La
[convention d'archivage](../../../../../docs/reference/_archive-convention.md) du dépôt dit quelles
preuves conserver.
