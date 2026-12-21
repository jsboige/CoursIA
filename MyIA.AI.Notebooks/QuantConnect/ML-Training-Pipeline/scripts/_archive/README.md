# Archives des expériences de marché — que reste-t-il d’une piste écartée ?

[↑ Apprentissage sur les marchés](../../README.md) · [Comparer les expériences](../../docs/RECAP_KEEPERS_V2.md) · [Retrouver les données](../../../datasets/panier/README.md)

La prévision de volatilité s’améliore. Le portefeuille, lui, ne fait pas mieux que sa référence. Où s’est perdu le bénéfice de la prévision ? Entre le signal et le rendement net, il a fallu choisir des poids, modifier les positions et payer les transactions. Chacune de ces opérations peut changer la réponse.

Les scripts de cette archive gardent la trace de ces essais. Leur verdict commun, `NO BEATS`, signifie que **l’expérience n’a pas satisfait son critère de supériorité**. Pour le comprendre, il faut retrouver le critère, la référence et la version du programme qui a produit le chiffre.

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture). Pour suivre un exemple chiffré, lisez [les deux calculs de frais](#une-même-tendance-deux-calculs-de-frais). Pour retrouver un script, partez du registre. Les fichiers de la première colonne se consultent comme des pièces historiques. Pour une nouvelle étude, utilisez les successeurs indiqués ou les modules partagés.

## Registre

| Script archivé | Verdict et date d’archivage | Successeur ou motif d’arrêt | Trace du verdict |
|---|---|---|---|
| [s2_vol_ensemble_dm.py](s2_vol_ensemble_dm.py) | NO BEATS le 2026-06-12, aucune des 84 combinaisons retenue | [Seconde version de l’ensemble](../s2_v2_vol_ensemble_dm.py), pondération par actif et horizon | [Synthèse S2](../../docs/RECAP_KEEPERS_V2.md) et en-tête du script |
| [s2_gsp_cross_asset_vol.py](s2_gsp_cross_asset_vol.py) | NO BEATS le 2026-06-12, erreur quadratique moyenne réduite de 12 % | Piste arrêtée. Le filtrage sur graphe n’améliore pas le ratio de Sharpe après dimensionnement et frais. | [Synthèse du filtrage entre actifs](../../docs/RECAP_KEEPERS_V2.md) |
| [s4_inverse_vol_ridge.py](s4_inverse_vol_ridge.py) | NO BEATS le 2026-06-12, écart de Sharpe de +0,022 | [Allocation conditionnée au régime](../s4_inverse_vol_ridge_v2.py) | [Comparaison des deux expériences S4](../../docs/RECAP_KEEPERS_V2.md) |
| [l1_tsmom_baseline.py](l1_tsmom_baseline.py) | NO BEATS le 2026-06-12, essai local du 23 mai | [Tendance temporelle](../L1_tsmom.py) | [En-tête de l’essai](l1_tsmom_baseline.py) et [résultats du successeur](../../docs/L1_tsmom.md) |
| [l2_cross_sectional_momentum.py](l2_cross_sectional_momentum.py) | NO BEATS le 2026-06-12, essai local du 23 mai | [Classement transversal et double momentum](../L2_dual_momentum.py) | [En-tête de l’essai](l2_cross_sectional_momentum.py) et [résultats du successeur](../../docs/L2_dual_momentum.md) |
| [l3_regime_trend.py](l3_regime_trend.py) | NO BEATS le 2026-06-12, essai local du 23 mai | Piste arrêtée. Filtrer, redimensionner ou réorienter les positions selon le régime n’a pas permis de dépasser l’achat-conservation. | [En-tête de l’expérience](l3_regime_trend.py), seule trace durable du verdict local |

## Approfondissements — Licence et Master

### Une même tendance, deux calculs de frais

Prenez un actif dont la position passe de 20 % à 21 % du portefeuille. Un modèle de frais qui facture un aller-retour complet à chaque ligne modifiée produit un tout autre bilan qu’un calcul sur le seul montant déplacé. On peut retrouver les deux conventions en suivant la tendance temporelle, qui choisit le sens de la position d’après le rendement passé de l’actif.

À 126 jours, la sortie conservée du [carnet L1](../../QCPipeline-04-L1-TSMOM-Python.ipynb) donne un ratio de Sharpe brut de 0,810, puis un ratio net de −2,2584, contre 1,1504 pour l’achat-conservation équipondéré. La [fiche L1](../../docs/L1_tsmom.md) documente aussi une évaluation où les coûts sont proportionnels aux variations de position. Chaque tirage associe la stratégie et sa référence au même sous-panier et à la même origine temporelle. À 126 jours, le ratio net vaut alors 0,81 contre 1,09. Les protocoles diffèrent aussi par l’échantillonnage. La colonne de diagnostic de la fiche permet de comparer les conventions de frais au sein du second protocole.

Dans [L2](../../QCPipeline-05-L2-Dual-Momentum-Python.ipynb), le classement transversal à 252 jours atteint 0,9970 contre 1,1504, soit un écart de −0,1534. Ces nombres décrivent les versions étudiées dans les carnets. Les essais locaux de mai écrivaient dans `results/`, hors du suivi de versions. Le programme L1 actuel écrit dans `checkpoints/l1_tsmom/`. L2 lit `L1_tsmom_results.json` pour sa comparaison si ce fichier existe.

### Du calcul au verdict

| Famille de fonctions | Devenir | Ce qu'on y apprend |
|---|---|---|
| Chargement, mesure et validation | [Données](../panier_loader.py), [références](../baselines.py), [coûts](../transaction_costs.py) et [découpage temporel](../walk_forward.py) sont partagés. | Avant de comparer deux signaux, vérifier ce qu’ils ont vu aux mêmes dates et à quel prix ils ont changé de position. |
| `compute_tsmom_signal`, `run_cross_sectional` et `run_dual_momentum` | Les deux successeurs conservent ces calculs. Le filtre de régime et la perte maximale sortent de leur verdict principal. | Distinguer le mouvement d’un actif de sa place parmi les autres. |
| `_dm_weights` et `run_one_combo` | Le nouvel ensemble ajoute notamment un perceptron multicouche et un horizon de 22 jours. La [gestion des frais](../m11g_fee_aware_kelly.py) est mutualisée. | Dans la synthèse initiale, l’écart de −0,068 et les quatre tirages sans succès décrivent un autre regroupement des résultats que les 84 combinaisons. |
| `build_graph_laplacian`, `low_pass_graph_filter`, `graph_fourier_denoise` et `walk_forward_gsp` | Construction du graphe, filtrage, prévision et évaluation restent dans l’expérience arrêtée. | Retrouver la baisse de l’erreur de prévision sans en déduire un gain financier. |
| `inv_vol_weights` et `ridge_inv_vol_weights` | La pondération inverse à la volatilité subsiste. La régularisation passe dans `regime_conditional_weights`. La variante inverse à la variance est abandonnée. | Le premier écart de +0,022 reste inférieur au seuil de +0,10, avec une perte maximale de 82,4 %. La seconde version atteint +0,325 en changeant aussi d’univers, des cryptoactifs aux fonds. |
| `run_regime_filter`, `run_regime_scale` et `run_regime_rotate` | Les trois variantes locales de tendance par régime s’arrêtent ici. | Le nom L3 a ensuite désigné une autre expérience, la [prévision à long horizon](../s8_trend_long_horizon.py). |

Pour cette dernière expérience, la synthèse qualifie 0,61 d’inférieur à 0,55. Cette comparaison est arithmétiquement impossible. Le [carnet de tendance à long horizon](../../QCPipeline-06-L3-Trend-Python.ipynb) permet de lire directement la distribution de l’aire sous la courbe ROC. Sa médiane vaut 0,5085 et 1,3 % des combinaisons dépassent 0,55. Une valeur élevée sur une combinaison isolée laisse à établir la stabilité entre tirages et le gain net face à la référence.

### Lire la disposition des fonctions

Lors du classement du 12 juin 2026, le contrôle portait sur la conservation du verdict, l’absence d’import et de renvoi actif dans la documentation du pipeline, ainsi que l’identification d’un successeur ou d’une raison d’arrêt. Les en-têtes détaillent les transferts par fonction lorsqu’il y a eu reprise. Les anciens numéros de ligne peuvent se déplacer. Pour le filtre sur graphe, l’abandon concerne l’expérience entière.

Le numéro d’une version ne détermine donc pas son statut. [Le test du ratio de Sharpe](../m11c_sharpe_test.py) reste partagé. Les variantes d’attribution par actif [M11i](../m11i_per_coin_attribution.py) et [M12](../m12_per_coin_attribution.py) gardent leur place dans le parcours. Le [signal composite](../s7_composite.py) est importé par [l’allocation à volatilité cible](../L5_vol_targeted_composite.py). La [convention d’archivage](../../../../../docs/reference/_archive-convention.md) explicite les preuves à conserver.
