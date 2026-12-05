# M20 — Pré-inscription ML : six poches ETF sous le canari de Keller et Keuning

**Pré-inscription avant tout calcul** (protocole #18907 ; barème §C de
`pr-review-discipline.md`). Ce document gèle l'expérience : aucun paramètre ci-dessous
ne sera réglé sur les mesures. Candidate d'ombre de référence : la rotation sous
canari de #29376, règle gelée, point d'entrée
`scripts/shadow_canary_rotation.py:canary_rotation`.

## Question

Sur les six poches UCITS en euros, un modèle de prévision préd-il mieux le
rendement du mois suivant que le signal de momentum 13612W
(`12·r1 + 4·r3 + 2·r6 + r12`, sans mois sauté) et que la persistance ?

**Hypothèse H1** : DLinear (standard de la famille, ~22 paramètres) réduit la MSE
de prévision du rendement mensuel des six poches, contre le momentum 13612W **et**
contre la persistance.

**Attente a priori honnête** : la famille a mesuré **NO BEATS hors biais** sur le
terrain ETF quotidien en euros (M4, #12695 : toutes les cellules négatives hors biais ;
M15 réfuté 3/3). L'attente a priori est donc **INCONCLUSIVE ou NO BEATS**. Un BEATS
sur une graine seule est un signal d'alerte, pas un verdict (§C : conjonction
2σ + DM).

## Design gelé

| Élément | Valeur fixée |
|---|---|
| Univers | les six poches de #28992, dans le même ordre : `MMS.PA`, `EVAE.PA`, `EQUA.PA`, `EGRO.PA`, `PAEEM.PA`, `PTPXE.PA` |
| Données | clôtures journalières Yahoo, ajustées des dividendes (`auto_adjust=True`) ; calendrier = séances communes aux six poches (intersection) |
| Cible | rendement mensuel entre la dernière séance du mois t-1 et la dernière séance du mois t (horizon mensuel = horizon de décision de la rotation) |
| Candidat | DLinear `seq_len=22 → horizon`, standard de la famille (M4) ; un modèle par (poche, fold, graine) ; normalisation et sélection du meilleur epoch sur le train uniquement |
| Baselines | le momentum 13612W de #29376 — le signal gelé à battre — et la persistance (rendement du mois précédent) |
| Walk-forward | 5 folds expanding sur les fins de mois, de la première fin de mois portant 13 mois d'historique commun (mesure rétrospective de #29376 : première rotation possible fin février 2025) à la dernière fin de mois strictement antérieure à la date d'exécution de la mesure. La fenêtre n'est pas sélectionnable |
| Graines | 0, 1, 7, 42, 99 (5 graines) |
| DM | `scripts/dm_test.py`, HAC Newey-West + correction HLN, `loss_fn="mse"`, jointure sur dates d'origine communes avec validation de la cible partagée (fail-closed sur écart, #18190) |
| Conjonction §C | edge de MSE ≥ 2σ cross-seed **et** `dm_p_median < 0,050` ; jambe recentrée (erreurs recentrées, hors biais, #12684/#11010) et rapport de biais signé |
| Placebo | DLinear sur des caractéristiques décalées de 3 mois (signal périmé) : s'il bat les baselines, le verdict est **VOIDE_FUITE** (M5, #19725) et l'expérience est vidée |
| Verdict cluster | sign-test binomial exact unilatéral sur les six poches, par baseline |

## Portée — ce que cette mesure ne claimera pas

- **Couche prévision uniquement.** Leçon M5 (#19725, VOIDE_FUITE) : un edge de
  prévision ne se convertit pas en valeur de stratégie. Aucun claim de stratégie
  (Sharpe, P&L, frais) ne découlera de cette mesure.
- La seule voie de verdict stratégie du canari reste l'ombre de #29376 : douze
  mois hors échantillon, `BEATS` au bootstrap par blocs sur les rendements nets
  journaliers.
- Le momentum 13612W est ici une **baseline de prévision**, pas une stratégie : il
  est noté en MSE du rendement mensuel, pas au Sharpe net de la rotation.

## Aucun réglage a posteriori

Les valeurs ci-dessus (`seq_len`, folds, graines, seuils, placebo, univers) sont
gelées dans ce document. Tout changement crée une **nouvelle** pré-inscription,
avec un nouveau document ; l'ancienne n'est pas réouverte.

## Étapes

1. Cette pré-inscription — avant tout calcul (cette PR).
2. Implémentation : harnais dans `scripts/` avec ses tests sans réseau, puis la
   mesure (PR à suivre, verdict dans son body + entrée `REGISTRY.md` ; les séries
   > 512 Ko restent hors dépôt, #15890).

See #18923
See #19725
See #28992
See #29376
