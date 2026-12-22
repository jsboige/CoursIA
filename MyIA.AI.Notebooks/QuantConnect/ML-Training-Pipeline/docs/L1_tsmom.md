# L1 — TSMOM, référence multi-actifs (panier anti-biais, 25 symboles)

[English](L1_tsmom.en.md)

## Verdict : NO BEATS

Momentum temporel (Moskowitz, Ooi et Pedersen, 2012) sur le panier anti-biais de 25 symboles,
sans FAANG ni Mag7. **Aucun horizon ne bat le buy-and-hold équipondéré.**

## Méthode

- **Signal** : signe du rendement passé, sur 21, 63, 126 ou 252 jours.
- **Taille des positions** : ajustée à la volatilité, cible de 15 % par an.
- **Portefeuille** : actifs à parts égales.
- **Validation** : walk-forward expansif, 5 folds, écart de 21 jours.
- **Calendrier** : jours de bourse américains (ceux où SPY a un cours). Le dernier cours connu
  est recopié, jamais avant la première cotation d'un actif (`calendar="trading"`).
- **Seeds** : chaque seed tire un sous-panier de 20 symboles (80 % de 25, sans remise) et un
  décalage du départ de 0 à 40 jours ouvrés. TSMOM et le buy-and-hold reçoivent la même vue :
  la comparaison est appariée.
- **Coûts** : proportionnels au montant réellement échangé (rotation quotidienne,
  `sum |Δposition|`). Les frais explicites sont de 5 bps pour les actions, 10 bps pour les
  cryptos et 50 bps en stress ; un terme d'impact de marché s'y ajoute. L'ancienne convention,
  un aller-retour complet par ligne qui bouge et par jour, reste affichée à titre de
  diagnostic.
- **Référence** : buy-and-hold équipondéré, Sharpe de 1,09 sur les vues des seeds.

## Résultats

Exécution du 2026-12-22, `python scripts/L1_tsmom.py --stress` (seeds 0, 1, 7 et 42).
Moyennes sur les 4 seeds. La rotation est `sum |Δposition|` par jour, sur 20 lignes.

| Horizon | Sharpe brut | Sharpe net | Net, ancienne convention | Buy-and-hold | Écart | Rotation par jour | Verdict |
|---------|-------------|------------|--------------------------|--------------|-------|-------------------|---------|
| 21 j | 0,63 | 0,09 | -4,27 | 1,09 | -1,00 | 4,00 | NO BEATS |
| 63 j | 0,35 | 0,03 | -4,84 | 1,09 | -1,06 | 2,24 | NO BEATS |
| 126 j | 0,65 | 0,41 | -4,53 | 1,09 | -0,68 | 1,69 | NO BEATS |
| 252 j | 0,99 | 0,80 | -4,35 | 1,09 | -0,28 | 1,23 | NO BEATS |
| 252 j, stress | 0,99 | -0,31 | -35,73 | 1,09 | -1,39 | 1,23 | NO BEATS |

## Ce qu'on en retient

1. **Aucun horizon ne bat le buy-and-hold.** L'écart de Sharpe net va de -0,28 à -1,06, avec
   un t-stat de -1,7 à -8,2. Le critère multi-seed (écart supérieur à 0,10, t d'au moins 2,
   3 seeds sur 4) n'est jamais atteint.
2. **Les coûts pèsent avec un rééquilibrage quotidien.** Entre brut et net, le Sharpe perd 0,54
   à 21 jours (presque tout), 0,32 à 63 jours, 0,25 à 126 jours et 0,18 à 252 jours. La
   rotation va de 1,2 à 4,0 lignes par jour, soit 6 % à 20 % du capital.
3. **L'unité de coût change la conclusion.** Facturer un aller-retour par ligne qui bouge donne
   -4,3 à -4,8 avec les mêmes positions : cette convention surestime le coût.
4. **L'horizon le plus long fait le mieux** (252 jours : 0,80 net, 0,99 brut), avec la rotation
   la plus faible.
5. **L'alignement du calendrier compte.** Les chiffres publiés auparavant utilisaient l'union
   des calendriers actions et cryptos. Depuis pandas 3, `pct_change` ne recopie plus le dernier
   cours connu : les trous de week-end rendaient indéfinie toute volatilité d'action, et seules
   les 4 cryptos étaient investies. Les fonctions `run_*` refusent maintenant un tel panier.
6. **Le régime de stress rend perdant le meilleur horizon** (252 jours : -0,31 net).

## Données

- 25 symboles : le panier anti-biais sans le VIX, absent de `panier_close_all.csv`.
- Construction : `python scripts/datasets/build_panier_anti_bias.py --start 2015-01-01
  --end 2026-05-04`. Après alignement, 2849 jours de bourse, du 2015-01-02 au 2026-05-01.
- Période de test : environ 1128 jours par seed.

## Script

`scripts/L1_tsmom.py`, qui écrit `checkpoints/l1_tsmom/L1_tsmom_results.json`.

## Conséquence pour la suite de l'échelle

TSMOM est le plancher. Un modèle ML (L2 cross-sectionnel, L3 directionnel) n'est utile que
s'il bat à la fois ce TSMOM et le buy-and-hold, dont le Sharpe de 1,09 est une barre exigeante.
