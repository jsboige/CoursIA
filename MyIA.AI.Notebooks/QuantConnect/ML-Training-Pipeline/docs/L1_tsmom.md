# L1 — TSMOM, référence multi-actifs (panier anti-biais, 25 symboles)

[English](L1_tsmom.en.md)

## Verdict : NO BEATS

Momentum temporel (Moskowitz, Ooi et Pedersen, 2012) sur le panier anti-biais de 25 symboles,
sans FAANG ni Mag7. **Aucun horizon ne bat le buy-and-hold équipondéré.**

## Méthode

- **Signal** : signe du rendement passé, sur 21, 63, 126 ou 252 jours.
- **Taille des positions** : ajustée à la volatilité, cible de 15 % par an.
- **Portefeuille** : actifs à parts égales. Le VIX, un indice qui ne s'achète pas, est exclu.
- **Évaluation** : rien n'est appris. Toutes les dates qui suivent les 252 jours de chauffe des
  signaux sont donc jugées, en 5 fenêtres qui se suivent (début 2016 au 30 avril 2026). Le
  reste de la division, 4 jours au plus, est écarté juste après la chauffe.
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
- **Référence** : buy-and-hold équipondéré, Sharpe de 1,13 sur les vues des seeds.

## Résultats

Exécution du 2026-12-22, `python scripts/L1_tsmom.py --stress` (seeds 0, 1, 7 et 42).
Moyennes sur les 4 seeds. La rotation est `sum |Δposition|` par jour, sur 20 actifs.

| Horizon | Sharpe brut | Sharpe net | Net, ancienne convention | Buy-and-hold | Écart | Rotation par jour | Verdict |
|---------|-------------|------------|--------------------------|--------------|-------|-------------------|---------|
| 21 j | 0,44 | -0,15 | -5,09 | 1,13 | -1,28 | 3,87 | NO BEATS |
| 63 j | 0,31 | -0,03 | -5,30 | 1,13 | -1,16 | 2,18 | NO BEATS |
| 126 j | 0,49 | 0,25 | -5,07 | 1,13 | -0,89 | 1,58 | NO BEATS |
| 252 j | 0,55 | 0,38 | -5,12 | 1,13 | -0,75 | 1,10 | NO BEATS |
| 252 j, stress | 0,55 | -0,67 | -38,57 | 1,13 | -1,80 | 1,10 | NO BEATS |

## Ce qu'on en retient

1. **Aucun horizon ne bat le buy-and-hold.** L'écart de Sharpe net va de -0,75 à -1,28, avec
   un t-stat de -8,2 à -22,0. Aucune seed ne dépasse le buy-and-hold.
2. **Les coûts pèsent avec un rééquilibrage quotidien.** Entre brut et net, le Sharpe perd 0,59
   à 21 jours, 0,34 à 63 jours, 0,24 à 126 jours et 0,17 à 252 jours. La rotation va de 1,1 à
   3,9 positions par jour, soit 5 % à 19 % du capital.
3. **L'unité de coût change l'ordre de grandeur.** Facturer un aller-retour par ligne qui bouge
   donne -5,1 à -5,3 avec les mêmes positions : cette convention surestime le coût.
4. **L'horizon le plus long fait le mieux sur cet historique** (252 jours : 0,38 net). Seed par
   seed, l'écart apparié est de +0,14 entre 252 et 126 jours (écart-type 0,08), +0,27 entre 126
   et 63 jours (0,04) et +0,12 entre 63 et 21 jours (0,06), positif pour les 4 seeds à chaque
   fois. Les seeds sont des vues du même historique, pas des périodes indépendantes : ce
   classement ne vaut pas preuve.
5. **Le régime de stress rend perdant le meilleur horizon** (252 jours : -0,67 net).

## Données

- 25 symboles : le panier anti-biais sans le VIX (`NON_TRADABLE_SYMBOLS` dans
  `panier_loader.py`).
- Construction : `python scripts/datasets/build_panier_anti_bias.py --start 2015-01-01
  --end 2026-05-04`. Après alignement, 2849 jours de bourse, du 2015-01-02 au 2026-05-01.
- Période de test : de 2555 à 2585 jours selon la seed.
- Le panier mêle actions et cryptos : sur l'union de leurs calendriers, les trous de week-end
  rendent indéfinie toute volatilité d'action (pandas 3). Les fonctions `run_*` refusent un tel
  panier.

## Script

`scripts/L1_tsmom.py`, qui écrit `checkpoints/l1_tsmom/L1_tsmom_results.json`.

## Conséquence pour la suite de l'échelle

TSMOM est le plancher. Un modèle ML (L2 cross-sectionnel, L3 directionnel) n'est utile que
s'il bat à la fois ce TSMOM et le buy-and-hold, dont le Sharpe de 1,13 est une barre exigeante.
