# EMA-Cross-Stocks — faut-il suivre la tendance ou garder les titres ?

[↑ Projets QuantConnect](../README.md) · [Programme LEAN](main.py) · [Carnet de recherche](quantbook.ipynb) · [Version Alpha](../EMA-Cross-Alpha/README.md)

Sur cinq actions, deux seulement montent assez vite pour que leur moyenne récente dépasse leur moyenne de long terme. Le portefeuille leur réserve 47,5 % chacune. Le lendemain, les moyennes sont toujours dans le même ordre. Faut-il attendre un nouveau croisement pour rester investi ?

Cette version « algorithm manual » écrit le signal dans `on_data`. Elle se distingue d'EMA-Cross-Alpha, qui expose le même signal EMA20/50 par le framework QuantConnect Alpha Model.

La règle pose chaque jour la même question à chaque titre. Cette simplicité permet de séparer deux décisions souvent confondues dans une simulation. **Quand détenir une action ? Et comment savait-on, au début de la période, quelles actions surveiller ?**

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture). [Refaites le calcul d’une journée](#objectif--passer-des-moyennes-aux-ordres), puis [observez une hausse isolée](#fichiers--dater-le-premier-gain). Pour juger la stratégie sur plusieurs années, commencez par [changer la liste des titres](#résultats--choisir-les-titres-avec-les-informations-de-lépoque). Les données d’exécution permettent ensuite de retrouver les ordres partis à minuit.

## Objectif — passer des moyennes aux ordres

Une moyenne mobile exponentielle (EMA) donne plus de poids aux cours récents. Celle de période 20 réagit plus vite que celle de période 50. Pour chaque titre dont les indicateurs sont prêts et le cours disponible, [`on_data`](main.py) retient la condition stricte **EMA20 > EMA50**. Tant qu’elle reste vraie, le titre reste admissible. L’égalité suffit à demander la vente d’une position détenue.

Prenons la liste fixe AAPL, MSFT, GOOGL, AMZN et NVDA. Si AAPL et MSFT seuls passent le filtre, ils se partagent les 95 % du capital prévus pour les actions. Une ligne AAPL déjà à 44 % reste en place. Il lui manque 3,5 points pour atteindre 47,5 %, et le programme ne demande un ajustement que si l’écart dépasse cinq points. Si les deux titres sortent à leur tour sans remplaçant, le portefeuille revient en liquidités.

**À minuit, que sait-on des prix ?** Un avis de dividende ou de division peut arriver seul. L’ancien programme voyait alors une liste vide, demandait la liquidation des positions et marquait la journée comme traitée. Lorsque les cours arrivaient enfin, la séance était perdue. Désormais, le programme attend une barre de cotation d’au moins un membre de l’univers avant de réserver la décision du jour.

## Fichiers — dater le premier gain

Dans [QuantBook](quantbook.ipynb), examiner d’abord la table des cours. Des cinq actions demandées, la sortie conserve AAPL et GOOGL sur 4 024 dates du 4 janvier 2010 au 31 décembre 2025. Les valeurs suivantes proviennent des cellules enregistrées.

| Essai du carnet | Sharpe | Croissance annualisée | Pire baisse |
|---|---:|---:|---:|
| EMA20/50, parts égales | 0,886 | 18,6 % | −21,6 % |
| EMA10/40, parts égales | 1,064 | 21,1 % | −18,3 % |
| EMA20/60, parts égales | 0,892 | 19,0 % | −19,0 % |
| Pondération par la progression des cours | 0,931 | 19,8 % | −21,4 % |
| SPY détenu | 0,454 | 9,6 % | −33,7 % |

Dans `backtest_ema_cross_stocks`, la durée d’initialisation dépend du nombre de colonnes, soit deux ici. Le calcul du témoin SPY écarte 50 observations. Aligner les premières dates avant de comparer les rendements. Le carnet calcule son Sharpe en retranchant 3 % à la croissance annualisée puis en divisant par la volatilité.

Pour isoler l’effet du calendrier, prendre deux cours constants à 100 pendant 201 séances. L’un monte à 110 et y reste. Sa moyenne rapide passe au-dessus de la lente. Le carnet sélectionne aussitôt cette action et lui attribue la hausse qui vient de produire le signal. Avec 95 % investis, la valeur passe de 1 à 1,095. Décaler les deux moyennes d’une séance avant de les transmettre à la fonction suffit à ramener la valeur finale à 1 dans cet exemple.

## Résultats — choisir les titres avec les informations de l’époque

La liste fixe a été choisie en connaissant la hausse des titres sur 2015–2024. Avancer le début du test à 2005 laisse intacte cette connaissance du futur. La candidate de la mesure hors échantillon #20258 est `universe=pit`, `mode=ema` : le programme reconstitue chaque mois la liste des plus grandes capitalisations connues à la date du choix. Ses références sont SPY détenu sans frais et `pit-hold`. Dans les deux univers, le mode `hold` garde la règle de répartition et la marge de cinq points, tout en levant la condition sur les moyennes.

Le test couvre le 1ᵉʳ janvier 2005 au 30 juin 2026. La période de présentation, 2015–2024, constitue l’échantillon (éch.). Le hors échantillon (HE) réunit 2005–2014 et le 2 janvier 2025 au 30 juin 2026. Les Sharpe sont calculés à taux nul. Le CAGR mesure la croissance annualisée et le Max DD la pire baisse depuis un sommet.

| Configuration | Sharpe HE | CAGR HE | Max DD HE | Sharpe éch. | CAGR éch. | Max DD éch. |
|---|---:|---:|---:|---:|---:|---:|
| `fixed-ema` (la stratégie publiée) | 0.92 | 20.4 % | −48.2 % | 1.32 | 34.6 % | −36.4 % |
| `fixed-hold` | 0.86 | 20.1 % | −62.3 % | 1.32 | 34.8 % | −39.0 % |
| `pit-ema` (candidate) | 0.33 | 4.0 % | −36.4 % | 0.85 | 17.7 % | −42.7 % |
| `pit-hold` | 0.45 | 6.5 % | −38.9 % | 0.94 | 21.1 % | −37.3 % |
| SPY détenu | 0.54 | 9.1 % | −55.2 % | 0.78 | 13.0 % | −33.7 % |

**`NO BEATS`.** Sur les titres que l’on pouvait sélectionner à l’époque, le Sharpe hors échantillon passe de 0,45 sans filtre à 0,33 avec filtre, contre 0,54 pour SPY. L’écart est négatif sur les trois sous-périodes. À liste fixe, le filtre atténue la pire baisse hors échantillon, de −62,3 % à −48,2 %, au prix d’environ dix-huit fois plus d’ordres. Son avantage en Sharpe reste incertain.

<details>
<summary>Distinguer la contribution du signal de celle du choix des titres</summary>

La comparaison principale porte sur `pit-ema` face à SPY détenu sans frais et à `pit-hold`. Elle annualise les rendements sur 252 séances et utilise un bootstrap circulaire par blocs de 21 séances, avec 10 000 tirages, graine 18921 et correction de Holm sur les deux références.

| Candidate `pit-ema` contre | Écart de Sharpe HE | IC 95 % | p de Holm | 2005-2009 | 2010-2014 | 2025-2026 S1 |
|---|---:|---:|---:|---:|---:|---:|
| SPY détenu | −0.21 | [−0.70 à 0.24] | 1.00 | −0.11 | −0.26 | −0.95 |
| `pit-hold` | −0.12 | [−0.42 à 0.17] | 1.00 | −0.01 | −0.17 | −0.65 |

La simulation à frais doublés exigeait une valeur de p inférieure à 0,05 contre les deux témoins. Elle n’a pas été lancée. Les comparaisons suivantes sont descriptives.

| Écart de Sharpe | HE (p unilatéral) | Échantillon (p unilatéral) |
|---|---:|---:|
| `fixed-ema` − `fixed-hold` pour mesurer l’apport du signal EMA à univers fixe | +0.06 (0.40) | −0.00 (0.50) |
| `fixed-hold` − `pit-hold` pour estimer l’effet du choix rétrospectif des titres | +0.41 (0.019) | +0.37 (0.001) |
| `fixed-ema` − SPY | +0.38 (0.087) | +0.53 (0.013) |
| `pit-ema` − SPY | −0.21 (0.82) | +0.07 (0.40) |

L’écart entre les deux paniers détenus sans filtre se concentre en 2005–2009 (+0,85), puis vaut −0,01 en 2010–2014 et +0,05 en 2025–2026. En 261 revues mensuelles, 18 titres distincts ont intégré la sélection datée. Avec les EMA, le portefeuille fixe détient en moyenne 3,4 titres et le panier daté 3,1. Ils passent respectivement 459 et 412 séances en liquidités.

Avant correction du calendrier, `pit-ema` cédait 0,13 à SPY et 0,07 à `pit-hold` avec une valeur de p corrigée de 1,00. Les traces historiques sont conservées hors dépôt dans `QC-traces/20258-ema-cross-stocks/`.

</details>

## Exécution — reproduire les deux comparaisons

Depuis la racine du dépôt, avec [LEAN et les données locales](../../GETTING-STARTED.md), lancer la version à liste fixe.

```bash
lean backtest "MyIA.AI.Notebooks/QuantConnect/projects/EMA-Cross-Stocks"
```

Le programme part de 100 000, prend SPY pour référence et initialise les indicateurs sur 60 séances. Le mode `pit` exige aussi les données fondamentales historiques. À l’arrivée d’un nouveau titre, le programme initialise ses deux moyennes. Quand un titre quitte l’univers, il demande sa liquidation.

Le modèle `ibkr` est un compte sur marge. `brokerage=none` ne fixe pas les frais à zéro : il laisse le modèle de courtage et donc les frais par défaut de LEAN.

| Paramètre | Défaut | Expérience |
|---|---|---|
| `start`, `end` | `2015-01-01`, `2024-12-31` | Fixer les mêmes bornes pour les quatre couples univers et signal. |
| `universe`, `top_n` | `fixed`, `5` | En mode `pit`, classer les actions principales par capitalisation positive, hors certificats de dépôt, avec un prix supérieur à 5. |
| `mode` | `ema` | Passer à `hold` pour isoler l’effet du filtre. |
| `brokerage`, `fee_mult` | `ibkr`, `1` | Modèle sur marge et multiplicateur de frais. `none` laisse le modèle par défaut de LEAN. |
| `trace` | `0` | Avec `1`, comparer le portefeuille et SPY sur le graphique `shadow`, au format de la ligue #19821. |

Vérifier le projet avant toute reproduction distante. La mesure d’août identifie le projet `28789946`, tandis que [la configuration locale](config.json) nomme `Framework-EMA-Cross-Stocks` et indique `31244059`.

<details>
<summary>Retrouver les ordres de minuit et les trois simulations QC sur 2015–2024</summary>

### Défaut corrigé : la tranche de minuit (#20258)

Sur 2 516 séances, 442 des 1 423 ordres de la simulation initiale d’octobre partent à minuit, sur 111 jours. Avec le contrôle de cotation, aucun ordre ne part à minuit et les frais sont divisés par 2,2. Ici le Sharpe QC déduit un taux sans risque.

| Métrique | 2026-08-06, code d'origine | 2026-10-10, code d'origine | 2026-10-10, code corrigé |
|----------|---------------------------:|---------------------------:|-------------------------:|
| Sharpe QC | 0.991 | 0.986 | **1.124** |
| CAGR | 29.230% | 29.070% | **34.664%** |
| Pire baisse | 35.700% | 36.500% | **36.400%** |
| Profit net | 1201.476% | 1185.505% | **1865.414%** |
| PSR | 33.664% | 33.155% | **48.530%** |
| Ordres | 1424 | 1423 | **615** |

| Mesure | Projet | Identifiant |
|---|---|---|
| Août, programme initial | `28789946` | `ecfe78ddcf385d2ba795bcb88644e607` |
| Octobre, même programme | `37623161` | `78998fb5cc899a59b06e6a9db99473f7` |
| Octobre, calendrier corrigé | `37623163` | `8b783209c602dd864eca3524532c7881` |

Les paramètres de mesure laissés à leurs valeurs par défaut ont reproduit les 1 423 ordres et les statistiques QC avant la correction. La légère différence entre août et octobre s’observe déjà à code identique.

</details>

## Références

Le carnet de recherche `quantbook.ipynb` étudie les périodes EMA et l'allocation sur le panier des cinq actions. La [version anglaise](README.en.md) conserve un état antérieur du projet, non mis à jour.

Pour suivre la même condition jusqu’à un constructeur qui répartit tout le capital, passer à [EMA-Cross-Alpha](../EMA-Cross-Alpha/README.md). Pour retrouver les règles de moyenne mobile dans leur contexte historique, voir *Simple Technical Trading Rules and the Stochastic Properties of Stock Returns* (1992). La [version anglaise](README.en.md) conserve un état antérieur du projet.
