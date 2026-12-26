# FamaFrench — un score trois fois plus élevé donne-t-il trois fois plus de capital ?

[↑ Projets QuantConnect](../README.md) · [Recherche locale](research.ipynb) · [Recherche QuantBook](quantbook.ipynb) · [Combinaison avec AllWeather](../Framework_Composite_FamaFrenchAllWeather/README.md)

Le premier jour du mois, deux fonds obtiennent des scores positifs. VLUE atteint 0,3 et QUAL 0,1. Les autres restent à zéro ou en dessous. Si le marché franchit aussi le filtre de tendance, **chacun des deux fonds reçoit 50 % du capital**. Avec le même classement, une règle proportionnelle leur aurait donné 75 % et 25 %.

Cette différence permet de lire tout le projet. Un signal peut servir à classer des titres, à décider lesquels conserver ou à répartir un budget. Il faut retrouver la décision que le code lui confie avant de juger l’intérêt de corriger un rendement par sa volatilité.

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture). Suivez [une rotation mensuelle](#objectif--décider-quels-fonds-conserver), puis [comparez les deux carnets](#fichiers--deux-recherches-sur-les-mêmes-facteurs). Les [simulations contre témoins](#résultats--la-rotation-face-à-deux-témoins) et le contrôle des demi-séances répondent à deux questions différentes.

## Objectif — décider quels fonds conserver

[`main.py`](main.py) suit cinq fonds négociés en bourse (ETF). Ils privilégient respectivement la valorisation (VLUE), le momentum (MTUM), la taille (SIZE), la qualité (QUAL) et la faible volatilité (USMV). Le cours de SPY sert de repère pour le marché.

Après 282 séances de préparation, le programme calcule une tendance sur environ un an en laissant de côté le mois le plus récent. La fonction `_risk_adjusted_momentum` utilise le premier cours de la fenêtre conservée et celui de rang `-21`. Elle divise leur rendement par la volatilité annualisée des variations issues des 63 derniers cours. Un historique trop court ou une volatilité nulle écartent le score.

Diviser par une volatilité strictement positive peut inverser le classement de deux fonds, tout en préservant le signe de chacun. Pour la sélection actuelle, c’est ce signe qui compte.

| État au moment de la décision | Conséquence |
|---|---|
| Moins de deux scores disponibles | La rotation s’interrompt. Le mois est déjà enregistré et le programme ne réessaie pas chaque jour. |
| Au moins deux scores et SPY inférieur ou égal à sa moyenne mobile simple sur 200 séances | Le modèle vise 100 % sur USMV. |
| SPY au-dessus de sa moyenne, aucun score positif | Même repli sur USMV. Ce fonds reste exposé aux actions. |
| SPY au-dessus de sa moyenne, au moins un score positif | Tous les fonds à score positif se partagent également le capital. Un seul peut donc recevoir 100 %. |

Chaque jour, avant la décision mensuelle, `_check_stop_losses` compare les cours des positions détenues aux prix mémorisés lors du dernier rééquilibrage. Pour un prix de référence de 100, un cours observé de 88 déclenche une demande de liquidation. Le prix d’exécution peut être différent. Le programme actualise la référence lors de la rotation, y compris pour un fonds déjà détenu. Le seuil du programme est de -12 % par position.

## Fichiers — deux recherches sur les mêmes facteurs

Les carnets explorent le nombre de fonds à retenir parmi les mieux classés. Lorsque ce nombre est fixé à l’avance, la volatilité peut modifier la sélection en déplaçant un titre de part et d’autre du dernier rang admis. C’est une différence essentielle avec le programme qui retient tous les scores positifs.

| Expérience conservée sur 2 766 séances de 2015 à 2025 | [`research.ipynb`](research.ipynb) | [`quantbook.ipynb`](quantbook.ipynb) |
|---|---|---|
| Source des prix | Cours ajustés de `yfinance` | Historique QuantBook |
| Meilleur repli dans l’essai consacré à ce choix | USMV, Sharpe de 0,552 | USMV, Sharpe de 0,459 |
| Horizon retenu à l’étape suivante | 3 mois, Sharpe de 0,566 | 12 mois, Sharpe de 0,459 |
| Nombre de facteurs avec correction de volatilité | Quatre, Sharpe de 0,596 | Trois, Sharpe de 0,466 |

Les deux explorations s’accordent sur le repli et divergent ensuite. Pour localiser la première différence, aligner les cours aux dates de décision et comparer les scores à la frontière du classement. Choisir les réglages sur ces mêmes données ne permet pas de mesurer leur efficacité future.

## Résultats — la rotation face à deux témoins

La [comparaison du 11 novembre 2026](https://github.com/jsboige/CoursIA/issues/25615), issue #25615, emploie trois modes du même algorithme, sur le projet Cloud `39232628`. Les chiffres sont lus sur des simulations terminées (`completed: true`). Les témoins détiennent SPY ou rétablissent mensuellement 60 % de SPY et 40 % de BND. Le [calcul statistique](../Paradox46Benchmarks/significance.py) part des valeurs journalières du graphique `shadow`, trace journalière dont le contrat est #18923. Il utilise un taux sans risque nul, une annualisation par la racine de 252 et une correction de Holm sur les six valeurs de p de chaque période.

### Du 1er janvier 2018 au 1er janvier 2025

Sur les 1 761 séances, la rotation obtient un Sharpe de **0,7495**, face à 0,7215 pour SPY et 0,7201 pour le 60/40.

| Contre | Écart de Sharpe | p Ledoit-Wolf | p de Holm |
|---|---|---|---|
| SPY détenu | +0.028 | 0.861 | 1.000 |
| 60/40 | +0.029 | 0.870 | 1.000 |

L’avance observée ne franchit pas le seuil prévu de 0,05 contre les deux références. La stratégie reste au-dessus de SPY. La règle classe ce cas dans `INCONCLUSIVE`.

### Du 1er janvier 2025 au 31 juillet 2026

Sur les 395 séances suivantes, les Sharpe valent **0,874** pour la stratégie, 0,972 pour SPY et 1,066 pour le 60/40.

| Contre | Écart de Sharpe | p Ledoit-Wolf | p de Holm |
|---|---|---|---|
| SPY détenu | −0.098 | 0.815 | 1.000 |
| 60/40 | −0.192 | 0.640 | 1.000 |

La stratégie se situe cette fois en dessous de SPY, d’où le verdict `NO BEATS`. La trace atteint bien le 31 juillet : la fenêtre n’est pas rognée par la coupure de fin des nœuds QC. Sur dix-neuf mois, l’incertitude reste grande et les écarts ne sont pas significatifs ; le protocole annonçait déjà une puissance statistique faible sur cette période.

<details>
<summary>Retrouver les simulations et comparer les pertes maximales</summary>

Le rapport standard QuantConnect (QC) retranche son propre taux sans risque. Le taux de croissance annuel composé est noté CAGR. Sur la première fenêtre, la pire baisse de la rotation est de 24,2 %, contre 33,6 % pour SPY et 21,7 % pour le 60/40.

| Mode | Sharpe QC | CAGR | Pire baisse | Net | Ordres | Backtest |
|---|---|---|---|---|---|---|
| strategy | 0.446 | 11.084 % | 24.2 % | +108.82 % | 249 | `7a099a68` |
| SPY détenu | 0.464 | 12.807 % | 33.6 % | +132.60 % | 1 | `5c880591` |
| 60/40 | 0.354 | 8.293 % | 21.7 % | +74.73 % | 145 | `7de755d1` |

Sur la seconde fenêtre, les trois portefeuilles conservent le même ordre de pertes maximales.

| Mode | Sharpe QC | CAGR | Pire baisse | Net | Ordres | Backtest |
|---|---|---|---|---|---|---|
| strategy | 0.406 | 12.083 % | 14.5 % | +19.75 % | 68 | `af0b87f2` |
| SPY détenu | 0.561 | 16.351 % | 18.7 % | +27.03 % | 2 | `88b38ddc` |
| 60/40 | 0.444 | 11.228 % | 11.1 % | +18.31 % | 29 | `2807bbc3` |

Le projet témoin `39232629` permet de contrôler l’ajout de la trace et des modes. En mode `strategy` sur la première période, les 249 ordres et les statistiques QC concordent au centime. La valeur finale atteint 208 821,43 dollars, soit +108,821 %, pour 575,11 dollars de frais et 4 209 471,51 dollars de volume. L’ancien relevé de zéro ordre venait de l’extraction des résultats.

</details>

## Exécution et diagnostic

Avec [LEAN configuré](../../GETTING-STARTED.md), lancer les simulations depuis la racine du dépôt. Le programme fixe un capital initial de 100 000 sur un compte sur marge avec le modèle IBKR.

```bash
lean backtest "MyIA.AI.Notebooks/QuantConnect/projects/FamaFrench"
lean backtest "MyIA.AI.Notebooks/QuantConnect/projects/FamaFrench" --parameter mode spy
lean backtest "MyIA.AI.Notebooks/QuantConnect/projects/FamaFrench" --parameter mode 6040
```

Le mode par défaut est `strategy`. Les paramètres `start_date` et `end_date` utilisent le format `AAAA-MM-JJ` et reprennent par défaut la première fenêtre. Pour comparer une autre période, appliquer les mêmes dates aux trois simulations. Les témoins se rééquilibrent trente minutes après l’ouverture de la première séance du mois. Seul `6040` souscrit à BND. Le compteur `invalid_orders` enregistre les événements de statut `CANCELED`.

<details>
<summary>Pourquoi le rééquilibrage du 3 juillet pouvait-il manquer ?</summary>

En 2017 et en 2023, le premier jour de cotation de juillet était un lundi avec clôture à 13 h, heure de New York. Une demande d’historique (`history()`) à cette clôture pouvait fournir environ 21 barres de moins que prévu (mesuré dans #20286 sur un autre projet). L’ancien calcul en demandait 257 (`lookback + 5`) et en exigeait au moins 252 (`lookback`). Avec moins de deux scores exploitables, le mois pouvait passer sans décision. Aucune ligne du journal ne montre l’historique court : la cause se déduit du code, et le retour des mois manquants avec ce seul changement la confirme.

Le programme demande désormais 514 barres et conserve les 257 dernières au maximum. Sur une séance normale, les bornes du score restent les mêmes. Le [contrôle apparié](https://github.com/jsboige/CoursIA/issues/20286#issuecomment-6115594357) compare les simulations suivantes avec frais ; son protocole est fixé avant les simulations, dans #20286.

| Fenêtre | Variante | Mois rééquilibrés | Sharpe | CAGR | Pire baisse | Ordres | Backtest |
|---|---|---|---|---|---|---|---|
| 2018-01-01 → 2025-01-01 (codée) | avant | 83 / 84 | 0.446 | 11.098 % | 24.2 % | 250 | `ae3857d1a5eb25ee984ac54265df672e` |
| | après | 84 / 84 | 0.446 | 11.096 % | 24.2 % | 253 | `72edd9f1cfb074417703e764df4e9c6e` |
| 2015-01-01 → 2024-12-31 | avant | 118 / 120 | 0.555 | 11.838 % | 24.1 % | 313 | `39e54720fe0ee2e49c11b5245d2afd98` |
| | après | 120 / 120 | 0.555 | 11.836 % | 24.1 % | 313 | `54a8fcab145eab2557865b9cceb8f062` |
| 2025-01-01 → 2026-07-10 (hors échantillon) | avant | 19 / 19 | 0.524 | 14.234 % | 14.5 % | 66 | `7da7535966e9266b2a5ba2600dd49d78` |
| | après | 19 / 19 | 0.524 | 14.234 % | 14.5 % | 66 | `137d3bd124123133eb4d4426e3599d7e` |

Les seuls mois récupérés sont ceux des deux lundis. En 2017, le calcul ne demande aucun ordre. En 2023, il en demande deux sur SIZE et USMV. Avant ces dates, les ordres concordent en date, symbole et quantité malgré un ordre de soumission différent le 1er juillet 2016. La dernière période ne commence aucun mois par une demi-séance et les résultats concordent au centime. L’écart de Sharpe QC est nul au millième, sous le seuil de 0,05 du contrôle de calendrier. Les quatre prédictions du contrôle, fixées d’avance, ont tenu. Ce n’est pas un verdict de stratégie : c’est la correction d’un défaut, mesurée sur des fenêtres déjà vues, et les chiffres publiés plus haut ne sont pas réécrits.

</details>

<details>
<summary>Situer les mesures historiques et la stratégie composite</summary>

La simulation `697e96af` du projet `33251801` est un socle standardisé #1630. Elle couvre les 1 761 dates de la fenêtre 2018–2025. Elle rapporte un Sharpe QC de 0,445, une croissance annualisée de 11,111 %, une pire baisse de 24,100 % et un ratio de Sharpe probabiliste de 11,9 %. Sept ans de capitalisation à ce taux donnent environ +109,07 %. Le classement de l’époque place ce Sharpe en troisième des socles sans apprentissage automatique, près des 0,454 de GlobalMacro-Regime, et cette croissance en deuxième derrière les 14,1 % de HAR-RV-J-Kelly.

Un ancien relevé de la version 3.0 mentionne +258 %, un Sharpe de 0,540, une croissance de 12,1 % et une pire baisse de 24,2 %. Il donne deux fins de période, 2024 et 2026, pour un départ en 2015. Faute d’identifiant de simulation, sa fenêtre exacte reste incertaine. Ce relevé vient du commentaire de [`main.py`](main.py), qui s’intitule `v3.0`. Le même commentaire porte un `Net +109%` pour la fenêtre alignée 2018-2025 : les deux chiffres décrivent des fenêtres différentes, ils ne se contredisent pas. Ces chiffres historiques portent sur des périodes différentes qui se chevauchent : ils ne démontrent ni la robustesse de la stratégie ni l’absence de surajustement à une période.

Le Sharpe de 0,684 autrefois associé au composite ne permet pas d’isoler l’effet de cette rotation. La [comparaison avec AllWeather](../Framework_Composite_FamaFrenchAllWeather/README.md#mesure-19621--no-beats) examine directement la poche factorielle dans son portefeuille et conclut à `NO BEATS`. Le [registre historique](../../../../docs/qc/qc-strategies-status.md) rassemble des mesures de périodes différentes. Il classait la rotation *Needs-improvement* sur une seule mesure (Sharpe QC 0,445 sur 2018-2025) ; le verdict de ligue l’affine : la rotation ne bat pas SPY détenu sur la fenêtre codée, l’écart de Sharpe est de l’ordre du bruit, et elle reste en deçà en hors-échantillon. Le filtre SMA200 et le repli sur USMV améliorent la pire baisse (24,2 % contre 33,6 % en fenêtre 1), pas le Sharpe. Ce n’est pas un verdict de suppression : c’est la mesure manquante, posée sur les deux fenêtres du protocole et contre les deux références de la ligue. La promotion Tier 4 → 2 (Historique) rappelle le classement antérieur.

</details>

## Références

- *Common risk factors in the returns on stocks and bonds*, Fama & French (1993), pour la notion de facteur.
- *Momentum has its moments*, Barroso & Santa-Clara (2015), pour le lien entre tendance et volatilité.
