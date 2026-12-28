# MeanReversion — vendre 1 606 parts de XLF pour en racheter 21

[↑ Projets QuantConnect](../README.md) · [Programme LEAN](main.py) · [Recherche](research.ipynb) · [QuantBook](quantbook.ipynb)

Le 29 janvier 2015, dans la simulation initiale, une position sur XLF arrive à échéance. Le modèle trouve aussitôt le secteur assez déprimé pour mériter un nouvel achat. Il demande la vente de 1 606 parts, puis en rachète 21. Le lendemain, le registre de la stratégie indique qu’une position entière vient d’être ouverte.

Où sont les parts manquantes ? Au moment de calculer le second ordre, les 1 606 parts figurent encore au portefeuille. Le moteur demande seulement le complément. À la clôture, la vente et l’achat s’exécutent ensemble. **Une cible de portefeuille n’a de sens que si l’on sait quelles opérations restent à exécuter.**

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture). [Reconstituez la sélection du jour](#objectif--chercher-un-rebond-sans-acheter-tous-les-replis), puis [examinez les ordres sur XLF](#une-seule-instruction-par-fonds). Les [deux carnets](#fichiers--vérifier-les-secteurs-disponibles) donnent un second exercice de contrôle avant de lire [les résultats](#résultats--comparer-les-deux-fenêtres).

## Objectif — chercher un rebond sans acheter tous les replis

Trente minutes après l’ouverture de SPY, [`_daily_scan`](main.py) examine onze fonds sectoriels américains. Il suit XLK, XLF, XLE, XLV, XLI, XLY, XLP, XLU, XLB, XLRE et XLC. Le portefeuille peut en détenir quatre à la fois.

Pour entrer, l’indice de force relative sur quatorze périodes (RSI) doit être inférieur à 40. Une seconde condition écarte les secteurs trop distancés par le marché. Si SPY a gagné 6 %, un fonds qui a perdu 4 % reste admissible, un fonds qui a perdu 5 % sort de la sélection. Le programme compare la dernière clôture à la plus ancienne des 63 dernières clôtures. Avec moins de 63 observations, il attribue un rendement nul au titre, convention importante aux débuts de XLRE et XLC.

Les RSI les plus faibles ont priorité pour les places disponibles. Une nouvelle ligne vise 25 % du capital. Si SPY est strictement sous sa moyenne mobile simple sur 200 séances, elle vise 12,5 %. Le changement de régime laisse les lignes déjà ouvertes à leur taille courante tant qu’elles ne repassent pas par la sélection.

### Une seule instruction par fonds

La sortie intervient après quinze séances, sur un RSI supérieur à 65 ou dès que le cours observé a perdu plus de 10 % par rapport au prix enregistré à l’entrée. Le contrôle a lieu lors de la revue quotidienne. Il ne garantit aucun prix d’exécution.

Prenons XLF au quinzième jour avec un RSI de 39 et un rendement égal à celui de SPY. La durée impose une sortie, mais le fonds peut aussitôt regagner une place. Le programme attend de connaître les nouveaux élus. Pour un fonds repris, seul `set_holdings(symbol, w)` demande la cible du jour, et la ligne finit à `w`. Le prix et la date de départ sont réinitialisés. Pour un fonds écarté, `liquidate` demande la vente. Avec un RSI exactement égal à 40, XLF ne pourrait plus revenir le jour de son échéance. Cette correction est celle de #23199 ; les règles de signal (RSI, force relative, filtre SMA200, stop, durée) ne changent pas.

<details>
<summary>Relire le journal des ordres et le compteur de nouvelles sélections</summary>

Le scan quotidien traitait d’abord les sorties par `self.liquidate(symbol)`, puis cherchait les entrées. Un ETF re-sélectionné le jour même recevait `self.set_holdings(symbol, w)`. En résolution journalière, les deux ordres se remplissaient à la clôture. Calculé contre la position pas encore vendue, `set_holdings` n’envoyait que l’écart : la ligne finissait à quelques parts, ou à découvert, alors que la stratégie la comptait comme une position pleine pendant quinze jours.

Le relevé initial `ad190cab96bc` (#20346) contient 37 retours le jour de la sortie. Dans 35 cas, un rachat suivait la vente, dont 29 rachats limités à 7 à 70 parts. Dans les deux autres, l’ajustement ajoutait une seconde vente. XLE le 30 octobre 2018 puis XLF le 2 mars 2020 sont ainsi passés à découvert. Ces positions apparaissent sur sept dates d’exécution. Le rejeu du 29 octobre 2026 a reproduit les 704 ordres initiaux.

Avec la correction, `reentries` compte 45 nouvelles sélections sur la première période et 6 sur la seconde. Le relevé ne présente plus de vente suivie d’un rachat le même jour ni de position courte. Après exécution, la plus petite ligne conservée représente 11,6 % du portefeuille.

</details>

## Fichiers — vérifier les secteurs disponibles

Dans [`research.ipynb`](research.ipynb), suivre le passage des actions aux fonds sectoriels. Le carnet examine les rendements après un repli, compare le RSI aux bandes de Bollinger, puis fait varier le nombre de positions, la durée de détention et le filtre de marché. Sa première cellule formule six hypothèses, de H1 à H6 ; une itération ultérieure en ajoute six autres, de H7 à H12. Sur l’historique commun disponible à partir de juin 2018, le meilleur essai affiché retient un RSI sous 30, deux positions et cinq jours de détention. Son Sharpe de 0,720, sa croissance annualisée de 9,5 % et son recul de −6,2 % décrivent une sélection effectuée sur ces mêmes données.

Dans [`quantbook.ipynb`](quantbook.ipynb), commencer par la liste `Secteurs: []`. Malgré 2 514 dates du 4 janvier 2016 au 31 décembre 2025, le tableau des prix n’a conservé aucun secteur. La série des RSI est vide et la simulation ne conclut aucune transaction. Avant d’interpréter les résultats nuls, vérifier quelles colonnes subsistent à la construction du tableau et à quelles dates chaque fonds dispose de ses premiers cours.

## Résultats — comparer les deux fenêtres

Les simulations QC achevées le 29 octobre 2026 portent sur la version 5.2 corrigée, dont l’empreinte SHA-256 commence par `8a3399323c43`. Le capital de départ vaut 100 000 et les frais du modèle de courtage sont inclus. Chaque résultat a été lu après `completed: true`.

**2015–2024, période de réglage (w1).** Les paramètres v5.x ont été choisis sur cette fenêtre, comme le rappelle l’historique du docstring de `main.py` : son verdict n’est qu’indicatif. La stratégie détient en médiane deux lignes dans le relevé des transactions. Son recul maximal est inférieur à celui de SPY (19,5 % contre 33,7 %) et sa croissance annualisée aussi (10,2 % contre 13,0 %) : son Sharpe vient d’une volatilité plus faible. L’avantage de Sharpe QC, 0,584 contre 0,533, reste **non concluant** (`INCONCLUSIVE`) au regard des tests sur rendements journaliers (p de Holm 1,0 contre les deux références).

**2025 à juin 2026, hors échantillon (w2).** C’est cette fenêtre qui tranche. Le recul reste plus contenu, 8,0 % contre 18,7 %. Le Sharpe QC tombe à 0,179 contre 0,665 pour SPY, et la croissance annualisée vaut 7,7 % contre 19,0 %. Le Sharpe à taux nul reste aussi sous celui des trois témoins (0,82 contre 1,05 pour SPY). La règle de comparaison conclut à **`NO BEATS`**.

Le diagnostic `ew11` mesure la sélection elle-même : les onze ETF à poids égal ont un Sharpe à taux nul de 0,69 sur w1 contre 0,97 pour la stratégie, sans écart significatif après Holm (p = 0,41) ; sur w2, la stratégie reste sous l’univers à poids égal (0,82 contre 1,15), sans écart significatif non plus.

<details>
<summary>Comparer la stratégie, SPY, le portefeuille 60/40 et les fonds à parts égales</summary>

Du 1ᵉʳ janvier 2015 au 31 décembre 2024, le relevé couvre 2 516 dates négociables.

| Bras | Sharpe QC | CAGR | Drawdown max | PSR | Profit net | Ordres |
|------|-----------|------|--------------|-----|------------|--------|
| **`strategy`** | **0.584** | **10.20 %** | **19.5 %** | 4.7 % | 164.2 % | 667 |
| `spy` (référence) | 0.533 | 12.97 % | 33.7 % | 3.0 % | 238.9 % | 1 |
| `6040` (référence) | 0.442 | 8.41 % | 21.7 % | 1.5 % | 124.4 % | 201 |
| `ew11` (diagnostic) | 0.438 | 10.66 % | 36.1 % | 1.4 % | 175.5 % | 615 |

Du 1ᵉʳ janvier 2025 au 1ᵉʳ juillet 2026, le relevé couvre 374 dates négociables jusqu’au 30 juin inclus.

| Bras | Sharpe QC | CAGR | Drawdown max | PSR | Profit net | Ordres |
|------|-----------|------|--------------|-----|------------|--------|
| **`strategy`** | **0.179** | **7.70 %** | **8.0 %** | 10.7 % | 11.8 % | 98 |
| `spy` (référence) | 0.665 | 18.96 % | 18.7 % | 27.5 % | 29.7 % | 2 |
| `6040` (référence) | 0.59 | 13.37 % | 11.2 % | 24.7 % | 20.7 % | 30 |
| `ew11` (diagnostic) | 0.632 | 15.84 % | 14.9 % | 26.7 % | 24.6 % | 107 |

Le Sharpe de QC retranche un taux sans risque. Les [tests de significativité](../Paradox46Benchmarks/significance.py) partent des rendements journaliers à taux nul tirés du graphique `shadow`, enregistré à l’ouverture de SPY. Ils combinent deux tests de l’écart de Sharpe, celui de Ledoit-Wolf et un bootstrap stationnaire, puis un test de Newey-West sur l’écart des rendements moyens journaliers.

| Fenêtre | Comparaison | Sharpe à taux nul (stratégie / bras) | p de Holm, écart de Sharpe (Ledoit-Wolf / bootstrap) |
|---------|-------------|---------------------------------------|------------------------------------------------------|
| w1 | vs `spy` | 0.97 / 0.79 | 1.0 / 1.0 |
| w1 | vs `6040` | 0.97 / 0.81 | 1.0 / 1.0 |
| w1 | vs `ew11` | 0.97 / 0.69 | 0.41 / 0.41 |
| w2 | vs `spy` | 0.82 / 1.05 | 1.0 / 1.0 |
| w2 | vs `6040` | 0.82 / 1.21 | 1.0 / 1.0 |
| w2 | vs `ew11` | 0.82 / 1.15 | 1.0 / 1.0 |

La correction de Holm regroupe SPY et le 60/40, puis traite séparément le diagnostic `ew11`. Le protocole (#23012, repris dans #23199) exige de dépasser SPY et de conserver un écart significatif face aux deux références pour conclure à `BEATS`. Un Sharpe inférieur à SPY donne `NO BEATS`. Dans les autres cas, le résultat reste indécis.

</details>

<details>
<summary>Pourquoi le recul maximal publié auparavant était-il plus faible ?</summary>

Sur w1, le portefeuille aux rachats incomplets affichait un Sharpe QC de 0,675, une croissance annualisée de 10,42 % et un recul de 11,1 %. Certaines positions presque vides réduisaient l’exposition. Restaurer les poids prévus porte le recul à 19,5 %. Le Sharpe de 0,810 cité pour la version 5.2 n’a pas été reproduit. Les paramètres n’ont pas été réajustés après la correction : un ajustement rétrospectif serait du surapprentissage (EPIC #9768).

Avant #20346, un historique trop court de XLC provoquait une erreur d’index et un arrêt le 11 septembre 2018 : le code ne pouvait produire aucune métrique sur sa fenêtre codée. Les mesures de −0,082 lors d’un ancien essai (sweep #1621, verdict BROKEN) et de 0,365 dans la reproduction QuantBook de la version 4.0 relèvent d’autres versions du calcul.

</details>

## Exécution

Préparer [LEAN et les données locales](../../GETTING-STARTED.md), puis lancer depuis la racine du dépôt.

```bash
lean backtest "MyIA.AI.Notebooks/QuantConnect/projects/MeanReversion"
```

Depuis le dossier du projet, `lean backtest --project .` lance la même simulation. Le capital initial vaut 100 000 et l’initialisation dure 200 séances. Pour un rejeu distant, copier `main.py` dans un projet de mesure ; il n’existe pas de projet cloud persistant. Le [fichier de configuration](config.json) indique `30776121`. Vérifier la version déployée avant de lui attribuer les résultats publiés.

| Paramètre | Valeurs | Défaut |
|-----------|---------|--------|
| `mode` | `strategy` (la stratégie) / `spy` (SPY 100 % détenu) / `6040` (SPY 60 % / BND 40 %) / `ew11` (les ETF sectoriels de l’univers à poids égal, parmi ceux qui cotent) | `strategy` |
| `start_date`, `end_date` | dates `AAAA-MM-JJ` | `2015-01-01`, `2024-12-31` |

Les paramètres de protocole viennent de #23199. Les trois témoins révisent leurs poids le premier jour de bourse du mois, trente minutes après l’ouverture de SPY, à l’heure du scan de la stratégie. Le mode `ew11` ne répartit le capital qu’entre les fonds disposant de données et d’un prix positif. La statistique d’exécution `reentries` compte les ETF re-sélectionnés le jour même de leur sortie.

## Références

Pour comparer deux façons de traiter une sortie, lire [TrendFilteredMeanReversion](../TrendFilteredMeanReversion/README.md), qui interrompt le traitement dès la liquidation de SPY. Pour les fondements empiriques, voir De Bondt et Thaler (1985), *Does the Stock Market Overreact?*, et Jegadeesh (1990), *Evidence of Predictable Behavior of Security Returns*.
