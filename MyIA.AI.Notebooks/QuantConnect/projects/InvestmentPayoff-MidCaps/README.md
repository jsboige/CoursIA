# Investissement qui paie — actions industrielles américaines moyennes

Projet de recherche du vivier QuantConnect (EPIC #19821), protocole pré-inscrit dans l'issue #32799 **avant** tout calcul.

## L'idée

Une entreprise qui investit lourdement (usine, machines, réseau) paie d'abord : ses comptes montrent des dépenses, sa trésorerie baisse, et le marché s'en méfie. Si l'investissement était bon, la capacité nouvelle finit par produire des ventes et de la trésorerie. **L'hypothèse** : ce retour apparaît dans les comptes publiés avant que le cours ne le reflète entièrement.

Le test ne cherche pas « les entreprises qui investissent », mais **celles dont l'investissement commence à payer** :

1. **une phase d'investissement** au-dessus de la médiane de leurs pairs, mesurée deux et trois exercices en arrière ;
2. **des ventes en hausse** deux exercices de suite ;
3. **un rendement du flux en hausse** deux exercices de suite ;
4. **sans hausse du levier** sur ces deux exercices.

Le rendement du flux est le flux opérationnel, hors variation du besoin en fonds de roulement, rapporté au capital investi. Le levier est la dette rapportée au capital investi.

On écarte délibérément les grandes capitalisations et les stratégies les plus répandues. L'univers est celui des industrielles de taille moyenne (0,5 à 10 milliards de dollars), là où l'information comptable est moins suivie.

## Pourquoi quatre bras

Une stratégie testée seule contre un indice ne dit pas *pourquoi* elle gagne ou perd. On compare donc quatre portefeuilles équipondérés, construits sur le **même** univers et à la **même** date :

| Bras | Contenu | Question à laquelle il répond |
| --- | --- | --- |
| `peers` | tout l'univers des pairs | que fait un panier sans aucun signal ? |
| `signal` | investissement lourd **et** retour visible | l'hypothèse |
| `heavy` | investissement lourd **sans** retour | investir beaucoup suffit-il, ou est-ce pénalisant ? |
| `control` | flux libre en hausse **seulement** parce que l'investissement baisse | une simple coupe des dépenses imite-t-elle le signal ? |

Le bras `control` est un **contrôle négatif**. S'il fait aussi bien que le signal, le signal ne capte rien de plus qu'une baisse des investissements.

## Ce que l'algorithme fait

- `payoff_rules.py` contient les règles. C'est un module pur, **sans LEAN**, testé par `tests/test_payoff_rules.py` :

  ```bash
  python -m pytest MyIA.AI.Notebooks/QuantConnect/projects/InvestmentPayoff-MidCaps/tests
  ```

- `main.py` alimente ces règles avec les données fondamentales Morningstar de QuantConnect :
  - **chaque mois**, il enregistre un exercice par titre industriel, à chaque nouvelle clôture annuelle (`period_ending_date.twelve_months`) ;
  - **chaque trimestre** (janvier, avril, juillet, octobre), il sélectionne le bras demandé ;
  - **au deuxième jour de bourse du trimestre**, il rééquilibre en équipondéré.
- Un exercice n'est utilisé que **90 jours après sa clôture**, le temps de sa publication. Un exercice manquant remet l'historique du titre à zéro.

Paramètres QuantConnect : `arm` (`peers`, `signal`, `heavy`, `control`), `start` et `end` (AAAA-MM-JJ).

## Fenêtres

Deux fenêtres chronologiques, mesurées séparément, chacune avec quatre ans et quatre mois de préchauffage pour accumuler les exercices :

- **F1** : du 2012-01-01 au 2018-12-31 ;
- **F2** : du 2019-01-01 au 2026-09-18.

La fin de F2 est imposée par la réserve hors échantillon de 90 jours de l'espace de backtest.

## Résultats (QC Cloud, 18/12/2026)

Huit backtests : quatre bras par fenêtre, même compilation, frais par défaut de LEAN. L'effectif est le nombre moyen de titres retenus à chaque rééquilibrage, avec le minimum et le maximum entre parenthèses.

| Fenêtre | Bras | Sharpe | CAGR | Drawdown max | Effectif moyen (min-max) |
| --- | --- | --- | --- | --- | --- |
| F1 2012-2018 | `peers` | 0,543 | 11,2 % | 25,4 % | 231 (198-249) |
| F1 2012-2018 | **`signal`** | **0,666** | **14,8 %** | 33,1 % | 14 (6-24) |
| F1 2012-2018 | `heavy` | 0,539 | 11,2 % | 26,6 % | 102 (80-117) |
| F1 2012-2018 | `control` | 0,429 | 9,2 % | 31,0 % | 34 (14-48) |
| F2 2019-2026 | `peers` | 0,572 | 18,2 % | 43,1 % | 228 (200-248) |
| F2 2019-2026 | **`signal`** | **0,693** | **23,9 %** | 43,8 % | 14 (4-33) |
| F2 2019-2026 | `heavy` | 0,517 | 17,1 % | 43,8 % | 100 (88-119) |
| F2 2019-2026 | `control` | 0,503 | 17,1 % | 43,1 % | 32 (4-88) |

**Verdict selon la règle pré-inscrite : À POURSUIVRE.** Dans les deux fenêtres, le signal devance les pairs à la fois en Sharpe et en CAGR.

Ce que disent les deux bras de lecture :

- **`heavy` fait comme les pairs en F1, et moins bien en F2.** Investir beaucoup n'est pas récompensé en soi : l'écart vient des entreprises dont l'investissement **se voit** déjà dans les ventes et le flux.
- **`control` fait moins bien que les pairs dans les deux fenêtres.** Un flux libre qui monte seulement parce que l'entreprise coupe ses investissements ne reproduit pas le signal. C'est le résultat attendu d'un contrôle négatif.

Ce qui tempère le verdict :

- **L'écart est descriptif.** Le protocole ne prévoyait aucun test statistique. Le *Probabilistic Sharpe Ratio* rapporté par QuantConnect reste bas pour le signal : 11,9 % en F1, 10,6 % en F2.
- **Le portefeuille est concentré.** Il compte une quinzaine de titres en moyenne, quatre au plus bas. Quelques titres peuvent donc porter l'écart.
- **La perte maximale ne baisse pas.** En F1, elle est même plus forte que celle des pairs (33,1 % contre 25,4 %).
- **Le signal tourne davantage.** Son volume échangé vaut environ cinq fois celui des pairs en F1, et quatre fois en F2. Avec les frais par défaut, l'effet reste faible, mais il faut le vérifier avec des frais doublés.

D'où les suites prévues au protocole :

1. frais doublés ;
2. sans les cinq plus gros contributeurs ;
3. confrontation à la valorisation et au momentum des voisins, pour vérifier que le signal n'est pas un facteur connu déguisé.

## Écart au protocole

Le protocole prévoyait des ordres à l'ouverture suivant la sélection. L'algorithme passe ses ordres **au deuxième jour de bourse** du mois de rééquilibrage, 30 minutes après l'ouverture. La raison : en données quotidiennes, un titre ajouté à l'univers le premier jour n'a pas encore de prix ce jour-là, et LEAN ne passe pas d'ordre sur un prix nul. L'écart d'un jour s'applique de la même façon aux quatre bras, donc la comparaison entre eux n'est pas biaisée.

## Limites, à garder en tête

- **Données américaines seulement.** L'idée vise des industrielles moyennes du monde entier. Les fondamentaux de QuantConnect ne couvrent que les actions américaines : ce projet est un **témoin**, pas la version mondiale.
- **Deux fenêtres ne font pas un test statistique.** Un verdict « à poursuivre » ouvre des tests supplémentaires :
  - frais doublés ;
  - sans les plus gros contributeurs ;
  - comparaison avec la valorisation et le momentum des voisins.

  Il ne prouve pas que la stratégie bat le marché.
- **Seuils nominaux.** Les bornes de capitalisation sont en dollars courants : la population « moyenne » glisse un peu avec l'inflation sur quinze ans.
- **Champs non renseignés.** Une dette, une variation de besoin en fonds de roulement ou des investissements non renseignés valent zéro, ce qui peut flatter un titre mal couvert par Morningstar.
