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

Paramètres QuantConnect : `arm` (`peers`, `signal`, `heavy`, `control`, `wide`, `value`, `momentum`, `quality`), `start` et `end` (AAAA-MM-JJ). Les quatre derniers bras servent les suites 3 et 4 (#32901), décrites plus bas.

Trois paramètres de robustesse, dont la valeur par défaut laisse l'algorithme inchangé :

- `fee_mult` multiplie les frais du modèle par défaut de LEAN (défaut 1) ;
- `slip` impose un glissement constant par ordre, en fraction du prix (défaut 0) ;
- `exclude` retire du bras des titres, désignés par leur identifiant QuantConnect, **après** la classification : les pairs et la médiane de la phase d'investissement ne changent pas.

L'algorithme mesure aussi la **contribution de chaque titre** : la somme des flux de ses exécutions, frais compris, plus la valeur de la position à la fin. Les cinq plus gros contributeurs et leur part du gain total sont publiés en statistiques d'exécution.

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

Les suites 1 et 2 sont faites : voir la section suivante. La troisième reste ouverte.

## Suites 1 et 2 : coûts et concentration (QC Cloud, 18/12/2026)

Le protocole a été pré-inscrit dans l'issue #32897 **avant tout calcul**. La règle de verdict est la même pour les deux suites :

- **TIENT** : le signal ainsi modifié reste devant les pairs, en Sharpe **et** en CAGR, dans les deux fenêtres ;
- **FRAGILE** : il reste devant dans une seule fenêtre ;
- **TOMBE** : il ne reste devant dans aucune.

**Étape 0, neutralité.** Relancé avec les paramètres par défaut, le bras `signal` retrouve les chiffres du tableau des résultats : Sharpe 0,666 en F1 (`6f20fbff300e4674d3fb06abd0c13260`) et 0,693 en F2 (`3c498030d2f9a7b5b96bc031d9fdc8a5`). Le code ajouté ne change donc rien quand il est éteint. Dans les deux cas, la somme des contributions par titre égale le gain du portefeuille.

### Suite 1 : frais doublés et glissement de 20 points de base

Les frais du modèle par défaut sont multipliés par deux, et chaque ordre subit un glissement de 0,2 % du prix. Le stress s'applique aux **deux** bras. Les frais seuls pèsent peu à cette rotation : c'est l'écart d'achat-vente des moyennes capitalisations qui pèse davantage, d'où le glissement ajouté.

| Fenêtre | Bras | Sharpe | CAGR | Drawdown max | Backtest |
| --- | --- | --- | --- | --- | --- |
| F1 2012-2018 | `peers` | 0,536 | 11,1 % | 25,5 % | `ed214f9d15bdd9335418d92b754352b8` |
| F1 2012-2018 | **`signal`** | **0,638** | **14,2 %** | 33,2 % | `d7ac330e8a0372742b7b98163dfd719c` |
| F2 2019-2026 | `peers` | 0,564 | 18,0 % | 43,2 % | `91bb225c94b5325c27e7a7408a5242d1` |
| F2 2019-2026 | **`signal`** | **0,673** | **23,3 %** | 44,1 % | `ebf9004c70b15872e4009a7b3b51abea` |

**Verdict : TIENT.** Sous stress, le signal reste devant les pairs en Sharpe et en CAGR dans les deux fenêtres. Le stress lui coûte 0,6 point de CAGR en F1 et 0,7 en F2, contre 0,1 et 0,2 point aux pairs.

Le **coût de point mort** dit la même chose autrement. On mesure la rotation annuelle de chaque bras : le volume échangé, divisé par le nombre d'années puis par la valeur moyenne du portefeuille (moyenne logarithmique entre le début et la fin). Le point mort est l'écart de CAGR divisé par l'écart de rotation. C'est le coût par dollar échangé au-delà duquel le surcroît d'échanges du signal effacerait son avance.

| Fenêtre | Rotation du signal | Rotation des pairs | Écart de CAGR | Point mort |
| --- | --- | --- | --- | --- |
| F1 | 2,98 par an | 0,72 par an | 3,6 points | environ 160 points de base |
| F2 | 2,47 par an | 0,80 par an | 5,7 points | environ 340 points de base |

Les frais moyens observés valent 1 à 3 points de base par dollar échangé. Le point mort est donc loin de ce que coûte l'exécution sur ces titres, même avec un écart d'achat-vente large.

### Suite 2 : sans les cinq plus gros contributeurs

Dans chaque fenêtre, on relève les cinq titres qui ont le plus rapporté au signal, puis on relance le signal **sans eux**. L'exclusion est faite après coup, par construction : c'est un test de dépendance à quelques titres, pas une stratégie exécutable. Le signal ainsi amputé se compare aux pairs **de base**.

| Fenêtre | Titres retirés | Part du gain qu'ils portaient |
| --- | --- | --- |
| F1 | JBLU, TREX, HII, GBX, OC | 57 % |
| F2 | BE, STRL, KTOS, HEES, GSL | 64 % |

| Fenêtre | Bras | Sharpe | CAGR | Drawdown max | Backtest |
| --- | --- | --- | --- | --- | --- |
| F1 2012-2018 | `peers` (base) | 0,543 | 11,2 % | 25,4 % | tableau des résultats |
| F1 2012-2018 | `signal` sans les cinq | 0,427 | 9,4 % | 34,6 % | `8fb8ff47fd69f8c7385376a2a630c1a2` |
| F2 2019-2026 | `peers` (base) | 0,572 | 18,2 % | 43,1 % | tableau des résultats |
| F2 2019-2026 | `signal` sans les cinq | 0,505 | 17,2 % | 43,8 % | `161db0547c71c4e71829c7e6aa4a3183` |

**Verdict : TOMBE.** Sans ses cinq meilleurs titres, le signal passe derrière les pairs dans les deux fenêtres, en Sharpe comme en CAGR. Son avance repose sur une poignée d'entreprises ; elle ne se répartit pas sur l'ensemble des titres retenus.

Deux précautions de lecture :

- **Le test est volontairement dur.** Retirer après coup les meilleurs titres pénalise n'importe quel portefeuille. Il pénalise d'autant plus un portefeuille concentré : chez les pairs, les cinq plus gros contributeurs ne portent qu'environ 8 % du gain (mesuré dans les backtests de la suite 1). Le test répond donc à une seule question, posée d'avance : l'avance survit-elle sans ses gagnants ? La réponse est non.
- **La concentration est une propriété du portefeuille, pas de cinq titres.** Une fois les cinq premiers retirés, les cinq suivants portent encore 57 % du gain en F1 et 55 % en F2. Avec une quinzaine de titres, le résultat dépend toujours de quelques gagnants, quels qu'ils soient.

### Ce que les deux suites changent

Le signal **résiste aux coûts**, mais **pas à la perte de ses gagnants**. Il ne s'agit donc pas d'une stratégie à suivre seule. C'est plutôt un filtre qui concentre le portefeuille sur des entreprises dont l'investissement commence à payer, et une partie de ces paris rapporte beaucoup. Avant d'aller plus loin, deux questions restent ouvertes :

- **la suite 3**, prévue au protocole : le signal n'est-il pas un facteur connu, valorisation ou momentum, déguisé ?
- **la diversification** : un bras élargi (seuils plus souples, davantage de titres par trimestre) garde-t-il l'avance ? Cette question n'était pas pré-inscrite. Elle devra l'être avant tout calcul.

### Suites 3 et 4 (#32901) : les bras sont écrits, les mesures restent à faire

Le protocole et la règle de verdict sont pré-inscrits dans l'issue #32901 **avant tout calcul** ; ce code les applique, sans résultat à ce stade :

- **suite 3, les jumeaux factoriels.** Chaque trimestre, le bras jumeau prend **autant de titres** que le bras `signal`, parmi les **mêmes candidats** (industrielles moyennes dont l'historique est complet), mais classés par un facteur connu :
  - `value` : le flux de trésorerie disponible rapporté au cours (`valuation_ratios.fcf_yield` de Morningstar), positif seulement ;
  - `momentum` : la hausse sur douze mois **sans le dernier mois** (`momentum_12_1`, du 252ᵉ au 21ᵉ jour de bourse avant la sélection) ;
  - `quality`, bras de lecture hors verdict : le rendement du flux du dernier exercice, le même ratio que celui du signal, mais pris seul, sans exiger de hausse.
  Le verdict compare le signal à `value`, puis à `momentum`, en Sharpe et en CAGR dans les deux fenêtres (TIENT, FRAGILE, TOMBE), et retient le moins bon des deux. L'algorithme publie aussi le **recouvrement** moyen, la part des titres du signal que le jumeau choisit aussi, à titre descriptif ;
- **suite 4, le bras élargi `wide`.** Il garde les règles du signal sauf une : l'exercice intermédiaire n'est plus exigé. Il suffit que le dernier exercice batte celui d'il y a deux ans en ventes et en rendement du flux, sans hausse du levier. Tout titre du signal entre donc aussi dans `wide`. L'algorithme publie l'**effectif** moyen du portefeuille, pour vérifier que l'élargissement diversifie vraiment. Trois étapes : `wide` contre les pairs (4a), puis sans ses cinq plus gros contributeurs (4b), puis sous le stress de la suite 1 si 4a et 4b tiennent (4c).

Les tests du module couvrent ces règles (`is_payoff_wide`, `momentum_12_1`, `top_n`, `overlap`). Les backtests ne sont pas encore lancés.

## Écart au protocole

Le protocole prévoyait des ordres à l'ouverture suivant la sélection. L'algorithme passe ses ordres **au deuxième jour de bourse** du mois de rééquilibrage, 30 minutes après l'ouverture. La raison : en données quotidiennes, un titre ajouté à l'univers le premier jour n'a pas encore de prix ce jour-là, et LEAN ne passe pas d'ordre sur un prix nul. L'écart d'un jour s'applique de la même façon aux quatre bras, donc la comparaison entre eux n'est pas biaisée.

## Limites, à garder en tête

- **Données américaines seulement.** L'idée vise des industrielles moyennes du monde entier. Les fondamentaux de QuantConnect ne couvrent que les actions américaines : ce projet est un **témoin**, pas la version mondiale.
- **Deux fenêtres ne font pas un test statistique.** Un verdict « à poursuivre » ouvre des tests supplémentaires ; il ne prouve pas que la stratégie bat le marché. Les deux premiers tests sont faits : le signal tient aux coûts, mais pas sans ses gagnants. Reste la comparaison avec la valorisation et le momentum des voisins.
- **Seuils nominaux.** Les bornes de capitalisation sont en dollars courants : la population « moyenne » glisse un peu avec l'inflation sur quinze ans.
- **Champs non renseignés.** Une dette, une variation de besoin en fonds de roulement ou des investissements non renseignés valent zéro, ce qui peut flatter un titre mal couvert par Morningstar.
