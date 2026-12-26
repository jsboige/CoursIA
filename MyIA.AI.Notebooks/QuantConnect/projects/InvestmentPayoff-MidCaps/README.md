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

Paramètres QuantConnect : `arm` (`peers`, `signal`, `heavy`, `control`, `wide`, `value`, `momentum`, `quality`, `combo`), `start` et `end` (AAAA-MM-JJ). Les bras `wide`, `value`, `momentum` et `quality` servent les suites 3 et 4 (#32901), le bras `combo` sert la suite 5 (#33344) ; toutes sont décrites plus bas.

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

La suite 5 ajoute une troisième fenêtre, **F0**, du 2005-01-01 au 2011-12-31, avec le même préchauffage. Aucun choix du projet n'avait été fait sur cette période : c'est une fenêtre neuve.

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

- **L'écart est descriptif.** Le protocole ne prévoyait aucun test statistique. Le *Probabilistic Sharpe Ratio* rapporté par QuantConnect vaut 11,9 % en F1 et 10,6 % en F2 pour le signal : c'est la probabilité que le vrai Sharpe dépasse 1 ([lire le PSR](../../../../docs/qc/qc-comparative-backtests.md#lire-le-psr)), pas un test de l'écart.
- **Le portefeuille est concentré.** Il compte une quinzaine de titres en moyenne, quatre au plus bas. Quelques titres peuvent donc porter l'écart.
- **La perte maximale ne baisse pas.** En F1, elle est même plus forte que celle des pairs (33,1 % contre 25,4 %).
- **Le signal tourne davantage.** Son volume échangé vaut environ cinq fois celui des pairs en F1, et quatre fois en F2. Avec les frais par défaut, l'effet reste faible, mais il faut le vérifier avec des frais doublés.

D'où les suites prévues au protocole :

1. frais doublés ;
2. sans les cinq plus gros contributeurs ;
3. confrontation à la valorisation et au momentum des voisins, pour vérifier que le signal n'est pas un facteur connu déguisé.

Les trois suites sont faites, ainsi qu'une quatrième ajoutée ensuite dans l'issue #32901 : voir les deux sections suivantes.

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

Le signal **résiste aux coûts**, mais **pas à la perte de ses gagnants**. Il ne s'agit donc pas d'une stratégie à suivre seule. C'est plutôt un filtre qui concentre le portefeuille sur des entreprises dont l'investissement commence à payer, et une partie de ces paris rapporte beaucoup. Deux questions restaient alors ouvertes ; les suites 3 et 4 y répondent dans la section suivante :

- **la suite 3**, prévue au protocole : le signal n'est-il pas un facteur connu, valorisation ou momentum, déguisé ?
- **la diversification** : un bras élargi (seuils plus souples, davantage de titres par trimestre) garde-t-il l'avance ? Cette question n'était pas pré-inscrite en #32897 ; elle l'a été dans l'issue #32901, avant tout calcul (suite 4).

## Suites 3 et 4 : facteurs connus et diversification (QC Cloud, 19/12/2026)

Le protocole et la règle de verdict ont été pré-inscrits dans l'issue #32901 **avant tout calcul**. La règle est celle des suites 1 et 2 (TIENT, FRAGILE, TOMBE). Les tests du module couvrent les règles ajoutées (`is_payoff_wide`, `momentum_12_1`, `top_n`, `overlap`). Dix backtests, tous issus de la même compilation, frais par défaut de LEAN.

### Suite 3 : le signal contre la valorisation et le momentum

Chaque trimestre, un bras « jumeau » prend **autant de titres** que le bras `signal`, parmi les **mêmes candidats** (industrielles moyennes dont l'historique est complet), mais les classe selon un facteur connu :

- `value` : le flux de trésorerie disponible rapporté au cours (`valuation_ratios.fcf_yield` de Morningstar), positif seulement ;
- `momentum` : la hausse sur douze mois **sans le dernier mois** (`momentum_12_1`, du 252ᵉ au 21ᵉ jour de bourse avant la sélection) ;
- `quality`, bras de lecture **hors verdict** : le rendement du flux du dernier exercice, le même ratio que celui du signal, mais pris seul, sans exiger de hausse.

Le signal est comparé à `value`, puis à `momentum`. Il **tient** s'il devance le jumeau en Sharpe **et** en CAGR dans les deux fenêtres. Il est **fragile** s'il ne le devance que dans une seule, et il **tombe** s'il ne le devance dans aucune. Le verdict de la suite est le moins bon des deux. Le **recouvrement** est la part moyenne des titres du signal que le jumeau choisit aussi : il est donné à titre descriptif.

| Fenêtre | Bras | Sharpe | CAGR | Drawdown max | Recouvrement avec le signal | Backtest |
| --- | --- | --- | --- | --- | --- | --- |
| F1 2012-2018 | **`signal`** | **0,666** | **14,8 %** | 33,1 % | — | tableau des résultats |
| F1 2012-2018 | `value` | 0,439 | 10,4 % | 35,4 % | 5 % | `c874d526b485ba6bf52ad04b8d4a4983` |
| F1 2012-2018 | `momentum` | 0,336 | 8,0 % | 31,0 % | 7 % | `88c3fadaa027f970397e3a866c73faab` |
| F1 2012-2018 | `quality` (hors verdict) | 0,684 | 14,1 % | 29,6 % | 23 % | `650eef10b0f05745ed49a3edec6e4acb` |
| F2 2019-2026 | **`signal`** | **0,693** | **23,9 %** | 43,8 % | — | tableau des résultats |
| F2 2019-2026 | `value` | 0,426 | 15,0 % | 49,6 % | 10,5 % | `a302cde740dcf72e35f4b3cc0affbcf6` |
| F2 2019-2026 | `momentum` | 0,728 | 30,6 % | 48,1 % | 7 % | `bb57bdca1090e16b68ab06d4d6145225` |
| F2 2019-2026 | `quality` (hors verdict) | 0,369 | 12,5 % | 35,8 % | 17 % | `bf4d5a09a093cca7e7a7d85674c34db2` |

- **Contre `value` : TIENT.** Le signal devance la valorisation dans les deux fenêtres, en Sharpe comme en CAGR.
- **Contre `momentum` : FRAGILE.** Le signal devance le momentum en F1. En F2, le momentum fait mieux, en Sharpe (0,728 contre 0,693) comme en CAGR (30,6 % contre 23,9 %).

**Verdict de la suite 3 : FRAGILE.** Dans l'une des deux fenêtres, un facteur connu qui ne lit rien de l'investissement fait aussi bien que le signal, à nombre de titres égal.

Trois lectures :

- **Le signal n'est pas un momentum déguisé.** Les deux portefeuilles ne partagent que 7 % de leurs titres en moyenne. En F2, les cinq plus gros contributeurs du momentum (PL, IESC, AGX, POWL, TPC) n'ont aucun nom en commun avec ceux du signal (BE, STRL, KTOS, HEES, GSL). Le momentum gagne sur d'autres entreprises.
- **Le momentum change beaucoup d'une fenêtre à l'autre** : Sharpe 0,336 en F1, 0,728 en F2. En F1, ses cinq premiers contributeurs portent 88 % de son gain.
- **`quality` fait jeu égal avec le signal en F1, puis décroche en F2.** Le rendement du flux pris seul fait un peu mieux en Sharpe en F1 (0,684 contre 0,666), un peu moins bien en CAGR (14,1 % contre 14,8 %). En F2, il tombe à 0,369. C'est donc en F2 que l'exigence d'une hausse fait la différence.

#### Contrôle : les jumeaux tiennent-ils vraiment autant de titres que le signal ?

« À nombre de titres égal » se vérifie. À chaque rééquilibrage, `top_n` rend **au plus** `n` titres, `n` étant l'effectif du signal ce jour-là : un jumeau ne peut donc jamais en tenir plus que le signal. Il pourrait en tenir **moins**, si moins de `n` candidats avaient un score.

Le contrôle n'utilise que des relevés déjà produits, sans nouveau backtest :

- pour le signal, l'effectif **date par date** (courbe `Selection` des backtests `73a98fad48a3ba00fc8dc7c5ddc71794` en F1 et `fcada2e99c9144cb973b7893cd7fe3be` en F2) ;
- pour chaque jumeau, la statistique `Effectif` de son backtest : la moyenne arrondie au dixième, avec le minimum et le maximum. Elle est la même pour `value`, `momentum` et `quality`.

| Fenêtre | Rééquilibrages | Total des titres du signal | `Effectif` de chaque jumeau | Total possible pour un jumeau | Écart absolu maximal à une date |
| --- | --- | --- | --- | --- | --- |
| F1 2012-2018 | 28 | 380 | 13,6 (6-24) | 380 | **0** |
| F2 2019-2026 | 31 | 429 | 13,8 (4-33) | 427 à 429 | **2 au plus** |

**En F1, l'égalité est exacte à chaque date.** Une moyenne qui s'arrondit à 13,6 sur 28 dates demande au moins 379,4 titres, donc 380. Le signal en compte 380 en tout, et un jumeau n'en a jamais plus que lui, à aucune date : à total égal, les effectifs sont égaux partout.

**En F2, il peut manquer deux titres au plus à un jumeau, sur les 429 titres que compte le signal aux 31 dates.** Une moyenne qui s'arrondit à 13,8 demande au moins 426,25 titres, donc 427, contre 429 pour le signal. Les relevés conservés ne disent pas si ces deux titres manquent ni à quelle date, et leur effet sur les résultats n'a pas été mesuré. Ils excluent en revanche les dates extrêmes. Le jumeau atteint 33 titres, ce qui n'est possible que le 3 avril 2023, où le signal en a 33. Il ne descend jamais sous 4, l'effectif du signal en juillet 2021, en octobre 2021 et en janvier 2022. Aux autres dates, le signal tient 28 titres au plus : un manque supposerait moins de 28 candidats classés sur au moins 200, ce qui est peu vraisemblable. La courbe `Selection` des backtests des jumeaux donnerait la réponse date par date.

**Le verdict FRAGILE ne change pas.** Contre `momentum`, il vient de F2, où le momentum devance le signal. S'il lui manquait un ou deux titres, il l'aurait devancé avec un peu moins de titres, pas avec plus. Une réserve : le contrôle suppose que les données de QuantConnect n'ont pas changé entre les backtests du signal (18/12) et ceux des jumeaux (19/12).

### Suite 4 : un portefeuille élargi, `wide`

Le bras `wide` garde les règles du signal sauf une : l'exercice intermédiaire n'est plus exigé. Il suffit que le dernier exercice batte celui d'il y a deux ans en ventes et en rendement du flux, sans hausse du levier. Tout titre du signal entre donc aussi dans `wide`. Trois étapes étaient prévues : `wide` contre les pairs (4a), puis sans ses cinq plus gros contributeurs (4b), puis sous le stress de la suite 1, mais seulement si 4a et 4b tiennent (4c).

Les titres retirés en 4b sont les cinq plus gros contributeurs de `wide` relevés en 4a : NSP, ODFL, JBLU, TREX et AAON en F1 ; BE, STRL, IESC, KTOS et MATX en F2. Dans le tableau, la dernière colonne donne la part du gain portée par les cinq premiers contributeurs **du bras lui-même**. Pour les lignes « sans les cinq », ce sont donc les cinq suivants.

| Fenêtre | Bras | Sharpe | CAGR | Drawdown max | Effectif moyen (min-max) | Part des cinq premiers | Backtest |
| --- | --- | --- | --- | --- | --- | --- | --- |
| F1 2012-2018 | `peers` (base) | 0,543 | 11,2 % | 25,4 % | 231 (198-249) | — | tableau des résultats |
| F1 2012-2018 | `wide` (4a) | 0,535 | 11,4 % | 30,6 % | 30,5 (19-39) | 36 % | `7ef7bf75fe0d182493340ab623fdc5cb` |
| F1 2012-2018 | `wide` sans les cinq (4b) | 0,418 | 9,0 % | 32,4 % | 27,2 (18-37) | 38 % | `069f37270ce048960273e666b07e2e5a` |
| F2 2019-2026 | `peers` (base) | 0,572 | 18,2 % | 43,1 % | 228 (200-248) | — | tableau des résultats |
| F2 2019-2026 | `wide` (4a) | 0,679 | 22,6 % | 43,3 % | 31,3 (15-56) | 39 % | `e6f0985a73bf91a3a8c1b373b2d6bdd9` |
| F2 2019-2026 | `wide` sans les cinq (4b) | 0,519 | 17,2 % | 43,6 % | 29,7 (14-53) | 28 % | `3bc3170dd314c4659bfeb14f9abbabfa` |

- **4a : FRAGILE.** En F2, `wide` devance les pairs en Sharpe et en CAGR. En F1, il les devance de peu en CAGR (11,4 % contre 11,2 %), mais pas en Sharpe (0,535 contre 0,543).
- **4b : TOMBE.** Sans ses cinq plus gros contributeurs, `wide` passe derrière les pairs dans les deux fenêtres, en Sharpe comme en CAGR.
- **4c n'est pas lancé**, puisque le protocole le réservait au cas où 4a et 4b tiennent.

L'élargissement diversifie bien le portefeuille. L'effectif passe d'environ 14 titres à environ 30, et la part des cinq premiers contributeurs baisse : de 57 % à 36 % en F1, de 64 % à 39 % en F2. Mais l'avance ne devient pas plus solide pour autant : comme celle du signal, elle disparaît sans ses gagnants. Exiger l'exercice intermédiaire n'était pas un détail. Sans cette exigence, le portefeuille perd presque toute son avance en F1 (3,4 des 3,6 points de CAGR que le signal avait sur les pairs), et moins en F2 (1,3 des 5,7 points).

### Bilan des quatre suites

| Suite | Question | Verdict |
| --- | --- | --- |
| 1 | L'avance résiste-t-elle aux coûts ? | TIENT |
| 2 | Survit-elle sans ses cinq meilleurs titres ? | TOMBE |
| 3 | Un facteur connu fait-il aussi bien, à nombre de titres égal ? | FRAGILE (contre `value` : TIENT ; contre `momentum` : FRAGILE) |
| 4 | Un portefeuille élargi garde-t-il l'avance ? | 4a FRAGILE, 4b TOMBE, 4c non lancé |

Le signal ne se ramène ni à la valorisation ni au momentum : il partage avec eux entre 5 et 10,5 % de ses titres. Mais son avance repose sur une poignée de gagnants, et l'élargir ne la rend pas plus solide. **Ce n'est pas une stratégie à suivre seule.** Au mieux, c'est un filtre qui oriente vers des entreprises dont l'investissement commence à payer. Pour le cours, le projet montre une démarche complète : un signal fondamental prometteur au premier backtest, puis passé au crible de quatre suites pré-inscrites qui en mesurent les limites.

Une question restait ouverte. Le signal et le momentum choisissent des titres différents, et chacun devance l'autre dans une fenêtre différente : le signal en F1, le momentum en F2. Un portefeuille qui combinerait les deux serait-il plus régulier que chacun pris seul ? Elle a été pré-inscrite, puis testée : c'est la suite 5.

## Suite 5 : signal et momentum combinés, sur une fenêtre neuve (QC Cloud, 21/12/2026)

Le protocole et la règle de verdict ont été pré-inscrits dans l'issue #33344 **avant tout calcul**. Une précision a été publiée avant le premier backtest : le Sharpe des critères est celui de QuantConnect, qui déduit un taux sans risque. Six backtests, tous issus de la même compilation, frais par défaut de LEAN.

**Le bras `combo`** tient deux poches de 49,5 % chacune. La poche signal prend les titres du bras `signal`. La poche momentum prend autant de titres, classés par `momentum_12_1` parmi les mêmes candidats. Chaque poche est équipondérée, et un titre présent dans les deux cumule ses deux poids. Si une poche est vide, l'autre reçoit 99 %. Les poids viennent de `sleeve_weights` (`payoff_rules.py`), testée par trois tests.

**La fenêtre F0** (2005-2011) n'avait servi à aucun choix du projet. Elle ne comptait que si les pairs y gardaient en moyenne au moins 100 titres par rééquilibrage, faute de quoi la suite était déclarée non concluante, sans repli sur F1 et F2. Avec 181 titres en moyenne, la condition est remplie.

Règle de verdict :

- **A** : le plus faible Sharpe du combo sur F0, F1 et F2 dépasse le plus faible Sharpe du signal **et** celui du momentum ;
- **B** : sur F0, le combo devance les pairs en Sharpe **et** en CAGR.

La suite **tient** si A et B tiennent, elle est **fragile** si une seule tient, et elle **tombe** si aucune ne tient.

| Fenêtre | Bras | Sharpe | CAGR | Drawdown max | Effectif moyen (min-max) | Backtest |
| --- | --- | --- | --- | --- | --- | --- |
| F0 2005-2011 | `peers` | 0,216 | 7,3 % | 57,4 % | 181,4 (148-220) | `fd3671adfce86f0de84d523d5cdcff73` |
| F0 2005-2011 | `signal` | −0,054 | −2,2 % | 61,3 % | 12,9 (3-21) | `a38bc8e396a07c36de519fcb45d5528f` |
| F0 2005-2011 | `momentum` | 0,049 | −0,3 % | 64,4 % | 12,9 (3-21) | `711176dfa997b7740e2a2278d2c0f676` |
| F0 2005-2011 | **`combo`** | **0,001** | **−0,8 %** | 62,8 % | 24,5 (6-40) | `46c43d657398efaf0ab7892bc215dfab` |
| F1 2012-2018 | `signal` | 0,666 | 14,8 % | 33,1 % | — | tableau des résultats |
| F1 2012-2018 | `momentum` | 0,336 | 8,0 % | 31,0 % | — | suite 3 |
| F1 2012-2018 | **`combo`** | **0,511** | **11,5 %** | 28,4 % | 26,1 (12-46) | `b7841998b04017289965690c0cff1f7a` |
| F2 2019-2026 | `signal` | 0,693 | 23,9 % | 43,8 % | — | tableau des résultats |
| F2 2019-2026 | `momentum` | 0,728 | 30,6 % | 48,1 % | — | suite 3 |
| F2 2019-2026 | **`combo`** | **0,758** | **28,1 %** | 45,5 % | 26,5 (8-62) | `82aad172ae268febaaec3d9a651f8721` |

- **A : ne tient pas.** Le plus faible Sharpe du combo est celui de F0, 0,001. Il reste sous le plus faible Sharpe du momentum, 0,049, également en F0. Il dépasse celui du signal (−0,054), mais la règle exige les deux.
- **B : ne tient pas.** Sur F0, les pairs font mieux que le combo, en Sharpe (0,216 contre 0,001) comme en CAGR (7,3 % contre −0,8 %).

**Verdict de la suite 5 : TOMBE.** Le verdict ne dépend pas du choix du Sharpe : sans taux sans risque, le combo fait 0,131 en F0, le momentum 0,169 et les pairs 0,384.

Quatre lectures, hors verdict :

- **Sur la fenêtre neuve, le signal seul ne devance pas ses pairs.** Il perd 2,2 % par an quand les pairs gagnent 7,3 %. L'avance mesurée en F1 et en F2 ne se retrouve pas sur 2005-2011, une période qui contient la crise de 2008. Tous les bras y perdent plus de la moitié de leur valeur au pire moment, les pairs compris (57,4 %).
- **Des titres différents, mais des rendements qui bougent ensemble.** Le signal et le momentum ne partagent que 7 à 8,5 % de leurs titres selon la fenêtre. Pourtant, la corrélation de leurs rendements quotidiens vaut 0,83 en F0, 0,76 en F1 et 0,71 en F2. Les deux poches sont tirées du même univers d'industrielles moyennes et suivent le même mouvement d'ensemble. Les combiner ne lisse presque rien.
- **En F2, le combo a le meilleur Sharpe des trois.** En F1, le combo se range entre ses deux poches : Sharpe 0,511, entre le momentum (0,336) et le signal (0,666), et son drawdown maximal (28,4 %) est plus faible que celui des deux poches (33,1 % pour le signal, 31,0 % pour le momentum). En F2, où la corrélation descend à 0,71, il fait le meilleur Sharpe des trois : 0,758, contre 0,693 pour le signal et 0,728 pour le momentum. Son CAGR (28,1 %) reste entre les deux, et son drawdown maximal (45,5 %) est plus faible que celui du momentum (48,1 %) mais dépasse celui du signal (43,8 %). Ce gain d'une fenêtre ne rattrape pas F0, où le combo ne fait rien.
- **Le combo est le bras le moins régulier sur les trois fenêtres.** L'écart entre son meilleur et son plus faible Sharpe vaut 0,757 (0,758 en F2, 0,001 en F0), le plus grand des quatre bras : 0,747 pour le signal (0,693 en F2, −0,054 en F0), 0,679 pour le momentum (0,728 en F2, 0,049 en F0) et 0,356 pour les pairs (0,572 en F2, 0,216 en F0). Sur cette mesure, le combo est donc le bras le moins régulier.

| Suite | Question | Verdict |
| --- | --- | --- |
| 5 | Combiner le signal et le momentum donne-t-il un portefeuille plus régulier, y compris sur une fenêtre neuve ? | TOMBE |

La suite 5 confirme et durcit le bilan des quatre premières : le signal ne devance pas ses pairs sur une fenêtre qui n'avait servi à aucun choix du projet, et l'associer au momentum n'y change rien.

## Écart au protocole

Le protocole prévoyait des ordres à l'ouverture suivant la sélection. L'algorithme passe ses ordres **au deuxième jour de bourse** du mois de rééquilibrage, 30 minutes après l'ouverture. La raison : en données quotidiennes, un titre ajouté à l'univers le premier jour n'a pas encore de prix ce jour-là, et LEAN ne passe pas d'ordre sur un prix nul. L'écart d'un jour s'applique de la même façon aux quatre bras, donc la comparaison entre eux n'est pas biaisée.

## Limites, à garder en tête

- **Données américaines seulement.** L'idée vise des industrielles moyennes du monde entier. Les fondamentaux de QuantConnect ne couvrent que les actions américaines : ce projet est un **témoin**, pas la version mondiale.
- **Trois fenêtres ne font pas un test statistique.** Un verdict « à poursuivre » ouvre des tests supplémentaires ; il ne prouve pas que la stratégie bat le marché. Les cinq suites sont faites. Le signal tient aux coûts, mais pas sans ses gagnants. Il devance la valorisation, mais pas le momentum dans les deux fenêtres. L'élargir ne rend pas son avance plus solide. Sur la fenêtre neuve F0, il ne devance plus ses pairs, et l'associer au momentum n'y change rien.
- **Seuils nominaux.** Les bornes de capitalisation sont en dollars courants : la population « moyenne » glisse un peu avec l'inflation sur près de vingt-deux ans.
- **Champs non renseignés.** Une dette, une variation de besoin en fonds de roulement ou des investissements non renseignés valent zéro, ce qui peut flatter un titre mal couvert par Morningstar.
