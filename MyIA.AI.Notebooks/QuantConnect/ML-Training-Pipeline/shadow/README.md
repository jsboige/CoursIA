# Suivi en ombre des stratégies candidates

Expérience 5c de #18907, outillée par #18923.

Un backtest se refait autant de fois qu'on veut : on finit toujours par trouver la variante qui gagne sur le passé. Le suivi en ombre sépare l'idée de son évaluation. Une candidate est **gelée** à une date D, puis rejouée chaque mois sur des données qui n'existaient pas quand elle a été écrite. Au bout de quelques mois, le CSV montre comment elle s'est comportée hors de l'échantillon qui a servi à la choisir.

## Les trois règles

1. **Geler.** À la date D, la candidate entre dans le registre avec le SHA du commit, ses paramètres, son hypothèse de frais et D. Son code ne change plus.
2. **Rejouer.** Chaque mois, chaque candidate gelée est rejouée de D à la date du passage, avec son code gelé. Une ligne s'ajoute au CSV.
3. **Ne rien retirer.** Une candidate qui perd reste suivie. La modifier crée une **nouvelle** candidate, avec un nouvel identifiant et un nouveau D ; l'ancienne continue d'être rejouée.

L'outil `scripts/shadow_replay.py` rend ces règles mécaniques :

| Règle | Ce qui la fait tenir |
|---|---|
| Geler | chaque entrée du registre porte une empreinte de ses champs ; une entrée modifiée à la main est refusée |
| Rejouer avec le code gelé | candidate locale : le point d'entrée tourne dans un worktree détaché au SHA gelé, dans un processus à part ; candidate QC : `plan-qc` extrait les fichiers du projet au SHA gelé, avec leurs empreintes. Le code courant n'est jamais rejoué |
| Ne rien retirer | une ligne du CSV dont la candidate a disparu du registre est refusée ; `freeze` refuse un identifiant déjà pris |
| Un passage par mois | le CSV ne s'écrit qu'en ajout, et refuse un second passage de la même candidate dans le même mois |

Toute commande commence par `validate` : si le registre ou le CSV viole une règle, rien n'est rejoué.

Limite : seul le code est gelé. L'environnement Python (versions de numpy, pandas et des autres bibliothèques) est celui de la machine qui rejoue, ou la version de LEAN du jour pour une candidate QC. Un écart entre deux passages peut donc venir d'une mise à jour de bibliothèque ou de moteur ; le noter dans la PR du passage quand l'environnement a changé.

## Fichiers

| Fichier | Contenu |
|---|---|
| `registry.json` | les candidates gelées (créé par le premier `freeze`) |
| `passes.csv` | une ligne par candidate et par passage, en ajout seul |
| `failures.csv` | une ligne par passage local en échec, en ajout seul (créé par le premier échec) |
| `qc_example/main.py` | candidate QC d'exemple, qui montre le contrat d'une candidate QuantConnect (pas une candidate à suivre) |
| `league_members.json` | séries de la matrice de corrélation de la ligue (#19821, brique 4) : une variante mesurée par stratégie, avec son issue et sa PR de mesure |

Les séries journalières complètes ne vont pas dans le dépôt : `--series-dir` les écrit dans un dossier externe, dont le chemin se cite dans la PR du passage.

Colonnes de `passes.csv` :

| Colonne | Définition |
|---|---|
| `candidate`, `sha`, `frozen_on` | l'identité gelée, recopiée du registre |
| `pass_date` | date du passage |
| `period_end` | dernière séance clôturée rendue par la candidate pour `end = pass_date` ; bornée par le harnais à `frozen_on ≤ period_end ≤ pass_date`, sans décalage fixe — c'est la donnée disponible qui décide : un passage un lundi s'arrête au vendredi précédent, un passage en semaine peut atteindre la veille |
| `n_days` | nombre de séances de D à `period_end` ; D est fixe au gel et la fenêtre ne se tronque jamais, donc `n_days` ne fait que croître — par blocs d'environ 21 séances par mois, au rythme des jours de semaine des passages (aucune fenêtre n'est sélectionnable) |
| `sharpe_net` | moyenne / écart-type (ddof = 1) × √252 des rendements journaliers nets, taux sans risque nul ; vide si l'écart-type est nul |
| `cagr` | produit des (1 + r) à la puissance 1 / années, moins 1 ; années = jours calendaires entre la première et la dernière séance, divisés par 365,25 |
| `max_drawdown` | minimum de équité / maximum courant − 1 |
| `turnover` | rotation journalière moyenne (fraction de l'équité échangée) |
| `fees` | coût de transaction cumulé, en fraction de l'équité de départ |
| `fee_model` | hypothèse de frais recopiée du registre |

Sharpe, CAGR et pire baisse viennent de `scripts/strategy_metrics.py`, le module que partage aussi le verdict de la 5a (`voltarget_strategy_verdict.py`, #18943) : une candidate suivie en ombre se compare directement à ses chiffres.

## Contrat d'une candidate locale

Le point d'entrée s'écrit `chemin/module.py:fonction`, relatif à la racine du dépôt. La fonction reçoit `start` et `end` (dates ISO) et les paramètres du registre ; elle rend un dictionnaire :

| Clé | Contenu |
|---|---|
| `dates` | les séances, au format ISO |
| `net_returns` | rendements journaliers nets de frais, un par séance |
| `turnover` | rotation journalière, une valeur par séance |
| `fees` | coût cumulé sur la période, en fraction de l'équité de départ |

Les imports voisins du module (`from realized_variance import ...`) sont résolus dans le code gelé.

## Contrat d'une candidate QuantConnect

Le point d'entrée s'écrit `chemin/du/projet:identifiant`, où le chemin est le dossier du projet dans le dépôt et l'identifiant celui d'un projet QC **dédié au suivi en ombre** : chaque passage y pousse le code gelé et écrase ce qui s'y trouve. Ce projet vit sur le compte perso : l'espace QC sponsorisé de l'école ramène la fin d'un backtest à J-90, sans erreur, et chaque passage y serait refusé (#28997). Tous les fichiers `.py` du dossier sont poussés, chacun sous la limite de 64 000 caractères d'un fichier de projet QC.

L'algorithme respecte trois règles ; `qc_example/main.py` les montre sur un 60/40 rebalancé chaque mois :

1. **Dates en paramètres.** `start` et `end` (ISO) viennent de `get_parameter`, sans valeur par défaut : un backtest lancé sans eux échoue au lieu de tourner sur une période implicite. Les deux noms sont réservés : un paramètre de registre qui les porte est refusé.
2. **Une clôture par séance, à sa date.** À chaque clôture, la valeur du portefeuille va dans le graphique `shadow`, séries `e0` à `e4` à tour de rôle. Une série unique serait rééchantillonnée par QC sur sa propre grille ; cinq séries entrelacées gardent chaque point à sa séance (#18939). Une candidate crypto souscrit sans remplissage vers l'avant (`fill_forward=False`) : un passage lancé avant minuit UTC recevrait sinon, à la date du passage, une barre qui répète la clôture de la veille (#24153). Pour les actions, même garde côté candidate : la barre journalière des toutes dernières séances d'un passage n'est pas toujours encore publiée, et Lean la recopie vers l'avant — une candidate qui trace dans `on_data` saute une barre recopiée (`data.bars[spy].is_fill_forward`), sans quoi le passage mesure des séances plates (backtest `273d04de` du 2026-11-20, retiré de #27480 ; garde posée dans `ShortUnprofitableIntl-QC`, #27482). Une candidate gelée avant cette garde, comme `short-intl-v2`, n'en bénéficie pas : pour elle, la même situation est refusée au moment d'`ingest-qc`, sur le graphique `Benchmark` du backtest (voir la liste des refus).
3. **Les coûts, tracés par la candidate.** Au même moment, `fees` (frais cumulés / valeur de départ) et `turnover` (somme des montants exécutés / valeur du portefeuille au moment de l'exécution). `read_backtest` ne rend que les totaux de fin de backtest, pas une valeur par séance.

QC ne garde que dix séries tracées par backtest, tous graphiques confondus, et perd les dernières créées sans erreur. Le contrat en prend sept (`e0..e4`, `fees`, `turnover`) et laisse trois séries libres pour des contrôles ; au-delà, des séries du contrat peuvent disparaître (mesure du 2026-11-10, #24153 : douze séries, `e0` perdue).

`ingest-qc` refuse le passage quand :

- le backtest n'est pas terminé (`completed` différent de `true`), a échoué, ou ne porte pas le nom prévu par le plan ;
- les points d'équité, rangés par date, ne se succèdent pas `e0`, `e1`, … `e4`, `e0` : un point perdu ou en trop casse ce cycle. C'est aussi ce qui arrive si QC tronque ou rééchantillonne une série trop longue ; le passage est alors refusé, jamais calculé sur une courbe incomplète ;
- deux points tombent sur la même séance, ou l'équité sort de [D, date du passage] ;
- le graphique porte plus de points d'équité que le backtest n'a de dates de données (`tradeableDates`) : une barre recopiée par remplissage vers l'avant en est une cause mesurée (#24153) ;
- le dernier point de `fees` ou de `turnover` n'est pas sur la dernière séance ;
- le dossier du plan n'a pas de `benchmark.json`, ou son graphique `Benchmark` s'arrête avant la dernière clôture d'équité : sans ce témoin entier, la publication des dernières séances ne se lit pas ;
- le graphique `Benchmark` vaut 0.0 sur tous ses points et aucun témoin n'est donné. C'est le graphique de tout projet qui fixe le modèle de courtage IB sans appeler `set_benchmark` : mesure du 2026-11-27 sur `fs774`, `splits-lo`, `levetf-base`, `levetf-postfix` et `x775-lev1` ; `halloween-v2`, gelée avant #28893, est dans le même cas. Sans cotation, chaque séance se lirait figée. Le témoin est alors le dossier d'une autre candidate de la même passe (`--witness-dir`), dont le graphique `Benchmark` cote le marché. Son backtest est terminé, porte le nom prévu par son plan et a été lancé au plus tard en même temps que celui de la candidate (champ `created` de `read_backtest`) : une barre publiée quand le témoin l'a lue l'était encore pour la candidate lancée après lui. Les deux contrôles suivants se lisent alors sur le graphique du témoin. Un témoin donné à une candidate qui cote elle-même le marché est refusé : il n'y a qu'une lecture par passage ;
- les barres du benchmark des dernières séances n'étaient pas publiées au passage (à partir de deux séances de suite). Chaque point du graphique `Benchmark` porte la clôture de la séance de la veille, un point par jour de calendrier ; un point de jour de semaine qui répète celui de la veille dit que cette barre n'est pas arrivée et que Lean l'a recopiée. L'équité, elle, ne distingue pas une séance plate d'un portefeuille en liquidités. Une seule séance répétée reste admise : c'est aussi la forme d'un jour de marché fermé la veille du passage (backtest `273d04de`, #27482) ;
- le témoin de ces barres est incomplet. Un jour de semaine sans point autour des dernières séances est une rupture de couverture, pas un week-end : un écart qui ne laisse passer que des samedis et des dimanches garde la suite. De part et d'autre d'un trou, le graphique ne lit que le groupe — clôtures égales, toutes les séances du trou étaient figées ; clôtures différentes, au moins une était publiée, sans dire laquelle. Les séances du trou ne se comptent jamais avec celles d'avant. Le passage est refusé quand un scénario possible atteint deux séances de suite ; un graphique `Benchmark` qui s'arrête avant la date du passage laisse de même sa dernière séance sans lecture.

Les rendements journaliers sont ceux de la courbe d'équité, frais déjà déduits par QC ; la rotation journalière est la rotation cumulée divisée par le nombre de séances. Les définitions de Sharpe, CAGR et pire baisse sont celles du rejeu local. Le Sharpe de QC, lui, retranche un taux sans risque : les deux ne se comparent pas directement.

## Commandes

Depuis `ML-Training-Pipeline/` :

```bash
# Geler une candidate (le SHA est résolu en SHA complet, D vaut aujourd'hui par défaut)
python scripts/shadow_replay.py --registry shadow/registry.json --csv shadow/passes.csv \
  freeze --id <identifiant> --kind local --sha <commit> \
  --entrypoint <chemin/module.py:fonction> --params '{"cle": 1}' --fee-model "5bps notional"

# Vérifier registre et CSV
python scripts/shadow_replay.py --registry shadow/registry.json --csv shadow/passes.csv validate

# Lister les candidates dues pour le passage du jour
python scripts/shadow_replay.py --registry shadow/registry.json --csv shadow/passes.csv due

# Rejouer les candidates locales dues et ajouter leurs lignes
python scripts/shadow_replay.py --registry shadow/registry.json --csv shadow/passes.csv \
  replay-local --series-dir <dossier hors dépôt>

```

Lancées d'un autre dossier, ces commandes ne trouvent pas `shadow/registry.json` et s'arrêtent avec le code 1, comme `shadow_schedule.py plan`. Seul `freeze` accepte un registre absent : il le crée.

Une candidate locale en échec n'écrit aucune ligne et n'arrête pas la passe : la commande affiche `FAILED <identifiant>` avec la cause, rejoue les suivantes, puis rend le code 1. Chaque échec ajoute une ligne à `shadow/failures.csv` (candidate, SHA, date du passage, heure, cause), un journal en ajout seul qu'un rejeu réussi n'efface pas ; `--failures` change son emplacement. La candidate reste due et se rejoue plus tard dans le mois. Exemple mesuré le 23/12/2026 : `etf-rotation` échouait faute d'historique, parce que deux de ses six fonds, `EQUA.PA` et `EGRO.PA`, ne cotent plus à Paris depuis le 24/11/2026 (#34206).

Une candidate locale se gèle si ses lignes cotent encore. Son module déclare les lignes Yahoo qu'un passage télécharge par une fonction `symbols(**params)`, que `freeze` lit au SHA gelé avec les paramètres du registre. Une ligne sans aucune séance vivante parmi les cinq dernières avant D fait refuser le gel ; une séance est vivante si la ligne s'échange ou si sa clôture change. Le contrôle ne se contente pas de la date de la dernière cotation, parce que Yahoo prolonge un fonds fermé par des clôtures répétées de volume nul : au gel du 01/12/2026, `EQUA.PA` et `EGRO.PA` avaient encore une ligne datée du 30/11. Sans déclaration `symbols()`, le gel passe avec un `WARNING`. C'est le cas d'`emu_small_momentum`, dont la règle traite elle-même une série qui s'arrête.

Une candidate QC ne se gèle qu'après un backtest de contrôle sur son projet, lancé avant le gel par le MCP QuantConnect :

1. pousser dans le projet QC du point d'entrée les fichiers du projet au SHA à geler, puis compiler ;
2. `create_backtest` nommé `control-<identifiant>-<D>`, avec les paramètres `end` = D et `start` quelques mois plus tôt ;
3. relire `read_backtest` jusqu'à `completed: true` et enregistrer sa sortie dans `backtest.json`, dans un dossier de contrôle hors dépôt ;
4. `read_backtest_chart` avec `name` = `Benchmark`, sur la fenêtre du backtest, et `out_path` = `<dossier de contrôle>/benchmark.json`.

`freeze --kind qc` refuse le gel sans `--control-dir`, et aussi quand le contrôle n'est pas terminé, a échoué, ne porte pas ce nom, quand son graphique `Benchmark` vaut 0.0 partout (le projet n'appelle pas `set_benchmark`), quand ce graphique s'arrête après D (contrôle lancé avec `end` après D, contre son nom), ou quand il s'arrête plus de `QC_MAX_END_GAP_DAYS` jours avant D, la borne de `ingest-qc`. Ce dernier cas est celui de l'espace QC sponsorisé, qui arrête un backtest à J-90 sans erreur (#28997) : sans ce contrôle, le défaut ne se verrait qu'au premier passage, un mois après le gel, et tous les passages seraient refusés.

Le projet QC d'une candidate d'ombre vit donc sur le compte perso, jamais dans l'espace sponsorisé. Les quatre candidates gelées là en novembre (`halloween`, `halloween-v2`, `drk-kernel`, `drk-kernel-v2`) restent au registre, que le protocole ne vide jamais ; elles sont remplacées par des versions nouvelles gelées sur le compte perso.

### Les candidates retirées du plan — `shadow/retired.json`

« Ne rien retirer » interdit de quitter une candidate du registre ; il n'interdit pas de cesser de la **planifier**. Une candidate dont aucun passage ne peut aboutir — projet QC dans l'espace sponsorisé (fin de backtest à J-90, #28997), contrat de lecture des dates non respecté (#31996), fonds de l'univers fermé (#34206) — est donc exclue du plan par une liste à côté du registre, `shadow/retired.json`, en **ajout seul** : chaque entrée porte l'identifiant, le motif, la référence de l'issue qui a établi le motif, et la date de la décision. Ni le registre ni `passes.csv` ne bougent ; la liste se consulte et se complète, elle ne se réécrit jamais.

```bash
# Exclure une candidate du plan (le motif et la référence d'issue sont exigés)
python scripts/shadow_replay.py --registry shadow/registry.json --csv shadow/passes.csv \
  retire --id <identifiant> --reason "<motif>" --issue <#issue> --date <AAAA-MM-JJ>

# Le plan mensuel exclut les retirées et les nomme à part, avec leur motif
python scripts/shadow_schedule.py plan --on 2027-01-04
```

Une entrée dont l'identifiant est absent du registre est refusée (une exclusion qui planquerait une faute de frappe n'est pas une exclusion), de même qu'un identifiant déjà retiré, un champ manquant ou une date illisible. La liste est lue par défaut à l'emplacement du registre (`<registre>/retired.json`), et `--retired` permet d'en lire une autre.

```bash
# Candidate QC : geler avec son contrôle, puis préparer le passage (fichiers gelés + plan.json par candidate)
python scripts/shadow_replay.py --registry shadow/registry.json --csv shadow/passes.csv \
  freeze --id <identifiant> --kind qc --sha <commit> \
  --entrypoint <chemin/du/projet>:<identifiant QC> --fee-model "modèle de frais par défaut de QC" \
  --control-dir <dossier de contrôle>
python scripts/shadow_replay.py --registry shadow/registry.json --csv shadow/passes.csv \
  plan-qc --out-dir <dossier hors dépôt>
```

Entre `plan-qc` et `ingest-qc`, l'opérateur passe par le MCP QuantConnect (l'API QC ne s'appelle que par lui), avec les valeurs de `plan.json` :

1. pousser chaque fichier de `files/` dans le projet `qc_project_id` (`update_file_contents`, ou `create_file` pour un fichier absent du projet) ;
2. compiler (`create_compile`, `read_compile`), puis `create_backtest` avec `backtest_name` et `parameters` ;
3. relire `read_backtest` jusqu'à `completed: true` et enregistrer sa sortie dans `backtest.json`, dans le dossier du plan ;
4. `read_backtest_chart` avec `name` = `chart`, `start` = `chart_start`, `end` = `chart_end`, `count` = `chart_count` et `out_path` = `<dossier du plan>/chart.json` ;
5. la même lecture avec `name` = `benchmark_chart` (le graphique `Benchmark` du backtest) et `out_path` = `<dossier du plan>/benchmark.json`.

```bash
# Relire le passage et ajouter sa ligne
python scripts/shadow_replay.py --registry shadow/registry.json --csv shadow/passes.csv \
  ingest-qc --plan-dir <dossier hors dépôt>/<identifiant> --series-dir <dossier hors dépôt>
```

Une candidate dont le graphique `Benchmark` vaut 0.0 partout se rejoue **après** une candidate de la même passe qui cote le marché. Son passage se relit avec le dossier de celle-ci en témoin :

```bash
python scripts/shadow_replay.py --registry shadow/registry.json --csv shadow/passes.csv \
  ingest-qc --plan-dir <dossier hors dépôt>/<identifiant> \
  --witness-dir <dossier hors dépôt>/<témoin> --series-dir <dossier hors dépôt>
```

Un backtest à la fois, annoncé sur le tableau de bord de coordination : le quota d'appels QC est partagé par toute la flotte.

## Points d'entrée disponibles

| Point d'entrée | Ce qu'il rejoue | Paramètres |
|---|---|---|
| `MyIA.AI.Notebooks/QuantConnect/ML-Training-Pipeline/scripts/shadow_inverse_vol.py:inverse_vol` | la règle à inverse de la volatilité du harnais papier, sur SPY, QQQ, IEF et GLD, telle que l'expérience #19072 l'a mesurée ; rendements d'un investisseur en euros | `convention` : `"U"` (volatilité des cours en dollars) ou `"F"` (volatilité des cours convertis en euros) ; `target` : la cible de `inverse_vol_weights` (0,025 dans le verdict de #19072) |
| `MyIA.AI.Notebooks/QuantConnect/ML-Training-Pipeline/scripts/shadow_etf_rotation.py:etf_rotation` | la rotation mensuelle par momentum entre six poches d'actions UCITS cotées en euros, pré-inscrite dans #28992, avec repli sur une ligne d'attente monétaire | `top` : nombre de poches choisies (2) ; `look` et `skip` : fenêtre du momentum en fins de mois (9 et 1) ; `band` : écart de poids qui déclenche un ordre (0,02) ; `fee` : frais par unité de poids échangée (0,001) |
| `MyIA.AI.Notebooks/QuantConnect/ML-Training-Pipeline/scripts/shadow_emu_small_momentum.py:emu_small_momentum` | la sélection mensuelle par momentum 12-1 de petites capitalisations de la zone euro, pré-inscrite dans #28996, avec un filtre de tendance sur sa propre courbe et un repli sur la ligne d'attente | `universe` : fichier CSV des symboles figés au gel (colonne `symbol`) ; `top` : taille du panier (20) ; `look` et `skip` : fenêtre du momentum en fins de mois (12 et 1) ; `trend_filter` : filtre de tendance (vrai) ; `band` : écart de poids qui déclenche un ordre (0,01) ; `fee` : frais par unité de poids échangée (0,0025) |

Fonctionnement de `inverse_vol` :

- il importe `inverse_vol_currency.py` (règle du harnais, conversion en euros, simulation) au lieu de le recopier : une candidate gelée rejoue le code qui a produit le verdict de #19072 ;
- le portefeuille reste en liquidités jusqu'à la première séance à partir de D. Sa clôture porte l'allocation d'ouverture et ses frais ; viennent ensuite les dernières séances des mois terminés ;
- les séances rejouées vont de D inclus à la date du passage exclue : la séance du jour peut être encore ouverte quand le passage tourne ;
- fenêtre de volatilité, plafond par ligne, bande et frais sont ceux de #19072 ;
- les cours (Yahoo, ajustés des dividendes) sont téléchargés à chaque passage dans un dossier temporaire.

Fonctionnement de `etf_rotation` :

- la candidate de cette version est `etf-rotation-v2`. L'univers d'`etf-rotation`, gelée le 01/12/2026, contient deux fonds fermés en novembre 2026. #34206 les remplace par `QCEU.PA` (qualité) et `CG9.PA` (croissance), selon une règle écrite avant toute lecture de cours ; les paramètres de la rotation ne changent pas. `canary_rotation` et `canary_letter` importent les mêmes poches ;
- à chaque fin de mois, il classe six poches d'actions cotées à Paris (petites capitalisations de la zone euro, valeur, qualité, croissance, émergents, Japon) par leur momentum 9-1, le rendement de la fin de mois t-9 à la fin de mois t-1 ;
- les deux premières reçoivent chacune la moitié. Une poche choisie dont le momentum n'est pas strictement positif laisse sa moitié à la ligne d'attente (taux au jour le jour en euros) ;
- ouverture, fenêtre et calendrier des rotations sont ceux d'`inverse_vol` ; une ligne n'est retraitée que si son écart au poids cible atteint la bande ;
- le calendrier est celui des séances communes aux six poches, et la ligne d'attente, cotée sur une autre place, y est reportée à sa dernière clôture ;
- une poche sans ses neuf fins de mois d'historique arrête le passage en erreur : la règle ne se replie jamais sur moins de poches.

Fonctionnement de `emu_small_momentum` :

- l'univers est une liste de symboles Yahoo figée au gel, dans un fichier CSV passé en paramètre. `scripts/shadow_emu_universe.py` la constitue selon la procédure écrite dans #28996 (voir ci-dessous) ;
- à chaque fin de mois, il classe les actions par leur momentum 12-1, de la fin de mois t-12 à la fin de mois t-1. Une action est classée si elle a ses deux clôtures d'ancrage et si elle cote encore à la fin de mois du signal ; une clôture de plus de cinq séances ne compte pas ;
- les 20 premières reçoivent chacune 5 %, l'ordre alphabétique des symboles départageant les égalités ;
- le filtre de tendance lit le momentum 12-1 de la courbe papier du panier non filtré, qui enchaîne hors frais le rendement à parts égales du panier choisi le mois précédent. S'il n'est pas strictement positif, tout va à la ligne d'attente ;
- le calendrier est l'union des séances des actions : un jour où sa place est fermée, une action garde sa dernière clôture. Une action dont la série s'arrête rapporte ensuite le rendement de la ligne d'attente jusqu'à la rotation suivante, où sa sortie est traitée ;
- ouverture, fenêtre, bande et frais suivent la mécanique d'`etf_rotation`, au moteur de simulation d'`inverse_vol_currency.py` ;
- moins de 20 actions classables, ou une courbe papier sans ses 13 fins de mois, arrêtent le passage en erreur : la règle ne se replie jamais sur un panier plus petit.

Constitution de l'univers à D (`scripts/shadow_emu_universe.py`) :

```bash
python scripts/shadow_emu_universe.py --d <D> --out shadow/emu-small-universe-<D>.csv
```

- la source est le fichier des positions de l'iShares MSCI EMU Small Cap UCITS ETF, lu sur l'API de l'émetteur, qui publie la dernière version et quelques versions de fin de mois. L'outil prend la plus récente strictement avant D, et refuse une version de plus de sept jours avant D ;
- il applique ensuite les étapes de #28996 dans l'ordre : lignes d'actions seules, place de cotation principale (champ `exchange` du fichier) traduite en suffixe Yahoo, série Yahoo existante, 13 fins de mois de clôtures avant D, puis les 150 actions de plus forte valeur échangée médiane sur les 63 séances avant D. S'il en reste moins de 60, il s'arrête en erreur et n'écrit rien ;
- une action cotée hors des places de la procédure n'a pas de suffixe et sort à l'étape de la place ; une seconde ligne qui donne le même symbole Yahoo sort aussi à cette étape ;
- il écrit le CSV de l'univers (colonne `symbol`, lue par `emu_small_momentum`) et, à côté, `<fichier>.report.json` : date du fichier source, puis, pour chaque étape, les comptes gardés et écartés avec les titres écartés. Ce rapport va au registre de l'ombre avec le gel ;
- `--holdings` rejoue la constitution sur un fichier de positions déjà téléchargé.

## Corrélation hebdomadaire de la ligue

`scripts/league_correlation.py` corrèle les courbes de capital déjà mesurées sur QC Cloud, lues dans les traces (`chart.json`, graphique `shadow`), sans relancer de backtest. Chaque série devient une suite de rendements hebdomadaires arrêtés au vendredi, pour que les séries crypto, qui ont des points le week-end, se comparent aux séries actions. Chaque paire reçoit une corrélation de Pearson sur ses semaines communes et un intervalle par bootstrap circulaire par blocs apparié. Le protocole est écrit dans #20083.

```bash
python scripts/league_correlation.py --traces-root <dossier des traces> --against spy --json matrice.json
```

`--against` rapporte chaque série à un membre et la place par rapport au seuil de 0,7 de la règle d'entrée du panier, sans décider de l'entrée. La colonne « Investies » donne la part de semaines où la stratégie n'était pas en liquide : une corrélation proche de zéro se lit sur ces seules semaines.

Le cœur actions n'a pas de trace QC : c'est la règle de volatilité inverse du harnais paper (#19072). `scripts/league_core_series.py` calcule sa série hors QC, par le point d'entrée de l'ombre, et l'écrit dans `series.csv` ; le membre `core-equity` la lit avec `"kind": "local"`. La règle y est tenue sur un compte en USD, comme les autres membres : compté en euros, le cœur porterait le change EUR/USD sur sa liquidité, et sa corrélation aux autres membres baisserait de 0,19 en moyenne (#20365).

```bash
python scripts/league_core_series.py --out <traces>/20365-league-core/core-equity \
    --closes-dir <traces>/20365-league-core/closes
```

Les candidates d'ombre `etf-rotation-v2` (#34206) et `canary-rotation` (#29376) n'ont pas de trace QC. `scripts/league_local_series.py` rejoue leur point d'entrée d'ombre (`replay`) et écrit leur `series.csv`. Ce sont des comptes en euros : par défaut, la série est convertie en USD, mêmes positions valorisées en dollars, pour que la matrice ne mesure pas le change EUR/USD en même temps que la stratégie. `--account eur` garde la lecture d'un investisseur en euros, en sensibilité. Le membre `etf-rotation` de la matrice garde la série déposée le 30/11/2026, sur l'univers d'avant #34206 : les mesures publiées la lisent.

Le membre `etf-rotation-v2` entre dans la matrice le 24/12/2026 : sa série est déposée dans `<traces>/34206-etf-rotation-v2/strategy` (522 séances du 02/12/2024 au 23/12/2026, compte en USD), sur l'univers sans fonds fermés — `QCEU.PA` et `CG9.PA` remplacent `EQUA.PA` et `EGRO.PA` (#34206). Le `provenance.json` du dépôt porte l'empreinte des huit séries de cours lues et celle de la série produite (`b84c4da4…`), ainsi que le commit du code rejoué (`e6d67e08`). Le panier de la matrice passe de 35 à 36 membres ; l'ancien membre `etf-rotation` reste, sur son univers d'avant #34206, et les mesures publiées le lisent.

```bash
python scripts/league_local_series.py etf-rotation-v2 --end <fin exclue> \
    --out <traces>/34206-etf-rotation-v2/strategy --closes-dir <traces>/34206-etf-rotation-v2/closes
```

### Stabilité de la corrélation

`scripts/league_corr_stability.py` demande si une corrélation lue dans le passé reste utile au trimestre suivant, sur le pool et aux décisions trimestrielles de la relégation (section suivante). Il pose deux questions séparées :

- **P, persistance** : à chaque décision, les paires du quintile bas de corrélation passée (104 semaines, au moins 52 communes) restent-elles moins corrélées que l'ensemble des paires sur le trimestre suivant ? Le script rend l'écart moyen, sa rétention (la part de l'écart passé qui subsiste) et le plafond de bruit de cette rétention, c'est-à-dire la rétention attendue si les corrélations vraies ne bougeaient pas ;
- **Q, qualité** : les poches peu corrélées au reste du pool font-elles, seules, un Sharpe plus faible au trimestre suivant ? Le script rend la corrélation de Spearman entre la corrélation passée moyenne d'une poche et son Sharpe du trimestre suivant, puis la même lecture avec le score de formation.

Chaque question est testée par inversion de signe sur les valeurs par décision, avec Holm sur les deux. Une série plate sur une fenêtre (poche en liquide) n'a pas de corrélation : ses paires sortent de la décision, et le rapport donne le nombre de paires et de poches mesurables. Protocole et grille pré-inscrits dans #31325 ; résultats dans le body de la PR qui a livré le script.

```bash
python scripts/league_corr_stability.py --traces-root <dossier des traces> --json mesure.json
```

## Relégation trimestrielle des poches

`scripts/league_relegation.py` rejoue, sur les mêmes séries hebdomadaires, un panier de M poches où les plus faibles au Sharpe des 52 dernières semaines cèdent leur place à des challengers à chaque fin de trimestre. Le panier est comparé à quatre règles : détenir tout le pool, garder les meilleures choisies une fois, sortir une poche de son enveloppe historique, remplacer au hasard (témoin négatif). Le protocole, les seuils et les verdicts sont pré-inscrits dans #30403 ; la mesure et son verdict sont dans le body de la PR qui a livré le script.

```bash
python scripts/league_relegation.py --traces-root <dossier des traces> --json mesure.json
```

## Coût fixe d'un nœud par poche

`scripts/league_fixed_cost.py` ajoute à la mesure précédente le coût fixe annuel de l'hébergement d'une poche, un nœud par algorithme. Le capital s'exprime en multiples R du coût annuel d'un nœud : le script ne lit et n'écrit aucun montant. Il rend la courbe de diversification d'un panier tiré au hasard, le nombre de poches qui maximise le Sharpe net à chaque R, le seuil R_10 au-delà duquel un panier de dix poches perd au plus 0,10 de Sharpe à ses coûts fixes, et l'écart avec un seul algorithme composite qui porte toutes les poches sur un nœud. Protocole et grille de lecture pré-inscrits dans #30494 ; résultats dans le body de la PR qui a livré le script.

```bash
python scripts/league_fixed_cost.py --traces-root <dossier des traces> --json mesure.json
```

## Plancher de commission par ordre

`scripts/league_commission_floor.py` reprend les paniers de la relégation et facture chaque ordre `max(minimum par ordre, taux × montant)`. Un rebalancement à parts égales passe M + k ordres par décision, dont M − k petits ajustements de dérive : ce sont eux que le minimum frappe en premier. Le capital s'exprime en multiples R_c du minimum par ordre et le taux parcourt une grille générique : le script ne lit et n'écrit aucun montant ni aucun tarif. Il rend le nombre d'ordres par décision et la taille des ajustements, la commission annuelle selon M et R_c, et le seuil R_c^10 au-delà duquel un panier de dix lignes perd au plus 0,10 de Sharpe au minimum par ordre, en comptant tous les ordres puis les seuls échanges (ce que coûterait une bande qui saute les ajustements). Protocole et grille de lecture pré-inscrits dans #30641 ; résultats dans le body de la PR qui a livré le script.

```bash
python scripts/league_commission_floor.py --traces-root <dossier des traces> --json mesure.json
```

## Bande de rebalancement exacte

`scripts/league_band.py` rejoue les mêmes paniers avec une bande de tolérance β : à chaque décision, une ligne tenue n'est pas ajustée tant que son poids reste dans `1/M ± β/M` ; les sorties sont vendues, les entrées achetées, et le reste de l'allocation va à parts égales aux lignes qui passent déjà un ordre. β = 0 redonne le rebalancement complet, β = ∞ la version exacte des seuls échanges que `league_commission_floor.py` approchait. Le script rend le coût de dérive (Sharpe brut perdu face au rebalancement complet), les ordres par an, la perte nette L(β, R_c) au minimum par ordre et son seuil R_c^10 par largeur de bande, l'erreur de l'approximation des seuls échanges, et un témoin négatif qui saute autant d'ajustements sur des lignes tirées au hasard. Il rend aussi, hors pré-inscription, le seuil du plancher seul (perte mesurée à β fixé, dérive exclue), le poids maximal atteint par une ligne et le témoin rejoué à β = 0,5. Protocole et grille de lecture pré-inscrits dans #30699 ; résultats dans le body de la PR qui a livré le script.

```bash
python scripts/league_band.py --traces-root <dossier des traces> --json mesure.json
```

### Plafond de position

`scripts/league_band_cap.py` ajoute à la bande un plafond κ, exprimé en multiples de 1/M. À chaque décision, une ligne tenue restée dans la bande mais au-dessus de κ/M revient à 1/M (`league_band.execute(cap=κ)`). κ = ∞ redonne la bande seule, à l'identique. Le script croise β et κ sur `releg_10` et `tout` et rend, pour chaque case :

- les ordres par an ;
- le coût de dérive ;
- la perte nette à R_c = 1 000 ;
- le poids maximal d'une ligne ;
- la part des lignes ramenées par le plafond.

Il confronte ensuite « courir sous plafond » (β = ∞, κ = 2) à la bande bornée (β = 0,5) par un bootstrap apparié par blocs de la différence de Sharpe. Un témoin négatif réajuste autant de lignes, mais tirées au hasard. Le contrôle positif (κ = ∞ contre les valeurs relevées avant la mesure) arrête la lecture en cas d'écart, avec le code de sortie 3. Protocole et lectures pré-inscrits dans #31105 ; résultats dans le body de la PR qui a livré le script.

```bash
python scripts/league_band_cap.py --traces-root <dossier des traces> --json mesure.json
```

### Persistance des scores

`scripts/league_persistence.py` pose la question qui précède toute relégation au score : le classement passé des poches prédit-il leur trimestre suivant ? À chaque fin de trimestre, il calcule la corrélation de rang (IC de Spearman) entre le Sharpe des h dernières semaines (h = 13, 26, 52, 104, 156) et le Sharpe des 13 semaines suivantes, sur toutes les poches du pool, puis teste la moyenne des IC par un test t (un IC par décision), avec Holm sur les horizons dans chaque sens. Il rend un verdict parmi PERSISTANCE, ANTI-PERSISTANCE, MIXTE et SANS PERSISTANCE MESUREE, puis, en descriptif, l'IC à 52 semaines d'avenir, l'IC sur le rendement cumulé et l'écart entre tiers supérieur et inférieur. Les tests vérifient la calibration de la grille sur du bruit pur. Protocole, amendement de l'inférence et grille pré-inscrits dans #31210 ; résultats dans le body de la PR qui a livré le script.

```bash
python scripts/league_persistence.py --traces-root <dossier des traces> --json mesure.json
```

### Roulement par variété

`scripts/league_variety.py` garde la règle `enveloppe` de la relégation (sorties au critère de risque, ancienneté minimale, frais) et ne change que le choix des entrantes : à chaque sortie, la remplaçante est prise sur le banc pour sa plus faible corrélation moyenne avec les poches présentes, lue sur les 104 dernières semaines connues à la décision. Il compare cette règle à l'entrée au score et à un témoin qui tire les entrantes au hasard, puis rend, en descriptif, la corrélation moyenne du panier, les remplacements par an, l'écart avec `tout` et `fixe`, et une variante qui construit aussi le panier initial par variété. Les crochets `entry` et `initial` de `league_relegation.simulate` portent la règle ; sans eux, la relégation reste celle de #30403. Protocole et grille pré-inscrits dans #31253 ; résultats dans le body de la PR qui a livré le script.

```bash
python scripts/league_variety.py --traces-root <dossier des traces> --json mesure.json
```

Trois points de lecture :

- **Deux fenêtres.** Le panel couvre la fenêtre commune du pool (clé `window` du JSON) ; la première décision attend les 52 semaines de formation de `league_relegation` (`FORMATION`), et l'évaluation (clé `evaluation`) commence la semaine suivante. Sur le pool de #30852 : panel du 2018-05-11 au 2026-06-26, première décision le 2019-06-28, évaluation du 2019-07-05 au 2026-06-26, 28 décisions.
- **Paire non mesurable : arrêt, pas exclusion.** Dès qu'une candidate du banc a moins de 52 semaines communes avec une poche du panier, `greedy_entrants` lève une erreur et la mesure s'arrête ; la candidate n'est pas écartée en silence. Sur un pool dont toutes les poches couvrent la fenêtre commune, le cas ne se présente pas : la mesure de #31253 va à son terme. Un pool à entrantes récentes demanderait de choisir d'abord, dans une pré-inscription, entre exclure la candidate et arrêter.
- **La corrélation du panier est lue dans l'échantillon.** La corrélation moyenne rendue en descriptif se lit dans la même fenêtre passée de 104 semaines que celle que la règle minimise. Sa baisse confirme le mécanisme, sans mesurer si la faible corrélation tient au trimestre suivant.

## Cadence

Un passage par mois, à la première séance du mois. Les lignes d'un passage vont dans **une seule PR**, avec ce que le passage change dans ce document : une ligne de CSV est une PR trop fine pour s'ouvrir seule (§A bis de la discipline de review). Un passage refusé par `ingest-qc` se rejoue dès que la séance est publiée, et sa ligne rejoint `passes.csv` dans la PR qui la porte. La PR cite la sortie de `validate` et le dossier des séries.

## Ce qui n'est pas encore là

- **Les candidates dues** : `btc-voltarget-v2` a eu son premier passage accepté le 2026-11-15 (`passes.csv`). `short-intl-v2` a eu le sien le 2026-11-22 (`passes.csv`, fin de période 2026-11-20, 6 séances). Un premier essai, daté du 2026-11-20, avait été retiré de #27480 : les barres journalières des dernières séances n'étaient pas encore publiées et le backtest mesurait des séances plates. La garde est posée côté candidate (règle 2, #27482) et côté harnais (`ingest-qc` refuse un passage dont les barres du benchmark n'étaient pas publiées). `drk-kernel` et `halloween`, gelées le 2026-11-08, sont hors contrat (dates lues par défaut, ni `fees` ni `turnover`, projet de la mesure publiée au point d'entrée) : la correction est livrée sur `main` (#27482), leur gel en `drk-kernel-v2` et `halloween-v2` sur un projet dédié est fait (2026-11-22, SHA `fc56eec4cc09`) ; leur projet vit dans l'espace QC sponsorisé, qui ramène la fin du backtest à J-90 : leurs passages seront refusés (#28997). `halloween-v3` est re-gelée le 2026-11-28 sur un projet du compte perso, contrôle passé ; `drk-kernel-v3` a reçu la garde de la règle 2 dans `DeterministicRiskKernel-QC` (#29001) et est gelée le 2026-12-01 sur un projet du compte perso ; gelée avant la date du passage de décembre, `due` la liste à ce passage. `btc-gate-settled` est gelée le 2026-11-28, directement sur un projet du compte perso. Un passage QC demande le MCP QuantConnect, absent de plusieurs sièges : sur un siège sans MCP, les candidates QC restent dues.
- **Les passages QC de décembre** : le 2026-12-04, `halloween-v3` et `btc-gate-settled` sont refusées par `ingest-qc`. Lancés ce jour-là à 22:36 et 22:40 UTC, leurs backtests ne lisent pas la clôture du 2026-12-03 dans le flux de QuantConnect : le graphique `Benchmark` recopie celle du 2026-12-02 (`738.86` pour SPY jusqu'à l'arrêt du backtest, `666.26` pour QQQ du 2026-12-03 à minuit jusqu'à cet arrêt). Les candidates locales dues (`etf-rotation`, `emu-small-h1`, `emu-small-h2`, `emu-small-h3`) ont alors leur ligne dans `passes.csv`. Le 2026-12-13, les deux passages refusés sont rejoués et acceptés, et `drk-kernel-v3` reçoit son premier passage (trois lignes de `passes.csv`, fin de période 2026-12-11, 9, 9 et 8 séances). `btc-voltarget-base` n'est pas tentée : son code gelé le 2026-10-17 lit `start` et `end` avec une valeur par défaut, contrairement à la règle 1.
- **Le rythme automatique** (étape 3 de #18923) : le décideur existe (`scripts/shadow_schedule.py`), aucun déclencheur planifié ne l'appelle — la cadence est encore tenue à la main.

Un passage pris en cours de mois plutôt qu'à la première séance ne fausse pas la lecture : la fenêtre hors échantillon ne fait que s'allonger de D à la date du passage, et `due` ne l'ouvre qu'une fois par mois et par candidate.
