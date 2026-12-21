# Suivi en ombre — que vaut une stratégie après le jour où on l’a choisie ?

[↑ Apprentissage sur les marchés](../README.md) · [Registre](registry.json) · [Passages acceptés](passes.csv) · [Retraits motivés](retired.json)

Le 16 octobre 2026, la première ligne de `levetf-base` affiche une croissance annualisée de −99,74 %. Combien de temps a-t-on observé cette stratégie ? Dans la même ligne, la colonne `n_days` indique **trois rendements**. Le calcul prolonge sur une année le rythme d’une période très courte. Pour savoir ce qui est arrivé ensuite, il faut résister à la tentation de corriger aussitôt la stratégie et lui laisser rencontrer de nouvelles séances.

C’est le principe du suivi en ombre. On choisit une règle, on fixe sa version et ses paramètres à une date D, puis on la rejoue à intervalles réguliers depuis D. On conserve les mauvais résultats comme les bons. Entre deux lectures, la fenêtre s’allonge. Pour tester une amélioration, on inscrit une autre candidate avec sa propre date de départ.

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture). Pour commencer, retrouvez [les trois lignes d’une même candidate](#retrouver-une-expérience-dans-le-csv). Pour préparer un passage, vérifiez [ce que le registre autorise](#vérifier-le-registre-et-préparer-un-passage), puis choisissez le [rejeu local](#rejouer-une-candidate-locale) ou [QuantConnect](#rejouer-une-candidate-quantconnect). Pour étudier l’effet de plusieurs stratégies dans un portefeuille, passez à [la ligue](#de-la-candidate-au-portefeuille).

## Retrouver une expérience dans le CSV

Dans [passes.csv](passes.csv), filtrez `candidate` sur `levetf-base`. Les passages du 16 octobre, du 2 novembre et du 1er décembre s’arrêtent respectivement les 15 octobre, 30 octobre et 1er décembre. Le nombre de rendements passe de 3 à 14 puis à 35. L’identifiant de révision `sha` et la date de gel `frozen_on` restent les mêmes. Le deuxième calcul recouvre le premier. Additionner les performances des trois lignes compterait certaines séances plusieurs fois.

| Colonnes | Lecture | Ce qu'on y apprend |
|---|---|---|
| `candidate`, `sha`, `frozen_on`, `fee_model` | Retrouver dans [registry.json](registry.json) le code, les paramètres et l’hypothèse de coûts de cette version. | Une amélioration décidée après une première observation mérite une nouvelle date de départ. |
| `pass_date`, `period_end` | Comparer le jour du passage à la dernière clôture exploitable. | La fin mesurée reste entre le gel et le passage inclus. Elle peut coïncider avec le passage, ou s’arrêter à une séance antérieure. |
| `n_days` | Compter les rendements nets utilisés. En local, la fonction en rend un par date. Sur QuantConnect, deux valorisations consécutives donnent un rendement. | Une courbe de dix valorisations fournit neuf variations. Le nombre de jours calendaires peut encore être différent. |
| `sharpe_net` | Diviser la moyenne des rendements nets par leur écart-type d’échantillon et multiplier par la racine de 252. La case reste vide si la dispersion est nulle. | Le calcul prend un taux sans risque nul. L’indicateur affiché par la plateforme en retranche un. |
| `cagr`, `max_drawdown` | Annualiser la croissance composée sur la durée calendaire entre première et dernière dates, en années de 365,25 jours. Pour la pire baisse, rapporter chaque valeur à son plus haut antérieur, capital initial compris, puis retrancher un. | La première mesure extrapole un rythme. La seconde décrit la plus forte perte depuis un sommet sur le trajet observé. |
| `turnover`, `fees` | Lire la fraction moyenne du portefeuille échangée par jour et le cumul des frais rapporté au capital initial. | Distinguer une moyenne de rotation d’un coût cumulé. Les rendements intègrent déjà les frais. |

Le [calcul des métriques](../scripts/strategy_metrics.py) sert aussi à [l’étude du ciblage de volatilité](../scripts/voltarget_strategy_verdict.py). Pour comparer les résultats, alignez également les périodes, la devise et le modèle de coûts. La révision fige le code de la candidate. Les révisions des cours, les bibliothèques Python et la version de LEAN peuvent encore varier d’un passage à l’autre.

## Vérifier le registre et préparer un passage

Toutes les commandes ci-dessous partent de `MyIA.AI.Notebooks/QuantConnect/ML-Training-Pipeline/`. Les trois premières lectures ne lancent aucun test de marché. En Bash, gardez les chemins du registre dans un tableau pour les réutiliser.

```bash
suivi=(python scripts/shadow_replay.py --registry shadow/registry.json --csv shadow/passes.csv)
"${suivi[@]}" validate
"${suivi[@]}" due --pass-date 2026-12-21
python scripts/shadow_schedule.py plan --on 2027-01-04
```

Le [programme de rejeu](../scripts/shadow_replay.py) contrôle les empreintes des entrées, la cohérence des lignes avec le registre et la [liste des retraits](retired.json). Une candidate est due si elle a été gelée **avant** la date demandée, si elle n’est pas retirée et si aucune ligne ne couvre déjà ce mois. Une date passée interroge le registre disponible aujourd’hui. Elle ne reconstitue pas un ancien état Git du registre.

Sur la version qui contient les passages du 13 décembre 2026, `validate` rapporte 24 candidates, 34 passages et 5 retraits. La liste due le 21 décembre est vide. En changeant de mois, le [plan du 4 janvier 2027](../scripts/shadow_schedule.py) prévoit six candidates locales et treize sur la plateforme. Ce plan donne une estimation de la charge, sans déclencher le travail.

### Pourquoi une ligne peut manquer

Le 4 décembre, les contrôles de publication ont écarté les passages de `halloween-v3` et `btc-gate-settled`. La clôture attendue du 3 décembre manquait dans le flux. Leurs lignes acceptées le 13 décembre s’arrêtent toutes deux le 11 et portent neuf rendements. À la même date, `drk-kernel-v3` en fournit huit. Un passage refusé peut donc être repris lorsque les cours sont publiés.

Le cas des anciennes versions de `halloween` et `drk-kernel` est différent. Leurs projets dans un espace sponsorisé ramenaient la fin du calcul à environ 90 jours avant la demande. Ces quatre entrées restent consultables, mais ont quitté le calendrier. Une autre candidate, `btc-voltarget-base`, acceptait des dates implicites. Elle a été remplacée par `btc-voltarget-v2`. Chacune des cinq décisions du 15 décembre est motivée dans `retired.json`.

Un retrait documente une impossibilité de poursuivre le protocole. Une mauvaise performance reste une observation à conserver. Pour enregistrer une décision établie, renseignez les variables d’identification, le motif, la référence et la date dans la commande suivante. Celle-ci **ajoute une entrée** à la liste de retrait, sans effacer le registre ni le CSV.

```bash
"${suivi[@]}" retire --id "$identifiant" --reason "$motif" \
    --issue "$reference" --date "$date_decision"
```

Un identifiant inconnu, une seconde exclusion du même identifiant ou une date illisible provoquent un refus. Par défaut, la liste est voisine du registre. L’option globale `--retired` permet de désigner une autre liste.

## Approfondissements — Licence et Master

### Rejouer une candidate locale

Le point d’entrée a la forme `chemin/module.py:fonction` depuis la racine Git. La fonction reçoit `start`, `end` et les paramètres inscrits au registre. Elle retourne un dictionnaire avec trois séries de même longueur, `dates` au format ISO, `net_returns` et `turnover`, ainsi que le scalaire `fees`. Conservez au moins deux rendements et deux dates distinctes pour le calcul des métriques.

Le bloc suivant décrit les opérations d’écriture. Définissez au préalable un identifiant neuf, la révision Git, le point d’entrée, les paramètres JSON, le modèle de frais et les dates ISO. Choisissez pour `series` un répertoire extérieur au dépôt. Le gel résout la révision complète et prend la date du jour si `--frozen-on` est omis. Le rejeu traite **toutes les candidates locales dues** à la date indiquée.

```bash
"${suivi[@]}" freeze --id "$identifiant" --kind local --sha "$revision" \
    --entrypoint "$entree" --params "$parametres" --fee-model "$frais" --frozen-on "$gel"
"${suivi[@]}" replay-local --pass-date "$passage" --series-dir "$series"
```

Le programme ouvre une copie de travail Git détachée à la révision gelée et appelle le module dans un autre processus. Les imports voisins viennent de cette copie. Chaque ligne admise s’ajoute à `passes.csv`. Les séries journalières complètes restent à part. Les exemples locaux peuvent télécharger de nouveau les cours ajustés et excluent la borne de fin demandée.

#### De la volatilité au choix des titres

- [Volatilité inverse](../scripts/shadow_inverse_vol.py). Les deux variantes sur SPY, QQQ, IEF et GLD rendent le résultat d’un investisseur en euros. `ivol-U` estime la volatilité en dollars et `ivol-F` après conversion en euros, avec une cible de 0,025. La [simulation commune](../scripts/inverse_vol_currency.py) porte les plafonds, la bande de tolérance et les frais. La première clôture disponible depuis D supporte l’ouverture, puis viennent les fins de mois.
- [Rotation entre fonds](../scripts/shadow_etf_rotation.py). Six expositions en euros sont classées sur la variation entre les fins de mois `t−9` et `t−1`. Chacune des deux premières reçoit la moitié si sa variation est strictement positive. Sinon sa part va à la ligne monétaire. Les séances sont communes aux six fonds et le dernier cours connu est utilisé pour l’attente. Un historique insuffisant bloque le calcul. La bande vaut 0,02 et les frais 0,001 par unité de poids échangée.
- [Petites capitalisations de la zone euro](../scripts/shadow_emu_small_momentum.py). Les titres sont classés entre `t−12` et `t−1`, à condition de disposer de cours suffisamment récents aux dates d’ancrage et au moment du signal. Une clôture vieille de plus de cinq séances ne convient plus. Les égalités sont départagées par symbole. La bande vaut 0,01 et les frais 0,0025, ligne d’attente comprise.

Les variantes `emu-small-h1` et `emu-small-h2` retiennent vingt titres équipondérés. Seule la première applique un filtre de tendance. `emu-small-h3` rétablit ce filtre avec **trente** titres. Comparez d’abord h1 à h2 pour isoler le filtre, puis h1 à h3 pour étudier la taille du panier. Le filtre examine la courbe théorique du panier non filtré, hors frais et constitué le mois précédent. Un momentum qui ne dépasse pas zéro bascule l’allocation en attente.

Le calendrier réunit les séances des actions. Une place fermée conserve le dernier cours. Une série arrêtée prend le rendement de l’attente jusqu’à la rotation suivante. Si le nombre de titres classables est inférieur à `top`, ou si la courbe nécessaire au filtre manque de ses treize fins de mois, le calcul s’arrête.

#### D’où viennent les titres ?

Le [rapport du 1er décembre](emu-small-universe-2026-12-01.csv.report.json) part des positions d’un fonds au 27 novembre. Sur 388 enregistrements, 380 représentent des actions. Après identification des places et dédoublonnage, il en reste 378, puis 374 avec une série de cours et 368 avec l’historique requis. La valeur médiane échangée sur les 63 séances précédentes détermine les [150 titres du fichier gelé](emu-small-universe-2026-12-01.csv). Cette photographie ne décrit pas toutes les sociétés qui auraient été disponibles à une date antérieure.

Pour constituer un nouvel univers, le [constructeur](../scripts/shadow_emu_universe.py) exige des positions strictement antérieures à D et vieilles de sept jours au plus. Il écarte les places non reconnues et les doublons, vérifie treize fins de mois et s’arrête s’il reste moins de soixante titres. `--holdings` permet de fournir un fichier de positions déjà obtenu. Conservez le rapport voisin du CSV avec les exclusions à chaque étape.

```bash
python scripts/shadow_emu_universe.py --d "$gel" --out "shadow/emu-small-universe-$gel.csv"
```

Deux autres modules permettent d’étudier une alerte sur des actifs qui ne sont jamais détenus. La [rotation avec indicateurs d’alerte](../scripts/shadow_canary_rotation.py) utilise les rendements à un, trois, six et douze mois, pondérés par 12, 4, 2 et 1. Pour éviter d’utiliser la clôture américaine après la décision européenne, elle lit la dernière clôture strictement antérieure à la séance. Si un des deux signaux est négatif, la moitié du capital attend et le reste est partagé entre les deux meilleures expositions. La [variante témoin](../scripts/shadow_canary_letter.py) compte aussi les signaux nuls, réduit le nombre de positions et place le solde sur l’obligation la mieux classée. La présence d’un module ne suffit pas à en faire une candidate inscrite.

### Rejouer une candidate QuantConnect

Le point d’entrée associe le chemin du projet à son identifiant sur la plateforme, sous la forme `chemin/du/projet:identifiant`. Utilisez un **projet dédié** sur un espace qui permet de tester jusqu’aux dernières séances. Un passage y remplace le contenu des fichiers concernés par la version gelée. Le contrôle préalable doit établir que l’horizon voulu est accessible.

#### Ce que la candidate doit rendre

L’[exemple local du contrat](qc_example/main.py) montre un portefeuille mensuel composé de 60 % de SPY et 40 % d’IEF. Il illustre l’interface et ne figure pas parmi les candidates suivies.

1. Lire `start` et `end` au format ISO avec `get_parameter`, sans valeur de secours. Ces paramètres appartiennent au plan. Aucun des deux ne doit être redéfini dans les paramètres de la stratégie.
2. À chaque clôture, tracer la valeur du portefeuille dans le graphique `shadow` en alternant les séries `e0` à `e4`, puis reprendre à `e0`. Répartir les points limite le risque de rééchantillonnage d’une série unique.
3. Tracer aussi `fees`, frais cumulés rapportés à la valeur de départ, et `turnover`, somme des montants exécutés rapportés chacun à la valeur du portefeuille au moment de l’exécution. Ces sept séries laissent trois places sur les dix disponibles, tous graphiques confondus. Dépasser cette capacité peut faire disparaître des points ou des séries.
4. Écarter les barres recopiées. Une souscription crypto peut demander `fill_forward=False`. Pour les actions, contrôler notamment `is_fill_forward` sur la barre journalière avant de tracer la clôture. L’exemple vérifie la présence d’une barre dans `on_data`, mais ne fait pas ce dernier contrôle. Une journée apparente à rendement nul mérite donc un examen de la publication des cours.

#### Contrôler et geler

Toutes les opérations distantes du protocole passent par le connecteur MCP QuantConnect. Le quota est partagé. Annoncez le test sur le tableau de coordination et lancez un seul test à la fois.

Déposez le code de la révision retenue dans le projet dédié et compilez-le. Demandez avec `create_backtest` un contrôle nommé `control-<identifiant>-<D>`. Prenez comme début une date antérieure de quelques mois et comme fin D. Attendez la fin avec `read_backtest`, enregistrez la réponse dans `backtest.json`, puis lisez le graphique `Benchmark` par `read_backtest_chart` dans `benchmark.json`. Gardez ces deux fichiers dans le dossier de contrôle externe.

La commande de gel vérifie l’achèvement, l’absence d’erreur et le nom du contrôle. La référence doit coter le marché. Sa dernière date doit se situer entre D moins sept jours et D inclus. Une référence nulle ou une fin tronquée empêche ainsi d’inscrire un projet inutilisable.

```bash
"${suivi[@]}" freeze --id "$identifiant" --kind qc --sha "$revision" \
    --entrypoint "$projet:$numero_qc" --params "$parametres" --fee-model "$frais" \
    --frozen-on "$gel" --control-dir "$controle"
"${suivi[@]}" plan-qc --pass-date "$passage" --out-dir "$plans"
```

Pour chaque candidate due, `plan-qc` extrait les sources Python de la révision gelée, avec leurs empreintes, dans `files/` à côté de `plan.json`. Les dossiers `tests/`, `test_*.py`, `*_test.py` et `conftest.py` restent hors du transfert. La limite est de 64 000 caractères par fichier. Le dossier `plans` se choisit hors du dépôt.

#### Du plan à la ligne acceptée

1. Pour le `qc_project_id` du plan, transférer les fichiers extraits par `update_file_contents` ou `create_file`. Compiler avec `create_compile` et suivre le résultat avec `read_compile`.
2. Lancer `create_backtest` avec `backtest_name` et `parameters` du plan. Attendre `completed: true` et enregistrer `read_backtest` sous `backtest.json` dans le dossier de la candidate.
3. Utiliser `read_backtest_chart` avec `chart_start`, `chart_end` et `chart_count` du plan. Lire successivement le nom donné par `chart` vers `chart.json` et celui de `benchmark_chart` vers `benchmark.json`.
4. Relire le dossier. Si les contrôles aboutissent, la commande ajoute une ligne et écrit la série de valorisations dans le répertoire externe.

```bash
"${suivi[@]}" ingest-qc --plan-dir "$plans/$identifiant" --series-dir "$series"
```

Le nom et le résultat du test doivent concorder avec le plan. Si l’heure de lancement est connue, les points ultérieurs sont écartés avant de compter les valorisations et les coûts. Les rendements sont les variations entre valorisations successives, frais déjà déduits. La rotation cumulée est divisée par le nombre de rendements.

| Si la lecture échoue… | Vérification à faire avant une nouvelle tentative |
|---|---|
| Cycle rompu ou date en double | Trier les points et vérifier la succession circulaire des cinq séries. Un cycle qui commence ailleurs qu’en `e0` doit porter son premier point à la date exacte du gel. Sinon un point initial peut manquer. |
| Courbe trop courte ou incohérente | Vérifier les bornes, le nombre de dates de données `tradeableDates` lorsqu’il est disponible et le délai depuis la dernière clôture. Les valorisations ne peuvent dépasser ce nombre de dates. Un retard supérieur à sept jours est refusé. |
| Coûts incomplets | Les derniers points de `fees` et de `turnover` doivent tomber sur la dernière séance valorisée. Un total général fourni par la plateforme ne remplace pas ces traces. |
| Dernière clôture incertaine | Vérifier que le graphique `Benchmark` couvre la fin et permet de lire la clôture. Le point de minuit porte normalement celle de la séance précédente. Un point postérieur, éventuellement l’échantillon pris à l’arrêt le même jour, est nécessaire pour lire la dernière séance. |
| Séance recopiée ou trou de couverture | Le calendrier distingue les week-ends et fermetures connues des séances attendues. **Une seule séance recopiée en fin de fenêtre suffit au refus.** Une rupture qui empêche d’établir la publication des dernières séances peut aussi bloquer la lecture. |

Quand le graphique existe mais vaut zéro partout, ou quand il ne permet pas de lire la dernière clôture, un autre test de la même passe peut servir de témoin. Il doit être terminé avec succès, porter le nom de son plan et avoir été lancé au plus tard en même temps que le test examiné. Choisissez donc l’ordre des lancements dès la préparation. Une référence qui établit elle-même qu’une séance est recopiée ne peut être écartée au profit d’un autre témoin.

La commande ci-dessous est une variante du dernier appel, à utiliser seulement dans le cas qui exige un témoin. Le dossier désigné contient son propre plan, la réponse du test et le graphique de référence.

```bash
"${suivi[@]}" ingest-qc --plan-dir "$plans/$identifiant" \
    --witness-dir "$plans/$temoin" --series-dir "$series"
```

### Tenir la cadence

Le premier jour de semaine du mois sert d’approximation à la première séance. Un jour férié, un retard de publication ou l’indisponibilité du connecteur peuvent décaler le travail. Le planificateur propose les étapes et leur espacement. Il faut encore le déclencher. Une candidate sans passage accepté reste due pour ce mois tant qu’elle reste au programme.

Rassemblez les lignes du passage mensuel et les éventuelles précisions de lecture dans une seule proposition de modification. Joignez le résultat de `validate`, indiquez où retrouver les séries externes et signalez les changements d’environnement. Un calcul refusé attend la publication effective des données avant une nouvelle tentative. Relisez le CSV avant de reprendre une opération interrompue.

## De la candidate au portefeuille

Deux stratégies gagnent au même moment. La seconde apporte-t-elle encore quelque chose au portefeuille ? La ligue compare des poches, chacune représentant une stratégie susceptible de recevoir une fraction du capital. La question change à nouveau lorsqu’il faut payer pour héberger chaque algorithme, passer des ordres et conserver des poids proches de leurs cibles.

### Aligner les semaines et les devises

Le [manifeste des membres](league_members.json) désigne les variantes à comparer et leurs traces. Pour les membres QuantConnect, le [calcul de corrélation](../scripts/league_correlation.py) relit les courbes déjà mesurées. Pour un membre local, il lit `series.csv`. Ces traces restent hors du dépôt. Elles sont nécessaires pour refaire les mesures de portefeuille. Le tableau des passages mensuels ne contient pas la trajectoire journalière.

Chaque date rejoint la semaine qui se termine le vendredi suivant ou le jour même. Un point du week-end rejoint donc la semaine suivante. Le programme retient la dernière valeur de chaque semaine, écarte la dernière semaine de la série et calcule les variations entre deux vendredis espacés de sept jours. La corrélation de Pearson utilise les semaines communes à chaque paire. Le rééchantillonnage par blocs circulaires et appariés conserve les deux séries ensemble pour estimer l’incertitude.

La colonne « Investies » indique la part des semaines où le rendement est non nul. Si cette part est faible, une corrélation voisine de zéro peut refléter de longues périodes en liquidités. Avec `--against spy`, on situe les résultats face au membre de référence et au seuil de 0,7. Le calcul seul ne décide d’aucune entrée.

Le [cœur actions](../scripts/league_core_series.py) utilise la règle de volatilité inverse sur un compte en dollars. Les [rotations locales](../scripts/league_local_series.py) peuvent aussi être valorisées en dollars pour donner à la matrice un numéraire commun. L’option `--account eur` garde la lecture en euros pour tester la sensibilité au change. Conservez les mêmes positions lorsque vous changez de devise, sous peine de mêler deux effets.

Avec `traces` réglé sur le dossier externe des mesures et `fin` sur une date exclue, voici comment constituer les séries locales et lire la matrice. Les deux premières commandes peuvent acquérir des cours. La troisième exploite les traces existantes.

```bash
python scripts/league_core_series.py --out "$traces/20365-league-core/core-equity" \
    --closes-dir "$traces/20365-league-core/closes"
python scripts/league_local_series.py etf-rotation --end "$fin" \
    --out "$traces/28992-etf-rotation/strategy" --closes-dir "$traces/28992-etf-rotation/closes"
python scripts/league_correlation.py --traces-root "$traces" --against spy --json "$traces/matrice.json"
```

### Choisir une règle avant de mesurer le trimestre suivant

Le premier choix concerne la date à laquelle on connaît le classement. Le [simulateur de relégation](../scripts/league_relegation.py) attend 52 semaines de formation avant de prendre sa première décision trimestrielle. L’évaluation commence la semaine suivante. Dans un rapport, lisez séparément `window`, la fenêtre commune, et `evaluation`, la période sur laquelle les décisions produisent des rendements.

Sur le même ensemble de séries, on peut détenir toutes les poches, fixer une sélection initiale, remplacer les moins bien classées au ratio de Sharpe des 52 dernières semaines ou sortir une poche selon une règle de risque fondée sur son enveloppe historique. Un remplacement aléatoire sert de témoin. Trois expériences permettent d’interpréter un éventuel avantage.

| Question | Expérience | Limite de lecture |
|---|---|---|
| Le classement survit-il à la décision ? | [Persistance](../scripts/league_persistence.py). Comparer les rangs de Sharpe sur 13, 26, 52, 104 ou 156 semaines aux rangs des 13 semaines suivantes. Le test porte sur les corrélations de Spearman par décision, avec correction de Holm pour les horizons. | Distinguer persistance, inversion, résultats mixtes et absence de persistance mesurée. Les lectures à 52 semaines d’avenir et par tiers complètent le diagnostic. |
| Les paires peu corrélées le restent-elles ? | [Stabilité](../scripts/league_corr_stability.py). Sur 104 semaines passées, avec au moins 52 communes, suivre le quintile le moins corrélé au trimestre suivant. Examiner aussi si une faible corrélation s’accompagne d’un Sharpe futur plus faible. | Comparer la rétention de l’écart au plafond attendu sous bruit de mesure. Le test par inversion de signe et la correction de Holm portent sur deux questions. Une série constante rend ses paires non mesurables. |
| Une entrée plus diversifiante change-t-elle le résultat ? | [Choix par variété](../scripts/league_variety.py). Garder les sorties, l’ancienneté et les frais de la règle de risque. Pour les entrées, opposer faible corrélation moyenne, meilleur score et tirage au hasard. | La corrélation passée sur 104 semaines est précisément la grandeur minimisée. Sa baisse ne prouve aucune stabilité future. Une paire nécessaire non mesurable, notamment avec moins de 52 semaines communes, interrompt cette expérience. |

Les scripts du tableau et ceux des coûts utilisent la même forme d’appel. Adaptez le nom du script et donnez à chaque rapport un chemin distinct.

```bash
python scripts/league_relegation.py --traces-root "$traces" --json "$traces/relegation.json"
python scripts/league_corr_stability.py --traces-root "$traces" --json "$traces/stabilite.json"
```

### Combien coûte le maintien des poids ?

Imaginez dix poches à parts égales. À la fin du trimestre, deux sortent et deux entrent. Un retour exact aux poids cibles peut demander quatre ordres de remplacement et huit petits ajustements. Si chaque ordre entraîne une commission minimale, les plus petits mouvements peuvent devenir les plus coûteux en proportion du montant traité.

- [Coût fixe](../scripts/league_fixed_cost.py). Le capital est exprimé en multiples du coût annuel d’un nœud. Comparer un nœud par stratégie à un seul algorithme composite permet d’étudier le nombre de poches qui maximise le Sharpe net. Le seuil pour dix poches correspond à une perte de Sharpe d’au plus 0,10.
- [Minimum par ordre](../scripts/league_commission_floor.py). La commission vaut le plus élevé du minimum et du taux multiplié par le montant. Pour `M` poches et `k` remplacements, le rééquilibrage complet compte `M + k` ordres, dont `M − k` ajustements de dérive. Ici, l’unité de capital est le minimum par ordre. On peut comparer le seuil de perte de 0,10 pour dix lignes avec et sans ajustements.
- [Bande de tolérance](../scripts/league_band.py). Une ligne conservée peut rester dans `1/M ± β/M`. Après les sorties, le solde est réparti entre les lignes qui passent déjà un ordre. Une bande nulle rétablit l’ajustement intégral. Une bande infinie laisse courir les positions conservées. Confrontez le gain sur les commissions à la dérive des poids, au coût en Sharpe brut et à un témoin qui omet des ajustements aléatoires.
- [Plafond de position](../scripts/league_band_cap.py). Une ligne conservée au-dessus de `κ/M` est ramenée à `1/M` même si la bande l’aurait laissée intacte. La comparaison principale oppose une bande infinie avec `κ = 2` à une bande de largeur `β = 0,5` sans plafond. Examinez le poids maximal, la fréquence des corrections, les ordres annuels et la perte nette pour un capital égal à 1 000 fois le minimum. Le programme compare les écarts par blocs appariés et s’arrête avec le code 3 si le contrôle sans plafond a dérivé.

### Peut-on exécuter ce que l’on vient de mesurer ?

Le [manifeste de la ligue](league_members.json) sert à comparer des rendements. Les inventaires [dans la ligue](league_routability.json) et [hors ligue](offleague_routability.json) décrivent les instruments, l’emprunt et les ventes à découvert avec leurs preuves dans le code. Ces fichiers répondent à des questions distinctes. Additionner les lignes des deux inventaires ne donne pas la dimension de la matrice de corrélation.

La [grille de routabilité](../scripts/league_routability.py) étudie un scénario d’exécution sur actions américaines. Elle écarte la vente à découvert ou l’emprunt (R0), distingue les actions seules (R1), les portefeuilles mixtes dont la partie en fonds reste à adapter (R2) et ceux qui demandent un autre mode d’exécution (R3). Ces catégories décrivent les hypothèses du protocole. Elles ne garantissent pas qu’un compte donné puisse acheter un instrument.

Pour les [variantes R2 limitées aux actions](../scripts/league_r2_variants.py), le panier de comparaison est fixé au 26 juin 2026 et recalculé avant la mesure. La variante investie à plein est mesurée. La variante qui laisse le reste du capital en espèces est déduite sous une hypothèse de pondération. Vérifiez la couverture de toutes les paires et la corrélation maximale au seuil de 0,7. Une clôture douteuse dans la fenêtre commune suspend la conclusion. C’est le même contrôle qu’au début du parcours, à une autre échelle. Avant de décider ce que vaut une règle, il faut établir ce que l’on a effectivement pu observer.
