# Détection de sophismes — quelle erreur le modèle doit-il reconnaître ?

[↑ IA générative](../README.md) · [Analyse de l'argumentation](../../SymbolicAI/ArgumentAnalysis/README.md) · [Annotation de l'humour](../HumorDetection/README.md)

Le stade est soit plein, soit vide. Il n'est pas plein. Il est donc vide. Pour objecter, il suffit d'imaginer quelques spectateurs dans les tribunes. Mais **quelle étape du raisonnement faut-il corriger ?** Si l'on accepte la première phrase, la conclusion suit. C'est l'alternative initiale qui a fait disparaître les gradins à moitié remplis.

Un modèle qui répond « sophisme » a peut-être reconnu la tournure de la phrase. Un modèle qui répond « fausse disjonction » avance une hypothèse plus précise. Pour savoir s'il a repéré le problème, on peut lui soumettre une autre alternative, cette fois exhaustive, en gardant la même tournure. Construire de tels tests exige autant de soin que choisir le modèle.

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture). Pour apprendre à justifier une étiquette, ouvrez **01**. Pour comparer des jeux de données, lisez **02** et **03** avec la [table de correspondance](data/academic/logic_mafalda_to_argumentum.csv). Pour produire un corpus, passez de **05** au [lot de textes appariés](#deux-textes-pour-un-même-rôle). Les expériences d'adaptation et d'évaluation sont documentées dans les rapports associés.

### Objectifs d'apprentissage

1. **Localiser** une erreur dans les prémisses ou dans le passage à la conclusion.
2. **Comparer** des classifications à plusieurs niveaux de détail en explicitant les correspondances discutables.
3. **Construire** des exemples et des témoins, séparer les scénarios et choisir un critère d'évaluation adapté à la question.

## Parcours principal — Licence

| # | Notebook | Ce qu'on y apprend | Public | Pour approfondir |
|---|---|---|---|---|
| 01 | [Nommer un sophisme](Fallacy-01-taxonomy-intro-Python.ipynb) | Discuter des exemples formels et informels puis remonter d'une entrée précise d'Argumentum à sa famille. | Découverte | [Panorama de la littérature](../../../docs/research/fallacy-detection-survey.md) |
| 02 | [Accéder aux corpus](Fallacy-02-fallacy-datasets-landscape-Python.ipynb) | Distinguer une fiche disponible, une archive que l'on peut lire et des textes qui portent les annotations recherchées. | Python et HTTP | [Données et droits](#données-et-droits) |
| 03 | [Comparer les taxonomies](Fallacy-03-taxonomy-coverage-gap-Python.ipynb) | Compter les noms communs à deux grilles et préciser ce qu'il faudrait pour les aligner sur une troisième. | Ensembles et arbres | [Du nom au sens](#du-nom-au-sens) |
| 04 | [Lire une matrice de couverture](Fallacy-04-coverage-matrix-Python.ipynb) | Examiner ce que les carnets abordent, les cellules exécutées et les exercices proposés. | Analyse de données | [Lecture de la figure](#ce-que-compte-une-ligne) |
| 05 | [Construire les jeux de données](Fallacy-05-dataset-builder-Python.ipynb) | Associer une situation à un type de raisonnement, équilibrer le tirage et empêcher qu'un scénario passe d'un ensemble à l'autre. | Échantillonnage et Python | [Reproduction hors ligne](#reproduction-hors-ligne) |

## Approfondissements — Licence avancée

### Du nom au sens

Dans **03**, les treize étiquettes de LOGIC et les vingt-trois de MAFALDA ont neuf noms en commun. L'union donne donc vingt-sept noms. La [taxonomie des sophismes](../../SymbolicAI/ArgumentAnalysis/data/argumentum_fallacies_taxonomy.csv) compte 894 feuilles. Diviser 27 par 894 donne environ 3 %. Ce rapport de tailles laisse entière la question de la couverture. Une catégorie large peut recouvrir plusieurs feuilles et deux étiquettes identiques peuvent s'employer différemment.

Le [corpus aligné](data/academic/aligned/aligned_corpus.jsonl) permet de travailler sur les décisions réelles. Le [rapport de jointure](data/academic/aligned/join_report.json) distingue 128 correspondances par libellé et 97 par rapprochement explicite, pour 225 couples texte–nœud issus de MAFALDA. Même une correspondance exacte de libellés doit se lire avec la [notice d'alignement](data/academic/NOTICE-ACADEMIC-ALIGNMENT). Lorsqu'une ligne porte la mention `PARTIAL`, discutez ce que l'une des définitions permet et que l'autre exclut.

### Ce que compte une ligne

![Matrice par carnet des cellules, exécutions, exercices, mentions de sophismes, formalismes et domaines](assets/fallacy_coverage_matrix.png)

La couleur se lit à l'intérieur d'une ligne, dont le maximum vaut un. Dans la colonne de **03**, le nombre 36 additionne les entrées des deux listes avant le retrait des neuf doublons. Il répond donc à une autre question que le 27 précédent. De même, les lignes « Cellules » et « Exécutées » peuvent coïncider quand un exercice attend encore votre solution. Le [script de calcul](../../../scripts/notebook_tools/fallacy_coverage_matrix.py) permet d'inspecter chaque règle de comptage.

### Du scénario à la consigne

Le constructeur de **05** écarte les racines des deux arbres. Il associe les [167 scénarios](data/argumentum_scenarii_cards.csv) aux 1 407 nœuds de sophismes et aux 222 nœuds de [vertus argumentatives](../../SymbolicAI/ArgumentAnalysis/data/argumentum_virtues_taxonomy.csv). On obtient 272 043 couples possibles. Inclure les vertus donne au lecteur des cas où il faut savoir défendre un raisonnement recevable.

À tirage uniforme sur les nœuds, les familles les plus fournies apparaissent souvent. Le carnet fait varier un exposant d'équilibrage. Le [manifeste](data/phase2/manifest.json) fixe sa valeur à 0,5 et la graine à zéro. Les scénarios sont répartis avant la constitution des exemples.

| Usage | Scénarios distincts | Couples retenus | Où les retrouver |
|---|---:|---:|---|
| Entraînement | 117 | 14 000 | `train.csv` à régénérer, empreinte au manifeste |
| Validation | 25 | 1 629 | [Un couple par nœud](data/phase2/val.csv) |
| Test | 25 | 3 258 | [Deux couples par nœud](data/phase2/test.csv) |

Une ligne comme `test-F798-2.2.8` relie un nœud à un scénario. L'identifiant `pair_id`, le lot `split` et le chemin `scenario_path` permettent de retracer le tirage. La polarité, la clé `node_pk`, la famille, la profondeur et l'indicateur `is_leaf` situent la cible dans les arbres. Pour obtenir un texte, il faut encore rédiger l'argument demandé par la consigne.

### Deux textes pour un même rôle

Le [lot français](data/teacher/val_fr.jsonl) contient déjà des textes générés. Un premier risque apparaît si le personnage qui parle trahit à lui seul la réponse. Le [générateur de paires](../../../scripts/fallacy_detection/paired_scenario_corpus.py) conserve le scénario et le locuteur, puis fait varier le raisonnement. Sur 60 tentatives, les contrôles automatiques en retiennent 55. Le [corpus apparié](data/teacher/paired_scenario_corpus.jsonl) contient ainsi 110 textes.

Le [rapport lisible](data/teacher/paired_scenario_report.md) et les [résultats détaillés](data/teacher/paired_scenario_report.json) donnent une exactitude de 0,500 pour la meilleure règle fondée sur le seul rôle. Cette expérience neutralise un indice précis. **Exercice.** Cachez les étiquettes et examinez la longueur des phrases ou les connecteurs employés. Un autre indice permettrait-il de retrouver la réponse sans examiner l'argument ?

## Reproduction hors ligne

Ouvrez les carnets dans leur répertoire avec un noyau Python. Les sondes de **02** utilisent `requests` et `pandas` et nécessitent le réseau pour actualiser les résultats. Les états HTTP enregistrés décrivent la date de la collecte. Pour les figures, prévoyez IPython, NumPy et Matplotlib.

Depuis la racine du dépôt, ces commandes reproduisent les tirages et les paires dans deux dossiers temporaires. Le [constructeur](../../../scripts/fallacy_detection/cartesian_dataset_builder.py) lit les copies locales des sources. Le second script reconstruit le corpus à partir des paires consignées dans le rapport. Il ne génère aucun nouveau texte et ne sollicite aucun modèle.

```bash
sortie=$(mktemp -d)
python scripts/fallacy_detection/cartesian_dataset_builder.py --out "$sortie/lots"
mkdir "$sortie/paires"
cp MyIA.AI.Notebooks/GenAI/FallacyDetection/data/teacher/paired_scenario_report.json "$sortie/paires/"
python scripts/fallacy_detection/paired_scenario_corpus.py --report-only --out-dir "$sortie/paires"
```

Comparez les empreintes SHA-256 des trois CSV à celles du manifeste. Pour les textes, comparez le fichier `paired_scenario_corpus.jsonl` reconstruit au fichier publié. Les empreintes portent sur les octets en UTF-8 avec fins de ligne LF. Une conversion automatique des fins de ligne suffit à changer l'empreinte.

### Données et droits

- Les [scénarios](data/NOTICE-SCENARII), les [extraits MAFALDA](data/academic/MAFALDA/NOTICE-MAFALDA) et le [corpus dérivé](data/academic/aligned/NOTICE-ALIGNED-CORPUS) sont accompagnés de notices d'attribution et de partage dans les mêmes conditions, sous CC BY-SA 4.0. La [notice LOGIC](data/academic/LOGIC/NOTICE-LOGIC) explique pourquoi les textes de cette source ne sont pas redistribués ici.
- Un [petit échantillon de discussions anglophones](data/jessynoo_rfallacy_anonymized.csv) sert à vérifier l'extraction. Le [script](../../../scripts/fallacy_detection/extract_jessynoo_fallacy.py) travaille sur une archive privée conservée hors dépôt, remplace les mentions de tiers par des pseudonymes stables et écarte les adresses IP et les liens directs aux messages. Cet échantillon ne sert pas au tirage de **05**.

## Pour aller plus loin — Recherche

**Que vaut une bonne réponse quand on change les choix proposés ?** Sur les quarante exemples documentés dans le [contrôle de reclassement](../../../scripts/fallacy_detection/README.md), le modèle retrouve la cible 35 fois face à des alternatives aléatoires et 19 fois face à des catégories voisines. Les [comparaisons entre familles de juges](data/teacher/judge_family_agreement.md) prolongent ce contrôle. Le [protocole d'évaluation humaine](data/external_eval/PROTOCOL.md) précise comment recueillir un jugement indépendant sur des textes académiques. Le document décrit un essai du logiciel avec les réponses déjà connues. Les résultats d'un panel humain indépendant restent à établir.

**À quel niveau faut-il évaluer le modèle ?** Le [premier essai par branche](data/teacher/baselines_branch.md) rassemble 280 textes et autant de nœuds distincts. Pour évaluer plusieurs fois chaque catégorie, on peut remonter aux quatorze branches, sept dans chaque taxonomie. Le [rapport sur les ensembles plus grands](data/teacher/baselines_tranche_b.md) permet de revenir au niveau des nœuds lorsque les effectifs le permettent.

Sur le pilote par branche, la moyenne des scores F1 calculés catégorie par catégorie atteint 0,2198 pour la méthode lexicale et 0,0409 après adaptation de bas rang. L'intervalle de confiance à 95 % du second score, de 0,0060 à 0,0758, contient la moyenne aléatoire de 0,0628. Le [résultat du pilote](https://github.com/jsboige/CoursIA/issues/25419#issuecomment-7255945478) reste compatible avec le hasard sur ce protocole.

Pour construire une nouvelle comparaison, rapprochez [l'adaptation des poids](../FineTuning/README.md) de [l'apprentissage des préférences](../PostTraining/README.md). L'[inventaire des autoencodeurs parcimonieux](../_research/qwen_sae_inventory.md) indique quels modèles permettraient ensuite d'étudier si la décision suit une forme de raisonnement ou seulement un indice de vocabulaire.
