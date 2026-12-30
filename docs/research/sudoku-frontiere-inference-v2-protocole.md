# Sudoku — frontière de l'inférence pure, version 2 : une échelle mesurée par machine

- **Parent** : issue #27214 (volet 3 de l'Epic #26242) ; carte des techniques : #27533.
- **Version** : 2. Elle ne remplace pas le protocole scellé du 25/11 (`sudoku-frontiere-inference-pre-enregistrement.md`) : elle l'applique par le repli que ce protocole prévoit lui-même (§6.1).
- **Lane** : `myia-po-2027:CoursIA`.
- **Portée** : le test de la prédiction du mainteneur sur les grilles de « niveau ≥ 13 ».

## 1. Pourquoi une version 2

Le protocole v1 est scellé et fait foi. Sa **jambe L0** pose deux conditions préalables à l'étude des niveaux ≥ 13 :

- **L0.a** — une source vérifiable qui définit l'échelle des quinze niveaux et ses seuils ;
- **L0.b** — un corpus dont chaque grille porte un niveau de cette échelle, avec provenance, licence et droits de redistribution établis ;
- **L0.c** — l'empreinte du corpus (liste, `sha256`, niveau, référence de l'échelle) committée **avant** toute exécution.

L0.a et L0.b ne sont pas satisfaites à ce jour. Le carnet `Sudoku-21-DifficultyMeasures-Python.ipynb` classe les libellés hérités en « hypothèse non sourcée » : « aucune définition des "15 niveaux" ni des seuils n'est présente dans le dépôt ». Les deux questions fermées ont été adressées au recetteur par courriel le 14/12 (commentaire d'ai-01 du même jour, consigné dans le fil de #27214) ; **aucune réponse n'est consignée dans le fil à la date de ce document**. L0.a est donc un **manque enregistré**, pas une recherche en cours.

Le v1 prévoit précisément ce cas (§6.1, « Recul si l'échelle n'est jamais sourcée ») :

> L'étude ne peut alors pas tester la prédiction du mainteneur, et **ne doit pas prétendre l'avoir fait**. Ce qui reste mesurable est une frontière **définie par machine** : les grilles triées par le critère de leur générateur (décisions d'un retour arrière) ou par un solveur de référence nommé. Un tel résultat se publie sous son propre nom (« frontière pour `R` sur le corpus X, trié par Y ») et **jamais** sous le nom de niveaux ≥ 13.

La version 2 applique ce repli. Elle dit :

1. quelle échelle opérationnelle remplace l'échelle manquante, et pourquoi elle est **dans le dépôt** ;
2. comment le résultat sera nommé, pour qu'il ne puisse pas être confondu avec un test des niveaux ≥ 13 ;
3. quelle règle de décision s'applique — celle du v1, sans modification ;
4. ce qui sera publié si la porte de faisabilité du v1 n'est pas franchie.

## 2. L'échelle opérationnelle

### 2.1 L'instrument

`scripts/sudoku/core/corpus.py::search_effort` mesure l'**effort de recherche** d'une grille : le nombre de branches `(case, chiffre)` essayées par la recherche MRV avant de trouver la première solution. Zéro signifie que la propagation seule suffit.

Cet instrument n'est pas neuf pour la série : c'est lui qui calibre les paliers du corpus certifié (`MyIA.AI.Notebooks/Sudoku/scripts/generate_certified_corpus.py`) — `facile = 0` décision, `moyen = 1..9`, `difficile ≥ 10`. Le générateur **rejette** une grille dont l'effort mesuré sort de la bande de son palier : l'échelle des paliers est donc déjà une échelle de décisions de retour arrière, et elle est reproductible par le code du dépôt.

### 2.2 Ce que l'échelle est, et ce qu'elle n'est pas

| Elle est | Elle n'est pas |
|---|---|
| une mesure reproductible, calculée par un organe déjà dans le dépôt | une échelle de difficulté humaine |
| un entier, le nombre de décisions de retour arrière | un « niveau » au sens des quinze niveaux du mainteneur |
| comparable d'une grille à l'autre, calculée par le même code | une norme universelle : la coupure est un choix de la série, pas une donnée |

### 2.3 La coupure à 13, et pourquoi elle est un choix

Le seuil 13 vient du seul repère numérique disponible : la borne basse de la strate haute telle que le v1 la définit (« niveaux 13, 14 et 15 »). **Appliquer 13 à une échelle de décisions est une décision de la série, pas une propriété de l'échelle.** La v2 la traite donc comme telle : le résultat est publié pour une **famille de seuils** (10, 13, 20, 50, 100), et la conclusion est those qui tient sur toute la famille. Le seuil 13 reste la valeur de référence, pour rester lisible face à la prédiction du mainteneur.

### 2.4 Les strates

Les strates sont définies par l'échelle, jamais par le comportement de `R` : définir la strate haute comme « les grilles que `R` ne résout pas » rendrait le test circulaire (v1 §5.3).

| Strate | Définition (effort mesuré) |
|---|---|
| `S_haut` | effort ≥ 13 |
| `S_milieu` | 6 ≤ effort ≤ 12 |
| `S_bas` | effort ≤ 5 |

## 3. Le corpus, fixé avant l'exécution (L0.c)

- **Corpus** : les six fichiers de `MyIA.AI.Notebooks/Sudoku/Puzzles/`, lus tels qu'ils sont sur `main` au moment de l'étiquetage. Chaque grille est identifiée par le nom de son corpus, son index et le `sha256` de la chaîne de 81 caractères.
- **Étiquetage** : produit par `MyIA.AI.Notebooks/Sudoku/scripts/frontier_v2.py label`, qui écrit le manifeste `MyIA.AI.Notebooks/Sudoku/Puzzles/effort_labels.csv` — une ligne par grille, avec son empreinte, son effort mesuré et sa bande.
- **Ordre** : le manifeste est committé **avant** toute exécution de l'étude. L'étude lit le manifeste committé ; elle ne réétiquette pas.
- **Exclusions, et aucune autre** (v1 §7.5) : lignes vides ou de commentaire ; doublons exacts (un exemplaire conservé, compté) ; grilles sans solution unique, écartées par l'oracle et comptées ; traces refusées par `verify_trace`, comptées et publiées. **Aucune grille n'est retirée pour son résultat.**
- **Échantillonnage** : toutes les grilles d'une strate (aucune strate n'atteint 400 grilles).

## 4. La règle de décision

Celle du v1 §7, reprise sans modification :

- **Test primaire (H-W1)** — « plus lourd » lu comme « plus haut dans le catalogue » : `rank_last` de `S_haut` contre `rank_last` de `S_bas`, statistique `U` de Mann-Whitney, test de permutation **unilatéral** (`S_haut` plus grand). `p` par énumération exhaustive si le nombre d'assignations est ≤ 500 000, sinon 100 000 tirages avec la graine `20261125`. Seuil `p < 0,05`. Plus petit effet d'intérêt : médiane `S_haut` − médiane `S_bas` ≥ 2 rangs.
- **Grilles sans geste final** : comptées et publiées à part ; elles n'entrent pas dans le test. Si `S_haut` en contient, la prédiction est contredite pour ces grilles, et le rapport le dit.
- **Secondaires** — même schéma, correction de **Holm** sur les trois prédictions secondaires du v1 §5.1 : H-W2 (`support_last`, ≥ 2 cases d'écart), H-pos (part de `S_haut` avec `pos_r_max ≥ 0,5`, test binomial exact unilatéral contre 0,5), H-collapse (`collapse`, ≥ 2 pas d'écart, dans le sens « plus court sur `S_haut` »).
- **Exploratoire** — T (`tangle_last`), publié sans correction et étiqueté « exploratoire » : il porte sur une définition que le mainteneur n'a pas écrite (v1 §5.2).
- **Verdict primaire** : `SOUTENUE` si `p < 0,05` **et** écart des médianes ≥ 2 rangs ; `REFUTEE` si écart des médianes ≤ 0 **et** `p < 0,05` dans le sens contraire ; `NON CONCLUANTE` sinon.

### 4.1 La porte de faisabilité (v1 §7.3)

L'étude n'est déclarée exécutable que si **au moins 20 grilles de `S_haut` sont résolues par `R`** et portent un geste final. En dessous, **le résultat est la frontière elle-même** : la liste des arrêts résiduels de `S_haut`, publiée comme telle. Ce n'est pas un échec de l'étude, c'est l'un de ses verdicts possibles, et il est écrit d'avance.

### 4.2 L'analyse de sensibilité

Le verdict primaire est recalculé pour les seuils 10, 13, 20, 50 et 100 (§2.3). La conclusion publiée est celle qui tient sur toute la famille ; sinon elle est qualifiée de dépendante du seuil.

## 5. Le nom du résultat

Le résultat se publie sous le nom de **frontière de l'inférence pure sur les corpus du dépôt, triée par effort mesuré** — jamais « niveaux ≥ 13 », jamais « grilles de niveau 13 à 15 ». Toute phrase qui associe l'étude à l'échelle manquante serait fausse : l'échelle des quinze niveaux n'est pas dans le dépôt.

## 6. L'instrument

`MyIA.AI.Notebooks/Sudoku/scripts/frontier_v2.py` :

- `label` — étiquette les grilles des six corpus (effort mesuré, `sha256`, bande) et écrit le manifeste ;
- `study` — lit le manifeste committé, profile chaque grille avec l'instrument du protocole v1 (`path_profile.profile_grid`), applique la règle de décision du §4 et publie le rapport.

Il n'implemente aucune règle d'inférence et ne résout rien par lui-même : il appelle `inference_trace.InferenceSolver` et `path_profile`, et il n'utilise l'oracle `dlx_certificates` que par `verify_trace`, comme le v1 l'exige (§7.6).

## 7. Limites

- **Conclusion conditionnelle** : tout verdict porte sur « les grilles d'effort ≥ 13 que `R` résout ». Si `R` bute sur la majorité de `S_haut`, le verdict décrit une minorité, et le rapport le dit avec le compte.
- **Le rang n'est pas la difficulté** : un rang plus élevé signifie « plus haut dans le catalogue », pas « plus dur pour un humain ».
- **Dépendance à la politique** : les variables dépendent de la politique « la plus légère d'abord » et de l'ordre de balayage de l'organe ; une autre politique donnerait un autre chemin sur la même grille.
- **`tangle` est une définition parmi d'autres** (v1 §4.3).
- **Ce que cette version ne fait pas** : elle ne teste pas la prédiction du mainteneur au sens des quinze niveaux, elle ne comble pas L0.a, et elle ne remplace pas le protocole scellé.
