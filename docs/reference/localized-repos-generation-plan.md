> REFERENCE — vivante — dernière révision 2026-12-24

# Dépôts localisés — plan de génération

> **Statut** : plan (Epic #29530, fille 1). Aucun dépôt n'est généré tant que la structure du hub n'est pas stabilisée (cadrage mainteneur du 30/11). Les organes s'exercent en dry-run, hors de tout dépôt.
> **Epic** : [#29530](https://github.com/jsboige/CoursIA/issues/29530) — dépôts localisés. **Parent moteur** : [#1650](https://github.com/jsboige/CoursIA/issues/1650).
> **Rôles** : `CoursIA` est le **hub** (pivot français, historique git complet) ; `CoursIA-<lang>` désigne un **dépôt de langue**, entièrement généré. Le nom réel est une décision du mainteneur (voir §7).

Ce document décrit ce que contient un dépôt de langue, comment il est produit à partir du hub, et comment une correction faite sur le dépôt de langue revient au hub. Les chiffres d'état du corpus (§6) sont des mesures datées, à refaire avec les commandes citées plutôt qu'à recopier.

## 1. Principe

Le hub porte le français et la **source unique de la traduction** : les CSV `translations/<famille>/<série>.csv` (une ligne par cellule de notebook, colonnes `text_fr` … `text_pt`, empreintes `src_hash` / `hash_<lang>` ; schéma dans [`scripts/translation/README.md`](../../scripts/translation/README.md)). Un dépôt de langue n'est **pas** une fourche que l'on édite : c'est un **rendu** de ces CSV.

Trois conséquences :

- **La structure du carnet est commune à toutes les langues, le texte ne l'est pas.** La prose et le code se traduisent : les cellules markdown, et les cellules de code par leurs commentaires, leurs chaînes affichées et les identifiants que le pivot traduit (règle de T1, `extract_cells_to_csv.py`). Le nombre et l'ordre des cellules, les données et les dépendances restent ceux du pivot. Le dépôt de langue **exécute** ses carnets : ses sorties sont les siennes, pas une copie de l'exécution française (provenance `metadata.t4`, §3 bis). L'état du moteur au 24/12 est différent — `render_notebook.py` copie encore les cellules de code octet pour octet, sorties comprises — ; la génération doit produire le rendu décrit ici, ce qui est la dette de la tranche suivante, pas de celle-ci.
- **On n'édite pas à la main dans un dépôt de langue**, sauf par une PR que la synchronisation de retour sait relire (§4).
- **Les jumeaux `_en.ipynb` du hub sont transitoires** : ils sortent du hub, série par série, une fois le dépôt de langue en service (fille 5 de l'Epic). D'ici là, ils restent.

## 2. Arborescence cible de `CoursIA-<lang>`

```text
CoursIA-<lang>/
├── README.md                       (rendu depuis le README du hub, §3)
├── LICENSE                         (copie)
├── THIRD_PARTY_NOTICES.md          (copie)
├── MyIA.AI.Notebooks/              (mêmes chemins relatifs que le hub)
│   └── <Série>/…
│       ├── Carnet_<lang>.ipynb     (rendu depuis Carnet.ipynb + CSV)
│       ├── data/, assets/, *.py, *.lean, *.json, …   (copiés tels quels)
│       └── Carnet.ipynb            ABSENT : le pivot français reste au hub
├── docker-configurations/          (copie)
└── translations/                   ABSENT : les CSV restent au hub
```

Le nom du dossier `MyIA.AI.Notebooks` est conservé à l'identique : un carnet du dépôt de langue se ramène à son pivot du hub par un simple changement de suffixe, ce que l'organe de retour exploite (§4). Renommer ce dossier dans les dépôts enfants est une décision ouverte (§7).

## 3. Ce qui est copié, rendu, exclu

| Catégorie | Contenu | Geste |
|---|---|---|
| **Copié tel quel** | tout fichier de `MyIA.AI.Notebooks/` qui n'est pas un `.ipynb` (données, `.py`, `.lean`, `.cs`, images, `Dockerfile`, `docker-compose` d'exemple), `docker-configurations/`, `LICENSE`, `THIRD_PARTY_NOTICES.md` | copie byte-identique, hors `bin/`, `obj/`, `__pycache__/`, `.claude/` |
| **Rendu** | chaque notebook du périmètre → `<nom>_<lang>.ipynb` | `render_notebook.py` (T4) : markdown et code traduit substitués depuis `text_<lang>`, structure conservée, bloc de provenance `metadata.t4`, puis exécution dans le dépôt de langue |
| **Rendu** | les README | `scripts/i18n/render.py` : cellules de prose remplacées depuis un CSV de README, repli sur le français pour une cellule vide |
| **Exclu** | `.claude/` (harnais de la flotte), `CLAUDE.md` du hub, `.github/workflows` de la flotte, `scripts/` de coordination et de CI, `agent_tests/`, `translations/` | jamais copiés : ils décrivent le fonctionnement du hub, pas le contenu enseigné |
| **Exclu** | `COURSE_CATALOG.generated.*`, `CURRICULUM.generated.ttl` | produits par le catalogue du hub ; leur équivalent localisé est une décision ouverte (§7) |

La liste « copié tel quel » est portée par la constante `COPIED_TOP_LEVEL` de l'organe de génération (`scripts/translation/generate_localized_repo.py`, livré par la PR de l'organe du même Epic) : la modifier, c'est modifier le plan, dans la même PR.

Un notebook n'entre dans le dépôt de langue que si **toutes** ses cellules markdown sont traduites dans le CSV. En dessous de 100 %, l'organe le saute avec le motif `missing_translation` et compte les cellules manquantes : un carnet à moitié français n'est pas un carnet localisé. C'est le même seuil que le défaut de `render_notebook.py` (`--min-coverage 1.0`, #13544 §3) ; le plan ne le rouvre pas.

## 3 bis. Provenance `metadata.t4` d'un carnet dont le code est traduit

Le rendu d'un carnet dont au moins une cellule de code est traduite porte, dans son bloc `metadata.t4`, deux faits que le rendu actuel ne porte pas :

- `translated_code: true` — le code du carnet n'est pas celui du pivot octet pour octet : ses cellules de code ont été substituées depuis `text_<lang>` (commentaires, chaînes affichées, identifiants que le pivot traduit), comme les cellules markdown.
- `execution` — l'exécution de l'édition dans son propre dépôt : l'organe d'exécution (Papermill), la date et le résultat. Les sorties commitées sont les siennes ; `source_papermill` reste, lui, la référence de l'exécution du pivot français, et ne décrit plus les sorties du carnet rendu.

`render_notebook.py` doit donc produire, pour un carnet de ce type : les cellules de code substituées depuis `text_<lang>` (au lieu de copiées octet pour octet), la structure et les `execution_count` préservés à la substitution, puis une exécution du carnet rendu dans le dépôt de langue qui remplace les sorties par celles de cette exécution, avant d'écrire le bloc `metadata.t4` décrit ci-dessus. À l'état du 24/12, le moteur fait l'inverse : il copie le code et les sorties du pivot et n'écrit pas ces deux champs. Le contrat ci-dessus est fixé ici ; la réécriture du moteur est une tranche ultérieure, et aucun dépôt n'est généré entre-temps.

## 4. Le sens « aller » (hub → dépôt de langue)

Déclencheur : une fusion sur `main` du hub qui touche un carnet du périmètre ou un CSV. Chaque étape a déjà son outil ; le plan n'en crée qu'un (la génération de l'arbre).

| Étape | Geste | Organe existant |
|---|---|---|
| 1. Détecter | comparer `src_hash` des CSV au contenu des carnets : `SRC_DRIFT` (source modifiée), `TRAD_DRIFT` (traduction éditée), `ORPHAN_ROW`, `FR_CONTAM` | `check_translation_sync.py` (T2, `translations/ --check`) |
| 2. Réindexer | ajouter au CSV les cellules apparues dans les carnets, sans toucher aux colonnes cibles | `extract_cells_to_csv.py` (T1) et `sync_translation_perimeter.py` (dette d'indexation) |
| 3. Traduire | remplir `text_<lang>` + `hash_<lang>` des lignes dont `src_hash` a changé | `translate_csv.py` (T3, géré par `TRANSLATE_ENABLED`) |
| 4. Vérifier le périmètre | aucune cellule `text_<lang>` hors langue déclarée | `check_perimeter.py` |
| 5. Générer l'arbre | rendre chaque carnet du périmètre, copier les ressources, écrire le rapport de couverture et de coût | `generate_localized_repo.py` |
| 6. Publier | PR automatique sur `CoursIA-<lang>` | à câbler en fille 4 (CI d'aller) |

L'étape 5 refuse de s'exécuter si l'étape 4 échoue, si la colonne `text_<lang>` n'existe pas, ou si la cible d'écriture est à l'intérieur du hub. Elle n'appelle ni le réseau ni un moteur de traduction : traduire est le travail de T3.

## 5. Le sens « retour » (dépôt de langue → CSV)

Déclencheur : une PR fusionnée sur `CoursIA-<lang>` (correction de traduction, nouveau carnet proposé dans la langue).

| Cas | Geste | Organe |
|---|---|---|
| Une cellule **markdown** diffère de `hash_<lang>` | écrire le texte du jumeau dans `text_<lang>` et son empreinte dans `hash_<lang>`, par PR sur le hub | `sync_csv_from_twin.py`, à étendre : aujourd'hui il aligne **un** CSV sur **un** couple pivot/jumeau ; le retour doit parcourir une PR entière et vérifier que le `src_hash` du pivot n'a pas bougé depuis la génération |
| Une cellule de **code traduit** diffère du pivot | écrire le texte du jumeau dans `text_<lang>` et son empreinte dans `hash_<lang>`, comme la prose : c'est le flux ordinaire, et la génération suivante conserve la traduction en exécutant l'édition dans son dépôt | idem, à étendre : distinguer une traduction (comportement inchangé) d'une correction de fond |
| Une cellule de **code** porte une correction de fond (formule, paramètre, cellule cassée) | **jamais recopiée** : classée `CODE_DIFF` et signalée dans l'issue de synchronisation pour portage manuel vers le pivot français | idem, à étendre |
| Pivot et traduction modifiés tous les deux depuis la dernière synchronisation | **aucune résolution automatique** : la cellule est listée dans l'issue de synchronisation | T2 (cas « trad éditée » + « source modifié ») |

La règle de conflit est volontairement non automatique : le CSV est la mémoire des deux côtés, et une cellule conflictuelle est une décision humaine, pas une fusion de texte. C'est la fille 3 de l'Epic ; l'organe de génération ne fait rien dans ce sens.

## 6. État du corpus (mesuré le 2026-12-01, `main` = `75d47c4ca4f`)

Ces chiffres datent. Chacun se remesure avec la commande indiquée, depuis la racine du hub.

**Périmètre déclaré** — `python scripts/translation/check_perimeter.py --json-only` :

```text
verdict OK, csv_count 36, violation_count 0, advisory_count 0
```

Langues déclarées dans `translations/PERIMETER.md` : `en` pour 5 CSV (`complexity/complexity`, `genai/casestudies`, `genai/finetuning`, `genai/image`, `partner-course-quant-trading/partner-course`), `ru` pour 2 (`genai/casestudies`, `genai/image`). Les 31 autres CSV ne déclarent aucune langue cible.

**Lignes CSV et traductions déposées** — décompte `csv.DictReader` sur `translations/**/*.csv` :

| Grandeur | Valeur |
|---|---|
| CSV | 36 |
| Lignes (cellules markdown + code) | 41 699 |
| Lignes markdown | 26 127 |
| `text_en` rempli | 514 |
| `text_ru` rempli | 51 |
| Autres langues cibles | 0 |

**Carnets par CSV** — `python scripts/translation/measure_translation_debt.py --target-lang en` (agrégat) :

| Grandeur | Valeur |
|---|---|
| Carnets référencés par les CSV | 1 108 |
| Carnets référencés mais absents du disque | 96 |
| Cellules source (carnets présents) | 38 191 |
| Dette d'indexation (cellules source absentes du CSV) | 1 448 |
| Lignes orphelines (`cell_id` absent du carnet) | 628 |
| `text_en` vide alors que `text_fr` rempli | 41 185 |

Les 96 carnets « absents du disque » sont des chemins que les CSV désignent et que le hub ne porte plus sous cette forme (séries déplacées ou renommées depuis l'extraction) : l'organe de génération les saute avec le motif `source_missing` et les liste dans son rapport. Les lignes orphelines font refuser le rendu du carnet par `render_notebook.py` (refus inconditionnel, #13544 §3) : le remède est une resynchronisation T1, jamais une option de rendu.

**Couverture par série** — le rapport de `python scripts/translation/generate_localized_repo.py --lang en` (dry-run, sans `--out`) donne, pour chaque CSV, les carnets dans le périmètre, rendus, sautés et leur motif ; c'est la mesure à citer, elle évolue avec les CSV. À la date ci-dessus, aucune série ne peut être rendue intégralement : les cinq CSV qui déclarent `en` ne portent qu'une fraction traduite de leurs lignes (mesure au rapport de l'organe, colonne des cellules non traduites).

**Notebooks du hub** — `git ls-files '*.ipynb'` : 2 324 carnets suivis, dont 29 jumeaux `_en.ipynb`. Les carnets du hub hors de tout CSV (le hub compte plus de carnets que les 1 012 présents référencés) n'entrent dans aucun dépôt de langue tant qu'ils n'ont pas de CSV.

## 7. Non vérifié / décisions ouvertes

- **Nom des dépôts.** `CoursIA-<lang>` est un nom d'attente. Le mainteneur étudie un nom plus international ; `CoursIA` resterait le hub. Aucun dépôt, domaine ni organisation n'est créé avant la décision, et la vérification de marque lui appartient.
- **CI du dépôt de langue.** Quels contrôles tourner sur `CoursIA-<lang>` (validation `nbformat`, exécution, lien de retour vers le pivot) n'est pas défini. La CI de la flotte du hub n'y est pas copiée (§3).
- **Stockage des figures.** Les carnets copient leurs sorties, images comprises ; les `assets/` et `data/` sont copiés tels quels. La question d'un stockage détaché (Git LFS, hébergement séparé) pour les dépôts enfants n'est pas tranchée ; elle se pose dès qu'une série pèse.
- **Catalogue localisé.** `COURSE_CATALOG.generated.*` est un produit du hub ; son équivalent par langue n'existe pas.
- **Dossier `MyIA.AI.Notebooks`.** Conserver ce nom dans les dépôts enfants simplifie le retour ; un nom par langue est envisageable au prix d'une table de correspondance dans l'organe de retour.
- **README rendus.** Un seul README du hub a aujourd'hui un CSV de prose (`MyIA.AI.Notebooks/cross-series/i18n/README.csv`). L'organe de génération ne rend pas les README ; le rendu par `scripts/i18n/render.py` se branche en fille 4, avec le premier rendu réel.
- **Dette d'indexation et orphelins.** La dette d'indexation et les lignes orphelines (mesures au tableau de la section 6) sont une condition préalable du sens aller, pas du plan : ils se traitent par `sync_translation_perimeter.py` puis T3, avant toute génération.

## Voir aussi

- [`translations/PERIMETER.md`](../../translations/PERIMETER.md) — matrice CSV × langues, source de vérité du périmètre
- [`scripts/translation/README.md`](../../scripts/translation/README.md) — schéma CSV, T1 à T3, organe de génération
- [`localized-repos-contribution-circuit.md`](localized-repos-contribution-circuit.md) — circuit de contribution d'un dépôt de langue : les quatre surfaces qu'un lecteur y peut modifier, le chemin par lequel sa correction devient durable, et ce que la génération suivante effacerait
- [`translation/translation-override-protocol.md`](../translation/translation-override-protocol.md) — quand resynchroniser un CSV par `T1 --update`
- [`i18n/CSV-by-series-design.md`](../i18n/CSV-by-series-design.md) — design CSV par série

See #29530
