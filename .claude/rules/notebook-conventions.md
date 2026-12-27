---
paths: MyIA.AI.Notebooks/**/*.ipynb
---

# Notebook Conventions

**Regles user (C.1/C.2/C.3 detaillees)** : voir CLAUDE.md section C.

## Manipulation

- Utiliser `scripts/notebook_tools/notebook_helpers.py` et `notebook_tools.py` (PAS de code Python ad-hoc)
- `NotebookEdit` pour cell-level changes — references par `cell_id`, pas par index
- Insertions multiples : travailler BAS vers HAUT (evite index shift)
- Re-read le notebook apres chaque edit (indices changent)
- `git diff` apres modifs : enrichissement = insertions > deletions
- Ne pas substituer un séparateur horizontal par un autre (`---`, `***`, `* * *`, `___`) dans une cellule existante sans le déclarer dans le body de la PR ; organe : `scripts/ci/check_hr_substitution.py` (#14683).

## Structure pedagogique

- Header obligatoire : navigation, objectifs d'apprentissage, prerequis, duree estimee
- Pas de cellules code consecutives sans markdown entre elles
- Interpretation APRES chaque output significatif
- Introduction de section AVANT le code qu'elle introduit
- Conclusion avec table recap en fin de section majeure
- **Le carnet présente l'état final corrigé, pas l'histoire de sa correction** (Epic #20250). Corrigenda, identifiants de cycle (`c.NNNN`), lanes et machines, DM, réserves de review, horodatages, « cellule N corrigée » : leur place est le corps de la PR, l'issue et l'historique git. Une mention isolée de provenance reste admise ; le défaut est la **part** de la prose qu'occupe ce récit, en-tête compris. Organe : `scripts/notebook_tools/check_activity_leak.py` (`--diff` sur les passages ajoutés, `--notebook` pour le détail).
- **Série en finition** (régime #19297) : README de série avec `## Objectifs d'apprentissage` ; chaque carnet du chemin principal finit par `## À retenir`, `## Vérifiez votre compréhension` (questions tirées du carnet, réponse repliée) et `## Pour aller plus loin` ; capstone là où il vient naturellement. Série par série, jamais en reprise de masse ; markdown seul, donc sans ré-exécution (C.2/C.3). Détail : [finition-de-serie.md](../../docs/reference/finition-de-serie.md).
- **« Vérifiez votre compréhension » porte des réponses repliées ; « Exercices » n'en porte pas** (#27611, constat du mainteneur sur la PR #27049). Les deux formats ne se confondent pas : le bloc de compréhension est un bloc `<details>` « Éléments de réponse » (ou un `<details>` par question), dont chaque réponse est **ancrée au contenu réel du carnet** — une sortie, une mesure, une preuve ; les exercices restent volontairement sans réponse, par convention. L'organe `scripts/notebook_tools/check_end_block_answers.py` liste, par série, les carnets dont le bloc canonique ne porte pas de réponse ; il est branché **advisory** dans la fast lane (il signale, il ne confisque pas le merge).
- **Pas de dénominateur de série dans l'en-tête** (#23738, case 3 de #23678) : un carnet ne déclare pas la forme `**Notebook** : X/N` — la forme canonique est `**Notebook** : X`. L'effectif d'une série est une donnée **dérivée**, dont la source de vérité est le catalogue généré (`COURSE_CATALOG.generated.json`, champs `serie`/`sous_serie`) ; le recopier dans chaque en-tête le rend obsolète à la première accrétion (mesure : l'arrivée de `RL-06f` le 30/10 a périmé 14 en-têtes d'un coup, le déchet voyageant par duplication d'en-tête plus que par le temps). Un span de code inline qui cite la forme interdite (`` `**Notebook** : 6f/13` ``) documente la règle, il ne la viole pas. Organe : `scripts/notebook_tools/check_series_denominator.py`, branché advisory dans la fast lane (#23951) — `python scripts/notebook_tools/check_series_denominator.py <séries touchées>`.

## Enchainement et ordre canonique des cellules (Epic #3240)

Les cellules doivent suivre un **ordre canonique** sans glissement ni oubli. Friction observee en cours ("certaines choses n'etaient pas a leur place"). Regles :

- **Numerotation monotone** : un en-tete numerote (`## 3.`, `### 3.2`) ne revient jamais en arriere sous le meme parent. Un redemarrage a 1 = nouveau groupe legitime (nouvelle partie / apres un sommaire).
- **Exercice/Exemple ordonnes** : les labels `Exercice N` / `Exemple N` sont en ordre croissant dans leur sequence respective (les deux cohabitent, cf [exercise-example-labeling.md](exercise-example-labeling.md)).
- **Pas d'intro orpheline** : une cellule markdown qui annonce du code imminent ("executons le code ci-dessous :") est **suivie** d'une cellule code (sinon = cellule oubliee/deplacee).
- **Interpretation APRES le code** : un markdown d'interpretation ("on observe que...") suit l'output qu'il commente, jamais avant.

**Outil** : `scripts/notebook_tools/scan_cell_ordering.py` (`<nb>` | `--family <subpath>` | `--all`, `--severity`, `--fail-on`). Skill `/check-cell-order`. Chaque finding HIGH se **ground-truth** avant correction (G.1 — le signal n'est pas un verdict). Un reorder via `NotebookEdit` **vide les outputs** -> re-executer (C.2) avant commit. Detail workflow : skill `/check-cell-order`.

## Execution

- **Python notebooks** : Papermill pour batch (`notebook_tools.py execute <path>`)
- **.NET notebooks** : Papermill avec kernel `.net-csharp` fonctionne (verifie SW-3, 50/50 cells), **cellules `#!import` comprises** (re-mesure 2026-12-22 : 14 cellules `#!import` sur 745 carnets `.net-csharp`, aucune en erreur, 3 portant `papermill.status = completed` avec des sorties reelles). Le MCP Jupyter cell-by-cell est reserve a la mise au point interactive : il n'est jamais le chemin de re-execution d'un carnet .NET.
- **.NET figures** (Prong-A #3801) : `#r "nuget:"` charting est bloque headless (c.547-L1) → utiliser la technique **C548-L2 « zero-restore »** = **SVG inline** emis en `text/html` (`record PlotSvg` + `Formatter.Register`, ou `display(HTML(...))` direct), zero NuGet — jamais un workaround ASCII. **La variante Plotly.js-par-CDN est RETIREE** (#6927/#6946) : GitHub sandboxe les `<script>`, donc elle rend **blanc** partout ou le notebook est consulte plutot qu'execute — 8 notebooks mesures. Templates canoniques verifies + gate de merge : [docs/reference/dotnet-plotly-zero-restore.md](../../docs/reference/dotnet-plotly-zero-restore.md).
- **WSL notebooks** (GameTheory/Lean) : `wsl_papermill.py` (cf [.claude/rules/wsl-kernels.md](wsl-kernels.md))
- Working directory explicite pour notebooks avec paths relatifs
- `BATCH_MODE=true` pour notebooks avec widgets interactifs
- **QuantConnect QuantBook notebooks** (L574 ★★) : re-exec **QC Cloud uniquement** via MCP `qc-mcp` (`create_compile` + `create_backtest` + `read_backtest`). Tentative Papermill locale = FAIL (kernel `QuantBook()` absent, exécution QC Cloud obligatoire). Validateur `scripts/audit/check_cost_metadata.py` lit `cost.validator == qc_cloud` pour ces notebooks (sinon `MAJOR qc_notebook_no_validator`). Cf [CLAUDE.md QUANTCONNECT](../../CLAUDE.md#quantconnect-résumé) pour la discipline backtest obligatoire après modification.

## Cellules code : output systematique (anti faux-positif maturite)

**Convention user 2026-05-31.** Toute cellule code executable doit produire un **output**, pour que la porte catalogue `all_have_outputs` soit un signal **vrai** (et non un cas a forgiver cote detecteur). On corrige l'**artefact**, pas l'instrument de mesure.

- Cellule setup / imports / defs / guards qui ne produit rien naturellement => ajouter un **print informatif de confirmation** : `print("Imports OK : semantic_kernel, nest_asyncio")`, `print(f"Kernel configure : {kernel.service_id}")`, `print(f"{len(funcs)} fonctions definies")`.
- **Print informatif, jamais du bruit.** `print("ok")` repete partout = gaming du detecteur (famille incident #1214), INTERDIT. Le print doit dire ce que la cellule a accompli.
- **JAMAIS printer une valeur de secret / cle** (`print(api_key)` interdit). Confirmer la presence sans reveler : `print("Cle API chargee" if key else "Cle MANQUANTE")`.
- Stub d'exercice : garde `print("Exercice a completer")` (deja conforme C.1, aucun changement).
- **Un print ne remplace PAS l'execution reelle** : une cellule LLM/API doit montrer sa **vraie** reponse, pas un `print("done")` creux sur un appel echoue. Provisionner le `.env` d'abord (regle F), puis re-executer.
- **Forward convention** : appliquer en editant/finalisant un notebook (surtout pour le faire passer BETA -> PROD) et pour tout nouveau notebook. Ne PAS reserialiser en masse des notebooks deja PRODUCTION juste pour ajouter des prints (churn C.3 interdit).

## Patterns stub d'exercice (rule C.1)

`raise NotImplementedError` / `assert False` / `1/0` **INTERDITS partout** (notebook doit s'executer end-to-end). Patterns corrects :

| Contexte | Pattern |
|----------|---------|
| Top-level | `print("Exercice a completer")` ou `pass` |
| Methode classe | `def foo(self): pass  # TODO etudiant : <desc>` |
| Fonction utilitaire | `def helper(...): return None  # TODO etudiant` |
| Variable attendue | `result = None  # TODO etudiant : remplacer par compute_thing()` |

Preserver TOUS les commentaires `# TODO`, `# Indice`, `# Etape N`. Remplacer `raise NotImplementedError` legacy par ce pattern = **conforme**, anti-regression ne s'applique pas.

Le stub `pass` est propre a Python ; un carnet qui heberge un autre langage (Solidity, Lean, C#, Prolog) emploie un stub valide dans ce langage — le squelette remis a l'etudiant doit compiler (#22840 : `pass;` dans des contrats Solidity SC-05/06/10/12).

Un stub ne rend **jamais** une verite en dur (`return True`, `{"ok": True}`) : sa valeur de retour doit etre **indiscernable de « pas fait »** (`None`/`False`/`[]`/`0`), sinon la sortie committee affirme un resultat jamais verifie — detecteur : `scripts/notebook_tools/detect_stub_truth_returns.py` (#14817).

## Commit avec outputs (rule C.2)

Tout notebook committe : `execution_count: <int>` + `outputs: [...]` coherents pour chaque cellule code executable. Modification source = re-execution complete avant commit. Exception : modifs uniquement markdown → outputs precedents valides.

## Scope strict re-execution (rule C.3)

Commit UNIQUEMENT les notebooks dont la source a change (`git diff <nb> | grep -cE '^\+\s*"source"' > 0`). Pour audit/inventaire : Papermill dans `/tmp/audit_<famille>_$(date +%s)/`, rapport sur dashboard, pas dans le repo.

## Interprétation grounded (rule C.4)

**Convention issue #8364 (EPIC #8052).** Une cellule markdown d'interprétation ne cite **que** des valeurs présentes dans les outputs observés des cellules de code adjacentes (ou explicitement référencées). Complète le positionnement canonique « Interpretation APRES le code » (section *Enchainement* ci-dessus) en gouvernant le **contenu** cité, non plus seulement l'ordre.

- Une valeur citée absente de l'output → **re-executer pour la mesurer** (règle F HARD : install/invoke/re-plug le vrai outil, cf [sota-not-workaround.md](sota-not-workaround.md) Stop & Repair), ou **reformuler sans la citer**. Jamais de prose écrite d'abord puis « validée » contre l'output après.
- **Pour une PR « alignement doc-honesty »** : ne JAMAIS ré-aligner la prose sur un output qui la contredit sans **diagnostiquer la cause de la dérive**, et écrire dans le body l'un des deux verdicts `CAUSE_FIXED` / `CAUSE_INTRINSIC` (condition d'entrée de `CAUSE_INTRINSIC` : *l'outil existe-t-il ?*, vérifiée à la source) (critères et actions : [docs/reference/notebook-quantitative-prose.md](../../docs/reference/notebook-quantitative-prose.md)). Ré-aligner sans diagnostic = consacrer la dégénérescence ; ré-aligner sur une sortie dégénérée (repli, clé absente, outil manquant) rend la prose vraie sans réparer le carnet, ce n'est **pas** une correction : on répare la cause, la prose suit. Voir aussi [secrets-hygiene.md](secrets-hygiene.md) règle 6 (jamais hand-editer un output — corriger la cause + re-executer).

## Valeurs quantitatives en prose : retirer plutôt que ré-épingler (rule C.5)

**Mandat user #9377** — « les données quantitatives doivent être tenues par le CI, pas dans la prose manuelle ». Vaut **à l'intérieur des notebooks**, où la même pathologie rouvre un ticket #8052 à chaque re-exécution.

**Toutes les valeurs ne sont pas équivalentes** — c'est ce qui rend la règle applicable plutôt que dogmatique :

| Classe | Exemple | Décision |
|--------|---------|----------|
| **Structurel** | `2^225` combinaisons → speedup `~2.8e24x` ; nombre de contraintes ; complexité | **GARDER** — stable d'une machine à l'autre, c'est du contenu pédagogique réel |
| **Machine-dépendant** | temps absolus (`~21 s`, `24-127 ms`) | **RETIRER** — renvoi à la cellule de mesure ; si le coût relatif porte le propos, l'écrire en **rapport** (cf ci-dessous) |
| **Donnée en unité de temps (data-unit)** | moyenne de trajet `15.33 min` (Infer-1b) ; durée de contenu `30 sec` ; estimation pédagogique `Durée : ~2 h` | **GARDER** — c'est une *donnée* déterministe (statistique, longueur de contenu, estimation humaine), pas un runtime ; ne dérive pas à la re-exécution |
| **Env-dépendant (observé)** | table de versions `NumPy 2.4.2` écrite à la main | **RETIRER** quand une cellule imprime déjà la version (source unique = l'output) |
| **Env-dépendant (exigé)** | `Python 3.10+`, `.NET 9.0` | **GARDER** — c'est une **décision de projet**, pas une observation ; ne dérive pas |
| **Stochastique seedé** | fitness d'un GA à `seed=42` | **GARDER** — reproductible, donc stable |
| **Stochastique non seedé** | utilité CFR après une itération unique | **RETIRER** ou **seeder** — jamais citer une valeur d'instance |

**La frontière est la machine-dépendance, pas « nombre + unité »** (arbitrage #9434) : *« cette valeur changerait-elle si je ré-exécutais le notebook sur une autre machine ? »* — non pour un data-unit, oui pour un runtime. Classifieur : [`scan_quant_classify.py`](../../scripts/notebook_tools/scan_quant_classify.py) + son [golden set](../../scripts/tests/golden_quantitative_claims.json).

Trois arbitrages qui gouvernent les cas-limites — **quand D.5 et #9377 s'appliquent tous deux, retirer gagne** (retirer sort la valeur du domaine de D.5) ; **le coût relatif se garde, le coût absolu se retire** (`0.2 s contre 0.1 s` → `~2x le coût du filtrage`, invariant si les deux termes sont mesurés dans la **même** cellule) ; **reformuler ne doit pas maquiller** une contradiction visible dans l'output. Détail et justifications : [docs/reference/notebook-quantitative-prose.md](../../docs/reference/notebook-quantitative-prose.md).

Critère de relecture : **la prose modifiée cite-t-elle encore un nombre qui rebougera au prochain passage kernel ?** Si oui, la PR ré-épingle et §D.5 s'applique dans toute sa rigueur.

See #9377, #8052, #9434.

## Compagnon a kernel Lean pour les lakes (rule C.6)

**Mandat user 2026-08-19** : « ma preference quand c'est possible va a la mise en place d'un **Notebook sous kernel Lean** a cote du Notebook Python, plus lisible que des loaders surtout quand il s'agit de presenter des lakes complexes. Idealement on veut les deux, mais bon c'est du travail, alors fais au mieux. »

Presenter un lake (`*_lean/`) via un notebook `python3` qui **affiche du `.lean` comme du texte** est la forme degradee. La forme preferee est un notebook a kernel **`lean4-wsl`** ou les enonces **compilent** dans le notebook, place **a cote** du notebook Python (qui garde la narration, les figures, l'interfacage) — pas a sa place.

Le patron existe deja dans le depot, avec sa convention de nommage : `Lean-12` / **`Lean-12b`**, `Lean-16b` / **`Lean-16d`**, **`Lean-11`** / `Lean-11-Python`, et tous les `GameTheory-Nb-Lean-*`. Il y a a l'etendre, pas a l'inventer.

- « quand c'est possible » et « fais au mieux » sont dans le mandat : un compagnon Lean n'est pas un gate de merge. Un notebook Python seul reste mergeable — c'est le **defaut cible** qui change, pas le seuil de refus.
- Un lake enrichi sans qu'aucun notebook ne cite les modules ajoutes est le vrai defaut : **c'est la visibilite du travail formel qui disparait**, mesuree a 13-20 % de declarations citees et **97 modules sur 177 invisibles** (2026-08-19). Suivi : **EPIC #11703**.

## Ancrage `code[N]` : resoudre au HEAD, pas au MAIN (rule C.7)

**Vague enrich #13410 (roo-extensions #3374).** Un pointeur `code[N]` ecrit dans le markdown doit designer la cellule qu'il vise **dans l'etat final de la branche (HEAD)**, apres toutes les insertions — jamais dans la mise en page de `main` depuis laquelle le generateur a travaille.

- **Convention unique** : `code[N]` = la **N-ieme cellule CODE**, comptee a partir de 0, **au HEAD**. Pas d'index absolu de cellule, pas de mix des deux espaces (#14111 et #14117 utilisaient des sens opposes ; #14161 a ecrit contre le layout absolu de MAIN et 5/8 pointeurs atterrissaient sur du markdown ; #14166 melait les deux espaces — 12 ancres sur 13 fausses au head).
- **Rebasage post-insertion** : les insertions markdown declalent tout ce qui suit. Generer les ancres **apres** avoir insere toutes les cellules (ou re-verifier chaque ancre contre le layout final). Les insertions BAS→HAUT changent les indices au-dessus, pas en dessous — recalculer systematiquement.
- **Fidelite ancre-contenu (C.4 etendu)** : une ancre `code[N]` qui cite un nombre, une signature ou une entite (`Switch`, pas `Race`) doit verifier son contenu contre la **sortie reelle** de la cellule cible au HEAD. Une entite nommee dans un bloc de code du markdown doit exister dans le code ou les sorties du notebook.
- **Validation pre-commit** : `python scripts/notebook_tools/scan_enrich_quality.py <nb> --base <base.ipynb>` — 0 finding HIGH. Le gate CI `Enrich-quality gate` rejette la PR sur toute **regression** HIGH (ancres hors-head, perte d'accents ≥ 60 %, reecriture < 25 % de survie, href 404, entite fantome, solution complete devant un exercice TODO).

See #13410 (commentaires 2026-09-01 19:36Z / 20:19Z), roo-extensions #3374.
