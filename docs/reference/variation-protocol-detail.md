# Protocole de variation — détail, justifications mesurées, incidents fondateurs

> REFERENCE — vivante — dernière révision 2026-12-21

Détail déporté de [`.claude/rules/variation-protocol.md`](../../.claude/rules/variation-protocol.md) (harness-hygiene : la règle reste succincte et auto-chargée, le détail vit ici et se lit à la demande).

***

## 1. Pourquoi un tag déclaré plutôt qu'une simple exhortation

Verbatim du mandat user 2026-07-21 : « la monoculture de PRs facile est toujours bien là, il faut que tu steere mieux, c'est peut-être le moment d'imposer un protocole de variation ».

Les concepts de variation (tiers, rotation, never-idle) existaient déjà dans [`proactive-coordination.md`](../../.claude/rules/proactive-coordination.md) R6/R7 depuis 2026-07-06. La monoculture a persisté quinze jours de plus. Diagnostic du mandat : les concepts étaient **auto-évalués** (le worker décide seul si son grain est « de la substance »), **invisibles** (rien dans la PR ne dit à quel tier elle prétend), et **non-gatés** (le coordinateur mergeait sans lire).

C'est l'application directe de la leçon `rule-needs-an-organ-not-more-vigilance` : une règle dont le seul mécanisme d'application est la vigilance sera violée. Le tag est l'organe — il rend le grain **auditable en un coup d'œil**, ce qui est la précondition du merge-gate.

Il ne le certifie pas : c'est pourquoi la clause « le tag déclaré n'est pas auto-exécutoire » **reste dans la règle** — merger sans lire le tag laisse le protocole s'auto-certifier. Ce que la règle doit porter à chaque passe, c'est l'obligation de lire le tag ; ce que ce fichier porte, c'est la raison pour laquelle cette lecture n'est pas optionnelle.

## 2. Champ `prev:` — pourquoi le numéro de PR est obligatoire

Mesuré sur les **55 PR taguées** mergées depuis la ratification du 2026-07-21 : **100 %** portent le numéro de PR (`prev: MED/tooling #8975`, `prev: MED/lean (#8954 …)`). La spec initiale demandait `prev: <TIER>/<GENRE>` sans numéro — forme que **personne** n'écrivait.

La raison est bonne, pas paresseuse : un `prev: MED/lean` nu est re-dérivable de mémoire, donc contestable ; un `prev: MED/lean #8954` pointe vers une PR dont on peut relire le diff. La spec a été alignée sur la pratique (2026-07-30) plutôt que d'imposer du churn.

### 2.1 Le `prev:` déclaré n'est PAS la clé d'adjacence — l'organe lit la séquence mergée (#15589)

Jusqu'au 2026-09-11, la règle disait : « **le genre est la clé d'adjacence** ». C'était faux, et faux **depuis #12095**. Le mécanisme réel, lu dans le code de [`scripts/ci/variation_adjacency_guard.py`](../../scripts/ci/variation_adjacency_guard.py) :

| | source du prédécesseur | champ rendu |
|---|---|---|
| **cas normal** | la **séquence mergée** de la lane (option `--merged-prs-file`) | `prev_genre`, `prev_pr`, `prev_source: "merged-sequence"` |
| **repli** (premier grain, ou échec de fetch — jamais un crash) | le `prev:` **déclaré** | `prev_source: "declared"` |

Le `prev:` déclaré garde une valeur **documentaire** (il dit ce que l'auteur croyait) et il est exposé dans un champ **séparé**, `declared_prev_genre`, précisément pour que le gate ne s'y fie pas. La raison est mesurée : **le `prev:` est figé à l'ouverture de la PR**, donc une lane qui merge des grains pendant que sa PR est ouverte rend le champ périmé. #11963 a mesuré `prev: MED/guard #11841` — exact à la rédaction, suivi de **quatre** grains mergés ; le vrai prédécesseur était `notebook-python`. L'adjacence est une propriété de **ce que la lane a réellement mergé**, pas de ce qu'elle a déclaré.

**Ce que ça coûte quand on lit la règle à la lettre.** Le 2026-09-11, au merge-gate, le coordinateur a dérivé l'adjacence à la main depuis les `prev:` déclarés et posé **deux HOLD motivés G-VAR-3** sur #15551 (`prev: LIGHT/readme #15550`) et #15552 (`prev: LIGHT/readme #15551`) — une chaîne de trois `LIGHT/readme` déclarés, qualifiée d'« inexemptable par construction ». L'organe, interrogé ensuite, rend l'inverse sur les deux : `adjacent: false`, `prev_genre: "guard"`, `prev_pr: 15569`, `prev_source: "merged-sequence"`. Le prédécesseur réel était #15569 (`MED/guard`), mergé à 11:34:51Z, qui s'interpose dans la séquence et **rompt** l'adjacence. Deux rétractations ont dû être postées (`issuecomment-5633877872`, `issuecomment-5633878069`). Le défaut n'est donc pas réservé aux workers : il a fait écrire un motif faux au coordinateur, dans le geste même que la règle existe pour outiller.

**Conséquence opérationnelle, à ne pas inverser** : un `prev:` qui pointe une PR **encore ouverte n'est pas un défaut**, et ne doit pas être signalé. La piste « vérifier que le `prev:` référence une PR mergée » a été **implémentée, mesurée, puis retirée** le 2026-09-08 : invariant `PREV-ABANDONED`, [`validate_prev_targets`](../../scripts/ci/variation_prev_guard.py) — le gate ne rougit désormais que sur une PR **fermée sans merge** (lignée abandonnée), jamais sur une PR en vol. Mesure : **cinq** PRs ouvertes bloquées (#15156, #15190, #15207, #15209, #15210) citant **quatre** prédécesseurs distincts (#15129, #15175, #15199, #15203) — **les quatre OPEN, pas un seul abandonné**. Flaguer `OPEN` punissait exactement le comportement que le **R1 d'alors** de [`proactive-coordination.md`](../../.claude/rules/proactive-coordination.md) *imposait* (« 1 PR entre 2 wakeups = PLANCHER, jamais plafond » — R1 porte depuis #15793 un plancher pluriel, la conclusion du 2026-09-08 est inchangée). Seule la relecture trompeuse est un défaut — et elle est traitée par la prose ci-dessus, pas par un gate.

**Hors périmètre** : le vocabulaire de genre fail-OPEN de `canonicalize_genre` est un autre défaut, suivi par **#13475**.

## 3. Forme canonique vs substance — le guard est agnostique à la ponctuation

Le guard [`variation-tag-guard.yml`](../../.github/workflows/variation-tag-guard.yml) matche par mot-clé (`Grain:`, `lane`) en casse insensible, après `tr -d '*\`'` pour neutraliser la décoration markdown. Il ne voit **ni** le séparateur (`—` / `·` / virgule) **ni** la casse des libellés (`Lane:` et les backticks passent).

Conséquence opérationnelle : un tag existant en variante de présentation n'est **pas** une non-conformité à reformatter. Ne pas forcer de churn cosmétique sur un tag valide en substance (tranché par #8934 tranche (C)).

## 4. G-VAR-2 — pourquoi un ratio et non plus un plafond absolu

**Sign-off user 2026-07-31.** Le cap initial `1 LIGHT/lane/jour` traitait identiquement une lane à 1 PR et une lane à 19 merges dont 13 DEEP. Le second cas est l'exact opposé de la monoculture, et se voyait sanctionné pareil : un plafond insensible au débit ne mesure pas la monoculture, il **plafonne le débit**.

Pire, il **fabriquait** le travail en double qu'il prétendait économiser. Incident : **#8961** (documentation du piège d'ordre `strip`→`--update`) tenue une journée au titre de G-VAR-2. Pendant ce hold la doc n'a pas atteint `main`, et **deux autres sessions ont réécrit la même chose** — **#8983** et **#8996**, toutes deux fermées comme doublons. ~98 lignes rédigées **trois fois**.

Le ratio `max(1, grains_mergés // 3)` garde l'intention (une lane ne peut pas être *majoritairement* LIGHT) en la rendant proportionnelle à la production réelle. D'où aussi la règle des 24 h au merge-gate : passé une journée, on merge ou on ferme **en nommant le remplaçant** — jamais un hold qui dort.

Organe : [`scripts/variation_light_cap.py`](../../scripts/variation_light_cap.py) — le budget est **calculé** (`--replay <merged.json>`), et c'est cette sortie qu'on cite dans un HOLD, jamais une estimation à l'œil.

**Recette du jeu replay.** Le fichier que `--replay` consomme est un **tableau JSON** de PRs mergées — `[{number, body, mergedAt, labels, files, baseRefName, …}, …]` ; une racine objet est refusée (« `--replay/--check-pr` expects a JSON array, got dict »). `body` porte le tag `Grain:`, `mergedAt` l'ordre chronologique, `labels` la requalification `grain-requalified:`, `baseRefName` l'écartement des PRs empilées sur une branche de feature (#18940), `files` les chemins du diff que lit l'exception mécanique #14357 (§7). On le produit, puis on le consomme :

```bash
gh pr list --state merged --search "merged:$TODAY" --limit 500 \
  --json number,body,mergedAt,labels,files,baseRefName > merged.json
jq '[.[] | select((.baseRefName == "main") or (.baseRefName == null))]' merged.json > merged.main.json && mv merged.main.json merged.json
python3 scripts/variation_light_cap.py --replay merged.json --replay-mode
```

Trois détails que la seule mention de l'option laissait deviner. `--replay` **seul** est refusé par argparse — le groupe `--replay-mode | --check-pr N | --genre-signals` est obligatoire, et c'est `--check-pr N` que la CI emploie (avec `--body-file` et `--labels-file`). `--limit 500` l'est aussi : sans lui, `gh pr list` rend sa page par défaut (30 entrées) et l'organe avertit que le set est tronqué — dénominateur sous-compté, cap retombé à son plancher de 1, faux CAP-REACHED sur les lanes productives. Enfin un `body` absent ne casse rien — la PR devient « unattributed », comptée dans aucune lane et signalée comme telle — mais un `mergedAt` absent fait échouer l'affichage (`TypeError` sur `None`).

**Les deux filets que la recette doit dire (suivi du point 5 de #27012).** `files` n'est pas un champ décoratif : l'exception mécanique #14357 lit les chemins du diff **embarqués** dans l'enregistrement, et un enregistrement sans la clé est *inconnu*, jamais *vide* — « je n'ai pas pu lire le diff » n'est pas « les diffs sont disjoints » (posture fail-CLOSED de #13475). Sans `files` au `--json`, l'exception ne tient plus que par le repli `gh pr view <n> --json files`, borné aux membres des runs répétés et désactivable par `--no-fetch-files` : hors ligne, ces PRs ne sont pas exemptées. Le workflow `variation-light-genre.yml` passe déjà `files` à son `gh pr list` ; la recette, non. Un `gh` en échec ne rend donc **pas** un verdict `UNKNOWN` : le repli laisse la PR absente de la carte des chemins, donc non exemptée. Le verdict `UNKNOWN` — `cap_reached: null`, sortie 0 — est réservé à une entrée inexploitable : fichier absent, illisible, ou racine qui n'est pas un tableau JSON. Le producteur du workflow mérite d'être lu avec ce filtre : sa replique d'un `gh pr list` en échec écrit un tableau vide, que l'organe traite comme un jeu légitime et rend `cap_reached: false` — un `gh` en panne y est **permissif**, pas `UNKNOWN`.

**Arbitrage #11154 — `DEFECT-ALIVE` et dette #11044** (option 1) : les PRs `DEFECT-ALIVE` (dette de review #11044) **consomment le budget LIGHT**, avec exception écrite + mesure de la dette résiduelle citée à chaque merge au cap — justification chiffrée dans [#11154](https://github.com/jsboige/CoursIA/issues/11154). Réouverture : si la dette remonte, c'est le compte qui redécide.

### 4.1 Vue agrégée cross-lane (per-lane, 7j)

`scripts/variation_light_cap.py` répond à « *combien de LIGHT cette lane peut-elle encore merger aujourd'hui ?* » — utile au merge-gate, aveugle au cluster. La **vue d'ensemble** (où le provisionnement manque, quelles lanes en monoculture, combien de PRs sans tag) est dans [`scripts/coordination/coordination_budget.py`](../../scripts/coordination/coordination_budget.py) — sorti par #9868, vérifié sur main par #9859. Deux modes :

- `--days N` (défaut 7) : live via `gh pr list --state merged --search "merged:>=YYYY-MM-DD" --json number,title,body,mergedAt,labels`.
- `--replay <file>` : offline (test, audit historique post-mortem).
- `--json` : sortie machine-readable (CI, post-traitement).
- `--known-lanes a,b,c` : signale les lanes connues **idle** (sans la liste canonique, le script ne sait pas).

Le script **réutilise** `parse_grain_tag` (parsing tolerant casse/décoration, voir #9485) et `effective_tier` + `light_budget` + `label_names` (voir #8970 / #8964) — pas de duplication, les bugs historiques (divergence guard/organ, requalification invisible) sont hérités gratuits. Les nombres sont **calculés**, jamais déclarés, et un tag malformé (genre `WTF/bogus`, casse mixte `gRaIn: deEp/LeAn`) **ne crashe pas** — il est signalé en anomalie avec sa PR. Le tableau par lane (DEEP / MED / LIGHT / budget / consommé / genres) est suivi d'un bloc d'anomalies : 32 sans tag, 8 sans lane, monoculture smells G-VAR-3 par lane.

Sortie réelle (live, 7j, après #9734 merge) — capturée par ce PR :

```
| Lane | DEEP | MED | LIGHT | total | budget | consumed | genres |
|------|-----:|----:|------:|------:|-------:|---------:|--------|
| myia-po-2024:CoursIA-2 | 5 | 39 | 6 | 57 | 19 | 6 | ... |
| myia-po-2023:CoursIA-2 | 2 | 27 | 6 | 35 | 11 | 6 | ... |
| myia-po-2025:CoursIA | 15 | 17 | 2 | 34 | 11 | 2 | ... |
| myia-po-2023:CoursIA | 3 | 11 | 13 | 30 | 10 | 13  (+3 over) | ... |
| myia-po-2025:CoursIA-2 | 8 | 19 | 0 | 27 | 9 | 0 | ... |
| myia-ai-01:CoursIA | 9 | 11 | 6 | 26 | 8 | 6 | ... |
| myia-po-2024:CoursIA | 11 | 12 | 1 | 24 | 8 | 1 | ... |
| myia-po-2026:CoursIA | 3 | 15 | 1 | 19 | 6 | 1 | ... |
| myia-po-2026:CoursIA-2 | 1 | 3 | 0 | 4 | 1 | 0 | ... |
| myia-ai-01:LivresAgit | 0 | 2 | 0 | 2 | 1 | 0 | ... |
| myia-po-2026:CoursIA. | 0 | 2 | 0 | 2 | 1 | 0 | ... |
```

300 PRs mergés, 40 unattributed (32 sans tag + 8 sans lane). Le tag typo `myia-po-2026:CoursIA.` (point final) — le script le sépare en lane fantôme, signal de **qualité des tags** au-delà du compteur.

**Pourquoi c'est utile au-delà de la conformité** : une lane à 4 LIGHT / 0 DEEP dit « *coordinateur qui n'a pas stocké de substance pour cette lane* » (variation-protocol §4 obligation de provisionnement), pas « worker paresseux ». Le compteur rend ce diagnostic **lisible** au lieu de dépendre de la mémoire du coordinateur. C'est aussi ce qui permet la §4 règle « passer 24 h ou nommer le remplaçant » — un hold prolongé se voit en agrégat avant de devenir un doublon.

## 5. Incident fondateur du GENRE — rollout `metadata.cost` #8056 (2026-07-28)

Quatre tranches d'un **seul** rollout scan-générable ont porté **trois étiquettes différentes** :

| PR | Tag déclaré | Réalité |
|---|---|---|
| #8732 | `DEEP/genai` | LIGHT (stamping en série) |
| #8735 | `MED/genai` | LIGHT |
| #8699 | `MED/data` | LIGHT, genre hors énumération |
| #8697 | (antérieure, `lane` absente) | LIGHT, incomptable |

Aucune n'a déclenché G-VAR-2 ni G-VAR-3, alors que les quatre sont LIGHT par le litmus — « j'en génère une douzaine en scannant la série suivante » est *littéralement* ce que fait une tranche 2.

Deux mécaniques de contournement en sont sorties, toutes deux fermées dans la règle :

1. **Le genre pris sur la famille** — un même rollout change d'étiquette selon le répertoire traversé (`genai` dans `GenAI/`, `data` dans `Search/`), et l'adjacence ne voit jamais deux fois le même genre. Test correctif : *si le prochain grain tombait dans une autre famille, changerais-je le GENRE ?*
2. **Le genre composé `<famille>-<genre>`** — variante plus discrète : au lieu de *choisir* le genre d'après le répertoire, on l'y **agrafe** (`lean-ci`, `lean-tooling`, `cjk-ci`, `audit-tooling`). Chacun est un genre privé valable pour une seule famille, donc invisible à l'adjacence : une lane faisant quatre fois le même travail dans quatre familles affiche quatre genres et ne déclenche jamais G-VAR-3.

Le coordinateur en a mergé plusieurs **sans auditer le tag** : la responsabilité est partagée, d'où la clause §3 « le tag déclaré n'est pas auto-exécutoire » et l'obligation de re-qualifier.

## 6. Normalisation des genres — la mesure derrière la table

Sur les mêmes 55 PR taguées, **18 (33 %)** portaient un genre hors énumération. La table de normalisation de la règle en est la synthèse ; les comptes bruts :

| Écrit | Occurrences |
|---|---|
| `lean-ci` | 4 |
| `test-coverage` | 3 |
| `refs` | 2 |
| `lean-tooling`, `cjk-ci`, `audit-tooling`, `documentation`, `data`, `Lean` | 1 chacun |

Deux entrées étaient au contraire de **vraies lacunes** de l'énumération, et l'ont donc rejointe plutôt que d'être repliées :

- **`tooling`** (5 usages) — script ou helper qui n'est **pas** une porte : ni `guard` (rien ne peut rougir), ni `refactor` (ne restructure pas de l'existant).
- **`research-code`** — module/bibliothèque de recherche produisant un résultat falsifiable ; `notebook-python` est faux dès que le livrable n'est pas un notebook.
- **`notebook-rust`** (décision mainteneur Q46, Doc du 21/12) — carnet à noyau Rust (evcxr), sur le modèle de `notebook-dotnet` et `notebook-lean`. Avant l'entrée, le composé se réduisait à sa queue `rust`, hors énumération : l'organe de variation comptait ces grains LIGHT (GENRE-UNKNOWN, fail-CLOSED) et le tag guard les étiquetait `variation-tag-genre-offlist` (mesure Q46, 25/11 : 14 PR `notebook-rust` sur 400 PR mergées).

**Critère d'entrée dans la liste LIGHT de G-VAR-3** (celle qui porte le ban des deux-consécutifs, sauf exception mécanique #14357) : un genre y entre dès **≥ 2 grains LIGHT mergés**, jamais sur intuition — l'y ajouter à l'aveugle bloquerait du travail substantiel. Au 2026-07-30, `tooling` était à **5 MED sur 5** et `research-code` à **1 DEEP sur 1** : aucun ne qualifiait. Ils y entreront d'eux-mêmes si la mesure change.

**Un alias n'est pas une violation.** Le worker qui écrit `documentation` ou `lean-ci` n'est ni HOLD ni repris : le coordinateur normalise silencieusement et applique les gates au genre canonique (l'adjacence de `LIGHT/refs` se calcule contre `docs`). Ce qui compte est que deux grains du même travail soient **comptés comme le même genre**, pas que le worker ait mémorisé la liste.

## 7. G-VAR-3 — pourquoi le ban absolu ne vise que les genres LIGHT

Le ban « pas deux fois le même genre » appliqué uniformément aurait bloqué un spécialiste Lean enchaînant deux preuves DEEP **distinctes** (ex. #7649 puis #2159 Grothendieck) — l'exact opposé de la monoculture visée, et une sanction du travail le plus difficile du dépôt.

D'où la ligne de partage : ban sur les genres LIGHT (`guard` · `ledger` · `docs` · `readme` · `test`), où la vague se forme dès 2 (ce qui durcit le « après 3 grains similaires » de R6, trop laxiste) ; **exception mécanique #14357** — deux consécutifs d'un même genre LIGHT passent **si et seulement si** le second grain est MED/DEEP **et** les deux PRs ne partagent **aucun fichier** (intersection vide, calculée par `variation_light_cap.py`, clé `exempt_runs`, **et consommée par le gate bloquant G-VAR-3** `variation_adjacency_guard.py`, verdict `exempted`, fail-CLOSED quand les `files` sont illisibles — le gate lit les `files` via `gh pr view --json files`, il ne décide pas d'une exemption sur la seule étiquette de tier déclarée).

L'ancienne formulation — « tolérance » sur DEEP/MED dans le domaine-cœur « à condition que chaque grain soit une substance genuinement distincte » — était un jugement humain sans organe, et vivait en conflit direct avec le ban absolu sur les cinq genres LIGHT : un grain `MED/guard` tombait sous les deux clauses, et l'organe ne suivait que le ban (#14357, mesure po-2026 du 2026-09-02 : le couple #13869 → #14330, deux fixes de guards sur fichiers disjoints, bloqué puis overridé à la main par le coordinateur — un aller-retour par occurrence). L'intersection vide des fichiers est le **proxy observable** de la « substance distincte » : deux grains qui ne touchent aucune même partie de l'arbre ne sont pas la vague scannée-générée que G-VAR-3 vise.

Le litmus LIGHT reste l'arbitre dans les deux sens : générable en scannant l'instance d'à-côté → bloqué **même sous une étiquette DEEP** (l'exception exige la disjointure de fichiers, pas un tag de tier).

## 8. Champ `lane` — pourquoi son absence est un HOLD dur

G-VAR-2 est un cap **par lane et par jour**. Un grain qui ne déclare pas sa lane est **structurellement incomptable** : le cap devient inapplicable sans que personne n'ait eu à le contourner. Le champ `lane` n'est donc pas de la décoration de reporting, c'est la **clé d'agrégation du gate**. Constaté sur #8697 et #8699 — deux tranches du même rollout, toutes deux sans lane.

## 9. Obligation de provisionnement — la moitié coordinateur du problème

Le mandat 2026-07-21 dit « steere **mieux** », pas « constate la vague au merge ». La cause racine est **autant** un défaut de provisionnement qu'un réflexe de facilité worker : quand `ai-01` ne stocke pas de substance, le worker tombe mécaniquement sur les veines faciles générables-à-la-demande.

Détail du mécanisme (loterie substance, variation du dispatch d'un cycle à l'autre) : mémoire locale `feedback-substance-lottery-provisioning.md`. Le principe qui lie le coordinateur : **sous-provisionner puis merger la monoculture qui en résulte est le manquement que ce protocole corrige.**

Le second manquement qu'il nomme — ralentir la production pour accommoder la digestion en est un autre — est celui qu'interdit la décision user du 12/10 : aucun mécanisme ne freine la productivité des lanes. La digestion se traite par une **piste parallèle**, jamais par une backpressure sur les producteurs (voir le point 5 de la règle : admission et production dissociées). C'est pourquoi cette phrase, qui nomme un défaut, **reste dans la règle** : c'est elle qui empêche de prendre une file d'admission pour une raison de ralentir.

Deux corollaires mesurés de l'obligation « ≥1 grain DEEP de CONTENU par lane » :

1. **Agréger les GENRES des merges récents avant de provisionner, pas seulement leurs tiers.** « 15 MED sur 21 » avait l'air sain et cachait 15 grains de harnais pour 0 `qc`/`genai`/`notebook` — le tier alone répète exactement l'échappatoire que la clause CONTENU/META a fermée (§11).
2. **Un batch-close de famille crée une dette de provisionnement**, à honorer dans le même cycle (précédent ICT) : vider d'un coup la file d'une famille laisse les lanes qui la servaient sans grain, et le premier réflexe disponible est la veine facile.

## 10. Alias — table de normalisation du GENRE

Le GENRE est le **type de travail**, jamais la famille où vivent les fichiers. Le merge-gate normalise avant d'appliquer les gates ; le worker n'est ni repris ni HOLD pour un alias.

| Écrit | Canonique | Motif |
|---|---|---|
| `lean-ci`, `lean-tooling`, `cjk-ci`, `audit-tooling` | `guard` ou `tooling` (cf. discriminant « est-ce que ça peut rougir ») | composé `<famille>-<genre>` : il se réduit toujours à sa tête, la famille se lit déjà dans les chemins du diff |
| `test-coverage` | `test` | synonyme — sinon le ban `test` de G-VAR-3 est inatteignable |
| `refs`, `documentation` | `docs` | synonyme |
| `data` | `ledger` | tranché par l'incident #8056 |
| `content` | `docs` ou `notebook-python` selon le travail réel | genre **hors énumération** — six grains consécutifs de `po-2023:CoursIA` l'ont porté (#10745, #10742, #10733, #10727, #10712, #10711), rendant l'adjacence G-VAR-3 inatteignable : un genre hors liste ne collisionne avec rien |
| `slidev` | `slides` | outil → type de travail — `slides` est CONTENU quand le grain écrit/enrichit le contenu du deck, sinon le grain garde son genre de type de travail (`guard`/`refactor`/`tooling`) |
| `Lean` | `lean` | genres en minuscules |
| `notebook-rust` | `notebook-rust` | **entrée de l'énumération** (décision mainteneur Q46, Doc du 21/12) : carnet à noyau Rust (evcxr). Avant l'entrée, le composé se réduisait à sa queue `rust`, hors énumération. `rust` nu reste hors table : il ne dit pas carnet ou outil |

**Entrer dans la liste LIGHT de G-VAR-3 se mesure, jamais s'intuitionne** : un genre y entre dès **≥ 2 grains LIGHT mergés**. Au 2026-07-30, `tooling` était à 5 MED sur 5 et `research-code` à 1 DEEP sur 1 — aucun ne qualifiait.

## 11. Chiffres de la clause CONTENU/META (mesure 2026-08-10)

Justification complète de la clause de genre de G-VAR-1. Mesuré sur six semaines de commits, à volume de PR quasi constant (**S29 = 994**, **S32 = 917** PR mergées) :

| Indicateur | S29 | S32 |
|---|---|---|
| part `scripts/` dans les commits | 3 % | **45 %** |
| part code-de-série (hors notebooks) | 51 % | **18 %** |
| préfixe `fix` | 29 % | **44 %** |
| préfixe `feat` | 26 % | **15 %** |

Aucun gate n'avait rougi pendant cette dérive, et aucune lane n'avait menti : un grain `tooling`/`guard` qui attrape un vrai défaut « change quelque chose », donc **MED** est défendable, donc le plancher paraît tenu. L'échappatoire était dans la **spécification**, pas dans la discipline des lanes — d'où la clause de genre plutôt qu'un re-steer.

## 12. Durcissement du plancher (#15793, 2026-09-12) et organe de sécheresse (#13086)

### 12.1 La mesure motrice du durcissement

Le plancher passe de « DEEP **ou MED** » à **DEEP**. Mesure déposée datée dans [`proactive-coordination-detail.md`](proactive-coordination-detail.md), section Plancher durci : **15 % de DEEP sur 7 j**, le **META passant devant le CONTENU sur 48 h**, avec un contraste fort par lane — les lanes saines prouvent que le plancher DEEP est tenable, donc que les autres n'ont pas d'alibi de capacité.

### 12.2 Le contre-poids anti-inflation

Exiger un DEEP crée une incitation à **sur-coter le tier**. Ce qui la couvre est **déjà en place et n'a pas été inventé pour le durcissement** : le signal bot `TIER-INFLATION`, et le merge-gate qui **re-qualifie lui-même un tag mal dérivé** (règle §3, ligne « Tag mal dérivé »). Le litmus DEEP reste objectif — *`main` contient-il désormais un résultat ou une capacité qui n'existait pas, dont la production a demandé du raisonnement de domaine ?* Le durcissement se paie en **lecture de tags par ai-01**, jamais en confiance.

### 12.3 Pourquoi la sécheresse a eu besoin d'un organe (#13086)

G-VAR-1 est resté **prose auto-déclarée** pendant que G-VAR-2 avait son organe, et c'est ce déséquilibre qui l'a rendu inapplicable : `variation_light_cap.py` n'émet que des signaux de comptabilité LIGHT, si bien qu'une lane alternant `guard` → `tooling` → `docs` → `test` ne déclenche **jamais** `GENRE-RUN` tout en produisant zéro contenu indéfiniment.

Le picker ([`scripts/pick_idle_grain.py`](../../scripts/pick_idle_grain.py)) compte désormais les **merges consécutifs sans genre CONTENU** de la lane et, au seuil (3 par défaut, calibré pour ne pas pouvoir se déclencher sur la lane la plus saine de la flotte), **restreint le tirage aux genres CONTENU** au lieu de se contenter de les pondérer. Ce n'est pas un refus : la lane reçoit un grain, et ce grain tient le plancher — mandat user #13086, « tu prends un deep grain ». L'échappatoire `--ignore-drought` existe pour la lane dont la capability exclut le contenu (GPU-only, vision-only) et **se justifie par écrit**, jamais en silence. Une capability **se mesure sur les lanes sœurs du même modèle**, elle ne se déclare pas : tant qu'une lane sœur livre du contenu, « ma capability exclut le contenu » est réfuté, et la sécheresse invoquée est un frein, pas un mur.

## 13. Grain REPAIR — raisonnement complet et arbitrage #11815

L'héritage du genre se déduit de la question même de G-VAR-1 : « qu'est-ce qui atteint `main` quand ce travail aboutit ? » — la réponse regarde ce qui **arrive sur `main`**, pas ce que le REPAIR a fait. Quand une PR de notebook passe au vert et merge, ce qui arrive sur `main` est un notebook. Le REPAIR est de la fabrication qui sortait de l'entrepôt, pas de l'outillage.

**Cas négatif explicite** : un REPAIR d'une PR **META** reste **META**. Une lane qui ne réparerait que ses propres PRs de tooling/docs ne tiendrait toujours pas G-VAR-1 — l'échappatoire se ferme d'elle-même, sans clause spéciale.

**Forme du tag** : le REPAIR déclare directement le genre hérité, sans annotation spéciale. Le fait que ce soit un REPAIR se lit dans le titre (préfixe `fix(`) et le diff (`<fichiers de la PR originale> + ajustements`). Une annotation `MED/notebook-python (repair de #11722)` ajoute du bruit sans information : le tag existe pour répondre « quel genre de substance ce grain met-il sur `main` », et la réponse est la même dans les deux cas.

**Tier du REPAIR** : litmus habituel. Un REPAIR qui demande une **ré-exécution complète + diagnostic de ratchet** est `MED` ; un REPAIR d'**une ligne de body** reste `LIGHT` et consomme le budget G-VAR-2 — pas d'exception. Depuis le durcissement #15793 (§12), un REPAIR `MED` ne tient plus le plancher G-VAR-1 : le tableau du rule dit « grain de contenu **au-delà** du plancher ».

**Sources de l'arbitrage** : ticket [#11815](https://github.com/jsboige/CoursIA/issues/11815) (escalade formelle po-2023 après 3 cycles G-VAR-1 non-tenu sur REPAIR de notebooks ; DM `msg-20260819T163135-h66acw`, arbitrage `msg-20260819T171752-4jd3od`). La clause en codifie la lecture **au cas** en forme **durable** ; ce changement normatif substantiel a été soumis au sign-off user conformément à CLAUDE.md §A.

## 14. Consolider est du DEEP, la priorité se règle au tapis (mandat user 2026-10-25)

### 14.1 Verbatim

Question du user, 2026-10-25 12:03Z : « Comment tu expliques que la série d'hommage à Serre accueille aujourd'hui presqu'une dizaine de nouveaux Notebooks, pendant que nos issues de consolidations ne sont visitées que péniblement une fois par semaine [...] alors que tout le monde est d'accord qu'il faut arrêter le fioritures et travailler à nettoyer/consolider/renforcer le dépôt ? »

Réponse du user au diagnostic, 12:07Z : « Ce qu'on ne veut pas, ce sont des agents qui se satisfont de corriger une faute d'orthographe par ci par là pour faire de la PR facile. On veut du deep de façon régulière. Mais d'une part, corriger 100 fautes d'orthographes ou consolider des Notebooks pour réorganiser norte dépot c'est tout à fait acceptable, et d'aure part, faire du deep, ça n'est pas rajouter 10 carnets à une sous-série hommage un peu obscure [...]. C'est le genre d'issues [...] qui ne derait pas être visitée plus d'une fois par tapis roulant, c'est à dire plus d'une fois par semaine au grand max. »

Puis, 12:10Z : « on a plein d'issues de consolidation en souffrance, retrouve les et mets les en avant. C'est celles-là qui méritent d'être visitées plusieurs fois par semaine ».

Correction du user sur le diagnostic « le plancher exclut MED et META », 12:19Z : « C'est pas forcément MED ou META qu'on veut renforcer, ce sont de vraies issues, il faut juste revoir les priorités pour éviter l'inflation gallopante et lutter contre l'entropie. »

Puis, 12:20Z : « Enfin je ne te dis pas d'éliminer le meta hein, attention au balancier ».

Ces citations sont le verbatim complet, recopié tel que frappé, coquilles comprises : ne pas les corriger. Le body de la PR #22501 n'en donne qu'un extrait.

### 14.2 La mesure

- EPIC [#16334](https://github.com/jsboige/CoursIA/issues/16334) (Serre100) : la décomposition initiale (9 grains) était épuisée le 2026-09-17. Le 2026-10-25 à 12:20Z, 17 carnets étaient sur main et **11 PRs ouvertes** portaient les carnets 18 à 28, ouvertes entre le 15/10 et le 25/10, dont 9 depuis le 24/10, par quatre lanes. Une seule lane a livré les carnets 22, 24, 26 et 27 en six heures, chacun enchaîné sur le précédent dans le même EPIC. Deux PRs portent le même numéro 18.
- Pile Dynamics ([#22177](https://github.com/jsboige/CoursIA/pull/22177) → [#22193](https://github.com/jsboige/CoursIA/pull/22193) → [#20442](https://github.com/jsboige/CoursIA/pull/20442)), consolidation demandée par le user le 2026-10-23 (le dossier `GameTheory/Dynamics/` n'y porte qu'un carnet) : #22177, taguée `MED/refactor`, a été approuvée à quatre têtes successives et re-conflictée à chaque fois par des ajouts GameTheory mergés avant elle.

### 14.3 Le mécanisme

Trois pièces, aucune fautive seule :

1. **Le tableau des tiers** nommait le nouveau carnet parmi les exemples DEEP, pas la consolidation. Une consolidation se taguait donc `MED/notebook-python` (fusion re-exécutée) ou `refactor` (déplacement), et le plancher (§12) ne la comptait pas ; un nouveau carnet, si. Le défaut n'est pas l'exigence de DEEP : c'est qu'une consolidation est un vrai travail de fond que le tableau ne reconnaissait pas comme tel.
2. **L'urne `umbrella`** permettait de « créer un sous-grain » dans un EPIC sans borne : une lane qui venait de livrer un carnet pouvait en ouvrir un autre dans le même EPIC aussitôt, sans repasser par le tapis.
3. **Le tapis** ne connaissait aucune priorité : une issue de consolidation attendait son tour comme les autres, une fois par passe.

Ensemble : chaque lane, tenue de livrer un DEEP de contenu à chaque cycle, trouvait dans un EPIC d'extension une source inépuisable de grains-plancher, pendant que les consolidations, qui ne tenaient pas le plancher, restaient au fond de sa file. Une grosse PR de consolidation, plus lente à livrer, était en plus re-conflictée par les petites accrétions mergées avant elle.

### 14.4 Ce qui change

- La consolidation de série entre dans la ligne DEEP du tableau des tiers, et déclare le genre des carnets qu'elle réorganise. Le plancher, lui, est inchangé : DEEP de CONTENU, ni MED ni META.
- Le litmus LIGHT est inchangé : c'est lui qui écarte la « PR facile » que le user refuse.
- L'urne `umbrella` ne crée plus qu'un sous-grain par visite du tapis ; un EPIC hors consolidation se visite au plus une fois par semaine ; les issues de consolidation reviennent en tête plusieurs fois par semaine. L'organe est [#22500](https://github.com/jsboige/CoursIA/issues/22500) (`pick_idle_grain.py`) ; en attendant, le coordinateur place les consolidations en tête de chaque file.

Sign-off : mandat user direct du 2026-10-25 (CLAUDE.md §A, « un mandat user direct vaut sign-off »).

## 15. Exemption de G-VAR-3 pour la lane désignée (#26988, décision user Q194 a du 16/11/2026)

### 15.1 Verbatim et mandat

Le user a tranché Q194 le 16/11/2026 : « Q194 OK pour a) ». L'option (a) est : la lane que le coordinateur désigne pour les organes de CI et de merge est **exempte de G-VAR-3**, et l'exemption est écrite dans la règle **et portée par l'organe**. Le mandat direct vaut signature pour la PR de règle (CLAUDE.md §A, gouvernance).

### 15.2 Le motif, mesuré

G-VAR-3 banit deux grains LIGHT de même genre d'affilée. La règle vise la **monotonie d'un worker de contenu** : un spécialiste qui ne produit que des `guard` n'a rien d'autre à montrer au dépôt. Or la lane `myia-ai-01:CoursIA-2` a été chargée des **organes de CI et de merge** : ses grains sont presque tous des gardes. Le 16/11, ses PRs **#26715** et **#26899** — deux réparations de l'organe de merge — étaient rouges pour cette seule raison. La dérogation à la main (`[G-VAR-3 OVERRIDE]`, coordonnée par le coordinateur) promettait un « prochain genre » que la lane ne tiendra pas : ses prochains grains sont, structurellement, des gardes.

### 15.3 Le mécanisme

- **Source unique de G-VAR-3 (#26988)**. Pour changer la lane désignée, modifiez uniquement la constante `EXEMPT_LANES` de [`scripts/ci/variation_adjacency_decision.py`](../../scripts/ci/variation_adjacency_decision.py). La garde réexporte cette liste sous son nom historique. Le test `test_26988_la_liste_est_declaree_en_un_seul_endroit` vérifie qu’aucune seconde liste n’apparaît dans un module ou un workflow.
- **Périmètre étroit** : **seul G-VAR-3 est levé**. G-VAR-1 (plancher DEEP de contenu) et G-VAR-2 (budget LIGHT quotidien) restent appliqués, dans leurs propres organes — un test vérifie que `scripts/variation_light_cap.py` ignore la liste. L'exemption ne rend pas un grain de garde « bon » : elle rend lawful l'enchaînement de deux gardes.
- **Contrôles** : contrôle **positif** sur la séquence réelle de #26715 (Grain tags verbatim relevés sur GitHub le 16/11, `mergedAt` compris) et contrôle **négatif** sur la même séquence jouée par une lane non inscrite. Le verdict nomme l'exemption (`lane_exempt: true`) au lieu de rendre un vert muet.

### 15.4 Ce que l'exemption ne fait pas

Elle ne dispense pas de livrer, ni de nommer le genre suivant, ni de tenir le plancher : une lane dont tous les grains sont des gardes peut être un jour mergeable, mais son cycle reste **sans plancher DEEP de CONTENU** au sens de G-VAR-1. L'exemption porte sur l'adjacence, pas sur la production.

## Voir aussi

- [`.claude/rules/variation-protocol.md`](../../.claude/rules/variation-protocol.md) — la règle (tag, 3 gates, merge-gate, provisionnement)
- [`.claude/rules/proactive-coordination.md`](../../.claude/rules/proactive-coordination.md) — R1, R5, R6/R7
- [`.claude/rules/coordinator-discipline.md`](../../.claude/rules/coordinator-discipline.md) — R4 (jamais sanctionner l'idle), R5 (steer qui ATTEINT/VRAI/DÉCIDE)
- [`docs/reference/proactive-coordination-detail.md`](proactive-coordination-detail.md) — backlog, sources, anti-patterns

## § Levier B — rationales déportés de `.claude/rules/variation-protocol.md`

La règle `variation-protocol.md` est **auto-chargée** à chaque session ; ce
fichier ne l'est pas. Le déplacement ci-dessous est donc un gain de contexte
systémique. Aucun bloc déplacé n'est réécrit : le texte des blocs est celui
qui a quitté la règle.

| Ligne de la règle (base `7a558e4d7ce8`) | Bloc | Statut |
|---|---|---|
| L29 | litmus LIGHT : le cœur anti-gaming | déplacé |
| L42 | un genre META n'est pas inférieur | déplacé |
| L64 | le pool global porte toujours du DEEP de contenu | déplacé |
| L66 | provenance de la priorité « consolidation en tête du tapis » | déplacé |
| L82 | le protocole ne mord que si `ai-01` cesse de merger passivement | déplacé |
| L93 | le tag déclaré n'est pas auto-exécutoire | **conservé dans la règle** |
| L101 | pourquoi pas un quota par lane à tous les cycles | déplacé |
| L110 | le manquement que le protocole corrige | **conservé dans la règle** |

Deux lignes ne sont pas déplacées : **L93** et **L110**. Elles portent des
phrases **normatives**, pas des justifications — l'obligation de lire le tag à
chaque passe, et le second manquement que le protocole corrige. Un allègement
fidèle déplace la justification ; il ne déplace pas la phrase qui nomme le
défaut. C'est la règle elle-même qui tranche, et la justification qui part ici.

### L29 — litmus LIGHT : le cœur anti-gaming

Le litmus LIGHT est le **cœur anti-gaming** : guards, resyncs, ledger-entries, accents le passent tous.

### L42 — un genre META n'est pas inférieur

Un genre META n'est pas inférieur — un guard qui rougit au bon moment vaut mieux qu'un notebook de plus — mais une flotte qui ne produit que du META construit un atelier sans rien y fabriquer.

### L64 — le pool global porte toujours du DEEP de contenu

Le pool global porte toujours du DEEP de contenu : la monoculture vient du choix du plus facile *disponible*, pas d'une absence de substance.

### L66 — provenance de la priorité « consolidation en tête du tapis »

Les issues de consolidation reviennent en tête du tapis plusieurs fois par semaine, un EPIC qui étend une série au plus une fois — règle 5 de [proactive-coordination.md](../../.claude/rules/proactive-coordination.md), issue #22500, organe en PR #22504.

### L82 — le protocole ne mord que si `ai-01` cesse de merger passivement

Le protocole ne mord que si `ai-01` cesse de merger passivement.

### L93 — le tag déclaré n'est pas auto-exécutoire

**Conservé dans la règle** (phrase normative) : la justification est en
[§1](#1-pourquoi-un-tag-déclaré-plutôt-quune-simple-exhortation) — le tag rend
le grain auditable en un coup d'œil, ce qui est la précondition du merge-gate,
mais il ne le certifie pas : merger sans lire le tag laisse le protocole
s'auto-certifier.

### L101 — pourquoi pas un quota par lane à tous les cycles

Un quota par lane à tous les cycles rendrait le steering structurellement toujours premier sur le tirage, ce que la règle 5 de [proactive-coordination.md](../../.claude/rules/proactive-coordination.md) interdit.

### L110 — le manquement que le protocole corrige

**Conservé dans la règle** (phrase normative) : la justification est en
[§9](#9-obligation-de-provisionnement--la-moitié-coordinateur-du-problème) —
sous-provisionner puis merger la monoculture qui en résulte est **le**
manquement que ce protocole corrige, et ralentir la production pour accommoder
la digestion en est un autre.

### Tranche 4 (2026-11-23, myia-po-2028:CoursIA) — rationales déportés, base `7a558e4d7ce8` + état du 23/11

Table de traçabilité — chaque fragment déplacé, sa ligne d'origine dans la règle avant la tranche, et sa nouvelle maison :

| Origine (règle, avant) | Contenu déporté | Destination |
|---|---|---|
| L15 | Exemple complet de tag : `Grain: DEEP/lean — lane myia-po-2026:CoursIA — prev: LIGHT/guard #8954` | §Levier B, L15 ci-dessous |
| L23-27 (colonne « Exemples ») | Exemples par tier : DEEP (sorry Lean retiré + `lake build SUCCESS` · backtest/training avec verdict multi-seed · nouveau notebook exécuté (≥3 exos, outputs réels) · consolidation de série (fusion, déplacement ou renumérotation de carnets : ré-exécution complète, aucune perte de contenu) · moteur SOTA branché (verdict SOTA-OK) · module de recherche à résultat falsifiable) ; MED (enrichissement + ré-exec · audit borné dont le finding change une décision · exercice ajouté + exécuté · refactor avec tests verts · audit README fichier-entier corrigeant un drift structurel) ; LIGHT (guard-tranche · path-fix · doc-resync · ledger append · accent/leak/FP · propagation de marqueur) | §Levier B, L23 ci-dessous |
| L44 | Développement `slides` : 12 slides de cours neuves = CONTENU, pas `docs` | §Levier B, L44 ci-dessous |
| L52-58 | Exemples REPAIR : #12141 (notebook-python), #12252 (lean), #11997 (guard) | §Levier B, L52 ci-dessous |
| L68 | Motif du durcissement #15793 : le litmus DEEP reste objectif ; le durcissement se paie en **lecture de tags par ai-01**, jamais en confiance | §12 (déjà, §12.2) |
| L112 | Forme longue de la phrase-manquement du §4 | L110 ci-dessus (déjà) |
| L19 | Mécanisme du guard : matche par **mot-clé** (`Grain:`, `lane`), casse insensible, décoration markdown neutralisée — la substance seule est vérifiée (TIER par le litmus, GENRE dans l'énumération, `lane` présente) | §3 (déjà) + §Levier B, L19 ci-dessous |
| L72 | Exemples de calcul G-VAR-2 : une lane à 1-5 grains garde le plafond d'une LIGHT ; à 6 elle en a deux, à 19 elle en a six | §4 (déjà) + §Levier B, L72 ci-dessous |
| L76 | Exemple d'exemption de contenu : un spécialiste Lean qui enchaîne deux preuves DEEP distinctes n'est **pas** la monoculture visée | §Levier B, L76 ci-dessous |
| L78 | « Tell décisif » : le litmus LIGHT — générable en scannant l'instance d'à-côté → bloqué **même sous une étiquette DEEP** | §Levier B, L78 ci-dessous |

#### L15 — exemple de tag

`Grain: DEEP/lean — lane myia-po-2026:CoursIA — prev: LIGHT/guard #8954` — un tag de PR dont le plat principal est une preuve Lean, porté par la lane po-2026, dont le grain précédent était une LIGHT de guard livrée par la PR #8954.

#### L23 — exemples par tier (ancienne colonne de la table §1 de la règle)

- **DEEP** : sorry Lean retiré + `lake build SUCCESS` · backtest/training avec verdict multi-seed · nouveau notebook exécuté (≥3 exos, outputs réels) · consolidation de série (fusion, déplacement ou renumérotation de carnets : ré-exécution complète, aucune perte de contenu) · moteur SOTA branché (verdict SOTA-OK) · module de recherche à résultat falsifiable.
- **MED** : enrichissement + ré-exec · audit borné dont le finding **change une décision** · exercice ajouté + exécuté · refactor avec tests verts · audit README fichier-entier corrigeant un drift structurel.
- **LIGHT** : guard-tranche · path-fix · doc-resync · ledger append · accent/leak/FP · propagation de marqueur.

#### L44 — `slides` : le cas complet

`slides` reste CONTENU quand le grain écrit ou enrichit le contenu du deck — 12 slides de cours neuves = CONTENU, pas `docs`. Un grain slides qui fait autre chose garde son genre de type de travail : `guard` pour un gate CI de build Slidev, `refactor` pour un script, `tooling` pour un convertisseur.

#### L52 — exemples REPAIR

PR réparée `notebook-python` (ex #12141) → `MED/notebook-python` ; PR réparée `lean` (ex #12252) → `MED/notebook-lean` ; PR réparée `guard` (ex #11997) → `MED/guard`. Le raisonnement complet et l'arbitrage #11815 vivent en [§13](#13-grain-repair--raisonnement-complet-et-arbitrage-11815).

#### L19 — mécanisme du guard (2e passe)

Le guard ([`variation-tag-guard.yml`](../../.github/workflows/variation-tag-guard.yml)) matche par **mot-clé** (`Grain:`, `lane`), casse insensible, décoration markdown neutralisée : la **substance** seule est vérifiée (TIER par le litmus, GENRE dans l'énumération, `lane` présente). La forme canonique vs la substance est détaillée en [§3](#3-forme-canonique-vs-substance--le-guard-est-agnostique-à-la-ponctuation).

#### L72 — exemples de calcul G-VAR-2 (2e passe)

`max(1, grains_mergés_du_jour // 3)` : une lane à 1-5 grains garde le plafond d'une LIGHT ; à 6 elle en a deux, à 19 elle en a six. Le ratio et sa justification : [§4](#4-g-var-2--pourquoi-un-ratio-et-non-plus-un-plafond-absolu).

#### L76 — contenu hors G-VAR-3, l'exemple (2e passe)

Les genres de CONTENU ne relèvent pas de G-VAR-3 : un spécialiste Lean qui enchaîne deux preuves DEEP distinctes n'est **pas** la monoculture visée — le litmus LIGHT (générable en série ?) ne passe pas sur une preuve.

#### L78 — « Tell décisif » de l'exception #14357 (2e passe)

Le litmus LIGHT reste le révélateur : un grain **générable en scannant l'instance d'à-côté** est bloqué au merge-gate **même sous une étiquette DEEP**. Le cœur anti-gaming : [L29](#l29--litmus-light--le-cœur-anti-gaming).

## Déporté de `.claude/rules/variation-protocol.md` — amincissement #29600 (2026-11-30)

Passages sortis de la règle toujours chargée (campagne d'amincissement #29600) : récits, notes datées, tables d'état mesuré et mécanismes. La règle garde la prescription et pointe vers l'ancre correspondante ci-dessous. Aucun mot n'est réécrit.

### slim-29600-meta-atelier

*Un genre META n'est pas inférieur — ancienne ligne 44 de la règle, verbatim.*

Un genre META n'est pas inférieur, mais une flotte qui ne produit que du META construit un atelier sans rien y fabriquer ([détail §11](../../docs/reference/variation-protocol-detail.md)).

### slim-29600-deep-15793

*#15793 : le plancher est DEEP, pas « DEEP ou MED » — ancienne ligne 70 de la règle, verbatim.*

  **#15793** : le plancher est **DEEP**, pas « DEEP ou MED » — motif et contre-poids anti-inflation (`TIER-INFLATION`) : [détail §12](../../docs/reference/variation-protocol-detail.md).

<!-- ============================================================ -->
<!-- slim-29600-sk-5e : corps depose verbatim du skill `variation-protocol` -->
<!-- ============================================================ -->

### slim-29600-sk-5e — `variation-protocol` : corps d'origine (verbatim)

Tranche 5e de #29600 (15/12/2026, lane `myia-ai-01:CoursIA-2`). Le skill est charge a
chaque cycle de son role ; la tranche 5e en depose le detail ici et ne garde en tete
que la **couche decision**. Les blocs ci-dessous sont la copie **verbatim** des
passages du `.claude/skills/variation-protocol/SKILL.md` de base (`HEAD`) qui ne sont plus dans le skill allege :
aucune ligne n'y est reecrite, aucune prescription n'y est modifiee.

Preuve de non-perte : `python .claude/skills/proactive-coordination/check_slim_preservation.py`
(exit 1 si une ligne du skill de base n'existe plus, ni dans le skill allege ni ici).

````markdown

# Protocole de variation — anti-monoculture, tag déclaré + merge-gate coordinateur

S'applique à **tous les workers** (`po-*`) **et au coordinateur `ai-01`**. Source : mandat user 2026-07-21. Les concepts (tiers DEEP/MED/LIGHT, rotation des genres, never-idle) vivent dans [proactive-coordination.md](../../rules/proactive-coordination.md) R6/R7 ; ce fichier ajoute la mécanique qui les fait mordre : **tag auditable**, **merge-gate**, **obligation de provisionnement** (pourquoi la prose seule n'a pas tenu : [détail §1](../../../docs/reference/variation-protocol-detail.md)).
**Détail** (justifications mesurées, incidents fondateurs, verbatims ; provenance : fragments déportés des lignes de la base `7a558e4d7ce8`) : [docs/reference/variation-protocol-detail.md](../../../docs/reference/variation-protocol-detail.md).

## 1. Le tag de grain (HARD)

Exemple : [détail §Levier B, L15](../../../docs/reference/variation-protocol-detail.md).
`prev:` documente le grain précédent de la lane (adjacence G-VAR-3) et le lie à une PR relisable ; les deux sont obligatoires. **Le genre déclaré dans `prev:` n'est PAS la clé d'adjacence** : l'organe [`scripts/ci/variation_adjacency_guard.py`](../../../scripts/ci/variation_adjacency_guard.py) lit la **séquence mergée** de la lane — ne pas dériver l'adjacence à la main depuis les `prev:` déclarés (mécanisme + incident : [détail §2.1](../../../docs/reference/variation-protocol-detail.md)).
Le guard ([`variation-tag-guard.yml`](../../../.github/workflows/variation-tag-guard.yml)) vérifie la **substance** seule (TIER, GENRE, `lane`), pas la ponctuation ([détail §3](../../../docs/reference/variation-protocol-detail.md)) — pas de churn cosmétique sur un tag valide en substance.

### TIER — test objectif, pas auto-évaluation

Exemples par tier : [détail §Levier B, L23](../../../docs/reference/variation-protocol-detail.md).
Le litmus LIGHT est le **cœur anti-gaming** ([détail §7](../../../docs/reference/variation-protocol-detail.md)).

### GENRE — énumération CLOSE

**`slides`** : CONTENU si le grain écrit ou enrichit le deck ; sinon le genre du type de travail (gate CI de build → `guard`, script → `refactor`, convertisseur → `tooling`) — [détail §Levier B, L44](../../../docs/reference/variation-protocol-detail.md).
Un genre hors liste est un **alias** que le merge-gate normalise : pas une violation, le worker n'est ni repris ni HOLD. **Le GENRE est le TYPE DE TRAVAIL, jamais la famille où vivent les fichiers** : le composé `<famille>-<genre>` **se réduit toujours à sa tête** ; les synonymes se normalisent (table complète : [détail §Alias](../../../docs/reference/variation-protocol-detail.md)).
**`guard` vs `tooling` — le discriminant est « est-ce que ça peut rougir ».** Un check susceptible de passer au rouge est `guard` ; un script/helper/convertisseur sans statut d'échec propre est `tooling`.
**Entrer dans la liste LIGHT de G-VAR-3 se mesure, jamais s'intuitionne** : un genre y entre dès **≥ 2 grains LIGHT mergés**.

### Grain REPAIR — hérite du genre de la PR qu'il répare

**Prescriptions** : genre hérité déclaré **directement**, sans annotation (le REPAIR se lit au titre `fix(`) ; tier au litmus habituel (ré-exécution complète + diagnostic de ratchet = `MED` ; ligne de body = `LIGHT`, budget G-VAR-2) ; un REPAIR de PR **META** reste **META**, jamais le plancher. Exemples et arbitrage : [détail §13](../../../docs/reference/variation-protocol-detail.md), [§Levier B, L52](../../../docs/reference/variation-protocol-detail.md).

## 2. Les trois gates durs

- **G-VAR-1 — Plat principal DEEP, dans un genre de CONTENU.** La PR-plancher du cycle (R1 de proactive-coordination) **DOIT** être DEEP **et** porter un genre de la classe CONTENU. **Une LIGHT ne satisfait JAMAIS le plancher ; un genre META non plus, quel que soit son tier ; un MED non plus.** Le MED et le META restent **bienvenus au-delà** du plancher (sous budget G-VAR-2 pour leurs composantes LIGHT) : ce qui est exigé, c'est qu'**au moins un** grain DEEP de contenu porte le cycle ([détail §12.3](../../../docs/reference/variation-protocol-detail.md)).
  **Consolider est du DEEP, et la priorité se règle au tapis (mandat user 2026-10-25).** Une consolidation de série déclare le genre des carnets qu'elle réorganise, comme un REPAIR hérite du genre de la PR réparée. Un carnet neuf reste DEEP, mais son tier ne le rend pas prioritaire : les issues de consolidation reviennent en tête du tapis, un EPIC qui étend une série au plus une fois ([détail §14](../../../docs/reference/variation-protocol-detail.md)).
  **La sécheresse se mesure — [`scripts/pick_idle_grain.py`](../../../scripts/pick_idle_grain.py) — elle ne s'auto-évalue pas (#13086).** Au seuil de merges consécutifs sans genre CONTENU, le picker **restreint le tirage aux genres CONTENU** (le grain reçu tient le plancher). L'échappatoire `--ignore-drought` **se justifie par écrit** ; une capability **se mesure sur les lanes sœurs du même modèle**, elle ne se déclare pas (mécanisme : [détail §12.3](../../../docs/reference/variation-protocol-detail.md)).
- **G-VAR-2 — Budget LIGHT proportionnel : `max(1, grains_mergés_du_jour // 3)`**, par lane et par jour, **toutes catégories LIGHT confondues** ; au-delà du budget, la LIGHT attend demain ou cède la place à du DEEP/MED. Le budget se **calcule** — [`scripts/variation_light_cap.py`](../../../scripts/variation_light_cap.py) — il ne se déclare pas ([détail §4](../../../docs/reference/variation-protocol-detail.md)).
  Note d'arbitrage (#11154) : les PRs `DEFECT-ALIVE` (dette #11044) **consomment le budget LIGHT**, avec exception écrite + mesure de la dette résiduelle à chaque merge au cap.
- **G-VAR-3 — Pas deux fois le même GENRE LIGHT consécutif.** Sur les genres LIGHT (`guard` · `ledger` · `docs` · `readme` · `test`) : bloqué dès 2 grains consécutifs de même genre, **sauf** exception mécanique. Les genres de CONTENU ne relèvent pas de G-VAR-3 ([détail §7](../../../docs/reference/variation-protocol-detail.md)).
  **Exception MED/DEEP mesurable (#14357)** : deux grains consécutifs d'un même genre LIGHT sont autorisés **ssi** (i) le **second** est MED ou DEEP et (ii) les deux PRs ne partagent **aucun fichier**. Le critère est **mécanique, jamais jugé à la main, fail-CLOSED** (rendu par `variation_light_cap.py`, consommé par `variation_adjacency_guard.py`) — un run de ≥3 s'exempte seulement si **chaque paire adjacente** satisfait (i) et (ii). Le « Tell décisif » (litmus LIGHT bloquant **même sous une étiquette DEEP**) : [détail §Levier B, L78](../../../docs/reference/variation-protocol-detail.md).
  **Exemption de lane (#26988, décision Q194 a du 16/11/2026)**. La lane de CI désignée par `EXEMPT_LANES` de [`scripts/ci/variation_adjacency_decision.py`](../../scripts/ci/variation_adjacency_decision.py) est **exempte de G-VAR-3**. **G-VAR-1 et G-VAR-2 restent appliqués**.

## 3. Merge-gate coordinateur (ai-01) — les dents (HARD)

À chaque passe, pour chaque PR, **lire le tag** et croiser avec les grains récents de la lane ([détail §1](../../../docs/reference/variation-protocol-detail.md)) :
**Le tag déclaré n'est pas auto-exécutoire** : il rend le grain auditable, il ne le définit pas. Merger sans lire le tag laisse le protocole s'auto-certifier.
Le HOLD est **attaché à la candidate**, jamais à la cadence de sa lane. Il ne sanctionne jamais l'idle ([coordinator-discipline.md](../../rules/coordinator-discipline.md) R0/R4) et ne bloque jamais un nouveau grain **DEEP de contenu** : toujours accompagné d'un grain nommé du pool, en **double canal** (DM inbox + `[DISPATCH→inbox]` dashboard). HOLD sans remplacement, ou HOLD pour réduire les dispatchs, = échec coordinateur.

## 4. Provisionnement d'exception — ce qui lie ai-01 (HARD)

Le provisionnement est une **exception nommée** : le coordinateur provisionne **quand il a une raison nommée** (sécheresse mesurée, dette de batch-close, veine à équilibrer), pas par quota de lane ni à chaque cycle (cause racine et corollaires mesurés : [détail §9](../../../docs/reference/variation-protocol-detail.md)). Quand il provisionne, `ai-01` :
0. **Le tirage est la voie par défaut** : une lane sans steering **tire** et n'attend rien. Un steering nommé s'ajoute au tirage quand il est déjà là (mécanisme never-empty, règle 7) — et doit être le plus équilibré possible : un steering qui répète le genre du cycle précédent fait pire que le tirage.
2. **Agrège les GENRES des merges récents avant de provisionner**, pas seulement leurs tiers — le tirage ne voit pas l'historique de genres de la flotte ([détail §9](../../../docs/reference/variation-protocol-detail.md)).
Sous-provisionner puis merger la monoculture = **le** manquement corrigé ; ralentir la production pour la digestion = l'autre ([détail §9](../../../docs/reference/variation-protocol-detail.md)).

## 5. Auto-détection

Et la question que le tier seul ne posait pas, en fin de cycle : **« qu'est-ce que ce cycle a ajouté au dépôt qu'un lecteur ou un étudiant puisse utiliser ? »** Si la seule réponse honnête est « un détecteur de plus, un guard de plus, une doc de plus », le plancher n'est pas tenu — quel que soit le nombre de PR mergées. Côté worker : piocher un grain de contenu. Côté coordinateur : c'est un défaut de provisionnement (§4), pas une faute de lane.
````
