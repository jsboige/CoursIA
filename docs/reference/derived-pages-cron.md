# Pages à propriétaire — régénération sur `main` (`derived-pages-cron`)

> REFERENCE — vivante — dernière révision 2026-12-29

## De quoi parle ce document

Les **pages à propriétaire** sont des fichiers *dérivés* que la CI compare à
leur générateur. Un carnet ou une preuve Lean entre dans l'arbre, le
générateur change, la page ne change pas : la page est alors périmée, et la
jambe de fraîcheur rougit.

Il y a quatre familles (la troisième et la quatrième sans jambe de cron) :

| Famille | Artefacts | Générateur | Garde (détecteur) |
| --- | --- | --- | --- |
| Census Pyodide | `docs/reference/pyodide-eligibilite.md`, `docs/reference/pyodide-refus.tsv` | `scripts/notebook_tools/pyodide_eligibility.py` | `scripts/ci/check_pyodide_census_fresh.py` |
| Pages Lean dérivées | `docs/reference/lean-theorem-duplicates.md`, `docs/reference/lean-material-map.md`, `MyIA.AI.Notebooks/SymbolicAI/Lean/README.md`, `docs/reference/lean-notebook-lake-map.md`, `MyIA.AI.Notebooks/GameTheory/README.md` | `scripts/lean/lean_theorem_duplicates.py`, `scripts/lean/lean_material_map.py`, `scripts/lean/lean_series_maturity.py`, `scripts/lean/notebook_lake_map.py`, `scripts/lean/lean_gametheory_lakes.py` | `scripts/lean/check_lean_derived_pages.py` |
| CSV de synchro SymbolicAI/Lean | `translations/symbolicai-lean/symbolicai-lean.csv` | `scripts/translation/extract_cells_to_csv.py` | `scripts/translation/check_translation_sync.py --check` (détecteur advisory par PR, `#30822` tranche 1 ; pas encore de jambe dans ce cron, ni d'attribution `--base`) |
| Index des outils `notebook_tools` | `docs/reference/notebook-tools-index.md` | `scripts/notebook_tools/notebook_tools_index.py` | pas de jambe de PR pour l'instant : la vérification `--check` est faite par le cron lui-même, avant son push (ajoutée le 29/12, `#35660`) |

Les gardes ci-dessus ne **détectent** que : elles lisent la tête de la PR et
ne voient jamais la fusion. Elles peuvent donc dire *« cette PR a rendu la page
périmée »* — c'est le travail de
[`scripts/ci/freshness_attribution.py`](../../scripts/ci/freshness_attribution.py)
— mais elles ne peuvent pas **garantir** que `main` est à jour.

C'est le role du cron.

## Qui est le propriétaire, et ce que la garde fait de la dérive

Le **census Pyodide** a un propriétaire unique : le bot de régénération de ce
document. Les PR de feature ne le régénèrent plus — c'est le modèle du
catalogue (`catalog-drift.yml` détecte, `catalog-cron.yml` écrit).

| | Census Pyodide | Pages Lean dérivées |
| --- | --- | --- |
| Qui régénère | le bot (`derived-pages-cron.yml`), sur `main` | le bot, sur `main` |
| Ce que fait la garde de PR | **nomme** la dérive (`:notice`), ne bloque pas | **nomme** la dérive (`:notice` / `:warning`), ne bloque pas (#30822) ; la **casse d'un générateur** est bloquante (#30869) |
| Post-condition du cron | l'organe en mode fail-closed, avant le push | idem |

La bascule du census a une conséquence à écrire noir sur blanc : le contrôle
négatif de #28841 (*« une PR qui ajoute un carnet sans régénérer le census
reste rouge »*) est **retiré**. Il ne peut pas être gardé — il interdirait aux
PR de feature exactement ce que le modèle leur demande de ne pas faire. Ce qui
reste bloquant : la post-condition du cron, fail-closed, sur l'arbre régénéré
avant le push, et la détection de la PR qui écrit les deux fichiers du census
(qui reçoit alors l'instruction de les retirer de sa branche).

Le coût de la bascule : entre deux runs du cron, `main` porte un census
périmé. Le catalogue assume le même décalage.

## Pourquoi les pages Lean ont suivi (#30822)

Les pages Lean dérivées étaient restées le dernier îlot bloquant du modèle,
et cette différence avait un prix mesuré : **des conflits de fusion**.

La garde exigeait de chaque PR qui touche l'arbre Lean qu'elle régénère la
page **sur sa branche** (« geste : `python scripts/lean/lean_material_map.py
--write` »). Deux PR qui ajoutent chacune une preuve régénéraient donc
chacune de leur côté, et la seconde à fusionner héritait d'un **conflit
textuel** sur un fichier qu'aucune des deux n'avait à écrire — c'est-à-dire
sur un fichier qu'aucune des deux n'avait le droit de toucher.

Mesures (scan `git merge-tree --write-tree origin/main <tête de PR>`,
joué le 06/12 sur les neuf PR ouvertes qui portent la page) :

| Ce qui est mesuré | Valeur |
| --- | --- |
| PR ouvertes qui portent une version régénérée de `docs/reference/lean-material-map.md` | 9 |
| … et qui sont en conflit avec `main` **sur cette page** | 4 — la tour Sudoku #29197 (t4, t5a, t5b, t5c) |
| Conflits de chacune de ces quatre PR | 3 : 2 sur les `.lean` de la tour (empilement de la tour, autre cause), 1 sur la page dérivée |
| Conflits de la PR t4 après retrait de la page dérivée de sa branche (contrefactuel) | 2 — **la page ne figure plus** |

Le contrefactuel est le point important : en remettant la page à l'état de la
base (`git restore --source=origin/main -- docs/reference/lean-material-map.md`),
le conflit sur la page disparaît, et **seul** lui disparaît. C'est la preuve
que la page régénérée par la branche est la cause, et non une coïncidence de
base.

La bascule des pages Lean est donc la même que celle du census, avec **une
différence de forme qui compte** : le contrôle « la page doit suivre l'arbre »
n'est pas retiré, il est **reporté**. Pour une PR qui ne touche que des
entrées (un `.lean`, un carnet), ce contrôle est porté par la **post-condition
du cron** : le bot régénère sur `main`, vérifie l'arbre régénéré avec le même
organe en mode fail-closed, et ne pousse que si la mesure passe. Pour une PR
qui touche un **générateur**, le contrôle est **maintenu sur la branche** — et
il y est **bloquant sur la casse** (#30869, voir la section suivante), parce
que c'est le seul cas où mesurer sur une branche apprend quelque chose.

Deux différences avec le census, qui sont des différences de **nature**, pas
de doctrine :

- les **pages MIXTES** : un générateur n'y réécrit qu'une partie d'un README
  que les humains éditent aussi. Dans
  `MyIA.AI.Notebooks/SymbolicAI/Lean/README.md`, c'est la table « Statut de
  maturité » (un carnet neuf y ajoute en plus sa ligne de navigation). Dans
  `MyIA.AI.Notebooks/GameTheory/README.md`, c'est la colonne « Carnets » de la
  table des lakes (les trois autres colonnes sont rédigées à la main).
  L'instruction n'y est donc pas « retirez la page » mais « remettez *la partie
  générée* à l'état de la base » ;
- le **coût de la mesure** — `lean_material_map.py --check` dépasse les
  397 s (621,8 s mesurés le 30/11 sur une autre lane) parce qu'il lit
  l'historique. Le détecteur de PR n'interroge donc les générateurs que
  lorsqu'une PR touche l'un d'eux : c'est le contrôle du générateur, et
  lui seul a un sens de mesurer sur une branche. Une PR qui n'ajoute qu'une
  preuve ne paie plus la mesure.

## Casse contre dérive (#30869)

Un `--check` non nul ne dit pas, à lui seul, si la page a dérivé ou si le
générateur s'est cassé : les deux rendent `rc=1`. Un détecteur qui les
confond classe `divergente` un traceback — la PR mergerait verte avec un
outil cassé, et le cron échouerait après coup sur `main`, sans que la PR
responsable soit identifiable.

Le discriminant est la **sonde `--json`** du générateur : un JSON lisible
veut dire que la mesure est faite, qu'il y ait dérive ou non ; un traceback
ou une sortie illisible veut dire casse. Elle est portée par
`scripts/lean/lean_generator_probe.py`, une bibliothèque sans `main` que le
garde importe. D'où **deux jobs** dans
`lean-derived-pages-gate.yml` :

| Job | Nom | Ce qu'il fait | Verdict |
| --- | --- | --- | --- |
| `derived-pages` | porte `advisory` | nomme la dérive (annotations) | toujours vert |
| `generateurs` | ne porte **pas** `advisory` | sonde `--json` sur les générateurs touchés | rouge **sur la casse seule** |

Le second est bloquant par son **nom** : `pr_gate.py` classe par nom
(`ADVISORY_MARKER`, règle 6). Son témoin est falsifiable dans les deux sens
(`scripts/lean/tests/test_lean_derived_pages_casse.py`) : une mutation qui
fait lever le générateur le rougit, une dérive simple le laisse vert.

Le contrôle du générateur qui reste hors PR : le cron vérifie l'arbre
régénéré avec le **même** organe, en mode fail-closed, avant de pousser. Un
générateur cassé se voit donc aussi sur `main`, avant que l'arbre ne soit
livré — mais il se voit désormais **d'abord** dans la PR qui l'a cassé.

## Le modele de livraison

Le cron est un job planifie (`.github/workflows/derived-pages-cron.yml`,
`23 4 * * *` UTC) qui :

1. **mesure** la derive avant de regenerer (la preuve quotee par la PR de
   livraison) ;
2. **regenere** les sept artefacts ;
3. **verifie** avec les deux organes de detection — la post-condition est que
   les deux rendent exit 0 sur l'arbre regenere. Un arbre regenere que les
   organes refusent fait echouer le job bruyamment, au lieu d'etre installe ;
4. **commite et pousse** sur une branche de longue duree
   `chore/derived-pages-refresh-pending`, puis **ouvre ou met a jour** une PR
   vers `main` ;
5. **referme** la PR de livraison quand `main` est deja canonique : une PR de
   livraison ouverte sans rien a fusionner est du bruit. La run suivante qui
   detecte une derive la rouvre.

### Pourquoi une PR et pas un push sur `main`

Le `PR gate` est un status check **requis** pour tout push sur `main`, et un
declencheur `schedule:` ne le declenche jamais (il n'ecoute que
`pull_request`). Un push direct de `github-actions[bot]` est donc refuse en
GH006 / *« Required status check 'PR gate' is expected »* — premiere mesure :
run `31293765051` du cron du catalogue, 2026-08-09T04:03Z (issue #10136).

La branche de livraison est re-enracinee sur `origin/main` a chaque run : son
HEAD est un **frere** — jamais un descendant — de ce qu'elle portait deja, donc
le push est un `--force-with-lease`. Ce n'est pas un raccourci : un push
ordinaire reussit une fois, puis echoue en non-fast-forward a chaque run
suivant. Le lease est ce qui garde la force honnete (le ref distant est
materialise avant le push).

### Les runs en attente d'approbation

Un push same-repo par `github-actions[bot]` cree les runs `pull_request` de la
PR de livraison et les laisse en `action_required`. Un run **parque** ne
s'execute jamais : le check requis qu'il porte est **ABSENT** a la tete (pas
rouge — absent), et la PR reste `BLOCKED` avec tous les checks visibles au
vert. D'ou l'etape finale, qui appelle
`scripts/ci/release_parked_runs.py --tag DerivedPages` (implementation partagee
avec `qc-research-monitor.yml`).

## Regenerer a la main

```bash
# census Pyodide (hors reseau : le lock et le cache des sondes sont commites)
python scripts/notebook_tools/pyodide_eligibility.py --format md \
  --out docs/reference/pyodide-eligibilite.md \
  --refus-out docs/reference/pyodide-refus.tsv \
  --pyodide-lock docs/reference/pyodide-lock.json \
  --wheel-cache docs/reference/pyodide-wheel-cache.json

# pages Lean derivees
python scripts/lean/lean_theorem_duplicates.py --write
python scripts/lean/lean_material_map.py --write
python scripts/lean/lean_series_maturity.py --write
python scripts/lean/notebook_lake_map.py --write
python scripts/lean/lean_gametheory_lakes.py --write

# index des outils de scripts/notebook_tools (#35660)
python scripts/notebook_tools/notebook_tools_index.py --write
```

Le geste a executer **quand la jambe de fraicheur rougit** depend de la
famille :

- **pages Lean dérivées** : la garde `lean-derived-pages-gate.yml` ne bloque
  plus (#30822). **Ne régénérez pas sur la branche de la PR** : si la branche
  porte une page régénérée, remettez-la à l'état de la base
  (`git restore --source=origin/main -- docs/reference/lean-material-map.md`)
  — et pour un README mixte, remettez seulement la partie générée à l'état de
  la base (table « Statut de maturité » côté SymbolicAI/Lean, colonne
  « Carnets » de la table des lakes côté GameTheory), le reste de vos
  modifications reste le bienvenu. C'est le cron qui régénère sur `main` ;
- **census Pyodide** : la garde ne bloque plus et le census n'appartient pas a
  la PR. **Ne regenerez pas** : c'est le cron qui le regenere sur `main` (et
  la branche de la PR ne doit pas porter les deux fichiers du census — la
  garde les nomme et demande de les retirer).

## Les pieges

### Un clone tronque rend le verdict Lean auto-confirmant

`lean_material_map.py` calcule sa colonne « Naissance » avec
`git log -1 --diff-filter=A` par chemin. Sur un clone **shallow**, le garde
`check_lean_derived_pages.py` rend `NON_MESURABLE` : la date de la frontiere
d'historique se deguise en date de naissance, et le verdict local s'auto-confirme.

Le checkout du cron est donc en `fetch-depth: 0`, **sans** clone partiel :
`--diff-filter=A` a besoin des blobs historiques, et un clone partiel
transformerait chaque requete de naissance par fichier en fetch paresseux dans
un budget deja serre (`lean_material_map.py --check` : 397 s, mesure du
2026-11-16 sur ai-01 ; **621,8 s** mesuree firsthand sur cette lane le
2026-11-30, historique complet).

`lean_material_map.py` est le seul des cinq generateurs a lire l'historique
(`READS_HISTORY` dans `check_lean_derived_pages.py`) ; les quatre autres lisent
l'arbre seul et seraient insensibles a la troncature.

### La duree du job

Le cron interroge les generateurs Lean deux fois (regenerer, puis verifier) :
la partie Lean seule represente ~13 min, au-dela du checkout. Le plafond du
job est de 120 min — meme valeur que celle du cron du catalogue apres que le
run `46262343793` eut ete tue a exactement 50 min **au milieu du checkout**
(la limite porte sur le runner, pas sur la regeneration).

### Deux générateurs `--write` touchent un README

`lean_series_maturity.py` écrit la table de maturité des séries dans
`MyIA.AI.Notebooks/SymbolicAI/Lean/README.md` ; `lean_gametheory_lakes.py`
écrit la table des lakes dans `MyIA.AI.Notebooks/GameTheory/README.md`. Les
humains éditent aussi ces deux fichiers. C'est la même exposition que porte déjà
le cron du catalogue avec les marqueurs `CATALOG-STATUS` des README : le
conflit se résout dans la PR de livraison, pas dans le workflow.

La table des lakes ne supprime jamais une ligne : un lake disparu est marqué
« périmée » dans la colonne « Carnets » et un lake nouveau reçoit une ligne
`*(à rédiger)*`. Les deux marques sont à traiter à la main. Dans « Carnets »,
un renvoi déjà inscrit pour un carnet qui ne cite le lake qu'en prose est
conservé ; un renvoi dont le carnet n'existe plus ou ne cite plus le lake est
retiré, et la sortie de l'organe le nomme.

## Les invariants gardes

`scripts/tests/test_derived_pages_cron_workflow.py` lit le workflow
**structurellement** (YAML) et garde les invariants qui rendent l'automate
verifiable :

| Invariant | Pourquoi il compte |
| --- | --- |
| `fetch-depth: 0`, pas de clone partiel | sans lui, le verdict Lean s'auto-confirme |
| aucun declencheur `push:` | le cron ne rejoue ni sur `main` ni sur lui-meme |
| le push ne vise que la branche de livraison | le `PR gate` requis interdit `main` |
| mesure -> regeneration -> verification, dans cet ordre | la post-condition empeche d'installer une derive de notre propre fabrication |
| tous les artefacts et tous les generateurs | le cron regenere bien les pages qu'il annonce |
| chaque paire `(generateur, page)` de l'organe est regeneree et engagee | une page que la post-condition verifie sans que le cron la reecrive ferait echouer le job des qu'elle derive sur `main` (#24913) |
| fermeture de la PR de livraison quand `main` est canonique | la file reste propre |
| les trois permissions (`contents`, `pull-requests`, `actions`) | le bot ecrit, ouvre la PR, libere les runs |

Le temoin est **falsifiable** : lowered `fetch-depth` a 1 fait echouer
`test_historique_complet_sans_clone_partiel`, et le remet au vert une fois
restaure.

Le **detecteur** a son propre temoin :
`scripts/tests/test_pyodide_census_freshness_workflow.py` lit
`pyodide-census-freshness.yml` structurellement et garde les trois
invariants du contrat « advisory » : le marqueur `advisory` dans le **nom du
job** (c'est ce nom que `pr_gate.py` lit, regle 6), l'appel de l'organe en
mode `--advisory`, et le fait que le detecteur n'ecrit rien sur la branche.

Le detecteur **Lean** a le sien depuis #30822 :
`scripts/tests/test_lean_derived_pages_gate_workflow.py` lit
`lean-derived-pages-gate.yml` structurellement et interroge le **vrai**
`pr_gate.is_advisory` sur le nom du job (l'ancien nom, bloquant, doit rester
classé bloquant : c'est ce qui prouve que le témoin mesure le nom). Il garde
en plus que la **commande d'appel** porte `--advisory` (le sondage de capacité
et le texte de l'annotation contiennent aussi ce drapeau : chercher le
drapeau « dans le bloc » rendait le témoin aveugle), que le drapeau est sondé
avant emploi, que le workflow n'écrit rien, qu'aucun `geste : … --write` ne
subsiste, et que `fetch-depth: 0` reste. Chacun de ces invariants a été
vérifié **falsifiable** sur une copie mutée du workflow (neuf mutations,
neuf rouges, fichier intact vert). Le mode `--advisory` de l'organe a ses
propres tests dans `scripts/lean/tests/test_check_lean_derived_pages.py`.

## Voir aussi

- #28841 — les deux voies : le ratchet base/tete (organe
  `scripts/ci/freshness_attribution.py`) et cette regeneration sur `main`.
- #30822 — les conflits de fusion sur les fichiers d'agrégat dérivés ; la
  bascule des pages Lean dérivées est sa voie 2 appliquée à la famille Lean.
- `docs/reference/pyodide-eligibilite.md` — le census lui-meme.
- `docs/reference/lean-material-map.md` — la carte du materiel Lean.
- `docs/reference/lean-notebook-lake-map.md` — la table carnet vers lake
  (#24913), quatrieme page derivee de l'arbre Lean.
