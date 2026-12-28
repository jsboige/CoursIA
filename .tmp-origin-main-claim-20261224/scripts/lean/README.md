# Scripts Lean

Outils pour le cycle de vie des projets Lean 4 du dépôt.

| Script | Rôle |
|--------|------|
| `setup_lean4_all.py` | Installation initiale des toolchains Lean via `elan` pour tous les projets |
| `setup_native_lean4_import.py` | Kernel `lean4-wsl` natif (jupyter-WSL bridge, sans `wsl()` subprocess) |
| `setup_shared_mathlib.ps1` | Mutualisation des checkouts Mathlib via junctions NTFS (Windows, voir ci-dessous) |
| `setup_shared_mathlib.sh` | Jumeau Linux/macOS du `.ps1` (mode Scan portable ; Apply/Rollback = `RECOVERABLE-USER-HAND`, voir ci-dessous) |
| `setup_shared_mathlib_scan.py` | Helper Python du `.sh` (discovery TSV cross-OS, évite les pièges `os.path.join` MSYS) |
| `lean_kernel_check.py` | Diagnostic kernel Lean (toolchain, oleans, env Python) |
| `smoke_test_epita_is.py` | Smoke tests du parcours EPITA-IS (notebooks + preuves) |
| `check_public_anchor.py` | Detecte les `sorry` qu'aucune declaration publique n'atteint — l'angle mort residuel du gate `proof-integrity` (voir ci-dessous) |
| `count_code_sorry.py` | Compte les `sorry` **hors commentaires** (la vraie dette) et liste les theoremes vacuous (`: True`) — ce que `grep -c sorry` surestime de ~11x (voir ci-dessous) |
| `lean_exec.py` | Organe canonique d'execution Lean : cap de population machine-wide, confinement de l'arbre (Job Object `kill-on-close` / scope POSIX), backend epingle par lake, postcondition zero-orphelin, procedure operateur (`doctor` / `dry-run` / `stop` / `recover`) (voir ci-dessous, #15666) |
| `rle_to_lean_grid.py` | Convertit un motif RLE Golly en litteral `Grid` (`List (Int × Int)`) — tranche 1 de #19989 (temoins non-vacuous de `Pillars.lean`) |
| `lean_prebuilt.py` | Etat pre-build d'un lake : empreinte deterministe (sources + toolchain + manifeste, hors `.lake/`), stamp apres build reussi, verdicts `PREBUILT`/`STALE`/`UNSTAMPED`/`ABSENT`, resolution d'un checkout equivalent deja buildé — voie 2 tranche 1 de #21410 |
| `audit_nf185_axioms.py` | Audit de l'artefact NF185 epingle : telecharge a la revision amont, verifie l'empreinte publiee, parse les deux inventaires d'axiomes et les confronte a la liste blanche nommee — jalon 2 de #27537 (voir ci-dessous) |

Tests unitaires dans `tests/`.

---

## `lean_exec.py` — organe d'execution confine (T1-T3 de #15666)

Incident du 2026-09-12 : ~30 `lean.exe` a ~95 % CPU ont etouffe une machine
worker (DriveFS, puis Claudish, puis reboot). Le lease par arbre
`agent_tests/prover/tree_lock.py` ne voit structurellement pas les autres
worktrees ; il **reste** (exclusivite d'un acteur prover par arbre) et devient le
second etage sous l'admission machine-wide.

T1 livre exactement trois choses :

1. **Cap machine-wide** de la population `lean`/`lake` — etat partage hors de tout
   worktree (`%LOCALAPPDATA%\CoursIA\lean_exec\` / `$XDG_STATE_HOME/coursia/lean_exec/`),
   admission sous verrou fichier (la fenetre count->spawn est fermee), fail-closed
   si la population n'est pas mesurable.
2. **Confinement de l'arbre** : Job Object Windows cree avec `kill-on-close`,
   plafond memoire, cap CPU et priorite reduite ; la racine est lancee
   `CREATE_SUSPENDED`, assignee au job, puis reprise — aucun enfant ne peut
   naitre hors du job. Le handle vit pendant tout le run : un crash du
   superviseur tue l'arbre par le noyau. Cote POSIX/WSL : `setsid` + kill du
   groupe (scope systemd quand disponible).
3. **Postcondition zero-orphelin** verifiee apres chaque run, apres une fenetre
   de grace : des survivants donnent un **echec visible** (exit `126` + liste des
   pids), jamais un « propre » silencieux.

Le parallelisme est toujours borne : `LEAN_NUM_THREADS` est pose pour les enfants
et `-Kjobs=N` est insere dans un `lake build` nu (jamais le defaut qui prend la
machine).

```bash
python scripts/lean/lean_exec.py status            # population, cap, runs vivants
python scripts/lean/lean_exec.py run --timeout 600 -- lake env lean Fichier.lean
python scripts/lean/lean_exec.py run --json --budget 2 -- lake build
```

Codes de sortie stables : `0` succes, `1` echec de la commande enfant (code reel
dans le JSON), `124` timeout, `125` admission refusee (cap atteint / telemetrie
indisponible), `126` cleanup incomplet (orphelins), `127` erreur interne,
`130` interruption. Chaque run publie ses metriques en JSON
(`<state>/last_run.json` : pid, backend, duree, population avant, orphelins).

Configuration : `LEAN_EXEC_CAP` (defaut `min(8, max(2, nproc/2))`),
`LEAN_EXEC_BUDGET` (defaut 2), `LEAN_EXEC_JOBS` (defaut `nproc/4`),
`LEAN_EXEC_MEM_FRAC` (0.80), `LEAN_EXEC_CPU_PCT` (90), `LEAN_EXEC_STATE_DIR`
(isolation tests), `LEAN_EXEC_WSL=off` (kill-switch : desactive les sondes WSL
ET sort une machine deja epinglee WSL — le run refuse avec l'epingle nommee
dans la raison ; la sonde du fast-path est memoisee, le chemin reste rapide),
`LEAN_EXEC_FORCE_BACKENDS` (surcharge de test : liste virgule-separee, chaine
vide = aucun backend disponible).

### Backend epingle par lake — premier-ecrivain proprietaire (T3 de #15666)

Un projet lake peut etre construit par le toolchain **natif** (Windows) ou par
celui de **WSL**. Les deux ne partagent ni binaire ni cache : viser un cache WSL
chaud avec `lake.exe` Windows ne rend pas un resultat different, il rend **1 a 2
heures de recompilation Mathlib** (`agent_tests/lean_server.py:86-89`).

L'organe ferme ce piege en **epinglant** chaque racine de lake a UN backend, dans
`backends.json` du state dir machine-wide, des le premier run
(**premier-ecrivain proprietaire** : l'epingle posee fait autorite pour tous les
appelants suivants). Changer d'epinglage exige un acte explicite
(`--repin`) **et** un cache reellement purge : l'organe ne purge JAMAIS un
`.lake/build` lui-meme, il refuse en nommant la purge a faire.

Le defaut d'un lake **sans** epingle est **mesure**, pas suppose — sur po-2026
(2026-09-14), toolchain identique des deux cotes (Lake 5.0.0 / Lean 4.33.1),
projet minimal sans Mathlib :

| Backend | Froid (spin toolchain + build) | Chaud (no-op rebuild) |
|---------|-------------------------------|-----------------------|
| natif (Windows) | 36,9 s | 1,11 s |
| WSL | **8,4 s** | **0,52 s** |

Les caches chauds historiques de la flotte sont construits sous WSL, d'ou
`DEFAULT_BACKEND_ORDER = ("wsl", "native")`.

```bash
python scripts/lean/lean_exec.py backends --json   # registre + sondes + defaut
python scripts/lean/lean_exec.py run --backend native -- lake build
# Changer d'epinglage : purgez d'abord, l'organe verifie que .lake/build est absent.
python scripts/lean/lean_exec.py run --backend native --repin -- lake build
```

Une demande de backend different de l'epingle **sans** `--repin` est un refus
actionnable (exit `125`) qui nomme l'epingle, la demande et la procedure. Le
preflight des sondes (WSL : `wsl.exe -- bash -lc 'command -v lake'`, timeout
10 s, memoise) tourne **hors** du verrou d'admission, qui timeout lui-meme a
10 s ; un lake deja epingle conforme ne sonde rien.

### Procedure operateur — diagnostic, arret d'urgence, recuperation apres crash

Quatre sous-commandes **en lecture seule par defaut** completent `status` : elles
repondent aux questions que pose un operateur quand un run Lean part longtemps,
quand la machine s'etouffe, ou quand le superviseur a crash.

| Commande | Question a laquelle elle repond | Agit ? |
|---|---|---|
| `doctor` | L'organe est-il sain ? | non — lecture seule, ne balaie rien |
| `dry-run` | Que ferait un run ici : quel backend, quel budget, serait-il admis ? | non — n'ecrit aucun epinglage |
| `stop` | Quels runs de CET hote sont en vie, et que tuerait-il ? | `--yes` seulement |
| `recover` | Que reste-t-il apres un crash du superviseur ? | `--yes` seulement |

**`doctor`** — etat de sante en une passe : configuration, repertoire d'etat,
population, cap, telemetrie, registre de backends, runs vivants, file, leases
d'arbre, sondes. Contrairement a `status`, il **ne balaie pas** : il rapporte
l'etat tel qu'il est, sans supprimer les records perimes. Le verdict est
**nomme** : `OK` ou `DEGRADE`. Les `problems` sont des degradations reelles
(repertoire d'etat non inscriptible, telemetrie illisible, registre illisible,
aucun backend, admission a zero, cap atteint) ; un etat simplement incomplet —
aucun lake encore epingle — part dans les `notes`, ce n'est pas une degradation :
un diagnostic qui crie au loup sur une installation neuve ne sert a rien.

**`dry-run`** — previsualisation d'un run : backend qui serait choisi,
ressources mesurees, budget qui serait accorde, verdict d'admission. **N'ecrit
aucune decision** : pas d'epinglage de registre, pas de lease d'arbre, pas
d'entree de file, pas de verrou d'admission. La chaine de refusal est
reproduite **dans l'ordre** du run reel, donc le premier refus rencontre est
celui que le run produirait ; un ordre different rendrait un verdict plausible
et faux. C'est la question a poser **avant** un run qui peut se faire refuser,
ou couter 1 a 2 h de recompilation Mathlib (bascule de backend).

**`stop`** — arret d'urgence des runs **possedes par l'organe sur CET hote**.
Par defaut il **inspecte** et ne tue rien ; `--yes` agit. Un run d'un **host
etranger** n'est jamais tue : les pids ne sont pas comparables entre
namespaces.

**`recover`** — ce qui survit a un crash du superviseur. Le confinement fait
deja mourir l'arbre avec le superviseur (Job Object `kill-on-close` sous
Windows, `setsid` + kill du groupe sous POSIX) : ce qui reste apres un crash,
c'est **l'etat** — run records, leases d'arbre et entrees de file dont le pid
est mort. `recover` rend cet etat residuel visible, puis le balaie sur `--yes`
**en reutilisant les balayages existants** : la recuperation n'invente pas une
seconde semantique de peremption.

**Le piege du code de sortie.** `doctor`, `dry-run` et `recover` rendent
**toujours `0`** : ce sont des commandes de diagnostic, leur **verdict est dans
la sortie** (`verdict: OK` / `verdict: DEGRADE` / `verdict: ADMIS`), pas dans
le code de retour. Un script ou une CI qui teste seulement `rc == 0` passe
donc sur un organe `DEGRADE` — il faut lire la sortie. `stop` fait exception :
`125` si l'arret est refuse, `1` si un run n'a pas pu etre arrete.

```bash
python scripts/lean/lean_exec.py doctor                       # etat de sante
python scripts/lean/lean_exec.py dry-run --cwd <racine-lake>   # ce que ferait un run
python scripts/lean/lean_exec.py stop                          # inspection
python scripts/lean/lean_exec.py stop --yes                    # arret d'urgence
python scripts/lean/lean_exec.py recover                       # etat residuel
python scripts/lean/lean_exec.py recover --yes                 # balayage
```

Sorties reelles mesurees sur `myia-po-2028` le 2026-10-20 (20 coeurs
logiques, 36 Go RAM disponibles, 673 Go libres, aucun run en cours) :

```text
$ python scripts/lean/lean_exec.py dry-run --cwd MyIA.AI.Notebooks/SymbolicAI/Lean/JeuDeLaVie/conway_lean
start dir: MyIA.AI.Notebooks\SymbolicAI\Lean\conway_lean
lake root: C:\dev\CoursIA-2\MyIA.AI.Notebooks\SymbolicAI\Lean\conway_lean
backend: demande=auto epingle=None disponibles=['native']
backend choisi: native
  default-policy -> native (dry-run : NON epingle)
  (un run reel ecrirait l'epinglage ; dry-run ne l'ecrit pas)
population: native=0 (tasklist) cap=8 budget=2 headroom=8
parallelisme: demande=5 accorde=5 (binding=None)
verdict: ADMIS (parallelisme accorde=5)

$ python scripts/lean/lean_exec.py stop
stop [INSPECTION (ajouter --yes pour agir)] host=myia-po-2028/nt
a arreter sous --yes : 0

$ python scripts/lean/lean_exec.py recover
recover [INSPECTION (ajouter --yes pour agir)] host=myia-po-2028/nt
  runs: 0 vivant(s), 0 recuperable(s), 0 etranger(s) (jamais touches), 0 illisible(s)
  tree_leases: 0 vivant(s), 0 recuperable(s), 0 etranger(s) (jamais touches), 0 illisible(s)
  queue: 0 vivant(s), 0 recuperable(s), 0 etranger(s) (jamais touches), 0 illisible(s)
```

**Caveat mesure sur la sonde WSL.** La sonde de toolchain passe par
`wsl.exe -- bash -lc 'command -v lake'`, donc par la **distro par defaut** de
`wsl.exe`. Si la toolchain Lean vit dans une autre distro, la sonde la declare
absente et le backend WSL devient invisible — mesure le 2026-10-20 sur
`myia-po-2028`, ou la distro par defaut est `docker-desktop` (sans `bash`) et la
toolchain est dans `Ubuntu` : la sonde rend `probe wsl: ABSENT`, et la commande
exacte de la sonde echoue sur `/bin/sh: bash: not found` (rc 127), la ou
`wsl.exe -d Ubuntu -- bash -lc 'command -v lake'` reussit. Le meme ecart vaut
pour `backend_command`, qui executerait le build dans la mauvaise distro. Ce
point est ouvert sur #15666 ; en attendant, `LEAN_EXEC_WSL=off` (kill-switch)
ou le backend natif sont les contournements.

**Hors T1/T3** (autres tranches de l'EPIC) : garde CI + migration des 35 appels
directs (T4), validation de charge bornee (T5a, livree).

---

## `check_public_anchor.py` — les `sorry` hors de portee du gate (issue #8782)

### Problème

Le gate `proof-integrity` (`lean-axiom.yml`) mesure les axiomes via `#print axioms`
sur les declarations **publiques** d'un module. `_enumerate_module_declarations`
(`agent_tests/lean_server.py`) saute les declarations `private`, a raison : Lean 4
les mangle en `_private.<Module>.<hash>.<name>`, donc `#print axioms` repondrait
`unknown constant` et ferait tomber le verdict du module entier (#8722). La
justification ecrite dans ce code est que rien n'est perdu, *car un lemme prive
n'atteint le kernel qu'a travers les theoremes publics qui l'utilisent, et ceux-la
sont enumeres*.

C'est vrai **quand un theoreme public consomme effectivement la chaine**. Quand ce
n'est pas le cas — chaine privee sur toute sa longueur, ou lemme prive que personne
ne cite — le `sorryAx` n'apparait dans la cloture d'**aucune** declaration enumeree.
Le module est alors correctement cible, correctement enumere, et rapporte propre
alors qu'il porte un `sorry`. Le garde `enumerated=0` ne couvre pas ce cas : il ne
se declenche que si le module **entier** enumere vide, pas pour une declaration
privee orpheline dans un module par ailleurs sain.

Cet outil verifie mecaniquement cette hypothese, module par module.

### Pourquoi une analyse statique suffit — et est complete

En Lean 4, `private` est de portee **module** : une declaration privee n'est pas
referencable depuis un autre module. La cloture arriere d'une declaration privee est
donc entierement contenue dans son propre fichier, ce qui rend l'analyse mono-fichier
*complete* pour cette question, pas approximative. Aucun kernel, aucun Mathlib
construit : l'outil tourne sur n'importe quelle machine.

### Biais assume : jamais de fausse alarme, silences possibles

Le graphe de references est bati sur les noms — un token identique a un nom de
declaration compte comme une reference. C'est une **sur**-approximation des aretes
(une variable locale homonyme en cree une qui n'existe pas), et l'effet va toujours
dans le meme sens : plus d'aretes = plus de chances de trouver un ancrage =
**moins** de verdicts `unanchored`. L'outil peut donc taire un angle mort reel, il
ne peut pas en inventer un. C'est le bon biais pour un advisory.

Les commentaires sont retires avant l'analyse (via `strip_comments` de
`check_i18n_siblings.py`), sans quoi une mention en prose compterait comme une
citation : c'est exactement ce qui distingue ce detecteur d'un `grep -c`.

### Usage

```bash
python scripts/lean/check_public_anchor.py <fichier.lean> [...]
python scripts/lean/check_public_anchor.py --lake MyIA.AI.Notebooks/SymbolicAI/Lean/JeuDeLaVie/conway_lean
python scripts/lean/check_public_anchor.py --lake <dir> --json
python scripts/lean/check_public_anchor.py --lake <dir> --fail-on-unanchored
```

Advisory (exit 0) par defaut : l'outil rend visible, il ne decide pas.
`--fail-on-unanchored` est opt-in. Une cible vide ou absente est une **erreur**, pas
un rapport propre — un detecteur d'angle mort ne doit jamais se taire parce qu'il
n'a rien regarde (meme raison d'etre que les classifications `EMPTY_*` de #8940).

### Verdicts

| Verdict | Sens |
|---------|------|
| `anchored_public` | le porteur du `sorry` est lui-meme public — le gate le voit |
| `anchored_transitive` | porteur prive, mais une declaration publique le rejoint — vu transitivement |
| `unanchored` | porteur prive qu'aucune declaration publique ne rejoint — **invisible du gate** |
| `anonymous` | `example` : sans nom, jamais enumerable |
| `orphan_sorry` | `sorry` hors de toute declaration |

---

## `count_code_sorry.py` — la vraie dette de preuve vs `grep`, et les theoremes vides (issue #10188)

### Problème : deux angles morts composes

**1. `grep -c sorry` surevalue la dette d'un facteur ~11x a l'echelle du depot.**
Le compteur naif inclut le mot `sorry` dans les docstrings (`/- ... sorry ... -/`),
les commentaires ligne (`-- ... sorry`) et les chaines. Un body de PR qui cite un
avant/apres tire de `grep` cite donc un nombre sans rapport avec la dette reelle,
et un coordinateur qui dispatch du travail « fermer le sorry #N » depuis ce compte
envoie un worker sur une veine tarie (cas conway_lean : `grep` = 152, code reel = 2
distincts).

**2. Les theoremes vacuous passent TOUS nos gates.** Un enonce dont la conclusion
est `True` (`theorem foo : True := by trivial`, ou `∃ μ, True`) est entierement
verifie et entierement vide : `grep` ne le voit pas (pas de `sorry`, ou un `sorry`
sur un but trivial), `lake build` est vert, `#print axioms` est vert, et les scans
`sorryAx` / `Classical.choice` sont verts car `trivial` n'utilise aucun axiome
interdit. Fermer un tel `sorry` en une ligne produit un « sorry 41 -> 40 »
parfaitement authentique au compteur — avec **zero mathematique**. C'est la fausse
progression que G.2 interdit, sauf qu'ici toutes les preuves demandees par le
harnais seraient fournies.

### Solution : un organe d'analyse statique (sans Lean ni Mathlib)

Comme `check_public_anchor.py`, l'analyse est **mono-fichier et complete** pour la
question posee : on stripe les commentaires (blocs `/- -/` **imbriques** + lignes
`--`, en preservant les positions pour les rapports `file:line`), puis on compte
les tokens `sorry` reels et on les attribue a la declaration englobante. Les
siblings i18n `_en` (miroirs byte-identiques, convention #4980) sont rapportes
separement pour ne pas gonfler le compte *distinct*.

La detection vacuous cible la **fin du type** avant `:=`, avec un motif ancre :
`:\s*True$` (type = `True`) ou `,\s*True$` (conclusion d'un existentiel/universel).
Cela ne flaggue **pas** `a = True` (equation, le caractere avant `True` est `=`) ni
`True -> True` (fonction) — ces enonces sont triviaux mais disent quelque chose.

### Usage

```bash
# Depot entier : table par lake + liste advisory des vacuous (exit 0)
python scripts/lean/count_code_sorry.py

# Un seul lake
python scripts/lean/count_code_sorry.py --lake MyIA.AI.Notebooks/SymbolicAI/Lean/JeuDeLaVie/conway_lean

# JSON machine (CI / generation de body PR)
python scripts/lean/count_code_sorry.py --json

# Strict : exit 1 si un theoreme vacuous NON-marker reste (gate post-triage)
python scripts/lean/count_code_sorry.py --strict
```

Advisory (exit 0) par defaut : l'outil rend visible, il ne decide pas. Les
marqueurs assumes (`theorem *_prerequisites` du `MathlibPrerequisites.lean` de
knot_lean) sont taggues `is_marker` et ignores par `--strict` — ils sont la
dette explicite d'un port, pas des faux verts. Hors perimetre (statu quo i18n
#4980) : `.lake/packages/`, `_peters/`, `reference_docs/`, libs vendored.

---

## `audit_nf185_axioms.py` — l'artefact NF185 epingle, verifie (jalon 2 de #27537)

### Pourquoi cet organe existe

Le carnet `Complexity-08e-NF-MachinesCompteARebours-Python.ipynb` consomme un
paquet publie par le depot amont `wlad-svennik/notes`. Ce depot publie, pour le
paquet 185, une archive de verification **accompagnee de ses sommes de
controle** — l'amont a donc fait le travail d'empreinte, et ce travail peut etre
verifie sans copier quoi que ce soit dans cet arbre.

Citer un rapport d'axiomes ne le verifie pas : un rapport peut announces
« 3 axiomes standard » la ou l'inventaire en compte 14, et une ancre
`native_decide` peut s'y glisser sans avoir ete nommee. L'organe fait trois
choses, dans cet ordre :

1. **telecharger a la revision epinglee** (`604f0f54fd564de283a92776e3c874ed9b529f9c`),
   jamais sur `main` de l'amont — l'URL porte le commit, le contenu est donc
   immuable ;
2. **verifier l'empreinte** de l'archive contre la somme publiee par l'amont
   (`nf-bb185/pa/SHA256SUMS`) ;
3. **parser les deux inventaires d'axiomes** — le rapport `#print axioms`
   (format A) et l'inventaire par declaration `nf-bb185/pa/AXIOMS.txt`
   (format B) — puis **confronter** les ancres `native_decide` a une liste
   blanche nommee, une par une, jamais par joker.

La normalisation des noms d'ancres est celle du gate `proof-integrity` :
`normalize_axiom_name` (`agent_tests/lean_server.py`) retire la decoration
finale `✝` que Lean imprime, de sorte que la comparaison ignore ce qui n'est
qu'un habillage.

### Usage

```bash
# Audit complet (telechargement puis verdict) ; exit 0 conforme, 1 non conforme
python scripts/lean/audit_nf185_axioms.py

# Hors-ligne : le cache local suffit
python scripts/lean/audit_nf185_axioms.py --offline

# JSON machine
python scripts/lean/audit_nf185_axioms.py --json
```

### Portee

L'organe couvre le **theoreme** de l'amont, `NFMachine185.halts_iff_nf_refutation`
(14 axiomes : 3 standard + 11 ancres `native_decide` nommees dans
`allow_axioms_nf185.txt`). L'inventaire `pa/AXIOMS.txt` est **rapporte** mais
hors perimetre du gate : ses 65 ancres `_private.FrozenSite...` relevent d'une
decision de liste blanche distincte, encore ouverte (question Q44).

Ce que l'organe **ne** prouve pas : que le rapport amont est fidele. Il
prouve que l'archive est intacte et que l'inventaire qu'elle publie est
interne coherent. La fidelite du rapport — c'est-a-dire que Lean repondrait
aujourd'hui la meme chose — exige le build Lean du paquet, qui n'est pas dans
cette tranche (build RAM-gé, `RECOVERABLE-MACHINE`).

Tests : `scripts/lean/tests/test_audit_nf185_axioms.py` (19 tests, tous
hors-ligne — les fixtures reproduisent les deux formats publies par l'amont,
et le test bout-en-bout construit un cache local).

---

## `setup_shared_mathlib.ps1` — mutualisation Mathlib (issue #4363, outillage #2611)

### Problème

~12-15 projets Lake du dépôt (`MyIA.AI.Notebooks/**/`) embarquent chacun leur
propre checkout Mathlib. Sans mutualisation : **~61 GB dupliqués** sur disque,
un checkout complet (`lake exe cache get` ≈ 8000 oleans, ~40 s) par projet
lors de chaque migration de rev.

### Solution : junctions NTFS

Les projets partageant **exactement** le même `lake-manifest.json` (toutes deps
transitives, pas seulement `mathlib`) + le même `lean-toolchain` peuvent
partager le même checkout Mathlib via une **jonction NTFS** (reparse-point,
ne nécessite pas d'élévation admin) pointant vers un cache central :

```
<racine-du-depot>\.mathlib-cache\<toolchain>-<rev8>\mathlib\
```

**La racine dépend de la machine** — `C:\dev\CoursIA\` sur les workers, `D:\CoursIA\`
sur ai-01. Ne pas traiter un chemin absolu de cette doc comme canonique : une
recherche large sur la mauvaise racine renvoie `0 olean` et se lit à tort comme
« cache purgé » (cause n°1 de l'incident du 2026-07-29, cf caveat de mesure
plus bas). Résoudre la racine avec `git rev-parse --show-toplevel`.

Le script `setup_shared_mathlib.ps1` automatise cette mutualisation et persiste
l'état dans `.mathlib-cache/<toolchain>-<rev8>/share-state.json`.

### Modes

```powershell
# Scan : inventaire des groupes mutualisables (lecture seule)
pwsh scripts/lean/setup_shared_mathlib.ps1 -Mode Scan

# Apply : crée le cache partagé + junctions pour les groupes éligibles.
#   -Build            : lance lake build dans chaque projet (vérifie replay
#                       pur : 0 recompilation attendue).
#   -RemoveBackups    : après build SUCCESS, supprime les checkouts physiques
#                       d'origine (libère l'espace disque). Requiert -Build.
#   -Group <key>      : restreint à un groupe (ex: 'd568c8c0' = rev Mathlib).
pwsh scripts/lean/setup_shared_mathlib.ps1 -Mode Apply -Build -RemoveBackups

# Rollback : retire les junctions et restaure les checkouts physiques depuis
# les backups .bak-2611 (lit share-state.json).
pwsh scripts/lean/setup_shared_mathlib.ps1 -Mode Rollback
```

### État actuel sur ce dépôt (2026-07-03)

Une seule cohorte mutualisée est active à ce jour :

| Groupe (toolchain-rev8) | Mathlib | Membres | Cache (GB) |
|-------------------------|---------|---------|------------|
| `leanprover_lean4_v4.31.0-rc1-d568c8c0` | `d568c8c09630de097a046763c17b9ea99f95f950` | **19 lakes** | ~7 |

Liste exhaustive des 19 lakes junctionnés (extrait de `share-state.json`) :

```
GameTheory/cooperative_games_lean
GameTheory/minimax_lean
GameTheory/repeated_games_lean
GameTheory/social_choice_lean
GameTheory/stable_marriage_lean
ML/learning_theory_lean
Probas/decision_theory_lean
QuantConnect/kelly_lean
Search/search_lean
Sudoku/sudoku_lean
SymbolicAI/Lean/calibration_lean
SymbolicAI/Lean/JeuDeLaVie/conway_lean
SymbolicAI/Lean/Grothendieck/grothendieck_lean
SymbolicAI/Lean/Noeuds/knot_lean
SymbolicAI/Lean/mathlib_examples
SymbolicAI/Lean/sensitivity_lean
SymbolicAI/Planners/planning_lean
SymbolicAI/SmartContracts/erc20_lean
SymbolicAI/Tweety/argumentation_lean
```

**Vérification** : un `cmd /c fsutil reparsepoint query <lake>\.lake\packages\mathlib`
doit afficher un `Nom substitut` pointant vers
`<racine-du-depot>\.mathlib-cache\leanprover_lean4_v4.31.0-rc1-d568c8c0\mathlib`
(`C:\dev\CoursIA\...` sur les workers, `D:\CoursIA\...` sur ai-01).

**Preuve de replay** (cf issue #4363, commentaires du 2026-07-02) :
`lake build` à travers la junction = **0 recompilation** (Build completed
successfully sur 2954-3327 jobs selon le projet). Aucun projet junctionné ne
nécessite `lake update`.

### Groupes orphelins (rev unique, non mutualisables)

| Groupe | Mathlib | Cause |
|--------|---------|-------|
| `leanprover_lean4_v4.27.0-rc1-8cb93191` | `8cb93191` | `social_choice_lean_peters` seul (API-port wall, INTRINSIC) |
| `leanprover_lean4_v4.25.0-1ccd71f8` | `1ccd71f8` | Snapshot prover reference interne uniquement |
| `leanprover_lean4_v4.30.0-rc2-54f98fd6` | `54f98fd6` | Cache d'archives rc2 (plus de projets rc2 sur main post #4364) |

### Caveats opérationnels

- **NE PAS lancer `lake update` dans un projet junctionné** : cela muterait le
  checkout partagé pour TOUS les membres du groupe. Mettre à jour = `Rollback`
  d'abord, `lake update`, puis re-`Apply`.
- **Avant `rm -rf` d'un lake**, retirer la junction via `cmd /c rmdir
  <lake>\.lake\packages\mathlib` (supprime le reparse-point seul, jamais la
  cible du cache partagé). Un `rm` Git-Bash peut traverser la junction et
  supprimer le cache.
- **`.mathlib-cache/`** est gitignored (artefact local, jamais commité).
- **Race condition partagée** (cf `lean-rc1-convergence-method.md`) : ne pas
  paralléliser `lake build` sur 2+ lakes partageant la même junction cache.
  Séquentialiser.
- **Ne jamais compter les oleans à la main pour conclure « cache purgé »** :
  `find <lake>/.lake/packages/mathlib -name '*.olean'` renvoie **0** sur un cache
  sain de 8124 oleans (Git-Bash `find` ne traverse pas les junctions), et
  `os.path.islink()` renvoie **False** dessus — rien ne signale qu'on mesure un
  lien. Noter l'asymétrie avec le caveat `rm` ci-dessus : `rm` traverse la
  junction (et peut détruire le cache), `find` ne la traverse pas (et le déclare
  vide). Utiliser `py scripts/lean/check_mathlib_cache.py`, qui résout chaque
  `realpath`, compte via `os.walk`, affiche si le chemin est une junction et
  dédoublonne les lakes partageant un même cache physique. Un `lake build` sur
  une cible connue reste la preuve décisive (~2 min à chaud vs 30+ min à froid).
  Incident fondateur : 5 cycles de lane Lean perdus sur un cache intact
  (DM `msg-20260729T055956-n3f4ap`) — c'est le second mécanisme de faux-absent,
  distinct de celui documenté dans
  [`docs/lean/coordinator-workflow.md`](../../docs/lean/coordinator-workflow.md)
  (oleans cherchés dans le répertoire source au lieu de `.lake/build/lib/lean/`).

### Jumeau Linux/macOS — `setup_shared_mathlib.sh` (PR #10664+)

L'EPIC #10643 (Support multiplateforme) introduit un jumeau bash pour les
workers Mac/Linux. Différences structurelles vs le `.ps1` :

| Aspect | Windows (NTFS junction) | Linux/macOS |
|--------|-------------------------|-------------|
| Lien vers le cache partagé | NTFS junction (`mklink /J`) | `ln -s` (mode Scan) ou bind mount (`mount --bind`, sudo) |
| Suppression du lien seul | `cmd /c rmdir` | `rm <symlink>` (le cache survit) |
| Suppression longue-path | `robocopy /MIR` depuis un dossier vide | `rm -rf` (FS Unix gère nativement) |
| Mode Scan (lecture seule) | OK | OK, 100% portable |
| Mode Apply | OK, sans élévation | **`RECOVERABLE-USER-HAND`** : bind mount requiert sudo, symlink absolu macOS risque avec outils natifs Xcode |
| Mode Rollback | Lit `share-state.json`, restore depuis `.bak-2611` | TODO partiel — `--rollback-via-restore-from-backup` exigé |

**Verdict SOTA-OK sur le mode Scan** : le scan énumère les lakes, groupe par
(toolchain, transitive deps), affiche l'économie potentielle. Aucune écriture,
aucun sudo. Le seul couplage OS est `os.path.islink()` (POSIX) pour détecter
les symlinks existants.

**Verdict RECOVERABLE-USER-HAND sur les modes Apply/Rollback** : par défaut,
le script sort en code 2 avec un message explicite si `--allow-bind-mount-with-sudo`
(Linux) ou `--allow-abs-symlink` (macOS) manque. Le user prend la décision.

```
./scripts/lean/setup_shared_mathlib.sh --scan
./scripts/lean/setup_shared_mathlib.sh --apply --allow-bind-mount-with-sudo --build
./scripts/lean/setup_shared_mathlib.sh --rollback --rollback-via-restore-from-backup
```

**Helper Python** : `setup_shared_mathlib_scan.py` est invoqué par le `.sh`
pour énumérer les lakes. Il utilise un `pj()` POSIX manuel (concaténation
avec `/`) au lieu de `os.path.join` car Git Bash MSYS détecte `os.sep = '\\'`
mais reçoit des paths POSIX-style en entrée (`REPO_ROOT=/c/...`). Bug mesuré :
`os.path.join('/c/repo', 'a/b')` produit `/c/repo\\a/b` qui n'existe pas.

### Histoire des issues

- **#2611** — outillage initial, alignement des manifests (fermé).
- **#4362 EPIC** — Lean harmonisation : Mathlib unifié, mutualisation, regroupement
  de lakes cohésifs (tracker parent).
- **#4364** — convergence rc2 → v4.31.0-rc1 (10+ tranches livrées, comment
  du 2026-07-02 dans #4363 documente le replay + extension).
- **#4363** — cette mutualisation (19/19 lakes actifs).
- **#4365** — regroupement des lakes cohésifs post-convergence (Phase 4 de
  #4362, OPTIONNEL après convergence complète).
- **#10643 EPIC** — Support multiplateforme Linux/macOS (sub-issue #10644 :
  scripts d'environnement + tooling `scripts/`, livrable #10664+).

Voir aussi : `lean-wdac-olean-wholesale-copy.md`, `lean-knot-build-windows-cache.md`,
`lean-rc1-convergence-method.md` dans `~/.claude/projects/c--dev-CoursIA-2/memory/`.

## `life_components.py` — le schéma symbolique au-dessus du moteur cellulaire (tranche 1+2 de #15635)

Le moteur cellulaire (`life_synthesize.py`, `life_synthesize_sat.py`) cherche un
motif en énumérant des cellules. Il ignore ce que la communauté Life sait déjà
des briques connues. Ce module ajoute la couche **symbolique** : un format
versionné pour décrire des *motifs/composants* et des *réactions*, validé par
**replay** dans le moteur du dépôt plutôt que par confiance dans les
métadonnées déclarées.

```
python scripts/lean/life_components.py --fixture scripts/lean/life_components_fixture.json
python -m pytest scripts/lean/tests/test_life_components.py -q
```

Le validateur sort `0` si période, translation, population, boîte, enveloppe,
catégorie, symétries, phases, produit, stabilisation, clearance et nature
correspondent au replay ; `1` sinon, en nommant le champ fautif. Deux règles de
fond : une symétrie n'est admissible que si elle **préserve le vecteur de
translation** (sinon les quatre orientations d'un glider se confondraient), et
une réaction dont le produit déclaré ne correspond pas à l'évolution jointe de
ses réactifs est refusée.

Document complet (périmètre, ce qui est mesuré vs déclaré, provenance des faits,
limites assumées) : [`docs/lean/life-components-schema.md`](../../docs/lean/life-components-schema.md).

## `life_compose.py` — le générateur de contraintes compositionnelles (tranches 3+4 de #15635)

Au-dessus du catalogue symbolique (tranche 1+2), ce module **compose** : étant
donné un objectif borné (comptages finaux minimaux, événements requis, budgets
de composants/gliders/événements, horizon, surface), il énumère les placements
d'événements du catalogue qui satisfont conjointement les contraintes
spatiales (fenêtres disjointes), temporelles (congruence de phase à
l'arrivée), d'interface (ports compatibles) et de clearance, puis **certifie**
chaque témoin par replay indépendant dans le moteur du dépôt. Les quatre
familles d'élagage (R1 dédup d'états, R2 compatibilité de ports, R3 fenêtres
spatiales, R4 congruence de phase) sont instrumentées par des compteurs et
ablatables — la certification, elle, n'est jamais ablatable.

```
python scripts/lean/life_compose.py --objective two_blocks_catalyse_free
python scripts/lean/life_compose.py --objective two_blocks --full-report --json
python -m pytest scripts/lean/tests/test_life_compose.py -q
```

Trois verdicts distincts : `FOUND` (témoin rejoué exactement par le moteur
indépendant), `IMPOSSIBLE_BOUNDED` (épuisement explicite de l'espace borné),
`TIMEOUT` (plafond de nœuds atteint avant épuisement). Deux leçons mesurées en
tranche 3 sont figées par des tests de non-régression : la non-interaction
universelle est Chebyshev >= 3 (à distance 2, des naissances croisées
apparaissent selon le contenu), et un placement réactif déclaré doit être
atteignable par dérive pure le long du port du réactif mobile.

Détail complet (modèle propositionnel, familles de contraintes, ablations,
démonstrateur, comparaison baseline) : [`docs/lean/life-components-schema.md`](../../docs/lean/life-components-schema.md).
