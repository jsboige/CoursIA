# Kernels & Runtime — Cluster CoursIA

> REFERENCE — vivante — dernière révision 2027-01-02

Document de référence détaillant l'inventaire kernels obligatoire sur toute machine du cluster (cf CLAUDE.md règle H.2).

**Regle user 2026-05-07** : toute machine du cluster (ai-01, po-2023, po-2024, po-2025, po-2026, po-2027, po-2028) doit pouvoir executer n'importe quel notebook du depot. Reparation env > contournement (regle F, cf [env-python-reparation.md](env-python-reparation.md)).

## Setup macOS / Linux (poste contributeur)

Ce document est centré cluster Windows. Pour le setup d'un poste contributeur **macOS / Linux** (équivalents `brew`/`apt` des commandes `winget`/`choco`, `elan` Lean sans WSL, backend MPS sur Apple Silicon), cf [setup-linux-macos.md](setup-linux-macos.md). Les kernels .NET Interactive, Python et Lean 4 sont cross-OS ; les notebooks s'exécutent à l'identique modulo le backend GPU.

## Le carnet demande un noyau que vous n'avez pas (`NoSuchKernel`)

Chaque carnet garde le nom du noyau qui l'a exécuté en dernier. La plupart des carnets Python portent `python3`, présent sur tout poste. Certains portent un nom propre à une machine du projet, comme `coursia-ml-training`, `coursia-argumentanalysis`, `python3-lean` ou `ict-py313`. Ce nom ne décrit pas un logiciel à installer : c'est un Python ordinaire, avec les paquets de la série.

- **Dans JupyterLab ou VS Code** : choisir votre propre noyau Python (`python3`) quand l'interface signale que le noyau manque.
- **En ligne de commande** : sans option, `papermill` et `jupyter nbconvert` s'arrêtent sur `NoSuchKernel: No such kernel named …`. Il faut nommer le noyau à utiliser :

```bash
papermill -k python3 carnet.ipynb sortie.ipynb
jupyter nbconvert --to notebook --execute --ExecutePreprocessor.kernel_name=python3 carnet.ipynb --output sortie.ipynb
```

Le `requirements.txt` de la série doit être installé dans ce Python ; sinon, l'erreur suivante est un `ModuleNotFoundError`.

Trois familles font exception, parce que leur nom désigne un environnement particulier : `pyphi` et `pyphi-iit` (Python 3.9, voir le [README d'IIT](../../MyIA.AI.Notebooks/IIT/README.md)), les noyaux Lean (`lean4-wsl` et ses variantes) et les noyaux qui demandent un GPU (`gsplat310`, `py310-gpu`, `ml313-cuda`, et ceux de GenAI/Audio).

Ces deux commandes ne changent pas le nom inscrit dans le carnet : le fichier de sortie garde celui d'origine. JupyterLab et VS Code, eux, le remplacent à l'enregistrement. Avant de proposer un carnet, vérifier que ce nom n'a pas bougé ; le garde `check_kernel_drift.py` refuse le changement.

## Pins d'acquisition des toolchains (plis 1.1 et 1.2 de #27543)

Les quatre familles de noyaux du dépôt s'acquièrent par **trois points de
download**, épinglés ici une fois pour toutes : le manifeste du pli 1.1
([#27544](https://github.com/jsboige/CoursIA/issues/27544)) et l'image
d'apprentissage du pli 1.2 ([#27545](https://github.com/jsboige/CoursIA/issues/27545))
lisent cette table, au lieu d'y recopier des versions qui divergent. La
quatrième famille, .NET Interactive, a déjà son canon propre (1.0.712001,
décision #18766) dans la section suivante.

| Famille | Pin d'acquisition | Verification |
|---------|--------------------|--------------|
| Python 3.13 (`global-3.13`) | **Miniforge `26.9.4-2`** (`conda-forge/miniforge`, `releases/download/26.9.4-2/Miniforge3-Linux-x86_64.sh`, canal conda-forge) | `conda create -n global-3.13 python=3.13 ipykernel` puis `python -m ipykernel install --name global-3.13` |
| Lean 4 | **elan-init — tag `v4.4.0`** (`leanprover/elan`, `elan/v4.4.0/elan-init.sh`), toolchain `leanprover/lean4:v4.33.0` | `elan --version`, `elan toolchain list` |
| Rust (evcxr) | **toolchain rustup `1.100.0`** (`rustup --default-toolchain 1.100.0`) | `rustc --version` — détail et pièges dans la section Rust plus bas |

Les trois pins sont consommés par l'image `docker-configurations/notebook-runner`
en `ARG` documentés (épinglage #29336, pli 1) : Miniforge `26.9.4-2`, elan-init
`v4.4.0` + toolchain Lean `v4.33.0`, toolchain Rust `1.100.0`. La table reste la
source unique : l'image et le manifeste du pli 1.1 y lisent la même valeur.

## Lean natif Windows : chemins trop longs pendant un build

Un `failed to write` sur un artefact Lean profond peut provenir de la longueur
**physique** du chemin, même si `LongPathsEnabled` et `core.longpaths` sont
activés. Sur une machine et la toolchain 4.33.1, le seuil d'écriture mesuré
était de 249 caractères ; ce chiffre est une mesure locale, pas une garantie
pour toutes les versions. Un lecteur `subst` raccourcit le chemin affiché,
mais ne raccourcit pas nécessairement celui résolu par Lake et Lean.

Pour une attestation locale de PR, réservée au coordinateur, choisir si
nécessaire une racine de pivots physiquement plus courte **dans le scratch du
clone principal**, puis mesurer les chemins prédits :

```powershell
python scripts/lean/attest_local_build.py <PR> --backend native --pivots-root D:/Dev/CoursIA/.tmp/p --modules all --jobs 3 --budget 4 --timeout 2400 --measure-paths --dry-run --json
```

Adapter le chemin au clone principal et le numéro à la PR qui touche le lac
visé : la racine indiquée est un exemple, pas une longueur garantie. Examiner
`artifact_depth` et sa marge avant de lancer un build ; une racine vide ne
mesure pas les sources ou dépendances qui n'y sont pas encore présentes.
Sans `--dry-run`, la
commande effectue l'attestation ; `--modules all` demande le lac entier,
contrairement au mode `auto` limité aux modules concernés et à leurs
consommateurs. Conserver la racine physique, le SHA, le journal complet et le
code de sortie ; vérifier que le bon lac a été construit et que le journal ne
contient ni `failed to write` ni échec Lean. Une mesure de chemin ou un essai à
blanc n'est pas un build réussi.

Les options, les caches et les limites de cette mesure sont détaillés dans la
[référence de l'organe](scripts-reference.md).
Le build complet de `differential_lean` sur une racine courte reste à attester
pour [#32239](https://github.com/jsboige/CoursIA/issues/32239) ; les résultats
d'un autre lac ne constituent pas cette preuve.

## .NET Interactive (C# notebooks)

Notebooks dans `SymbolicAI/SemanticWeb/`, `SymbolicAI/SmartContract/`, `Search/`, `Sudoku/`, `ML/`, `Probas/`.

| Prerequis | Version | Verification |
|-----------|---------|-------------|
| .NET SDK | 8.0 + 9.0 + 10.0 (10.0 requis par `dotnet restore dotnet/MyIA.CoursIA.sln` : cinq projets `net10.0`) | `dotnet --list-sdks` |
| dotnet-interactive | **1.0.712001** (canon depuis le 02/10/2026, decision #18766 — historique ci-dessous) | `dotnet interactive --version` |
| Jupyter kernels `.net-csharp`, `.net-fsharp`, `.net-powershell` | auto-installes | `jupyter kernelspec list` |

Installation : `dotnet tool install --global Microsoft.dotnet-interactive --version 1.0.712001` puis `dotnet interactive jupyter install`. **Preciser la version** : une installation sans `--version` prend le dernier build publie, qui peut differer du canon et deriver d'une machine a l'autre sans qu'aucun `dotnet interactive --version` de routine ne signale l'ecart — il faut comparer au canon (cf [Divergence po-2024](#divergence-po-2024-du-2026-08-16-11157--le-pin-netait-jamais-installe) : le pin n'y avait jamais ete installe).

**Execution** : `python scripts/notebook_tools/notebook_tools.py execute <notebook>` — qui pilote Papermill avec `--kernel .net-csharp`. Le kernel preserve l'etat entre cellules, `#!import` compris.

**Re-mesure 2026-12-22** (po-2024, sur `main`) : des carnets `.net-csharp` du depot portent une cellule `#!import` — la population se releve par `grep -rl '#!import' MyIA.AI.Notebooks --include='*.ipynb'` restreinte aux kernelspec `.net-csharp` — et **aucune n'a produit d'erreur** ; certaines portent `papermill.status = completed` avec des sorties reelles (Sudoku-01-Backtracking-CSharp, Sudoku-05-PSO-CSharp, Sudoku-12-Z3-CSharp). La prescription « Papermill ne traite pas les cellules `#!import`, passer par le MCP » est donc **fausse** : le chemin de re-execution est Papermill, le MCP sert a la mise au point interactive.

Ce document affirmait « Papermill ne supporte pas .NET Interactive » et renvoyait vers l'execution cell-by-cell par MCP Jupyter. **C'est faux**, et la consequence etait couteuse : le chemin MCP hang (#835), donc des notebooks .NET etaient committes sans re-execution (violation C.2/H.3, cf l'anti-pattern PR #1591 cite en CLAUDE.md regle F). Verifie firsthand sur ai-01 le 2026-07-25 (dni 1.0.617701) — Papermill execute bien un notebook `.net-csharp` de bout en bout, `execution_count` et sorties reelles a l'appui, y compris a travers un `#!import`.

La **seule** limite reelle est l'**injection de parametres** : Papermill n'a pas de traducteur C#, donc une cellule taguee `parameters` avec `-p` produit `Translator for 'C#' language does not support parameter introspection.` — l'avertissement est emis, l'injection est ignoree, **et le notebook s'execute quand meme**. Les notebooks .NET du depot ne prennent pas de parametres Papermill ; `BATCH_MODE` passe par variable d'environnement, pas par `-p`, et reste donc disponible.

Deux limites voisines, **distinctes** de celle-ci, restent vraies : le restore `#r "nuget:"` est bloque cluster-wide en Papermill headless (cf [dotnet-plotly-zero-restore.md](dotnet-plotly-zero-restore.md)), et la **CI** ne peut pas re-executer ces notebooks faute de kernel installe sur le runner — d'ou l'exigence d'execution **locale** avant commit ([pr-review-discipline.md](../../.claude/rules/pr-review-discipline.md) §D).

**Borne du blocage nuget** (mesure firsthand po-2026 le 2026-08-08 sur `origin/main` `f153cf0c8`, logique de detection = `notebook_tools.py` L375-389 ; l'issue #10024 rapportait 237/129/108/3 mesurés par ai-01 le meme jour, ecart ~7 = evolution du repo + heuristique de classification legerement plus large) :

```
230 notebooks .NET dans MyIA.AI.Notebooks/
  127  SANS aucun #r "nuget:"   -> executables headless MAINTENANT
  103  avec #r "nuget:"          -> le blocage #r nuget peut s'appliquer
    2  avec >=1 code cell exec_count=None  (dont 1 QC, exempt)
```

Cette borne **n'etablit pas** que le blocage `#r "nuget:"` est faux pour les 103 qui en contiennent. Elle etablit qu'il a ete invoque comme dispense generale (PR #10021, `RECOVERABLE-MACHINE` + outputs transplantes hors-depot) pour un notebook qui **n'en contenait aucun** — la forme meme d'une preuve d'execution falsifiee. Le reflexe avant d'invoquer un blocage .NET :

```bash
grep -c '#r "nuget:' <notebook>     # 0  ->  RECOVERABLE-LOCAL : executer pour de vrai
```

### Version : canon 1.0.712001 depuis le 02/10/2026 (decision #18766)

| Version | Etat | Preuve |
|---------|------|--------|
| 1.0.522904 | a eviter | bug Roslyn |
| 1.0.552801 | ancien pin — **ne plus viser** : hote net8.0-only, bloque les notebooks qui referencent des DLL `net9.0` | [`Search/Part4-Metaheuristics/README.md`](../../MyIA.AI.Notebooks/Search/Part4-Metaheuristics/README.md) (MGS-6 a MGS-9, `MetaGeneticSharp.Extensions`) |
| 1.0.617701 | ancien canon (jusqu'au 02/10/2026) — cellule C# et `#!import` OK, embarque Roslyn 4.12 (plafond de packages, cf section suivante) | verifie firsthand sur ai-01 le 2026-07-25 : `notebook_tools.py execute` sur un notebook `.net-csharp` (SUCCESS 4,4 s, `execution_count: 1`) et sur une paire `#!import helper.ipynb` + appel de la methode importee (SUCCESS 3,8 s, cellule 2 imprime le resultat) |
| **1.0.712001** | **canon (depuis le 02/10/2026, decision coordinateur #18766)** — hote net10.0, Roslyn 5.x (plafond leve) | verifie firsthand sur po-2026 le 02/10/2026 (`dotnet tool list -g`) et sur po-2024 le 2026-08-16 (run complet `Sudoku-15-Infer-CSharp` 0 erreur, `#!import` propre, AutoML OK — cf [Divergence po-2024](#divergence-po-2024-du-2026-08-16-11157--le-pin-netait-jamais-installe)). L'incident `#!import` `ArgumentNullException` (#8485, #8525) n'a ete vu que sur ai-01 (juillet 2026), jamais reproduit ailleurs : qualifie **contextuel** par la decision #18766 — si l'erreur reapparait sur ai-01 sous ce build, c'est une reparation locale (regle F), pas un retour du canon |

Une contrainte `>= 1.0.700` figurait ici : elle est **fausse et nuisible** — elle exclurait des builds fonctionnels selon la date et n'est pas un critere de validite ; le critere est le canon ci-dessus, pas une borne de version. Un `#!import` en echec est un **defaut d'environnement reparable en une commande** (regle F), jamais un blocage utilisateur :

```bash
dotnet tool update --global Microsoft.dotnet-interactive --version 1.0.712001
dotnet interactive jupyter install
```

### Conformite flotte au canon : matrice machine x version

Chaque ligne est une **mesure firsthand de la machine**, jamais une deduction d'une autre machine ni la simple constatation que la commande repond : c'est precisement l'erreur qui a produit la [divergence po-2024](#divergence-po-2024-du-2026-08-16-11157--le-pin-netait-jamais-installe), ou le tool store portait un build derive sans qu'aucun `dotnet interactive --version` de routine ne le signale.

| Machine | Version mesuree | Date | Source de la mesure |
|---------|-----------------|------|---------------------|
| `myia-po-2023` | **1.0.712001** | 2026-10-02 | `dotnet tool list -g`, apres montee depuis 1.0.707101 (`dotnet tool update -g` + `dotnet interactive jupyter install`, regle F) |
| `myia-po-2024` | **1.0.712001** | 2026-08-16 | le tool store ne portait que ce build (Roslyn 5.0.25.56712, hote `tools/net10.0/any/`) — la divergence #11157 s'est fermee par **montee du canon**, jamais par downgrade |
| `myia-po-2025` | **1.0.712001** | 2026-10-02 | `dotnet tool list -g` — conforme, aucune mise a niveau requise |
| `myia-po-2026` | **1.0.712001** | 2026-10-05 (re-mesure) | `dotnet tool list -g` et `dotnet interactive --version` = `1.0.712001+df4e5cbc…` |
| `myia-ai-01` | **1.0.712001** (outil **global**) | 2026-10-19 (re-mesure) | `dotnet tool list -g` = `microsoft.dotnet-interactive 1.0.712001` et `dotnet interactive --version` = `1.0.712001+df4e5cbc…` — **le meme hash de build que po-2026 et po-2027**, sur une troisieme machine. Execution reelle via le kernelspec `.net-csharp` **global** (dont l'`argv` est `dotnet interactive jupyter`, donc l'outil global) : probe `#load` + appel, **SUCCES** (`Greet says: Hello from helper.cs`), et `language_info.version` = `13.0` — **aucun drift `13.0 -> 14.0`** sous le nouveau canon. La commande machine-globale, due au **coordinateur**, a ete jouee depuis le 2026-10-02 : l'etat « outil global encore `1.0.617701` » consigne dans la mesure du 2026-10-02 est **perime**. Le `ArgumentNullException` #8485 reste **non reproduit** |
| `myia-po-2027` | **1.0.712001** | 2026-10-09 | mesure firsthand par sa lane, **avant / apres reparation** — l'outil **global** portait `1.0.617701`, l'ancien canon : une **divergence non signalee de plus**, du meme type que celle de po-2024 avant le de-pin. Reparee par `dotnet tool update --global Microsoft.dotnet-interactive --version 1.0.712001` puis `dotnet interactive jupyter install` (regle F ; les 3 noyaux `.net-csharp`/`.net-fsharp`/`.net-powershell` re-enregistres). Apres reparation, les **deux** mesures concordent : `dotnet tool list -g` = `1.0.712001` et `dotnet interactive --version` = `1.0.712001+df4e5cbc…` — **le meme hash de build que po-2026**, sur une autre machine et une autre lane. Cette machine est celle du bug `#r "nuget:"` documente sous l'ancien canon ([`2026-09-25-dotnet-restore-rfc-17361.md`](../transients/2026-09-25-dotnet-restore-rfc-17361.md)) : ce bug n'est **pas** re-teste ici |
| `myia-po-2028` | **1.0.712001** | 2026-10-20 | `dotnet tool list -g` = `microsoft.dotnet-interactive 1.0.712001` et `dotnet interactive --version` = `1.0.712001+df4e5cbc…` — **le meme hash de build** que po-2026, po-2027 et ai-01, sur un poste livre **vierge cote dev** dont la toolchain a ete remontee de zero (`jsboige/CoursIA#21603`) ; SDKs 8.0.426 / 9.0.319 / 10.0.402 installes per-user. **Reserve posee le 2026-10-20, levee par re-mesure le 2026-10-23** : ce jour-la, sous ce **meme** build, l'execution reelle y emettait `language_info.version` = **`12.0`** la ou ai-01 mesure `13.0`. La re-mesure du 2026-10-23 rend **`13.0`** par les **deux** chemins — execution canonique (`notebook_tools.py execute --kernel .net-csharp`) et handshake `kernel_info` — sur un carnet neuf ; sous le meme build, les variables de l'epoque sont re-testees **inertes**. Le `12.0` ne se reproduit donc plus, et la cause du 2026-10-20 reste **non etablie** — **critere 1 de #21691 clos le 2026-10-29 par epuisement des configurations de demarrage**, la cause etant declaree irreductible avec sa preuve (meme section). Un **autre** defaut, reel et bloquant, a en revanche ete mesure et repare ce jour-la : le muxer `dotnet` en tete de PATH machine n'a **aucun `sdk/`**. Detail, reproduction et hypothese non prouvee : [po-2028](#po-2028-inventaire-kernels-2026-10-20), suivi **#21691** |

**Etat de l'acceptance de #18766** : le canon est **unique** et documente ici — oui ; **les machines de la flotte sont conformes par mesure** (`po-2023`, `po-2024`, `po-2025`, `po-2026`, `po-2027`, `po-2028` depuis le 2026-10-20, et `ai-01` depuis la re-mesure du 2026-10-19). La derniere ligne qui restait non mesuree — `ai-01`, dont l'outil global portait encore l'ancien canon au 2026-10-09 — est **desormais mesuree et conforme** : l'outil global porte le canon, l'execution reelle d'un carnet .NET via le kernelspec global passe, et le stamp `language_info.version` confirme `13.0`. Les deux cases d'acceptance sont donc tenues : la matrice est publiee, et le canon est unique et tenu par mesure sur chaque machine — il ne l'est plus « par confiance de compte », ce qui est exactement le mecanisme qui avait laisse la divergence vivre trois semaines.

La mesure de `po-2027` **etaye cet argument plutot que de le contredire** : demandee a sa lane au lieu d'etre deduite, elle a trouve une **deuxieme machine en divergence** (`1.0.617701`, l'ancien canon), que rien n'aurait signalee — `dotnet tool list -g` repondait normalement, et le pin n'etait confronte a rien. C'est la troisieme divergence de la flotte decouverte par mesure directe (#11157 po-2024, #18766 po-2026, celle-ci) : la ligne « non mesuree » de cette matrice n'est pas une case administrative, c'est l'endroit ou les divergences se cachent.

**Canon `language_info.version` : C# 13.0 (#17679, décision coordinateur 2026-09-26).** L'environnement épinglé du dépôt (SDK 10.0.112, dotnet-interactive 1.0.617701) émet **C# 13.0** ; les notebooks encore stampés `12.0` (34 au constat du 2026-09-24, artefacts d'exécutions sous SDK 8) convergent à leur re-exécution — **recompté le 2026-10-23 sur `main` (`9efec71cb`) : 23 carnets en `12.0` pour 232 en `13.0`** (10 sans `language_info`, 4 traînards — `9.0` ×3 et `10.0` ×1 —, et 1 carnet Python portant à tort un kernelspec `.net*`, suivi **#22095**). La population du recompte est celle des carnets dont `metadata.kernelspec.name` commence par `.net*` ; la commande qui produit ces nombres est donnée juste après ce paragraphe, de sorte que le chiffre se vérifie au lieu de se croire. La convergence suit donc le rythme des ré-exécutions, et un `12.0` résiduel est un **artefact de fichier**, jamais une signature de poste : là où le noyau a été mesuré — `ai-01` le 2026-10-19, `po-2028` le 2026-10-23 — il rend `13.0`. **Note (02/10/2026, tranchee le 2026-10-19)** : cette mesure date du canon dni 1.0.617701 ; sous le nouveau canon 1.0.712001 (hote net10.0, Roslyn 5.x), le stamp `language_info.version` serait re-mesure a la premiere re-execution d'un notebook .NET — si un drift `13.0 -> 14.0` apparait, il suit la meme voie decisionnelle que #17679. **Reponse mesuree (ai-01, 2026-10-19)** : une execution reelle sous le canon 1.0.712001 (outil **global**, kernelspec `.net-csharp`) emet un stamp `language_info.version` = **`13.0`** — **aucun drift** : la transition `13.0 -> 14.0` n'apparait pas, et la table `CANONICAL_LANGUAGE_TRANSITIONS` du `Kernel drift guard` n'a donc pas a etre elargie. La mesure passe par un probe execute hors corpus, mais le stamp vient du **noyau** : il vaut pour tout carnet .NET execute sous ce kernel, pas pour un seul livrable. La dérive `12.0 -> 13.0` est donc **attendue et couverte par C.4** : le `Kernel drift guard` la tient pour verte via sa table d'acceptation `CANONICAL_LANGUAGE_TRANSITIONS` ([`check_kernel_drift.py`](../../scripts/notebook_tools/check_kernel_drift.py)) — la transition inverse (`13.0 -> 12.0`) et tout changement de `kernelspec.name` restent rouges.

Commande de recompte des stamps (depuis la racine du dépôt ; sortie du 2026-10-23 sur `main` `9efec71cb` : `13.0` 232 · `12.0` 23 · `<sans language_info>` 10 · `9.0` 3 · `10.0` 1 · `3.13.3` 1, population **270**) :

```python
import json, glob, collections
c, py_net = collections.Counter(), []
for f in glob.glob('MyIA.AI.Notebooks/**/*.ipynb', recursive=True):
    try:
        nb = json.load(open(f, encoding='utf-8'))
    except Exception:
        c['<unparseable>'] += 1
        continue
    ks = (nb.get('metadata', {}) or {}).get('kernelspec', {}) or {}
    if not str(ks.get('name', '')).startswith('.net'):
        continue
    li = (nb.get('metadata', {}) or {}).get('language_info', {}) or {}
    c[li.get('version') or '<sans language_info>'] += 1
    if li.get('name') == 'python':
        py_net.append(f)
print(sum(c.values()), dict(c), py_net)
```

Deux précautions que la commande prend, et qui expliquent l'écart avec un comptage naïf : les carnets **illisibles** sont comptés à part au lieu de faire planter la passe, et le carnet **Python** est isolé par `language_info.name` — sans quoi son stamp `3.13.3` se lit comme un traînard .NET alors qu'il est le symptôme d'un kernelspec erroné (traité en **#22095**).

**Bruits de fond assumés du `Kernel drift guard` (décision #19961, 2026-10-08) : signature float à 1 ULP.** La série ICT a rougi sur des re-exécutions *conformes* (#19787 : base stampée `3.13.13` sur une machine de la flotte, re-exéc sous `3.13.3` sur une autre — patch-releases différentes, `repr()` float differents à **1 ULP** près). Un canon au niveau *patch* contredirait la doctrine #17371 (le venv évolue sous l'interpréteur canonique ; le drift de patch n'est pas une régression) et exigerait de geler la flotte sur un patch précis à chaque release amont. La décision retenue étend donc la doctrine #17371 **des métadonnées à la signature float** : le guard compare désormais les signatures numériquement — deux signatures dont les valeurs sont égales à 1 ULP près (marche `nextafter` exacte, sous-normaux compris, complexes partie à partie) ne sont **pas** un drift ; une différence au-delà, un changement de taille, un swap de kernel ou une transition majeure/mineure hors table restent rouges ; une signature qui ne parse pas retombe sur l'égalité textuelle (fail-closed). La contrainte `pyphi==1.2.0` (`requires-python >=3.9,<3.10`) de la strate Φ ICT est inchangée — cette décision ne concerne que la *comparaison des sorties*, pas l'interpréteur d'exécution. Codée dans `_signatures_equivalent` ([`check_kernel_drift.py`](../../scripts/notebook_tools/check_kernel_drift.py), tests [`test_check_kernel_drift.py`](../../scripts/notebook_tools/tests/test_check_kernel_drift.py)).

**Le pointeur d'environnement épinglé est désormais mesuré avant d'être conseillé (#22297, 2026-10-25).** `--explain` nommait la série qui épingle son propre environnement (#17185), en affichant son intervalle `requires-python`, sans vérifier que cet intervalle peut héberger l'interpréteur de la **base**. Sur la série ICT, `requires-python = ">=3.9,<3.10"` est un conseil **qu'on ne peut pas suivre** quand la base enregistre `3.13` : le rejeu sous 3.9 est une descente majeur/mineur, exactement ce que ce garde refuse par ailleurs — l'indice produisait donc la panne qu'il prétendait résoudre. `canonical_env_hint(nb_path, root, base_language_version=...)` rend maintenant un champ `version_conflict` quand la comparaison d'intervalle est **mesurable** et négative ; la branche `--explain` l'affiche à la place du remède, en renvoyant vers les deux issues réelles : reconstruire un interpréteur du majeur/mineur de la base qui reproduit le `numpy` épinglé, ou documenter la dérive (C.4). Trois états, jamais deux : *héberge* (le pointeur reste un remède), *n'héberge pas* (`version_conflict`), *non mesurable* (spéc absent, borne non numérique, `~=`, joker — aucun conflit n'est déclaré, une absence de mesure n'est pas une autorisation). Codé dans `_requires_python_allows` / `_version_tuple` / `_cmp_pad`, tests [`test_check_kernel_drift_env_hint.py`](../../scripts/notebook_tools/tests/test_check_kernel_drift_env_hint.py).


### Consequence du pin : plafond Roslyn 4.12.0.0 sur les packages NuGet (canon 1.0.617701)

Le pin n'est pas gratuit. `1.0.617701` **embarque Roslyn 4.12.0.0** (`Microsoft.CodeAnalysis.CSharp.dll`, FileVersion `4.1200.24.57207`, mesure firsthand sur ai-01 le 2026-08-16 dans `.dotnet/tools/.store/.../tools/net9.0/any/`). Tout package reference par `#r "nuget: ..."` qui **exige** une version superieure echoue au chargement :

```
System.IO.FileNotFoundException: Could not load file or assembly
'Microsoft.CodeAnalysis.CSharp, Version=4.13.0.0, ...'
```

**Un `#r "nuget: Microsoft.CodeAnalysis.CSharp, 4.13.0"` ne repare PAS ce cas** : le kernel a deja charge son propre Roslyn dans l'ALC au demarrage, et `#r` ne substitue pas une assembly deja resolue. Le correctif est donc **toujours cote package** (s'aligner sur le Roslyn embarque par le build du kernel en cours).

Instance mesuree (#11104, ML-3 AutoML) :

| Package | Dependance `Microsoft.CodeAnalysis.CSharp` | Sur le kernel pinne |
|---|---|---|
| `Microsoft.ML.AutoML` **0.23.0** | `[4.13.0, )` | **echoue** — `FileNotFoundException` |
| `Microsoft.ML.AutoML` **0.22.3** | `[4.9.2, )` | **OK** — satisfait par 4.12.0.0 |

`0.22.3` prend `Microsoft.ML [4.0.3, )`, borne **ouverte** : le pin `Microsoft.ML, 5.0.0` du notebook reste valide. Mesure de bout en bout apres bascule : **10/10 cellules, 0 erreur, 86,1 s**.

**Ce plafond est leve par le canon 1.0.712001 (02/10/2026, #18766)** : ce build embarque Roslyn 5.x (FileVersion `5.0.25.56712` mesure sur po-2024, hote `net10.0`) — les dependances `[4.13.0, )` (ex. AutoML 0.23.0) passent sous le nouveau canon. Le downgrade `0.23.0 -> 0.22.3` de ML-3, qui n'avait ete fait que pour epargner ce plafond, est annule le 2026-10-28 : la convergence de version du carnet sur la version canonique du manifeste (`0.23.0`, #23073, PR #23088) le rebascule, et la dependance `[4.13.0, )` passe sous le canon 1.0.712001 (Roslyn 5.x). La section ci-dessus se lit desormais comme l'historique du canon 1.0.617701.

Verifier la dependance d'un package avant d'incriminer le kernel :

```bash
grep -o 'id="Microsoft.CodeAnalysis[^"]*" version="[^"]*"' \
  ~/.nuget/packages/<pkg>/<version>/<pkg>.nuspec
```

**Piege de diagnostic adjacent** : sur cet hote (32 threads), un notebook .NET non borne en threads OpenMP part en timeouts de cellule qui *ressemblent* a un blocage kernel. `OMP_NUM_THREADS=4` a ramene ce meme notebook de **6 380,9 s (7 cellules en timeout a 900 s)** a **14,8 s** — facteur **x431**. Borner les threads **avant** de conclure a un hang. Les executeurs du depot (`dotnet_executor.py`, `exec_dotnet_persist.py`, `exec_single_cell.py`, `batch_reexecute.py`, `NotebookExecutor.execute_with_papermill`) exportent desormais `OMP_NUM_THREADS`/`OPENBLAS_NUM_THREADS`/`MKL_NUM_THREADS=4` par defaut avant de lancer le kernel (#11111) ; une valeur deja posee dans l'environnement gagne (surcharge explicite pour ne pas brider une machine ou c'est voulu). `wsl_papermill.py` reste hors de ce mecanisme : l'environnement Windows ne traverse pas la frontiere `wsl.exe`.

### Bug `#r "nuget:"` du canon 1.0.617701 : reparation a la demande, **jamais** de conversion de masse

Sous l'ancien canon, une cellule portant `#r "nuget: ..."` peut lever a la restauration :

```
System.ArgumentException: Must provide errors when succeeded is false
  at Microsoft.DotNet.Interactive.PackageManagement.PackageRestoreResult..ctor(...)
```

et bloquer la re-execution du carnet. Le defaut est **non deterministe** (3 reproductions le 2026-09-22 sur po-2027, aucune sur cache chaud ni cache froid le lendemain), et il **n'a pas ete re-teste sous le canon 1.0.712001** : le rencontrer aujourd'hui commence donc par la mesure de version contre le canon (matrice « Conformite flotte au canon », ci-dessus).

**Remede, a la demande** : precharger les packages en assemblies plates puis referencer le fichier local.

```bash
python scripts/ci/dotnet_preload_packages.py QuikGraph==2.5.0
# puis dans la cellule :  #r "./_deps/QuikGraph.dll"
```

**Ce qu'il ne faut PAS en faire** : une conversion de masse des carnets vers `#r "./_deps/..."`. Le pilote du 2026-09-25 (`CSP-01-Fundamentals-CSharp.ipynb`) a mesure les trois bras — nuget d'origine 19/19 OK, local seul 16/19 (`Could not locate ikvm home path`), mixte 15/19 (`MSB4036 IkvmResolveNearestRuntimeIdentifier introuvable`). Les packages IKVM ont besoin du **graphe de restauration NuGet** que `_deps/` ne reconstitue pas, et `_deps/` est gitignore : une conversion generalisee casserait de facon **deterministe** tout clone neuf, pour un bug intermittent. L'outil est un **remede de reparation ponctuelle**, pas une migration.

Recit complet, 5 probes, mesures des trois bras : [`2026-09-25-dotnet-restore-rfc-17361.md`](../transients/2026-09-25-dotnet-restore-rfc-17361.md).

### Divergence po-2024 du 2026-08-16 (#11157) : le pin n'etait jamais installe

L'ecart « le meme notebook ML-3 AutoML passe sur po-2024 et echoue sur ai-01 » (#11157) n'etait **ni le notebook ni le cache NuGet** : les deux machines ne tournaient pas le meme kernel. Etat mesure firsthand sur po-2024 le 2026-08-16 matin : le tool store ne contenait **que** `1.0.712001` (Roslyn `Microsoft.CodeAnalysis.CSharp.dll` FileVersion `5.0.25.56712`, hote `tools/net10.0/any/`) — le pin `1.0.617701` n'y avait jamais ete installe. Le kernelspec resout via PATH vers ce build derive, sans qu'aucun `dotnet interactive --version` de routine ne signale l'ecart (il faut comparer au pin, pas seulement verifier que la commande repond).

**Pourquoi le run propre de #11140 a passe AutoML 0.23.0** : ce run (blob `bf38be1766`) portait `#r "nuget: Microsoft.ML.AutoML, 0.23.0"` — dependance Roslyn `[4.13.0, )` — satisfait par le Roslyn **5.0** du kernel derive, la ou le Roslyn 4.12 du pin echoue (section precedente). Le downgrade `0.23.0 -> 0.22.3` a atterri dans `3ac89ed30c` (#11173, 2026-08-16 03:53 +02:00), le meme commit que la migration Plotly-CDN de ML-3 et la section « plafond Roslyn » ci-dessus. Apres lui, ML-3 passe sur les **deux** builds de kernel.

**Mesures sous 1.0.712001 sur po-2024 (2026-08-16)** : paire `#!import` minimale OK ; `Sudoku-15-Infer-CSharp` run **complet, 0 erreur, exec [1..19] sequentiel, `#!import` cell[3] propre** — l'incident `ArgumentNullException` #8485/#8525 ne se reproduit **pas** sur cette machine ce jour ; chemin exact ML-3 AutoML 0.22.3 OK (RSquared 0,972). Le breakage historique est donc au minimum **contextuel** (hote net10.0 vs net9.0, runtime, ou corrige entre builds) — il n'est pas efface ici, il est qualifie.

**Reparation executee (regle F, 2026-08-16)** : `dotnet tool update` refusant le downgrade, passer par uninstall + install pinne :

```bash
dotnet tool uninstall --global Microsoft.dotnet-interactive
dotnet tool install --global Microsoft.dotnet-interactive --version 1.0.617701
dotnet interactive jupyter install
```

Verifications post-reparation sur po-2024 : version `1.0.617701+fb2fd802...` confirmee, `#!import` minimal OK (`FORTY_TWO=42`), AutoML 0.22.3 OK (RSquared 0,996). **Epilogue (02/10/2026, #18766)** : le depin a eu lieu — le canon fleet passe a `1.0.712001`, exactement le build sur lequel po-2024 tournait lors de cette divergence. La divergence est fermee par montee du canon (po-2024 etait « en avance »), la reparation historique ci-dessus reste documentee pour la methode (uninstall + install pinne quand `dotnet tool update` refuse le downgrade). Mesures de conformite flotte : matrice tenue a jour dans [Conformite flotte au canon](#conformite-flotte-au-canon--matrice-machine-x-version) (au 2026-10-09 : `po-2023`/`po-2024`/`po-2025`/`po-2026`/`po-2027` conformes par mesure — `po-2027` l'a ete apres reparation, sa mesure ayant d'abord trouve l'ancien canon installe ; `ai-01` canon teste en isole mais outil global encore sur l'ancien pin. **Mise a jour 2026-10-19** : `ai-01` est desormais mesuree elle aussi — l'outil **global** porte le canon et l'execution reelle d'un carnet .NET via le kernelspec global passe : la derniere ligne non mesuree de la matrice est close).

## Rust (notebooks Rust via evcxr)

Tous les carnets dont le nom finit par `-Rust` : jumeaux d'un carnet Python ou C#, présents dans la plupart des séries (premier du genre : `Sudoku-02-DancingLinks-Rust`). Le moteur est **evcxr** — un kernel Jupyter qui compile et exécute du Rust en place, sans passer par un pont Python.

| Prerequis | Version | Verification |
|-----------|---------|-------------|
| rustup + toolchain stable | rustc **1.100.0** (mesuré sur ce siège) | `rustc --version` |
| composant `rust-src` | requis par evcxr (compilation incrémentale des crates dans le kernel) | `rustup component list --installed \| grep rust-src` |
| **evcxr_jupyter** | **0.22.0** (épinglé — publication 2025-08-18) | `evcxr_jupyter --version` |
| kernel Jupyter `rust` | auto-installé par `evcxr_jupyter --install` | `jupyter kernelspec list` |
| **Windows uniquement** : `dlltool` (binutils MinGW) | **LLVM-MinGW** portable (`mstorsjo/llvm-mingw`) | `dlltool --version` (en PATH) |

### Installation

Sous Linux et macOS, il faut d'abord un compilateur C et `rustup` :

```bash
sudo apt install build-essential          # Debian/Ubuntu ; macOS : xcode-select --install
curl --proto '=https' --tlsv1.2 -sSf https://sh.rustup.rs | sh
source "$HOME/.cargo/env"                 # ou relancer le shell
```

Sous Windows, l'installeur se télécharge sur <https://rustup.rs> ; lire avant de continuer le paragraphe sur `dlltool` ci-dessous. Ensuite, sur tous les systèmes :

```bash
rustup component add rust-src
cargo install --locked evcxr_jupyter --version 0.22.0
evcxr_jupyter --install
```

**Épingler la version** : `cargo install evcxr_jupyter` sans `--version` compile la dernière version publiée, qui peut dériver d'une machine à l'autre — toujours `--version 0.22.0` + `--locked` (le `Cargo.lock` de la crate est figé, reproductible).

### Le blocage Windows : `dlltool` manquant (le piège à connaître)

Sur Windows avec la toolchain **GNU** (`stable-x86_64-pc-windows-gnu`, choisie pour éviter l'élévation UAC du chemin MSVC), `cargo install evcxr_jupyter` **échoue** :

```
error: error calling dlltool 'dlltool.exe': program not found
error: could not compile `windows-sys` (lib) due to 1 previous error
error: could not compile `parking_lot_core` (lib) due to 1 previous error
```

**Cause** : la toolchain GNU de rustup **n'embarque pas** les binutils MinGW (`dlltool`, `windres`). Les crates C-interop (`windows-sys`, `parking_lot_core`) font appel à `dlltool` via le crate `cc` pour générer les import-libs de DLL, et il n'est nulle part sur la machine.

**Remède sans UAC** : **LLVM-MinGW portable** (archives `mstorsjo/llvm-mingw`) — un simple **zip à extraire**, pas d'installeur, pas de fenêtre UAC, réversible :

```powershell
# 1. dernière release ucrt x86_64 (zip ~182 Mo ; Invoke-WebRequest peut timeout sur
#    un lien lent — curl.exe, intégré à Windows 11, avec reprise `-C -` est plus robuste)
curl.exe -L -C - --retry 5 --retry-delay 10 --max-time 1800 -o llvm-mingw.zip 'https://github.com/mstorsjo/llvm-mingw/releases/download/20261104/llvm-mingw-20261104-ucrt-x86_64.zip'
Expand-Archive llvm-mingw.zip -DestinationPath .\llvm-mingw
# 2. le crate `cc` attend `dlltool.exe`/`windres.exe` ; LLVM-MinGW les livre sous
#    le préfixe `llvm-` → alias par copie :
Copy-Item .\llvm-mingw\llvm-mingw-*\bin\llvm-dlltool.exe .\llvm-mingw\llvm-mingw-*\bin\dlltool.exe
Copy-Item .\llvm-mingw\llvm-mingw-*\bin\llvm-windres.exe .\llvm-mingw\llvm-mingw-*\bin\windres.exe
# 3. ajouter .\llvm-mingw\llvm-mingw-*\bin au PATH de la session, puis :
$env:CARGO_NET_RETRY = '20'   # lien instable : refait chaque fetch crates.io jusqu'à 20 fois
cargo install --locked evcxr_jupyter --version 0.22.0
evcxr_jupyter --install
```

Version mesurée sur ce siège : `20261104` (archive `llvm-mingw-20261104-ucrt-x86_64.zip`). Le cache registry de cargo **persiste** entre les passes : si un fetch de crate échoue en cours de route, relancer la même commande ne re-télécharge que ce qui manque. Le chemin alternatif (VS Build Tools / MSVC toolchain) exige une fenêtre UAC — **évité** : on n'y recourt que si LLVM-MinGW échoue, et on annonce alors la fenêtre sur le dashboard avant.

### Bibliothèques natives : Z3, OR-Tools, HiGHS

La plupart des carnets Rust ne demandent rien de plus : leurs crates se téléchargent et se compilent à la première cellule. Quelques crates s'appuient sur une bibliothèque du système, ou sur Java, et leur carnet échoue si elle manque. Recettes mesurées le 2026-12-22 sous Ubuntu 24.04 ; une fois `build-essential` installé, celles de Z3 et d'OR-Tools ne demandent pas de droits d'administrateur :

| Crate, dans la ligne `:dep` | Carnets | Ce qu'il faut | Message si cela manque |
|---|---|---|---|
| `z3` sans option | `Z3-01b`, `03`, `08`, `09`, `10`, `12`, `13`, `13b`, `14`, `15`, `17`, `18`, `19`, `Sudoku-12` | la bibliothèque du paquet Python `z3-solver`, ci-dessous | ``linking with `cc` failed`` |
| `z3` avec `features = ["gh-release"]` | `Z3-11`, `CSP-10`, `Coalitions-01`, `GameTheory-13e`, `ChoixSocial-04`, `08`, `09`, `10` | rien à installer, mais un accès à `api.github.com` à chaque démarrage du noyau : la crate y cherche l'archive de Z3 | ``failed to run custom build command for `z3-sys` `` |
| `cp_sat` | `CSP-04`, `App-01`, `Sudoku-10` | OR-Tools C++, ci-dessous | `OR-Tools installation not found` |
| `highs` | `Coalitions-07`, `GameTheory-04j`, `04k`, `05c`, `17e`, `App-17` | `sudo apt install build-essential cmake libclang-dev` : HiGHS est compilé depuis ses sources par la première cellule, et un carnet complet a pris de cinq à sept minutes sur une machine de quatre cœurs déjà occupée | erreur de `cmake`, ou `libclang` introuvable (messages non mesurés) |
| `plotters` avec ses options par défaut | `Sudoku-18`, `18b` | `sudo apt install pkg-config libfontconfig1-dev` | ``The system library `fontconfig` required by crate `yeslogic-fontconfig-sys` was not found`` |
| `j4rs` | `Argumentation-00-Setup-Tweety-Rust`, `Tweety-11-Causal-Rust` | Java et les JAR de Tweety, que le dépôt ne suit pas : le carnet `Tweety-01-Setup-Python` les télécharge ([README de la série](../../MyIA.AI.Notebooks/SymbolicAI/Tweety/README.md)) | le noyau s'arrête sur la cellule qui démarre la JVM : `signal 6 (SIGABRT)` (mesuré sur `Tweety-11`) |

**Z3.** Le paquet Python `z3-solver` contient une version récente de la bibliothèque ; trois variables suffisent à la désigner, dans le terminal qui lance ensuite Jupyter :

```bash
pip install z3-solver
export Z3_LIBRARY_PATH_OVERRIDE="$(python -c 'import pathlib, z3; print(pathlib.Path(z3.__file__).parent / "lib")')"
export Z3_NO_PKG_CONFIG=1   # sinon un libz3-dev déjà installé passe devant
export LD_LIBRARY_PATH="$Z3_LIBRARY_PATH_OVERRIDE:$LD_LIBRARY_PATH"   # macOS : DYLD_LIBRARY_PATH (non mesuré)
jupyter lab
```

Mesuré le 2026-12-28 avec `z3-solver` 5.5.0 : les quatorze carnets du tableau s'exécutent en entier. Le paquet `libz3-dev` d'Ubuntu 24.04, resté à la version 4.8.12, ne le remplace pas : treize carnets s'exécutent, certains avec d'autres résultats affichés que ceux du dépôt, et `Z3-12` s'arrête sur `dlopen failed`, parce que la fonction `Z3_mk_real_int64` manque à cette version.

**OR-Tools (`cp_sat`).** L'archive officielle se décompacte où l'on veut ; choisir celle de sa distribution sur la [page de la version 9.15](https://github.com/google/or-tools/releases/tag/v9.15) :

```bash
mkdir -p ~/ortools
curl -L https://github.com/google/or-tools/releases/download/v9.15/or-tools_amd64_ubuntu-24.04_cpp_v9.15.6755.tar.gz | tar xz -C ~/ortools --strip-components=1
export ORTOOLS_PREFIX="$HOME/ortools"
export LD_LIBRARY_PATH="$ORTOOLS_PREFIX/lib:$LD_LIBRARY_PATH"
jupyter lab
```

Avec cette archive, `Sudoku-10` et `CSP-04` s'exécutent sans autre réglage. La variable `RUSTFLAGS='-Clink-arg=-lprotobuf'`, relevée avec l'archive `ubuntu-22.04`, ne sert que si l'édition de liens réclame `protobuf`.

Cette recette n'a pas été essayée avec l'archive C++ d'OR-Tools pour Windows (Visual Studio 2022) : sous Windows, passer par WSL. Le choix de l'option de la crate `z3` selon la chaîne de compilation, côté auteur d'un carnet, est décrit dans [rust-porting-spec.md, § 3 ter](rust-porting-spec.md#3-ter-la-crate-z3--la-feature-se-choisit-selon-le-toolchain).

### Exécution

`evcxr` compile **chaque cellule** (ou groupe de cellules) avec le compilateur Rust. Le kernel **conserve l'état** entre cellules. Commandes magiques principales :

| Magic | Rôle |
|-------|------|
| `:dep <crate> <version>` | ajouter une dépendance cargo (équivalent `#r "nuget:"` du .NET) |
| `:cache <Mo>` | activer le cache de compilation (taille en Mo) |
| `:sccache 1` | activer sccache (cache de compilation distribué) |
| `:opt <niveau>` | niveau d'optimisation (`0`..`3`) |
| `:timing` | afficher les temps de compilation |

**Deux pièges de persistance mesurés** : (1) un **type opaque** au niveau top-level (ex. `impl Choose<...>` du chooser dlx) échoue « cannot be persisted » — on l'enclose dans un **bloc d'accolades** `{ ... }` ; (2) les **fonctions** définies dans une cellule ne sont **pas** fiablement persistées dans les cellules suivantes — chaque cellule code est donc **autonome** (les variables concrètes `Vec`/`HashMap`/tableaux/`String` persistent, les fonctions non).

**Bridage WSL (siège po-2027)** : le kernel `rust` natif evcxr n'existe que là où evcxr est compilé. Sur ce siège, Rust tourne sous **WSL Ubuntu** : un kernelspec **local** `rust-wsl` invoque `wsl.exe -d Ubuntu -- python3 <wrapper>.py {connection_file}`, et le wrapper reconstruit le chemin du fichier de connexion (dont `wsl.exe` **avale les backslashes**) avant d'exec `evcxr_jupyter` dans l'Ubuntu. Le carnet **committé** porte le kernelspec **canonique** `rust` ; `rust-wsl` est un pont d'exécution machine-local, **jamais commité**.

### Figure SVG sans dépendance système (plotters)

La figure du pilote est rendue par **plotters** (feature `evcxr`) en **SVG inline**. Deux écueils mesurés :
- **pas de `Context`** (API 0.2) : 0.3.x utilise `ChartBuilder::on(&root)` + `build_cartesian_2d` + `draw_series` + `root.present()`, et l'idion inline est `evcxr_figure((w,h), |mut root| {...})`.
- **le texte exige `fontconfig`** (via la feature `ttf`) : non installable sous WSL sans sudo. On **désactive le texte** — `default-features = false, features = ["evcxr", "line_series"]` + `configure_mesh().disable_axes()` : la grille reste, les axes/étiquettes disparaissent, la légende vit en markdown.

**Verification visuelle** : le SVG est un XML valide (1 `svg`, 56 `line`, 1 `polyline`) ; le rendu (grille + courbe rouge à 9 points, 480×280) a été **vérifié à la vue** (rendu HTTP + capture), jamais validé text-only.

### Timings & timeouts

Mesuré sur ce siège (WSL, cache cargo **chaud**) : un run complet du pilote (dlx + plotters) ≈ **15–20 s**. Le coût dominant est la **compilation par cellule** d'evcxr, pas la résolution (la crate `dlx` résout le puzzle en ~14 µs). Le premier run (cache **froid**, compilation des crates de zéro) est plus long. **Timeout recommandé papermill/nbclient : 300 s** (marge ×15 sur le chaud ; couvre le froid sans sccache). `:sccache 1` / `:cache <Mo>` réduiraient le froid si un run le justifie.

### Papermill — pas de traducteur Rust (décision écrite)

Papermill **n'a pas** de traducteur Rust (seuls `python`, `R`, `Julia`, `.NET` sont enregistrés ; pas de `papermill_translators["rust"]`). **Décision : NON** — on n'enregistre pas de traducteur maison. Le carnet s'exécute via le kernelspec evcxr (`--kernel rust`), **sans** injection de paramètres Papermill : les valeurs de passage vont par variable d'environnement, comme pour le .NET.

### CI — validation structurelle seule (décision écrite)

**Validation structurelle uniquement** en CI : compiler evcxr (et les crates du carnet) sur le runner GitHub Actions est trop lourd et non reproductible (pas de cache cargo chaud garanti). L'exécution réelle est portée par le **runner self-hosté** du siège avec cache cargo chaud + `:offline 1`. Avant commit, exécution **locale** obligatoire (règle F / §D) — même exigence que pour les notebooks .NET.

### Suffixe de nommage & kernelspec

- **Suffixe de fichier** : `-Rust` (ex. `Sudoku-02-DancingLinks-Rust.ipynb`), cohérent avec `-Python` / `-CSharp`.
- **Canonnage** : `rust` était **absent** de `KERNEL_LANG_SUFFIXES` (`naming_canon.py`) — cette PR l'ajoute pour que le canon reconnaisse Rust comme **famille de noyau** (sinon un jumeau Rust dans une série *adoptée* par `kernel-suffix-canon-guard` porterait un suffixe fantôme dans la clé d'appariement). Précédent d'extension de la liste : `-lean` (arbitrage 25/09, #17784/#16231).
- **Kernelspec canonique** : `rust` (le nom produit par `evcxr_jupyter --install`). Le pont `rust-wsl` est machine-local et n'est pas le canon.
- **Gardes de la voie rapide** : un carnet `Sudoku-02-*-Rust.ipynb` **passe** les gardes de nommage tels quels — `kernel-suffix-canon-guard` (Sudoku non adoptée), `duplicate-notebook-index` + `slot-reservation` (`Sudoku-02` n'a pas d'index numérique en tête → `index_key()` = `None` → pas de collision avec les jumeaux Python/CSharp), `zero-pad` (Sudoku déclarée). Le seul câblage côté contenu : le **lien README→carnet** de la série (nav-chain / navlink).

## Relevé (python, numpy) par kernelspec — le nom ne dénote pas l'environnement (#24883)

**Pourquoi cette table existe.** Un nom de kernelspec ne dénote pas un environnement : deux sièges peuvent déclarer le même nom pour des tuples `(python, numpy)` différents, et un même environnement peut répondre à plusieurs noms (mesuré dans les deux sens ci-dessous). Une consigne de re-exécution nomme donc toujours un **tuple mesuré et publié**, jamais un label seul — c'est le critère de fermeture de #24883 (suite de #23997, qui couvre les pointeurs morts sous `%TEMP%`, une classe distincte).

**Sonde (aucune valeur déclarée, tout est mesuré au lancement)** : pour chaque kernelspec de `jupyter kernelspec list --json`, lire `argv[0]` du `kernel.json`, puis exécuter cet exécutable :

```bash
<argv0> -c "import sys; print(sys.version.split()[0]); import numpy; print(numpy.__version__)"
```

### MYIA-PO-2023 (mesuré 2026-12-01T01:48Z — rangée d'origine : #24883, commentaire `6726598127`, re-mesurée par la PR #29721)

| Kernelspec | Python | numpy | Executable |
|---|---|---|---|
| `.net-csharp` / `.net-fsharp` / `.net-powershell` | non-Python (dotnet) | - | `dotnet` |
| `rust` / `lean4-wsl` | non-Python (`Rust`, `lean4`) | - | `evcxr_kernel.cmd`, `wsl` |
| `gametheory-wsl` / `python3-wsl` | timeout à 120 s (étape `readiness`, depuis ce siège) | - | `wsl` |
| `acestep` | 3.10.20 | 2.2.6 | `%USERPROFILE%\.conda\envs\acestep\python.exe` |
| `acestep-venv` | 3.11.15 | 2.4.4 | `D:\envs\acestep-venv\Scripts\python.exe` |
| `argu-reexec-310` | 3.10.18 | 1.26.0 | `%USERPROFILE%\.conda\envs\mcp-jupyter-py310\python.exe` |
| `arviz11-py312` | 3.12.10 | 2.5.3 | `D:\Dev\venvs\arviz11-py312\Scripts\python.exe` |
| `bonsai-gpu` | 3.11.15 | 2.4.4 | `%USERPROFILE%\.conda\envs\bonsai\python.exe` |
| `chc-py312` | 3.12.10 | 2.5.3 | `%USERPROFILE%\.venvs\chc-py312\Scripts\python.exe` |
| `cogvideox` | 3.13.3 | 2.4.4 | `C:\Tools\venv-cogvideox\Scripts\python.exe` |
| `coursia-gpu-tests` | 3.11.15 | 2.4.6 | `%USERPROFILE%\.conda\envs\coursia-gpu-tests\python.exe` |
| `coursia-ml-training` | 3.13.16 | 2.5.2 | `%USERPROFILE%\.conda\envs\coursia-canonical\python.exe` |
| `coursia-py313-argu` | 3.13.16 | 2.5.2 | `%USERPROFILE%\.conda\envs\coursia-canonical\python.exe` |
| `dia-tts` | 3.10.20 | 2.2.6 | `%USERPROFILE%\.conda\envs\dia-tts\python.exe` |
| `gsplat310` | 3.10.22 | 2.2.6 | `%USERPROFILE%\.conda\envs\gsplat310\python.exe` |
| `ict-py313` | 3.13.7 | 2.5.5 | `D:\Dev\venvs\ict-py3137\Scripts\python.exe` |
| `mcp-jupyter-py310` | 3.10.18 | 1.26.0 | `%USERPROFILE%\.conda\envs\mcp-jupyter-py310\python.exe` |
| `py313-clean` | 3.13.3 | 2.3.5 | `D:\Dev\venvs\py313-clean\Scripts\python.exe` |
| `pyphi` | 3.9.25 | 1.26.4 | `%USERPROFILE%\.conda\envs\pyphi\python.exe` |
| `python3` | 3.13.16 | 2.5.2 | `%USERPROFILE%\.conda\envs\coursia-canonical\python.exe` |
| `python3-lean` | 3.13.3 | 2.5.4 | `C:\Python313\python.exe` |
| `sheetsage2-gpu` | 3.13.3 | 2.5.3 | `D:\Dev\venvs\sheetsage2\Scripts\python.exe` |
| `smartcontracts` | 3.13.3 | 2.5.4 | `C:\Python313\python.exe` |
| `sw11-py313` | 3.13.16 | 2.5.5 | `D:\Dev\venvs\sw11-py313\Scripts\python.exe` |
| `trl-probe` | 3.13.3 | 2.5.3 | `D:\Dev\venvs\trl-probe\Scripts\python.exe` |

**Canon de re-exécution po-2023** : `python3` → **(3.13.16, numpy 2.5.2)**, conda `coursia-canonical`. Sur ce siège, `coursia-ml-training` est un **troisième nom** du même environnement (avec `coursia-py313-argu`) : son `kernel.json` pointe sur le canon depuis au moins le [relevé du 26/11/2026](https://github.com/jsboige/CoursIA/issues/24883#issuecomment-7181826318), l'env conda `coursia-ml-training` existe toujours (cause du repointage non mesurée). Quatre specs de la classe #23997 (`cleanenv-k`, `py3137`, `coursia-venv-21078`, `qdrant120`) ont été **retirées** au passage du relevé (pointeurs morts sous `%TEMP%`, 0 consommateur sur `main`, `kernel.json` sauvegardés avant retrait).

### MYIA-PO-2028 (re-mesuré 2026-12-03T16:12Z — rangée d'origine : #24883, commentaires `6670474664` et `6670983139` pour la réparation `py311-po2028` ; relevé du 2026-11-05T21:50Z conservé dans l'historique de l'issue)

**22 kernelspecs enregistrés, 19 mesurés au lancement du noyau, 3 non mesurables** (voir la note WSL plus bas). Collecteur : `scripts/notebook_tools/measure_kernels_runtime.py` (sonde au lancement, jamais `kernel.json`).

| Kernelspec | Python | numpy | Executable déclaré (`argv[0]`) |
|---|---|---|---|
| `.net-csharp` / `.net-fsharp` / `.net-powershell` | non-Python (dotnet-interactive) | - | `%USERPROFILE%\.dotnet\tools\dotnet-interactive.exe` |
| `coursia-canonical` | 3.13.16 | 2.5.2 | `%USERPROFILE%/miniconda3/envs/mcp-jupyter/python.exe` |
| `coursia-ml-training` | 3.12.15 | 2.5.4 | `%USERPROFILE%/miniconda3/envs/coursia-ml-training/python.exe` |
| `coursia-ml-training-py310` | 3.10.22 | 2.2.6 | `%USERPROFILE%/miniconda3/envs/coursia-ml-training-py310/python.exe` |
| `coursia-pymc` | 3.13.16 | 2.5.2 | `%USERPROFILE%/miniconda3/envs/mcp-jupyter/python.exe` |
| `ict-py313` | 3.13.18 | 2.5.4 | `%USERPROFILE%/miniconda3/envs/ict-py313/python.exe` |
| `ict-py39` | 3.9.23 | 1.26.4 | `%USERPROFILE%/miniconda3/envs/ict-py39/python.exe` |
| `mcp-jupyter-py313` | 3.13.16 | 2.5.2 | `%USERPROFILE%/miniconda3/envs/mcp-jupyter-py313/python.exe` |
| `py311-po2028` | 3.11.17 | 2.4.6 | `%USERPROFILE%\.venvs\py311-po2028\Scripts\python.exe` — **réparé le 05/11** (venv reconstruit hors `%TEMP%`, règle F ; tuple d'origine : venv cassé sous `%TEMP%`, numpy AttributeError) |
| `pymc-528` | 3.12.16 | 2.4.6 | `%USERPROFILE%/miniconda3/envs/pymc528/python.exe` |
| `pyphi` / `pyphi-iit` | 3.9.23 | 1.23.5 | `%USERPROFILE%/miniconda3/envs/pyphi/python.exe` |
| `python3` | 3.13.16 | **2.5.2** | `%USERPROFILE%/miniconda3/envs/mcp-jupyter/python.exe` |
| `python3-lean` | 3.13.16 | 2.5.2 | `%USERPROFILE%/miniconda3/envs/mcp-jupyter-py313/python.exe` |
| `python3-llm` | 3.13.16 | 2.5.2 | `%USERPROFILE%/miniconda3/envs/mcp-jupyter/python.exe` |
| `rust` | non-Python (evcxr) | - | `%USERPROFILE%/miniconda3/envs/mcp-jupyter/python.exe` (lanceur du pont evcxr) |
| `lean4-wsl` | **non mesurable au lancement** — `startup_error` (`RuntimeError`) | - | `wsl.exe` → `/home/jesse/.lean4-venv/bin/python3` = **3.14.4** (mesuré directement, **sans numpy**) |
| `lean4-wsl-perc` | **non mesurable au lancement** — `timeout` (étape `readiness`) | - | `wsl.exe --cd /home/jesse/perc19494` → même interpréteur **3.14.4** (sans numpy) |
| `python3-wsl` | **non mesurable au lancement** — `timeout` (étape `readiness`) | - | `wsl` → `/home/jesse/.venvs/lean/bin/python` = **3.12.15** (mesuré directement, **sans numpy**) |

**Canon de re-exécution po-2028** : `python3` → **(3.13.16, numpy 2.5.2)**, env `mcp-jupyter`.

**Ce que la re-mesure change, et pourquoi la date de la rangée porte l'information.** Le relevé du 05/11 donnait pour le même interpréteur `(3.13.16, numpy 2.2.6)` : le **Python n'a pas bougé, numpy a pris deux versions mineures** (2.2.6 → 2.5.2) en quatre semaines. Un tuple publié sans sa date de mesure se périme en silence — c'est la raison d'être du critère de fermeture de #24883, et non un détail de forme. Quatre noms sont apparus depuis (`ict-py313`, `ict-py39`, `mcp-jupyter-py313`, `python3-llm`, plus le pont `rust`).

**Le nom ne dénote pas l'environnement, dans les deux sens, sur ce siège.** Quatre noms — `python3`, `coursia-canonical`, `coursia-pymc`, `python3-llm` — résolvent **un seul** interpréteur (`envs/mcp-jupyter`). À l'inverse, `mcp-jupyter-py313` et `python3-lean` désignent un **autre** répertoire d'environnement pour un tuple **identique** au précédent, et trois couples de noms partagent le même Python avec un numpy différent : `3.9.23` porte `1.26.4` sous `ict-py39` mais `1.23.5` sous `pyphi`. Une consigne de re-exécution qui nomme le kernelspec ne dit donc rien du numpy obtenu, même à Python égal.

**Les trois kernelspecs WSL ne sont pas mesurables par lancement au budget de l'organe** — deux `timeout` à l'étape `readiness` et un `startup_error`, **identiques à 60 s et à 180 s** : ce n'est pas un budget trop court. WSL lui-même est sain (`wsl -l -v` → `Ubuntu Running 2`), `ipykernel 7.4.0` est présent dans les deux venvs, et l'interpréteur déclaré répond quand on l'invoque directement — c'est donc l'amorçage du noyau à travers `wsl.exe` qui échoue, pas l'environnement. **Cause non établie ici** : l'hypothèse la plus probable est le chemin du fichier de connexion (une forme Windows que la distribution ne peut pas ouvrir), les deux noyaux lean la contournant par un script d'enrobage (`/home/jesse/.lean4-kernel-wrapper.py`) que `python3-wsl` n'a pas. Les tuples publiés ci-dessus pour ces trois lignes viennent d'un appel direct de l'interpréteur déclaré, **pas** d'un lancement de noyau — ils disent l'environnement, pas la santé du noyau.

### MYIA-PO-2024 (re-mesuré 2026-12-16T07:24Z par `measure_kernels_runtime.py`, 37 kernelspecs ; relevé d'origine 2026-11-14T02:30Z, re-mesuré 2026-11-14T04:02Z après réparation des enregs morts — heure UTC, celle du commit `f9a38a6f878` qui porte la fermeture des 5 pointeurs morts ; l'heure portée avant était l'heure locale +01:00 suffixée `Z` — rangée d'origine : #24883, commentaire `6870260888`)

| Kernelspec | Python | numpy | Executable |
|---|---|---|---|
| `.net-csharp{,-r9,-r10,-r10-canon,-r11,-stdio}` / `.net-fsharp` / `.net-powershell` | non-Python (dotnet-interactive) | - | dotnet-interactive |
| `rust` (apparu après le 14/11) | non-Python (evcxr) | - | `%USERPROFILE%/.cargo/bin/evcxr_jupyter.exe` |
| `python3` / `python3-lean` / `mcp-jupyter` / `global-3.13` / `coursia-py313-argu` | 3.13.16 | 2.4.2 | `%USERPROFILE%/AppData/Local/Programs/Python/Python313/python.exe` |
| `py310-gpu` (apparu après le 14/11) | **3.13.16** | 2.4.2 | `D:/Dev/venvs/py310-gpu/Scripts/python.exe` — **le nom annonce 3.10, le noyau lance 3.13.16** |
| `audiogen-py310` (apparu après le 14/11) | 3.10.18 | 2.2.6 | `D:/Dev/CoursIA/.venvs/audiogen/Scripts/python.exe` — venv logé dans le checkout d'un **autre workspace** (`D:/Dev/CoursIA`), même classe que les pointeurs `search313` / `python313-tweety` d'ai-01 (voir « Résiduel de la classe » — **clos sur ai-01 le 2026-12-29**, les deux enregs de ce siège ayant été retirés) |
| `arviz110` / `coursia-arviz110` (apparus après le 14/11) | 3.13.16 | 2.5.5 | `D:/Dev/venvs/pymc6-arviz110/Scripts/python.exe` (deux noms, un exécutable) |
| `coursia-pymc632` (apparu après le 14/11) | 3.13.16 | 2.5.5 | `D:/Dev/venvs/pymc6/Scripts/python.exe` |
| `rl-grpo` (apparu après le 14/11) | 3.13.16 | 2.5.3 | `D:/Dev/venvs/rl-grpo/Scripts/python.exe` |
| `clipspy-31476` (apparu après le 14/11) | 3.13.16 | **absent** | `D:/Dev/venvs/clipspy-31476/Scripts/python.exe` — le noyau démarre, `import numpy` échoue (`numpy_status: absent`) |
| `py31315` | 3.13.16 | 2.5.4 | `%USERPROFILE%/.venvs/py31315/Scripts/python.exe` |
| `sheetsage2-gpu` | 3.13.16 | 2.5.3 | `D:/Dev/venvs/sheetsage2-gpu/Scripts/python.exe` |
| `ict-py313` | 3.13.7 | 2.5.4 | `D:/Dev/venvs/ict-py3137/Scripts/python.exe` |
| `coursia-ml-training` | 3.11.15 | 2.4.6 | `%USERPROFILE%/.conda/envs/coursia-ml-training/python.exe` |
| `coursia-drift` | 3.11.16 | 1.26.4 | `%USERPROFILE%/.conda/envs/coursia-drift/python.exe` |
| `python3119` | 3.11.9 | 2.4.6 | `%USERPROFILE%/AppData/Local/CoursIA/venvs/py3119/Scripts/python.exe` |
| `pyphi` / `pyphi-iit` | 3.9.23 | 1.26.4 | `%USERPROFILE%/.conda/envs/pyphi/python.exe` |
| `ict-py39` | 3.9.23 | 1.26.4 | `%USERPROFILE%/.conda/envs/ict-py39/python.exe` — **réparé le 14/11** : `pip install numpy==1.26.4` (restaure le pin déclaré, tuple d'origine 1.26.4 mesuré le 08/11) puis `pip install "antropy<0.2" "cryptography>=3.4,<44"` (les deux deps déclarées de `ict-series` qui manquaient) ; après réparation `numpy 1.26.4`, `import pyemd` OK, `import ict` OK, `pip check` → « No broken requirements found » — étapes et mesures d'origine : commentaire `6870260888` de #24883 |
| `cb09-ass` / `pymc311` | **RETIRÉ le 14/11** | - | 0 consommateur sur `main` → enreg retiré, `kernel.json` sauvegardé (`%APPDATA%\jupyter\kernels\_bak-20261114-deadargv\`) |
| `ft03-gpu` | 3.13.16 | 2.4.2 | `D:/Dev/venvs/ft03-gpu/Scripts/python.exe` — **reconstruit le 14/11** (torch 2.14.0+cu126 CUDA True, transformers 5.15.1, peft 0.20.0, datasets 5.0.1, pillow) ; **noyau lancé et dépendances importées** |
| `mert2-gpu` | 3.13.16 | 2.5.4 | `D:/Dev/venvs/mert2-gpu/Scripts/python.exe` — **reconstruit le 14/11** (torch 2.6.0+cu126, torchaudio 2.6.0+cu126, transformers 4.53.2, soundfile, scikit-learn, scipy) + `ipykernel` ; **noyau lancé et dépendances importées** |
| `difflogic-sl12` | 3.13.16 | 2.4.2 | `D:/Dev/venvs/difflogic-sl12/Scripts/python.exe` — **reconstruit le 14/11** ; **noyau lancé, `difflogic.LogicLayer` forward CUDA avec autograd vérifié** |
| `lean4-wsl` / `python3-wsl` / `python3-wsl-swipl` / `python3-sc16-concrete-wsl` | non-Python (wsl) au 14/11 ; **interpréteurs sondés le 16/12, voir ci-dessous** | - | `wsl.exe -d Ubuntu -- …` |

**Les quatre noyaux WSL, sondés le 16/12.** Le relevé du 14/11 les rangeait en « non-Python (wsl) » sans les lancer. Le 16/12, l'organe les lance (`--timeout 90`) : **aucun ne devient prêt** — `python3-wsl` et `python3-sc16-concrete-wsl` en `timeout` de readiness, `lean4-wsl` et `python3-wsl-swipl` en `startup_error`. Relancés seuls à `--timeout 240` (2026-12-16T07:32Z), ils rendent **les mêmes quatre statuts** : ce n'est pas une lenteur de démarrage. Les **interpréteurs** derrière eux répondent pourtant, appelés directement par `wsl -d Ubuntu -- <python> -c …` (la sonde de ce document) :

| Kernelspec | Interpréteur (WSL) | Python | numpy |
|---|---|---|---|
| `python3-wsl` | `~/.python3-wsl-venv/bin/python` | 3.12.3 | 2.5.2 |
| `python3-wsl-swipl` | enveloppe `sh` qui traduit le chemin du fichier de connexion Windows en `/mnt/<lecteur>/…` puis lance l'ipykernel du même venv `.python3-wsl-venv`, `PATH` préfixé par `~/.swipl-bin` | 3.12.3 | 2.5.2 |
| `python3-sc16-concrete-wsl` | `~/.sc16-fhe-venv/bin/python` | 3.12.3 | 1.26.4 |
| `lean4-wsl` | `~/.lean4-venv/bin/python3` (lien vers `/usr/bin/python3`) | 3.12.3 | **absent** (`ModuleNotFoundError`) |

Le défaut est donc au **lancement**, pas dans les envs. `python3-wsl` et `python3-sc16-concrete-wsl` passent `{connection_file}` tel quel, chemin Windows, à un processus Linux ; seule l'enveloppe swipl le traduit. C'est la cause probable du timeout, **non vérifiée** ici ; l'échec de l'enveloppe swipl elle-même reste à diagnostiquer.

**Canon de re-exécution po-2024** : `python3` → **(3.13.16, numpy 2.4.2)**, `%USERPROFILE%/AppData/Local/Programs/Python/Python313`.

**Re-mesure du 16/12 (32 jours après le relevé d'origine)** : `python scripts/notebook_tools/measure_kernels_runtime.py --timeout 90 --output <scratch>` rend **37 kernelspecs**, avec 24 `ok`, 9 `not_python`, 2 `startup_error` et 2 `timeout` (les quatre WSL). Elle établit cinq faits.

1. **Aucun tuple ne bouge.** Les enregs Python déjà présents le 14/11 rendent le même `(python, numpy)` et le même exécutable, canon compris ; les trois enregs reconstruits le 14/11 (`ft03-gpu`, `mert2-gpu`, `difflogic-sl12`) se lancent toujours.
2. **La dérive vient d'ajouts.** On compte 8 enregs de plus (29 → 37) : `arviz110`, `coursia-arviz110`, `coursia-pymc632`, `audiogen-py310`, `clipspy-31476`, `py310-gpu`, `rl-grpo` et `rust`. Aucun n'a été retiré ni repointé.
3. **Un nom ment sur sa version.** `py310-gpu` lance **3.13.16**. Un carnet qui choisirait ce noyau pour obtenir un 3.10 ne l'obtiendrait pas.
4. **Un enreg dépend d'un autre workspace.** `audiogen-py310` pointe dans le checkout `D:/Dev/CoursIA`. Le noyau vit tant que ce checkout garde son `.venvs/`.
5. **Un enreg démarre sans numpy.** C'est le cas de `clipspy-31476`. Ce n'est pas un défaut si son carnet n'importe pas numpy ; ce relevé ne l'a pas vérifié.

**Preuve d'exécution, pas seulement de lancement** — les cellules **3** (résolution d'env), **5** (construction du modèle aux dimensions du carnet) et **6** (forward réel) de `SL-12-DifferentiableLogicGateNetworks-Python` s'exécutent **sans erreur** dans l'enreg reconstruit : `difflogic : fork vendor chargé | Python 3.13.16 | PyTorch 2.14.0+cu126 | CUDA dispo : True | Execution : cpu (snapshot reproductible) | Graine : 42 | Algorithmes : deterministes`, puis `DEVICE : cpu | Implementation : python (pure PyTorch, reference CPU) | Modele difflogic : 96 000 parametres`, puis `Logits shape : (100, 10) (attendu : (100, 10)) | OK -- forward pass difflogic fonctionne`. C'est le **carnet lui-même** qui valide son env, pas une sonde exterior. (Cellules 8+ hors périmètre de cette preuve : téléchargement MNIST et campagne de 2 000 itérations.)

**Les 5 pointeurs morts de po-2024 sont refermés (14/11) : 0 pointeur mort subsiste** (29 enregs restants, tous résolus). Deux enregs **sans consommateur sur `main`** (`cb09-ass`, `pymc311`) ont été retirés, `kernel.json` sauvegardé avant retrait ; les trois autres (`ft03-gpu`, `mert2-gpu`, `difflogic-sl12`) ont été **reconstruits et repointés** — avec, pour chacun, la preuve du **lancement effectif du noyau** (pas seulement la réécriture du chemin).

**Classe #23997 re-attestée sur ce siège après les réparations (14/11 05:17Z)** — le prédicat de l'issue (aucun `argv[0]` sous un répertoire temporaire) est **distinct** de la classe des 5 pointeurs morts hors `%TEMP%` refermés ci-dessus, et il est **revérifié séparément** : `python scripts/notebook_tools/check_kernelspec_temp_paths.py --check-exists` rend `29 kernelspec(s) mesure(s), 1 racine(s) temporaire(s)` puis `CLEAN : aucun interpreteur sous un chemin temporaire` (rc 0) ; en JSON, `{"kernels": 29, "temp_roots": ["c:\\users\\jsboi\\appdata\\local\\temp"], "offenders": [], "verdict": "CLEAN"}` — **0 `argv[0]` sous `%TEMP%`** et **0 interpréteur absolu mort**. Les quatre enregs `wsl` (`lean4-wsl`, `python3-wsl`, `python3-wsl-swipl`, `python3-sc16-concrete-wsl`) portent `argv[0] = "wsl.exe"` : c'est une **commande nue** résolue par `PATH`, que l'organe exclut par construction (il ne mesure que les `argv[0]` **absolus**) — ce n'est donc pas un pointeur mort, et le signaler comme tel serait un faux positif.

**`difflogic` n'est PAS « GPU-only » pour la copie du dépôt — le fork vendored l'est.** Le paquet PyPI `difflogic` 0.1.0 déclare `CUDAExtension` inconditionnellement et importe `difflogic_cuda` sans garde : son installation exige un **CUDA Toolkit assorti au torch** (13.3 installé ici, mais les wheels torch cp313 existent en cu126/cu128/cu130 — **pas de cu133**), et son import échoue sans l'extension. La copie **vendored** `ML/ApprentissageSymbolique/vendor/difflogic/` corrige cela : `setup.py` ne construit `CUDAExtension` que si le **major** de `nvcc` égale celui de `torch.version.cuda`, et `difflogic.py` garde l'import de `difflogic_cuda` sous `try/except ImportError`. Conséquence mesurée : avec torch cu126 (major 12) face à nvcc 13.3 (major 13), **l'extension est sautée et l'implémentation `python` (PyTorch pur) est la seule disponible** — ce qui est exactement le mode du snapshot commité de `SL-12` (`IMPL = "python"`). Le carnet n'exige donc **ni CUDA Toolkit-matching ni GPU** pour sa ré-exécution ; réinstaller le **fork vendored** (et non le paquet PyPI) suffit. Le mismatch de **major** est le seul bloquant de compilation (`torch/utils/cpp_extension.py` : major différent → `RuntimeError`, minor différent → simple avertissement).

### MYIA-PO-2027 (mesuré 2026-11-17T10:45Z — rangée d'origine : #24883, commentaire `6945968196`)

> **Classe #23997 re-mesurée sur ce siège le 2026-12-30** : 40 enregs avant geste, **1 offender** (`sudoku15-numpyro`), **0** après le geste (40 enregs). Détail, geste et preuve d'exécution : « Réparation du 2026-12-30 » plus bas. La rangée ci-dessous reste le relevé daté du 17/11 : elle n'est pas re-mesurée par ce geste.

| Kernelspec | Python | numpy | Executable |
|---|---|---|---|
| `.net-csharp` / `.net-fsharp` / `.net-powershell` | non-Python (dotnet-interactive) | - | `dotnet` |
| `python3` / `coursia-venv-cu126` | 3.13.16 | **2.5.4** | `D:/dev/CoursIA/venv/Scripts/python.exe` |
| `py313` / `py313gpu` / `python3-lean` | 3.13.15 | 2.4.6 | `C:/Program Files/Python313/python.exe` |
| `pipecat-kokoro` | 3.13.16 | 2.5.4 | `D:/dev/CoursIA/.venvs/pipecat/Scripts/python.exe` |
| `coursia-ml-training` / `python3-coursia2` / `sw14-coursia16120` | 3.13.15 | 2.4.6 | `D:/dev/CoursIA-2/venv/Scripts/python.exe` |
| `coursia-pymc05` | 3.13.15 | 2.4.4 | `D:/dev/.venv-pymc05/Scripts/python.exe` |
| `coursia-pymc601` | 3.13.15 | 2.3.5 | `D:/dev/.venv-pymc601/Scripts/python.exe` |
| `adkcheck` | 3.11.16 | 2.4.6 | `%USERPROFILE%/miniconda3/envs/adkcheck/python.exe` |
| `pyphi-iit` | 3.9.25 | 1.26.4 | `%USERPROFILE%/miniconda3/envs/pyphi/python.exe` |
| `gametheory-wsl` | 3.11.16 | 2.4.6 | `~/venv-coursia/bin/python3.11` (WSL) |
| `python3-wsl` | 3.11.16 | 2.4.6 | `~/.lean4-venv/bin/python3.11` (WSL) |
| `rvc-wsl` | 3.10.21 | **1.23.5** | `~/miniconda3/envs/rvc/bin/python3.10` (WSL — plus vieux numpy du siège) |
| `lean4-wsl` / `lean4-wsl-conway` / `lean4-wsl-groth` / `lean4-wsl-groth16200` / `lean4-wsl-perc` / `lean4-wsl-torchlean` / `rust-wsl` | non-Python (wsl) | - | `wsl.exe` |
| `lean4` | **timeout readiness** (60 s) | - | `D:/dev/CoursIA/venv/Scripts/python.exe` — enreg vivante (carnets Lean Python-wrapped), noyau lent à signaler prêt ; statut mesuré tel quel |
| `rust` | **timeout readiness** (60 s) | - | `evcxr_jupyter.exe` — kernel Rust natif, compilation au démarrage ; statut mesuré tel quel |
| `torch2121` | **RETIREE le 17/11** | - | pointait sous `D:/dev/CoursIA/.tmp/torch2121_venv/` (répertoire scratch purgé par les nettoyages de session — classe #23997), **0 consommateur sur `main`** ; `kernel.json` sauvegardée (`%APPDATA%\jupyter\kernels\_bak-20261117-tmp-pointers\`) avant retrait |

**Canon de re-exécution po-2027** : `python3` → **(3.13.16, numpy 2.4.6)**, `D:/dev/CoursIA/venv` (venv du projet). Mesuré le 2027-01-01 (UTC) : `numpy-2.4.6.dist-info` daté du 2026-11-24, `numba` 0.66.0 qui exige `numpy<2.5,>=1.22` ; la valeur `numpy 2.5.4` portée jusqu'ici datait de la mesure de #27079 (2026-11-21), antérieure au changement du venv. L'arbitrage « rester en 2.4.6 avec numba 0.66.0 ou monter en 2.5.x avec une numba compatible » (#36394, point 1) n'est pas tranché : cette ligne porte la valeur mesurée, pas un état décidé.

Prédicat #23997 re-attesté après retrait : `check_kernelspec_temp_paths.py --check-exists` → `CLEAN : aucun interpreteur sous un chemin temporaire`.

**Réparation du 2026-12-30 — la classe est à 0 sur ce siège.** Mesure **avant** : 40 enregs, **1 offender** ; son enregistrement, relu par le même organe sur la `kernel.json` d'avant geste : `{"kernel": "sudoku15-numpyro", "reason": "REPO_TMP", "interpreter": "D:\\dev\\CoursIA\\.tmp\\venv-sudoku15\\Scripts\\python.exe", "exists": true}`, verdict `OFFENDERS` (rc 1). Le noyau a été enregistré **après** le relevé du 17/11 : il n'apparaît ni dans la table ci-dessus, ni dans le dossier #23997.

- **Geste dicté par l'usage, pas par la classe.** `git grep -l "sudoku15-numpyro" origin/main` → **aucun résultat** : aucun carnet ne déclare ce noyau, et le retrait semblait s'imposer (précédent `torch2121`). Mais le venv du projet — l'interpréteur de `python3` sur ce siège — n'a **ni `numpyro` ni `jax`** (`import numpyro` → `ModuleNotFoundError`), alors que deux carnets de `main` importent `numpyro` sous le noyau `python3` : `Probas/PyMC/PyMC-02-Gaussian-Mixtures-Python.ipynb` et `Sudoku/Sudoku-15-Infer-Python.ipynb`. Retirer le noyau aurait ôté la **seule** capacité numpyro du siège (règle H.2). Il est **repointé, pas retiré**.
- **Repointage** : le venv est copié vers un emplacement durable, `%USERPROFILE%\.venvs\sudoku15-numpyro` (`robocopy /E`, rc 1 = fichiers copiés) ; `argv[0]` de `%APPDATA%\jupyter\kernels\sudoku15-numpyro\kernel.json` passe de `D:\dev\CoursIA\.tmp\venv-sudoku15\Scripts\python.exe` à `%USERPROFILE%\.venvs\sudoku15-numpyro\Scripts\python.exe`. Sauvegarde d'avant mutation : `kernel.json.bak-repo-tmp-argv-20261230`, à côté du fichier. Le venv d'origine est **laissé en place** : rien n'est supprimé.
- **Preuve d'exécution** : noyau démarré **par son nom** (`jupyter_client.manager.start_new_kernel(kernel_name="sudoku15-numpyro")`), `sys.executable` → `%USERPROFILE%\.venvs\sudoku15-numpyro\Scripts\python.exe` ; `numpyro 0.20.0`, `jax 0.9.0.1`, `numpy 2.5.5`, Python 3.13.15, `status: ok`.
- Mesure **après** : même organe, route par défaut (`sys.executable -m jupyter kernelspec list --json`), lancé par l'interpréteur canon du siège `D:/dev/CoursIA/venv` → `{"kernels": 40, "offenders": [], "verdict": "CLEAN"}` (rc 0). Les deux entrées documentées de l'organe rendent le même verdict sur la même population (40 noms) : `--kernelspec-dir "%APPDATA%\jupyter\kernels"` et `--from-json` alimenté par `python -m jupyter_client.kernelspecapp list --json`.
- **Écart connu du siège, non réparé par ce geste** : le même organe lancé par le Python système (`C:\Program Files\Python313`, où `jupyter_client` 8.9.1 est en site utilisateur) rend `INCIDENT` (rc 2) — sa commande sous-jacente répond `Jupyter command 'jupyter-kernelspec' not found.` Le lanceur existe, dans `%APPDATA%\Python\Python313\Scripts`, qui n'est ni dans le `PATH` utilisateur persistant ni dans le `PATH` machine. Sur ce siège, lancer l'organe par le venv du projet.

**Canon de re-exécution po-2027, précision du 30/12** : `python3` ne porte pas `numpyro` sur ce siège ; les carnets qui l'importent y disposent du noyau `sudoku15-numpyro` (Python 3.13.15, numpy 2.5.5, numpyro 0.20.0, jax 0.9.0.1), démarré et sondé par son nom — leur ré-exécution complète sous ce noyau n'a pas été refaite par ce geste.

### MYIA-AI-01 (mesuré 2026-11-25T16:21Z, re-mesuré 2026-12-01T01:26Z — rangée d'origine : #24883, commentaire `7168022065`)

> **Classe #23997 re-mesurée sur ce siège le 2026-12-29** : 37 enregs avant geste, **3 offenders** (`c0407-flint`, `python313-tweety`, `search313`), **0** après les gestes (35 enregs). Détail, geste par geste et preuve d'exécution : « Réparation du 2026-12-29 » plus bas. La rangée ci-dessous reste le relevé daté du 25/11 / 01/12 : elle n'est pas re-mesurée par ce geste.

32 enregs enregistrés sur ce siège : **24 lancés et sondés** (`status: ok`), 4 non-Python, 4 en échec de démarrage.

| Kernelspec | Python | numpy | Executable |
|---|---|---|---|
| `.net-csharp` / `.net-fsharp` / `.net-powershell` | non-Python (dotnet) | - | `dotnet` |
| `rust` | non-Python (evcxr) | - | `%LOCALAPPDATA%/rust-seat/evcxr-gnullvm/bin/evcxr_jupyter.exe` |
| `python3` / `python3-lean` / `coursia-py313` / `coursia-py313-argu` | 3.13.16 | 2.5.3 | `%USERPROFILE%/miniconda3/envs/coursia-py313/python.exe` |
| `coursia-genai-audio` / `python3-coursia2` | 3.13.16 | 2.5.3 | `%USERPROFILE%/miniconda3/envs/coursia-genai-audio/python.exe` |
| `coursia-voi-py313` | 3.13.16 | 2.5.3 | `%USERPROFILE%/miniconda3/envs/coursia-voi-py313/python.exe` |
| `ict-py313` | 3.13.16 | 2.5.3 | `%USERPROFILE%/miniconda3/envs/ict313/python.exe` |
| `coursia-genai-video` | 3.12.13 | 2.5.2 | `%USERPROFILE%/miniconda3/envs/coursia-genai-video/python.exe` |
| `coursia-sae` | 3.12.13 | 2.5.2 | `%USERPROFILE%/miniconda3/envs/coursia-sae/python.exe` |
| `coursia-ml-training` | 3.11.15 | 2.4.3 | `%USERPROFILE%/miniconda3/envs/coursia-ml-training/python.exe` |
| `python3-sl13b-pinned` | 3.13.16 | 2.4.4 | `%USERPROFILE%/miniconda3/envs/coursia-sl13b-pinned/Scripts/python.exe` |
| `audiocraft-musicgen` | 3.10.22 | 1.26.4 | `%USERPROFILE%/miniconda3/envs/audiocraft-musicgen/python.exe` |
| `gsplat310` | 3.10.22 | 1.26.4 | `%USERPROFILE%/miniconda3/envs/gsplat310/python.exe` |
| `epita_symbolic_ai` | 3.10.18 | 2.2.6 | `%USERPROFILE%/.conda/envs/epita_symbolic_ai/python.exe` |
| `pyphi` | 3.9.25 | 1.25.0 | `%USERPROFILE%/miniconda3/envs/pyphi/python.exe` |
| `smartcontracts-win` | 3.13.18 | **numpy absent** | `%USERPROFILE%/miniconda3/envs/smartcontracts/python.exe` |
| `coursia-ds-agents` | 3.13.18 | 2.5.5 | `%USERPROFILE%/miniconda3/envs/coursia-ds-agents/python.exe` — **enreg nouveau** (absent du relevé du 25/11) |
| `coursia-maf` | 3.13.18 | **numpy absent** | `%USERPROFILE%/miniconda3/envs/coursia-maf/python.exe` — **enreg ajouté hors sonde** (mesure directe de l'interpréteur, 2026-12-23) : environnement **dédié** à Microsoft Agent Framework (`agent-framework-core` 1.26.0, `agent-framework-openai` 1.18.2, `mcp` 2.2.0, `pydantic` 2.14.4). Il est **dédié** parce que `semantic-kernel` exige `mcp>=1.26.0,<2.0` et `agent-framework-core` exige `mcp>=2.2.0,<3` (via son extra `all`) : les deux moteurs ne tiennent pas dans un même environnement conda. Les carnets [AgentFramework-08-MCP-Python](../../MyIA.AI.Notebooks/GenAI/AgentFramework/AgentFramework-08-MCP-Python.ipynb) le portent ; le nom d'affichage du kernel est **CoursIA MAF**. |
| `python3-wsl` | 3.12.3 | 2.4.6 | `wsl.exe` → `~/.lean4-venv/bin/python3` (Ubuntu) |
| `leandojo-v2` | 3.12.3 | 2.5.3 | `wsl.exe` → `~/venvs/leandojo-v2/bin/python` (Ubuntu) |
| `lean4` / `lean4-wsl` / `smartcontracts` | **démarrage en échec** (RuntimeError) | - | `wsl.exe` → wrapper WSL — statut mesuré tel quel |
| `.net-csharp-test-712001` | **démarrage en échec** (RuntimeError) | - | `%LOCALAPPDATA%/Temp/dotnet-tools-test/dotnet-interactive.exe` — classe #23997 — **retiré le 2026-12-04** (déplacé, `kernel.json` préservée) |
| `py313-mpl310` | 3.13.16 | 2.5.4 | `%USERPROFILE%/.venvs/mpl310-py313/Scripts/python.exe` — **repointé le 2026-12-04** (hors classe #23997) |
| `python3-mpl310` | 3.12.13 | 2.5.4 | `%USERPROFILE%/.venvs/mpl310-py312/Scripts/python.exe` — **repointé le 2026-12-04** (hors classe #23997) |
| `search313` | 3.13.16 | 2.5.4 | `D:/CoursIA/.tmp/venv-search313/Scripts/python.exe` — classe #23997 — **retiré le 2026-12-29** (interprèteur **déjà absent** au moment du geste, 0 consommateur dans le dépôt ; `kernel.json` déplacée vers `%APPDATA%/jupyter/kernels-retired/search313.retired-20261229/`, rien supprimé) |
| `python313-tweety` | 3.13.16 | **numpy absent** | `D:/CoursIA/.tmp/venv-tweety313/Scripts/python.exe` — classe #23997 — **retiré le 2026-12-29** (l'environnement ne contenait **ni tweety ni numpy** — le nom promettait un package absent, donc aucun carnet ne pouvait s'en servir ; 0 consommateur dans le dépôt ; `kernel.json` déplacée vers `%APPDATA%/jupyter/kernels-retired/python313-tweety.retired-20261229/`) |
| `c0407-flint` | 3.14.3 | **numpy absent** | `%USERPROFILE%/.venvs/flint314/Scripts/python.exe` — **repointé le 2026-12-29** (hors classe #23997) : venv durable créé depuis `C:\Python314` (3.14.3) avec `python-flint 0.9.0` + `ipykernel 7.4.0` ; l'ancien `argv[0]` (`D:/CoursIA/.tmp/c0407/scratch/venv-flint/…`) était **le seul** de ce siège qui importait `flint` — le retirer aurait coûté la capacité. Ce venv **n'est pas** le `.tmp` d'un autre workspace : le kernelspec est dans la config Jupyter **utilisateur** de ce siège, et son pointeur visait un scratch d'un checkout tiers |

**Re-mesure du 2026-12-01T01:26Z** (sonde relancée, 32 enregs) : la rangée est **stable** — les **23 tuples** du relevé du 25/11 sont tous **inchangés** (comparaison ligne à ligne du JSON de la sonde), les 4 non-Python et les 4 échecs de démarrage sont les mêmes, et **un enreg s'est ajouté** : `coursia-ds-agents` (3.13.18, numpy 2.5.5). La seule variation du relevé est donc **un enreg de plus**, pas un tuple qui bouge : un environnement a été installé sur ce siège entre les deux mesures, et aucun canon de re-exécution n'a bougé avec lui.

```bash
python scripts/notebook_tools/measure_kernels_runtime.py --timeout 60 --output <fichier hors dépôt>
```

**Canon de re-exécution ai-01** : `python3` → **(3.13.16, numpy 2.5.3)**, env `%USERPROFILE%/miniconda3/envs/coursia-py313`.

**Classe #23997 — première attestation sur ce siège (25/11), re-attestée le 01/12, réparée le 2026-12-04** : `python scripts/notebook_tools/check_kernelspec_temp_paths.py --check-exists` rendait `32 kernelspec(s) mesure(s), 1 racine(s) temporaire(s)` (le 25/11, il rendait `31`) puis **« 5 kernelspec(s) a reprendre »** — **la liste n'a pas bougé** entre le 25/11 et le 01/12 :

| Classe de l'organe | Kernelspec | `argv[0]` |
|---|---|---|
| `TEMP_ROOT` | `.net-csharp-test-712001` | `%LOCALAPPDATA%/Temp/dotnet-tools-test/dotnet-interactive.exe` |
| `REPO_TMP` | `py313-mpl310` | `D:/CoursIA-2/.tmp/venv-py313-mpl310/Scripts/python.exe` |
| `REPO_TMP` | `python3-mpl310` | `D:/CoursIA-2/.tmp/venv-mpl310/Scripts/python.exe` |
| `REPO_TMP` | `python313-tweety` | `D:/CoursIA/.tmp/venv-tweety313/Scripts/python.exe` |
| `REPO_TMP` | `search313` | `D:/CoursIA/.tmp/venv-search313/Scripts/python.exe` |

Les cinq interpréteurs **existaient encore** (l'organe les classe `present`) : ils n'étaient pas morts, ils étaient **éphémères** — et 4 d'entre eux pointaient dans le `.tmp` d'un **checkout** (`D:/CoursIA-2/.tmp`, `D:/CoursIA/.tmp`), que les nettoyages de session purgent : c'est exactement le mécanisme qui a tué `torch2121` sur po-2027. La classe #23997 ne se limite donc pas à `%TEMP%` — **un `.tmp` de dépôt est la même famille de pointeur**.

**Réparation du 2026-12-04 — le geste a été dicté par l'usage, pas par la classe.** Mesuré : `git grep -l -F "<nom>" origin/main -- '*.ipynb'` → **0 carnet** pour chacun des 5 (aucun `metadata.kernelspec.name` ne les porte). Le retrait aurait donc été possible comme `torch2121` sur po-2027 — mais **« pas de consommateur dans le dépôt » ne veut pas dire « sans usage »** : deux de ces enregs sont l'**environnement d'exécution nommé dans la commande de re-exécution** de la PR #25649 (mergée le 2026-11-11 ; `--kernel py313-mpl310` / `--kernel python3-mpl310`). C'est ce couple — Python 3.13.16 / 3.12.13, numpy 2.5.4, **matplotlib 3.10.3** — qui régénère les images de `MyIA.AI.Notebooks/GenAI/Image/05-History/Image-05-0-Generateurs-Symboliques-Python.ipynb` **pixel-identiquement** à celles de la base (différence maximale **0,0** sur les 7 images), alors que le matplotlib **3.11.2** du même siège rend des images **divergentes** (dimensions 418×427 contre 421×426, pixel maximal 255). Les supprimer aurait cassé une re-exécution **dont la preuve est mesurée**. Le geste retenu distingue donc les trois cas :

| Kernelspec | Usage réel | Geste (réversible) |
|---|---|---|
| `py313-mpl310` | tuple (3.13.16, numpy 2.5.4, matplotlib 3.10.3) **utilisé** | venv **copié** vers `%USERPROFILE%/.venvs/mpl310-py313/`, `argv[0]` **repointé** ; ancien `kernel.json` sauvegardée à côté |
| `python3-mpl310` | tuple (3.12.13, numpy 2.5.4, matplotlib 3.10.3) **utilisé** | venv **copié** vers `%USERPROFILE%/.venvs/mpl310-py312/`, `argv[0]` **repointé** ; ancien `kernel.json` sauvegardée à côté |
| `.net-csharp-test-712001` | interpréteur **mort** (`dotnet-tools-test/` n'existe plus) et démarrage en échec | kernelspec **déplacé** vers `%APPDATA%/jupyter/kernels-retired/.net-csharp-test-712001.retired-20261204/` — `kernel.json` préservée, rien supprimé |

Les deux venvs durables sont des **copies** (`cp -a`) des venvs éphémères : les sources `.tmp` sont laissées en place. Les deux enregs repointés ont été **relancés et sondés** après le geste (`measure_kernels_runtime.py`) : `status: ok`, `numpy_status: ok`, `executable` = le nouveau chemin durable, python 3.13.16 / 3.12.13, numpy 2.5.4.

**Mesure après réparation (2026-12-04)** : `check_kernelspec_temp_paths.py --check-exists --json` → `{"kernels": 31, "offenders": [{"kernel": "python313-tweety", "reason": "REPO_TMP", "interpreter": "D:\\CoursIA\\.tmp\\venv-tweety313\\Scripts\\python.exe", "exists": true}, {"kernel": "search313", "reason": "REPO_TMP", "interpreter": "D:\\CoursIA\\.tmp\\venv-search313\\Scripts\\python.exe", "exists": true}], "verdict": "OFFENDERS"}` — **la classe passe de 5 à 2 sur ce siège**. Les deux survivants pointent dans le checkout **d'un autre workspace** (`D:/CoursIA`), où ils servent un travail hors dépôt : ce retrait relève du propriétaire de ce checkout, pas de cette rangée. **Résiduel nommé**, pas une réparation opportuniste — et le retrait n'y serait pas un geste neutre : `search313` est le noyau Python 3.13 que ce siège utilisait, et il embarque matplotlib **3.11.2**, la version qui produit des images **divergentes** de la base (cf. la preuve de la PR #25649 citée plus haut). Un de ces enregs porte donc un **écart de version mesuré**, pas seulement un chemin fragile.

**Réparation du 2026-12-29 — la classe est à 0 sur ce siège.** Mesure **avant** : `check_kernelspec_temp_paths.py --check-exists --json` → `{"kernels": 37, "offenders": [{"kernel": "c0407-flint", "reason": "REPO_TMP", "interpreter": "D:\\CoursIA\\.tmp\\c0407\\scratch\\venv-flint\\Scripts\\python.exe", "exists": true}, {"kernel": "python313-tweety", "reason": "REPO_TMP", "interpreter": "D:\\CoursIA\\.tmp\\venv-tweety313\\Scripts\\python.exe", "exists": true}, {"kernel": "search313", "reason": "REPO_TMP", "interpreter": "D:\\CoursIA\\.tmp\\venv-search313\\Scripts\\python.exe", "exists": false}], "verdict": "OFFENDERS"}` — **trois** offenders, dont `c0407-flint`, **absent du dossier #23997 et de cette rangée** (le relevé du 04/12 s'arrêtait à deux survivants ; l'identification du troisième vient de la mesure, pas d'une hypothèse sur sa date de création). Le geste a été dicté par l'**usage**, comme le 04/12, et non par le nom de l'enreg :

| Kernelspec | Usage réel (mesuré) | Geste (réversible) |
|---|---|---|
| `search313` | interpréteur **absent** (venv `.tmp` purgé) : noyau **mort** avant le geste ; 0 carnet du dépôt ne déclare ce nom | kernelspec **déplacé** vers `%APPDATA%/jupyter/kernels-retired/search313.retired-20261229/` — `kernel.json` préservée, rien supprimé |
| `python313-tweety` | l'env ne contenait **ni tweety ni numpy** (`pip list` sur l'interprète) : le nom promettait un package que le noyau ne pouvait pas importer ; 0 carnet du dépôt ne déclare ce nom | kernelspec **déplacé** vers `%APPDATA%/jupyter/kernels-retired/python313-tweety.retired-20261229/` — `kernel.json` préservée |
| `c0407-flint` | **seul** noyau de ce siège qui importe `flint` (l'env portait `python-flint 0.9.0`) : le retirer aurait **coûté la capacité** | venv **durable créé** dans `%USERPROFILE%/.venvs/flint314` depuis `C:\Python314` (3.14.3, la base du même env éphémère) avec `python-flint 0.9.0` + `ipykernel 7.4.0` ; `argv[0]` **repointé**, `kernel.json.bak-20261229` conservée à côté |

Le retrait des deux premiers ne coûte **aucune** capability mesurée : le Python 3.13 de ce siège reste disponible par `python3` / `coursia-py313` (3.13.16, numpy 2.5.3, matplotlib 3.11.2) — donc l'**écart de version documenté** plus haut (matplotlib 3.11.2, images divergentes de la base) reste **inchangé**, ni corrigé ni aggravé. Le repointage du troisième est **exécuté, pas seulement écrit** : le noyau `c0407-flint` a été **démarré** (via `jupyter_client`) et a rendu `from flint import fmpq, arb` → `1/3` et `1024.00000000000`.

Mesure **après** : `{"kernels": 35, "offenders": [], "verdict": "CLEAN"}` (rc 0) — **la classe #23997 passe de 3 à 0 sur ce siège**. Les venv éphémères eux-mêmes sont **laissés en place** : ils vivent dans le checkout d'un autre workspace (`D:/CoursIA/.tmp`), qui n'est pas le périmètre de ce siège — seul l'**enregistrement** dans la config Jupyter utilisateur de ce siège a été modifié.

**Caveat de mesure (relevé sur po-2025 le 2026-12-04)** : le mode **par défaut** de l'organe ne regarde que la racine temporaire — il rend `CLEAN` sur un siège où deux interpréteurs sont morts. « 0 offender » au mode par défaut ne vaut donc que pour `%TEMP%`, **pas pour l'existence de l'interpréteur**. Toute attestation qui conclut à 0 doit citer le mode qui l'a produite ; ici c'est `--check-exists`.

**Les enregs en échec de démarrage** (`lean4`, `lean4-wsl`, `smartcontracts` — plus `.net-csharp-test-712001`, retiré le 2026-12-04) sont **mesurés tels quels, pas interprétés**. Une vérification complémentaire bornee : l'interpréteur du wrapper `lean4` répond (`~/.lean4-venv/bin/python3` → 3.12.3 / numpy 2.4.6) et le wrapper **compile** (`py_compile` rc 0) — l'échec n'est donc pas un interpréteur absent ; il est dans la trajectoire de lancement du wrapper (outil Lean épinglé `repl-<tag>`), **hypothèse à instruire**, hors de cette rangée.

### Noyaux d'environnement mesurés sur `po-2026` (2026-12-06, #30854)

Le relevé complet #24883 de ce siège est désormais **publié** : rangée `MYIA-PO-2026` ci-dessous (mesurée le 2026-12-22T19:54:53Z). Les deux noyaux d'environnement mesurés le 2026-12-06 pour trancher les deux décisions de #30854 restent publiés ici pour que la table des familles de `scripts/notebook_tools/inventory_notebook_names.py` s'appuie sur une source écrite, et non sur une supposition ; la rangée complète rend les **mêmes deux tuples** (aucune dérive entre le 06/12 et le 22/12).

| Kernelspec | Python | numpy | Paquets mesurés | Executable | Carnets servis |
|---|---|---|---|---|---|
| `arviz110` | 3.13.13 | 2.5.5 | arviz 1.1.0, pymc 6.3.1, matplotlib 3.10.9, scipy 1.18.1 | `D:\Dev\venv-arviz110-py313\Scripts\python.exe` | DecPyMC-07, 07b, 07c |
| `ml313-cuda` | 3.13.13 | 2.3.4 | torch 2.11.0+cu128, CUDA sur RTX 3080 Ti | `%LOCALAPPDATA%\Programs\Python\Python313\python.exe` | ICT-38-SLens-SelfLocation |

Les deux noyaux ont produit les sorties committées de ces carnets le 2026-12-06 (ré-exécution Papermill 2.7.0, `--cwd` du dossier du carnet ; ICT-38 rend `device : cuda`). Le nom `arviz110` désigne l'arviz 1.1.0 et ne dit pas le Python, comme `py313gpu` sur po-2027 ne dit pas le venv ; c'est pourquoi la rangée publie le tuple mesuré, jamais le nom seul. Le venv Python 3.13 a été choisi pour cette raison : les trois carnets déclaraient déjà 3.13 avant la publication, et les ré-exécuter sur un interpréteur 3.12 aurait été un changement de majeur.mineur, que la garde de dérive de noyau (`check_kernel_drift.py`) refuse — à juste titre, puisque `repr()` des flottants peut alors changer.

**Portée du mot « mesuré »** : les tuples de ce tableau sont un relevé daté de l'environnement du noyau ; ils ne sont pas nécessairement tous imprimés dans la sortie de chaque carnet. `DecPyMC-07b` et `DecPyMC-07c` affichent PyMC et ArviZ, tandis qu'ICT-38 affichait seulement `device : cuda` avant le changement de cette issue. ICT-38 affichera désormais Python, NumPy, PyTorch, CUDA et le nom du GPU dans ses sorties exécutées. Le tableau reste la preuve du relevé d'environnement complet ; une cellule ne prétend pas émettre les versions de paquets qu'elle n'affiche pas.

Pour un carnet sans jumeau, `scripts/notebook_tools/check_execution_signature.py --stamp <carnet> --reason "..."` écrit une attestation autonome dans `metadata.execution_signature` : noyau, horodatage normalisé en UTC `YYYY-MM-DDTHH:MM:SSZ`, empreinte SHA-256 de **toutes** les cellules code (source, rang et état d'exécution) et empreinte des sorties, plus la raison fournie par l'appelant. Modifier le source d'une cellule non exécutée périme donc l'attestation, au même titre qu'une cellule exécutée. L'horodatage accepte les fractions de seconde et les décalages explicites (`Z`, `+00:00`, `+02:00`) ; un horodatage illisible ou **sans fuseau** est rejeté — `--executed-at` fournit l'instant quand la métadonnée Papermill manque. Le contrôle `--notebook <carnet> --require-signature` détecte ensuite les sorties modifiées, même si le code n'a pas changé. Les versions d'outillage consignées sont celles de l'outillage **.NET** de la machine de tamponnage (`dotnet_tool_versions`) ; elles ne décrivent pas l'environnement d'un noyau Python, ne prétendent pas être le producteur de ses sorties, et ne sont mesurées que pour un carnet à noyau .NET. Les signatures schéma 1 (sans raison) restent vérifiables avec l'empreinte historique, qui ne couvre que les cellules exécutées. Cette empreinte constate une égalité de contenu ; elle ne constitue ni une signature cryptographique ni une preuve indépendante que la raison déclarée est vraie.

### MYIA-PO-2026 (mesuré 2026-12-22T19:54:53Z par `measure_kernels_runtime.py --timeout 90` ; rangée d'origine de ce siège pour le relevé #24883 — les deux noyaux mesurés le 2026-12-06 pour #30854 sont conservés ci-dessus, cette rangée les remplace par la mesure du jour)

29 kernelspecs enregistrés : **19 lancés et sondés** (`status: ok`, tous `numpy_status: ok`), **6 non-Python**, **4 non prêts au budget de l'organe** (3 `timeout` de readiness, 1 `startup_error` — les quatre noyaux WSL, sondés séparément ci-dessous). La sortie JSON de la sonde porte `machine: myia-po-2026` et `measured_at_utc: 2026-12-22T19:54:53Z` ; **aucun kernelspec n'a été renommé, repointé, réparé ni retiré** pour cette rangée (consigne de la fiche du 22/12).

| Kernelspec | Python | numpy | Executable (`argv[0]` déclaré) |
|---|---|---|---|
| `.net-csharp` / `.net-fsharp` / `.net-powershell` / `dotnet-csharp-lh` / `dotnet-csharp-run` | non-Python (dotnet-interactive, 5 enregs) | - | `dotnet` |
| `rust` | non-Python (evcxr) | - | `%USERPROFILE%\.cargo\bin\evcxr_jupyter.exe` |
| `python3` / `python3-lean` / `python313` / `coursia-ml-training` / `ml313-cuda` / `py313-analyse` | **3.13.13** | **2.3.4** | `%LOCALAPPDATA%\Programs\Python\Python313\python.exe` — **six noms, un seul interpréteur** |
| `arviz110` | 3.13.13 | **2.5.5** | `D:\Dev\venv-arviz110-py313\Scripts\python.exe` — même Python que le canon, **autre numpy** |
| `sw11-py313` | 3.13.13 | 2.5.5 | `D:\Dev\venv-semanticweb-py313\Scripts\python.exe` |
| `coursia-smartcontracts-py313` | 3.13.13 | 2.5.5 | `D:\Dev\CoursIA-32317\.tmp\sc-smartcontracts-py313\Scripts\python.exe` — **classe #23997 : interpréteur sous le `.tmp` d'un worktree**, voir l'attestation ci-dessous |
| `coursia-argumentanalysis` | **3.13.16** | 2.5.5 | `%USERPROFILE%\miniconda3\envs\coursia-argumentanalysis\python.exe` |
| `smartcontracts` | **3.11.9** | 2.2.6 | `%LOCALAPPDATA%\Programs\Python\Python311\python.exe` — le Python global 3.11 du siège (sur ai-01, le même nom `smartcontracts` est un noyau WSL en échec de démarrage) |
| `difflogic-sl12` / `ml310-cuda` / `py310-gpu` / `py310-onto` | **3.10.19** | 2.2.6 | `%USERPROFILE%\miniconda3\envs\mcp-jupyter-py310\python.exe` — quatre noms, un seul interpréteur : les deux noms qui annoncent `cuda` ou `gpu` rendent le même tuple que `difflogic-sl12`, qui n'annonce ni l'un ni l'autre |
| `pymc-arviz11` | 3.12.14 | 2.5.3 | `%USERPROFILE%\miniconda3\envs\pymc-arviz11\python.exe` — même nom de famille que `arviz110`, **autre Python et autre numpy** |
| `pyphi39` | 3.9.25 | 1.26.4 | `%USERPROFILE%\miniconda3\envs\pyphi39\python.exe` |
| `audiocraft-env` / `coursia-sae` | 3.11.16 | 2.4.6 | `%USERPROFILE%\miniconda3\envs\audiocraft-env\python.exe` et `…\envs\coursia-sae\python.exe` — **deux environnements distincts, un tuple identique** |
| `lean4` / `lean4-wsl` / `gametheory-wsl` / `python3-wsl` | **non prêts au lancement** — voir le tableau WSL | - | `wsl.exe -d Ubuntu -- …` |

**Canon de re-exécution po-2026** : `python3` → **(3.13.13, numpy 2.3.4)**, `%LOCALAPPDATA%\Programs\Python\Python313\python.exe` (Python global 3.13 du siège, partagé par six enregs). Ce n'est **ni** le tuple d'ai-01 (3.13.16 / 2.5.3), **ni** celui de po-2023 ou de po-2028 (3.13.16 / 2.5.2 tous deux), **ni** celui de po-2024 (3.13.16 / 2.4.2), **ni** celui de po-2027 (3.13.16 / 2.5.4) : **le même nom `python3` désigne cinq tuples différents sur six sièges** (seuls po-2023 et po-2028 le partagent), et ce siège est le seul des six dont le Python du canon est un **3.13.13**.

**Les deux noyaux de #30854 n'ont pas bougé de tuple.** Le relevé du 2026-12-06 donnait `arviz110` = (3.13.13, 2.5.5) et `ml313-cuda` = (3.13.13, 2.3.4) : la mesure du 22/12 rend **les mêmes valeurs**, aux mêmes exécutables. `ml313-cuda` n'est donc pas un environnement à part : c'est un **sixième nom** du Python global 3.13.13, dont `coursia-ml-training`, `py313-analyse` et `python313` sont d'autres noms et le nom `ml313-cuda` ne dit pas le numpy (2.3.4 ici, **2.5.5** sous `arviz110`, même Python) ; pour le GPU, la mesure du 06/12 figure ci-dessus et n'a pas été rejouée aujourd'hui.

**Les quatre noyaux WSL ne deviennent pas prêts au budget de l'organe** — `lean4` et `lean4-wsl` (wrapper Python `.lean4-kernel-wrapper-FINAL.py` / `.lean4-kernel-wrapper.py`), `gametheory-wsl` (wrapper bash), `python3-wsl` (wrapper bash) : 3 `timeout` de readiness et 1 `startup_error`, à `--timeout 90`. **L'interpréteur n'est pas en cause** : `wsl -l -v` rend `Ubuntu Running 2`, et les **interpréteurs** derrière chaque wrapper répondent quand on les appelle directement. L'échec est donc dans la **trajectoire de lancement du noyau** à travers `wsl.exe` ; un délai plus long que 90 s n'a **pas** été essayé sur ce siège. Tuples mesurés **par appel direct** de l'interpréteur déclaré (ce n'est pas un lancement de noyau ; ces valeurs disent l'environnement, pas la santé du noyau) :

| Kernelspec | Statut au lancement (90 s) | Interpréteur exécuté par le wrapper | Python | numpy |
|---|---|---|---|---|
| `lean4` | `timeout` (readiness) | `/home/jesse/.lean4-venv/bin/python3` | 3.12.3 | **absent** (`ModuleNotFoundError`) |
| `lean4-wsl` | `startup_error` (RuntimeError) | `/home/jesse/.lean4-venv/bin/python3` | 3.12.3 | **absent** (même interpréteur) |
| `gametheory-wsl` | `timeout` (readiness) | `/home/jesse/.gametheory-venv/bin/python3` | 3.12.3 | 2.4.1 |
| `python3-wsl` | `timeout` (readiness) | `/usr/bin/python3` (via `.python3-wsl-wrapper.sh`) | 3.12.3 | 2.4.4 |

**Où s'arrête le lancement, mesuré sur le journal du wrapper.** Les deux wrappers bash **reconstruisent et traduisent** le chemin du fichier de connexion (`wslpath -u`, puis copie sur ext4 pour `.python3-wsl-wrapper.sh`) : le journal `/tmp/python3-wsl-kernel.log` du lancement fait par la sonde porte, dans l'ordre, `Args: -f C:UsersjsboiAppDataLocalTemp…json`, `Native ext4 copy: /tmp/kconn-…json`, `Final args: -f /tmp/kconn-…json`, `Launching ipykernel...`. Le noyau est donc **lancé du côté Linux avec le bon fichier de connexion** ; il ne signale pas « prêt » côté Windows dans le délai. La piste « chemin Windows passé tel quel à un processus Linux », laissée ouverte par la rangée po-2024 du 16/12, **ne tient pas** pour ces deux noyaux. **Cause non établie ici** (à instruire hors de cette rangée : côtés heartbeat et ports du fichier de connexion, trajectoire des deux wrappers Python de Lean).

**Classe #23997 sur ce siège, re-attestée le 2026-12-22 en mode `--check-exists`** (le mode par défaut ne mesure que `%TEMP%` ; le mode cité ici ajoute les pointeurs hors racine et les interpréteurs absents) : `check_kernelspec_temp_paths.py --check-exists --json` rend `{"kernels": 29, "temp_roots": ["…\\appdata\\local\\temp"], "offenders": [{"kernel": "coursia-smartcontracts-py313", "reason": "REPO_TMP", "interpreter": "D:\\Dev\\CoursIA-32317\\.tmp\\sc-smartcontracts-py313\\Scripts\\python.exe", "exists": true}], "verdict": "OFFENDERS"}`. Le siège était **CLEAN au 2026-12-04** (26 kernelspecs, 0 offender, après retrait de `venv18331` — [attestation de #23997](https://github.com/jsboige/CoursIA/issues/23997#issuecomment-7415689553)) : l'offender actuel est donc **apparu depuis**, et le compte des enregs est passé de 26 à **29**. Le venv incriminé vit dans le `.tmp` d'un **worktree** (`CoursIA-32317`), que le nettoyage d'un cycle peut retirer. Il est **existant et sain** aujourd'hui (le noyau lance et rend 3.13.13 / numpy 2.5.5) : c'est une **fragilité de chemin**, pas un pointeur mort. La fiche de ce grain interdit de renommer ou réparer un kernelspec : le repointage vers un venv durable est consigné comme **résiduel nommé**, à traiter dans #23997.

### MYIA-PO-2025 (mesuré 2026-12-31T18:40:59Z par `measure_kernels_runtime.py --timeout 90` ; rangée d'origine de ce siège pour le relevé #24883 — dernier siège du cluster à publier sa rangée)

50 kernelspecs enregistrés : **35 lancés et sondés** (`status: ok`, dont **3 sans numpy**), **13 non-Python**, **2 en échec de démarrage** (`startup_error`, `RuntimeError` — `lean4` et `lean4-wsl`). La sortie JSON de la sonde porte `machine: myia-po-2025` et `measured_at_utc: 2026-12-31T18:40:59Z` ; cet horodatage est pris **après le dernier noyau** : c'est la fin du balayage. **Aucun kernelspec n'a été renommé, repointé, réparé ni retiré** pour cette rangée.

| Kernelspec | Python | numpy | Executable (`argv[0]` déclaré) |
|---|---|---|---|
| `.net-csharp` / `.net-fsharp` / `.net-powershell` | non-Python (dotnet-interactive, 3 enregs) | - | `dotnet` |
| `.net-csharp-r11` / `.net-csharp-r11b` / `.net-csharp-r11c` / `.net-csharp-r11d` / `.net-csharp-r11e` / `.net-csharp-x1` / `mesure-net11` / `net-x1` | non-Python (dotnet-interactive, 8 enregs) | - | `%USERPROFILE%\.dotnet\tools\dotnet-interactive.exe` |
| `rust` | non-Python (evcxr) | - | `%USERPROFILE%\.cargo\bin\evcxr_jupyter.exe` |
| `python3` / `global-3.13` / `sui-python-31358` | **3.13.14** | **2.5.2** | `%LOCALAPPDATA%\Microsoft\WindowsApps\PythonSoftwareFoundation.Python.3.13_qbz5n2kfra8p0\python.exe` — **trois noms, un seul interpréteur** |
| `conda-torch` / `ft02-gpu` / `miniconda3-base` / `smartcontracts` | 3.13.12 | 2.5.2 | `%USERPROFILE%\miniconda3\python.exe` — **quatre noms, un seul interpréteur** (la base Miniconda) ; `smartcontracts` est ici un nom de la base, pas un env dédié |
| `coursia-ml` / `coursia-ml-pymc` / `coursia-ml-training` / `coursia-ml-training-312` / `pymc18-jsboi` | **3.12.13** | 2.4.4 | `%ProgramData%\miniconda3\envs\coursia-ml-training\python.exe` — **cinq noms, un seul interpréteur** |
| `audiocraft` | 3.13.14 | 2.5.2 | `D:\dev\envs\audiocraft\Scripts\python.exe` |
| `audiocraft-musicgen` / `gsplat310` | 3.10.22 | 1.26.4 | `%USERPROFILE%\miniconda3\envs\audiocraft-musicgen\python.exe` et `…\envs\gsplat310\python.exe` — **deux environnements distincts, un tuple identique** |
| `basicpitch-t4` | 3.11.17 | 1.26.4 | `%ProgramData%\miniconda3\envs\basicpitch-t4\python.exe` |
| `clipspy-31476` | 3.13.14 | **absent** | `D:\dev\envs\clipspy-32231\Scripts\python.exe` — le noyau démarre, `import numpy` échoue (`numpy_status: absent`) |
| `coursia-argumentanalysis` | 3.13.16 | 2.5.5 | `%ProgramData%\miniconda3\envs\coursia-argumentanalysis\python.exe` |
| `coursia-jlens` | 3.12.14 | 2.5.2 | `%ProgramData%\miniconda3\envs\coursia-jlens\python.exe` |
| `gametheory-32399` | 3.13.14 | 2.5.5 | `D:\dev\envs\gametheory-32399\Scripts\python.exe` |
| `kokoro-v4` | 3.13.16 | 2.5.2 | `%USERPROFILE%\miniconda3\envs\kokoro-v4\python.exe` |
| `mcp-jupyter` / `mcp-jupyter-py310` | 3.10.18 | 2.2.6 | `%USERPROFILE%\.conda\envs\mcp-jupyter\python.exe` et `%USERPROFILE%\.conda\envs\mcp-jupyter-py310\python.exe` — **deux environnements distincts, un tuple identique** |
| `py310-gpu` | **3.12.15** | 2.5.3 | `%ProgramData%\miniconda3\envs\py310-gpu\python.exe` — **le nom annonce 3.10, le noyau lance 3.12.15** |
| `py311-lean` | 3.11.16 | **absent** | `%ProgramData%\miniconda3\envs\py311-lean\python.exe` — le noyau démarre, `import numpy` échoue (`numpy_status: absent`) |
| `py311-nb` / `py311nb43` | 3.11.16 | 2.4.6 | `%ProgramData%\miniconda3\envs\py311-nb\python.exe` — **deux noms, un seul interpréteur** |
| `pymc-canon-23902` | 3.13.16 | 2.5.2 | `%ProgramData%\miniconda3\envs\pymc-canon-23902\python.exe` |
| `pyphi` / `pyphi-iit` | 3.9.25 | 1.26.4 | `%ProgramData%\miniconda3\envs\pyphi\python.exe` — **deux noms, un seul interpréteur** |
| `python3-lean` | 3.13.16 | 2.5.2 | `%ProgramData%\miniconda3\envs\python3-lean\python.exe` |
| `search05-py313` | 3.13.14 | 2.4.6 | `D:\dev\envs\search05-py313\Scripts\python.exe` |
| `vision-0406-py313` | 3.13.14 | 2.5.4 | `D:\dev\envs\vision-0406-py313\Scripts\python.exe` |
| `python3-wsl` | 3.12.3 | 2.4.1 | `wsl.exe -d Ubuntu -- …` — interpréteur `~/.python3-wsl-venv/bin/python3` ; **noyau lancé et sondé dans le budget** |
| `coursia-wsl-py313` | 3.13.12 | **absent** | `wsl.exe -d Ubuntu -- …` — interpréteur `~/.venvs/coursia-py313/bin/python3` ; le noyau démarre, `import numpy` échoue (`numpy_status: absent`) |
| `rust-wsl-sc21` | non-Python (evcxr) | - | `wsl.exe -d Ubuntu -- …` — `/usr/bin/python3` + un wrapper Python sous le `.tmp` d'un checkout (résiduel nommé plus bas) |
| `lean4` / `lean4-wsl` | **échec de démarrage** (`startup_error`) — voir le tableau ci-dessous | - | `%ProgramData%\miniconda3\python.exe -m lean4_jupyter` ; `wsl.exe -d Ubuntu -- …` |

Les chemins déclarés sous `%ProgramData%\miniconda3` se résolvent vers `%USERPROFILE%\miniconda3` : l'exécutable résolu par la sonde (`os.path.realpath(sys.executable)`) est le même pour les deux orthographes, et le tableau publie le chemin **déclaré**. Les venv sous `D:\dev\envs\` sont hors dépôt.

**Canon de re-exécution po-2025** : `python3` → **(3.13.14, numpy 2.5.2)**, `%LOCALAPPDATA%\Microsoft\WindowsApps\PythonSoftwareFoundation.Python.3.13_qbz5n2kfra8p0\python.exe` (Python 3.13 installé depuis le Microsoft Store — paquet `PythonSoftwareFoundation.Python.3.13`, numpy 2.5.2 dans ses `site-packages` utilisateur —, partagé par trois enregs). Le numpy est **celui de po-2023 et de po-2028** (2.5.2) ; le Python n'est **ni** le leur (3.13.16), **ni** celui de po-2026 (3.13.13) : **un troisième numéro de patch sous le même nom `python3`**. Le nom ne dit pas non plus **d'où vient** le canon : sur les sept sièges, il est tantôt un env conda (po-2023, po-2028, ai-01), tantôt l'installateur python.org (po-2024, po-2026), tantôt un venv de projet (po-2027), tantôt — ici — le paquet du Microsoft Store.

**Un nom annonce un Python que le noyau n'a pas.** `py310-gpu` lance **3.12.15** (numpy 2.5.3) alors que son nom annonce un Python 3.10. Un carnet qui choisirait ce noyau pour obtenir un 3.10 ne l'obtiendrait pas.

**Trois noyaux lancent sans numpy.** `clipspy-31476`, `py311-lean` et `coursia-wsl-py313` démarrent et répondent (`status: ok`), mais `import numpy` y échoue (`numpy_status: absent`). Ce n'est pas un défaut si leur carnet n'importe pas numpy ; ce relevé ne l'a pas vérifié.

**Trois des quatre noyaux WSL deviennent prêts au budget de l'organe.** `python3-wsl` et `coursia-wsl-py313` (Python) et `rust-wsl-sc21` (Rust) **lancent et sont sondés à `--timeout 90`** ; `lean4-wsl` seul rend `startup_error` (RuntimeError). C'est l'inverse de po-2026 et de po-2024, où aucun des quatre noyaux WSL n'est prêt au même budget : la disponibilité des noyaux WSL est une propriété **du siège**, pas du préfixe `wsl`. `wsl -l -v` rend `Ubuntu Running 2`. Tuples mesurés **par appel direct** de l'interpréteur derrière chaque wrapper (ce n'est pas un lancement de noyau ; ces valeurs disent l'environnement, pas la santé du noyau). Pour `python3-wsl` et `coursia-wsl-py313`, l'appel direct **retrouve le tuple de la sonde** :

| Kernelspec | Statut au lancement (90 s) | Interpréteur exécuté par le wrapper | Python | numpy |
|---|---|---|---|---|
| `python3-wsl` | `ok` | `~/.python3-wsl-venv/bin/python3` | 3.12.3 | 2.4.1 |
| `coursia-wsl-py313` | `ok` | `~/.venvs/coursia-py313/bin/python3` | 3.13.12 | **absent** (`ModuleNotFoundError`) |
| `rust-wsl-sc21` | `not_python` (langage `Rust` rendu) | `/usr/bin/python3` + un wrapper Python (voir le résiduel nommé plus bas) | 3.12.3 | **absent** (`ModuleNotFoundError`) |
| `lean4-wsl` | `startup_error` (RuntimeError) | `~/.lean4-venv/bin/python3` | 3.12.3 | **absent** (`ModuleNotFoundError`) |
| `lean4` | `startup_error` (RuntimeError) | `%ProgramData%\miniconda3\python.exe -m lean4_jupyter` | 3.13.12 | 2.5.2 (la base Miniconda, sondée sous `miniconda3-base`) |

**Les deux échecs `lean4` sont mesurés tels quels, pas interprétés.** **L'interpréteur n'est pas en cause** pour `lean4-wsl` : `~/.lean4-venv/bin/python3` répond à l'appel direct. L'échec est donc dans la **trajectoire de lancement du wrapper** ; cause **non établie ici**, à instruire hors de cette rangée. Comme sur po-2026, et contrairement à ai-01, le chemin Linux `~/.lean4-venv/bin/python3` de ce siège est **dépourvu de numpy**.

**Classe #23997 sur ce siège, re-attestée le 2026-12-31 en mode `--check-exists`** (le mode par défaut ne mesure que `%TEMP%` ; le mode cité ici ajoute les pointeurs hors racine et les interpréteurs absents) : `check_kernelspec_temp_paths.py --check-exists --json` rend `{"kernels": 50, "temp_roots": ["…\\appdata\\local\\temp"], "offenders": [], "verdict": "CLEAN"}` (rc 0). Le siège était **CLEAN au 2026-12-04** (39 kernelspecs, après retrait avec sauvegarde de deux pointeurs morts — [attestation de #23997](https://github.com/jsboige/CoursIA/issues/23997#issuecomment-7420806777)) : **la classe est toujours à 0, et le compte des enregs est passé de 39 à 50** en 27 jours. Deux précisions de mesure : (a) la liste des kernelspecs a été fournie à l'organe par `--from-json`, capturée par `python -m jupyter_client.kernelspecapp list --json` depuis l'interpréteur de la sonde — appelé nu, l'organe rend `INCIDENT : jupyter kernelspec list a echoue (rc=1)`, la commande `jupyter` première sur le `PATH` de ce siège n'exposant pas le sous-module `kernelspec` ; (b) l'organe ne lit que **`argv[0]`**.

**Résiduel nommé, hors du champ de l'organe.** Le `CLEAN` ci-dessus vaut pour `argv[0]`, seul membre de l'`argv` que l'organe lit. L'enreg `rust-wsl-sc21` déclare `wsl.exe` en `argv[0]` et lance, en `argv[4]`, un **wrapper Python rangé sous le `.tmp` d'un checkout du dépôt**. Un nettoyage de ce `.tmp` casserait le noyau sans que `--check-exists` le voie. Le noyau est **sain aujourd'hui** (lancé, langage `Rust` rendu) : c'est une **fragilité de chemin**, pas un pointeur mort — même nature que `coursia-smartcontracts-py313` sur po-2026, sauf que là l'interpréteur lui-même est sous le `.tmp` et que l'organe le rend `OFFENDERS`, alors qu'ici il ne le voit pas. Aucun geste n'a été fait pour cette rangée ; le repointage vers un emplacement durable est un **résiduel nommé pour #23997**, à traiter par le propriétaire du siège.

### Ce que les sept rangées mesurées établissent

1. **Même nom, même Python, numpy différent** : `python3` → numpy **2.5.2** (po-2023), **2.5.2** (po-2028, re-mesuré le 2026-12-03 ; **2.2.6** au relevé du 2026-11-05), **2.4.2** (po-2024), **2.5.4** (po-2027), **2.5.3** (ai-01), **2.3.4** (po-2026, mesuré le 2026-12-22), **2.5.2** (po-2025, mesuré le 2026-12-31). Le cas fondateur de #24883 en version mineure, désormais complet sur les sept sièges mesurés — une re-exécution « python3 » produit des sorties non interchangeables dès que le carnet dépend de numpy. **po-2026 ajoute une divergence d'un autre ordre : le Python lui-même** — son `python3` est un **3.13.13**, alors que po-2023, po-2028, po-2024, po-2027 et ai-01 portent tous un **3.13.16** sous le même nom ; **po-2025 y ajoute un troisième numéro** (**3.13.14**) : **sept sièges, six tuples `python3` (seuls po-2023 et po-2028 le partagent), et trois numéros de patch Python**. L'effet de cet écart de patch sur des sorties de carnet n'a **pas été mesuré** dans cette rangée ; il est signalé parce qu'une consigne de re-exécution qui nomme « Python 3.13 » ne le distingue pas.
2. **Plusieurs noms, un seul environnement** (dual du cas fondateur) : ai-01 `python3` == `python3-lean` == `coursia-py313` == `coursia-py313-argu` (conda `coursia-py313`), `coursia-genai-audio` == `python3-coursia2` ; po-2028 `python3` == `coursia-canonical` == `coursia-pymc` == `python3-llm` (même exécutable), et `mcp-jupyter-py313` == `python3-lean` (autre environnement, tuple identique) ; po-2023 `python3` == `coursia-py313-argu`, `python3-lean` == `smartcontracts`, `argu-reexec-310` == `mcp-jupyter-py310` ; po-2027 `python3` == `coursia-venv-cu126`, `coursia-ml-training` == `python3-coursia2` == `sw14-coursia16120` (venv du second checkout), `py313` == `py313gpu` == `python3-lean` ; **po-2026** `python3` == `python3-lean` == `python313` == `coursia-ml-training` == `ml313-cuda` == `py313-analyse` (**six noms**, Python global 3.13.13), et `difflogic-sl12` == `ml310-cuda` == `py310-gpu` == `py310-onto` (quatre noms, conda `mcp-jupyter-py310`) ; **po-2025** `python3` == `global-3.13` == `sui-python-31358` (**trois noms**, Python 3.13 du Microsoft Store), `conda-torch` == `ft02-gpu` == `miniconda3-base` == `smartcontracts` (quatre noms, base Miniconda), `coursia-ml` == `coursia-ml-pymc` == `coursia-ml-training` == `coursia-ml-training-312` == `pymc18-jsboi` (**cinq noms**, conda `coursia-ml-training`), `pyphi` == `pyphi-iit`, `py311-nb` == `py311nb43`. Dans les deux sens, le nom ne dénote pas l'artefact.
3. **`coursia-ml-training` lui-même diverge** : (3.13.16, 2.5.2) sur po-2023 depuis le relevé du 2026-12-01 ((3.11.16, 2.4.6) au relevé du 2026-11-08), (3.12.15, 2.5.4) sur po-2028, (3.11.15, 2.4.6) sur po-2024, (3.13.15, 2.4.6) sur po-2027, **(3.11.15, 2.4.3) sur ai-01**, **(3.13.13, 2.3.4) sur po-2026**, **(3.12.13, 2.4.4) sur po-2025** — **sept environnements** pour le nom le plus « canonique » du dépôt ; sur po-2027 il pointe sur le venv de l'autre checkout (`CoursIA-2`), partagé avec deux autres enregs, sur po-2026 sur le Python global 3.13.13, partagé avec cinq autres enregs, et sur po-2025 sur un env conda de Python **3.12**, partagé avec quatre autres enregs.
4. **Les enregs WSL rendent du Python réel mesuré** : po-2027 — trois enregs `*-wsl` exécutent des interpréteurs Linux distincts (`venv-coursia`, `.lean4-venv`, conda `rvc` — numpy 1.23.5, la plus ancienne du siège) ; ai-01 — `python3-wsl` → `~/.lean4-venv/bin/python3` (3.12.3 / numpy **2.4.6**) et `leandojo-v2` → `~/venvs/leandojo-v2/bin/python` (3.12.3 / numpy **2.5.3**) : **même numéro de Python, deux numpy**. Le préfixe « wsl » ne dénote ni un environnement unique, ni même un Python unique. **Sur po-2026, le même `~/.lean4-venv/bin/python3` (3.12.3) est dépourvu de numpy**, alors qu'il en porte 2.4.6 sur ai-01 : le chemin Linux identique, d'un siège à l'autre, ne dit pas le tuple. **po-2025 ajoute deux faits.** (a) Le nom `python3-wsl` y rend **(3.12.3, numpy 2.4.1)** (`~/.python3-wsl-venv/bin/python3`), lancé et sondé par la sonde dans le budget de 90 s alors que le même nom rend `timeout` sur po-2024, po-2026 et po-2028 : le même chemin Linux `~/.python3-wsl-venv` porte 2.5.2 sur po-2024 et 2.4.1 sur po-2025. Sur les six sièges où son interpréteur a été sondé, `python3-wsl` rend **six tuples différents**. (b) `coursia-wsl-py313` y lance sans numpy (3.13.12, `numpy_status: absent`) : un enreg `wsl` peut être prêt au lancement et inutilisable pour un carnet qui importe numpy.
5. **Le nom ne dénote pas l'emplacement non plus** (nouveau sur ai-01) : les enregs de la classe #23997 portent des noms anodins (`search313`, `py313-mpl310`) qui ne disent rien de leur fragilité de chemin, et ils ont **0 consommateur sur `main`** — le prédicat de #23997 doit donc porter sur le **chemin** (`argv[0]`), jamais sur le nom. **La fragilité est de nature variable, pas de nature de nom** : le 2026-12-04, sur ai-01, deux enregs de cette classe ont été **migrés** vers un emplacement durable et un third **retiré** — les trois portent aujourd'hui des noms identiques, mais un seul chemin.
6. **L'organe a deux modes, et seul l'un des deux voit la classe** : le mode par défaut ne considère que la racine temporaire (`%TEMP%`) ; `--check-exists` ajoute les interpréteurs **absents** et les pointeurs hors racine (`.tmp` de dépôt, conda disparu). Un siège peut donc rendre `CLEAN` au mode par défaut tout en portant deux pointeurs morts (mesuré sur po-2025 le 2026-12-04) : **toute attestation doit citer son mode**, sinon « 0 offender » ne vaut que pour `%TEMP%`.
7. **Une rangée publiée se périme — et la dérive est des deux natures.** Sur ai-01, la re-mesure du 2026-12-01T01:26Z (six jours après la rangée du 25/11) retrouve les **23 tuples inchangés**, un enreg ajouté (`coursia-ds-agents`) et la même liste de 5 enregs à reprendre : sur une semaine, un siège donné ne bouge pas. Mais **po-2028 réfute la généralisation** : son canon `python3` est passé de `(3.13.16, numpy 2.2.6)` le 2026-11-05 à `(3.13.16, numpy 2.5.2)` le 2026-12-03, **Python inchangé, numpy +2 versions mineures en 28 jours**. La dérive est donc **inter-sièges ET temporelle** ; ce qui borne l'usage d'une rangée n'est ni le nom ni même la stabilité observée sur un autre poste, c'est **sa date de mesure**. C'est ce qui autorise — et oblige — une consigne de re-exécution à nommer un **tuple mesuré et daté**.

### Sièges restants

**Deux mesures distinctes, deux états distinctes.** La section « Sièges restants » couvre le **relevé #24883** (le couple Python/numpy par kernelspec). Il ne faut pas le confondre avec la **classe #23997** (un `argv[0]` sous chemin temporaire), qui a son propre point 1 : au 2026-12-04, deux sièges n'étaient pas relevés pour le **relevé #24883**, et pour lui seul ; du 2026-12-22 au 2026-12-30, il n'en restait qu'un (`po-2025`) ; **depuis le 2026-12-31, il n'en reste aucun**.

- **Classe #23997 (point 1) — les sept sièges sont mesurés.** ai-01 ([2026-11-14](https://github.com/jsboige/CoursIA/issues/23997#issuecomment-6883756924), [réparé et re-attesté le 2026-12-04](https://github.com/jsboige/CoursIA/issues/23997#issuecomment-7425859029)), po-2023 ([2026-11-13](https://github.com/jsboige/CoursIA/issues/23997#issuecomment-6848809793)), po-2024 ([2026-11-13](https://github.com/jsboige/CoursIA/issues/23997#issuecomment-6841624461), [re-attesté le 2026-11-14](https://github.com/jsboige/CoursIA/issues/23997#issuecomment-6872296805)), po-2025 ([2026-12-04](https://github.com/jsboige/CoursIA/issues/23997#issuecomment-7420806777), re-attesté le 2026-12-31 — section `MYIA-PO-2025` ci-dessus), po-2026 ([2026-12-04](https://github.com/jsboige/CoursIA/issues/23997#issuecomment-7415689553)), po-2027 ([2026-11-09](https://github.com/jsboige/CoursIA/issues/23997#issuecomment-6730361682)), po-2028 ([2026-11-21](https://github.com/jsboige/CoursIA/issues/23997#issuecomment-7065249690), [re-mesuré le 2026-12-03](https://github.com/jsboige/CoursIA/issues/23997#issuecomment-7372835383)).
- **Relevé #24883 (couples Python/numpy) — les sept sièges sont publiés.** po-2023 (mesuré le 2026-12-01), po-2028 (re-mesuré le 2026-12-03), po-2024 (relevé du 2026-11-14, re-mesuré le 2026-12-16), po-2027 (mesuré le 2026-11-17), ai-01 (mesuré le 2026-11-25, re-mesuré le 2026-12-01), po-2026 (mesuré le 2026-12-22 — mesure `2026-12-22T19:54:53Z`, 29 kernelspecs, section `MYIA-PO-2026` ci-dessus) et **po-2025 (mesuré le 2026-12-31 — mesure `2026-12-31T18:40:59Z`, 50 kernelspecs, section `MYIA-PO-2025` ci-dessus)**. Pour `po-2025`, la mention « **CONFIRMÉ non joignable** » (issue #9976 : `HTTP 000`, 100 % de perte ping, LAN physiquement disjoint) **ne vaut plus** : la machine est revenue, mesurée le 2026-12-04 pour la classe #23997 et le 2026-12-31 pour le relevé #24883. **La même sonde** (`measure_kernels_runtime.py`) produit l'une et l'autre.

**Résiduel de la classe, hors périmètre de ce document** : les deux enregs `search313` et `python313-tweety` du siège ai-01 pointaient dans `D:/CoursIA/.tmp` — le checkout d'un **autre workspace**, dont le propriétaire décide du sort. Ce ne sont donc pas des sièges non mesurés, mais des **pointeurs hors périmètre de cette rangée**. **Clos sur ai-01 le 2026-12-29** : les deux *enregistrements* de ce siège ont été retirés (vers `%APPDATA%/jupyter/kernels-retired/`, `kernel.json` préservées) et le troisième offender du siège (`c0407-flint`) a été **repointé** vers un venv durable — mesure après : `{"kernels": 35, "offenders": [], "verdict": "CLEAN"}`. Les **venv éphémères eux-mêmes sont laissés en place** : ils appartiennent au checkout de l'autre workspace, que ce siège ne touche pas.

## Python 3.10+ (notebooks Python)

Notebooks dans `GenAI/`, `QuantConnect/`, `GameTheory/`, `IIT/`, `SymbolicAI/SemanticWeb/` (Python).

### Relever le runtime effectif des kernelspecs Python (#24883)

Le nom d'un kernelspec identifie une entrée Jupyter sur une machine ; il ne
garantit ni l'interpréteur ni les bibliothèques réellement chargés. Le relevé
doit donc démarrer le noyau, exécuter une sonde dedans, et enregistrer ensemble
le nom, `argv[0]` déclaré, `sys.executable` résolu, `sys.version` et la version
de NumPy. L'outil ci-dessous énumère les kernelspecs locaux et écrit un JSON
réutilisable. Il rapporte les noyaux non Python et les incidents avec un état
structuré ; il ne journalise pas le texte des exceptions ni l'environnement du
noyau. Après démarrage, il demande au noyau son `kernel_info_reply` et ne lance
la sonde que si `language_info.name` annonce Python. Les autres langages sont
rapportés comme `not_python` avec leur langage effectif. Pour un noyau annoncé
Python, toute erreur, absence de sortie ou sortie JSON invalide reste un
incident de sonde, jamais un faux classement non Python.

```bash
source /workspace/coursia-cloud/activate.sh
python scripts/notebook_tools/measure_kernels_runtime.py \
  --timeout 60 --output /tmp/kernels-runtime.json
# Pour borner le sondage : répéter --kernel <nom> ; sans --kernel, tous sont sondés.
```

La mesure porte sur la configuration et l'instant où la commande s'exécute.
`ok` signifie que la sonde Python s'est exécutée ; `not_python` identifie,
d'après le `kernel_info_reply` effectif, un noyau d'un autre langage ;
`probe_output_missing` signale un noyau Python qui n'a pas rendu la sonde ; `timeout`,
`startup_error`, `kernel_info_error`, `probe_error`, `invalid_probe_output` et
`kernelspec_missing` signalent des lignes à examiner. Les kernels démarrés par
l'outil sont arrêtés à la fin de leur sonde.
Le code de sortie vaut 0 si chaque ligne est `ok` ou `not_python`, 1 en présence
d'un incident. Le JSON est écrit hors du dépôt pour qu'un relevé local daté ne
soit pas confondu avec une valeur canonique.

#### Échantillon de l'environnement cloud (mesuré le 2026-11-08)

La commande a réellement démarré les deux kernelspecs installés dans
l'environnement cloud de cette session. Les deux noms ont résolu vers le même
exécutable et les mêmes versions **dans cet échantillon** :

| Kernelspec | `argv[0]` déclaré | Exécutable effectif | Python | NumPy |
|---|---|---|---|---|
| `coursia` | `/workspace/coursia-cloud/venv/bin/python` | `/opt/codex/runtimes/codex-primary-runtime/dependencies/python/bin/python3.12` | 3.12.14 | 2.4.4 |
| `python3` | `python` | `/opt/codex/runtimes/codex-primary-runtime/dependencies/python/bin/python3.12` | 3.12.14 | 2.4.4 |

Cette observation décrit uniquement l'environnement cloud temporaire de la
session (`bb1b6860b79a`, relevé UTC `2026-11-08T00:02:59Z`). Elle ne mesure aucun
poste de la flotte et ne doit pas servir à nommer un environnement de
ré-exécution sur un autre siège.

**Vérification mixte après ajout de la détection par langage effectif**
(`2026-11-08T00:18:08Z`) : le lancement réel de `.net-csharp` et `python3` a
rendu `not_python`, langage `C#`, pour le premier sans lui envoyer de code
Python, puis `ok`, Python 3.12.14 / NumPy 2.4.4, pour le second. Les journaux de
démarrage .NET ne font pas partie du JSON de mesure.

#### Procédure de collecte de la flotte

Sur **chaque siège**, dans son propre environnement Jupyter, récupérer la
branche contenant l'outil puis exécuter la commande complète sans filtre :

```bash
python scripts/notebook_tools/measure_kernels_runtime.py \
  --timeout 120 --output kernels-runtime-<siege>-<date-utc>.json
```

Transmettre le JSON ainsi produit avec le nom du siège et l'heure UTC du
relevé. Un lancement non réussi reste une ligne d'incident et ne devient pas
une mesure par lecture de `kernel.json`. Répéter le relevé après une réparation
d'environnement ; conserver la mesure datée antérieure comme historique.

**Inventaire flotte complet : non mesuré dans cette session.** Les mesures
cloud ci-dessus ne remplissent aucune ligne de flotte. Le commentaire de suivi
MYIA-PO-2028 du 2026-11-05 dans [#24883](https://github.com/jsboige/CoursIA/issues/24883)
fournit une observation datée de ce seul siège, **re-mesurée le 2026-12-03T16:12Z
au lancement des 22 kernelspecs du poste** (voir la rangée MYIA-PO-2028 plus haut,
qui porte les deux dates et l'écart mesuré) ; cela ne constitue pas un relevé
actuel ni exhaustif des autres sièges. L'issue reste ouverte jusqu'à la collecte
des sièges manquants et à la publication de leurs mesures réelles.

### Envs Conda dédiés (ai-01, référence)

| Env | Python | Path | Usage principal |
|-----|--------|------|-----------------|
| **coursia-ml-training** | 3.11.15 | `%USERPROFILE%\miniconda3\envs\coursia-ml-training` | ML training (PyTorch CUDA 12.6 RTX 4090, sklearn, scipy, hmmlearn, pyarrow) |
| **coursia-sae** | 3.12.13 | `%USERPROFILE%\miniconda3\envs\coursia-sae` | Traces SAE / substrat LLM série ICT (ICT-21+, #5643) : torch 2.12 CUDA 12.6, transformers 5.x. Extraction GPU = `CUDA_VISIBLE_DEVICES=2` obligatoire (cf Quick Reference GPU) |
| **coursia-argumentanalysis** | **3.13.16** | `%USERPROFILE%\miniconda3\envs\coursia-argumentanalysis` | Série `SymbolicAI/ArgumentAnalysis` — env **dédié** (semantic-kernel 1.47.0), cf. § « Env dédié ArgumentAnalysis » ci-dessous |
| **physiqueml14** | **3.11** | Chemin non mesuré | [PhysiqueML-14](../../MyIA.AI.Notebooks/SciencesCalcul/Physique/PhysiqueML/PhysiqueML-14-PhysicsNeMo-NeuralOperator-Python.ipynb) : environnement dédié avec `nvidia-physicsnemo==2.3.0`, `neuraloperator==2.0.0` et PyTorch ; CUDA facultatif. Versions des paquets et noyau déclarés dans le carnet, sans présumer leur installation sur ai-01. |
| `mcp-jupyter` | 3.10+ | `%USERPROFILE%\miniconda3\envs\mcp-jupyter` | MCP Jupyter server (kernels Python du MCP) |
| `epita_symbolic_ai` | 3.10+ | `%USERPROFILE%\.conda\envs\epita_symbolic_ai` | EPITA SymbolicAI : `rdflib`, `owlready2`, `reasonable`, `pyshacl` |
| `epita_symbolic_ai_sherlock` | 3.10+ | `%USERPROFILE%\.conda\envs\epita_symbolic_ai_sherlock` | Variante Sherlock |
| `llmcompressor` | 3.10+ | `%USERPROFILE%\miniconda3\envs\llmcompressor` | LLM quantization tooling |
| `e2e_test_env` | 3.10+ | `%USERPROFILE%\miniconda3\envs\e2e_test_env` | E2E tests |
| **pyphi** | **3.9** | Nom **machine-dépendant** — mesuré `pyphi39` sur po-2026 (`%USERPROFILE%\miniconda3\envs\pyphi39`) ; chemin ai-01 non mesuré | Cœur Φ série IIT/ICT (PyPhi 1.2.0). Cf. § « Série IIT/ICT » ci-dessous |
| **ict-py39** | **3.9** | env **dédié** série IIT/ICT — créé par `MyIA.AI.Notebooks/IIT/scripts/setup_ict_env.ps1` (ou `.sh`), cloné de `pyphi` | Unifie numpy<2 + torch CPU + package local `ict` : strates cœur Φ **et** LLM/SAE dans un seul env. Cf. § « Env dédié ICT » ci-dessous |
| `base` | 3.10+ | `%USERPROFILE%\miniconda3` | Conda base — NE PAS modifier |

### Série IIT/ICT — env canonique `pyphi` (PyPhi 1.2.0)

**Exception au « 3.10+ » de ce titre** : la série `MyIA.AI.Notebooks/IIT/ICT-Series/` a besoin d'un env en **Python 3.9**. PyPhi 1.2.0 utilise `collections.Iterable`, retiré en 3.10, et tire `pyemd` dont la sdist se compile contre NumPy 2.x (« numpy.dtype size changed » à l'import).

| Élément | Valeur |
|---------|--------|
| Env conda | `pyphi`, Python **3.9** — créé par `MyIA.AI.Notebooks/IIT/scripts/setup_pyphi_env.ps1` (ou `.sh`), `-c conda-forge --override-channels` |
| Kernelspec | `pyphi` (« Python 3 (PyPhi/IIT) »). **Nom machine-dépendant** : mesuré `pyphi39` sur po-2026, env **et** kernelspec. Résoudre par `jupyter kernelspec list`, jamais par supposition |
| Artefacts exécutables (source de vérité) | `MyIA.AI.Notebooks/IIT/ICT-Series/pyproject.toml` (`requires-python = ">=3.9,<3.10"`, `pyphi==1.2.0`, `numpy>=1.21,<2.0`) · `MyIA.AI.Notebooks/IIT/requirements.txt` (install manuel complet, dont `pyemd==0.5.1` = wheel cp39 known-good avec numpy 1.26) |
| Usage | Strates **cœur Φ** (PyPhi). Les strates LLM/SAE (ICT-21+) utilisent `coursia-sae` (py3.12), **pas** cet env |

**Re-exécution : passer le kernel explicitement** — `timeout 600 jupyter nbconvert --execute --inplace --ExecutePreprocessor.kernel_name=pyphi <nb>` (chemin canonique timeout-wrappé, cf. § « MCP jupyter-papermill HANG (bug #835) » plus bas). Le MCP async ignore `kernel_name` et lit le kernelspec **stocké** dans le notebook : sans ce paramètre, la re-exécution tourne sous le kernel du notebook, pas sous `pyphi`.

**Ce que la mesure réfute (2026-09-21, #17185).** Sur les notebooks `ICT-Series/` de cette date, le kernelspec stocké se répartit ainsi : `python3` **72**, `pyphi` **2**, absent 2, `coursia-ml-training` 1. Le kernelspec stocké **n'est pas** la cause du drift `Kernel drift guard` : les **2 seuls** notebooks qui importent `pyphi` (`ICT-02-PhiTrajectories-Python`, `ICT-04-CausalEmergence-Python`) sont **exactement ceux** qui portent déjà `kernelspec.name = pyphi`. Normaliser les 72 autres n'aurait aucun effet — ils n'importent pas PyPhi.

**Ce que la mesure établit (2026-09-21, #17185) — le corpus n'a pas UN env, il en a neuf.** Le champ `metadata.language_info.version` de chaque notebook enregistre l'interpréteur qui a produit les outputs **committés**. C'est exactement la variable que compare le `Kernel drift guard`, et elle est donc lisible dans le dépôt, notebook par notebook. La table ci-dessous est **reproductible** : `python scripts/notebook_tools/notebook_env_census.py MyIA.AI.Notebooks/IIT/ICT-Series`.

| `language_info.version` | notebooks | kernelspec stocké |
|---|---:|---|
| 3.13.3 | 19 | `python3` |
| 3.13.14 | 18 | `python3` |
| 3.13.7 | 12 | `python3` |
| 3.12.13 | 9 | `python3` 8 · `coursia-ml-training` 1 |
| 3.13.15 | 6 | `python3` |
| 3.9.25 | 4 | `pyphi` 2 · `python3` 2 |
| 3.11.15 | 4 | `python3` |
| 3.11.9 | 2 | `python3` |
| 3.10.11 | 1 | `python3` |
| 3.10.19 | 1 | `python3` |
| (absent) | 1 | `python3` |

Trois conséquences, à ne pas séparer :

1. **L'artefact pinné ne décrit qu'une strate.** `ICT-Series/pyproject.toml` épingle `requires-python = ">=3.9,<3.10"` (l.26) et `numpy>=1.21,<2.0` (l.36), or **4 notebooks sur 77 seulement** portent des outputs venus de Python 3.9. Les 73 autres sont au-dessus (55 en 3.13.x, 9 en 3.12.13) : une re-exécution sous l'env pinné **produira** du drift contre leurs outputs committés, par construction. Ce n'est pas un accident d'exécution, c'est le pin qui ne couvre pas la population.
2. **« notebook déjà conforme » n'a donc pas de sens absolu** : il n'y a de conformité que *relativement à un env nommé*. Le critère d'acceptation de #17185 — « une re-exécution sous cet env ne produit plus de drift sur les notebooks déjà conformes » — ne se lit donc que restreint à la **strate Φ (3.9)** sous `pyphi`, jamais pour la série entière.
3. **Corollaire opératoire** : re-exécuter un notebook ICT **change sa provenance**. Une PR qui ré-exécute sous 3.13 un notebook dont les outputs viennent de 3.9 fabrique le drift qu'elle prétend corriger — et l'inverse aussi. C'est la lecture qui rend compte des 6 cellules de #16675.

**Instrument à ne pas surinterpréter.** Le repr NumPy 2 des scalaires (`np.float64(0.1)` au lieu de `0.1`) n'apparaît dans les **outputs** que de 3 notebooks (75 occurrences : 56 sur un notebook à 3.13.14, 19 sur deux à 3.13.7) et **jamais** dans les 19 notebooks à 3.13.3. L'instrument est **unilatéral** : sa *présence* prouve NumPy 2, son *absence* ne prouve rien (aucun contrôle positif — ces notebooks n'impriment simplement pas de repr de scalaire). La génération NumPy des 74 autres **n'est pas établie** par l'inspection des outputs : ne pas conclure « NumPy 1 » d'une absence.

**La seconde moitié de l'acceptance de #17185 est mesurée sur la strate entière (2026-09-21).**

Les **4 notebooks de la strate Φ** — ceux dont les outputs **committés** viennent de Python 3.9.25, donc les seuls *déjà conformes* à l'env pinné — ont été ré-exécutés sous le kernel `pyphi39` de cette machine (Python 3.9.25, NumPy 1.26.4, PyPhi 1.2.0), puis comparés aux outputs committés **dans les unités du garde** (import de `check_kernel_drift.float_signatures` / `diff_signatures` / `kernel_info` / `diff_kernel`, jamais une comparaison réécrite) :

| Notebook (strate Φ) | cellules · tokens float | `diff_signatures` | `diff_kernel` | santé | durée |
|---|---|---:|---|---|---|
| `ICT-02-PhiTrajectories-Python` | 10 · 4 → 4 | aucune dérive | aucun | 0 `exec_count` nul, 0 erreur | — |
| `ICT-04-CausalEmergence-Python` | 10 · 0 → 0 | aucune dérive | aucun | 0 / 0 | 12 s |
| `ICT-18-ArrowOfTimeReversibilization-Python` | 14 · 1 → 1 | aucune dérive | aucun | 0 / 0 | 7 s |
| `ICT-21-Synthese-CrossSubstrat-Python` | 14 · 1 → 1 | aucune dérive | aucun | 0 / 0 | 55 s |

Et le garde lui-même, sur l'état **commité** : `OK: 0 kernel-drift regression across **4** changed notebooks`.

**Conclusion.** Sous l'env canonique, la ré-exécution des notebooks déjà conformes ne produit **aucun** drift — ni de noyau, ni de signature float. C'est la seconde moitié de l'acceptance de #17185, et elle est vérifiée sur la **population entière** que cette acceptance nomme (4/4), pas par échantillon. Elle ne dit **rien** des 73 notebooks au-dessus de 3.9 (cf. « Reste ouvert »).

**Le contrôle positif est obligatoire, et ce n'est pas une précaution de style.** `nbconvert --inplace` **n'écrit le fichier qu'en cas de succès** : une exécution qui échoue laisse l'artefact **byte-identique** à la version committée, et toute comparaison rend alors « aucune dérive » — **vacuement**, en confrontant le notebook **avec lui-même**. C'est arrivé au premier passage : `ModuleNotFoundError: No module named 'matplotlib'`, artefact intact, verdict vert. Chaque notebook ci-dessus n'entre donc dans la mesure **qu'après** vérification que son empreinte `sha256` a changé (`sha256sum` avant/après) ; sinon la ligne est déclarée vacue et **non comptée**. **Règle : avant d'interpréter une comparaison de drift comme une mesure, prouver que l'artefact a effectivement changé.**

**Et le garde ne voit que le travail COMMITÉ.** `check_kernel_drift.changed_notebooks()` fait `git diff <base> HEAD -- *.ipynb` : sur une ré-exécution encore dans l'arbre de travail, il rend `OK ... across 0 changed notebooks` — il n'a **rien regardé**. Ce `OK` n'est pas une preuve de non-drift, c'est une preuve de non-commit. Les 4 ré-exécutions ont donc été commitées dans un **worktree jetable** (jamais poussé : les notebooks ICT ne sont pas le livrable de cette PR) avant de citer le garde.

**Piège d'outillage, rencontré en commitant ces mesures.** Le hook pré-commit H.3 (`check_null_exec.py`) **crashe** quand le `python` du shell est celui de l'env ICT : `validate_pr_notebooks.py:128` annote `paths: list[str] | None`, une union PEP 604 évaluée à l'import, qui lève `TypeError: unsupported operand type(s) for |` sur Python 3.9. Or c'est **exactement** la situation de la re-exécution ICT — l'env qui exécute le notebook est py3.9 et se retrouve en tête de `PATH`. Le hook sort en échec (fail-closed, donc rien de dangereux) mais **sans rapport avec le notebook** : committer depuis un shell où py3.9 est actif ne dit rien de la validité de la mesure. Committer avec un `python` ≥ 3.10.

**Prérequis d'env, mesuré lui aussi.** `matplotlib` est **indispensable** (les strates trajectoires / heatmaps / EWS l'importent), et la note d'en-tête de `MyIA.AI.Notebooks/IIT/requirements.txt` décrivait la liste du script de setup en l'**omettant** — un env créé en suivant cette note ne peut pas exécuter la série (constaté : `pyphi39` sur po-2026 en était dépourvu ; `matplotlib 3.9.4` installé, `numpy` resté à 1.26.4, pin préservé). La note est corrigée dans la même PR.

**Reste ouvert (#17185).** Trancher la population au-dessus de 3.9 (73 des 77) : un env pinné **par strate**, ou une passe de re-exécution homogénéisante — dans les deux cas c'est une décision sur l'**artefact d'env**, pas un correctif de notebook.

### Env dédié ICT — `ict-py39` (numpy<2 + torch CPU + `ict`, 2026-11-08, #22297)

L'env `pyphi` ci-dessus ne porte que la strate cœur Φ : il n'a **ni** torch, **ni** le package local `ict`. Or deux exigences supplémentaires sont **orthogonales** au pin py3.9/numpy<2 de `pyphi`, et ne tiennent pas dans l'env py3.13 partagé (numpy 2.x casse pyemd) :

- les strates **LLM/SAE** (ICT-21/22/24, ICT-SAE-JLens, ICT-40a) exigent `torch` + `transformers` ;
- les notebooks qui font `from ict import ...` exigent le **package local** `ict` (simulations, F/Lens, bridges) installé.

L'env dédié `ict-py39` unifie les trois dans **un seul** env Python 3.9, pour exécuter toute la série (cœur Φ **et** LLM/SAE **et** `ict`) sans va-et-vient d'interpréteur.

| Élément | Valeur |
|---------|--------|
| Env conda | `ict-py39`, Python **3.9** — créé par `MyIA.AI.Notebooks/IIT/scripts/setup_ict_env.ps1` (ou `.sh`) |
| Construction | **Cloné de l'env `pyphi`** (hérite `pyemd` 0.5.1 binaire prebuilt + `pyphi` 1.2.0 + numpy<2 + scipy, **sans compilateur**), puis `pip install -e ICT-Series` (package local `ict` + ses deps déclarées) + `pip install torch --index-url …/whl/cpu` + `pip install transformers` |
| Kernelspec | `ict-py39` (« Python 3 (ICT 3.9 dedicated) ») |
| Stack mesurée (2026-11-08, po-2024) | Python 3.9.23 · numpy 1.26.4 · pyphi 1.2.0 · scipy 1.13.1 · pandas 2.3.3 · torch 2.8.0+cpu · transformers 4.57.6 · `ict` (editable) |
| Usage | Exécution locale de toute la série IIT/ICT sous **un** env 3.9. Complément de l'env `coursia-sae` (py3.12) : celui-ci est py3.9 (pin pyphi) et porte le package local `ict` |

**Pourquoi cloner plutôt que créer l'env à zéro.** PyPI ne publie aucun wheel cp39 de `pyemd` 0.5.1 et conda-forge ne livre pas de `gcc` utilisable sur cette machine Windows (`c-compiler` / `m2w64-gcc` ne produisent pas de compilateur fonctionnel, mesure firsthand 2026-11-08) : compiler la sdist de `pyemd` est un impasse. Cloner l'env `pyphi` de base hérite du binaire known-good **pour free** — c'est le seul chemin sans compilateur.

**Prérequis** : l'env `pyphi` doit exister (créé par `setup_pyphi_env.ps1`) ; `setup_ict_env` le clone. **C.2** : une re-exécution sous `ict-py39` fait repasser le `Kernel drift guard` de la même façon que sous `pyphi` (numpy 1.x, même noyau 3.9) — le kernelspec stocké dans le notebook doit être `ict-py39`, et le paramètre `--ExecutePreprocessor.kernel_name=ict-py39` passé explicitement (cf. § « Série IIT/ICT » plus haut).

### Env dédié RVC — `rvc` (py3.10 + rvc-python CPU, 2026-11-15, #26682)

Le carnet `GenAI/Audio/02-Advanced/02-11-SVS-Singing-Voice-RVC.ipynb` (conversion de voix chantée par RVC v2) exige `rvc-python`, qui n'existe pas dans les env partagés et dont les contraintes de pins sont incompatibles d'un env généraliste (numpy ≤ 1.23.5 exigé par fairseq).

| Élément | Valeur |
|---------|--------|
| Env conda | `rvc`, Python **3.10**, dans WSL (Ubuntu) — `conda create -n rvc python=3.10` puis pip (voir ligne Construction) |
| Construction | `pip install rvc-python==0.1.5 numpy<=1.23.5 fairseq==0.12.2 "setuptools<81"` puis `pip install praat-parselmouth soundfile matplotlib` |
| Kernelspec | `rvc-wsl` (wrapper `wsl.exe` + `conda run -n rvc python -m ipykernel`) |
| Stack mesurée (2026-11-15, po-2027) | Python 3.10.21 · rvc-python 0.1.5 · torch 2.4.1+cpu · numpy 1.23.5 · scipy 1.15.3 · praat-parselmouth 0.4.5 · soundfile 0.13.1 |
| Usage | Exécution du carnet 02-11 (SVS/RVC) sur **CPU** — pas de GPU requis ; checkpoint v2 ungated ~55 Mo téléchargé depuis Hugging Face au premier chargement |

**Sémantique du cwd, mesurée.** Papermill exécuté avec le carnet **à son emplacement final** (`02-Advanced/`) démarre le kernel avec cwd = ce répertoire : `Path("assets/...")` résout. En revanche un kernel géré par MCP (`execute_on_kernel`) démarre avec cwd = home WSL — le carnet ne doit donc être exécuté que via Papermill depuis son répertoire, pas cellule par cellule via MCP.

**Recette du siège po-2024 (mesurée 2026-12-31, #36201).** Même stack, autre installeur : ce siège porte Miniforge3 (`~/miniforge3`, conda-forge) et non Miniconda, pour ne pas accepter de termes de service au nom du mainteneur. Un seul écart mesuré par rapport à la ligne Construction : `omegaconf==2.0.6`, dépendance de `rvc-python 0.1.5`, porte une métadonnée (`PyYAML (>=5.1.*)`) que pip ≥ 24.1 refuse — l'env dédié se sert donc de `pip<24.1`.

| Élément | Valeur |
|---------|--------|
| Installeur | Miniforge3 dans `~/miniforge3` (`bash Miniforge3-Linux-x86_64.sh -b -p ~/miniforge3`), dans WSL (Ubuntu) |
| Construction | `conda create -n rvc python=3.10 pip` ; `pip install "pip<24.1"` ; `pip install torch==2.4.1 torchaudio==2.4.1 --index-url https://download.pytorch.org/whl/cpu` ; la ligne Construction ci-dessus, telle quelle ; `pip install praat-parselmouth soundfile matplotlib ipykernel papermill` |
| Kernelspec | `rvc-wsl`, enregistré côté WSL : `python -m ipykernel install --user --name rvc-wsl --display-name "Python 3 (WSL + RVC)"` |
| Stack mesurée (2026-12-31, po-2024) | Python 3.10.22 · rvc-python 0.1.5 · torch 2.4.1+cpu · numpy 1.23.5 · scipy 1.15.3 · fairseq 0.12.2 · faiss-cpu 1.7.3 · praat-parselmouth 0.4.7 · soundfile 0.14.0 · papermill 2.7.0 |
| Exécution (depuis Windows) | `python scripts/notebook_tools/wsl_papermill.py execute <carnet> --kernel rvc-wsl --timeout 3000` (cwd par défaut : le répertoire du carnet) — le venv par défaut du lanceur (`~/coursia-wsl`) lance le noyau `rvc-wsl`, qui porte lui-même l'interpréteur de l'env. Ne pas suivre l'avertissement `[!] kernel 'rvc-wsl' declares venv … -- pass --venv … to match` : un préfixe conda passé à `--venv` échoue, un env conda n'a pas de `bin/activate`. `--timeout` vaut 300 s par défaut, à relever pour une première exécution, qui crée l'env de la section DiffSinger. Mesuré sur le carnet 02-12 entier, sans erreur |
| Exécution (depuis WSL) | `~/miniforge3/envs/rvc/bin/python scripts/notebook_tools/wsl_papermill.py execute <carnet> --kernel rvc-wsl --mode native` (cwd par défaut : le répertoire du carnet) — le lanceur en mode natif, sous l'interpréteur de l'env. Les fichiers écrits par le carnet sont les mêmes que par la ligne précédente, octet pour octet |

### Env dédié DiffSinger — `diffsinger` (py3.10 + DiffSinger CPU, 2026-12-31, #25355)

La section 8 du carnet `GenAI/Audio/02-Advanced/Audio-02-12-Conversion-Voix-Chantee-Python.ipynb` (synthèse de voix chantée) pilote le code amont `openvpi/DiffSinger` (branche `master`, commit `d32e41d`), qui ne tourne pas dans l'env `rvc` : il importe `scipy.signal.kaiser`, une fonction fenêtre que scipy 1.13 a retirée de l'espace de noms `scipy.signal`. **La cellule crée l'env elle-même** (clone de `rvc`, puis pip, puis pins) : aucune installation manuelle n'est due — le préfixe conda est dérivé de l'interpréteur en cours (`Path(sys.executable).parent.parent.parent.parent` — quatre `parent`, de `<préfixe>/envs/<env>/bin/python` jusqu'au préfixe), Miniconda comme Miniforge. La ligne est ici pour la relecture, et pour un siège qui voudrait préparer l'env avant la première exécution.

| Élément | Valeur |
|---------|--------|
| Env conda | `diffsinger`, Python **3.10**, dans WSL (Ubuntu) — `conda create -n diffsinger --clone rvc` puis pip (voir ligne Construction) |
| Construction | `pip install pycwt PyWavelets PyYAML resampy pretty-midi miditoolkit pyloudnorm praat-parselmouth "scikit-image<0.22" jieba webrtcvad g2pM pypinyin munch h5py lightning einops tqdm pandas matplotlib soundfile`, puis `pip install --no-deps numpy==1.23.5 scipy==1.11.4` |
| Code amont | `~/DiffSinger2` (clone de `openvpi/DiffSinger`, branche `master`, commit `d32e41d701aef199e885ac8077f8449a07e0393f`, licence MIT) ; entrée `inference/svs/ds_e2e.py`, config `usr/configs/midi/e2e/opencpop/ds100_adj_rel.yaml` |
| Poids | Ceux de l'espace Hugging Face `Silentlin/DiffSinger` : modèle acoustique `0228_opencpop_ds100_rel`, estimateur de hauteur `0102_xiaoma_pe`, vocodeur `0109_hifigan_bigpopcs_hop128`, chacun avec son `config.yaml` ; 239 Mo au total, téléchargés à la première exécution et contrôlés par sha256 par la cellule |
| Stack mesurée (2026-12-31, po-2027) | Python 3.10.21 · torch 2.4.1+cpu · numpy 1.23.5 · scipy 1.11.4 · lightning 2.6.6 · librosa 0.11.0 · soundfile 0.14.0 |
| Usage | Exécution de la section 8 du carnet 02-12 sur **CPU** — pas de GPU requis ; le carnet reste sous le kernelspec `rvc-wsl` et pilote cet env par sous-processus |

**Siège Miniforge (mesuré 2026-12-31, po-2024, #36201).** La cellule de la section 8 ne porte plus de préfixe en dur : depuis #36366 elle le déduit de `sys.executable` (quatre `parent` depuis `<préfixe>/envs/<env>/bin/python` — `etc/profile.d/conda.sh` et `envs/diffsinger/bin/python` sont calculés à partir de là), donc un siège Miniforge la résout directement, sans lien symbolique `~/miniconda3 -> ~/miniforge3`. Les octets de `assets/02-12-diffsinger-voix.wav` dépendent du siège : des exécutions répétées de ce siège redonnent toujours le même fichier — celui que le carnet embarque depuis #36300 —, différent de celui que le siège po-2027 avait produit auparavant, toutes les mesures imprimées étant égales.

### Env dédié ArgumentAnalysis — `coursia-argumentanalysis` (2026-12-08, #30552)

La série `MyIA.AI.Notebooks/SymbolicAI/ArgumentAnalysis` a son **propre** env conda, distinct de l'env Python partagé du siège. Ce n'est pas une préférence : les deux contraintes ne tiennent pas ensemble dans un même env.

| Élément | Valeur |
|---------|--------|
| Env conda | **`coursia-argumentanalysis`**, Python **3.13.16** (le canon de re-exécution `python3` du siège : 3.13.16 / numpy 2.5.3) |
| Commande de création | `bash MyIA.AI.Notebooks/SymbolicAI/ArgumentAnalysis/scripts/setup_argumentanalysis_env.sh` (ou `.\scripts\setup_argumentanalysis_env.ps1` sous PowerShell) — le script fait `conda create -y -n coursia-argumentanalysis -c conda-forge --override-channels python=3.13.16 pip ipykernel`, puis `pip install -r .../requirements.txt`, puis `python -m ipykernel install --user --name coursia-argumentanalysis --display-name "Python 3.13 (coursia-argumentanalysis, ArgumentAnalysis)"` |
| Kernelspec | **`coursia-argumentanalysis`** — « Python 3.13 (coursia-argumentanalysis, ArgumentAnalysis) ». Les carnets Python de la série le déclarent dans `metadata.kernelspec` |
| Dépendances épinglées | `MyIA.AI.Notebooks/SymbolicAI/ArgumentAnalysis/requirements.txt` — pins exacts du lock de l'image d'apprentissage : `semantic-kernel==1.47.0`, `openai==2.54.0`, `jpype1==1.8.1`, `python-sat==1.9.dev25`, `python-dotenv==1.2.4`, `nest-asyncio==1.6.0`, `requests==2.34.2`, `ipykernel==7.4.0`, `pytest==9.2.0` |
| Stack mesurée (ai-01, 2026-12-08) | Python 3.13.16 · semantic-kernel 1.47.0 · numpy 2.5.5 · openai 2.54.0 · python-sat 1.9.dev25 · jpype1 1.8.0 |

**La raison de l'env dédié : `agent-framework-foundry` et `semantic-kernel` sont incompatibles dans un même env.** Le Python 3.14.3 du siège porte `agent-framework-foundry` 1.10.1, qui exige `azure-ai-projects>=2.2.0,<3.0` (mesure firsthand : 2.3.0 installé) ; or `semantic-kernel==1.47.0` épingle `azure-ai-projects==1.0.0`. La résolution mesurée sur le siège (`pip install --dry-run semantic-kernel==1.47.0`) annonce « Would install azure-ai-projects-1.0.0 » : le passage à 1.47.0 dans l'env partagé **rétrograderait** `azure-ai-projects` et casserait la contrainte d'`agent-framework-foundry`. D'où la règle : **l'env partagé du siège n'est pas monté en version** ; la série prend son env.

**Ce que l'env corrige.** Sous le Python du siège (3.14.3 + semantic-kernel 1.44.1), le décorateur `@kernel_function` réel du plugin de fallacies (`argumentation_lib/_fallacy_workflow_plugin.py`, vendored EPITA-IS) refuse les annotations `Optional` : `TypeError: 'member_descriptor' object is not iterable` à l'import — les six tests one-shot de `scripts/tests/test_argumentation_unmeasured_confidence.py` tombent, et le témoin « contrat avec le vrai décorateur » échoue lui aussi. Mesuré le 2026-12-08 : **7 échecs / 5 succès** sous le Python du siège, **12 succès** sous l'env dédié (SK 1.47.0), et **60 succès** sur les quatre fichiers `scripts/tests/test_argumentation_*.py` runnés sous l'env dédié.

**Ce que le kernelspec change, et ce que ça coûte.** Un changement de `metadata.kernelspec.name` est une modification de métadonnées : aucune cellule de code n'est touchée, donc C.2 (re-exécuter une cellule modifiée) n'est pas déclenchée ; le `Kernel drift guard` refuse par ailleurs tout changement de `kernelspec.name` sans acceptation écrite (celle-ci est dans le body de la PR #31140).

**Pourquoi les sorties committées restent celles de `main`.** La ré-exécution des 38 carnets Python sous l'env dédié a été menée (0 erreur, `execution_count` renseigné partout) : elle **reproduit les sorties de `main` à l'identique sur 33 carnets** ; sur 5 (`Argumentation-03`, `03c`, `04b`, `06`, `07b`), la seule différence est **l'ordre d'itération d'un ensemble** — l'itération d'un `set` de chaînes dépend du seed de hachage du processus, donc l'ordre **n'est pas reproductible d'une exécution à l'autre** (mesuré : deux exécutions successives n'y donnent pas le même ordre). Ces 5 différences ne sont **pas committées**, pour deux raisons mesurées par les gardes :

- la **parité des jumeaux** (`scripts/notebook_tools/check_twin_parity.py`) compare, pour chaque paire, le **blob-sha de chaque côté** à son attestation : re-exécuter un seul côté invalide l'attestation de ce côté et fait passer la paire en `DRIFT_INTRODUCED` ;
- la **conformance Rust** (`scripts/notebook_tools/check_rust_conformance.py`) compare les sorties des jumeaux Rust et Python, texte à l'ordre près : un ordre différent d'un `set` suffit à la faire rougir.

Autrement dit : tant que les jumeaux C# et Rust portent les sorties de `main`, **les sorties Python doivent rester celles de `main`**. Une fournée qui re-exécute doit re-exécuter **les deux côtés dans la même fournée** (et ré-attester les paires avec `check_twin_parity --update`) — c'est un chantier distinct de la création de l'env.

### Stack ML training (coursia-ml-training, vérifié 2026-05-06)

- Python 3.11.15
- PyTorch 2.11.0+cu126 (CUDA 12.6 active sur RTX 4090)
- sklearn 1.8.0, scipy 1.17.1, pandas 3.0.2
- hmmlearn (regime detection)
- pyarrow (parquet cache)

### Usage (ai-01)

**Direct execution** (recommande pour scripts long-running) :

```powershell
& "$env:USERPROFILE\miniconda3\envs\coursia-ml-training\python.exe" train_moe.py --symbol SPY --regime-method hmm --n-folds 5 --seed 42
```

**Activation interactive** :

```powershell
conda activate coursia-ml-training
python train_moe.py ...
```

**Background avec log** :

```bash
nohup "$USERPROFILE/miniconda3/envs/coursia-ml-training/python.exe" train_moe.py ... > run.log 2>&1 &
```

### Pourquoi un env Conda dédié ?

Sur ai-01, le Python 3.14 système est instable : scipy DLL corruption récurrente, conflits pip Python 3.12 vs 3.14, `~cipy/` résidus après force-reinstall ratés. L'env Conda `coursia-ml-training` est l'env de référence stable pour le training ML, configuré expressément avec PyTorch CUDA pour la RTX 4090.

Incident 2026-05-06 : training MoE tenté directement sur Python 3.14 système : `scipy DLL load failed` → `sklearn force-reinstall denied`. Résolution : utiliser l'env Conda dédié. D'où la règle F (cf [env-python-reparation.md](env-python-reparation.md)).

**Réflexe coordinateur** : avant tout dispatch ML training local, vérifier que le script utilise `coursia-ml-training`. Si un agent rapporte un `ImportError` ML (sklearn, scipy, torch), premier debug = "tu as utilisé l'env Conda `coursia-ml-training` ?".

### po-2025 (inventaire complet, 2026-05-23)

**Machine**: MSI GE76 Raider, RTX 3080 Ti Laptop 16GB, **CPU-only strict** (11 crashes GPU). Windows 11 Pro Build 26200.

#### Python PATH piège

`python` sur PATH = MS Store Python 3.13 (`%USERPROFILE%\AppData\Local\Microsoft\WindowsApps\...\python.exe`). Le kernel Jupyter `python3` = conda base (`C:\ProgramData\miniconda3\python.exe`). Pour papermill : utiliser **toujours** le chemin complet du binaire cible.

#### Conda environments

| Env | Python | Path | Usage |
|-----|--------|------|-------|
| base (ProgramData) | - | `C:\ProgramData\miniconda3` | Conda système |
| base (user) | - | `%USERPROFILE%\miniconda3` | Conda user |
| coursia-ml-training | 3.12 | `%USERPROFILE%\.conda\envs\...` | ML training (torch CPU-only) |
| epita_symbolic_ai | 3.12 | `%USERPROFILE%\.conda\envs\...` | SemanticWeb Python (rdflib, owlready2, pyshacl) |
| mcp-jupyter | 3.10 | `%USERPROFILE%\.conda\envs\...` | MCP Jupyter server |
| mcp-jupyter-py310 | 3.10 | `%USERPROFILE%\.conda\envs\...` | Papermill execution (Tweety, SW Python, Lean Python, GT) |
| mcp-markitdown | - | `%USERPROFILE%\.conda\envs\...` | Document conversion |
| mcp-powerpoint | - | `%USERPROFILE%\.conda\envs\...` | PPTX handling |
| projet-is-roo-new | - | `%USERPROFILE%\.conda\envs\...` | Roo dev |

#### .NET

- SDKs : 8.0.x, 9.0.x, 10.0.x
- dotnet-interactive : **1.0.617701** au dernier inventaire (2026-05-23) — canon fleet **1.0.712001** depuis le 02/10/2026 (cf [tableau des versions](#version--canon-10712001-depuis-le-02102026-decision-18766)) ; re-mesure demande sur #18766, mise a niveau si differe
- Kernels : `.net-csharp`, `.net-fsharp`, `.net-powershell`

#### Jupyter kernels (10 registered)

| Kernel | Type | Executable via |
|--------|------|----------------|
| python3 | Python (conda base) | Papermill |
| .net-csharp | .NET 9.0 | Papermill (`notebook_tools.py execute --kernel .net-csharp`) |
| .net-fsharp | .NET | Papermill (`notebook_tools.py execute --kernel .net-fsharp`) |
| .net-powershell | .NET | Papermill (`notebook_tools.py execute --kernel .net-powershell`) |
| conda-torch | Python (torch) | Papermill |
| lean4 | Lean 4 (v4.29.1 Windows) | `notebook_tools.py execute` (in-process Papermill, translator Python enregistre) |
| lean4-wsl | Lean 4 (v4.11.0 WSL) | `notebook_tools.py execute` (non re-mesure c.10024 ; laisser en l'etat si doute) |
| python3-wsl | Python (WSL 3.12) | wsl_papermill.py |
| smartcontracts | Python | Papermill |
| python3-lean | Python 3.13.x (CPython canonique série Lean, cf #17476) | Papermill |

**Écart de compte non résolu** : l'intitulé annonce « 10 registered », la table en liste **9**. **Mise à jour 2026-12-04** : po-2025 n'est **plus** un siège non joignable — la machine est revenue et sa lane y a mesuré et réparé le volet machine (point 1) de #23997 le 2026-12-04 (41 enregs mesurés, 2 pointeurs morts retirés avec sauvegarde, 39 enregs après ; [commentaire](https://github.com/jsboige/CoursIA/issues/23997#issuecomment-7420806777)). Ce relevé porte sur la **classe #23997** (les `argv[0]` sous chemin temporaire), pas sur le décompte de l'inventaire de 2026-05-23 : l'écart 10-vs-9 reste donc **non tranché** — ni le 10 ni le 9 ne sont corrigés ici. Un relevé `jupyter kernelspec list` complet sur le siège le tranchera. Ne pas citer l'un des deux comme mesuré.

**Note** : la colonne *Executable via* disait « MCP Jupyter cell-by-cell » pour les kernels `.net-*` et `lean4*`. C'etait faux pour `.NET` (Papermill execute `.net-csharp` firsthand, cf L19-21 et la mesure nuget ci-dessus) et **ne s'applique pas** au chemin recommande : le MCP `jupyter-papermill` hang (#835) et ignore `kernel_name` (#5211) — il ne doit **jamais** etre le chemin de re-exec cite dans cette table. Pour `lean4`/`lean4-wsl`, le chemin `notebook_tools.py execute` (Papermill in-process avec translator enregistre, `notebook_tools.py` L1139-1179) est le mecanisme reel ; non re-mesure ce cycle, ne pas affirmer sans mesure.

#### Papermill : env de reference

```bash
# Python notebooks : mcp-jupyter-py310
/c/Users/jsboi/.conda/envs/mcp-jupyter-py310/python.exe -m papermill <nb> <out>

# WSL notebooks : wsl_papermill.py
python scripts/notebook_tools/wsl_papermill.py execute <nb>

# .NET : Papermill via l'outil du depot (cf L19-21 — Papermill execute bien .net-csharp)
python scripts/notebook_tools/notebook_tools.py execute <nb> --cell-by-cell --kernel .net-csharp

# Lean (Windows) : notebook_tools (in-process Papermill)
python scripts/notebook_tools/notebook_tools.py execute <nb>
```

#### MCP jupyter-papermill HANG (bug #835) : bascule directe timeout-wrappée, JAMAIS bloquer (HARD)

**Il existe DEUX chemins d'exécution notebook** : (1) le MCP `jupyter-papermill` (cell-by-cell), (2) **papermill/nbconvert en direct** via `notebook_tools` / les binaires ci-dessus. En theorie interchangeables ; en pratique le chemin (2) direct est **le seul recommande** — le MCP (1) hang (#835) et ignore `kernel_name` (#5211), cf regle ci-dessous.

**Le MCP est un piège (bug #835, CLOSED mais reproductible 2026-07-01)** : `mcp__jupyter-papermill__*` peut **bloquer 6 h+ sur un appel `execute`/`manage_kernel` et tuer la session** (root cause = **stdout buffering** qui bloque le spawn Claude Code — ce n'est PAS un serveur mort, donc **un restart ne corrige rien**). Le tracker « PR #660 » cité par erreur dans des cycles antérieurs = GPU-training checkpoints, **sans rapport**.

**Règle (mandat user 2026-07-01)** :
1. **NE JAMAIS appeler naïvement `mcp__jupyter-papermill__*`.** Pour (re-)exécuter un notebook, un agent **bascule IMMÉDIATEMENT** sur `nbconvert --execute` / `python -m papermill` / `notebook_tools`, **wrappé dans un `timeout`** (child process contrôlable, contrairement au pipe MCP qui peut hang). Il **NE bloque JAMAIS** en attendant le MCP.
2. **Preuve que le direct suffit** : Infer-24 (#4710) + Search-13 (#4713) exécutés `nbconvert --execute` exit 0 alors que le MCP était HS.

```bash
# Fallback direct timeout-wrappé (kernel .net-csharp ou python3) — JAMAIS le MCP :
timeout 600 jupyter nbconvert --to notebook --execute --inplace --ExecutePreprocessor.kernel_name=.net-csharp <nb>
timeout 600 /c/Users/jsboi/.conda/envs/mcp-jupyter-py310/python.exe -m papermill <nb> <out>   # python3
```

**Correctif config #835 (par machine worker, dans `.mcp.json`)** : forcer stdout non-bufferisé — `python -u` + `PYTHONUNBUFFERED=1` (+ `--offline`) sur le serveur MCP. Action **user-hand / par-machine** (ai-01 ne configure pas le `.mcp.json` des workers) ; le correctif **définitif** upstream vit dans `roo-extensions` (cross-team). En attendant, la bascule `nbconvert` timeout-wrappée est **obligatoire**, pas optionnelle.

Un worker **oisif une demi-journée** parce que « le MCP hang » = **échec coordinateur** (coordinator-discipline Règle 4/5 : une lane ne s'arrête jamais), jamais un état worker acceptable.

#### MCP execute_notebook async ignore kernel_name (bug #5211) : nbconvert CLI explicite = chemin canonique

**Le MCP `execute_notebook` mode async IGNORE le paramètre `kernel_name`** et utilise le kernelspec stocké dans le notebook (typiquement `python3` = `WindowsApps\Python313`, qui n'a **pas pymc/pyphi/dowhy**) → `NameError` silencieux car la cellule d'import avale l'`ImportError`. Le mode sync honore `kernel_name` mais bloque ~10 min (risque crash session). Les deux modes MCP sont donc **inutilisables** pour forcer un kernel env-spécifique.

**Décision ai-01 (msg-g5awy3, 2026-07-03) — chemin canonique de re-exec kernel-spécifique** : `jupyter nbconvert --execute --inplace --ExecutePreprocessor.kernel_name=<k>` en background (`run_in_background:true`), **JAMAIS le MCP** pour les notebooks nécessitant un env précis (coursia-ml-training, pyphi, lean4-wsl, .net-csharp). Validé firsthand sur 10 notebooks #3436 ce cycle (PyMC/IIT/Probas/GenAI/ML, 0 NameError).

```bash
# Kernel env-spécifique (force le kernel, indépendant du kernelspec stocké) :
jupyter nbconvert --execute --to notebook --inplace \
  --ExecutePreprocessor.kernel_name=coursia-ml-training \
  --ExecutePreprocessor.timeout=900 <nb>.ipynb
```

**Gotcha subprocess CLI (découvert PT_07 #5245, 2026-07-03)** : si le notebook appelle un **CLI empaqueté dans l'env** via `subprocess.run(["<cli>", ...])` (ex `rewardspy`, `dot`, `lean`), le bare `jupyter nbconvert` hérite d'un PATH **sans** le `Scripts\` de l'env → `FileNotFoundError [WinError 2]`. Fix = wrapper avec **`conda run -n <env> jupyter nbconvert ...`** (active l'env = PATH complet avec `Scripts\`). Sans ça, la cellule subprocess fail même si le notebook tournait en interactif Jupyter.

#### SmartContracts (8/14 groups, maj 2026-05-23)

Packages installes dans mcp-jupyter-py310 : web3, py-solc-x, pycryptodome, py_ecc, phe, tenseal, mpyc, xrpl-py, python-bitcoinlib, vyper, tabulate.

**Groupes EXECUTABLES** (8/14) : SC-0, SC-11, SC-15, SC-16-17, SC-19, SC-20, SC-21-23, SC-25.

**Groupes BLOQUES** (6/14) : SC-1 (Foundry/forge), SC-2-10 (anvil), SC-12-14 (Foundry testing), SC-18 (Vyper+anvil), SC-24 (sepolia .env), SC-26 (anvil+phe).

Installation : `python MyIA.AI.Notebooks/SymbolicAI/SmartContracts/setup_env.py`.

#### Install scripts dans le repo

| Script | Usage |
|--------|-------|
| `SymbolicAI/SmartContracts/setup_env.py` | Installe deps SmartContracts (phases 0-6), setup WSL Foundry |
| `SymbolicAI/Lean/scripts/validate_lean_setup.py` | Valide env Lean (elan, lean4-jupyter, kernel, openai) |
| `SymbolicAI/Lean/scripts/setup_wsl_python.sh` | Setup WSL Python pour lean4-wsl kernel |

### po-2023 (inventaire kernels, 2026-08-10)

**Machine** : hôte des services GenAI Image/Audio/Video (8 services Docker), RTX 3080 + eGPU RTX 3090, 40 GB VRAM (16 + 24) — cf [cluster-agents.md](cluster-agents.md) L10. **po-2023 n'est PAS CPU-only** : la mention « CPU-only strict » de ce fichier (L114) appartient à **po-2025** (MSI GE76 Raider, 11 crashes GPU), et c'est la seule machine du cluster ainsi caractérisée. Ne pas router par famille sur cette base.

#### Jupyter kernels (12 registered)

Relevé `jupyter kernelspec list` firsthand sur po-2023, 2026-08-10.

| Kernel | Type | Usage |
|--------|------|-------|
| `.net-csharp` | .NET Interactive | notebooks C# (ML, Sudoku, Probas, SymbolicAI .NET) |
| `.net-fsharp` | .NET Interactive | notebooks F# |
| `.net-powershell` | .NET Interactive | notebooks PowerShell |
| `python3` | Python (Windows) | notebooks Python natifs |
| `python3-wsl` | Python (WSL) | notebooks Python côté WSL |
| `lean4-wsl` | Lean 4 (WSL) | `SymbolicAI/Lean` |
| `gametheory-wsl` | Python (WSL + OpenSpiel) | `GameTheory` |
| `mcp-jupyter-py310` | Python 3.10 | exécution Papermill (env de référence) |
| `acestep-venv` | Python (venv) | GenAI Audio — ACE-Step |
| `dia-tts` | Python (venv) | GenAI Audio — Dia TTS |
| `bonsai-gpu` | Python (GPU) | notebooks GPU |
| `cleanenv-k` | Python (env propre) | tests d'isolation de dépendances |

**Couverture des trois kernels installables partout** (règle F / H.2) : .NET Interactive **OK**, Python **OK**, Lean 4 **OK** (via WSL). Aucun contournement « kernel not available locally » n'est recevable sur cette lane.

### po-2028 (inventaire kernels, 2026-10-20)

Machine `MYIA-PO-2028` — poste qui **remplace `po-2026`** (décision actée par ai-01 le 2026-10-20). Windows 11 Pro 10.0.26300, i7-12700H, **63,8 Go RAM**, GPU **RTX 3070 Ti Laptop (8 192 MiB)**, `C:` 741 Go libres. WSL2 présent (default `docker-desktop`), Docker Desktop installé. Le poste a été livré **vierge côté dev** : ni Python, ni Conda, ni .NET SDK, ni Jupyter — la toolchain a été remontée de zéro (`jsboige/CoursIA#21603`).

#### SDKs et dotnet-interactive

| Élément | Valeur mesurée |
|---------|----------------|
| SDKs | 8.0.426 · 9.0.319 · 10.0.402 — installés **per-user** via `dotnet-install.ps1` : les paquets `winget` `Microsoft.DotNet.SDK.*` n'ont **pas** de scope `user` (`No applicable installer found`) |
| `dotnet-interactive` (outil global) | **1.0.712001** — `dotnet tool list -g` et `dotnet interactive --version` = `1.0.712001+df4e5cbc…` (**le même hash de build** que po-2026, po-2027 et ai-01) |
| Hôte de l'outil | `tools/net10.0/any/`, Roslyn embarqué 5.0.25.56712 |
| Noyaux Jupyter | `.net-csharp` · `.net-fsharp` · `.net-powershell` (kernelspecs globaux) |

#### Python

| Env | Python | Usage |
|-----|---------|-------|
| `mcp-jupyter-py313` | 3.13.16 | exécution Papermill (`papermill` 2.7.0, `jupyterlab` 4.6.4, `ipykernel` 7.4.0) |

Créé via `conda-forge --override-channels` : les canaux Anaconda par défaut exigent l'acceptation de leurs **ToS**, non acceptées ici — accepter une licence à la place de l'org n'est pas un geste d'agent, et c'est déjà la convention du dépôt pour l'env `pyphi`.

#### Divergence mesurée le 2026-10-20 : le stamp `language_info.version` était **12.0**, pas 13.0

> **État au 2026-10-23 : non reproduite.** La sous-section « Re-mesure du 2026-10-23 » ci-dessous rend `13.0` par les deux chemins, sur un carnet neuf, sous le même build. Ce qui suit décrit la mesure du 2026-10-20 et les tests qui l'ont accompagnée ; rien n'en est retiré.
>
> **État au 2026-10-29 : critère 1 de #21691 clôturé.** La sous-section « Clôture du critère 1 de #21691 » épuise les configurations de démarrage : aucune ne reproduit `12.0`, et l'état de l'époque n'est pas reconstructible. La cause est déclarée **irréductible avec sa preuve**, ce qui est la seconde branche du critère.

**Fait mesuré le 2026-10-20** : une exécution réelle d'un carnet `.net-csharp` sur ce poste, sous le **canon 1.0.712001** (même hash de build que les autres machines), émet `language_info.version` = **`12.0`** — là où ai-01 mesure `13.0` sous le même build.

C'est une divergence de **plus** dans la flotte, du même type que celles que cette matrice a déjà attrapées (#11157 po-2024, #18766 po-2026, po-2027) : elle n'est visible que par une **mesure**, jamais par la réponse de la commande.

**Suivi** : cette divergence est suivie par l'issue **#21691**, au même titre que #11157 et #18766 pour les précédentes. La cause du 2026-10-20 reste **non établie** ; l'issue porte les variables réfutées, la reproduction et les critères de résolution. Le fait qu'elle ne se reproduise plus au 2026-10-23 ne la clôt pas : une divergence qui disparaît sans cause mesurée n'est pas une divergence réparée, et le guard garde son asymétrie `12.0 -> 13.0`. **Mise à jour du 2026-10-29** : la cause n'est pas réparée, elle est désormais **irréductible par mesure** (matrice de démarrage exhaustive ci-dessous) — c'est la seconde branche du critère 1 de #21691, et le guard conserve son asymétrie.

**Variables testées et réfutées** — chaque test est une exécution réelle du noyau, stamp relu dans la métadonnée du carnet :

| Variable testée | Résultat |
|------------------|----------|
| SDK 8.0.426 présent (le **plus bas** installé) | masquer le répertoire `sdk/8.0.426` ne change **rien** : stamp toujours `12.0` |
| SDK résolu par `global.json` (pin `10.0.402`) | stamp toujours `12.0` |
| `argv` du kernelspec (muxer `dotnet interactive jupyter` vs apphost `dotnet-interactive.exe`) | stamp toujours `12.0` dans les deux cas |
| Roslyn livré par SDK | 8.0.426 → 4.11 · 9.0.319 → 4.14 · 10.0.402 → 5.9 · tool store → 5.0.25 |

#### Re-mesure du 2026-10-23 : la divergence ne se reproduit pas

Deux chemins mesurés le même jour, tous deux à **`13.0`** :

| Chemin | Ce qui est relu | Résultat |
|--------|-----------------|----------|
| Handshake — `jupyter_client.KernelManager('.net-csharp')`, `wait_for_ready`, `kernel_info()` | `language_info.version` du message de bienvenue, hors Papermill | **`13.0`** |
| Exécution canonique du dépôt — `python scripts/notebook_tools/notebook_tools.py execute <carnet> --kernel .net-csharp` sur un carnet neuf | `metadata.language_info.version` du carnet écrit (`execution_count: 1`, 2 sorties) | **`13.0`** |

Le second chemin est **celui qui avait produit le `12.0`** le 2026-10-20 : sous le même build `1.0.712001+df4e5cbc…`, il rend désormais le stamp canon. Variables re-testées ce jour-là, **toutes inertes** : `global.json` pinnant 8.0.426, puis 9.0.319, puis 10.0.402 (`rollForward: disable`) → `13.0` dans les trois cas ; Roslyn embarqué par l'outil = **5.0.0.0**, et le noyau émet quand même `13.0` — la version de langage est donc **pincée par .NET Interactive**, ni dérivée du SDK ni de Roslyn.

**Ce qui a changé entre les deux mesures reste non établi**, et c'est écrit ici comme tel : aucune variable de l'époque ne la restitue. L'hypothèse qui avait cours — le stamp suivrait le SDK **visible** au démarrage du noyau (SDK 8 → C# 12, SDK 9/10 → C# 13, plafond de l'outil) — est **réfutée** par la re-mesure du paragraphe précédent, qui est exactement le test qu'elle demandait : `global.json` pinnant `8.0.426` (`rollForward: disable`) laisse le stamp à `13.0`, et le pinner à `9.0.319` ou `10.0.402` ne le fait pas bouger davantage. Le SDK résolu est donc **inerte** sur ce stamp ; la version de langage est pincée par .NET Interactive. La cause du `12.0` du 2026-10-20 reste **non établie** — ce qui est une conclusion, pas une hypothèse en attente.

**Défaut distinct, mesuré et réparé le 2026-10-23** : `C:\Program Files\dotnet\` est un **reste d'installation runtime seul** (`dotnet.exe`, `host/`, `shared/`, **sans `sdk/`**) à la position 6 du PATH **machine** — donc prioritaire sur toute entrée du PATH utilisateur, où vivent réellement les SDK 8.0.426 / 9.0.319 / 10.0.402 et les runtimes AspNetCore 8/9/10. Conséquence : `dotnet` résout ce muxer, `dotnet --list-sdks` rend **vide**, `dotnet tool list -g` répond `The application 'tool' does not exist or is not a managed .dll or .exe`, et **tout** démarrage de noyau .NET meurt (`Kernel died before replying to kernel_info`). Réordonner le PATH **utilisateur** ne peut pas réparer la panne, puisque le PATH machine précède toujours. Réparation appliquée **sans élévation** : `argv[0]` du kernelspec `.net-csharp` pointe la racine réelle (`…\AppData\Local\Microsoft\dotnet\dotnet.exe`), kernelspec sauvegardé et checksummé avant édition, acceptance prouvée sous le PATH par défaut **inchangé** (`13.0`, `rc=0`). La réparation durable — retirer l'entrée morte du PATH machine — demande une élévation, donc **l'utilisateur**.

**Conséquence opérationnelle, re-mesurée** : la table `CANONICAL_LANGUAGE_TRANSITIONS` du `Kernel drift guard` n'accepte que la transition `12.0 -> 13.0` ; la transition inverse `13.0 -> 12.0` **reste rouge**, et cette asymétrie est conservée — elle est le filet qui rattraperait un retour du défaut.

**Règle de la lane `myia-po-2028:CoursIA-2` — levée le 2026-10-23, avec sa raison.** Elle interdisait de ré-exécuter un carnet .NET dont la base est stampée `13.0` (le poste le transformait en `12.0` et rougissait le guard). Elle est **levée** parce que le fait qui la fondait ne se reproduit plus par le chemin canonique, mesuré sur un carnet neuf le 2026-10-23. La levée est **bornée** : la première ré-exécution en lot se limite à **5 à 10 carnets** .NET, et leurs stamps relus sont consignés dans **#21691** avant d'ouvrir la lane au volume — un carnet neuf n'est pas le corpus, et c'est le corpus qui tranchera. Critère de ré-armement, écrit comme un fait mesurable et non comme une appréciation : **un seul stamp `12.0` produit par le chemin canonique** sur ce poste ⇒ la règle revient, et #21691 se rouvre avec la reproduction en main.

#### Clôture du critère 1 de #21691 : matrice de démarrage exhaustive, 2026-10-29

Le critère 1 demandait d'isoler la cause du `12.0`, **ou** de déclarer la cause irréductible avec sa preuve. La mesure du 2026-10-29 tranche par la seconde branche : **aucune configuration de démarrage survivante ne reproduit `12.0`**, et toutes celles qui démarrent émettent `13.0`.

Le protocole est celui du 2026-10-20, rejoué avec le kernelspec d'origine reconstitué à l'identique — `argv` = `["dotnet","interactive","jupyter","--default-kernel","csharp","{connection_file}","--http-port-range","2048-3000"]`, **sans** bloc `env` (sha256 `fcf810b3…`, le spec sauvegardé le 2026-10-23, identique à celui que #22091 a enregistré) — puis quatre variantes, chacune exécutant réellement un carnet neuf et relisant `metadata.language_info.version` :

| # | `argv[0]` | `DOTNET_ROOT` au lancement | Résultat |
|---|-----------|---------------------------|----------|
| A | `dotnet` (résolu par PATH → `C:\Program Files\dotnet\dotnet.exe`, runtime seul) | hérité | **le noyau meurt en ~4 s**, aucun `language_info` — `dotnet --version` échoue lui-même : *The command could not be loaded* |
| B | muxer per-user `…\AppData\Local\Microsoft\dotnet\dotnet.exe` | hérité (`…\AppData\Local\Microsoft\dotnet`) | **`13.0`**, Roslyn **`5.0.0.0`** |
| C | apphost `…\.dotnet\tools\dotnet-interactive.exe` | hérité (idem) | **`13.0`**, Roslyn **`5.0.0.0`** |
| D | apphost `…\.dotnet\tools\dotnet-interactive.exe` | **vidé** | **le noyau meurt** |
| E | apphost `…\.dotnet\tools\dotnet-interactive.exe` | forcé à `C:\Program Files\dotnet` | **le noyau meurt** |

Les deux variantes qui répondent rendent donc le stamp canon, et **la même Roslyn `5.0.0.0`** ; les trois autres meurent avant de répondre, ce qui n'est pas un stamp divergent mais une absence de noyau. Il n'existe par conséquent **aucun état de lancement atteignable sur ce poste qui produise `12.0`**.

**Ce que la mesure élimine, et ce qu'elle ne peut pas rendre.** Elle élimine l'hypothèse d'un build plus ancien. Le store ne contient **qu'une** version de `microsoft.dotnet-interactive`, `1.0.712001`, modifié le 2026-10-20 à 21:00 (apphost à 15:56), et le cache NuGet `microsoft.dotnet-interactive` est absent du poste — vérifié le 2026-10-29, si bien qu'aucun second build n'a de chemin de résolution. Or le `12.0` a encore été mesuré le **2026-10-22**, après cette date : aucun autre build n'a donc pu le produire. Elle **ne peut pas** restituer l'état réel du 2026-10-20 : l'ordre du PATH, la valeur alors effective de `DOTNET_ROOT` et le jeu de runtimes de ce jour-là ne sont pas reconstructibles depuis aujourd'hui, et c'est cette limite — non une hypothèse en attente — qui rend la cause **irréductible**. L'énoncé honnête est donc : le fait est mesuré les 20 et 22 octobre, il n'est plus reproductible par aucun chemin le 29, et l'état qui le produisait n'existe plus.

**Défaut de code trouvé en chemin, et qui explique pourquoi la réparation de code seule n'aurait pas suffi.** `_dotnet_env.sdk_bearing_dotnet_root()` (`scripts/notebook_tools/environnement/_dotnet_env.py`, introduit par #17361/#18310, commit `b71180127` du 2026-09-29) ne réparait que le cas « `DOTNET_ROOT` **défini mais sans `sdk/`** » : quand la variable était **absente ou vide** *et* qu'aucun `dotnet` ne se trouvait sur le `PATH`, la fonction rendait `None` et **aucun override n'était posé** — l'état de la variante D, où le noyau meurt. Le trou est depuis corrigé : la fonction sonde désormais les racines connues quand la racine effective est inconnue (#23972 ; tests `scripts/notebook_tools/tests/test_dotnet_env.py`). Sur ce poste, `DOTNET_ROOT` vaut aujourd'hui `…\AppData\Local\Microsoft\dotnet` **dans le shell et dans l'environnement utilisateur** (HKCU), donc la fonction n'est même pas sollicitée : ce qui tient le poste, ce n'est pas le filet de code mais le bloc `env` du kernelspec posé le 2026-10-23 **et** cette variable utilisateur. Le trou valait pour une machine où la variable serait absente ; il est nommé ici, corrigé en #23972, et n'est pas la cause du `12.0`.

**Conséquence opérationnelle — la fenêtre bornée du 2026-10-23 s'ouvre.** La règle de lane ci-dessus conditionnait la reprise des ré-exécutions .NET en lot à des stamps relus consignés dans #21691. Ce sont les variantes **B et C** qui les fournissent, sur carnet neuf et sous le kernelspec courant : **`13.0`**, deux fois. Le chemin canonique du dépôt est donc praticable sur ce poste pour les 5 à 10 carnets de la première fenêtre, et le critère de ré-armement reste inchangé : **un seul** stamp `12.0` produit par le chemin canonique ⇒ la règle revient.

#### Exécuteurs et chemins

- Python : `python -m papermill` / `jupyter nbconvert --execute --inplace` — **jamais** le MCP `jupyter-papermill` pour l'exécution (#835) ; chemin canonique du dépôt : `scripts/notebook_tools/notebook_tools.py execute <nb>`.
- .NET : `scripts/notebook_tools/notebook_tools.py execute <nb> --cell-by-cell --kernel .net-csharp` — **vérifié** : 0 erreur, 27,5 s.
- Le MCP `jupyter-papermill` est câblé sur ce poste (scope user) pour l'**édition** des carnets (`NotebookEdit` est `deny` au harnais) ; son handicap #835 (stdout bufferisé) reste : `python -u` + `PYTHONUNBUFFERED=1` sont posés.

### Autres machines (po-2024/26)

Inventaire kernels non encore relevé (po-2024 et po-2026 — ce dernier poste est remplacé par po-2028, dont l'inventaire est décrit ci-dessus). Vérifier aussi l'env Conda dédié ou son venv équivalent : la mémoire est spécifique ai-01 mais le pattern (env dédié ML) est cluster-wide. Relever via `conda env list` **et** `jupyter kernelspec list` sur chaque machine.

### GenAI GPU stack : triton-windows + bitsandbytes

Les notebooks GenAI GPU (ex. [Video/Video-02-5-Video-Audio-Conjoint-Python](../../MyIA.AI.Notebooks/GenAI/Video/02-Advanced/Video-02-5-Video-Audio-Conjoint-Python.ipynb), #2891) utilisent `triton` (JIT de kernels) et `bitsandbytes` (quantization INT4/NF4). `torch` embarque son runtime CUDA (`torch.cuda.is_available()=True` marche SANS le Toolkit), mais triton/bnb ont besoin de plus :

| Besoin | Fourni par |
|--------|-----------|
| Detection CUDA par triton (`ptxas` + `cuda.h` + `cuda.lib`) | pip wheels `nvidia-cuda-nvcc-cu12` + `nvidia-cuda-runtime-cu12` |
| Compilateur C hote pour le JIT triton (`driver.c`) + bnb | `CC` env ; triton-windows embarque un TinyCC (`triton/runtime/tcc/tcc.exe`) |

**Piège Windows** : si Python et ses paquets sont en **user site-packages** (`%APPDATA%\Python\PythonXX\site-packages` — cas quand `C:\PythonXX\Lib\site-packages` exige admin), `sysconfig['platlib']` pointe sur la base. L'auto-detection de triton (`find_cuda_pip`) et de son TinyCC (`get_cc`) ratent alors. Symptomes : `RuntimeError: Failed to find CUDA` (triton) et `Failed to find C compiler. Please specify via CC` (triton + bnb).

**Fix sans UAC** (canonical triton-windows, prefere a un system Toolkit install) : un `usercustomize.py` en user site-packages injecte `CUDA_HOME` + `CC` au demarrage de chaque interpreteur Python. Exemple (po-2023, 2026-06-16, pour #2891) :

```python
# %APPDATA%\Python\Python313\site-packages\usercustomize.py
import os, site
base = site.getusersitepackages()
if os.path.isdir(os.path.join(base, "nvidia")):
    os.environ.setdefault("CUDA_HOME", os.path.join(base, "nvidia"))
if os.path.isfile(os.path.join(base, "triton", "runtime", "tcc", "tcc.exe")):
    os.environ.setdefault("CC", os.path.join(base, "triton", "runtime", "tcc", "tcc.exe"))
```

`setdefault` => n'ecrase jamais une valeur explicite ; n'affecte que les processus Python (pas de risque global `CC` pour les builds non-Python) ; no-op sur les machines sans les wheels. Test froid (G.2) : vider `~/.triton/cache` puis executer un kernel triton -> `max err = 0` vs torch sur le GPU.

## WSL kernels (Lean / GameTheory / OpenSpiel)

Notebooks dans `GameTheory/` et `SymbolicAI/Lean/` requierent un kernel WSL spécifique :

- `Python (GameTheory WSL + OpenSpiel)` pour GameTheory
- `Python 3 (WSL)` ou `Lean 4 (WSL)` pour SymbolicAI/Lean

Pièges : backslashes consommés par WSL shell, paths sans séparateurs, kernel timeout 60s cold start, heredoc variables interpolées. Wrapper bash obligatoire (Python wrapper ne marche PAS).

Detail diagnostic + workarounds : [.claude/rules/wsl-kernels.md](../../.claude/rules/wsl-kernels.md) + [docs/wsl-kernels-detail.md](wsl-kernels-detail.md).

## Lean prover LLM endpoints

Le multi-agent Lean prover (`MyIA.AI.Notebooks/SymbolicAI/Lean/agent_tests/prover/`) consomme des endpoints OpenAI-compatible. Cles et URLs stockees dans `MyIA.AI.Notebooks/SymbolicAI/Lean/.env` (gitignored).

| Provider type | Comportement attendu | Quand utiliser |
|---------------|----------------------|----------------|
| **Powerful reasoning** (e.g. GLM-5.1) | Heavy thinking : ~99% des completion_tokens en `reasoning_content`. Necessite `max_tokens >= 8192` et `timeout >= 300s` par call. | Multi-step proof discovery, theoremes non-triviaux |
| **Fast/modest** (e.g. le vLLM local, servi sous l'alias `qwen3.6-35b-a3b` ; modèle chargé : Swift 1.5, dense 27B, cf [cluster-agents.md](cluster-agents.md)) | Moins de thinking, plus rapide (~5s/293 tokens, mesure de mai 2026 non refaite sur Swift). | Validation lemma, sorry guard, étapes routine |
| **Openrouter** (Sonnet/Gemma fallback) | Free tier rate-limited. | Backup powerful quand endpoint principal down |
| **Anthropic direct** | Reserve si on ajoute un client natif (le framework actuel = `OpenAIChatCompletionClient` seul). | A activer ulterieurement |

Mapping avec `prover/config.py PROVIDERS` :

- `provider="zai"` : powerful reasoning
- `provider="local"` : fast/modest
- `provider="openrouter"` : backup
- `director_provider` peut differer du `provider` worker

**Pièges connus** :

1. Modèles powerful reasoning separent `content` et `reasoning_content` dans la reponse JSON. Le framework `agent_framework_openai` gere via `Content.from_text_reasoning()`.
2. `finish_reason: "length"` arrive vite si `max_tokens <= 2048` sur les modèles reasoning (toute la fenetre passe en reasoning).
3. Vérifier le nom exact du modèle côté endpoint (changements silencieux possibles).
4. Ports vLLM locaux 5001/5002 sur ai-01 = surveiller dispo (escalations Cycle 20). Preferer endpoint stable si flaky.

## Training checkpoints & thermal backoff (ai-01)

Librairie canonique de training BG long-running avec checkpoints + reprise + thermal backoff. **Reutiliser systematiquement pour toute training BG sur ai-01** (pas creer de wrapper concurrent).

**Path canonique** : `MyIA.AI.Notebooks/QuantConnect/shared/gpu_training.py` (lib Python, import direct).

> **Note** : la documentation précedemment citait un wrapper outer-supervisor `scripts/training/train_with_checkpoints.py` qui n'a jamais ete cree (`ls scripts/training/` = `No such file or directory`, `git log --grep "train_with_checkpoints"` = 0 commit). Le pattern reel est l'import direct de `gpu_training.py` ci-dessous.

### Pattern d'usage (import direct)

```python
from shared.gpu_training import TrainingCheckpoint

ckpt = TrainingCheckpoint(
    checkpoint_path='results/run_<TS>/checkpoint.pt',
    model_save_path='results/run_<TS>/final_model.pt',
    max_temp=80,    # defaut
    cool_sleep=60,  # defaut training BG long
)

start_epoch, history = ckpt.resume(model, optimizer, scheduler, grad_scaler)

for epoch in range(start_epoch, EPOCHS):
    ckpt.thermal_check()                       # watchdog inter-epoch
    train_metrics = train_epoch(model, ...)    # batch_thermal_check intra-epoch
    val_metrics = evaluate(model, ...)
    ckpt.update(epoch, val_metrics['loss'], history, model, optimizer, scheduler, grad_scaler)

ckpt.finalize(model)
```

### Sortie ecrite dans `<output_dir>/`

- `checkpoint.pt` : state dict complet model + optimizer + scheduler + grad_scaler + epoch + history (reprenable via `ckpt.resume`)
- `final_model.pt` : modele final after `ckpt.finalize()`
- `train.log` : stdout+stderr unbuffered du notebook appelant

### Thermal backoff

Librairie source : `MyIA.AI.Notebooks/QuantConnect/shared/gpu_training.py` (`get_gpu_temp`, `thermal_check`, `batch_thermal_check`, `TrainingCheckpoint`). 18 tests PR #7454, fixes GPU-thermal #7335/#7454/#7456. Defauts : `max_temp=80`, `cool_sleep=15` ; surclasser en `cool_sleep=60` pour training BG long-running sur ai-01 (defaut kernel).

### Contraintes hard

- **GPU 2 only** sur ai-01 (protection vLLM tournant sur GPU 0/1). Le notebook appelant doit cibler explicitement `cuda:2` (`model.to('cuda:2')`).
- Pre-flight check : GPU 2 mem < 1GB ET temp < `max_temp` via `thermal_check()` avant lancement.
- Reprise : `ckpt.resume(...)` recharge automatiquement `checkpoint.pt` si present, sinon demarre depuis le debut. Le monitoring de la croissance `history` (loss/val_loss par epoch) detecte le pattern "fake success" (entrainement termine sans progression).

### Monitoring

```bash
# Temperature GPU live (defaut kernel)
watch -n 5 'nvidia-smi -i 2 --query-gpu=temperature.gpu,memory.used,utilization.gpu --format=csv,noheader'

# Suivi progression entrainement (dans le notebook)
ckpt.update(epoch, val_metrics['loss'], history, ...)  # ajoute une entree history
print(history.tail(10))                                # log rapide cross-epoch

# Detection "fake success"
python -c "import json; h=json.load(open('<output_dir>/history.json')); \
  losses=[e['val_loss'] for e in h['epochs']]; \
  print('val_loss progression:', losses[-10:]); \
  print('FAKE_SUCCESS' if abs(losses[-1]-losses[0]) < 1e-6 else 'OK')"
```

## Verification rapide (toute machine)

```bash
# .NET
dotnet --list-sdks
dotnet interactive --version
jupyter kernelspec list | grep ".net"

# Python
python --version
conda env list

# WSL
wsl -l -v
```

**Un kernelspec enregistré peut survivre à son interpréteur.** Un `argv[0]` qui pointe sous un répertoire temporaire (scratchpad de session, `%TEMP%`) donne un noyau qui fonctionne le jour de son enregistrement puis meurt au premier nettoyage — et le symptôme (carnet qui échoue sur un chemin absent) est éloigné de la cause. Le détecteur, à lancer sur un poste et non en CI (le défaut vit dans la config utilisateur, pas dans le dépôt) :

```bash
python scripts/notebook_tools/check_kernelspec_temp_paths.py          # rc 0 propre, 1 offenders, 2 incident
python scripts/notebook_tools/check_kernelspec_temp_paths.py --json    # sortie machine
```

Il ne mesure que les `argv[0]` **absolus** : les commandes nues (`dotnet`, `wsl`, `python`) se résolvent par `PATH` et ne vivent sous aucun temporaire. `--check-exists` ajoute les interpréteurs absents, `MISSING_INTERPRETER` n'étant jamais confondu avec `TEMP_ROOT` (deux causes, deux remèdes).

**Enregistrer ou réenregistrer un noyau Python** passe par l'organe du dépôt, et non par un `ipykernel install` lancé depuis un scratchpad de session — c'est ainsi que `coursia-canonical` a pris un `argv[0]` mortel (#23997) :

```bash
python scripts/notebook_tools/register_python_kernelspec.py coursia-canonical "%USERPROFILE%\.conda\envs\coursia-canonical\python.exe"
python scripts/notebook_tools/register_python_kernelspec.py coursia-canonical "<interpréteur durable>" --dry-run   # dit ce qui serait écrit
```

Il écrit `<nom>/kernel.json` dans le dossier utilisateur de Jupyter (la cible de `jupyter kernelspec install --user`), sauvegarde octet pour octet une définition Python précédente (`kernel.json.bak-<horodatage>`) et refuse (rc 1, rien écrit) tout interpréteur sous un temporaire, un scratchpad de session ou un `.tmp` de dépôt — le prédicat du détecteur, mesuré sur le poste qui enregistre. Un interpréteur absent, nu (`python`), sans `ipykernel` (sonde mesurée) ou une définition existante d'un autre langage sont des incidents (rc 2, rien écrit).

## Si un kernel manque

Cf règle F (CLAUDE.md) : réparer plutôt que contourner. Installer le kernel manquant, ne pas déléguer. Pour kernels privilégiés (UAC), demander au user.

Un noyau Python s'enregistre par `register_python_kernelspec.py` (cf « Verification rapide » ci-dessus) : il refuse un `argv[0]` éphémère au moment du geste, au lieu de laisser le détecteur le trouver après le premier nettoyage (#23997).
