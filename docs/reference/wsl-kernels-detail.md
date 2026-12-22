# WSL Kernels — Diagnostic et workarounds

> REFERENCE — vivante — dernière révision 2026-12-22

Document de référence détaillant les règles auto-loaded de [.claude/rules/wsl-kernels.md](../../.claude/rules/wsl-kernels.md).

S'applique aux notebooks `MyIA.AI.Notebooks/GameTheory/**/*` et `MyIA.AI.Notebooks/SymbolicAI/Lean/**/*`.

## Issues connus et workarounds

| Problème | Cause | Solution |
|----------|-------|----------|
| Backslashes consommés | WSL shell mange TOUS les `\` | Wrapper bash (PAS Python) avec reconstruction regex |
| Path sans séparateurs | `~\AppData\...\kernel.json` devient `c:UsersjsboiAppData...` | Regex : `^c:Users([a-zA-Z0-9_]+)AppDataRoamingjupyterruntime(.*)$` |
| `SyntaxWarning: invalid escape` | Docstrings avec `\A`, `\U` | Utiliser commentaires `#`, pas docstrings |
| Heredoc variables interpolées | `cat << 'EOF'` dans `bash -c '...'` | Écrire script via fichier temp, copier dans WSL |
| Kernel timeout 60s | Wrapper script errors | Vérifier `/tmp/kernel-wrapper.log` dans WSL |

## Solution : WSL Papermill (2026-05-10, T20.17)

`jupyter_client` côté Windows ne peut pas se connecter aux kernels WSL parce que WSL strippe les backslashes des paths du connection file. Workaround : **run papermill directement dans WSL**, en évitant la frontière cross-OS entièrement.

### Setup (one-time, par machine)

```powershell
wsl -e bash -c "python3 -m venv ~/coursia-wsl"
wsl -e bash -c "source ~/coursia-wsl/bin/activate && pip install nashpy matplotlib papermill ipykernel scipy numpy"
wsl -e bash -c "source ~/coursia-wsl/bin/activate && python3 -m ipykernel install --user --name python3"
```

### Usage

```powershell
# Notebook seul (cwd du kernel = répertoire du notebook)
python scripts/notebook_tools/wsl_papermill.py execute <notebook.ipynb> [--timeout 300]

# Companion Lean placé à côté de plusieurs lakes : lake explicite
python scripts/notebook_tools/wsl_papermill.py execute <notebook.ipynb> --kernel lean4-wsl --cwd <lake-root>

# Répertoire en lot
python scripts/notebook_tools/wsl_papermill.py batch MyIA.AI.Notebooks/GameTheory/ [--timeout 300]

# Vérifier l'environnement
python scripts/notebook_tools/wsl_papermill.py check-env
```

Le mode WSL effectue un `cd` réel et transmet aussi `--cwd` à Papermill. Par
défaut, ce répertoire est celui du notebook ; `--cwd <lake-root>` sélectionne
explicitement le projet Lake d'un companion rangé à côté de plusieurs lakes. Sous
Windows, la valeur de `--cwd` est un chemin hôte Windows, ensuite converti en chemin WSL.
Pour `lean4-wsl`, le lanceur vérifie avant Papermill qu'un `lakefile.lean` ou
`lakefile.toml` est accessible en remontant depuis ce répertoire. Le wrapper
Windows effectue la même résolution et refuse lui aussi de démarrer sans lake :
aucun des deux chemins ne retombe plus sur un lake stub sans rapport.

### Vérifié

- GT-1 Setup : 0 errors (3.3s)
- GT-7 ExtensiveForm : 0 errors (2s)

## Lean 4 — setup consolidé (issue #1618)

Sous Windows, point d'entrée unique pour installer/valider le kernel `lean4-wsl` (sous Linux et macOS : `bash MyIA.AI.Notebooks/GameTheory/scripts/setup_lean4_native.sh`, cf [setup-linux-macos.md](setup-linux-macos.md)) :

```powershell
python scripts/lean/setup_lean4_all.py              # WSL install + registration + validation
python scripts/lean/setup_lean4_all.py --check-wrapper  # verifie kernel.json -> bon wrapper
```

La détection de la régression du 2026-05-27 (kernel.json pointant vers l'ancien wrapper bash `~/lean4-jupyter-wrapper.sh` au lieu du wrapper Python v5 `~/.lean4-kernel-wrapper.py`) est **centralisée** dans `scripts/lean/lean_kernel_check.py` (`inspect_kernel_wrapper`, print-agnostic). Les trois consommateurs y délèguent — plus de logique dupliquée/divergente :

- `scripts/lean/setup_lean4_all.py` (`--check-wrapper`)
- `MyIA.AI.Notebooks/SymbolicAI/Lean/scripts/validate_lean_setup.py`
- `MyIA.AI.Notebooks/GameTheory/scripts/validate_lean_setup.py` (auparavant ne détectait PAS la régression)

Test : `python scripts/lean/tests/test_lean_kernel_check.py` (4 cas : ancien bash → error, wrapper v5 → ok, inconnu / absent → warning).

### Wrapper-sync : la copie déployée est une cible de sync, le repo est canonique (#13180)

`~/.lean4-kernel-wrapper.py` (déployé WSL) doit rester byte-identique à la source canonique du dépôt. `MyIA.AI.Notebooks/GameTheory/scripts/setup_wsl_lean4.sh` copie désormais cette source lors de l'installation ; auparavant, son heredoc divergent pouvait réintroduire `os.chdir(home)` et rendre le kernel muet. Le check canonique couvre aussi le **contenu** : `lean_kernel_check.py` compare octet-à-octet le déployé (via `\\wsl$\Ubuntu\...`) contre la copie repo (`inspect_wrapper_content_drift`, statut `warning` advisory — un hotfix machine-local reste légal, la garde rend la dérive VISIBLE sans bloquer).

Re-sync après un fix du wrapper dans le repo :

```powershell
# backup de la copie déployée puis copie repo -> WSL (byte-identique, chmod +x)
wsl -d Ubuntu -- bash -c "cp ~/.lean4-kernel-wrapper.py ~/.lean4-kernel-wrapper.py.bak"
cat MyIA.AI.Notebooks/SymbolicAI/Lean/scripts/lean4-kernel-wrapper.py | wsl -d Ubuntu -- bash -c "cat > ~/.lean4-kernel-wrapper.py && chmod +x ~/.lean4-kernel-wrapper.py"
python scripts/lean/lean_kernel_check.py   # doit rendre "wrapper déployé = repo canonique"
# puis boot-test (règle F) : notebook 3 cellules via nbclient kernel lean4-wsl
```

### Architecture du kernel `lean4-wsl`

```
Windows (Jupyter)                  WSL (Ubuntu)
   wsl_papermill --cwd ──────────> cwd notebook ou lake explicite
   kernel.json ──────────────────> ~/.lean4-kernel-wrapper.py (v7)
   %APPDATA%/jupyter/                ↓
     kernels/lean4-wsl/            ~/.lean4-venv/bin/python3 -m lean4_jupyter
                                    chdir: lakefile ancêtre le plus proche
                                    sinon: échec de démarrage visible
                                    REPL: ~/.elan/bin/repl  (via `lake env repl`)
```

Le wrapper Python v7 `~/.lean4-kernel-wrapper.py` (source dans le dépôt : `MyIA.AI.Notebooks/SymbolicAI/Lean/scripts/lean4-kernel-wrapper.py`) gère la conversion Windows→WSL des paths, les permissions NTFS, et la détection du lake workspace. v7 = (1) regex mangled-path couvrant `AppData/Roaming` (kernelspec) ET `AppData/Local/Temp` (fichiers de connexion nbconvert), (2) `find_lake_root()` depuis le cwd transmis par Papermill, puis chdir vers le `lakefile.lean`/`.toml` ancêtre le plus proche, (3) échec de démarrage explicite si ce contexte ne contient aucun lake. L'ancien wrapper bash `~/lean4-jupyter-wrapper.sh` est **OBSOLETE** — ne pas l'utiliser. Scripts de setup sous-jacents (orchestrés par `setup_lean4_all.py`) : `MyIA.AI.Notebooks/GameTheory/scripts/setup_wsl_lean4.sh` (WSL : elan, Lean 4 stable, venv `~/.lean4-venv`, lean4_jupyter, REPL), `setup_lean4_kernel.ps1` (registration `%APPDATA%/jupyter/kernels/lean4-wsl/`), `SymbolicAI/Lean/scripts/validate_lean_setup.py` (`--wsl`/`--windows`), notebook `SymbolicAI/Lean/Lean-01-Setup-Lean-Python.ipynb`.

### Native import d'un lake Mathlib en kernel `lean4-wsl` — VERDICT (a) PROUVÉ (probe 2026-06, c.127)

**Objectif** : un companion notebook **pur-Lean** (kernel natif) qui `import` un lake Mathlib (#4038) et `#check` ses théorèmes — alternative lisible au pattern python3 + `lake env lean --stdin` (companion Lean-12b sensitivity #4388).

**Verdict final : (a) FAISABLE** — un kernel `lean4-wsl` lancé dans un lake workspace nativement `import` le lake Mathlib et rend les signatures `#check` IN-kernel (Alectryon HTML), zéro Python.

**Cause racine (probe c.126 → fix c.127)** : lean4_jupyter hardcode `pexpect.spawn("lake env repl")` (`repl.py:52`). Sous `lake env`, le repl **perd son sysroot** (ne trouve plus `Init` → `#check Nat` = "Unknown identifier"). Asymétrie : `lake env lean` (le compilateur) résout son sysroot nativement ; `lake env repl` non. **Fix** : lancer le repl binary **directement** (pas via `lake env`) avec `LEAN_PATH` capturé de `lake env` (= sysroot toolchain + deps + oleans Mathlib jonctionnés + lake build). Preuve firsthand (notebook natif exécuté dans `sensitivity_lean`, kernel Lean pur, 184s = import Mathlib réel) :

- `import Sensitivity` → OK
- `#check Sensitivity.huang_degree_theorem` → signature réelle : `huang_degree_theorem {m : ℕ} (H : Set (Sensitivity.Q m.succ)) (hH : ...) : ∃ q ∈ H, √(↑m + 1) ≤ ↑(H ∩ q.adjacent).toFinset.card`
- `#check Sensitivity.f_squared` → `(f n) ((f n) v) = ↑n • v`
- `#print axioms Sensitivity.huang_degree_theorem` → **depends on axioms: [propext, Classical.choice, Quot.sound]** (0 sorry, pas de `sorryAx`)

**Prérequis** : (1) le wrapper v7 (`find_lake_root` chdir vers le lakefile ancêtre) pour que le kernel hérite le cwd du lake, (2) un repl binaire matchant la toolchain du lake (`~/.elan/bin/repl` est stable-locked ; rc1/rc2 lakes ont besoin d'un repl matché), (3) le fork `jsboige/lean4_jupyter` au tag `FORK_TAG` de `setup_native_lean4_import.py` (`v0.0.2-paired-repl` depuis #24913), qui intègre le patch `lean4_jupyter/repl.py` `launch()` (direct-launch REPL + `LEAN_PATH`). Le script `scripts/lean/setup_native_lean4_import.py` automatise l'install du fork + le build de repl par toolchain (`build-repl v4.30.0-rc2` / `v4.31.0-rc1`).

**Setup** :

```powershell
python scripts/lean/setup_native_lean4_import.py install      # install fork jsboige/lean4_jupyter@<FORK_TAG> (durable — remplace patch)
python scripts/lean/setup_native_lean4_import.py status        # état patch + repl toolchains
python scripts/lean/setup_native_lean4_import.py build-repl v4.30.0-rc2   # build+install repl matché (~2 min)
```

**Note durabilité — RÉSOLU (fork `jsboige/lean4_jupyter`, #4394)** : le fork intègre le patch direct-launch directement dans `lean4_jupyter/repl.py`, donc il **survit à un `pip install`/reinstall propre** (le gap de durabilité antérieur est fermé). Le sous-script `install` fait `pip install --force-reinstall --no-deps git+https://github.com/jsboige/lean4_jupyter.git@<FORK_TAG>` dans le venv `~/.lean4-venv`. Le sous-script `patch` (in-place, idempotent + backup `.bak.native`) reste disponible comme **fallback offline** (machine sans accès GitHub), mais n'est plus le chemin canonique. Source unique du patch : les constantes `REPL_PY_ORIGINAL` / `REPL_PY_PATCH` du setup script, reflétées dans le fork — `status` détecte le patch par le marqueur `_find_lake_root` quelle que soit la voie d'install.

### Diagnostic manuel (commandes)

```powershell
# Verifier registration kernel — doit pointer vers ~/.lean4-venv/bin/python3 ~/.lean4-kernel-wrapper.py
wsl -d Ubuntu -- cat ~/.local/share/jupyter/kernels/lean4-wsl/kernel.json

# Verifier REPL
wsl -d Ubuntu -- test -f ~/.elan/bin/repl && echo "OK" || echo "MISSING"

# Verifier venv + module
wsl -d Ubuntu -- ~/.lean4-venv/bin/python3 -c "import lean4_jupyter; print('OK')"

# Tester kernel startup (timeout 90s)
wsl -d Ubuntu -- bash -c "cd ~/lean-projects/notebook_context && ~/.lean4-venv/bin/python3 -c \"
from jupyter_client.manager import KernelManager
km = KernelManager(kernel_name='lean4-wsl')
km.start_kernel()
kc = km.client(); kc.start_channels()
kc.wait_for_ready(timeout=90)
print('KERNEL READY')
kc.stop_channels(); km.shutdown_kernel()
\""
```

## Kernel `lean4` : toolchain épinglée et couples REPL/toolchain prouvés (#18511)

**Symptôme (mesuré le 2026-09-30 sur ai-01)** : `lake env repl` suivait le
défaut elan (`leanprover/lean4:stable`, résolu v4.34.1 puis v4.35.0), alors
que le seul binaire REPL disponible (`~/.elan/bin/repl`) est construit pour
v4.30.0. Les cellules de `Lean-05-Tactics-Lean.ipynb` rendaient alors des
**erreurs de parse** — et papermill sortait quand même en **0**.

**Deux causes distinctes, deux corrections** :

| Cause | Correction | Où |
|---|---|---|
| le kernel suit `stable`, qui dérive | la toolchain est **épinglée** depuis le `lean-toolchain` le plus proche (celui du lake s'il y en a un) et exportée en `ELAN_TOOLCHAIN` | `lean4-kernel-wrapper.py` (v8) |
| un REPL construit pour une autre version sert de repli **silencieux** | le REPL est **couplé** à la toolchain : binaire `repl-<tag>` construit contre elle, ou REPL par défaut dont la version **embarquée** (lue dans le binaire : `https://lean-lang.org/doc/reference/<version>/`) est celle de la toolchain | `lean4-kernel-wrapper.py` (v8) + `setup_native_lean4_import.py` (template de la fourche) |

**Échec visible, pas silencieux** : une divergence fait **échouer** le kernel
(exit 3 côté wrapper, `ReplPairingError` côté fourche), avec un message qui
nomme les deux versions et le remède (`build-repl <tag>`). Un carnet sans
sortie d'erreur sous un `exit 0` n'est plus possible.

**Un lake n'est plus indispensable** : `lake env` fonctionne sans `lakefile`
(mesuré) — l'ancrage de la toolchain suffit. La règle de #16181 tient
toujours : aucun repli vers un projet étranger.

**Vérification sur ai-01 (2026-10-21)** : `papermill Lean-05-Tactics-Lean.ipynb
out.ipynb -k lean4` rend **toutes les cellules, zéro erreur**, et les
sorties sont **identiques octet pour octet** à celles commitées. La sonde de
divergence (un `lean-toolchain` en v4.33.0 dans un arbre temporaire) rend
`exit 3` avec le message nommant v4.33.0 et 4.30.0.

**Le binaire apparié est celui qui tourne (#24913)** : choisir le bon REPL ne
suffit pas, il faut que ce soit lui que le noyau lance. Hors lake, la fourche
lançait `lake env repl` ; or `lake env` place `~/.elan/bin` en tête du `PATH`,
si bien que `repl` y désigne le REPL par défaut, pas le binaire apparié ni le
shim du wrapper. Sur une machine qui porte plusieurs REPL, c'est donc le REPL
d'une autre version qui tournait, et les cellules échouaient sous `exit 0`
(mesuré sous Linux : REPL 4.33.0 sur un arbre ancré en v4.30.0). Depuis la v9
du wrapper et le tag `v0.0.2-paired-repl` de la fourche :

- le wrapper exporte le binaire apparié dans `LEAN4_JUPYTER_REPL` ;
- la fourche le lance directement, dans un lake (avec le `LEAN_PATH` du lake)
  comme hors lake ;
- face à une fourche plus ancienne, qui lancerait un REPL d'une autre version,
  le wrapper refuse de démarrer (`exit 3`) et renvoie à
  `setup_native_lean4_import.py install`.

Depuis le tag `v0.0.3-launch-errors`, la fourche ne retombe plus en silence sur
`lake env repl`. Dans un lake, trois cas faisaient tourner le REPL par défaut :
un `lake env` en échec (délai dépassé, `lake` absent), un `LEAN_PATH` vide, ou
un binaire choisi mais absent du disque. Ils lèvent désormais `ReplLaunchError`,
avec le chemin du lake et l'erreur de `lake env`. `lake env repl` ne sert plus
que hors lake, sans binaire apparié, c'est-à-dire pour un lancement hors
wrapper. De son côté, `install` lit le code de retour de `pip` et ne déclare la
fourche installée que si son `repl.py` porte les marqueurs du lancement apparié
(`PAIRED_LAUNCH_MARKERS`) : une fourche antérieure y apparaît `STALE`.

La table de la fourche compare désormais le tag exact : la sous-chaîne
servait `repl-4.33.0` à un lake en `v4.33.0-rc1`. La version embarquée se lit
avec son suffixe : une toolchain rc embarque `.../reference/4.33.0-rc1/`
(mesuré), que l'ancienne lecture réduisait à `4.33.0`. Un `repl-4.33.0-rc1`
correctement construit était alors refusé, et un REPL rc passait pour la
release.

**Conséquence assumée** : un lake **sans** `lean-toolchain` (et sans ancrage
parent) ne démarre plus le kernel — il échoue au lieu de suivre `stable`.
Remède : écrire `lean-toolchain` dans le lake.

**Ré-application sur une machine déjà installée** : jusqu'au tag
`v0.0.1-native-import`, le gabarit `REPL_PY_PATCH` avait évolué sans la
fourche, et ni `install` ni `patch` ne l'appliquaient (tous deux s'arrêtent au
marqueur `_find_lake_root`, que la fourche porte déjà). Depuis
`v0.0.2-paired-repl`, le `repl.py` de la fourche **est** le gabarit appliqué au
`repl.py` amont : `setup_native_lean4_import.py install` (ou `setup_wsl_lean4.sh`)
suffit à le mettre à jour. La moitié **wrapper** est redéployée par
`setup_wsl_lean4.sh` (`cp` de la source canonique vers
`~/.lean4-kernel-wrapper.py`, comparaison octet-à-octet par
`lean_kernel_check.py`). Toute évolution future du gabarit se reporte dans la
fourche sous un nouveau tag, puis dans `FORK_TAG`.

## Notes complémentaires

- Cold start .NET Interactive : premier démarrage peut timeout (30-60s), retry une fois
- GameTheory notebooks requièrent `nashpy`, `matplotlib`, `scipy` (installés dans WSL venv)
- Lean notebooks utilisent `lake build` directement dans WSL pour vérification compilation
