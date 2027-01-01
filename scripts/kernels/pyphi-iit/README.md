# pyphi-iit kernel spec (artefact portable, #17185)

Kernel spec canonique pour la strate Φ des notebooks ICT (cf issue #17185, EPIC #4588).

## Source de verite

L'env canonique est defini par :

- `MyIA.AI.Notebooks/IIT/requirements.txt` -- pins complets (`pyphi==1.2.0`, `numpy>=1.21,<2.0`, `pyemd==0.5.1`)
- `MyIA.AI.Notebooks/IIT/ICT-Series/pyproject.toml` -- `requires-python = ">=3.9,<3.10"`, `pyphi==1.2.0`
- `MyIA.AI.Notebooks/IIT/scripts/setup_pyphi_env.ps1` -- script d'install automatise (conda env `pyphi` + pip install)

L'env conda `pyphi` (Python 3.9) est l'env canonique pour les 4 carnets de la strate Φ :

| Carnet | Outputs venus de |
|---|---|
| `ICT-02-PhiTrajectories-Python` | Python 3.9.25 (PyPhi) |
| `ICT-04-CausalEmergence-Python` | Python 3.9.25 (PyPhi) |
| `ICT-14-ArrowOfTimeReversibilization-Python` | Python 3.9.25 (PyPhi) |
| `ICT-21-Synthese-CrossSubstrat-Python` | Python 3.9.25 (PyPhi) |

(Source : `scripts/notebook_tools/notebook_env_census.py` sur `MyIA.AI.Notebooks/IIT/ICT-Series/`, 2026-10-06, mesure 77 carnets.)

## Installation

Voie recommandée : le script d'installation, depuis la racine du dépôt. Il crée l'environnement `pyphi` et enregistre les noyaux `pyphi` et `pyphi-iit`.

```bash
bash MyIA.AI.Notebooks/IIT/scripts/setup_pyphi_env.sh    # Linux, macOS
```

```powershell
powershell -File MyIA.AI.Notebooks/IIT/scripts/setup_pyphi_env.ps1    # Windows
```

Le script prend `pyemd` 0.5.1 sur conda-forge, puis installe avec `pip` une liste de paquets plus courte que `requirements.txt`.

En secours, à la main :

```bash
# 1. Creer l'env conda canonique, pyemd en binaire conda-forge avant pip
conda create -n pyphi python=3.9 -y -c conda-forge --override-channels
conda activate pyphi
conda install -c conda-forge --override-channels pyemd=0.5.1 -y
pip install -r MyIA.AI.Notebooks/IIT/requirements.txt
pip install jupyter ipykernel   # absents de requirements.txt

# 2. Installer le kernel spec (user-level)
jupyter kernelspec install scripts/kernels/pyphi-iit --name=pyphi-iit --user
```

Limite : PyPI ne publie pas de roue `cp39` pour `pyemd` 0.5.1. Sans la ligne `conda install`, `pip install -r requirements.txt` compile les sources ; selon l'en-tête de `setup_pyphi_env.sh` (mesure sous Windows), il faut alors un compilateur, et le module compilé échoue à l'import. Cette voie manuelle n'enregistre que `pyphi-iit`, et n'a pas été rejouée de bout en bout.

## Verification

```bash
jupyter kernelspec list         # doit inclure 'pyphi-iit'
jupyter kernelspec list --json   # argv[0] == "python" : Jupyter y met son propre interpréteur
```

## Utilisation

```bash
jupyter nbconvert --execute --inplace \
  --ExecutePreprocessor.kernel_name=pyphi-iit \
  MyIA.AI.Notebooks/IIT/ICT-Series/ICT-02-PhiTrajectories-Python.ipynb
```

Note (cf kernels-runtime.md § "MCP jupyter-papermill HANG") : Papermill/MCP async ignore `kernel_name` et lit le `kernelspec.name` stocke dans le notebook -- c'est le kernelspec stocke qui determine l'env d'execution. Les 4 carnets strate Φ portent deja `kernelspec.name = "pyphi-iit"`, donc le MCP async executera bien sous Python 3.9.

## Pourquoi pas de chemin absolu dans `argv`

Le `kernel.json` de cette série est **délibérément portable** : `argv = ["python", "-m", "ipykernel_launcher", "-f", "{connection_file}"]`. `argv[0]` vaut `"python"`, pas un chemin absolu. Jupyter remplace ce `python` par l'interpréteur qui le lance, quel que soit l'environnement conda activé : la commande `jupyter` doit donc être celle de l'environnement `pyphi`, où qu'il soit installé (`~/.conda/envs/pyphi`, `~/miniconda3/envs/pyphi`, `/opt/conda/envs/pyphi`, etc.).

Pour utiliser le noyau depuis un autre Jupyter, l'enregistrer avec `MyIA.AI.Notebooks/IIT/scripts/setup_pyphi_env.sh` (ou `.ps1`) : ces scripts écrivent le chemin de l'interpréteur de l'environnement.

C'est le pattern de portabilite qui manque a la version precedente du kernel spec (`pyphi` local a `/Users/jsboi/.conda/envs/pyphi/python.exe`, chemin machine-dependant) -- mesure 2026-09-21, #17185.

## Pourquoi pas un seul kernel pour toute la serie ICT

La serie ICT a **neuf envs distincts** (census 2026-10-06) -- 77 carnets repartis sur Python 3.9 (4 strate Φ), 3.10 (2), 3.11 (6), 3.12 (9) et 3.13 (55). Normaliser une strate detruit la conformite des autres : 73 carnets sont au-dessus de 3.10, et le pin `pyphi==1.2.0 -> collections.Iterable` (retire en 3.10) bloque toute re-execution. La portee du kernel `pyphi-iit` est donc **restreinte a la strate Φ** (4 carnets), comme precise dans l'issue #17185.

## Voir aussi

- `docs/reference/kernels-runtime.md` section "Serie IIT/ICT -- env canonique pyphi"
- `MyIA.AI.Notebooks/IIT/ICT-Series/pyproject.toml`
- `MyIA.AI.Notebooks/IIT/requirements.txt`
- `MyIA.AI.Notebooks/IIT/scripts/setup_pyphi_env.ps1`
- Issue #17185
- Branch de mesure `test/17185-reexec-phi-env` (ICT-01, ICT-05, ICT-18, ICT-Synthese re-executes sous pyphi39)

## Provenance

- C.1068 (2026-10-06) -- Creation de l'artefact portable et ouverture PR.
- C.1068+ -- re-execution des 4 carnets strate Φ sous `pyphi-iit` + mise a jour `kernelspec.name` dans les carnets.