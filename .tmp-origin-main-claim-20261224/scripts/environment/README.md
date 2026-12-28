# Scripts d'environnement — jumeaux Linux/macOS

Scripts de configuration et de réparation de l'environnement d'exécution des
notebooks CoursIA. Chaque script PowerShell (`.ps1`, Windows) possède un
jumeau bash (`.sh`, Linux/macOS) de comportement équivalent.

> Convention de référence : `MyIA.AI.Notebooks/GenAI/Vibe-Coding/Roo-Code/02-orchestration-taches/scripts-multiplateforme/`.
> Voir l'Epic [#10643](https://github.com/jsboige/CoursIA/issues/10643) et la sous-issue [#10644](https://github.com/jsboige/CoursIA/issues/10644).

## Équivalences

| Script | Windows | Linux / macOS | Rôle |
|--------|---------|---------------|------|
| Setup de base | `setup_environment.ps1` | `setup_environment.sh` | Installe packages Python, .NET Interactive, kernels Jupyter (checkpoints/resume) |
| Audit | `audit_environment.ps1` | `audit_environment.sh` | Diagnostic complet de l'environnement |
| Automata (build/déploiement) | `automata-build-deploy.ps1` | `automata-build-deploy.sh` | Build et déploiement des automates |
| FFmpeg | `install-ffmpeg.ps1` | `install-ffmpeg.sh` | Installation de FFmpeg |
| Z3 (build fork) | `z3-build-deploy.ps1` | `z3-build-deploy.sh` | Build du wrapper Z3.Linq forké |

Les cinq jumeaux bash sont **livrés et commités** (PRs #10650, #10657, #10670,
#10673 + FFmpeg/Z3 préexistants). Le préfixe `_` « placeholder » est désormais
obsolète : tous les scripts ci-dessus existent sur `main`.

Le script bash installe FFmpeg via le gestionnaire de paquets système (`apt`,
`yum`, `dnf` ou Homebrew). Il ne prend pas en charge `--path` ; cette option
est refusée avant tout appel au gestionnaire. `--help` affiche son usage.
Cette différence avec `-InstallPath` sous PowerShell est intentionnelle : le
script Windows télécharge et extrait une archive dans le répertoire choisi,
tandis que les gestionnaires Unix déterminent eux-mêmes les chemins installés.
Le script bash ne prétend donc pas pouvoir choisir leur destination.

## Contrôle par série

`check_series_environment.py` (Python, une seule version) complète les
scripts ci-dessus : il ne pose rien sur la machine, il **dit ce qui manque**
pour exécuter les carnets d'une série donnée (`Search`, `SymbolicAI`, …).

```bash
python scripts/environment/check_series_environment.py --liste
python scripts/environment/check_series_environment.py --serie Search
python scripts/environment/check_series_environment.py --serie SymbolicAI --part Lean
```

Lecture seule ; codes de sortie `0` (rien ne manque), `1` (des éléments
manquent), `2` (usage). Procédure d'installation associée :
[`docs/reference/series-environment.md`](../../docs/reference/series-environment.md).

## Usage

### Avant de commencer

- **Python 3.10 ou plus.** Debian, Ubuntu et Homebrew protègent leur Python
  (PEP 668) : `pip` y refuse toute installation, `--user` compris. Le script
  s'arrête alors aussitôt et demande un environnement virtuel ; la création du
  venv figure dans les commandes ci-dessous. Conda reste facultatif.
- **SDK .NET 9 et 10.** Les carnets C# ciblent .NET 9, mais l'outil .NET
  Interactive 1.0.712001 ne s'installe qu'avec le SDK 10
  ([`kernels-runtime.md`](../../docs/reference/kernels-runtime.md)).

### Windows (PowerShell)

```powershell
python -m venv venv
venv\Scripts\activate
.\scripts\environment\setup_environment.ps1 -AutoFix
# Optionnels (torch, tensorflow, ...) :
.\scripts\environment\setup_environment.ps1 -AutoFix -InstallOptional
# Reprise après interruption :
.\scripts\environment\setup_environment.ps1 -Resume
```

### Linux / macOS (bash)

```bash
python3 -m venv venv          # Debian/Ubuntu : sudo apt install python3-venv
source venv/bin/activate
./scripts/environment/setup_environment.sh --auto-fix
# Optionnels :
./scripts/environment/setup_environment.sh --install-optional
# Reprise après interruption :
./scripts/environment/setup_environment.sh --resume
```

Codes de sortie (identiques des deux côtés) :
`0` = succès complet · `1` = avertissements (≤ 2 packages requis en échec) ou
Python inutilisable · `2` = échec. Chaque étape en échec affiche sa cause.

Le noyau C# exige que `~/.dotnet/tools` figure dans le `PATH`, à l'installation
comme à l'ouverture d'un carnet. Le script l'ajoute pour sa propre exécution et
affiche la ligne à copier dans `~/.bashrc` ou `~/.zshrc`. L'audit vérifie
ensuite que les noyaux `python3` et `.net-csharp` sont enregistrés.

## Différences d'implémentation (notes de port)

Le jumeau bash reprend fidèlement la sémantique du `.ps1` (phases d'installation
progressives, système de checkpoints, tests d'import, rapport final). Adaptations
spécifiques Unix :

- **Python** : `python3` est détecté en priorité, repli sur `python` (macOS
  n'expose souvent que `python3`).
- **Répertoire kernels Jupyter** : résolu via `jupyter --data-dir` (pas de
  `APPDATA`, qui n'existe pas sur Unix).
- **Permissions** : pas de contrôle d'administrateur — sur Unix, les paquets
  vont dans un venv ; un avertissement est émis si le script tourne en `root`,
  et le script s'arrête si le Python du système refuse `pip`.
- **Checkpoints** : fichier texte simple (un nom par ligne), sans dépendance JSON.

## Cas intrinsèquement Windows

Aucun script de ce répertoire n'est intrinsèquement Windows-only : les outils
sous-jacents (`python`, `dotnet`, `jupyter`) sont multiplateformes. La
configuration IIS (authentification, validation de clés par réécriture d'URL),
qui était le seul cas Windows-only (#10644), ne fait plus partie du dépôt : elle
relève de l'infrastructure d'hébergement, pas du cours.
