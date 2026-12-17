> REFERENCE — vivante — dernière révision 2026-12-13

# Census du kernel d'exécution de la série GenAI/Audio

**Issue** : #23930 (poche « 8 carnets hors canon 3.13 », sous-issue de #23384).
**Périmètre** : `MyIA.AI.Notebooks/GenAI/Audio/` — 52 carnets au 2026-12-13 (`origin/main` = `efd94ea125`).
**Nature** : état vivant de la série — ce document se met à jour au fil des livraisons (foyer pérenne, pas transient).

## 1. Méthode

L'organe de recensement de provenance est le même que celui du dossier `docs/reference/` :

```bash
python scripts/notebook_tools/notebook_env_census.py "MyIA.AI.Notebooks/GenAI/Audio/**/*.ipynb"
```

Le prédicat de la poche **#23930** est plus restrictif que « hors 3.13.x » : un carnet est en poche si **et seulement si**

```text
metadata.kernelspec.name ∈ {python3, python}   ET   metadata.language_info.version hors 3.13.x
```

Les carnets liés à un **noyau dédié** (`dia-tts`, `rvc-wsl`, `basicpitch-t4`, `mert2-gpu`, `sheetsage2-gpu`, `pipecat-kokoro`, `coursia-genai-audio`, `coursia-ml-training`) ne sont pas dans la poche : leur `language_info.version` désigne l'interpréteur de leur propre environnement, pas celui du canon partagé.

## 2. État mesuré au 2026-12-13

52 carnets, dont **5 hors 3.13.x** ; **2** seulement sous le prédicat de la poche. (L'un des cinq, `Audio-02-11`, est migré au canon par la PR #31898 du même cycle : le tableau reste la mesure de `main` au 2026-12-13, avant merge.)

| Carnet | `language_info.version` | `kernelspec.name` | Verdict |
| --- | --- | --- | --- |
| `02-Advanced/Audio-02-08-Expressive-TTS-Python.ipynb` | 3.10.20 | `dia-tts` | hors canon, **noyau dédié** — hors poche |
| `02-Advanced/Audio-02-09-Text-to-Song-Multilingue-Python.ipynb` | 3.10.20 | `acestep` | **barrière amont** (§4) — sort de la poche par la correction de déclaration |
| `02-Advanced/Audio-02-11-Text-to-Audio-Bruitages-Python.ipynb` | 3.10.22 | `python3` | migré au canon par la PR AudioGen du même cycle (#31898, issue #25355) — encore 3.10.22 sur `main` au moment de la mesure |
| `02-Advanced/Audio-02-12-Conversion-Voix-Chantee-Python.ipynb` | 3.10.21 | `rvc-wsl` | hors canon, **noyau dédié** — hors poche |
| `04-Applications/04-Musique/Audio-04-18-Basic-Pitch-Transcription-Python.ipynb` | 3.11 | `basicpitch-t4` | hors canon, **noyau dédié** — hors poche |

Les 47 autres carnets de la famille sont en 3.13.x (3.13.16 pour 27 d'entre eux, 3.13.3 pour 11, puis 3.13.15, 3.13.14, 3.13.12, 3.13.7).

**État de la poche** : 8 carnets sur 43 à l'ouverture de l'issue (2026-11-01) → **1 carnet sur 52** au 2026-12-13, le dernier étant une barrière amont documentée (§4).

## 3. Les huit tranches de #23930

Les chemins de l'issue dataient d'avant le renommage de la série (PR #30531, 17 renommages). Correspondance mesurée avec la série actuelle :

| Tranche | Carnet d'origine | Carnet aujourd'hui | Version aujourd'hui |
| --- | --- | --- | --- |
| 1 | `01-Foundation/01-2-OpenAI-Whisper-STT.ipynb` | `01-Foundation/Audio-01-2-OpenAI-Whisper-STT-Python.ipynb` | 3.13.16 |
| 2 | `02-Advanced/02-4-Demucs-Source-Separation.ipynb` | `02-Advanced/Audio-02-04-Separation-Sources-Audio-Python.ipynb` | 3.13.15 |
| 3 | `02-Advanced/02-3-MusicGen-Generation.ipynb` | `02-Advanced/Audio-02-03-Generation-Musicale-Autoregressive-Python.ipynb` | 3.13.15 |
| 4 | `02-Advanced/02-7-YuE2-Song-Generation.ipynb` | `02-Advanced/Audio-02-07-Generation-Chanson-Complete-Python.ipynb` | 3.13.16 |
| 5 | `06-Diffusion-SOTA/06-3-AudioDiffusion-Comparison-A-vs-B.ipynb` | `06-Diffusion-SOTA/Audio-06-3-AudioDiffusion-Comparison-A-vs-B-Python.ipynb` | 3.13.16 |
| 6 | `04-Applications/04-3-Music-Composition-Workflow.ipynb` | `04-Applications/Audio-04-03-Music-Composition-Workflow-Python.ipynb` | 3.13.15 |
| 7 | `02-Advanced/02-2-XTTS-Voice-Cloning.ipynb` | `02-Advanced/Audio-02-02-Clonage-Vocal-Zero-Shot-Python.ipynb` | 3.13.16 |
| 8 | `02-Advanced/02-9-AceStep-Music-Generation.ipynb` | `02-Advanced/Audio-02-09-Text-to-Song-Multilingue-Python.ipynb` | 3.10.20 — **barrière** (§4) |

Sept tranches sur huit sont au canon. La huitième ne bouge pas pour une raison **mesurée**, et cette raison n'est pas la VRAM (barrière invoquée à l'ouverture sur un siège 8 Go) : le siège de production dispose de 24 Go, et les sorties committées du carnet ont été produites sur une RTX 3090 avec 7,43 Go de VRAM utilisés.

## 4. La barrière ACE-Step (tranche 8)

### 4.1 Le carnet ne peut pas tourner sur le canon

Le carnet importe `from acestep.pipeline_ace_step import ACEStepPipeline`. Mesure dans l'environnement canon (`coursia-canonical`, Python 3.13.16) :

```text
canon module acestep: False
```

Le module est absent de l'environnement canon : le carnet **ne peut pas** s'y exécuter, quel que soit le GPU. L'environnement dédié `acestep` (Python 3.10.20) le porte, et un kernelspec `acestep` est installé sur le poste (`~/.jupyter/kernels/acestep` → `~/.conda/envs/acestep/python.exe`).

### 4.2 Pourquoi l'environnement dédié est la bonne siège

`ace_step 0.2.0` épingle ses dépendances (`Requires-Dist`) :

| Paquet | Pin `ace_step 0.2.0` | Version dans l'env canon | Effet d'une installation dans le canon |
| --- | --- | --- | --- |
| `transformers` | `==4.50.0` | 5.12.1 | **rétrogradation d'une majeure** (5.x → 4.50) |
| `datasets` | `==3.4.1` | 5.0.0 | rétrogradation majeure |
| `accelerate` | `==1.6.0` | 1.14.0 | rétrogradation |
| `spacy` | `==3.8.4` | 3.8.7 | rétrogradation |
| `matplotlib` | `==3.10.1` | 3.10.3 | rétrogradation |
| `librosa` | `==0.11.0` | 0.11.0 | conforme |

L'environnement canon est **partagé par 42 carnets** de la famille Audio (kernelspec `python3` après la correction §5 ; 43 avant). Y installer ACE-Step rétrograderait `transformers` et `datasets` pour tous les autres. La migration du carnet vers 3.13 est donc bloquée par un pin amont, pas par une limite matérielle : c'est une barrière **de version**, à trancher quand ACE-Step publiera une série compatible 3.13 (ou à lever par un environnement dédié 3.13 portant les mêmes pins, si les pins se libèrent).

### 4.3 Réparation de l'environnement dédié

L'environnement `acestep` était **cassé** au 2026-12-13 : `import datasets` échouait sur `ModuleNotFoundError: No module named 'attr'` (aiohttp → `attr`). Réparé par installation de `attrs` dans l'environnement ; l'import de la chaîne de génération est vérifié :

```text
$ acestep/python.exe -c "import acestep.pipeline_ace_step as p; print(p.ACEStepPipeline)"
acestep import OK <class 'acestep.pipeline_ace_step.ACEStepPipeline'>
```

### 4.4 Ce que disent les sorties committées

Les sorties du carnet (exécution du 2026-11-08, `execution_count` contigus sur les cellules de code) nomment l'environnement et le matériel réellement employés :

```text
GPU : NVIDIA GeForce RTX 3090 (24.0 GB VRAM)
Modele charge : Oui
VRAM utilisee : 7.43 GB
Generations reussies : 6
```

avec une trace d'avertissement `.../.conda/envs/acestep/lib/site-packages/tqdm/auto.py` dans la sortie de la cellule d'import. Le carnet **a bien** tourné dans l'environnement dédié sur une 3090 : c'est sa **déclaration de noyau** qui mentait.

## 5. Correction livrée

`Audio-02-09-Text-to-Song-Multilingue-Python.ipynb` déclarait `metadata.kernelspec.name = "python3"` (l'environnement canon) alors que ses sorties viennent de l'environnement `acestep`. Correction : deux lignes de métadonnée, `python3` → `acestep`, `display_name` = `Python 3.10 (acestep)`.

C'est exactement le traitement déjà appliqué aux trois carnets Audio liés à un noyau dédié (`dia-tts`, `rvc-wsl`, `basicpitch-t4`) : le suffixe `-Python` nomme la langue, le `kernelspec` nomme le moteur, et les deux doivent dire la même chose. Les **cellules de code et leurs sorties ne sont pas touchées** : le carnet conserve les sorties réelles de l'environnement où il tourne.

Conséquence sur la poche : le carnet sort du prédicat de #23930 non par un renommage cosmétique mais parce que la déclaration devient **véritable** — un lecteur qui l'ouvre avec le noyau `acestep` rejoue ce qui est commité, et un lecteur qui l'ouvre avec `python3` échoue sur l'import, ce que la déclaration promettait.

## 6. Ce qui reste ouvert

- **Tranche 8 (ACE-Step)** : la migration vers le canon 3.13 reste bloquée par les pins de `ace_step 0.2.0` (§4.2). Elle ne se résoudra que côté amont ; le carnet reste, entre-temps, déclaré sur son noyau dédié.
- **Les 3 carnets hors canon à noyau dédié** (`dia-tts` 3.10.20, `rvc-wsl` 3.10.21, `basicpitch-t4` 3.11) : hors poche par construction, mais leurs environnements dédiés restent sur 3.10/3.11 et méritent le même examen de version que ci-dessus, tranche par tranche.
- **Les 8 noyaux dédiés de la famille** (9 carnets ; dont `mert2-gpu` 3.13.7, `sheetsage2-gpu` 3.13.7, `pipecat-kokoro`, `coursia-genai-audio`) : hors du prédicat de la poche, leur runtime n'est pas audité ici.

## 7. Reproduction

```bash
# Recensement de la famille
python scripts/notebook_tools/notebook_env_census.py "MyIA.AI.Notebooks/GenAI/Audio/**/*.ipynb"

# Les 5 carnets hors 3.13.x et leur noyau déclaré
python - <<'PY'
import json, glob
for f in sorted(glob.glob("MyIA.AI.Notebooks/GenAI/Audio/**/*.ipynb", recursive=True)):
    md = json.load(open(f, encoding="utf-8")).get("metadata", {})
    v = md.get("language_info", {}).get("version")
    if not str(v).startswith("3.13"):
        print(v, md.get("kernelspec", {}).get("name"), f)
PY

# La barrière de version
grep -E "^Requires-Dist: (transformers|datasets|accelerate|spacy|matplotlib|librosa)" \
  ~/.conda/envs/acestep/Lib/site-packages/ace_step-0.2.0.dist-info/METADATA
```

## Voir aussi

- [audio-fish-decision.md](audio-fish-decision.md) — autre décision d'écoute de la famille Audio (route Fish Audio)
- [audio-attack-guard.md](audio-attack-guard.md) — garde d'attaque par chunk sur les rendus audio
- [../reference/kernels-runtime.md](../reference/kernels-runtime.md) — environnements Python, conda et noyaux Jupyter du dépôt
