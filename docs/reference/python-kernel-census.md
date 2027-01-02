# Census des carnets Python hors canon 3.13 — état vivant (issue #23384)

**Objet** : l'inventaire repo-wide des carnets dont le runtime Python **n'est pas** le canon du
dépôt (3.13.x), et le tri du résiduel entre ce qui est **actionnable** et ce qui est **hors canon
par construction**. Ce document est l'état mesuré le plus récent ; il ne remplace pas l'historique
de l'issue [#23384](https://github.com/jsboige/CoursIA/issues/23384), où restent les dossiers de
mesure et les décisions.

**Dernière mesure** : 2026-12-13, sur `origin/main` = `d4e183413d`, lecture seule, sans exécution.

---

## 1. Prédicats — deux, explicites, et l'angle mort de l'un des deux

Deux prédicats coexistent dans l'historique de l'issue ; ils ne donnent pas le même compte et ne
sont pas interchangeables. Les nommer évite de comparer des chiffres qui ne se comparent pas.

| Prédicat | Définition | Occurrences |
|---|---|---|
| **A — famille kernel** (méthode du dossier du 2026-11-28) | `metadata.kernelspec.name ∈ {python3, python}` **et** `metadata.language_info.version` ne commence pas par `3.13` | inventaire des 29/10, 22/11, 28/11, et ce document |
| **B — langage** (méthode du recensement du 2026-12-02) | `metadata.language_info.name` commence par `python` **et** `metadata.language_info.version` ne commence pas par `3.13` | recensement du 02/12 (`2331` carnets Python, `114` hors canon) |

Le comptage du **2026-12-02** annonce `2331` carnets Python et `114` hors canon : le prédicat n'y
est pas documenté et le compte ne se reproduit ni par A ni par B (mesure du 13/12 : A = 1 484 et
B = 1 645 carnets Python). **Ce document ne continue donc pas la série du 02/12** : il continue la
série du prédicat **A**, la seule méthode dont le prédicat est écrit et donc reproductible.

### 1.1 L'angle mort du prédicat A — 50 carnets

Le prédicat A ne compte que les carnets dont le `kernelspec` est le kernel **générique**
(`python3` / `python`). Or un carnet qui déclare un kernel **nommé** (`coursia-ml-training`,
`pyphi`, `gametheory-wsl`, `acestep`, `dia-tts`…) sort du compte A **même si son runtime
Python est hors canon**.

Mesure au 2026-12-13 : **50 carnets n'apparaissent pas** dans le compte A — 49 à `kernelspec`
nommé, plus 1 à `kernelspec` **absent** (`GenAI/Image/02-Advanced/Image-02-6-Few-Step-Generative-Models-IMM-TVM-Python.ipynb`,
3.10.22). Parmi eux, **49 sont hors canon par leur version runtime déclarée** ; le 50ᵉ
(`GenAI/PostTraining/PT-13-dapo_drgrpo_corrections-Python.ipynb`, kernel `coursia-ml-training`) n'a
**pas** de version déclarée : il est **inconnu**, pas « hors canon » (§ 1.2).

| Kernel nommé | Carnets | Versions |
|---|---|---|
| `coursia-ml-training` | 21 | 3.10.19 → 3.12.15 |
| `pyphi` | 6 | 3.9.25 |
| `pyphi-iit` | 4 | 3.9.23 → 3.9.25 |
| `python3-wsl` | 5 | 3.12.3 |
| `gametheory-wsl` | 2 | 3.11.16 → 3.11.17 |
| `gsplat310` | 2 | 3.10.22 |
| `acestep` · `dia-tts` · `rvc-wsl` · `basicpitch-t4` · `py310-gpu` · `coursia-drift` · `coursia-argumentanalysis` · `leandojo-v2` · `python3-sc16-concrete-wsl` | 1 chacun | 3.10.19 → 3.12.3 |
| *aucun `kernelspec` déclaré* | 1 | 3.10.22 |

**Le risque de mesure est immédiat et en cours** : la campagne « déclaration de noyau véridique »
(#31897, #31871) fait passer des carnets de `python3` à un kernel nommé. Ce geste est **correct**
(métadonnées honnêtes), mais il **fait baisser le compte A sans aucune convergence de runtime**.
Le carnet `Audio-02-09-Text-to-Song-Multilingue-Python.ipynb` en est l'exemple mesuré : il est
sorti du compte A le 2026-12-13 (kernel `acestep`), son runtime est toujours **3.10.20**.

Autrement dit : **la série A ne peut pas servir de jauge de convergence tant que le prédicat
A n'est pas comparé au prédicat B.** C'est l'objet de la décision D6, tranchée (§ 8).

### 1.2 Deux carnets sans version déclarée

`Compression-06c-Prior-Universel-Melange-Bayesien-Python.ipynb` (`kernelspec: python3`) et
`PT-13-dapo_drgrpo_corrections-Python.ipynb` (`kernelspec: coursia-ml-training`) n'ont **pas** de
`language_info.version`. Ils ne sont pas « hors canon » : ils sont **inconnus** — leur version n'a
pas été enregistrée. Le premier a pourtant bien été exécuté (métadonnées `papermill` du
2026-12-06) : chacune de ses cellules de code porte un `execution_count` et une sortie. Un
prédicat littéral « la version ne commence pas par 3.13 » les compterait à tort : ils sont
comptés à part.

**Périmètre** : tout `*.ipynb` du dépôt **hors `_archive`** — donc `MyIA.AI.Notebooks/`, les
témoins (`docker-configurations/notebook-runner/witness/`) et l'outillage
(`scripts/notebook_tools/`). C'est le même périmètre que le dossier du 28/11.

**Instruments** :

- les **trois populations** (prédicat A, prédicat B, angle mort) et la part de chacune à version
  déclarée :
  `python scripts/notebook_tools/notebook_env_census.py . --off-canon`
  (l'organe du dépôt, mode `--off-canon`, PR #31937) ;
- agrégat de versions et de kernelspec :
  `python scripts/notebook_tools/notebook_env_census.py "MyIA.AI.Notebooks/**/*.ipynb" --json`
  (l'organe du dépôt) ;
- résiduel par carnet : lecture des blobs `metadata.kernelspec` / `metadata.language_info` sous
  les prédicats ci-dessus. Le tri par classe de barrière se fait par **AST sur le code des
  cellules**, pas par sous-chaîne : un carnet QC embarque le `main.py` du jumeau cloud dans une
  cellule « REFERENCE QC », et une recherche de sous-chaîne les compterait à tort.

  **Piège mesuré le 13/12 (corrigé le même jour)** : une cellule qui mélange une **ligne magique**
  (`%matplotlib inline`) et un import n'est pas du Python — `ast.parse` la lève en `SyntaxError`.
  Sauter toute la cellule à ce `SyntaxError` (au lieu de **retirer les lignes magiques ligne à
  ligne** puis de parser le reste) **efface l'import qu'elle porte** : c'est ainsi que
  `QC-Py-08` et quatre de ses voisins ont été crus « exécutables localement » alors que leur
  cellule porte `from AlgorithmImports import *` (§ 4.1). Un carnet non parseable peut **porter**
  un import QC ; une cellule à magie se parse après retrait des magies.

---

## 2. État mesuré au 2026-12-13 (`d4e183413d`)

Re-mesuré le même jour sur `27d47bb9ea` : **A = 122, B = 172, angle mort = 50, inchangés** ;
seul le total du périmètre bouge (2 583 → 2 584, un carnet ajouté sur `main`). Ces trois
chiffres sont **reproduits par l'organe** (`notebook_env_census.py . --off-canon`, PR #31937)
sur cette base : l'organe donne A = 122 (dont 121 à version déclarée), B = 172 (dont 170) et
l'angle mort = 50 (dont 49) — c'est-à-dire exactement les lignes du tableau ci-dessous.

| Mesure | Valeur |
|---|---|
| carnets `*.ipynb` hors `_archive` | 2 583 |
| famille kernel `python3` / `python` (prédicat A) | 1 484 |
| language_info `python` (prédicat B) | 1 645 |
| **hors canon 3.13, kernel générique (A)** | **121** (version déclarée) + 1 (version absente) = **122** |
| **hors canon 3.13, kernel nommé ou absent (§ 1.1)** | **50** (49 nommés + 1 sans `kernelspec`) |
| **hors canon 3.13, kernel générique ou nommé (B)** | **170** (version déclarée) + 2 (version absente) = **172** |
| dont sous `QuantConnect/` (A) | 96 (95 d'exécution QC Cloud + 1 local) |
| dont hors `QuantConnect/` (A) | 26 (25 avec version déclarée + 1 sans) |

**Le chiffre à retenir n'est pas 122 mais 172** : 122 est le compte du prédicat historique, 172
est celui du runtime réel (kernel générique ou nommé). L'écart de 50 est l'angle mort du § 1.1.

Répartition du résiduel A (hors QC) par classe de barrière (lecture du code, pas des
sous-chaînes) :

| Classe | Carnets |
|---|---|
| API externe facturée (sorties LLM non reproductibles) | 7 |
| GPU requis | 4 |
| hors canon **par construction** (§ 5) | 6 |
| sans barrière matérielle détectée à la lecture | 8 |
| version non déclarée | 1 |

---

## 3. Série des mesures (prédicat A)

| Date | Hors canon | Lecture |
|---|---|---|
| 2026-10-29 | 330 | po-2027, premier inventaire |
| 2026-11-22 | 118 | po-2024, second passage |
| 2026-11-28 | 116 | po-2023, dossier des décisions (§ 5 du dossier) |
| 2026-12-13 | **122** | ce document (121 version déclarée + 1 version absente) |

Le compte **remonte** de 6 depuis le 28/11. Ce n'est pas une régression de la convergence : le
résiduel a été **rechargé** par des carnets entrés depuis (les jumeaux Python des séries Lean,
§ 4), pendant que les carnets qui étaient sous une PR ouverte en novembre sont sortis du
périmètre de fusion — leurs PR (#26915, #28434, #27538, #28868) ont été **fusionnées**, mais ces
fusions étaient des **renommages**, pas des convergences de noyau : le carnet est resté hors
canon en changeant de nom.

Le titre de l'issue porte encore « 310 » : c'est le compte du 29/10, et il ne correspond ni au
prédicat A ni au prédicat B. La mise au compte courant relève du coordinateur (demande déjà posée
dans le dossier du 28/11).

---

## 4. Le résiduel hors `QuantConnect/` — 26 carnets

| Carnet | Version | Classe | Lecture |
|---|---|---|---|
| `GameTheory/GameTheory-11c-Global-Games-Python.ipynb` | 3.12.3 | sans barrière | jeu de données local, déterministe |
| `GenAI/Audio/02-Advanced/Audio-02-11-Text-to-Audio-Bruitages-Python.ipynb` | 3.10.22 | GPU | `torch` cuda |
| `GenAI/CaseStudies/Medical-Chatbot/medical_chatbot.ipynb` | 3.10.18 | API externe | modèle `gpt-5-mini` par clé |
| `GenAI/CaseStudies/Medical-Chatbot/medical_chatbot_en.ipynb` | 3.10.18 | API externe | idem |
| `GenAI/Image/02-Advanced/Image-02-3-Generation-Image-MMDiT-Python.ipynb` | 3.10.20 | GPU | `torch` cuda |
| `GenAI/Image/02-Advanced/Image-02-5-Bonsai-Image-Ternary-Python.ipynb` | 3.10.11 | sans barrière | génération d'image, à vérifier à l'exécution |
| `GenAI/Image/examples/Image-science-diagrams-Python.ipynb` | 3.10.18 | API externe | tracé de diagrammes par LLM |
| `GenAI/Security/Tooling/Tooling-MCP-Audit-DataGouv.ipynb` | 3.8.0 | API externe | Python 3.8 : hors des versions que le dépôt supporte |
| `GenAI/SemanticKernel/SemanticKernel-08-MCP-Python.ipynb` | 3.12.3 | sans barrière | client MCP, sans appel LLM dans le code |
| `GenAI/Texte/Texte-06-PDF_Web_Search-Python.ipynb` | 3.12.11 | API externe | recherche web + LLM |
| `GenAI/Texte/Texte-10e-LLamaSharp_DotNet_BakeOff-Python.ipynb` | 3.11.9 | sans barrière (lecture) | sous-processus .NET + modèles GGUF : barrière hors lecture |
| `GenAI/Texte/Texte-11-Quantization-Python.ipynb` | 3.11.15 | API externe | quantification par LLM |
| `GenAI/Texte/TransformerVariants/TV-02-MoE-SOTA-Python.ipynb` | 3.12.13 | GPU | OLMoE sur cuda (12,89 Gio lus dans la sortie) |
| `GenAI/Video/02-Advanced/Video-02-2-Generation-Video-Legere-Python.ipynb` | 3.12.13 | GPU | `torch` cuda |
| `GenAI/Video/03-Orchestration/Video-03-2-Video-Workflow-Orchestration-Python.ipynb` | 3.12.13 | API externe | orchestration + LLM |
| `GenAI/Video/04-Applications/Video-04-5-Video-Cloud-API-Python.ipynb` | 3.11.9 | sans barrière (lecture) | API vidéo cloud |
| `IIT/ICT-Series/ICT-18e-HumorCompression-Python.ipynb` | 3.8.0 | hors canon par construction | `requires-python >=3.9,<3.10` : le canon ne peut pas l'héberger — voir § 5 et § 9.1 |
| `IIT/IIT-10-ModeleBoucle-PhiSubstratVsDeroule-Python.ipynb` | 3.9.23 | hors canon par construction | `pyphi` — voir § 5 |
| `RL/PostTraining/RLPT-00e-DPO-TRL-Python.ipynb` | 3.14.3 | hors canon par construction | au-dessus du canon |
| `SciencesCalcul/Informatique/Compression/Compression-06c-…-Python.ipynb` | — | version non déclarée | exécuté par papermill le 2026-12-06, version non enregistrée |
| `SymbolicAI/Lean/Galois/GALOIS-01-…-Python.ipynb` | 3.12.3 | sans barrière | SymPy, CPU |
| `SciencesCalcul/Mathematiques/Grothendieck/GROTH-07-Capacity-Python.ipynb` | 3.12.3 | sans barrière | arithmétique, CPU |
| `SciencesCalcul/Mathematiques/Noeuds/KNOTS-05-Dynamique-Tresses-Python.ipynb` | 3.12.3 | hors canon par construction | numpy 1.x — voir § 5 |
| `SciencesCalcul/Mathematiques/Noeuds/KNOTS-07-Feuilletages-Godbillon-Vey-Python.ipynb` | 3.12.3 | hors canon par construction | numpy 1.x — voir § 5 |
| `docker-configurations/notebook-runner/witness/witness-python3.ipynb` | 3.12.3 | témoin | atteste l'image d'apprentissage |
| `scripts/notebook_tools/verify_runtime_smoke.ipynb` | 3.11.9 | sonde | atteste l'environnement vérifié |

**Classe « sans barrière » = lecture du code, pas exécution.** Un carnet classé « sans barrière »
peut exiger un modèle, un fichier ou une dépendance absente du poste : la lecture ne le prouve
pas. Ces verdicts sont à confirmer par une exécution, pas par une chaîne de caractères.

### 4.1 La classe QC exécutable localement : **un seul carnet**, pas six

> **Correction du 13/12 (mesurée le jour même, avant merge).** Une première version de ce
> document annonçait **six** carnets « QC exécutables localement ». C'est **faux** : cinq d'entre
> eux portent `from AlgorithmImports import *`. Le tri AST avait **sauté** la cellule qui porte
> cet import, parce qu'elle contient aussi une ligne magique `%matplotlib inline` : le `SyntaxError`
> du parsemage avait fait **ignorer la cellule entière** (piège décrit dans § 1, « Instruments »).
> La cellule porte bien l'import, relu dans le carnet :
>
> | Carnet | Cellule | Import porté |
> |---|---|---|
> | `QuantConnect/Python/QC-Py-08-Multi-Asset-Strategies-Python.ipynb` | 5 | `from AlgorithmImports import *` |
> | `QuantConnect/Python/QC-Py-10-Risk-Portfolio-Management-Python.ipynb` | 5 | idem |
> | `QuantConnect/Python/QC-Py-10b-Portfolio-Risk-Controls-Python.ipynb` | 5 | idem |
> | `QuantConnect/Python/QC-Py-10c-Risk-Models-Layered-Strategy-Python.ipynb` | 5 | idem |
> | `QuantConnect/Python/QC-Py-11-Technical-Indicators-Python.ipynb` | 4 | idem |

Le 28/11, la classe « QC exécutable localement » était **épuisée** par la PR #28943 (fusionnée
le 29/11 : `QC-Py-27`, `QC-Py-35`, `QC-Py-27c`). Après correction, elle ne contient qu'**un**
carnet :

| Carnet | Version | Nature |
|---|---|---|
| `QuantConnect/projects/Research-Executor/runner.ipynb` | 3.11.14 | **n'est pas un carnet de cours** : outil d'exécution du cloud de recherche |

Vérifié sur les 96 carnets de la famille : **95 sont d'exécution QC Cloud** (import
`AlgorithmImports` ou appel `QuantBook()`), **1 est sans dépendance QC** (le `runner` ci-dessus).
Les 95 autres sont donc hors d'atteinte d'une exécution locale, et relèvent de l'exécution via
QC Cloud (dossier de l'image QC Cloud) comme les 90 que ce document comptait avant correction.

### 4.2 Répartition de la famille QC (96 carnets)

| Sous-famille | Carnets |
|---|---|
| `QuantConnect/projects/**` | 66 |
| `QuantConnect/Python/QC-Py-*` | 16 |
| `QuantConnect/Python/research/*` | 2 |
| `QuantConnect/partner-course-quant-trading/**` | 8 |
| `QuantConnect/research/*` | 4 |

---

## 5. Ce qui est hors canon **par construction**

Six carnets du résiduel ne relèvent pas d'une convergence : converger les exécuterait vers un
environnement qui ne peut pas les faire tourner.

| Carnet | Version | Raison |
|---|---|---|
| `SciencesCalcul/Mathematiques/Noeuds/KNOTS-05-Dynamique-Tresses-Python.ipynb` | 3.12.3 | **numpy 1.x** exigé (`numpy 1.26.4` cité dans le carnet) ; numpy 1.x ne supporte pas Python 3.13. Verdict déjà posé par #29548 |
| `SciencesCalcul/Mathematiques/Noeuds/KNOTS-07-Feuilletages-Godbillon-Vey-Python.ipynb` | 3.12.3 | idem |
| `IIT/IIT-10-ModeleBoucle-PhiSubstratVsDeroule-Python.ipynb` | 3.9.23 | **`pyphi`**, épinglé `requires-python >=3.9,<3.10` (mesure #19160) : converger serait une régression, pas une convergence |
| `RL/PostTraining/RLPT-00e-DPO-TRL-Python.ipynb` | 3.14.3 | au-dessus du canon |
| `docker-configurations/notebook-runner/witness/witness-python3.ipynb` | 3.12.3 | témoin : atteste l'image d'apprentissage, pas le canon du dépôt |
| `scripts/notebook_tools/verify_runtime_smoke.ipynb` | 3.11.9 | sonde : atteste l'environnement vérifié |

S'y ajoutent deux carnets **Python 3.8** (`Tooling-MCP-Audit-DataGouv`, `ICT-35e`) : hors des
versions que le dépôt supporte, ils relèvent d'une **modernisation**, pas d'un fixer de 3.13.
`ICT-35e` porte en outre un **contrat** : la série `ICT-Series` épingle
`requires-python >=3.9,<3.10`, donc son environnement n'est pas un remède suivable (§ 9.1).

Le point commun des trois premiers : **converger le noyau aurait produit une régression**, parce
que la pile requise n'a pas de version compatible avec 3.13. Les versions affichées sont alors
la version **juste**, pas une dette.

---

## 6. Delta depuis le dossier du 2026-11-28

**Sortis du résiduel A** :

- `GenAI/Audio/02-Advanced/Audio-02-09-Text-to-Song-Multilingue-Python.ipynb` : sorti du
  **prédicat A** le 2026-12-13 par la déclaration de noyau véridique (`acestep`, #31871). Son
  runtime est **toujours 3.10.20** : il reste dans le résiduel du prédicat B (§ 1.1) ;
- `Argumentation-02-Fallacies-Detection` : convergence livrée côté exécution (cellules
  déterministes reprises, cellules LLM maintenues hors canon) ; son kernel reste
  `coursia-argumentanalysis` en 3.11.9, donc il est **sorti de A et toujours dans B** ;
- `Audio 02-2-XTTS-Voice-Cloning` : plus présent sous ce nom (renommé dans la série Audio).

**Entrés au résiduel A** :

| Carnet | Version | Origine |
|---|---|---|
| `SciencesCalcul/Mathematiques/Noeuds/KNOTS-05…` et `KNOTS-07…` | 3.12.3 | jamais rejoués au canon depuis #29548 (numpy 1.x) |
| `SymbolicAI/Lean/Galois/GALOIS-01…` | 3.12.3 | carnet ajouté par #30201 |
| `SciencesCalcul/Mathematiques/Grothendieck/GROTH-07…` | 3.12.3 | carnet ajouté par #30144 |
| `IIT/IIT-10-ModeleBoucle…` | 3.9.23 | carnet ajouté par #30198 (`pyphi`) |
| `IIT/ICT-Series/ICT-35e-HumorCompression…` | 3.8.0 | carnet ajouté par #30963, corrigé en markdown par #31115 (C.3 : pas de ré-exécution) |
| `GenAI/Security/Tooling/Tooling-MCP-Audit-DataGouv…` | 3.8.0 | hors du dossier du 28/11 |
| `GenAI/SemanticKernel/SemanticKernel-08-MCP-Python…` | 3.12.3 | hors du dossier du 28/11 |
| `GenAI/Texte/Texte-06-PDF_Web_Search-Python…` | 3.12.11 | hors du dossier du 28/11 |

**Le cas des neuf carnets « sous PR ouverte » du dossier du 28/11** : leurs PR sont fusionnées,
mais ces fusions étaient des **renommages** — les carnets restent hors canon (ils figurent toujours
dans le tableau du § 4).

---

## 7. La fournée homogène qui reste, et sa précondition

Le dossier du 28/11 concluait : « aucune fournée homogène ne s'ouvre avant » la réponse aux
décisions. La lecture du 13/12 change deux choses :

1. **l'angle mort du prédicat A** (§ 1.1) ouvre une classe plus large et plus diverse : 50
   carnets à kernel nommé ou absent, dont 21 `coursia-ml-training` (formation ML : GPU,
   multi-seed) et 10 `pyphi` (3.9.x, hors canon par construction) ;
2. **la classe « QC exécutable localement » ne contient aucun carnet de cours** (§ 4.1) : le seul
   carnet sans dépendance QC (`runner.ipynb`) est un outil du cloud de recherche. La fournée ne
   peut donc **pas** s'appuyer sur la famille QC — contre ce qu'annonçait la première version de
   ce document.

Candidats déterministes CPU, sans barrière extérieure détectée à la lecture :

| Carnet | Version | Note |
|---|---|---|
| `GameTheory/GameTheory-11c-Global-Games-Python.ipynb` | 3.12.3 | jeu fini, CPU — **jumeau C#** : `GameTheory-11c-Global-Games-CSharp.ipynb` |
| `SymbolicAI/Lean/Galois/GALOIS-01…-Python.ipynb` | 3.12.3 | SymPy, CPU — **sans jumeau C#** |
| `SciencesCalcul/Mathematiques/Grothendieck/GROTH-07…-Python.ipynb` | 3.12.3 | CPU — **jumeau C#** ; PR #31930 ouverte sur la paire, hors périmètre d'une autre lane |
| `IIT/ICT-Series/ICT-35e-HumorCompression…` | 3.8.0 | **Python 3.8** : hors du champ du fixer 3.13 |

**Contrainte de parité** : deux de ces carnets de cours sont **jumeaux** d'un carnet C#
(`scripts/notebook_tools/twin_pairs.d/`) ; ré-exécuter le seul côté Python ferait **rougeir**
`check_twin_parity.py`. Une fournée honnête ré-exécute **les deux côtés** de chaque paire.

**État de la fournée au 13/12 : première tranche livrée.** `GameTheory-11c` (côté Python et côté
C#) et `GALOIS-01` ont été ré-exécutés sous le canon 3.13 sans écart numérique ; la paire
`GameTheory-11c` est attestée (`audit_kind: measured`). `GROTH-07` reste hors de cette lane :
une PR est ouverte sur la paire par une autre lane.

**Seconde tranche livrée le 13/12 (PR #31939) — un carnet de l'angle mort, et une contrainte de
garde apprise à cette occasion.** `SocialChoice/ChoixSocial-04-Computational-Aggregation-SAT-Z3-Python.ipynb`
était le seul carnet de la série `SocialChoice` que la classe de l'angle mort (§ 1.1) rendait
convergent sur CPU : il déclare le kernel `python3-wsl` (3.12.3) et ne demande ni GPU ni service
externe. Son blocage n'était pas scientifique mais **portable** : le carnet bornait la construction
SAT/z3 par `signal.alarm`, dont `SIGALRM` n'existe que sur Unix — il ne pouvait donc pas
s'exécuter sur le canon du dépôt. Le budget est devenu une échéance portable vérifiée *dans* la
boucle de construction, pendant que le kernelspec passait à `python3` (3.13.16) ; le carnet a été
ré-exécuté de bout en bout sur le canon, sans erreur, et les verdicts comme la frontière d'abandon
sont inchangés. Le jumeau C# n'est pas modifié : la différence unilatérale est consignée dans
`scripts/notebook_tools/twin_pairs.d/` et attestée **après** le commit de contenu.

**Ce que cette tranche enseigne à la fournée.** Changer le *nom* du noyau est **rouge par
construction** dans `check_kernel_drift.py` : la table des transitions canon exige le même
`kernelspec.name` des deux côtés, parce qu'un changement de noyau ne se deduit pas d'une version.
Le garde a donc fired malgré une ré-exécution complète et sans dérive de signature. La voie
ouverte par le dépôt est la section `## Diagnostic dérive` du body (exemption C.4), qui documente
l'écart et rend le finding *acknowledged* plutôt que bloquant. Pour les carnets de l'angle mort
dont le noyau nommé est déjà un environnement 3.13, la voie ordinaire reste la table des
transitions scopées (même nom de noyau) : c'est le **nom** qui change, pas la version.

**Précondition — installabilité dans le canon 3.13 : MESURÉE le 13/12.** Le canon est l'env conda
`coursia-canonical` (kernel `python3` → `~/.conda/envs/coursia-canonical/python.exe`),
**Python 3.13.16**, avec `numpy 2.5.2`, `scipy 1.18.1`, `matplotlib 3.10.3`, `sympy 1.14.0`,
`scikit-learn 1.6.1`, `pandas 3.1.1`. Les deux piles de la fournée (`numpy`/`scipy`/`matplotlib`
pour `GameTheory-11c`, `sympy` pour `GALOIS-01`) sont **installées et sans descente de
bibliothèque** : le fixer déterministe (`scripts/notebook_tools/batch_reexecute.py` sous le
kernel `python3` du canon) s'applique. Restent non mesurés : `transformers` (piles GenAI) et
`numpy 1.x` (hors canon par construction, § 5).

**Précondition — reproductibilité des sorties : MESURÉE le 13/12.** Une convergence ne peut
certifier que ce qui se rejoue à l'identique. La mesure porte sur
`Search/_archive/Exploration_non_informée_et_informée_intro.ipynb` (kernel `python3`, version
enregistrée 3.12.13), candidat de la classe « sans barrière » : la cellule d'algorithme
génétique **n'est pas amorcée**. Deux exécutions consécutives du carnet sur le **même** poste,
le **même** interpréteur (3.13.16) et les **mêmes** bibliothèques donnent deux résultats
différents — `Fitness = 16` puis `Fitness = 20`, avec des solutions distinctes — et la cellule
A*/UCS diffère aussi (durées). Le carnet a donc été **rejoué puis laissé intact** : commiter
cette ré-exécution aurait encodé un tirage aléatoire, pas une convergence.

Ce que cela ajoute à la fournée : le critère « sources et sorties identiques » ne porte que
sur les cellules **déterministes**. Un carnet qui porte une cellule stochastique non amorcée
exige qu'on fixe l'amorce **avant** la tranche — c'est un changement de contenu, donc un grain
distinct, à ne pas confondre avec la convergence du runtime.

---

## 8. Décisions retenues (13/12)

Les sept décisions sont **tranchées**. Leur arbitrage ne demande rien au mainteneur : c'est un
choix de prédicat de mesure, de forme de note ou d'ordre de file. Le coordinateur (`myia-ai-01`)
a arbitré **D6** le 13/12 ; il a renvoyé **D1 à D5 et D7** à la lane, qui tranche par sa
recommandation. La phrase d'arbitrage est écrite sur l'issue #23384.

| Décision | Retenue | Arbitre par |
|---|---|---|
| **D1** — les 95 carnets QC Cloud | **(a)** hors périmètre de convergence tant que l'image QC Cloud n'est pas en 3.13 | lane |
| **D2** — le témoin et la sonde | **(a)** canon non applicable : ils attestent un autre runtime | lane |
| **D3** — `RLPT-00e` (3.14.3) | **(a)** au-dessus du canon, rien à faire | lane |
| **D4** — les 15 carnets GenAI hors QC | **(c)** une fournée par pile dès que la pile s'installe en 3.13 sans faire descendre de bibliothèque, puis **(a)** pour les piles qui ne passent pas la mesure | lane |
| **D5** — le hors canon par construction (§ 5) | **(a)** sortis du compte de convergence et inscrits dans le corps de l'issue | lane |
| **D6** — le prédicat de mesure | **(c)** puis **(a)** : les deux séries publiées côte à côte, A en historique, B en jauge de dette ; la convergence se mesure sur B | coordinateur |
| **D7** — les 50 carnets à kernel nommé ou absent | **(a)** : ils entrent dans le plan de convergence, en distinguant les `pyphi` (hors canon par construction, § 5) des autres | lane |

**D6 — le prédicat de mesure.** Le prédicat A reste lisible comme **série historique** (son
prédicat est écrit, donc reproductible) ; le prédicat B (runtime réel) devient la **jauge de
dette** et **c'est sur B que la convergence se mesure**. Motif : A est démontré **aveugle** sur 50
carnets (§ 1.1) et **faux positif** sur sa propre série — la campagne de noyau véridique
(#31871, #31897) fait baisser A sans aucune convergence de runtime, `Audio-02-09` en est
l'exemple mesuré. Un registre qui ment sur sa tendance est pire qu'un registre qui change de
méthode.

**D1 et D7 — le périmètre de convergence.** D1 sort la famille QC Cloud du périmètre tant que
son image n'est pas en 3.13 ; D7 y fait entrer les carnets à kernel nommé, qui sont hors canon
au même titre que les autres. Un kernel nommé est une **déclaration d'intention**, pas une preuve
d'exécution au canon : il ne fonde pas une exclusion.

**D5 — le hors canon par construction.** Ces carnets sortent du **compte de convergence** et sont
inscrits dans le corps de l'issue. Sans cela, le compte reste un compte de **dette** et
surestime le travail restant : converger le noyau y produirait une régression, pas une
convergence.

---

## 9. La partition d'éligibilité — calculée par l'organe

Les sections 4 et 5 classaient le résiduel **à la main**, ligne par ligne. L'organe
`notebook_env_census.py` porte désormais un mode `--eligibility` qui calcule cette
partition : la population hors canon (prédicats A ∪ B) se partage en familles de
**dette réelle** et de **non-dette**.

Mesure sur `efdfed86d5e6` (`origin/main` au 13/12) :

| Famille | Carnets | Ce qu'elle dit |
|---|---|---|
| `outillage` | 2 | le carnet vit hors de `MyIA.AI.Notebooks/` : le témoin et la sonde attestent un runtime qui leur est propre (D2) |
| `plateforme` | 96 | la famille QC Cloud : l'interpréteur est fixé par la plateforme (D1) |
| `contrat` | 17 | la série épingle un environnement que le canon ne peut pas héberger (D5) |
| `hors_canon_avance` | 1 | `RLPT-00e` (3.14.3) : converger serait une rétrogradation (D3) |
| `inconnu` | 2 | aucune version déclarée |
| `actionnable_canonique` | 19 | le saut vers le canon est dans la table des transitions canoniques : le fixer suffit |
| `actionnable_hors_table` | 35 | le saut n'y est pas : converger demande une décision, pas un fixer |

Commande de reproduction :

```
python scripts/notebook_tools/notebook_env_census.py . --eligibility
```

La lecture des pins n'est pas réimplémentée : le détecteur natif
(`check_kernel_drift.canonical_env_hint`) la fait déjà, et l'organe lui pose la question —
« ce pin peut-il héberger le canon ? ».

### 9.1 Ce que la partition corrige

`ICT-18e-HumorCompression-Python.ipynb` était classé « sans barrière » en § 4 : la
lecture du code n'y voyait aucune barrière. La série `ICT-Series` épingle
`requires-python >=3.9,<3.10` — le carnet est **bloqué par contrat**, comme `IIT-10`.
Sa ré-exécution sous 3.13 a été **tentée puis abandonnée** : l'organe de drift écrit que
l'environnement épinglé n'est pas un remède suivable, et que le carnet ne peut tourner
que dans une interpreter de la même majeure.mineure que celle de la base.

### 9.2 Un pin que le détecteur natif ne voit pas

La convention du dépôt `<carnet>-requirements.txt` (un fichier par carnet) échappe à la
marche d'ancêtres du détecteur natif, qui ne lit que `requirements.txt` et
`pyproject.toml`. `KNOTS-05` et `KNOTS-07` épinglent `numpy>=1.24,<2.0` par ce canal :
sans cette lecture, ils passeraient pour actionnables alors que leur pin interdit le
canon. L'organe de census lit ce canal en plus.

### 9.3 Ce que la partition ne dit pas

« Actionnable » dit ce que le contrat et le nom de noyau autorisent. Cela ne dit pas que
le carnet s'exécute : la lecture du code (GPU, service externe, modèle absent) reste un
verdict à confirmer par une exécution (réserve du § 4).

Et l'inventaire des `actionnable` est **presque épuisé pour la convergence locale** : ce
qui reste relève des piles GPU (GenAI Image, Video, Audio, PostTraining), des appels
d'API externe (Medical-Chatbot, recherche web, MCP), des noyaux nommés dont
l'environnement n'est pas au canon (`coursia-ml-training` est en 3.11.16 sur ce poste ;
`open_spiel` n'est pas dans l'environnement canon), et des carnets déjà livrés par cette
campagne. C'est une **lecture de code**, pas un verdict d'exécution.

---

## 10. Ce que ce document ne dit pas

- **L'installabilité dans le canon 3.13 n'a été mesurée que pour deux piles** (numpy/scipy/
  matplotlib, sympy — § 7). Les classes « sans barrière » restent des lectures de code pour les
  autres, pas des verdicts d'exécution.
- **La prose quantitative n'a pas été re-dérivée.** Une convergence ré-exécute les carnets et
  réécrit leur prose par script (jamais à la main dans le JSON) ; ce document ne préjuge pas de
  ces écarts.
- **Les 95 carnets QC Cloud ne sont pas inventoriés un à un** : ils sont comptés et classés par
  sous-famille (§ 4.2).
- **Le compte du 02/12 (114) n'est pas comparable** au 122 de ce document : prédicat non écrit,
  cf § 1.

---

## Voir aussi

- [#23384](https://github.com/jsboige/CoursIA/issues/23384) — l'issue et ses dossiers de mesure
- [`notebook_env_census.py`](../../scripts/notebook_tools/notebook_env_census.py) — l'organe
  d'agrégat du dépôt ; ses modes `--off-canon` (prédicats A et B, angle mort) et
  `--eligibility` (partition d'éligibilité, § 9) rendent les mesures de ce document
  reproductibles ligne à ligne
- [`batch_reexecute.py`](../../scripts/notebook_tools/batch_reexecute.py) — le fixer de
  ré-exécution sous le kernel canon
- [`check_kernel_drift.py`](../../scripts/notebook_tools/check_kernel_drift.py) — le ratchet
  kernel / format flottant entre base et PR
- [`lib-versions.md`](lib-versions.md) — manifeste canonique des versions de bibliothèques et
  garde advisory sur les carnets modifiés (le même problème, au niveau des versions)
