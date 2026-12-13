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

### 1.1 L'angle mort du prédicat A — 49 carnets

Le prédicat A ne compte que les carnets dont le `kernelspec` est le kernel **générique**
(`python3` / `python`). Or un carnet qui déclare un kernel **nommé** (`coursia-ml-training`,
`pyphi`, `gametheory-wsl`, `acestep`, `dia-tts`…) sort du compte A **même si son runtime
Python est hors canon**.

Mesure au 2026-12-13 : **49 carnets** sont hors canon 3.13 par leur version runtime déclarée,
et **n'apparaissent pas** dans le compte A.

| Kernel nommé | Carnets | Versions |
|---|---|---|
| `coursia-ml-training` | 20 | 3.10.19 → 3.12.15 |
| `pyphi` | 6 | 3.9.25 |
| `pyphi-iit` | 4 | 3.9.23 → 3.9.25 |
| `python3-wsl` | 5 | 3.12.3 |
| `gametheory-wsl` | 2 | 3.11.16 → 3.11.17 |
| `gsplat310` | 2 | 3.10.22 |
| `acestep` · `dia-tts` · `rvc-wsl` · `basicpitch-t4` · `py310-gpu` · `coursia-drift` · `coursia-argumentanalysis` · `leandojo-v2` · `python3-sc16-concrete-wsl` | 1 chacun | 3.10.19 → 3.12.3 |

**Le risque de mesure est immédiat et en cours** : la campagne « déclaration de noyau véridique »
(#31897, #31871) fait passer des carnets de `python3` à un kernel nommé. Ce geste est **correct**
(métadonnées honnêtes), mais il **fait baisser le compte A sans aucune convergence de runtime**.
Le carnet `Audio-02-09-Text-to-Song-Multilingue-Python.ipynb` en est l'exemple mesuré : il est
sorti du compte A le 2026-12-13 (kernel `acestep`), son runtime est toujours **3.10.20**.

Autrement dit : **la série A ne peut pas servir de jauge de convergence tant que le prédicat
A n'est pas comparé au prédicat B.** C'est la décision D6 (§ 7).

### 1.2 Deux carnets sans version déclarée

`Compression-06c-Prior-Universel-Melange-Bayesien-Python.ipynb` (`kernelspec: python3`) et
`PT_13_dapo_drgrpo_corrections.ipynb` (`kernelspec: coursia-ml-training`) n'ont **pas** de
`language_info.version`. Ils ne sont pas « hors canon » : ils sont **inconnus** — leur version n'a
pas été enregistrée. Le premier a pourtant bien été exécuté (métadonnées `papermill` du
2026-12-06) : chacune de ses cellules de code porte un `execution_count` et une sortie. Un
prédicat littéral « la version ne commence pas par 3.13 » les compterait à tort : ils sont
comptés à part.

**Périmètre** : tout `*.ipynb` du dépôt **hors `_archive`** — donc `MyIA.AI.Notebooks/`, les
témoins (`docker-configurations/notebook-runner/witness/`) et l'outillage
(`scripts/notebook_tools/`). C'est le même périmètre que le dossier du 28/11.

**Instruments** :

- agrégat de versions et de kernelspec :
  `python scripts/notebook_tools/notebook_env_census.py "MyIA.AI.Notebooks/**/*.ipynb" --json`
  (l'organe du dépôt) ;
- résiduel par carnet : lecture des blobs `metadata.kernelspec` / `metadata.language_info` sous
  les prédicats ci-dessus. Le tri par classe de barrière se fait par **AST sur le code des
  cellules**, pas par sous-chaîne : un carnet QC embarque le `main.py` du jumeau cloud dans une
  cellule « REFERENCE QC », et une recherche de sous-chaîne les compterait à tort.

---

## 2. État mesuré au 2026-12-13 (`d4e183413d`)

| Mesure | Valeur |
|---|---|
| carnets `*.ipynb` hors `_archive` | 2 583 |
| famille kernel `python3` / `python` (prédicat A) | 1 484 |
| language_info `python` (prédicat B) | 1 645 |
| **hors canon 3.13, kernel générique (A)** | **121** (version déclarée) + 1 (version absente) = **122** |
| **hors canon 3.13, kernel nommé (§ 1.1)** | **49** |
| **hors canon 3.13, kernel générique ou nommé (B)** | **170** (version déclarée) + 2 (version absente) = **172** |
| dont sous `QuantConnect/` (A) | 96 (90 d'exécution QC Cloud + 6 locaux) |
| dont hors `QuantConnect/` (A) | 26 (25 avec version déclarée + 1 sans) |

**Le chiffre à retenir n'est pas 122 mais 170** : 122 est le compte du prédicat historique, 170
est celui du runtime réel (kernel générique ou nommé). L'écart de 48 est l'angle mort du § 1.1.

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
| `GenAI/Image/02-Advanced/02-3-Generation-Image-MMDiT.ipynb` | 3.10.20 | GPU | `torch` cuda |
| `GenAI/Image/02-Advanced/02-5-Bonsai-Image-Ternary.ipynb` | 3.10.11 | sans barrière | génération d'image, à vérifier à l'exécution |
| `GenAI/Image/examples/science-diagrams.ipynb` | 3.10.18 | API externe | tracé de diagrammes par LLM |
| `GenAI/Security/Tooling/Tooling-MCP-Audit-DataGouv.ipynb` | 3.8.0 | API externe | Python 3.8 : hors des versions que le dépôt supporte |
| `GenAI/SemanticKernel/08-SemanticKernel-MCP.ipynb` | 3.12.3 | sans barrière | client MCP, sans appel LLM dans le code |
| `GenAI/Texte/06_PDF_Web_Search.ipynb` | 3.12.11 | API externe | recherche web + LLM |
| `GenAI/Texte/10e_LLamaSharp_DotNet_BakeOff.ipynb` | 3.11.9 | sans barrière (lecture) | sous-processus .NET + modèles GGUF : barrière hors lecture |
| `GenAI/Texte/11_Quantization.ipynb` | 3.11.15 | API externe | quantification par LLM |
| `GenAI/Texte/TransformerVariants/TV-02-MoE-SOTA-Python.ipynb` | 3.12.13 | GPU | OLMoE sur cuda (12,89 Gio lus dans la sortie) |
| `GenAI/Video/02-Advanced/02-2-Generation-Video-Legere.ipynb` | 3.12.13 | GPU | `torch` cuda |
| `GenAI/Video/03-Orchestration/03-2-Video-Workflow-Orchestration.ipynb` | 3.12.13 | API externe | orchestration + LLM |
| `GenAI/Video/04-Applications/04-5-Video-Cloud-API.ipynb` | 3.11.9 | sans barrière (lecture) | API vidéo cloud |
| `IIT/ICT-Series/ICT-35e-HumorCompression-Python.ipynb` | 3.8.0 | sans barrière | Python 3.8 : hors des versions que le dépôt supporte |
| `IIT/IIT-10-ModeleBoucle-PhiSubstratVsDeroule-Python.ipynb` | 3.9.23 | hors canon par construction | `pyphi` — voir § 5 |
| `RL/PostTraining/RLPT-00e-DPO-TRL-Python.ipynb` | 3.14.3 | hors canon par construction | au-dessus du canon |
| `SciencesCalcul/Informatique/Compression/Compression-06c-…-Python.ipynb` | — | version non déclarée | exécuté par papermill le 2026-12-06, version non enregistrée |
| `SymbolicAI/Lean/Galois/GALOIS-01-…-Python.ipynb` | 3.12.3 | sans barrière | SymPy, CPU |
| `SymbolicAI/Lean/Grothendieck/GROTH-07-Capacity-Python.ipynb` | 3.12.3 | sans barrière | arithmétique, CPU |
| `SymbolicAI/Lean/Noeuds/KNOTS-05-Dynamique-Tresses-Python.ipynb` | 3.12.3 | hors canon par construction | numpy 1.x — voir § 5 |
| `SymbolicAI/Lean/Noeuds/KNOTS-07-Feuilletages-Godbillon-Vey-Python.ipynb` | 3.12.3 | hors canon par construction | numpy 1.x — voir § 5 |
| `docker-configurations/notebook-runner/witness/witness-python3.ipynb` | 3.12.3 | témoin | atteste l'image d'apprentissage |
| `scripts/notebook_tools/verify_runtime_smoke.ipynb` | 3.11.9 | sonde | atteste l'environnement vérifié |

**Classe « sans barrière » = lecture du code, pas exécution.** Un carnet classé « sans barrière »
peut exiger un modèle, un fichier ou une dépendance absente du poste : la lecture ne le prouve
pas. Ces verdicts sont à confirmer par une exécution, pas par une chaîne de caractères.

### 4.1 La classe QC exécutable localement est rechargée

Le 28/11, la classe « QC exécutable localement » était **épuisée** par la PR #28943 (fusionnée
le 29/11 : `QC-Py-27`, `QC-Py-35`, `QC-Py-41`). Elle est **rechargée** aujourd'hui de 5 carnets,
tous en `3.11.0` / `3.11.14` :

| Carnet | Version |
|---|---|
| `QuantConnect/Python/QC-Py-08-Multi-Asset-Strategies.ipynb` | 3.11.0 |
| `QuantConnect/Python/QC-Py-10-Risk-Portfolio-Management.ipynb` | 3.11.0 |
| `QuantConnect/Python/QC-Py-10b-Portfolio-Risk-Controls.ipynb` | 3.11.0 |
| `QuantConnect/Python/QC-Py-10c-Risk-Models-Layered-Strategy.ipynb` | 3.11.0 |
| `QuantConnect/Python/QC-Py-11-Technical-Indicators.ipynb` | 3.11.14 |

S'y ajoute `QuantConnect/projects/Research-Executor/runner.ipynb` (3.11.14), qui **n'est pas un
carnet de cours** (outil d'exécution du cloud de recherche).

Ces six carnets n'ont **ni import QC réel ni appel `QuantBook()`** : le tri a été fait par AST sur
le code des cellules.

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
| `SymbolicAI/Lean/Noeuds/KNOTS-05-Dynamique-Tresses-Python.ipynb` | 3.12.3 | **numpy 1.x** exigé (`numpy 1.26.4` cité dans le carnet) ; numpy 1.x ne supporte pas Python 3.13. Verdict déjà posé par #29548 |
| `SymbolicAI/Lean/Noeuds/KNOTS-07-Feuilletages-Godbillon-Vey-Python.ipynb` | 3.12.3 | idem |
| `IIT/IIT-10-ModeleBoucle-PhiSubstratVsDeroule-Python.ipynb` | 3.9.23 | **`pyphi`**, épinglé `requires-python >=3.9,<3.10` (mesure #19160) : converger serait une régression, pas une convergence |
| `RL/PostTraining/RLPT-00e-DPO-TRL-Python.ipynb` | 3.14.3 | au-dessus du canon |
| `docker-configurations/notebook-runner/witness/witness-python3.ipynb` | 3.12.3 | témoin : atteste l'image d'apprentissage, pas le canon du dépôt |
| `scripts/notebook_tools/verify_runtime_smoke.ipynb` | 3.11.9 | sonde : atteste l'environnement vérifié |

S'y ajoutent deux carnets **Python 3.8** (`Tooling-MCP-Audit-DataGouv`, `ICT-35e`) : hors des
versions que le dépôt supporte, ils relèvent d'une **modernisation**, pas d'un fixer de 3.13.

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
| `SymbolicAI/Lean/Noeuds/KNOTS-05…` et `KNOTS-07…` | 3.12.3 | jamais rejoués au canon depuis #29548 (numpy 1.x) |
| `SymbolicAI/Lean/Galois/GALOIS-01…` | 3.12.3 | carnet ajouté par #30201 |
| `SymbolicAI/Lean/Grothendieck/GROTH-07…` | 3.12.3 | carnet ajouté par #30144 |
| `IIT/IIT-10-ModeleBoucle…` | 3.9.23 | carnet ajouté par #30198 (`pyphi`) |
| `IIT/ICT-Series/ICT-35e-HumorCompression…` | 3.8.0 | carnet ajouté par #30963, corrigé en markdown par #31115 (C.3 : pas de ré-exécution) |
| `GenAI/Security/Tooling/Tooling-MCP-Audit-DataGouv…` | 3.8.0 | hors du dossier du 28/11 |
| `GenAI/SemanticKernel/08-SemanticKernel-MCP…` | 3.12.3 | hors du dossier du 28/11 |
| `GenAI/Texte/06_PDF_Web_Search…` | 3.12.11 | hors du dossier du 28/11 |

**Le cas des neuf carnets « sous PR ouverte » du dossier du 28/11** : leurs PR sont fusionnées,
mais ces fusions étaient des **renommages** — les carnets restent hors canon (ils figurent toujours
dans le tableau du § 4).

---

## 7. La fournée homogène qui reste, et sa précondition

Le dossier du 28/11 concluait : « aucune fournée homogène ne s'ouvre avant » la réponse aux
décisions. La lecture du 13/12 change deux choses :

1. **la classe QC locale est rechargée** (§ 4.1) et n'a aucune précondition extérieure à la lane
   — exécution locale, CPU, sans API, sans GPU ;
2. **l'angle mort du prédicat A** (§ 1.1) ouvre une classe plus large et plus diverse : 49
   carnets à kernel nommé, dont 20 `coursia-ml-training` (formation ML : GPU, multi-seed) et 10
   `pyphi` (3.9.x, hors canon par construction).

Candidats déterministes CPU, sans barrière extérieure détectée à la lecture :

| Carnet | Version | Note |
|---|---|---|
| `QuantConnect/Python/QC-Py-08-Multi-Asset-Strategies.ipynb` | 3.11.0 | QC local |
| `QuantConnect/Python/QC-Py-10-Risk-Portfolio-Management.ipynb` | 3.11.0 | QC local |
| `QuantConnect/Python/QC-Py-10b-Portfolio-Risk-Controls.ipynb` | 3.11.0 | QC local |
| `QuantConnect/Python/QC-Py-10c-Risk-Models-Layered-Strategy.ipynb` | 3.11.0 | QC local |
| `QuantConnect/Python/QC-Py-11-Technical-Indicators.ipynb` | 3.11.14 | QC local |
| `GameTheory/GameTheory-11c-Global-Games-Python.ipynb` | 3.12.3 | jeu fini, CPU |
| `SymbolicAI/Lean/Galois/GALOIS-01…` | 3.12.3 | SymPy, CPU |
| `SymbolicAI/Lean/Grothendieck/GROTH-07…` | 3.12.3 | CPU |
| `IIT/ICT-Series/ICT-35e-HumorCompression…` | 3.8.0 | **Python 3.8** : hors du champ du fixer 3.13 |

**Précondition non levée** : l'installabilité de chaque pile dans le canon 3.13 n'a **pas** été
mesurée (numpy 2 vs 1, `scikit-learn`, `sympy`, `transformers`). C'est le même point que le
dossier du 28/11 : un fixer déterministe (`scripts/notebook_tools/batch_reexecute.py` sous le
kernel `python3` du canon) s'applique **si** la pile s'installe sans faire descendre de
bibliothèque. Une ré-exécution de repli ne se commite pas (C.2).

---

## 8. Décisions demandées (une lettre par ligne suffit)

Les décisions D1 à D4 du dossier du 28/11 restent ouvertes ; le 13/12 en ajoute deux. Elles sont
portées au registre `ASK-USER` du dashboard `global` (une lane, une entrée) — c'est là qu'elles
doivent vivre, pas dans un fil d'issue.

- **D1 — les 90 carnets QC Cloud.** (a) les sortir du périmètre de convergence tant que l'image
  QC Cloud n'est pas en 3.13 ; (b) les garder dans le compte comme « attente de l'image QC
  Cloud » ; (c) ouvrir un chantier d'exécution via QC Cloud. *Recommandation : (a).*
- **D2 — le témoin et la sonde.** (a) canon non applicable : ils attestent un autre runtime ;
  (b) les ré-exécuter sous le canon. *Recommandation : (a).*
- **D3 — `RLPT-00e` (3.14.3).** (a) le tenir pour au-dessus du canon, rien à faire ; (b) le
  ré-exécuter en 3.13. *Recommandation : (a).*
- **D4 — les 15 carnets GenAI hors QC.** (a) chaque pile garde son canon : après une
  ré-exécution réelle dans sa pile, le carnet prend un kernelspec nommé et sort du compte A ;
  (b) les laisser dans le compte ; (c) une fournée par pile dès que la pile s'installe en 3.13
  sans faire descendre de bibliothèque. *Recommandation : (c) pour les piles qui passent la
  mesure, (a) pour les autres.*
- **D5 — le hors canon par construction (6 carnets, § 5).** (a) les sortir du compte de
  convergence et l'écrire dans le corps de l'issue (numpy 1.x, `pyphi`, 3.14, témoin, sonde) ;
  (b) les garder dans le compte et rouvrir la question à chaque passage. *Recommandation : (a).*
  Sans (a), le compte reste un compte de **dette** et surestime le travail restant.
- **D6 — le prédicat de mesure (nouveau, § 1.1).** (a) le prédicat de référence devient le
  **runtime réel** (prédicat B, 170 carnets), le prédicat A étant démontré **aveugle** sur 49
  carnets et **faux positif** sur la série (déclarations de noyau véridique) ; (b) garder A comme
  prédicat unique, et accepter que la série se trompe à la baisse ; (c) publier les deux séries
  côte à côte, avec A comme historique et B comme jauge de dette. *Recommandation : (c) puis
  (a)* — la série historique reste lisible, et la jauge de travail est honnête.
- **D7 — les 49 carnets à kernel nommé (nouveau, § 1.1).** (a) les compter dans le plan de
  convergence (ils sont hors canon, kernel ou pas) ; (b) les déclarer hors périmètre parce que
  leur kernel est nommé (un kernel nommé est une déclaration d'intention, pas une preuve
  d'exécution au canon). *Recommandation : (a)*, en distinguant les 10 `pyphi` (hors canon par
  construction, § 5) des 39 autres.

---

## 9. Ce que ce document ne dit pas

- **L'installabilité dans le canon 3.13 n'a pas été mesurée.** Aucun carnet n'a été exécuté pour
  cette mesure : les classes « sans barrière » sont des lectures de code, pas des verdicts
  d'exécution.
- **La prose quantitative n'a pas été re-dérivée.** Une convergence ré-exécute les carnets et
  réécrit leur prose par script (jamais à la main dans le JSON) ; ce document ne préjuge pas de
  ces écarts.
- **Les 90 carnets QC Cloud ne sont pas inventoriés un à un** : ils sont comptés et classés par
  sous-famille (§ 4.2).
- **Le compte du 02/12 (114) n'est pas comparable** au 122 de ce document : prédicat non écrit,
  cf § 1.

---

## Voir aussi

- [#23384](https://github.com/jsboige/CoursIA/issues/23384) — l'issue et ses dossiers de mesure
- [`notebook_env_census.py`](../../scripts/notebook_tools/notebook_env_census.py) — l'organe
  d'agrégat du dépôt
- [`batch_reexecute.py`](../../scripts/notebook_tools/batch_reexecute.py) — le fixer de
  ré-exécution sous le kernel canon
- [`check_kernel_drift.py`](../../scripts/notebook_tools/check_kernel_drift.py) — le ratchet
  kernel / format flottant entre base et PR
- [`lib-versions.md`](lib-versions.md) — manifeste canonique des versions de bibliothèques et
  garde advisory sur les carnets modifiés (le même problème, au niveau des versions)
