# Série second pilote `IIT` — qualification complète

> REFERENCE — vivante — dernière révision 2026-12-31

Seize carnets, seize valeurs justifiées. Après le pilote `NLP` (#24996), la série
`MyIA.AI.Notebooks/IIT` est le **second pilote** : elle porte les deux axes sur un
corpus de langue et de forme différentes — sept carnets Python (six PyPhi, un NumPy),
quatre carnets C#, un jumeau Rust et quatre marches Lean —, du `D2` au `D4`, du
`R0` au `R2`.

Le périmètre est celui du **répertoire racine** de la série — glob non récursif
(`MyIA.AI.Notebooks/IIT/*.ipynb`) : les sous-séries (`ICT-Series/`, `iit_lean/`) et les
carnets ICT ne sont pas qualifiés ici. La racine compte **seize** carnets là où l'issue
#34288 en annonçait quinze : le jumeau Rust `IIT-05` y est entré depuis sa rédaction.

Toutes les mesures vivent dans [manifest.json](manifest.json) et y sont
**relues sur l'arbre** par l'organe (`--check` / `--refresh`) ; aucune n'est
écrite à la main. Ce document porte le jugement (pourquoi cette difficulté,
pourquoi cette dimension recherche) et renvoie au manifeste pour les nombres.

## Vue d'ensemble

| Carnet | Difficulte | Recherche | P | O | A | Kernel |
|---|---|---|---|---|---|---|
| IIT-01-IntroToPyPhi-CSharp.ipynb | **D2** | R0 | 2 | 2 | 2 | .NET (C#) |
| IIT-01-IntroToPyPhi-Python.ipynb | **D2** | R0 | 2 | 3 | 2 | Python 3 (PyPhi/IIT) |
| IIT-02-AdvancedTopics-CSharp.ipynb | **D2** | R1 | 2 | 2 | 2 | .NET (C#) |
| IIT-02-AdvancedTopics-Python.ipynb | **D2** | R1 | 2 | 3 | 2 | Python 3 (PyPhi/IIT) |
| IIT-03-CoarseGrainingMacroPhi-CSharp.ipynb | **D2** | R0 | 2 | 2 | 2 | .NET (C#) |
| IIT-03-CoarseGrainingMacroPhi-Python.ipynb | **D2** | R0 | 2 | 3 | 2 | pyphi |
| IIT-04-Le-Probleme-de-Frontiere-Python.ipynb | **D3** | R2 | 2 | 3 | 3 | Python 3 (PyPhi/IIT) |
| IIT-05-Lentilles-et-Dissociations-CSharp.ipynb | **D3** | R1 | 1 | 1 | 3 | .NET (C#) |
| IIT-05-Lentilles-et-Dissociations-Python.ipynb | **D3** | R1 | 1 | 1 | 3 | Python 3 (PyPhi/IIT) |
| IIT-05-Lentilles-et-Dissociations-Rust.ipynb | **D3** | R1 | 1 | 1 | 3 | Rust |
| IIT-06-L-Objet-qui-a-Mordu-IIT-Python.ipynb | **D4** | R2 | 2 | 3 | 4 | Python 3 (PyPhi/IIT) |
| IIT-07-Integration-Par-Coupes-Lean.ipynb | **D2** | R1 | 2 | 4 | 2 | Lean 4 (WSL) |
| IIT-08-Parite-De-Bout-En-Bout-Lean.ipynb | **D2** | R1 | 2 | 4 | 2 | Lean 4 (WSL) |
| IIT-08b-Parite-et-Broadcast-Lean.ipynb | **D2** | R1 | 2 | 4 | 2 | Lean 4 (WSL) |
| IIT-09-Capstone-Integre-et-Trivial-Lean.ipynb | **D3** | R1 | 2 | 4 | 3 | Lean 4 (WSL) |
| IIT-10-ModeleBoucle-PhiSubstratVsDeroule-Python.ipynb | **D3** | R1 | 2 | 3 | 3 | Python 3 |

## Ce que la série montre

- **Le premier `R0` de la qualification** : quatre carnets — IIT-01 et IIT-03, dans
  leurs deux langues — ne produisent aucun instrument propre. Ils transmettent l'API
  de PyPhi (ou de son port C#) et ses concepts, avec des démonstrations de contrôle.
  Le pilote `NLP` n'en portait aucun ; le `R0` existe, il a ici ses représentants.
- **Deux `R2` seulement** (`IIT-04`, `IIT-06`) sur seize : la série enseigne et outille
  (`R1`, dix carnets) plus qu'elle n'explore ; aucun `R3` — le débat Aaronson/Tononi
  est posé et **mesuré** par IIT-06, pas laissé ouvert.
- **Un seul `D4`** (`IIT-06`) : les quatre exercices y posent des questions sans
  résultat attendu. Neuf carnets sont `D2`, six `D3` — aucun `D1` : même une marche
  Lean demande de petites définitions vérifiées sur un témoin chiffré.
- **Quatre régimes d'outillage** : `O1` pour IIT-05 (trois jumeaux,
  NumPy / BCL / Rust std seuls) ; `O2` pour les jumeaux C# de la série PyPhi (le moteur
  partagé `ICT-Series/PyPhiBcl.cs`, chargé par `#load`, sans NuGet) ; `O3` pour les
  carnets Python PyPhi (environnement conda `pyphi`, Python 3.9, `pyphi==1.2.0`) ;
  `O4` pour les quatre marches Lean (toolchain `leanprover/lean4:v4.33.0`, lake
  `iit_lean`, noyau `lean4-wsl`).
- **Le champ `exigences` ne voit pas le WSL des carnets Lean** : l'organe de mesures rend
  `exigences.wsl = False` pour les quatre marches `Lean 4 (WSL)` — l'exigence est portée
  par le critère `O4` déclaré, pas par le champ mesuré.
- **Deux densités sous le plancher** : `IIT-09` (1078) et `IIT-10` (1033), contre 1200
  (#13410). L'organe le signale **sans échouer** — défaut d'enrichissement, pas raison
  de requalifier.

## Les seize qualifications

### IIT-01-IntroToPyPhi-CSharp.ipynb

**D2 · R0** — prérequis 2, outillage 2, autonomie 2

Prérequis : l'en-tête exige .NET 9 et le noyau « .NET (C#) », avec les mêmes notions de licence — théorie de l'information, algèbre linéaire (P2). Outillage : le moteur partagé de la série `ICT-Series/PyPhiBcl.cs` (port C# de PyPhi 1.2.0), chargé par `#load` — BCL seule, aucun paquet NuGet, aucune installation (O2). Autonomie : jumeau du carnet Python — trois exercices de comparaison de Φ et de concepts sur des réseaux fournis, vérifiés par assertions exécutables (A2). Niveau D2 = max(2, 2). Recherche R0 : transmission de l'API du moteur (Net, Sub, CES) et de ses concepts ; les démonstrations du §4 et du §6.1bis sont des contrôles, aucune question de mesure n'est posée.

Mesures : [manifest.json](manifest.json) porte les compteurs du carnet (exercices, cellules, prose, densité) · kernel `.NET (C#)` · exigences api=False gpu=False cloud=False wsl=False

### IIT-01-IntroToPyPhi-Python.ipynb

**D2 · R0** — prérequis 2, outillage 3, autonomie 2

Prérequis : l'en-tête exige Python 3.9 (obligatoire : PyPhi 1.2.0 importe `collections.Iterable`) et des notions de licence — théorie de l'information, algèbre linéaire des matrices de transition (P2). Outillage : PyPhi 1.2.0 dans un environnement conda dédié (`pyphi`, Python 3.9) créé par l'étudiant avec `scripts/setup_pyphi_env.*`, dont il doit lire les sorties (Network, Subsystem, CES, StateUnreachableError) (O3). Autonomie : les trois exercices comparent des Φ et des concepts sur des réseaux fournis — adaptation et vérification sur témoin chiffré (A2). Niveau D2 = max(2, 2). Recherche R0 : le carnet transmet l'API PyPhi et ses concepts (Φ, CES, complexe majeur) ; la démonstration d'asymétrie du §4 et la causalité événementielle du §6.1bis sont des contrôles du moteur, aucune question de mesure n'est posée.

Mesures : [manifest.json](manifest.json) porte les compteurs du carnet (exercices, cellules, prose, densité) · kernel `Python 3 (PyPhi/IIT)` · exigences api=False gpu=False cloud=False wsl=False

### IIT-02-AdvancedTopics-CSharp.ipynb

**D2 · R1** — prérequis 2, outillage 2, autonomie 2

Prérequis : jumeau du carnet Python — le carnet déclare le notebook 1 comme prérequis et reprend MIP, répertoires et CES (prérequis explicite de série, P2). Outillage : le moteur partagé `ICT-Series/PyPhiBcl.cs`, chargé par `#load` — BCL seule, aucun paquet NuGet (O2). Autonomie : trois exercices de comparaison de répertoires, de Big Φ et de réseau feed-forward, vérifiés par assertions (A2). Niveau D2 = max(2, 2). Recherche R1 : même matière que le jumeau Python — contraste anneau 4 nœuds AND/OR contre XOR 3 nœuds (§6.2), comptes du coût combinatoire (§7.1, « on mesure des comptes ») et comparaison des deux schémas de coupe (rapport 3:1, §8.1) ; verdict prédit d'avance.

Mesures : [manifest.json](manifest.json) porte les compteurs du carnet (exercices, cellules, prose, densité) · kernel `.NET (C#)` · exigences api=False gpu=False cloud=False wsl=False

### IIT-02-AdvancedTopics-Python.ipynb

**D2 · R1** — prérequis 2, outillage 3, autonomie 2

Prérequis : le carnet déclare « avoir complété le notebook 1 (IIT-01) » et s'appuie sur la MIP, les répertoires cause-effet et la CES qui y sont introduits (prérequis explicite de série, P2). Outillage : PyPhi 1.2.0 dans l'environnement conda `pyphi` (O3). Autonomie : les trois exercices explorent des répertoires, comparent le Big Φ de deux états et construisent un réseau feed-forward à 3 nœuds — adaptation et vérification (A2). Niveau D2 = max(2, 2). Recherche R1 : le §6.2 et le §7.1 mesurent le contraste anneau 4 nœuds AND/OR (Φ = 0,2569) contre XOR 3 nœuds (1,8750) et comptent le coût combinatoire (mécanismes, paires, bipartitions) — protocole de comparaison dont le verdict était prédit (« garantit un Big Φ > 0 ») ; le §8.1 compare deux schémas de coupe (rapport exact de 3:1). Contrôle et outil, pas exploration.

Mesures : [manifest.json](manifest.json) porte les compteurs du carnet (exercices, cellules, prose, densité) · kernel `Python 3 (PyPhi/IIT)` · exigences api=False gpu=False cloud=False wsl=False

### IIT-03-CoarseGrainingMacroPhi-CSharp.ipynb

**D2 · R0** — prérequis 2, outillage 2, autonomie 2

Prérequis : jumeau du carnet Python — suite de IIT-1 et IIT-2 (navigation « Précédent : IIT-2 »), qui ont introduit Φ et l'information efficace (prérequis explicite de série, P2). Outillage : le moteur partagé `ICT-Series/PyPhiBcl.cs` chargé par `#load` — BCL seule, aucun paquet NuGet, aucun réseau (O2). Autonomie : mêmes trois exercices (TPM AND, énumération des regroupements, hypothèse d'émergence), vérifiés par assertions (A2). Niveau D2 = max(2, 2). Recherche R0 : transmission de la méthode du coarse-graining et contrôle de cohérence (l'échelle macro rendue est le sous-système micro) ; aucune question de mesure propre.

Mesures : [manifest.json](manifest.json) porte les compteurs du carnet (exercices, cellules, prose, densité) · kernel `.NET (C#)` · exigences api=False gpu=False cloud=False wsl=False

### IIT-03-CoarseGrainingMacroPhi-Python.ipynb

**D2 · R0** — prérequis 2, outillage 3, autonomie 2

Prérequis : le carnet s'ouvre sur les carnets Intro et Sujets avancés, dont il reprend Φ, l'information efficace et les partitions (navigation « Précédent : IIT-2 » — prérequis explicite de série, P2). Outillage : le module `pyphi.macro` de PyPhi 1.2.0 dans l'environnement conda `pyphi` (O3). Autonomie : l'exercice 1 construit une TPM AND à 3 nœuds et l'exercice 3 un macro-nœud, mesurés par l'organe — adaptation et vérification sur témoin chiffré (A2). Niveau D2 = max(2, 2). Recherche R0 : le carnet transmet la méthode du coarse-graining (`effective_info`, `all_groupings`, `MacroSubsystem`) ; l'« interprétation honnête » du §3 est un contrôle de cohérence (le `macro_subsystem()` rendu est le sous-système micro) et conclut que l'émergence positive n'est pas automatique — aucune question de mesure propre.

Mesures : [manifest.json](manifest.json) porte les compteurs du carnet (exercices, cellules, prose, densité) · kernel `pyphi` · exigences api=False gpu=False cloud=False wsl=False

### IIT-04-Le-Probleme-de-Frontiere-Python.ipynb

**D3 · R2** — prérequis 2, outillage 3, autonomie 3

Prérequis : le carnet est « la suite de IIT-3 — coarse-graining et échelle du Φ » et s'appuie sur Φ et l'information efficace qui y sont définis ; il suppose les probabilités et l'algèbre linéaire de licence (P2). Outillage : PyPhi 1.2.0 (Subsystem, phi, complexes, major_complex) dans l'environnement conda `pyphi` (O3). Autonomie : les quatre exercices demandent de construire son propre substrat à 4 nœuds, la table de ses frontières, un verdict explicite sur le désaccord et une prédiction confrontée à `major_complex` — un banc de mesure sur des données maîtrisées (A3). Niveau D3 = max(2, 3). Recherche R2 : la question « qui décide où sont les bords ? » est posée puis mesurée sur les 11 frontières non triviales du substrat (§2-§3) ; la table montre l'ex æquo AC/BD et l'EI non définie pour 8 frontières sur 11, et le §5 constate que Φ et l'EI ne privilégient pas le même bord — un désaccord que le verdict de la mesure établit.

Mesures : [manifest.json](manifest.json) porte les compteurs du carnet (exercices, cellules, prose, densité) · kernel `Python 3 (PyPhi/IIT)` · exigences api=False gpu=False cloud=False wsl=False

### IIT-05-Lentilles-et-Dissociations-CSharp.ipynb

**D3 · R1** — prérequis 1, outillage 1, autonomie 3

Prérequis : aucun hors .NET (C#) — jumeau du carnet Python, même cadre des six lentilles à cinq champs et même substrat réécrit devant le lecteur ; le README de la série n'exige que la familiarité avec les graphes et la logique booléenne (P1). Outillage : BCL seule — le substrat et ses mesures sont réécrits dans le carnet, sans paquet NuGet ni réseau (O1). Autonomie : les trois exercices construisent les mêmes bancs de dissociation (divergence GWT/GNW, seuil HOT, robustesse sous seeds) avec résultat de référence vérifié hors carnet (A3). Niveau D3 = max(1, 3). Recherche R1 : mêmes bancs guidés dont le « Résultat attendu (solution de référence, vérifiée hors notebook) » est donné — instrument réutilisable, verdict connu d'avance.

Mesures : [manifest.json](manifest.json) porte les compteurs du carnet (exercices, cellules, prose, densité) · kernel `.NET (C#)` · exigences api=False gpu=False cloud=False wsl=False

### IIT-05-Lentilles-et-Dissociations-Python.ipynb

**D3 · R1** — prérequis 1, outillage 1, autonomie 3

Prérequis : aucun hors Python et NumPy — le carnet construit ses six lentilles et son substrat devant le lecteur ; le README de la série indique qu'« une familiarité avec les graphes et la logique booléenne suffit » (P1). Outillage : NumPy seul, aucune bibliothèque du domaine (O1). Autonomie : les trois exercices demandent de construire un banc de dissociation (divergence GWT/GNW, seuil HOT, robustesse sur 20 seeds) sur le substrat, avec résultat de référence vérifié hors carnet (A3). Niveau D3 = max(1, 3). Recherche R1 : les six lentilles à cinq champs et les trois bancs guidés sont un instrument réutilisable, mais chaque exercice porte son « Résultat attendu (solution de référence, vérifiée hors notebook) » — le verdict est connu d'avance ; c'est de l'outillage.

Mesures : [manifest.json](manifest.json) porte les compteurs du carnet (exercices, cellules, prose, densité) · kernel `Python 3 (PyPhi/IIT)` · exigences api=False gpu=False cloud=False wsl=False

### IIT-05-Lentilles-et-Dissociations-Rust.ipynb

**D3 · R1** — prérequis 1, outillage 1, autonomie 3

Prérequis : aucun hors Rust de base — jumeau du carnet Python, mêmes six lentilles à cinq champs et même substrat réécrit devant le lecteur ; le README de la série n'exige que la familiarité avec les graphes et la logique booléenne (P1). Outillage : bibliothèque standard seule (noyau evcxr), aucune crate (O1). Autonomie : les trois exercices construisent les mêmes bancs de dissociation (divergence GWT/GNW, seuil HOT, robustesse sous seeds) avec résultat de référence vérifié hors carnet (A3). Niveau D3 = max(1, 3). Recherche R1 : mêmes bancs guidés dont le « Résultat attendu (solution de référence, vérifiée hors notebook) » est donné — instrument réutilisable, verdict connu d'avance.

Mesures : [manifest.json](manifest.json) porte les compteurs du carnet (exercices, cellules, prose, densité) · kernel `Rust` · exigences api=False gpu=False cloud=False wsl=False

### IIT-06-L-Objet-qui-a-Mordu-IIT-Python.ipynb

**D4 · R2** — prérequis 2, outillage 3, autonomie 4

Prérequis : l'en-tête déclare IIT-1 (TPM, Subsystem, Φ, CES), l'algèbre linéaire (rang d'une matrice, corps finis F_p) et les notions de théorie de l'information (entropie, bits) — notions de licence (P2). Outillage : PyPhi 1.2.0 dans l'environnement conda `pyphi` (O3). Autonomie : les quatre exercices posent des questions ouvertes sans résultat attendu (identité et permutation en n = 12, variante W à lignes tripletées, corde contre mur en 5 nœuds, grille bruitée p = 0,9) — construire un banc dont le verdict n'est pas connu d'avance (A4). Niveau D4 = max(2, 4). Recherche R2 : le carnet exécute la jambe Φ_DM de l'objection d'Aaronson (Vandermonde : Φ indéfini ; W : Φ = (n/2) log2 p, 50 % des bits) puis mesure la même famille en IIT 3.0 (§3 : grille 0,655, ligne < anneau < grille, grille XOR 3,25, rich6 = 0) — des résultats mesurés puis tranchés dans le carnet.

Mesures : [manifest.json](manifest.json) porte les compteurs du carnet (exercices, cellules, prose, densité) · kernel `Python 3 (PyPhi/IIT)` · exigences api=False gpu=False cloud=False wsl=False

### IIT-07-Integration-Par-Coupes-Lean.ipynb

**D2 · R1** — prérequis 2, outillage 4, autonomie 2

Prérequis : l'en-tête déclare « logique booléenne ; la lecture d'un #check suffit, aucune expérience Lean n'est exigée au-delà de Lean-3 » (renvoi à Lean-03 de la série SymbolicAI) — prérequis explicite d'une autre série (P2). Outillage : Lean 4 (toolchain `leanprover/lean4:v4.33.0`), lake `iit_lean`, noyau `lean4-wsl` exécuté en WSL, sans Mathlib (O4). Autonomie : les trois exercices écrivent de petites définitions (coupe `selPairs`, motif `motifA`, parité par xor) vérifiées par `#eval` sur témoins chiffrés (A2). Niveau D2 = max(2, 2). Recherche R1 : le carnet construit l'instrument formel réutilisable — `Cut`, `projT`/`projF`, `cutIndep`, `decomposable`/`integrated` — et démontre l'instance du théorème A (`echange_decomposable`) ; le verdict est un théorème ; le §6 montre que la même machinerie bute sur le broadcast.

Mesures : [manifest.json](manifest.json) porte les compteurs du carnet (exercices, cellules, prose, densité) · kernel `Lean 4 (WSL)` · exigences api=False gpu=False cloud=False wsl=False

### IIT-08-Parite-De-Bout-En-Bout-Lean.ipynb

**D2 · R1** — prérequis 2, outillage 4, autonomie 2

Prérequis : marche 2/3 de l'escalier Lean, suite directe de IIT-7 dont il importe `IIT.Integration` (prérequis explicite de série, P2). Outillage : lake `iit_lean`, toolchain `leanprover/lean4:v4.33.0`, noyau `lean4-wsl` en WSL (O4). Autonomie : les trois exercices écrivent `nbTrue`, `suivant` et `oneHotK`, contrôlés par `#eval` contre l'attendu en commentaire (A2). Niveau D2 = max(2, 2). Recherche R1 : le carnet expose les déclarations 11 à 16 (`parity`, `broadcast`, quatre lemmes) et la table des huit états de taille 3 ; l'outil parité et ses lemmes sont réutilisés par IIT-08b et IIT-09 — verdicts prouvés d'avance.

Mesures : [manifest.json](manifest.json) porte les compteurs du carnet (exercices, cellules, prose, densité) · kernel `Lean 4 (WSL)` · exigences api=False gpu=False cloud=False wsl=False

### IIT-08b-Parite-et-Broadcast-Lean.ipynb

**D2 · R1** — prérequis 2, outillage 4, autonomie 2

Prérequis : marche 2/3, lettre b, après IIT-8 (en-tête « Précédent : IIT-8 ») — prérequis explicite de série (P2). Outillage : lake `iit_lean` (§4-§5), toolchain `leanprover/lean4:v4.33.0`, noyau `lean4-wsl` (O4). Autonomie : les trois exercices sont des prédictions à écrire en commentaire puis à vérifier avec l'oracle d'énumération (§3) — adaptation et vérification sur témoin (A2). Niveau D2 = max(2, 2). Recherche R1 : le carnet expose les théorèmes B (`broadcast_integrated`) et C (`broadcast_two_cycle`) et l'oracle des orbites ; le couple est établi en théorèmes, le verdict est prouvé d'avance ; le §6 « La critique d'Aaronson : B et C ensemble » nomme ce que le couple ne dit pas.

Mesures : [manifest.json](manifest.json) porte les compteurs du carnet (exercices, cellules, prose, densité) · kernel `Lean 4 (WSL)` · exigences api=False gpu=False cloud=False wsl=False

### IIT-09-Capstone-Integre-et-Trivial-Lean.ipynb

**D3 · R1** — prérequis 2, outillage 4, autonomie 3

Prérequis : marche 3/3 (capstone) de l'escalier `iit_lean` — consomme IIT-07 et IIT-08 et cite IIT-06-L hors lake (prérequis explicite de série, P2). Outillage : lake `iit_lean`, toolchain `leanprover/lean4:v4.33.0`, noyau `lean4-wsl` (O4). Autonomie : les exercices 1 et 2 sont des prédictions de tuples vérifiées par `#eval` ; l'exercice 3 demande de proposer la forme d'un système de `State 3` intégré au sens du proxy mais à orbite non stabilisée en deux pas et de dire ce que le théorème C a de spécifique au broadcast — construction d'un témoin sur un objet maîtrisé (A3). Niveau D3 = max(2, 3). Recherche R1 : le carnet construit le défaut cardinal `|imA|·|imB| − |im f|` mesuré par énumération et relit les théorèmes B et C ensemble ; le §6 donne le grade honnête du proxy ; verdicts prouvés d'avance.

Mesures : [manifest.json](manifest.json) porte les compteurs du carnet (exercices, cellules, prose, densité) · kernel `Lean 4 (WSL)` · exigences api=False gpu=False cloud=False wsl=False

### IIT-10-ModeleBoucle-PhiSubstratVsDeroule-Python.ipynb

**D3 · R1** — prérequis 2, outillage 3, autonomie 3

Prérequis : l'en-tête déclare « Prérequis : IIT-02 (PyPhi, sia, ces) » et le carnet exige l'environnement conda `pyphi` (PyPhi 1.2.0, Python 3.9) (P2). Outillage : PyPhi 1.2.0 dans l'environnement conda `pyphi` (O3). Autonomie : l'exercice 2 demande d'écrire une fonction de détection de cycle orienté sur la matrice de connectivité, l'exercice 3 de construire le témoin négatif A→B→C — implémentation et adaptation sur données maîtrisées (A3). Niveau D3 = max(2, 3). Recherche R1 : le contraste est annoncé avant la mesure (« le substrat récurrent → Φ > 0 ; le calcul déplié → Φ = 0 ») et vérifié sur le même bloc, le même organe (PyPhi) ; le Φ = 0 du DAG est une propriété structurelle connue d'avance. Le carnet produit un banc de contraste réutilisable, pas une exploration à verdict inconnu.

Mesures : [manifest.json](manifest.json) porte les compteurs du carnet (exercices, cellules, prose, densité) · kernel `Python 3` · exigences api=False gpu=False cloud=False wsl=False

## Ce qui reste à faire sur cette série

| Geste | Nature |
|---|---|
| Enrichir `IIT-09` et `IIT-10` sous le plancher de densité (1078 et 1033, #13410) | grain d'enrichissement séparé, sans requalification |
| Réaligner `pilot-nlp.md` (23 carnets lus) sur le manifeste (25 entrées : jumeaux Rust NLP-07 et NLP-09) | contrôle de fraîcheur de l'autre pilote |
| Étendre la qualification aux autres séries | grain à faire ; le manifeste accepte une série par entrée |

## Voir aussi

- [echelle-difficulte.md](echelle-difficulte.md) — l'échelle et ses critères.
- [dimension-recherche.md](dimension-recherche.md) — l'axe recherche.
- [pilot-nlp.md](pilot-nlp.md) — le premier pilote.
- [manifest.json](manifest.json) — la donnée, une justification par carnet.
- [README.md](README.md) — l'organisation du répertoire et l'organe.
