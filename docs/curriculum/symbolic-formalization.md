> REFERENCE — vivante — dernière révision 2026-12-31

<!--
  FICHIER MANUEL — parcours narratif écrit à la main, PAS un artefact du
  catalogue. scripts/notebook_tools/generate_parcours.py n'écrit que les
  5 pages catalogue (genai.md, ia-classique.md, ia-symbolique.md,
  trading.md, recherche.md) ; ce fichier suit la convention des pages
  manuelles (comme 2026-09-02-curriculum-inventory.md, hors de la liste du générateur et du cron
  catalog-cron.yml — le nom n'est AUCUN des cinq ids) et n'est jamais
  régénéré. Cf EPIC #13844 Phase 2 (pilote 2) et #15806.
-->

# IA Symbolique et Formalisation (~20 h)

Deuxième des trois parcours narratifs pilotes de l'EPIC #13844 (Phase 2). Sa
matière première est l'inventaire des embryons livré en Phase 0
([2026-09-02-curriculum-inventory.md](../transients/2026-09-02-curriculum-inventory.md), entrées #8-14 et #35) ; sa forme généralise
les « Parcours alternatifs » de GameTheory
([README](../../MyIA.AI.Notebooks/GameTheory/README.md) : durée annoncée,
liste numérotée, clause de prérequis explicite) et sa rampe Lean reprend le
modèle le plus progressif du dépôt
([rampe Lean ci-dessous](#lean-pour-le-choix-social--trois-parcours),
trois niveaux nommés). La page catalogue
([ia-symbolique.md](ia-symbolique.md)) reste en place comme filet
alphabétique : elle dit *ce qui existe* (27 + 49 + 25 + … notebooks) ; ce
parcours dit *dans quel ordre le faire*.

**Le fil — « du symbole à la preuve ».** Un même objet (un argument, une
contrainte, un plan) est traversé **deux fois** : d'abord *résolu* par un
moteur (Tweety, Z3, Fast-Downward), puis *certifié* par une preuve formelle.
Les trois companions Lean du bloc final reprennent chacun un livrable d'un
bloc antérieur — l'argumentation de Dung de l'étape 5, la relaxation heuristique
de l'étape 22, la synthèse stable de l'étape 13 — et le prouvent : c'est
l'arc pédagogique du parcours, pas une collection de séries indépendantes.

**Public visé** — l'étudiant·e ou l'ingénieur·e qui connaît Python et un peu de
logique classique, et veut passer du symbolique « qui marche » à la
formalisation dont la correction est vérifiée par une machine.

## Lean pour le choix social — trois parcours

Cette rampe synthétise et réorganise les parcours autrefois documentés dans
`LEAN_PREREQUISITES.md` (coquille retirée le 2026-12-14, #24183 résidu T3) ;
elle n'en reproduit pas intégralement le texte.
Elle complète les 29 étapes de la colonne vertébrale ; seul le NNG (3–4 h) est un prérequis
recommandé au bloc Lean, tandis que le parcours débutant complet reste une extension possible.

### Parcours 1 — Débutant : découverte de Lean 4 (18–22 h, lecture seule)

**Public et objectif.** Aucune expérience Lean ou de vérification formelle ; logique
classique de première année. Objectif : lire les définitions de `Basic.lean` et comprendre
la structure d'un énoncé Lean. La reproduction des preuves de `Basic.lean` n'est pas
réaliste à ce niveau : elles utilisent des tactiques Mathlib avancées.

Ressources indicatives : *Theorem Proving in Lean 4* (8–10 h), *Natural Number Game*
(3–4 h, tactiques `rw`, `apply`, `exact`, `intro`) et *Mathematics in Lean* (6–8 h).
À l'issue, savoir lire `def`, `theorem`, `lemma`, `example`, signatures fonctionnelles,
typeclasses (`Fintype`, `DecidableEq`) et tactiques de base (`intro`, `exact`, `apply`,
`rw`, `simp`, `obtain`). Module d'entrée : `Basic.lean` — `P`, `I`, `PrefOrder`,
`Profile`, `SWF` en lecture partielle.

### Parcours 2 — Intermédiaire : Mathlib pour le choix social (30–38 h)

**Public et objectif.** Parcours 1 achevé (ou expérience équivalente), avec maîtrise
des mathématiques discrètes, relations d'ordre et ensembles finis. Lire les définitions et
la majorité des preuves de `Basic.lean` et `Voting.lean`, ainsi que les
énoncés d'Arrow et de Sen. Pour reproduire les preuves existantes, prévoir 45–55 h
supplémentaires, principalement pour Arrow.

| Module | Notions Mathlib et concepts à maîtriser |
|---|---|
| `Basic.lean` | `Finset`, cardinalité, `Reflexive`, `Transitive`, `Total`, `Relation.TransGen`, `DecidableEq`, `CoeFun`, `Classical.dec` ; `P` (préférence stricte), `I` (indifférence), `PrefOrder`, `Profile` |
| `Voting.lean` | `Fintype`, `Finset.filter/image/sort`, `List.mergeSort`, `LinearOrder`, `List.IsChain`, `Odd`, `Inhabited` ; marge pairwise, `SCC`, critères de Condorcet/Pareto/monotonicité, single-peaked et Split Cycle |
| `Arrow.lean` | concepts de `Basic`, `Nat.strongRecOn`, `Nonempty`, `Classical.dec`, `ite` ; preuve de Geanakoplos en quatre étapes : lemme extremal, existence du pivot, extension, dictature complète |
| `Sen.lean` | concepts de `Basic` et `Arrow`, `ite`/`dite`, comparaisons de cardinalités ; décisivité bidirectionnelle, libéralisme minimal, preuve par cas |

### Parcours 3 — Avancé : reproduction et extension (50–70 h)

**Public et objectif.** Parcours 2 terminé ou équivalent, avec expérience de preuve
formelle (Lean, Coq, Agda ou Isabelle). Reproduire les preuves d'Arrow et de Sen depuis
les énoncés, puis étendre le framework.

Compétences ciblées : tactiques avancées (`split_ifs`, `ext`, `constructor`, `rcases`,
4–6 h) ; manipulation de `Finset` (3–4 h) ; induction bien fondée et `Nat.strongRecOn`
(2–3 h) ; construction de profils manipulés et lecture détaillée d'Arrow (4–6 h) ;
distinction entre typeclasses et structures explicites (1–2 h). Extensions possibles :
nouvelles règles de vote (Borda, Copeland, Schulze), axiomes d'anonymat/neutralité,
propriétés de résolutivité et portage de résultats depuis SocialChoiceLean. Le théorème
strict de l'électeur médian est déjà prouvé : il ne reste pas de `sorry` à compléter dans
`Voting.lean`.

Ordre conseillé : `Basic.lean` → `Voting.lean` → `Arrow.lean` → `Sen.lean`. `Voting` est
une entrée plus intuitive et ses preuves sont plus courtes ; Arrow est la partie la plus
exigeante. La carte de dépendances : `Basic` est indépendant ; `Voting` dépend de `Basic` ;
`Arrow` dépend de `Basic` ; `Sen` réutilise `Basic` et les notions d'Arrow. Pour explorer
un énoncé, ouvrir d'abord les définitions, puis l'énoncé du théorème ; pour une preuve,
lire les lemmes auxiliaires avant le théorème principal.

Glossaire : `PrefOrder` est une préférence réflexive, totale et transitive ; `Profile`
associe un ordre à chaque individu ; `SWF` transforme un profil en préférence sociale ;
`SCC` associe profil et ensemble à un ensemble choisi ; `P` est la préférence stricte,
`I` l'indifférence ; `weak_pareto` exprime l'unanimité ; `ind_of_irr_alts` est IIA ;
`margin` est la marge pairwise ; `condorcet_winner` bat chaque alternative ; `single_peaked`
exprime une préférence unimodale ; `split_cycle_defeats` désigne une défaite conservée
après élimination des cycles plus forts ; `clone_set` un ensemble de candidats toujours
adjacents dans les classements.

### Étude de module : prérequis précis

- **`Basic.lean`** : `Finset`, relations réflexives/totales/transitives, fermeture
  transitive, décision d'égalité, coercition de fonction et décision classique. `P` et
  `I` sont des conjonctions logiques ; `PrefOrder` est un enregistrement explicite, non
  une typeclass ; `Profile` est une fonction individus → préférences.
- **`Voting.lean`** : comptage fini, filtrage et tri de `Finset`, ordre linéaire et chaînes
  de liste. `margin` est une différence entière de comptes pairwise ; `SCC` est une
  correspondance de choix social ; `single_peaked` porte sur un ensemble linéairement
  ordonné ; `split_cycle_defeats` implémente la règle de Holliday–Pacuit (2023).
- **`Arrow.lean`** : réutilise le socle `Basic`, l'induction forte sur `Nat` et les profils
  manipulés (`maketop_rel`, `makebot_rel`, `makeabove_rel`). Geanakoplos (2005) organise
  la preuve en lemme extremal, pivot, extension, puis dictature complète.
- **`Sen.lean`** : réutilise le socle Arrow/Basic ; `is_decisive_over` impose la
  décisivité dans les deux sens ; `minimal_liberal` exige au moins deux individus
  décisifs, chacun sur une paire ; la contradiction se construit par cas selon que les
  paires se chevauchent ou sont disjointes.

La progression, les durées et les détails de prérequis proviennent de l'ancien guide
`LEAN_PREREQUISITES.md` (retiré le 2026-12-14, #24183 résidu T3 — son
contenu est préservé ici) ; cette synthèse n'en reproduit pas intégralement le contenu
pédagogique et cette section est désormais le point d'entrée maintenu.

## Prérequis vérifiables (~10 minutes)

| À vérifier | Comment | Succès attendu |
|---|---|---|
| Python 3.10+ | `python --version` | `Python 3.10` ou plus |
| Jupyter | `jupyter --version` (ou l'extension Jupyter de VS Code) | une version s'affiche, sans erreur |
| ~2 Go libres | — | JARs Tweety (42), fast-downward, toolchain Lean (bloc 4) |
| elan **(bloc 4 seulement ; sous Windows : dans WSL2)** | `elan show` (sous Windows : `wsl --status`, puis `elan show` dans WSL) | une toolchain `stable` s'affiche |
| Clé OpenAI **(aucune)** | — | ce parcours n'appelle AUCUNE API payante |

Les blocs 1-3 tournent sur Python seul (Tweety-01 télécharge et configure lui-même
le JDK Zulu et les JARs ; Z3 et fast-downward s'installent par pip). Le bloc 4
exige elan (sous Windows : dans WSL2) — vérifiable en 2 minutes, et TOUJOURS installable
(voir [kernels-runtime](../../docs/reference/kernels-runtime.md)).
Exception : la cellule de build de Tweety-05d appelle `wsl`. Sous Linux et macOS,
lancer `lake build Argumentation.Synthesis` dans `argumentation_lean`.

Clause de prérequis — ce qui est supposé, et ce qui ne l'est pas :

> Ce parcours suppose une pratique élémentaire de Python (boucles, fonctions,
> dictionnaires) et la logique classique de première année (connecteurs,
> quantificateurs) — et **rien d'autre** : ni Lean, ni Java préinstallé, ni
> Docker, ni théorie des modèles. Chaque formalisme est introduit en route.
> Les jumeaux C# (`*-Csharp.ipynb`) des séries Tweety/Planners/SMT sont des
> **variantes**, pas des étapes : le parcours se fait intégralement côté
> Python. Seule la rampe NNG (bloc 4) se joue dans un navigateur.

## Durée estimée — et pourquoi elle est défendable

Chaque étape porte la `duree_estimee` du catalogue
(`COURSE_CATALOG.generated.json`). Somme sur les 29 étapes :

| Bloc | Étapes | Durée catalogue |
|---|---|---|
| 1 — Argumentation (Tweety) | 1-10 | 6 h 00 |
| 2 — Décision SMT (Z3) | 11-18 | 3 h 45 |
| 3 — Planification (Planners) | 19-25 | 4 h 45 |
| 4 — Le verrou de rigueur (Lean) | 26-29 | 1 h 45 |
| **Total colonne vertébrale** | | **16 h 15** |

Deux comptes plutôt qu'un chiffre flottant : (a) la colonne vertébrale totalise
**16 h 15** au catalogue ; (b) le bloc 4 suppose la rampe d'entrée du
« Parcours 1 — Débutant » de la rampe ci-dessus, dont le
[descriptif](#lean-pour-le-choix-social--trois-parcours)
chiffre le minimum jouable — le *Natural Number Game* — à **3-4 h** (le parcours
débutant complet, lecture seule, est chiffré 18-22 h et reste une extension,
pas un prérequis). Colonne vertébrale + rampe NNG : **19 h 15 – 20 h 15**,
d'où la fenêtre **~20 h** du titre. Le rythme « ~6 mois » de l'inventaire
(2026-09-02-curriculum-inventory.md:133) est un **espacement**, pas une durée : ~2 étapes par
semaine en travaillant sérieusement les exercices.

## Sortie concrète

À la fin du parcours, vous avez **exécuté** :

- quatre familles logiques en Tweety (propositionnelle/FOL, descriptions,
  révision AGM) et les sémantiques de Dung jusqu'à ASPIC+ (bloc 1) ;
- des problèmes SAT/SMT par Z3 — Sudoku, tactiques, quantificateurs, cœurs
  insatisfaisables — et un capstone d'optimisation (Meal Planner) (bloc 2) ;
- un plan PDDL exécuté par Fast-Downward, des heuristiques h-add, et le même
  problème en CP-SAT/OR-Tools (bloc 3) ;
- **trois preuves Lean 4 rejouées** : l'argumentation abstraite certifiée
  (Tweety-5b), la relaxation h-add formalisée (Planners-5b), la synthèse
  d'extensions stables Z3 → Lean (Tweety-5d) — la boucle « résolu puis prouvé »
  refermée sur vos propres livrables des blocs 1-3 (bloc 4).

## Colonne vertébrale — 29 étapes

Chaque ligne : **apporte** (ce que l'étape ajoute) → **suppose** (ce qui doit
être acquis avant). Les durées sont celles du catalogue.

### Bloc 1 — Argumentation (Tweety, étapes 1-10, 6 h)

Reprend le découpage en phases du
[README Tweety](../../MyIA.AI.Notebooks/SymbolicAI/Tweety/README.md) (le cœur
est la Phase 3, argumentation).

| # | Notebook | Durée | Apporte → Suppose |
|---|---|---|---|
| 1 | [Tweety-01-Setup-Python](../../MyIA.AI.Notebooks/SymbolicAI/Tweety/Tweety-01-Setup-Python.ipynb) | 45 min | JDK + 42 JARs + solveurs externes auto-installés → rien |
| 2 | [Tweety-02-Basic-Logics-Python](../../MyIA.AI.Notebooks/SymbolicAI/Tweety/Tweety-02-Basic-Logics-Python.ipynb) | 45 min | PL, SAT (pySAT), FOL → étape 1 |
| 3 | [Tweety-03-Advanced-Logics-Python](../../MyIA.AI.Notebooks/SymbolicAI/Tweety/Tweety-03-Advanced-Logics-Python.ipynb) | 45 min | logiques de description, modale, QBF → étape 2 |
| 4 | [Tweety-04-Belief-Revision-Python](../../MyIA.AI.Notebooks/SymbolicAI/Tweety/Tweety-04-Belief-Revision-Python.ipynb) | 30 min | MUS, mesure d'incohérence, révision AGM, MaxSAT → étape 2 |
| 5 | [Tweety-05-Abstract-Argumentation-Python](../../MyIA.AI.Notebooks/SymbolicAI/Tweety/Tweety-05-Abstract-Argumentation-Python.ipynb) | 45 min | **cœur** : sémantiques de Dung (grounded, preferred, stable) → étapes 2-4 |
| 6 | [Tweety-06-Structured-Argumentation-Python](../../MyIA.AI.Notebooks/SymbolicAI/Tweety/Tweety-06-Structured-Argumentation-Python.ipynb) | 30 min | ASPIC+, DeLP, ABA, ASP (Clingo) → étape 5 |
| 7 | [Tweety-07-Extended-Frameworks-Python](../../MyIA.AI.Notebooks/SymbolicAI/Tweety/Tweety-07-Extended-Frameworks-Python.ipynb) | 30 min | ADF, bipolaire, WAF, attaques récursives → étape 5 |
| 8 | [Tweety-07b-Ranking-Probabilistic-Python](../../MyIA.AI.Notebooks/SymbolicAI/Tweety/Tweety-07b-Ranking-Probabilistic-Python.ipynb) | 30 min | classement et probabilités sur arguments → étape 5 |
| 9 | [Tweety-08-Agent-Dialogues-Python](../../MyIA.AI.Notebooks/SymbolicAI/Tweety/Tweety-08-Agent-Dialogues-Python.ipynb) | 30 min | protocoles de dialogue, jeux grounded → étape 6 |
| 10 | [Tweety-09-Preferences-Python](../../MyIA.AI.Notebooks/SymbolicAI/Tweety/Tweety-09-Preferences-Python.ipynb) | 30 min | préférences, vote (Borda, Condorcet) → étape 6 |

### Bloc 2 — Décision automatique : SMT (Z3, étapes 11-18, 3 h 45)

La passerelle industrielle du bloc 1 : les mêmes questions de satisfaisabilité,
dans un solveur SOTA (Microsoft Research). Sélection dans la série
[Z3](../../MyIA.AI.Notebooks/SymbolicAI/SolveursSMT/) — les étapes non listées
(Einstein, cryptarithmes, bit-vectors…) sont des entraînements libres.

| # | Notebook | Durée | Apporte → Suppose |
|---|---|---|---|
| 11 | [Z3-Python-01-Introduction](../../MyIA.AI.Notebooks/SymbolicAI/SolveursSMT/Z3/Z3-01-Introduction-Python.ipynb) | 30 min | z3-py, premier solve/check → logique PL (étape 2) |
| 12 | [Z3-Python-02-Sudoku](../../MyIA.AI.Notebooks/SymbolicAI/SolveursSMT/Z3/Z3-02-Sudoku-Python.ipynb) | 15 min | modélisation contraintes d'un puzzle → étape 11 |
| 13 | [Z3-Python-03-Tactics](../../MyIA.AI.Notebooks/SymbolicAI/SolveursSMT/Z3/Z3-03-Tactics-Python.ipynb) | 30 min | tactiques, simplify, contrôler le solveur → étape 11 |
| 14 | [Z3-Python-04-Strings-Regex](../../MyIA.AI.Notebooks/SymbolicAI/SolveursSMT/Z3/Z3-04-Strings-Regex-Python.ipynb) | 30 min | théorie des chaînes et regex symboliques → étape 11 |
| 15 | [Z3-Python-05-Quantifiers-Proofs](../../MyIA.AI.Notebooks/SymbolicAI/SolveursSMT/Z3/Z3-05-Quantifiers-Proofs-Python.ipynb) | 30 min | quantificateurs, **preuves** — vers le bloc 4 → étape 2 (FOL) |
| 16 | [Z3-Python-06-Advanced-Optimization](../../MyIA.AI.Notebooks/SymbolicAI/SolveursSMT/Z3/Z3-06-Advanced-Optimization-Python.ipynb) | 30 min | Optimize, soft constraints → étape 13 |
| 17 | [Z3-13-UnsatCores-Python](../../MyIA.AI.Notebooks/SymbolicAI/SolveursSMT/Z3/Z3-13-UnsatCores-Python.ipynb) + [13b — le MUS](../../MyIA.AI.Notebooks/SymbolicAI/SolveursSMT/Z3/Z3-13b-UnsatCores-MUS-Python.ipynb) | 30 min | cœurs insatisfaisables, MUS par deletion-based (13b) — écho des MUS de l'étape 4 → étape 4 |
| 18 | [Z3-Python-16-Meal-Planner](../../MyIA.AI.Notebooks/SymbolicAI/SolveursSMT/Z3/Z3-16-Meal-Planner-Python.ipynb) | 30 min | **capstone** : optimisation sous contraintes réelles → étapes 12+16 |

### Bloc 3 — Planification (étapes 19-25, 4 h 45)

Du *dire* au *faire* : la planification automatique classique
([Planners](../../MyIA.AI.Notebooks/SymbolicAI/Planners/)), du PDDL à
OR-Tools. L'étape 22 (heuristiques) est celle que le bloc 4 certifiera.

| # | Notebook | Durée | Apporte → Suppose |
|---|---|---|---|
| 19 | [Planners-00-Setup-Python](../../MyIA.AI.Notebooks/SymbolicAI/Planners/00-Environment/Planners-00-Setup-Python.ipynb) | 30 min | environnements + fast-downward local → rien |
| 20 | [Planners-02-PDDL-Basics-Python](../../MyIA.AI.Notebooks/SymbolicAI/Planners/01-Foundation/Planners-02-PDDL-Basics-Python.ipynb) | 30 min | domaine/problème PDDL → étape 19 |
| 21 | [Planners-03-State-Space-Python](../../MyIA.AI.Notebooks/SymbolicAI/Planners/01-Foundation/Planners-03-State-Space-Python.ipynb) | 45 min | espaces d'états, recherche → étape 20 |
| 22 | [Planners-04-Fast-Downward-Python](../../MyIA.AI.Notebooks/SymbolicAI/Planners/02-Classical/Planners-04-Fast-Downward-Python.ipynb) | 45 min | le solveur SOTA de planification → étape 21 |
| 23 | [Planners-05-Heuristics-Python](../../MyIA.AI.Notebooks/SymbolicAI/Planners/02-Classical/Planners-05-Heuristics-Python.ipynb) | 45 min | h-add, h-max, relaxation — **objet du companion 28** → étape 22 |
| 24 | [Planners-06-Domains-Python](../../MyIA.AI.Notebooks/SymbolicAI/Planners/02-Classical/Planners-06-Domains-Python.ipynb) | 45 min | domaines classiques (blocksworld, logistics) → étape 23 |
| 25 | [Planners-07-OR-Tools-Python](../../MyIA.AI.Notebooks/SymbolicAI/Planners/03-Advanced/Planners-07-OR-Tools-Python.ipynb) | 45 min | CP-SAT, le pendant Google → étape 23 |

### Bloc 4 — Le verrou de rigueur : Lean (étapes 26-29, 1 h 45 + rampe)

Le bloc le plus court en heures est le plus dense : trois companions Lean
rejouent en preuve formelle ce que les blocs 1-3 ont *calculé*. La rampe
d'entrée recommandée est le *Natural Number Game* (3-4 h,
[parcours Lean progressifs](#lean-pour-le-choix-social--trois-parcours)
« Parcours 1 — Débutant ») : tactiques `rw`, `apply`, `exact`, `intro`.

| # | Notebook | Durée | Apporte → Suppose |
|---|---|---|---|
| 26 | [Lean-01-Setup-Lean-Python](../../MyIA.AI.Notebooks/SymbolicAI/Lean/Lean-01-Setup-Lean-Python.ipynb) | 30 min | elan, Mathlib (WSL sous Windows) — l'environnement du bloc → elan vérifié (sous Windows : dans WSL2) |
| 27 | [Tweety-05b-Argumentation-Lean](../../MyIA.AI.Notebooks/SymbolicAI/Tweety/Tweety-05b-Argumentation-Lean.ipynb) | 30 min | **Dung prouvé** : le companion 0-sorry de l'étape 5 → rampe NNG + étape 5 |
| 28 | [Planners-05b-Lean-Relaxation-Lean](../../MyIA.AI.Notebooks/SymbolicAI/Planners/02-Classical/Planners-05b-Lean-Relaxation-Lean.ipynb) | 15 min | **h-add formalisé** dans `planning_lean` — companion de l'étape 23 → étape 27 |
| 29 | [Tweety-5d-Stable-Synthesis](../../MyIA.AI.Notebooks/SymbolicAI/Tweety/Tweety-05d-Stable-Synthesis-Lean-Python.ipynb) | 30 min | **Z3 → Lean** : synthèse certifiée d'extensions stables — la boucle bloc 2 ⇄ bloc 4 → étapes 15+27 |

## Portes de sortie (hors colonne vertébrale, citées)

Le parcours déborde volontairement la colonne vertébrale : chaque famille
voisine a son embryon recensé dans [2026-09-02-curriculum-inventory.md](../transients/2026-09-02-curriculum-inventory.md) et se prend
comme suite naturelle, sans être comptée dans les ~20 h.

- **Web sémantique** (~5 h profil Python) — le
  [README SemanticWeb](../../MyIA.AI.Notebooks/SymbolicAI/SemanticWeb/README.md)
  propose trois profils (Python-only / data engineer / ontologue), modèle
  « qui-suis-je » du dépôt (inventaire #13). Suite logique du bloc 1 (les
  logiques de description de l'étape 3 deviennent OWL).
- **Smart contracts** (8 h Solidity intensif → 22 h complet) — la table
  « Quel parcours choisir » du
  [README SmartContracts](../../MyIA.AI.Notebooks/SymbolicAI/SmartContracts/README.md)
  est le modèle canonique multi-profils (inventaire #14). Suite logique du
  bloc 2 (Foundry, vérification formelle) et du bloc 4 (le companion
  `sensitivity_lean`). Prendre le parcours **parent**, pas les six
  sous-parcours 0X-* qui le répètent (avertissement #111 de l'inventaire).
- **Apprentissage symbolique** (~9 h 30) — le
  [README SymbolicLearning](../../MyIA.AI.Notebooks/ML/ApprentissageSymbolique/README.md)
  (inventaire #11) : induction, EBL, FOIL, L*, jusqu'au capstone LLM + graphe
  de connaissances. Le pont vers le neuronal.
- **Pont LLM / argumentation** (~4 h) — la série Argument Analysis
  (inventaire #9-10) : détection de sophismes par LLM, formalisation,
  validation Tweety. Suppose le bloc 1 **et** une clé API OpenAI.
- **Choix social** — [SocialChoice](../../MyIA.AI.Notebooks/GameTheory/SocialChoice/README.md)
  (inventaire #35, cinq angles du même résultat dont preuve Lean et SAT-Z3) :
  la suite « recherche » de l'étape 10, dans GameTheory. Sa rampe d'entrée
  Lean est la rampe « Parcours 1 — Débutant » ci-dessus, complétée par les parcours intermédiaire et avancé.
- **Pour aller plus loin en Lean** — les parcours 2 (Intermédiaire) et 3
  (Avancé) ci-dessus, puis la
  [série Lean](../../MyIA.AI.Notebooks/SymbolicAI/Lean/README.md) (49
  notebooks, inventaire #7) : Mathlib, intégration LLM, théorèmes 2026.

## Comment ce parcours a été construit

Sources citées, rien réécrit ex nihilo (critère d'acceptation #13844) : le
découpage du bloc 1 vient du README Tweety (phases 1-5) ; l'ordre d'entrée
« Tweety → SMT → Planners → Lean » est la lecture recommandée du
[README SymbolicAI](../../MyIA.AI.Notebooks/SymbolicAI/README.md) ; la rampe
et les companions du bloc 4 viennent du guide Lean pour le choix social intégré
ci-dessus et des fiches des séries concernées ; les durées sont les `duree_estimee` du catalogue, la
fenêtre ~20 h est le compte double colonne vertébrale (16 h 15) + rampe NNG
(3-4 h). Les mêmes embryons sont recensés dans [2026-09-02-curriculum-inventory.md](../transients/2026-09-02-curriculum-inventory.md)
entrées #8-14, #35.
