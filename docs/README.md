# Index de la documentation

Ce répertoire centralise la documentation projet déportée du CLAUDE.md. Chaque fichier documente un aspect précis du projet CoursIA (infrastructure, procédures, règles, état des séries).

**Où chercher** : le **pérenne** vit dans les foyers thématiques (`reference/`, `cadrage/`, `lean/`, `genai/`, …) ; le **transient** — rapports, audits et instantanés datés — vit dans [`transients/`](transients/README.md), daté et figé ; `archive/` est un stock à résorber, jamais une destination. **Critère transient / pérenne** (#19283) : est *transient* un document dont la valeur meurt avec son contexte (suivi de chantier terminé, état daté, compte rendu) ; est *pérenne* un document qu'un lecteur d'ici un an ouvre encore pour comprendre le dépôt — y compris l'**état vivant d'une série**, tenu à jour au fil des livraisons. Un document qui doit évoluer est pérenne : il change de foyer, jamais de contrat.

## Racine (docs/)

**Règle de la racine** : la racine ne porte que des **fichiers d'entrée** — ceux qu'un lecteur qui découvre le dépôt ouvre *avant* de savoir où chercher. Quatre rôles y sont admis, un seul par rôle : l'**index** de la documentation, le **portail** Quarto, le **parcours** de maturité, le **tutoriel** du contributeur débutant. Tout autre document rejoint son foyer thématique — `transients/` s'il est transient ; le critère de classement est [Pérenne vs transient](#pérenne-vs-transient--où-chercher-quoi), et `archive/` reste ce que disent les lignes qui le décrivent plus bas : un stock à résorber, jamais une destination — ses sorties obéissent au contrat de [transients/README.md §Sortie d'archive](transients/README.md#sortie-darchive-docsarchive). Un fichier racine qui ne tient aucun de ces quatre rôles est un défaut à traiter, pas une exception. L'historique de ce qui est sorti de la racine est tenu plus bas, [Sorties de la racine](#sorties-de-la-racine).

| Fichier | Rôle d'entrée | Ce qu'il apporte |
|---------|---------------|------------------|
| [README.md](README.md) (ce fichier) | index | Index vivant — tous les `*.md` live sous `docs/` (hors `archive/`, figée à dessein) sont **atteignables** depuis cet index, directement ou via un index de sous-répertoire. L'atteignabilité est la bonne métrique : un doc cité par `lean/README.md` ou `ict/README.md` est dans l'index, pas absent. L'invariant n'est plus un compte écrit ici — ce chiffre avait dérivé de plus de soixante fichiers — mais la sortie de `python scripts/ci/check_docs_index.py`, qui rend `exit 1` dès qu'un doc vivant devient inatteignable |
| [index.qmd](index.qmd) | portail Quarto | Portail miroir du `index.md` racine — 3 liens cassés détectés (lean/README.md → lean/coordinator-workflow.md ; ../parcours.qmd → ../../parcours.qmd ; ../COURSE_CATALOG.generated.md → ../../COURSE_CATALOG.generated.md) — corrigés c.805 |
| [PARCOURS.md](PARCOURS.md) | parcours | Schéma maturité 3 axes (éditorial / reproductibilité / revue scientifique) — décompose le `maturity` monolithique du catalogue (5 valeurs mélangées) en 3 préoccupations orthogonales auditables indépendamment. ACCEPTÉ 2026-07-23, pilote c.763 critères 1-3. Linked #8051. Triage #7422 (c.911, po-2023) |
| [TUTORIEL-GITHUB-TP.md](TUTORIEL-GITHUB-TP.md) | tutoriel d'entrée | Tutoriel pas à pas « clic par clic » pour soumettre une correction d'exercice par PR sans connaître GitHub (compte, fork, branche, notebook via Jupyter/Colab, dépôt par Upload files, PR, review) — version débutante du mode 2 de [CONTRIBUTING.md](../CONTRIBUTING.md) ; parcours de base 100 % navigateur, avec variante locale VS Code (extensions Jupyter / Polyglot Notebooks). Ajouté 2026-10-14 |
| [cadrage/relecture-specialistes.md](cadrage/relecture-specialistes.md) | page d'accueil | Relire un lot en spécialiste extérieur : ce que nous demandons, ce que nous devons au relecteur, et trois premiers lots avec leurs affirmations fragiles (#35728) |

### Sorties de la racine

La racine portait encore six fichiers hétérogènes en plus de cet index à la mesure d'ouverture de #19283 (2026-10-05) ; le triage initial #7422 (c.805, po-2024 — audité par lecture disque + cross-check liens) en avait décrit l'état antérieur. Ce qui en est sorti, et où :

| Ancien fichier racine | Destination | Geste |
|---|---|---|
| `claim-implicit-check.md` | [reference/claim-implicit-check.md](reference/claim-implicit-check.md) | relocalisé, références mises à jour — tranche 1 de #19283 ([#19318](https://github.com/jsboige/CoursIA/pull/19318)) |
| `qc-research-issue-template.md` | — (supprimé) | doublon de [qc/qc-research-issue-template.md](qc/qc-research-issue-template.md). La copie racine n'était référencée par aucun script ni lien entrant — supprimée pour réduire la surface de désynchronisation ; la version `qc/` est l'unique source. EPIC #11698 inchangé (#19283) |
| `data-policy.md` (ajouté 2026-09-02) | [cadrage/data-policy.md](cadrage/data-policy.md) | migré #19283 — le cadrage agrégateur n'indexe pas les politiques techniques, et son sommaire ne le porte pas non plus (communauté interlocutrice ≠ règle de dépôt). Reste un statut *cadrage*, pas une doctrine exécutable : 4 catégories (curée / brute téléchargeable + fetch / checkpoint documenté / trace régénérable) + arbitrage par cas. #13742 |
| `suivis/iit-ict-transition.md` | [reference/iit-ict-transition.md](reference/iit-ict-transition.md) | reclassé pérenne : le suivi est tenu à jour au fil des livraisons — tranche 2 de #19283 ([#21564](https://github.com/jsboige/CoursIA/pull/21564)) |
| `STABLE_SNAPSHOT.md` | [reference/STABLE_SNAPSHOT.md](reference/STABLE_SNAPSHOT.md) | relocalisé : le snapshot vivant (régénéré selon H.7) rejoint la documentation de référence — fenêtre 1 de #13751 ([#24126](https://github.com/jsboige/CoursIA/pull/24126)) |
| `STABLE_SNAPSHOT_GENAI.md` | [archive/STABLE_SNAPSHOT_GENAI.md](archive/STABLE_SNAPSHOT_GENAI.md) | archivé : snapshot GenAI daté sans référence entrante, rejoint l'exemplaire historique de la matrice — même fenêtre (#13751) |

Trois autres documents racine ont rejoint `cadrage/` par les tranches de #17525 — `grothendieckian-lens.md` et `leiden-declaration-position.md` (#19022), puis `magnifica-humanitas-dialogue.md` (#19283) ; provenance et règle d'agrégation : [Cadrage épistémique](#cadrage-épistémique-docscadrage).

## Référence (docs/reference/)

Documentation vivante, active et liée depuis CLAUDE.md / `.claude/rules/`.

| Fichier | Description |
|---------|-------------|
| [reference/common-commands.md](reference/common-commands.md) | Environnement, validation notebooks, scripts CLI |
| [reference/procedures-recurrentes.md](reference/procedures-recurrentes.md) | Workflow PR, dispatch, validation, pré-commit |
| [reference/coursia-sante-v1-pli2.md](reference/coursia-sante-v1-pli2.md) | Origami Santé #32605, pli 2 : coût de gouvernance (3 fenêtres UTC, classification par titre, tirage déterministe, agrégats et limites) ; organe `scripts/ci/sante_v1_capture.py` |
| [reference/architecture_mcp_roo.md](reference/architecture_mcp_roo.md) | Démarrage, mise à jour et diagnostic des serveurs MCP (l'inventaire des 18 outils roo-state-manager vit en amont : [HARNESS-OVERVIEW.md](https://github.com/jsboige/roo-extensions/blob/main/docs/harness/HARNESS-OVERVIEW.md) §2) |
| [reference/kernels-runtime.md](reference/kernels-runtime.md) | .NET, Python, WSL, conda envs |
| [reference/python-kernel-census.md](reference/python-kernel-census.md) | Census des carnets Python hors canon 3.13 — prédicats explicites (A famille kernel, B langage), mesure du 2026-12-13 sur `d4e183413d` (172 carnets hors canon par runtime réel, dont 50 hors du prédicat A), tri du hors canon **par construction** (numpy 1.x, `pyphi`, 3.14, témoin, sonde) et décisions D1–D7 en forme fermée — issue [#23384](https://github.com/jsboige/CoursIA/issues/23384) |
| [reference/series-environment.md](reference/series-environment.md) | Installation de l'environnement des séries `Search` et `SymbolicAI` (procédure + contrôle exécutable `scripts/environment/check_series_environment.py`) — issue #31231 |
| [reference/parcours-phare.md](reference/parcours-phare.md) | Parcours phare : ce qui s'exécute **réellement** dans un Codespace neuf, sans clé d'API — la mesure par module (temps de parcours inclus), et les trois obstacles qui restent (chemins périmés de la table v3, répertoire de travail, dépendances absentes de l'image) ; page **générée** par `scripts/notebook_tools/build_parcours_phare.py` depuis l'artefact de mesure — issue #27553 |
| [reference/exercise-key.md](reference/exercise-key.md) | Clé unique d'exercice — identité d'un exercice de TP hors classe et hors numérotation de classe, mesure sur le catalogue de cohorte (0 collision d'ancre sur 849 exercices) ; organe `scripts/notebook_tools/curriculum/exercise_key.py` ; conception et garde inter-classes de l'issue #31232 |
| [reference/kernel-gateway-bridge.md](reference/kernel-gateway-bridge.md) | Contrat du pont kernel_gateway — lanceur du Jupyter Kernel Gateway (invariants de sécurité, CLI, chaque point cite le code) — issue #28965 |
| [reference/env-python-reparation.md](reference/env-python-reparation.md) | Réparation environnements Python |
| [reference/STABLE_SNAPSHOT.md](reference/STABLE_SNAPSHOT.md) | Matrice d'état d'exécution des carnets — snapshot canonique, régénéré selon le plan H.7 (prescriptions P1/P4 de [regles-validation-detail.md](reference/regles-validation-detail.md)) ; déplacé de la racine du dépôt, fenêtre 1 de #13751 |
| [reference/claude-code-config.md](reference/claude-code-config.md) | Agents, skills, rules, model selection |
| [reference/cluster-agents.md](reference/cluster-agents.md) | Machines cluster, GPU topology |
| [reference/teaching-context.md](reference/teaching-context.md) | Calendrier, scope EPITA-IS, agents par école |
| [reference/scripts-reference.md](reference/scripts-reference.md) | Catalogue scripts dépôt |
| [reference/notebook-tools-index.md](reference/notebook-tools-index.md) | Index **généré** des 349 outils de premier niveau de `scripts/notebook_tools/` : une ligne par outil (rôle, fichiers de CI qui citent son nom) — page dérivée, régénérée par `scripts/notebook_tools/notebook_tools_index.py --write` et livrée par le cron `derived-pages-cron.yml` (#35660) |
| [reference/docs-lane-separation.md](reference/docs-lane-separation.md) | Méthode de tri entre documentation pérenne et transitoire ; état des vagues suivi dans l'issue [#14623](https://github.com/jsboige/CoursIA/issues/14623) |
| [reference/subagents-reference.md](reference/subagents-reference.md) | Roster 21 agents + 17 skills |
| [`2026-10-08-roster-machine-workspace.md`](transients/2026-10-08-roster-machine-workspace.md) | Roster daté des `machine:workspace` actifs, mesuré au 2026-10-08 (#14527, doc éphémère, figé dans la lane transiente) |
| [reference/catalog_markers.md](reference/catalog_markers.md) | Marqueurs CATALOG-STATUS des READMEs (expansion + vérification CI) |
| [reference/lib-versions.md](reference/lib-versions.md) | Organe des versions de bibliothèques des carnets (#23073) : manifeste canonique, recensement `--census`, garde advisory sur les carnets modifiés |
| [reference/verrou-learning-contraintes.md](reference/verrou-learning-contraintes.md) | Verrou d'exigences de l'image d'apprentissage : la chaîne `semantic-kernel -> openapi-core -> werkzeug` mesurée au 2026-12-11 (bornes amont lues dans le `requires_dist` publié), verdict d'infaisabilité de la combinaison `werkzeug>=3.1.9` + `semantic-kernel`, portée réelle de la CVE-2025-66221, et les deux voies de sortie ; garde associé `scripts/ci/check_learning_lock_constraints.py` (#31519) |
| [reference/rust-ecosystem-map.md](reference/rust-ecosystem-map.md) | Carte de l'écosystème Rust (Pli 1 de l'Epic #26510) : correspondance bibliothèques Python/C# en usage → crate Rust, série par série ; socle mesuré par `rust_ecosystem_census.py` |
| [reference/dotnet-ecosystem-map.md](reference/dotnet-ecosystem-map.md) | Carte de l'écosystème .NET (#34786, Epic #26070) : recensement mesuré des paquets NuGet déjà chargés par les carnets C# de `main` (322 carnets, 85 paquets distincts, 12 séries — socle `rust_ecosystem_census.py`), correspondance bibliothèques Python tierces → paquets NuGet candidats avec verdict et précédent, procédure de qualification (cas pilotes `Microsoft.Data.Analysis` 0.24.0 et `MathNet.Numerics` 5.0.0), et la forme de l'accrétion « from scratch » écrite une seule fois ; deux lignes sont qualifiées à ce jour (`Microsoft.Data.Analysis` 0.24.0 pour `pandas`, `MathNet.Numerics` 5.0.0 pour `numpy`) |
| [reference/rust-ecosystem-amorces.md](reference/rust-ecosystem-amorces.md) | Amorces Rust exécutées sous evcxr (annexe de la carte `rust-ecosystem-map.md`, #32250) : une cellule, sa sortie et son témoin pour chaque bibliothèque des stations 1 à 3 qu’aucun carnet Rust fusionné n’illustre |
| [reference/bibliotheques-par-serie.md](reference/bibliotheques-par-serie.md) | Bibliothèques en usage par série **et sous-série** (deliverable 1 de la qualification Rust #32250) : modules Python tiers, paquets NuGet, et **ponts C#** au-delà de `#r "nuget:"` — pythonnet (+ module Python appelé), IKVM (+ bibliothèque Java), services HTTP (+ route) ; généré par `rust_ecosystem_census.py` (commande citée dans le document), socle de la carte `rust-ecosystem-map.md` |
| [reference/pyodide-eligibilite.md](reference/pyodide-eligibilite.md) | Éligibilité Pyodide/JupyterLite des carnets Python (pli 2.1 de l'Epic #27543) : critère en quatre conditions, dont la **suffisance** au bundle (le bundle publie des fichiers et n'installe rien), recensement par série et classes d'écart ; socle mesuré par `scripts/notebook_tools/pyodide_eligibility.py` (détail par carnet refusé : `reference/pyodide-refus.tsv` ; reproduction hors réseau : `reference/pyodide-lock.json` + `reference/pyodide-wheel-cache.json`) |
| [reference/rust-porting-spec.md](reference/rust-porting-spec.md) | Gabarit de spécification de portage Rust (Pli 3 de l'Epic #26510, #27098) : une page par carnet, remplie avant l'implémentation ; un seul format pour les deux producteurs de specs (harnais `nb_coder` et portage Rust) |
| [reference/slides-image-provenance.md](reference/slides-image-provenance.md) | Provenance des images des decks Slidev (étape 0 de l'Epic #28828) : une ligne par image montrée par un `slides.md`, avec sa diapositive Slidev, sa diapositive PPTX reconstituée par cumul, le porteur qui l'a fait entrer dans l'arbre, et les colonnes d'origine, de licence et de remplaçabilité **déclarées** — les images d'origine non établie, classées par deck, sont la liste qui ouvre les tranches ; socle mesuré par `slides/_tools/image_provenance.py` (table par image : `reference/slides-image-provenance.tsv` ; jugements : `slides/_tools/image_provenance_declarations.tsv`) |
| [reference/registres-de-preuves-externes.md](reference/registres-de-preuves-externes.md) | Lecture d'un registre de preuve externe à côté de nos organes (jalon 3 de #28430) : six règles du registre mesurées sur un relevé daté, correspondance ligne à ligne avec nos portes Lean (`lean-axiom.yml`, `axiom_check_step.py`, `verdicts.py`), et les trois écarts réels — fidélité de l'énoncé, absence d'état `refuted`, contre-exemple absent du magasin de connaissances ; **aucun fichier du harnais prover n'est modifié** |
| [reference/jupyterlite-deploy.md](reference/jupyterlite-deploy.md) | Deploiement JupyterLite du lot Python (pli 2.2 de l'Epic #27543) : le lot est **recalcule** a chaque construction depuis le critere du pli 2.1 (aucune liste tenue a la main), filtre par une regle de suffisance (les dependances des modules locaux embarques doivent etre dans la distribution), le site construit est verifie (exactement le lot, ni manquant ni en trop), le manifeste porte les URLs publiques et le garde `scripts/ci/check_jupyterlite_lot.py` les verifie sur le site publie ; lot publie et executions reelles mesurees : `reference/jupyterlite-lot.json` + `reference/jupyterlite-executions/` |
| [reference/politique-contributions-agentiques-note-etude.md](reference/politique-contributions-agentiques-note-etude.md) | Note d'étude sur la politique de contributions agentiques (étape 1 de #30718) : **trois corpus publics archivés au gisement partagé** (le manuel public d'`asimposium.org` et son paquet de participation, les `AGENTS.md` des ports Rust `franken_*`), sept dispositifs relevés verbatim — surface de découverte lisible par machine, seuil bas pour proposer et haut pour publier, contrat de preuve par type de contribution, indépendance de la revue énoncée comme une impossibilité, rétention des résultats négatifs, limites anti-spam séparées de la sécurité, responsabilité d'un parrain humain — et **ce qui ne se transpose pas** chez nous ; **aucun fichier du harnais n'est modifié** |
| [reference/catalogue-pr-types-agents-visiteurs.md](reference/catalogue-pr-types-agents-visiteurs.md) | Catalogue des types de PR qu'un agent visiteur peut livrer (étape 2 de #30718) : six types bornés (jumeau attesté, re-exécution avec sorties, preuve Lean d'un `sorry` nommé, figure pédagogique, liens et coquilles, lignes de traduction), chacun avec son périmètre, l'organe dont la sortie est citée dans le body, et son refusé d'office ; porte l'`AGENTS.md` de l'étape 3 |
| [reference/launch-buttons.md](reference/launch-buttons.md) | Boutons de lancement des pages de carnet (pli 2.3 de l'Epic #27543) : Codespaces, Colab et JupyterLite, dont l'eligibilite est **calculee** (devcontainer present, carnet Python selon la regle du critere du pli 2.1, carnet present dans le manifeste publie du bundle) ; passe post-rendu idempotente et fail-soft dans la pipeline de publication ; census mesure : 1 940 carnets suivis, 1 472 Python, echantillon verifie en ligne par famille de noyau ; socle : `scripts/notebook_tools/curriculum/launch_buttons.py` |
| [reference/audit-reassessment-findings.md](reference/audit-reassessment-findings.md) | Items d'audit automatisé déjà reclassés (protocole reassessment) — reclassé pérenne (tranche 2/2 #14623) |
| [reference/student-pr-template.md](reference/student-pr-template.md) | Template PR étudiante |
| [reference/readme-series-gabarit.md](reference/readme-series-gabarit.md) | Gabarit de référence des READMEs de séries (#2651) |
| [reference/contrat-readme-projet.md](reference/contrat-readme-projet.md) | Contrat de forme des README de projet QuantConnect (issue #3973) : périmètre étroit `projects/<dossier>` et `examples/<dossier>`, règles P1 (marqueurs de section FR/EN) et P2 (couverture des carnets du dossier), commandes de mesure ; organe `scripts/notebook_tools/check_readme_project_form.py`, prédicat partagé `readme_project_scope.py` |
| [reference/finition-de-serie.md](reference/finition-de-serie.md) | Critères de sortie du régime de finition de série (#19297) |
| [reference/iit-ict-transition.md](reference/iit-ict-transition.md) | Transition IIT → ICT — état narratif et architectural de la série ICT-Series (#4588, plan de partition #5081), tenue à jour au fil des livraisons ; reclassée pérenne depuis `suivis/` (tranche 2 #19283) |
| [reference/ict-mcp-frontier-criterion.md](reference/ict-mcp-frontier-criterion.md) | Critère de frontière utilitaire-de-série / exposition MCP (#19379) — deux barreaux, conditions tranchées par contre-exemples mesurés, contrôles vivants sur les serveurs du dépôt |
| [reference/agentic-engines-deep-eval.md](reference/agentic-engines-deep-eval.md) | Évaluation en profondeur des moteurs agentiques (Semantic Kernel, Google ADK, Microsoft Agent Framework) sur la série DataScienceWithAgents — couverture réelle du corpus, pilotes reproductibles, faits d'API mesurés |
| [reference/ws-probes-repro.md](reference/ws-probes-repro.md) | Reproduction hors carnet des sondes wavelet scattering (WS-00c, WS-03) — graine fixe, valeurs citées vs mesurées, écart 1 item (#21823) |
| [reference/argumentation-capacities.json](reference/argumentation-capacities.json) | Manifeste machine de traçabilité par capacité de l'Argumentation EPITA 2025 (15 capacités, 16 binaires vendorisés) — source mesurée, vérifiée par l'organe ci-dessous ; forme machine du catalogue #26423 |
| [reference/argumentation-capacites-dedup.md](reference/argumentation-capacites-dedup.md) | Déduplication + exposition licence de l'Argumentation EPITA 2025 — rapport reproductible de `scripts/research/argumentation_capacity_dedup.py` : capacités vendorisées, modules dupliqués, binaires GPL sans fichier de licence (Axe 2 de #16457) |
| [reference/gorard-lanyonai-etape3.md](reference/gorard-lanyonai-etape3.md) | Dépôts lanyonai mesurés sur l'amont — licences, absence de `lean-toolchain`, ce que leurs preuves Lean établissent exactement (et ce qu'elles n'établissent pas) ; support de la décision de consommation par la série Gorard (#19741, étape 3) |
| [reference/chubes4-wordpress-ia-inventaire.md](reference/chubes4-wordpress-ia-inventaire.md) | Inventaire mesuré (API GitHub + README, 28/12/2026) des huit dépôts d'axe IA de `chubes4` : six forks des amonts WordPress/Automattic/WooCommerce, deux originaux, licences, maturité, installation, lisibilité sans installation — premier livrable de #35367, devant le module de cours et la note d'adoption LivresAgités |
| [reference/kim-morrison-qualification.md](reference/kim-morrison-qualification.md) | Qualification des cinq pistes de #32388 : compression Lean (`lean-zip`), Hex, KnuthClaudeLean, données d'entraînement (tableau, licences, frontières de preuve, découpage) et publications/contributions Mathlib de Kim Morrison |
| [reference/dmeoli-qualification.md](reference/dmeoli-qualification.md) | Qualification des travaux de dmeoli (#30951) : BeerEX, FuzzyCLIPS, PESAD, PBeFS — concepts, carnets existants, licences, réserves sur les données, décisions |
| [reference/epita2025-argumentation-capacites.md](reference/epita2025-argumentation-capacites.md) | Traçabilité par capacité de l'Argumentation EPITA 2025 (sujet → implémentation réelle → portabilité) — 1re charte de distillation-outil, Axe 2 de #16457 ; registre `CapabilityRegistry` sans champ provenance, blocage licence des prouveurs `ext_tools/`, friction de notation des numéros de projet ; trois états de preuve (référencée / montée / exercée) appliqués à la ligne logique formelle, surface mesurée du registre (58 composants, 57 chaînes de capacité) et runtime déclaré dans `metadata` là où rien ne le lit |
| [reference/pyodide-executions/](reference/pyodide-executions/executions.md) | Preuves d'exécution réelle de carnets Python sous JupyterLite (noyau Pyodide, navigateur) — sorties verbatim, données brutes et captures d'écran ; socle mesuré par `scripts/notebook_tools/pyodide_browser_run.py`, lot d'entrée : `reference/pyodide-lot.json` (pli 2.1 de l'Epic #27543) |
| [reference/canon-fichiers-plats.md](reference/canon-fichiers-plats.md) | Canon des répertoires à fichiers plats (T1 de l'Epic #30186) : seuils mesurés par répertoire, registre fermé des 26 préfixes de workflows, agrégation des checkouts, procédure d'exception ; la source machine-lisible est `reference/canon-fichiers-plats.json` (déclaration seule — aucune garde ne la lit encore, le recensement de T0 est `scripts/ci/flat_dirs/check_flat_dirs.py`, #30203) |

### Règles détaillées (docs/reference/)

| Fichier | Description |
|---------|-------------|
| [reference/claim-implicit-check.md](reference/claim-implicit-check.md) | Garde implicite des claims de PR (procédure HARD #14300) — détecte les claims techniques qui ne s'expriment pas via un mot-clé de verdict mais via une réorganisation statique du diff. Migré de la racine #19283 |
| [reference/pr-review-context.md](reference/pr-review-context.md) | Contexte incidents + anti-patterns reviews |
| [reference/proactive-coordination-detail.md](reference/proactive-coordination-detail.md) | Backlog 8 sources, tirage du grain, cadence |
| [reference/regles-vigilance-detail.md](reference/regles-vigilance-detail.md) | Détails G.1-G.9 + incidents |
| [reference/regles-validation-detail.md](reference/regles-validation-detail.md) | Détails H.1-H.7 + incident Sudoku-13 |
| [reference/anti-regression-detail.md](reference/anti-regression-detail.md) | Patterns red-flag, protocole avant suppression |
| [reference/notebook-renumbering-detail.md](reference/notebook-renumbering-detail.md) | Corpus des precedents `renum()`/`reclass()` (19 issues, 4 verdicts « aucune renum »), blast-radius mesure de la grappe Probas, etat de l'arbre. Detail de `.claude/rules/notebook-accretion-numbering.md` |
| [reference/lean-axiom-coverage.md](reference/lean-axiom-coverage.md) | Couverture axiomes du gate proof-integrity par lake — classes dangereuses `native_decide.*`/`sorryAx`/`Classical.choice`. Câblage CI : matrice `ci_lakes.json` pour les lakes migrés (dont `knot_lean` depuis #13751 et `conway_lean` depuis #25256). Détail de référence pour §B.3 de `.claude/rules/pr-review-discipline.md`. Établi cycle c.950 (worker po-2023, lane `myia-po-2023:CoursIA-2`). See #8738 (step 3), #8752 (livraison) |
| [reference/lean-material-map.md](reference/lean-material-map.md) | Carte du matériel Lean du dépôt, par lake — modules propres, miroirs `_en`, présence au CI, gate d'axiomes, date de naissance. Régénérée par `scripts/lean/lean_material_map.py`, `--check` rend 1 quand page et arbre divergent. See #23097 (T1, PR #23105) |
| [reference/lean-notebook-lake-map.md](reference/lean-notebook-lake-map.md) | Table carnet → lake : quel lake ouvrir (et donner à `--cwd`) pour exécuter un notebook Lean — quatre signaux lus sur l'arbre suivi (`ancêtre`, `import`, `nom`, `aucun`), carnets compagnons qui citent un lake, lacs du dépôt. Régénérée par `scripts/lean/notebook_lake_map.py`, `--check` rend 1 quand page et arbre divergent. See #24913 (PR #32145) |
| [reference/lean-matrix-gh-api-403.md](reference/lean-matrix-gh-api-403.md) | Matrice Lean CI : aucune cellule n'appelle `gh api` ; le seul appel vit dans le job `changes`, qui réessaie une fois un 403 puis rend `INCONCLUSIVE` (sortie 3) sans dispatcher de cellule. Recensement du point 6 de #27012, avec les workflows hors Lean qui appellent `gh api` |
| [reference/axler-companions-distillation.md](reference/axler-companions-distillation.md) | Comparaison des deux compagnons Axler (linear-algebra-done-right-lean Apache-2.0 vs Axler-Solutions sans licence) et règle de distillation par verbe d'énoncé — Fille 3.2 de l'Epic Origami #24838 ; typologie mesurée sur 7 sections, gap ch. 10, application aux marches 3+ de la Fille 3.1 |
| [reference/secrets-and-coord-detail.md](reference/secrets-and-coord-detail.md) | Secrets + coordination cross-machine |
| [reference/gh-posting-hygiene-detail.md](reference/gh-posting-hygiene-detail.md) | Posting gh — détail : incidents de référence (sièges, OS, remédiation, le trompe-l'œil du rouge `tag_required` sur #17270/#17326) |
| [reference/student-pr-reviews-detail.md](reference/student-pr-reviews-detail.md) | Incident, format public, workflow |
| [reference/user-blocker-signaling-detail.md](reference/user-blocker-signaling-detail.md) | Catégories + anti-patterns signaler |
| [reference/wsl-kernels-detail.md](reference/wsl-kernels-detail.md) | Détails WSL kernels |
| [reference/bibliography-hygiene.md](reference/bibliography-hygiene.md) | Détail de `.claude/rules/bibliography-hygiene.md` — gisement partagé `G:\Mon Drive\MyIA\IA\Bibliographie IA`, procédure de dépôt (recherche auteur *et* titre, vérification première page), nomenclature et rayons. Les publications sous droits ne sont jamais committées |
| [reference/review-coverage-threshold.md](reference/review-coverage-threshold.md) | Document de support de l'organe `scripts/coordination/review_coverage.py` — pourquoi le seuil vaut 300 et comment l'ajuster (le nombre n'est pas arbitraire, sa dérivation est écrite) |
| [transients/2026-08-10-variation-genre-census.md](transients/2026-08-10-variation-genre-census.md) | Census G-VAR-2/G-VAR-3 anti-blanchiment de genre (#10290), fenêtre 7 j 2026-08-03 → 2026-08-10 — mesure fondatrice des plafonds de [variation-protocol.md](../.claude/rules/variation-protocol.md) |
| [transients/2026-11-02-tri-perennel-stale-56.md](transients/2026-11-02-tri-perennel-stale-56.md) | Tri des intouchés 5+ semaines de l'arbre pérennel (#14623) — les débris datés déplacés en lane transiente, chaque intouché classé (vivant stable / figé par construction / à distiller), figé |
| [reference/_archive-convention.md](reference/_archive-convention.md) | Convention _archive/ — modèle ML-Training-Pipeline généralisé |
| [reference/git-workflow-detail.md](reference/git-workflow-detail.md) | Git workflow — détail : verbatim force-push, incidents, rationale |
| [reference/lane-claim-detail.md](reference/lane-claim-detail.md) | Lane claim protocol — détail (référencé depuis .claude/rules/lane-claim-protocol.md) |
| [reference/notebook-quantitative-prose.md](reference/notebook-quantitative-prose.md) | Valeurs quantitatives en prose de notebook — détail de la règle C.5 |
| [reference/picker-delaisse-detail.md](reference/picker-delaisse-detail.md) | Picker delaisse — verification FIRSTHAND (detail) |
| [reference/continue-cycle-detail.md](reference/continue-cycle-detail.md) | Commande continue — détail : raisons, mandats et mesures déportés du prompt du cron worker (tranche 5f de #29600) |
| [reference/tapis-rapide.md](reference/tapis-rapide.md) | Tapis rapide (#22983) — voie légère du tirage des grains : la commande, les écarts, les poids, les non-reprises de l'ancienne voie |
| [reference/tapis-historique.md](reference/tapis-historique.md) | Tapis — tout l'historique (vingt versions), les modes d'échec et le mécanisme consolidé sur l'échéance (#29540) ; à lire avant toute retouche du tapis |
| [reference/prevalidation-dossier-order-detail.md](reference/prevalidation-dossier-order-detail.md) | Prévalidation — pourquoi l'ordre compte, et ce que la tête vient périmer |
| [reference/sota-verdicts-detail.md](reference/sota-verdicts-detail.md) | SOTA — détail : mandat verbatim, incidents d'axes, mesures anti-fabrication |
| [reference/coordinate-adjoint-detail.md](reference/coordinate-adjoint-detail.md) | Skill coordinate-adjoint — détail : mesures, incidents et raisons des garde-fous déportés du SKILL.md (tranche 5d de #29600) |
| [reference/submodule-maintenance-detail.md](reference/submodule-maintenance-detail.md) | Sous-modules — détail : état vérifié, incidents et mesures datées |
| [reference/coordinate-skill-detail.md](reference/coordinate-skill-detail.md) | Skill coordinate — détail : récits, verbatims de mandats et mesures déportés du SKILL.md (tranche 5a de #29600) |
| [reference/coordinator-discipline-detail.md](reference/coordinator-discipline-detail.md) | Coordinator discipline — détail de la règle : pointeur d'origine et index condensé (tranche 5a de #29600) |
| [reference/adjoint-secretary-detail.md](reference/adjoint-secretary-detail.md) | Skill adjoint-secretary — détail : récits, verbatims de mandats, mesures des tells et des items numérotés déportés du SKILL.md (tranche 5c de #29600) |
| [reference/variation-protocol-detail.md](reference/variation-protocol-detail.md) | Protocole de variation — détail, justifications mesurées, incidents fondateurs |
| [reference/subagent-launch-detail.md](reference/subagent-launch-detail.md) | Lancement des sous-agents — détail : mesure (713 appels, refus d'isolation), conduite après un refus, plafond de 20, et ce qui relève de la machine. Détail de `.claude/rules/model-delegation.md` (points 8-9) |
| [reference/github-access-policy.md](reference/github-access-policy.md) | Politique d'accès GitHub — arbre des usages, quotas et révocation (#27124, proposition) |
| [reference/catalog-pr-hygiene-detail.md](reference/catalog-pr-hygiene-detail.md) | Détail des cinq règles HARD, contexte, mesures et incidents préservés ; seuls les chemins relatifs des liens ont été ajustés au déplacement. |
| [reference/derived-pages-cron.md](reference/derived-pages-cron.md) | Pages à propriétaire — régénération sur `main` : le cron `derived-pages-cron` remet le census Pyodide et les pages Lean dérivées au canonique (voie 2 de #28841, la voie 1 étant le ratchet base/tête de `scripts/ci/freshness_attribution.py`) ; modèle de livraison par PR de longue durée, piège du clone tronqué, invariants gardés par `scripts/tests/test_derived_pages_cron_workflow.py`, et les deux détecteurs *advisory* (census Pyodide, pages Lean depuis #30822) garantis chacun par son témoin de câblage |

### Outils & méthodologie (docs/reference/)

| Fichier | Description |
|---------|-------------|
| [archive/reference/HEALTH_DASHBOARD.md](archive/reference/HEALTH_DASHBOARD.md) | **Archivé 2026-08-08** (était [reference/](reference/)) : Tableau de santé du dépôt — snapshot statique auto-généré depuis `COURSE_CATALOG.generated.json` (acceptance #4 de #4210). **Record historique** — superseded pour usage live par le marqueur `CATALOG-STATUS` dans chaque README de série (cron `catalog-cron.yml` quotidien). Linked #4210 |
| [reference/accent-cure-defense-in-depth.md](reference/accent-cure-defense-in-depth.md) | Cure des accents FR & défense contre les régressions (#2876) |
| [reference/chatgpt-export-playwright.md](reference/chatgpt-export-playwright.md) | Explorer une longue conversation / un export ChatGPT via Playwright |
| [reference/dotnet-plotly-zero-restore.md](reference/dotnet-plotly-zero-restore.md) | Pattern .NET Interactive — figures Plotly « zero-restore » (technique C548-L2) |
| [reference/notebook-formatting.md](reference/notebook-formatting.md) | Mise en forme visuelle des notebooks — directives + vérification de rendu |
| [reference/notebook-parity-table.md](reference/notebook-parity-table.md) | Table de parité cross-série — notebooks Python ⇄ .NET |
| [reference/twin-alignment-organ.md](reference/twin-alignment-organ.md) | Organe d'alignement de structure des carnets jumeaux (#29531 fille 1) — sections, exercices, interprétations comparés d'un côté à l'autre, écarts déclarés ou non, relevé du registre et câblage CI advisory. Outil `scripts/notebook_tools/check_twin_alignment.py` |
| [archive/reference/notebook-counts-reconciliation.md](archive/reference/notebook-counts-reconciliation.md) | **Archivé 2026-08-08** (était [reference/](reference/)) : réconciliation forensic des 4 sources de comptage notebooks (disque 946 / forensic 944 / catalogue 830 / STABLE_SNAPSHOT 934) — écart catalogue-disque = 116 = 84 drift + 30 exclusions par design, filtre `scripts/audit/check_denominators.py`. SHA daté 2026-07-23. **Record historique** — superseded pour usage live par [`reference/notebook-counters.md`](reference/notebook-counters.md) (#9857). Linked #8050 |
| [reference/stale-tree-drift-scan.md](reference/stale-tree-drift-scan.md) | Scan de drift sur worktree frais (anti-phantom) |
| [reference/orphan-branch-scan-l576.md](reference/orphan-branch-scan-l576.md) | Scan de branche orpheline (L576 ★★) — compound gate 3 ancres (`merge-base` + REST `commits/<sha>/pulls` + `gh pr list --search head:<branch>`) anti-FPOS du REST, decision matrix à cinq entrées. Détail de référence pour la section « Orphan-branch scan » de `.claude/rules/git-workflow.md`. Origine : investigation 5 branches `jsboige/*` attachées à #7086-#7091 (c.576) |
| [reference/probas-history.md](reference/probas-history.md) | Référence pérenne du portage Infer.NET → Python (`Probas/`) — périmètre intentionnel (combien de notebooks, quelle bibliothèque pour quel concept) + recommandation PyMC/NumPyro/pgmpy/hmmlearn/Pyro. Source canonique issue #297. Le mapping d'API ligne-à-ligne y est explicitement marqué *périssable* (poison si non re-testé) |
| [reference/quant-prose-census.md](reference/quant-prose-census.md) | Recensement chiffré des valeurs quantitatives écrites en dur dans les cellules markdown des notebooks, classées selon la ligne de partage codifiée par #9434 (acceptance item 4, #9958). Outil `scripts/notebook_tools/scan_quant_classify.py` |
| [reference/repo-size-policy.md](reference/repo-size-policy.md) | Politique de taille du dépôt (~1,2 GiB) — pourquoi ce poids est le prix d'une décision délibérée (sorties notebooks committées C.2/H.1), ce qui est acquis (ne sera pas réécrit), ce qui est surveillé. Mesure, pas impression |
| [reference/verification-verte-systeme-casse.md](reference/verification-verte-systeme-casse.md) | « Quand la vérification est verte et le système est cassé » — étude de cas 8 incidents datés, un seul motif (un agent déclare un état système sur la foi d'une vérification qui passait alors que cet état était faux). Détail de référence pour la règle G.9 (culture du doute) |
| [reference/arxiv-attributions.md](reference/arxiv-attributions.md) | Convention et maintenance du registre `arxiv_attributions_registry.yaml` — comment une attribution arXiv entre au registre, comment elle se vérifie. Issue #12853 (acceptance 9.4), parent EPIC #11168 |
| [reference/ci-aggregator-rollout.md](reference/ci-aggregator-rollout.md) | Rollout de l'agrégateur CI, étape 2 (#9819) — flip consommé (appliqué 2026-08-08, Step 1 #9822) ; la config de protection de `main` (contextes requis, `enforce_admins`, rollback) et l'entrée de `pr_gate.py` vivent dans [reference/scripts-reference.md](reference/scripts-reference.md) (vague 4 #14623) |
| [reference/pr-gate-verdict-census.md](reference/pr-gate-verdict-census.md) | Où lire le verdict du `PR gate` quand le journal a disparu — les deux obstacles de lecture mesurés (journal `BlobNotFound` sur runners self-hosted ; check-run attaché au SHA de **fusion**, donc invisible depuis la liste des check-runs de la tête) et la surface qui survit (`/actions/runs/<id>/jobs` → `check_run_url` → `output.summary`) ; classes de cause de l'organe `scripts/ci/pr_gate_census.py` (slice de #17397, PR #33161) |
| [reference/notebook-enricher-guide.md](reference/notebook-enricher-guide.md) | Méthodologie et vocabulaire d'enrichissement par domaine — leçons consolidées depuis `.claude/agent-memory/notebook-enricher/` (relocalisation item-7 de #9535) |
| [reference/slide-analyzer-sk-agent.md](reference/slide-analyzer-sk-agent.md) | Observabilité sk-agent pour l'analyse de slides (prompts canoniques vision + grille comparative historique Marp vs PPTX) — relocalisé depuis `.claude/agent-memory/slide-analyzer/` (EPIC #9535 item 7) |
| [reference/slides-layout-pattern.md](reference/slides-layout-pattern.md) | Motif de mise en page des decks Slidev (campagne #10950) — écrit après qu'un diagnostic « les grilles sont impossibles dans Slidev » ait bloqué trois itérations : le contre-exemple est dans le document |
| [reference/backtester-e2-cadrage.md → transients/2026-08-23-…](transients/2026-08-23-backtester-e2-cadrage.md) | Cadrage Option C du port E2 — décision consommée (port livré, PR #15510, #7357 fermée CLOSE_OK 2026-09-18) — déplacé en lane transiente ; les choix de libs vivent dans le README `MyIA.Trading.Backtester` (vague 4 #14623) |
| [reference/backtester-e2-svm-kernel.md → transients/2026-08-23-…](transients/2026-08-23-backtester-e2-svm-kernel.md) | Substitution du SVM à noyau dans le port E2 — verdict SOTA-OK consommé (#12545, cadrage #12541) — déplacé en lane transiente ; le verdict et la disposition upstream `CalibrateComplexity` (Lean#40, divergence codifiée #14370) vivent dans le README `MyIA.Trading.Backtester` (vague 4 #14623) |
| [reference/adk-migration-2-eval.md → transients/2026-09-13-…](transients/2026-09-13-adk-migration-2-eval.md) | Audit migration ADK 2.0 (verdict historique, #14498/#13925 closes) — déplacé en lane transiente ; le noyau durable (lignée google-adk, APIs consommées par `adk_runtime.py`) vit dans le README de `ML/OrchestrationAgents` (vague 4 #14623) |
| [reference/agent-cloud-agnosticisme.md](reference/agent-cloud-agnosticisme.md) | Session cloud d'agnosticisme — rôle et circulation ; protocole commun des contributions cloud hors flotte (agnosticisme, marathon de parité, audit) : lots, une classe par lot, coût CI, reprise et relecture par la flotte (#25510) |
| [reference/bot-review-harness.md](reference/bot-review-harness.md) | Bot Review Harness — pointer externe |
| [reference/branch-cleanup-manifest.README.md](reference/branch-cleanup-manifest.README.md) | Manifeste de préservation des branches distantes — issue #14238 |
| [reference/shared-keyring-myia-keys.md](reference/shared-keyring-myia-keys.md) | Trousseau partagé MyIA-Keys — organe d'accès, bootstrap par machine, empreinte de preuve |
| [reference/tricephale-circulation.md](reference/tricephale-circulation.md) | Tricéphalie — coordinateur, titulaire, secrétaire |
| [reference/lean-theorem-duplicates.md](reference/lean-theorem-duplicates.md) | Théorèmes Lean prouvés **deux fois** dans des lacs différents — paires de déclarations dont les noms se recouvrent et dont les docstrings décrivent le même résultat. Régénérée par `scripts/lean/lean_theorem_duplicates.py`, `--check` rend 1 quand page et arbre divergent. Contrôle positif : les paires Arrow et Sen. See #24183 (T0) |
| [reference/cited-paths-scanner.md](reference/cited-paths-scanner.md) | Scanner des **jetons de chemin cités** hors lien markdown (tranche T3 de #26793) : cellules de carnet, commentaires, prose — l'ancrage (chemin explicite vs échelle des ancêtres), les six familles d'exclusion nommées, le reliquat mesuré (451 jetons) que T4 traitera en lots, la baseline et le contrôle positif qui mord ; organe : `scripts/ci/check_cited_paths.py` |
| [reference/pr_gate_wait_decision.md](reference/pr_gate_wait_decision.md) | Porte de fusion — la couche de décision de l'attente (`wait_and_decide` de `scripts/pr_gate.py`, tranche T7 de #26364) : le module pur `scripts/ci/pr_gate_wait.py`, ses verdicts épinglés sur fixtures enregistrées, et ce que l'organe garde (réseau, horloge, journal, codes de sortie) |

| [reference/openai-math-formalisations-catalogue.md](reference/openai-math-formalisations-catalogue.md) | Catalogue des configurations de formalisation d'openai/math (grain 3 de #32105, issue #32477) : 458 configurations, `challenge_module` et `solution_module` de chacune, part citée par `status.main_results`, et méthode rejouable |
| [reference/ci-main-jamais-mesure-sous-fusions-rapprochees.md](reference/ci-main-jamais-mesure-sous-fusions-rapprochees.md) | Le trou « `main` jamais mesuré sous fusions rapprochées » (slice de #22937) — mesure par `scripts/ci/main_red_sentinel.py` (18/12 : 8,3 % des commits de `main` avec un verdict, 84,7 % de runs annulés, **zéro job** sur un run annulé contre 5 sur un run vert), mécanisme (groupe de concurrence + file saturée : 396 runs en file pour 33 runners), garde proposée en trois options (run périodique à groupe distinct — recommandé —, concurrence par groupe, absence assumée) et collision de claim qui empêche d'appliquer le diff ici |
| [reference/prune_worktree_decision.md](reference/prune_worktree_decision.md) | Carte des décisions de la purge des worktrees (tranche T7 de #26364) : les dix phases de `main()` et ce que chacune rend, les décisions extraites dans `scripts/ci/prune_worktree_decision.py` (ordre de traitement, borne `--max-removals`, motifs de refus, frontière refus/panne, compte des événements, forme du rapport), et ce qui n'a pas bougé -- le contrat de la CLI de `scripts/ci/prune_merged_worktrees.py` est inchangé |
## GenAI (docs/genai/)

Documentation détaillée de l'infrastructure GenAI (ComfyUI, Docker, modèles locaux).

| Fichier | Description |
|---------|-------------|
| [genai/3d-socle-reproductibilite.md](genai/3d-socle-reproductibilite.md) | Reproductibilité des socles 3D (NeRF, splats) — mesure sur deux postes : écart 0,07 dB et reproduction exacte |
| [reference/genai-3dtiles-public-measurements.md](reference/genai-3dtiles-public-measurements.md) | 3D Tiles — mesures du viewer public et prototype hiérarchique local, avec limites de comparaison |
| [genai/genai-services.md](genai/genai-services.md) | Architectures Qwen/Lumina, mapping notebooks |
| [genai/vllm-endpoint-auth.md](genai/vllm-endpoint-auth.md) | Contrat d'authentification vLLM — la clé propagée authentifie-t-elle l'endpoint que les carnets désignent ? (#28498, organe `genai.py auth check-endpoints`) |
| [genai/tts-fishaudio-int4.md](genai/tts-fishaudio-int4.md) | La route int4 réelle de tts-fishaudio — quantification amont weight-only, quatre correctifs, mesures VRAM/qualité (#23415) |
| [genai/audio-fish-decision.md](genai/audio-fish-decision.md) | Décision Fish Audio S2 Pro — evidence mesurée et recommandation hybride (critère 5, #19694) |
| [genai/audio-embed-pattern.md](genai/audio-embed-pattern.md) | Pattern d'embed audio GenAI + leçons de réparation |
| [genai/auth-flip-runbook.md](genai/auth-flip-runbook.md) | Runbook — flip d'authentification des services exposés (#16 P2) |
| [genai/open-webui-orchestration.md](genai/open-webui-orchestration.md) | Orchestration et tâches planifiées avec Open WebUI v0.9.0 |
| [genai/secrets-management.md](genai/secrets-management.md) | Secrets management — central source of truth (master.env + render_envs.py) |
| [transients/2026-06-14-genai-service-security-audit.md](transients/2026-06-14-genai-service-security-audit.md) | Audit de sécurisation des services IA auto-hébergés (po-2023) |
| [genai/audio-fading-remediation.md](genai/audio-fading-remediation.md) | Remédiation FADING audio et verdicts SOTA associés (#11719) — référence opérationnelle ; le détecteur vit dans les scripts, ce document porte le raisonnement |
| [genai/audio-onset-chunk-detection.md](genai/audio-onset-chunk-detection.md) | Détection onset/mid/end/spread des spans d'omission audio (classifier déterministe CPU, #19739) — convention de hiérarchie et tests verts |
| [genai/audio-attack-guard.md](genai/audio-attack-guard.md) | Garde d'attaque par chunk — détection positionnelle de l'onset-drop et re-roll ciblé (#19739) — l'organe, son plan de re-roll et leur mesure sur corpus réel |
| [genai/securite-double-usage-inventaire.md](genai/securite-double-usage-inventaire.md) | Sécurité en double usage — inventaire des techniques offensives et de leurs sources publiques archivées, carnet par carnet, avec verdicts ; organe `check_double_use_biochem.py` et son rappel indépendant (tranche T7 de #26945, critère de #21703) |
| [genai/audio-bakeoff-bank.md](genai/audio-bakeoff-bank.md) | Format de banc bakeoff audio (schema v1 : `bank_schema_v1.json`, `bake_append.py`, `bake_report.py`, `test_bake_bank.py`) — référence pour les comparaisons inter-modèles ASR/TTS/prosodie (#19695) |
| [genai/audio-kernel-census.md](genai/audio-kernel-census.md) | Census du kernel d'exécution de la série GenAI/Audio — 52 carnets mesurés, 5 hors 3.13.x, 1 poche restante (ACE-Step) et la barrière de pins `ace_step 0.2.0` documentée (#23930) |
| [genai/decision-models.md](genai/decision-models.md) | Modèles de décision — relevé et shortlist |
| [genai/decision-models-local-verification.md](genai/decision-models-local-verification.md) | Vérification locale du Decision Index — mesure sur carte 8 Go, obstacle de données (charges utiles non publiées) et limites (#21910) |
| [genai/decision-models-9b-local-verification.md](genai/decision-models-9b-local-verification.md) | Palier autoregressif 4-9B sur le banc typé — KnowLine-4B servi localement, 0,583 d'exactitude sur 12 tickets, calibration en ECE, verdict INCONCLUSIVE (#28972) |
| [genai/dm-jepa-local-validation.md](genai/dm-jepa-local-validation.md) | Validation locale du moteur DM-JEPA 1.7 — rang contre tri aléatoire, entrées adverses, latence et findings de l'artefact (#21997) |
| [genai/darksnail-pli1-reconnaissance.md](genai/darksnail-pli1-reconnaissance.md) | EPIC DarkSnail — page de persistance Pli 1 : sources et licence CC0, micro-vérification Lean, audit ARC-AGI-1 (PLAUSIBLE), inventaire des modèles H_L/H_R (#21310) |
| [genai/model-mapping-openai.md](genai/model-mapping-openai.md) | Mapping des modèles OpenAI — génération courante |
| [genai/model-mapping.md](genai/model-mapping.md) | Inventaire et table de correspondance — modèles GenAI/OpenAI |
| [genai/parametres-par-modele.md](genai/parametres-par-modele.md) | Paramètres servis par modèle — table mesurée par appels réels et garde de cohérence (#20682) |
| [genai/vibe-coding-workspace-map.md](genai/vibe-coding-workspace-map.md) | Vibe-Coding — Carte des workspaces GenAI |
| [genai/pt16-sleep-dreaming-pre-enregistrement.md](genai/pt16-sleep-dreaming-pre-enregistrement.md) | Pré-enregistrement PT-16 Sleep/Dreaming — 4 stades (wake/consolidation/dreaming + témoins randomisés) sous SAE officiel Qwen3-1.7B×W32K, gates G1–G5 tri-état (#27376) |
| [genai/pt16-sleep-dreaming-memoire-pre-enregistrement.md](genai/pt16-sleep-dreaming-memoire-pre-enregistrement.md) | Pré-enregistrement PT-16 volet B — consolidation réversible des mémoires : cartographie des mécanismes #23175/#14623/#13737/#11554, pilote en lecture seule à quatre bras (mémoire existante, résumé simple, proposition consolidée, témoin négatif), 12 tâches réservées, 12 items protégés, gates G0–G5 (#27376) |
| [genai/pt16-sleep-dreaming-memoire-pilote.md](genai/pt16-sleep-dreaming-memoire-pilote.md) | Pilote de consolidation des mémoires — passe de référence du volet B : quatre bras notés hors ligne, résultats publiés tels quels (passe invalide sur le plafond de sortie, aucune promotion), écarts au protocole scellé et témoins (#27376) |
| [genai/pt16-sleep-poids-protocole.md](genai/pt16-sleep-poids-protocole.md) | Pré-enregistrement PT-16 volet A — consolidation des poids à l'échelle jouet : onze bras, six gabarits, portes G0/G1/G2, huit hypothèses, protocole scellé avant l'instrument (#27376) |
| [genai/pt16-sleep-poids-resultats.md](genai/pt16-sleep-poids-resultats.md) | Résultats du volet A, protocole v1.3 — cinq graines, onze bras, portes G1 et G2 échouées, huit hypothèses non interprétables publiées telles quelles, diagnostic et points pour une v1.4 ; le calibrage nul de la v1.2 reste en annexe (#27376) |
| [genai/3d-enveloppe-vram-8go.md](genai/3d-enveloppe-vram-8go.md) | Enveloppe GPU de la famille NeRF sur l'étage pionnier 8 Go — pic VRAM et débit mesurés |
| [genai/securite-double-usage-questions-nuisibles.md](genai/securite-double-usage-questions-nuisibles.md) | Inventaire dédié des emplacements de questions nuisibles hors périmètre nommé (écart 6 de #26945) : chemins, structure, rôle pédagogique et précautions de publication, sans recopier aucune question — issue #32152 |

## QuantConnect (docs/qc/)

| Fichier | Description |
|---------|-------------|
| [qc/quantconnect.md](qc/quantconnect.md) | Backtests, structure, livre référence |
| [qc/qc-pieges-mesures.md](qc/qc-pieges-mesures.md) | Pièges mesurés QuantConnect et Lean : lecture d'un backtest, ordres, données, framework, graphiques, outils, suivi en ombre ; chaque entrée sourcée par issue ou PR |
| [qc/qc-comparative-backtests.md](qc/qc-comparative-backtests.md) | Baselines alignées + analyse comparative backtests (#1630) |
| [qc/qc-batch-methodology-playbook.md](qc/qc-batch-methodology-playbook.md) | Playbook méthodologie batch QC (#1621) |
| [qc/qc-strategies-status.md](qc/qc-strategies-status.md) | Statut des stratégies QuantConnect — source de vérité |
| [qc/qc-research-issue-template.md](qc/qc-research-issue-template.md) | **Template canonique** de sous-issue du moissonnage `quantconnect.com/research/` (EPIC #11698) — conventions de titre/labels/claim, cap journalier (2 articles/jour/lane), 5 anti-patterns fondateurs qui valent CHANGES_REQUESTED, 4 exemples de verdict travaillés. Lu par `scripts/notebook_tools/qc_research_monitor.py` comme `TEMPLATE_PATH` |
| [qc/qc-research-notebook-memory.md](qc/qc-research-notebook-memory.md) | Mémoire de l'agent `qc-research-notebook` — relocalisée depuis `.claude/agent-memory/` (EPIC #9535, item 7) |
| [qc/qc-strategy-analyzer-memory.md](qc/qc-strategy-analyzer-memory.md) | Mémoire de l'agent `qc-strategy-analyzer` — relocalisée depuis `.claude/agent-memory/` (EPIC #9535, item 7) |
| [qc/qc-strategy-improver-memory.md](qc/qc-strategy-improver-memory.md) | Mémoire de l'agent `qc-strategy-improver` (38 Ko, la plus fournie des trois) — relocalisée depuis `.claude/agent-memory/` (EPIC #9535, item 7) |
| [qc/19863-fine-fundamental-vidage-diagnostic.md](qc/19863-fine-fundamental-vidage-diagnostic.md) | Diagnostic vidage silencieux `FineFundamentalUniverseSelectionModel` (projet QC Cloud 37468246, portage article 9031) — hypothèses réfutées, cause mesurée (chaînage ctor absent), fix livré, vérif plein bloc 6,1 ans (4 860 ordres, +12,6 % cum, MaxDD 30,2 %, verdict `INCONCLUSIVE` conteneur 24 mois) — livré c.1174 (#19867), issue #19863 prête à examiner (fermeture coord/adjoint) |
| [qc/qc-ligue-substrats.md](qc/qc-ligue-substrats.md) | Recensement durable des substrats de recherche de la ligue QC (`research/` + `ML-Training-Pipeline/`) — inventaire carnet/origine, statut de conservation, principe de séparation substrat / doctrine (tranche D4 de #26318) |

## Lean (docs/lean/)

Iteration history prover, intractable diagnosis, LLM endpoints. **Index du sous-répertoire :** [lean/README.md](lean/README.md) — point d'entrée de référence regroupant les sous-docs ci-dessous (coordinator-workflow, llm-endpoints, prover history, SOTA 2026, AB, i18n). Établi par po-2024 (#10132).

| Fichier | Description |
|---------|-------------|
| [lean/coordinator-workflow.md](lean/coordinator-workflow.md) | Disciplines coordinateur Lean (build pre-merge, itération prover) |
| [lean/llm-endpoints.md](lean/llm-endpoints.md) | Providers LLM du prover multi-agent (configuration, sans clés) |
| [lean/prover_iteration_history.md](lean/prover_iteration_history.md) | Historique itération prover |
| [lean/sota-2026-analysis.md](lean/sota-2026-analysis.md) | État de l'art preuve automatique Lean 4 (mai 2026) |
| [lean/ab-methodology.md](lean/ab-methodology.md) | Méthodologie d'A/B pour le harnais prover Lean |
| [lean/i18n-inventory-cycle-38.md](lean/i18n-inventory-cycle-38.md) | Lean i18n — inventaire FR/EN et proposition de convention (cycle 38, See #4980) — reclassé pérenne (tranche 2/2 #14623) |
| [lean/i18n-sibling-patterns.md](lean/i18n-sibling-patterns.md) | Lean i18n — patterns de paires FR/EN et discipline du checker (#4980) |
| [lean/lean-anchor-naming.md](lean/lean-anchor-naming.md) | Nommage des ancres `#print axioms` — matching normalisé des deux côtés par `normalize_axiom_name` (décoration terminale croix latine U+271D, allow-list `scripts/lean/allow_axioms_conway.txt`) |
| [lean/iit-lean-escalier.md](lean/iit-lean-escalier.md) | Note de conception de l'escalier du lake `iit_lean` — inventaire, escalier 3 marches, capstone, modules non exposés (Epic #16781, sous-grain #20414) |
| [lean/mimo-converse-cartography.md](lean/mimo-converse-cartography.md) | Cartographie converse MIMO (#11152) — correspondance brique → source, mesurée le 2026-08-16 sur le Mathlib et le SLT du manifest `mimo_lean` courant |
| [lean/cross-lake-duplicates-triage.md](lean/cross-lake-duplicates-triage.md) | Triage des 14 paires de l'organe de doublons entre lacs (T0 de #24183) — 1 doublon réel GT (Arrow), 1 helper analytique dupliqué hors GameTheory (`one_sub_pow_le_exp`, #24273), 12 homonymes ou doubles formalismes (Sen requalifié homonyme apparenté, mesure T1 #24193) ; vérifié déclaration par déclaration le 2026-11-02 |
| [lean/junctions-scan-po-2026.md](lean/junctions-scan-po-2026.md) | Scan des jonctions NTFS Mathlib sur `myia-po-2026` (2026-09-01) — #13962, enfant de #4362 (mutualisation du cluster) |
| [lean/cluster-junctions-c857.md → transients/2026-09-02-…](transients/2026-09-02-cluster-junctions-c857.md) | Scan de mutualisation Mathlib à l'échelle du cluster (c.857, po-2024, 2026-09-02) — pendant du précédent, vue multi-machines |
| [lean/alexander-strategy/c652-reidemeister-invariance.md](lean/alexander-strategy/c652-reidemeister-invariance.md) | Stratégie de preuve — invariance de Reidemeister de alexanderPolynomialSigned |
| [lean/approval-core-bgp2026-design.md](lean/approval-core-bgp2026-design.md) | Cadrage — Core d'approbation |
| [lean/discrepancy-as-negative-control.md](lean/discrepancy-as-negative-control.md) | Discrepancy_lean comme contrôle négatif d'allégation de strate-advance |
| [lean/junctions-scan-po-2023.md](lean/junctions-scan-po-2023.md) | Scan NTFS junctions Mathlib — myia-po-2023 |
| [lean/junctions-scan-po-2024.md](lean/junctions-scan-po-2024.md) | Junctions Mathlib — scan po-2024 : 22 jonctions vivantes vers un store VIDE |
| [lean/junctions-scan-po-2027-CoursIA2.md](lean/junctions-scan-po-2027-CoursIA2.md) | Mathlib NTFS Junctions — Scan po-2027 |
| [lean/junctions-scan-po-2027.md](lean/junctions-scan-po-2027.md) | Junctions Mathlib — scan po-2027 |
| [lean/junctions-apply-po-2027-c1731.md](lean/junctions-apply-po-2027-c1731.md) | Apply V5 Mathlib NTFS junctions po-2027 (c.1731) — donneur knot_lean, 7 PERIMEE re-pointées vers db584cd6, anti-régression `distinct_code_sorry` 12→12 |
| [lean/junctions-apply-po-2028-c4362.md](lean/junctions-apply-po-2028-c4362.md) | Apply Mathlib WSL po-2028 (2026-10-31) — trois checkouts `db584cd6` remplacés par des symlinks vers le magasin `perc19494`, rollback en poubelle, et la mesure qui corrige le surcompte « 8 physiques » du bloc précédent. See #4362 |
| [lean/junctions-apply-po-2024-c4362.md](lean/junctions-apply-po-2024-c4362.md) | Apply mutualisation Mathlib po-2024 (2026-11-21) — 24 symlinks WSL + 2 junctions NTFS vers les 3 magasins donateurs, rollback intégral en poubelle, purge différée. See #4362 |
| [lean/junctions-verify-po-2027-c4362.md](lean/junctions-verify-po-2027-c4362.md) | Vérification build du groupe de jonctions `db584cd6` (po-2027, runs 1-7) — diagnostic ressources (palier LAKE_JOBS 20→1), KNOTS OOM même à un worker, suite #21319. See #4362 |
| [lean/knot-4.33-investigation.md](lean/knot-4.33-investigation.md) | Lean 4 — knot_lean 4.33.0 bloquée par synthèse Decidable |
| [lean/l750-pivot-scope-discipline.md](lean/l750-pivot-scope-discipline.md) | L750 ★★ — Pivot Lean specialist, discipline de scope, remédiation OOM |
| [lean/life-components-schema.md](lean/life-components-schema.md) | Schéma de motifs et de réactions de Game of Life — tranches 1-4 de #15635 |
| [lean/origami-reconnaissance.md](lean/origami-reconnaissance.md) | Origami géométrie différentielle — Pli 1 reconnaissance |
| [lean/18430-volet-b-leandojo-v2-bench.md](lean/18430-volet-b-leandojo-v2-bench.md) | Volet B #18430 — banc comparatif LeanDojo-v2 (Pantograph) vs harnais maison, rung 52 CONWAY, écarts de protocole mesurés |
| [lean/darksnail/pli1-2-occlusion-triad-verif.md](lean/darksnail/pli1-2-occlusion-triad-verif.md) | Pli 1.2 — vérification first-hand d'OcclusionTriad.lean (verdict INSUFFICISANT, #21310) |
| [lean/darksnail/build-evidence-2026-10-31/README.md](lean/darksnail/build-evidence-2026-10-31/README.md) | Artefacts de build Lean DarkSnail du 2026-10-31 — rend le verdict de vérification **rejouable par un tiers** (requête Lean, réponse, sortie de build, épinglage d'environnement) |

> Note : `lean/stable_marriage_intractable_diagnosis.md` a été déplacé vers [archive/lean-intractable-diagnosis/stable-marriage.md](archive/lean-intractable-diagnosis/stable-marriage.md) (archivé c.696).

## Probabilités (docs/probas/)

Index de découvrabilité pour la série Probabilités (`MyIA.AI.Notebooks/Probas/`) — symétrique des sections Lean et GenAI. **Index du sous-répertoire :** [probas/README.md](probas/README.md) — point d'entrée qui regroupe les références déportées (portage Infer.NET → Python, attribution MBML, piliers SOTA, prérequis kernel, pièges). Établi par po-2027 (#18671) en cycle du 2026-10-01.

| Fichier | Description |
|---------|-------------|
| [reference/probas-history.md](reference/probas-history.md) | **Référence pérenne** du portage Infer.NET → Python (`Probas/`) — périmètre intentionnel (combien de carnets, quelle bibliothèque pour quel concept) + recommandation PyMC/NumPyro/pgmpy/hmmlearn/Pyro. Source canonique issue #297. Le mapping d'API ligne-à-ligne y est explicitement marqué *périssable* (poison si non re-testé). |
| [reference/mbml-source-attribution.md](reference/mbml-source-attribution.md) | Attribution de source MBML/Infer.NET — table de correspondance carnet ↔ source canonique pour la série Probas/ (36 carnets Infer + PyMC + 2 racine vs *MBML Book* Herbrich + TrueSkill 2007 + WinBUGS/JAGS). Établie audit distillation #8081 (c.803, 2026-07-23). Les 4 sous-items de backfill/archivage extraits en issues filles #8702-#8705. Réqualification #7422 (déplacement audit/ → reference/, retrait des verdicts/décisions de cycle). |

> Note : `mbml-source-attribution.md` figure ici dans la section Probabilités ; une copie Lean existait par inertie historique (placement initial c.803), retirée par ce déplacement. Ne pas réintroduire la copie Lean.

## ICT (docs/ict/)

Documentation de cadrage et de synthèse de la série ICT (strate 7) — tous **grade C-documentaire** (positionnement/consolidation/cartographie, aucun résultat démontré). Index thématique et parcours suggéré dans [`ict/README.md`](ict/README.md). Epic umbrella [#4588](https://github.com/jsboige/CoursIA/issues/4588), méta-proxy [#7395](https://github.com/jsboige/CoursIA/issues/7395).

Suivi d'origine, par livrable : grille des trois régimes de lecture #7399 · matrice canonique de dissociations #7734 · pivot N2 « trajectoires de représentations » #7396 · généalogie backward de `p̂` #7735. Le suivi complet de l'arc IIT → ICT est pérenne dans [reference/iit-ict-transition.md](reference/iit-ict-transition.md).

| Fichier | Rôle |
|---------|------|
| [ict/README.md](ict/README.md) | **Index** — cartographie des 10 docs par mode (vertical / horizontal / méta) + parcours suggéré |
| [ict/palier10-ict15-note-de-conception.md](ict/palier10-ict15-note-de-conception.md) | Note de conception du palier 10 (famille ICT-15, capstone Φ/F/K, obstruction et recollement) — cadrage arbitré et décision du 11/10, portée par la PR de déplacement #20298 |
| [ict/palier21-argumentation-note-de-conception.md](ict/palier21-argumentation-note-de-conception.md) | Note de conception du palier 21 (capstone strate 6 argumentation — chaîne des cinq maillons, cinq questions organ-first, corpus Argumentum sous licence, gate re-découpé) — feu vert Phase 2 #23777 (31/10) |
| [ict/synthese-invariants-dissociations-obstructions.md](ict/synthese-invariants-dissociations-obstructions.md) | Fils 1–3 : trois régimes de lecture (invariants / dissociations / obstructions) |
| [ict/genealogy-representation-interne.md](ict/genealogy-representation-interne.md) | 4e fil : généalogie de `p̂` (représentation interne, ICT-10 → ICT-17) |
| [ict/dissolution-scalaires.md](ict/dissolution-scalaires.md) | 5e fil : dissolution successive des scalaires Φ / F / K |
| [ict/strate7-boussole-myth.md](ict/strate7-boussole-myth.md) | 6e fil : boussole narrative de la strate 7 |
| [ict/strate7-cadres-libres.md](ict/strate7-cadres-libres.md) | Jambe D1 : formalisme (variables libres, jeu évolutif `G_t`) |
| [ict/jambe-c4-propagation.md](ict/jambe-c4-propagation.md) | Jambe C4 : grammaire de propagation & seuil de bascule `(π, W, causalité)` |
| [ict/cadrage-trajectoires-representations.md](ict/cadrage-trajectoires-representations.md) | Pivot N2 : états → représentations |
| [ict/tresse-cartographie.md](ict/tresse-cartographie.md) | Cartographie horizontale : la tresse (Thom / Grothendieck / Schmidhuber / Friston) |
| [ict/dissociations-matrix.md](ict/dissociations-matrix.md) | Matrice de dissociations 4-objets `(s, q, π, W)` |
| [ict/d1-c4-rencontre-meta.md](ict/d1-c4-rencontre-meta.md) | Méta-cadrage : rencontre D1 ↔ C4 (le formel et l'opérationnel) |
| [ict/dalrymple-2024-gs-ai-distillation.md](ict/dalrymple-2024-gs-ai-distillation.md) | Distillation CB2 — Dalrymple et al. 2024, "Towards Guaranteed Safe AI" |
| [ict/ganado-2026-salvinorin-kor-distillation.md](ict/ganado-2026-salvinorin-kor-distillation.md) | Distillation (#35630) — Ganado et al. 2026, « Opioid Receptors in Psychedelia » : revue neuropharmacologique du salvinorin A (KOR direct) face aux psychédéliques classiques (5-HT2A), **aucune donnée MEG/EEG propre** et 0 occurrence des 11 méthodes de #20463 — comptes mesurés sur le PDF archivé, écarts de fréquence avec l'extraction HTML de l'issue explicités ; note de lecture **LIGHT** rattachée à #20463, sans carnet |
| [ict/hoffman-interface-distillation-case12.md](ict/hoffman-interface-distillation-case12.md) | Case 12 — Hoffman interface theory : dissociation FBT émergente en toy 3-bit |
| [ict/hoffman-interface-distillation-case13.md](ict/hoffman-interface-distillation-case13.md) | Case 13 — Hoffman interface theory : toy N=16 RÉFUTE la mise à l'échelle monotone de la dissociation FBT |
| [ict/hoffman-interface-distillation-case14.md](ict/hoffman-interface-distillation-case14.md) | Case 14 — Hoffman interface theory : toy N=8, M=2, compression bit2 → NULL INSTRUMENTAL |
| [ict/hoffman-interface-distillation.md](ict/hoffman-interface-distillation.md) | Case 11 — Hoffman interface theory : toy falsifiable en 2-bit |
| [ict/ict12-valence-note-de-conception.md](ict/ict12-valence-note-de-conception.md) | Note de conception — tranche ICT-12 « Valence / Animats » : pourquoi le regroupement en `ICT-12/` suit l'escalier valence → animat, mouvement et validation |
| [ict/ict14-freenergy-note-de-conception.md](ict/ict14-freenergy-note-de-conception.md) | Note de conception du palier 09 (ICT-14) — déplacement de la famille ICT-14 en sous-série `ICT-Series/ICT-14-FreeEnergySurprise/` (#20298) |
| [ict/contrat-falsifiabilite-strate6.md](ict/contrat-falsifiabilite-strate6.md) | Contrat de falsifiabilité de la thèse unificatrice (strate 6) — promotion en doc durable du fil de #7291 : consigne les prédictions/bandes/verdicts, prend aucune décision de clôture (§ 8 → arbitrage ai-01 / user) |

### Pré-enregistrements, distillations et prototypes (docs/ict/)

Grade distinct des synthèses ci-dessus : ces documents sont **grade T-pré-enregistrement** (protocole scellé *avant* implémentation et *avant* mesure, ordre git vérifiable) ou grade C-prototype. Ils ne rapportent aucun résultat — c'est précisément leur fonction : rendre une prédiction falsifiable avant de la tester.

| Fichier | Rôle |
|---------|------|
| [ict/wheeler-reprises-pre-enregistrement.md](ict/wheeler-reprises-pre-enregistrement.md) | Proposition de protocole pour les reprises du jeu de Wheeler : témoins, limites et seuils encore non établis ; aucune mesure sur modèle autorisée à ce stade |
| [ict/argumentation-type-attaque-pre-enregistrement.md](ict/argumentation-type-attaque-pre-enregistrement.md) | Terrain 2 de #35130 — à graphe de Dung égal, le jugement d'un lecteur suit-il le type d'attaque ASPIC+ ? Fiche proposée avant toute lecture, gel prévu le 07/01 |
| [ict/meme-trace-autre-raison-pre-enregistrement.md](ict/meme-trace-autre-raison-pre-enregistrement.md) | Terrain 3 de #35130 — deux variantes d'un petit modèle jouent les mêmes coups : l'état interne annonce-t-il le suivant mieux que la partie ? Fiche proposée avant toute mesure, gel prévu le 07/01 |
| [ict/cech-discriminator-pre-enregistrement.md](ict/cech-discriminator-pre-enregistrement.md) | Discriminant nerf / H¹ pour ICT-15d — protocole verrouillé, suite de la micro-réserve Hermes sur #12248 |
| [ict/command-following-observers-pre-enregistrement.md](ict/command-following-observers-pre-enregistrement.md) | Observateurs du suivi de commande *covert* — protocole scellé avant écriture du jouet |
| [ict/threshold-alignment-pre-enregistrement.md](ict/threshold-alignment-pre-enregistrement.md) | Dissociation biais d'alignement / dérive précoce (Schurger 2012) — scellage v1, re-verrouillage v2 après pilote sur graine disjointe |
| [ict/strange-loop-irreducible-pre-enregistrement.md](ict/strange-loop-irreducible-pre-enregistrement.md) | Case 8b — le canal *self* irréductible |
| [ict/strange-loop-scalefree-pre-enregistrement.md](ict/strange-loop-scalefree-pre-enregistrement.md) | Case 8c — métrique de ré-adaptation sans échelle |
| [ict/bach-self-model-pre-enregistrement.md](ict/bach-self-model-pre-enregistrement.md) | Case 8d — self-model causal vs cache descriptif (H_b), ré-attribution option (c) Bach 2009 ; dette IIT-05 #12215 DOCUMENTÉE et OUVERTE (livre non archivé en GDrive) |
| [ict/inoculation-rl-experimental-conditions.md](ict/inoculation-rl-experimental-conditions.md) | Distillation des conditions expérimentales de l'*Inoculation Prompting* (Anthropic, arXiv 2511.18397) confrontée au protocole ICT-25 — source canonique citée et vérifiée en HTML |
| [ict/ict25-panel-persona-pre-enregistrement.md](ict/ict25-panel-persona-pre-enregistrement.md) | Panel persona ICT-25 — issues disqualifiantes D1-D4 écrites avant mesure, **contrôle de l'instrument EWS exécuté d'abord** (verdict : non informatif tel qu'implémenté), prérequis du gate 20 mesuré sur les artefacts committés (N-signal 0,228-0,266 vs I 0,159-0,178), et run pré-enregistré. Issue #26945 T1 |
| [ict/ict25a-run-instrumente.md](ict/ict25a-run-instrumente.md) | Run **instrumenté** du panel persona ICT-25 — le §5 du pré-enregistrement mesure que les runs existants ne portent ni checkpoint ni activation (`save_strategy="no"`, `output_dir` éphémère) ; ce document décrit l'instrumentation qui les produit (batterie fixe lue sur disque, racine d'artefacts persistante, couche et position déclarées, manifeste d'empreintes SHA-256) et l'ordre des étapes restantes, dont les deux dernières ne demandent pas de GPU. Issue #5105 |
| [ict/sondes-pre-enregistrement.md](ict/sondes-pre-enregistrement.md) | Passage des sondes (#35181) — un SAE appris sur le modèle de base lit-il encore son jumeau conversationnel ? Fiche scellée **avant** toute mesure : une seule taille (1,7 B — la plus petite où le modèle de base *et* sa version conversationnelle existent **et** où un SAE Qwen-Scope existe), trois mesures (fidélité de reconstruction, réponse connue d'avance par panneau de features, contrôle de relecture), les quatre témoins de #35130 instanciés un à un, cas cachés choisis par une autre lane, issues affaiblissantes A1-A4 écrites d'avance. Issue #35181 |
| [ict/sondes-resultats.md](ict/sondes-resultats.md) | Resultats mesures du passage des sondes (#35181) — la lecture des trois sondes sur les seuils scelles : M1 fidelite (FVU base 0,6855 -> jumeau 0,7104, ecart +0,0249 sous le seuil de +0,05 ; L0 mesure 50 ; temoins 1,0090 et 2,0429), M2 classement du panneau (rho 0,8072 au-dessus du maximum de la nulle a 1000 permutations, graine 0 : 0,3755 ; p = 0,0010 ; 61/62 concordances de signe ; le temoin lexical ne reproduit pas le classement, rho 0,1286), M3 controle de relecture (4/480 positions divergentes, 0,83 %, sous le seuil de 2 % ; temoin etranger 96/96) ; limites declarees : une seule taille, batterie connue, pas d'autres familles de modeles. Issue #35181 |
| [ict/strates-as-adjunctions-prototype.md](ict/strates-as-adjunctions-prototype.md) | Prototype **grade C** : les strates ICT comme adjonctions — conjecture du jalon 3 de #8182 (TOE ↔ conscience), explicitement non démontrée |
| [ict/butlin-indicators-pre-enregistrement.md](ict/butlin-indicators-pre-enregistrement.md) | Case 19 — le mot « using » de RPT-1 (Butlin et al. 2023) : protocole scellé avant écriture du banc, dissociation procédurale entre inspection structurelle et sonde causale |
| [ict/assembly-theory-pre-enregistrement.md](ict/assembly-theory-pre-enregistrement.md) | Case 20 — l'assembly index mesuré (Sharma et al. 2023) contre la lecture « compression LZ » (Abrahão et al. 2024) : solveur exact à deux implémentations, échelle périodique certifiée `ai = log2 n`, règle de décision scellée par pentes |
| [ict/stv-valence-symmetry-v2-pre-enregistrement.md](ict/stv-valence-symmetry-v2-pre-enregistrement.md) | Case 17bis — seconde opérationnalisation STV scellée avant le banc : observable d'entropie des classes de ratio du lock (correctif de l'aveuglement `CV` mesuré au case 17), drive découplé de la structure de verrouillage |
| [ict/vervaeke-insight-pre-enregistrement.md](ict/vervaeke-insight-pre-enregistrement.md) | Réalisation de pertinence (Jaeger, Riedl, Djedovic, Vervaeke, Walsh 2024, *Front Psychol* 15:1362658) — protocole scellé avant codage du module : engagement adverse, heuristiques antagonistes, re-commitment ; opérationnalisation déclarée grade C, thèse de non-formalisabilité de l'article non testée |
| [ict/solms-affect-pre-enregistrement.md](ict/solms-affect-pre-enregistrement.md) | Réalisation de pertinence — Solms & Friston 2018 (*Front Psychol* 9:2714) : l'affect comme forme élémentaire de la conscience, mécanisme homéostatique formalisé en énergie libre, localisation subcorticale ; dissociation level (affectif, subcortical) vs contents (corticaux) — protocole scellé avant écriture du banc, 5 prédictions (H1 subcortical vs null H0 readout cortical) |
| [ict/ict23-anticipation-pre-enregistrement.md](ict/ict23-anticipation-pre-enregistrement.md) | Tranche T2 #26945 — le banc ICT-23 anticipe-t-il la transition ? rampe vers le pli de la fronce (Wissel 1984, Scheffer et al. 2009), deux nuls préservant le spectre, hystérésis au retour ; scellage avant toute ligne de code (ordre git vérifiable), bornage « ne teste pas un LLM » |
| [ict/penrose-orch-or-pre-enregistrement.md](ict/penrose-orch-or-pre-enregistrement.md) | Case 24 — Penrose & Hameroff (Orch-OR, DP) : lois de régimes de la réduction objective (Fermi linéaire 2× vs blob quadratique √2) et effet dual τ/masquage lié par 1/(1+η) — protocole scellé v1 avant le banc, amendement v2 pré-exécution (géométrie blob), verdict SUPPORTED 8/8 |
| [ict/perceptronium-pre-enregistrement.md](ict/perceptronium-pre-enregistrement.md) | Case 27 — Tegmark 2015 *Consciousness as a State of Matter* : banc de dissociation quantitative du perceptronium scellé avant mesure (H1-H7, amendements A1-A3 pré-mesure dont le finding S''(0) = 0 exact) ; loi d'échelle 2^-4b réfutée (~2^-b mesuré, robuste sur 6 potentiels), identités exactes et plafond Φ = log(27/16)/log 8 confirmés |
| [ict/ruffini-c3-douleur-complexite-non-capturee-pre-enregistrement.md](ict/ruffini-c3-douleur-complexite-non-capturee-pre-enregistrement.md) | C3 de [#30657](https://github.com/jsboige/CoursIA/issues/30657)) — Ruffini 2007, arXiv:0704.1147 §2.2 : la douleur comme « modélisation qui échoue » (complexité non capturée) — protocole scellé **avant** la première ligne de code, deux contrôles joués **avant** le banc ; verdict **instrument non informatif**, trois causes mesurées |
| [ict/ruffini-c2-fleche-du-temps-compression-pre-enregistrement.md](ict/ruffini-c2-fleche-du-temps-compression-pre-enregistrement.md) | C2 de #30657 — la flèche du temps relue en compression : MDL total, profil du résidu et excès sur le jumeau réversibilisé, trois hypothèses et une table de verdict scellées avant la mesure |
| [ict/ruffini-c4-modele-le-plus-simple-pre-enregistrement.md](ict/ruffini-c4-modele-le-plus-simple-pre-enregistrement.md) | C4 de #30657 — le sujet « tend vers l'explication la plus simple » : quatre hypothèses MDL sur un banc à deux flux, prédictions, seuil de bruit et table de verdict scellés avant la mesure |
| [ict/ruffini-c5-regle-110-ag-compression-pre-enregistrement.md](ict/ruffini-c5-regle-110-ag-compression-pre-enregistrement.md) | C5 de [#30657](https://github.com/jsboige/CoursIA/issues/30657) — l'esquisse §1.6 de Ruffini (programmer la règle 110 par algorithme génétique, « ADN » de 100 à 150 bits) : protocole scellé **avant** le carnet `Complexity-08g` (substrat, quatre cibles, AG, instruments, six prédictions, table de verdict décidée avant mesure, clause de réfutation de l'issue reprise) ; verdict scellé mesuré : **non concluant**, lectures post-hoc déclarées comme telles |

## Curriculum (docs/curriculum/)

Guides pédagogiques et parcours d'apprentissage.

| Fichier | Description |
|---------|-------------|
| [curriculum/ia-classique.md](curriculum/ia-classique.md) | Parcours IA classique (recherche, CSP, Sudoku) |
| [curriculum/ia-symbolique.md](curriculum/ia-symbolique.md) | Parcours IA symbolique (Lean, Tweety, SemanticWeb, Planning) |
| [curriculum/recherche.md](curriculum/recherche.md) | Parcours recherche avancée (Infer.NET, Pyro, IIT, RL, GameTheory) |
| [curriculum/trading.md](curriculum/trading.md) | Parcours trading algorithmique (QuantConnect, ML, Probas) |
| [curriculum/prerequis.qmd](curriculum/prerequis.qmd) | **Carte des prérequis** — dépendances carnet → carnet dérivées de la taxonomie conceptuelle (`curriculum/taxonomy/*.json`, #24993). Page **générée** par `scripts/curriculum/generate_prereq_map.py`, rejouée par la CI de déploiement avant chaque rendu ; la couverture de chaque série y est mesurée contre l'inventaire réel du disque |
| [curriculum/genai.md](curriculum/genai.md) | Parcours GenAI multimodale (Image, Audio, Vidéo, Texte) |
| [curriculum/stage5_mamba_ssm.md](curriculum/stage5_mamba_ssm.md) | Note d'exploration Mamba/SSM pour le forecasting financier |
| [transients/2026-09-02-curriculum-inventory.md](transients/2026-09-02-curriculum-inventory.md) | Inventaire des embryons de parcours — Phase 0 de l'EPIC #13844. **Fichier de travail tenu à la main** (statut `MANUEL`, non régénéré) : recense ce qui existe déjà en germe avant d'écrire de nouveaux parcours |
| [curriculum/aima-walk-competences.md](curriculum/aima-walk-competences.md) | « Recherche et Corpus » au prisme des référentiels de compétences en IA — pilote #17982 |
| [curriculum/aima-walk.md](curriculum/aima-walk.md) | Recherche et Corpus (AIMA-inspired) — lire le dépôt comme un corpus de recherche |
| [curriculum/aima-mapping/README.md](curriculum/aima-mapping/README.md) | AIMA : tables des matières 3e et 4e en données (ancre PDF par ligne), correspondance section → phase → carnets → compétences, sections sans couverture, ce qui dépasse le livre, et écarts de découpage entre les deux éditions |
| [curriculum/genai-rush.md](curriculum/genai-rush.md) | Accéléré vers GenAI |
| [curriculum/symbolic-formalization.md](curriculum/symbolic-formalization.md) | IA Symbolique et Formalisation |
| [curriculum/grille-intuition-avant-formalisme.md](curriculum/grille-intuition-avant-formalisme.md) | Grille de rédaction « intuition avant formalisme » — cinq règles d'ouverture de carnet, ce que #15806 a établi et ce qu'elle y ajoute, pilote sur la série SolveursSMT/Z3 |
| [curriculum/taxonomy/README.md](curriculum/taxonomy/README.md) | Schéma de taxonomie pédagogique et tranches Compression + Probas (Infer) + GameTheory (cœur) + Search (Part1-Foundations) + Planners (cœur classique) + IIT (cœur) + Z3-Linq2Z3, avec export SKOS/OWL et validation globale `--all` |
| [curriculum/ia-hybride.md](curriculum/ia-hybride.md) | IA hybride — LLM + solveurs + vérificateurs (manuel, EPIC #13844) |
| [curriculum/ia-societe-responsabilite.md](curriculum/ia-societe-responsabilite.md) | Parcours IA, société et responsabilité — 16 étapes en 5 actes, des biais mesurés aux choix sociaux et à l'argumentation (EPIC #13844) |
| [curriculum/decideur.md](curriculum/decideur.md) | Le décideur face à un système d'IA — parcours en 16 étapes et 4 actes, du prix de l'information au coût de l'erreur, à la représentation et à la responsabilité du déploiement (pli P1 de l'EPIC #28136) |
| [curriculum/matching-rh.md](curriculum/matching-rh.md) | Matching RH et équité sous-groupes — parcours en 5 étapes sur les taux de sélection mesurés par le carnet d'accrétion `Matching-CV-01` (feuille P9 de l'EPIC #28136) |
| [curriculum/qualification/README.md](curriculum/qualification/README.md) | Qualification des carnets — échelle de difficulté et dimension recherche, séries pilotes qualifiées valeur par valeur (#24996) |
| [curriculum/manifeste-dependances.md](curriculum/manifeste-dependances.md) | Manifeste des dépendances du cursus par famille de noyau — verdict d'inclusion dans l'image CPU, motifs mesurés ou déclarés, conflits de versions, manifeste consolidé (généré par `scripts/notebook_tools/dependances/dependency_manifest.py`, #27544) |
| [curriculum/metriques-pre-enregistrees.md](curriculum/metriques-pre-enregistrees.md) | Métriques pré-enregistrées — compréhension des apprenants : définitions (rendu d'exercice, décrochage, avant/après), seuil d'effectif, format du rapport agrégé et contraintes mécaniques mesurées ; écrit avant la première cohorte mesurée (fille 2 de l'EPIC #31411, v1.0 datée du 17/12/2026) |

## Métadonnées notebooks (docs/notebook-metadata/)

Schémas canoniques de métadonnées par notebook : registre datasets (licence + checksum), matrice coût/ressource, et registre de revues éditoriales tierces. Consommés par `scripts/audit/check_*.py` et liés depuis `THIRD_PARTY_NOTICES.md`. Triage #7422 (c.839, po-2023 — slice `notebook-metadata/` non couverte par c.549/c.557/c.600/c.705/c.715/c.728n/c.728r/c.728s/c.734/c.728y+36/c.728y+37).

| Fichier | Verdict | Raison |
|---------|---------|--------|
| [notebook-metadata/DATASET_REGISTRY.md](notebook-metadata/DATASET_REGISTRY.md) | **KEEP** | Registre canonique datasets (une entrée par famille) avec licence + checksum SHA256 — alimenté par `scripts/audit/check_dataset_registry.py --audit` ; lié depuis [THIRD_PARTY_NOTICES.md §0](../THIRD_PARTY_NOTICES.md) (séparation licences code vs datasets). Issue #8055 tranche 2 (V0 pilote c.795) |
| [notebook-metadata/DATASET_CARD.md](notebook-metadata/DATASET_CARD.md) | **KEEP** | Template grade B-méthodologique pour dataset sensible (caractère synthétique + périmètre RGPD + procédure re-validation sur fork). Complète `DATASET_REGISTRY.md` avec une couche descriptive par dataset. Issue #8055 tranche 2 |
| [notebook-metadata/cost-matrix.md](notebook-metadata/cost-matrix.md) | **KEEP** | Schéma `cost:` frontmatter portable (api_usd_est / cpu_min / gpu_min / vram_gb / qc_cloud_required) — pilote V0 c.794, issue #8056. Consommé par `scripts/audit/check_cost_metadata.py` ; intégration audit sémantique #8052 — référence opérationnelle majeure |
| [notebook-metadata/EDITORIAL_REVIEW_CARD.md](notebook-metadata/EDITORIAL_REVIEW_CARD.md) | **KEEP** | Template canonique c.764 — copié/adapté par chaque reviewer pour ajouter une entrée à `editorial-review-registry.md`. 5 portées : typo / factual / pedagogie / substance / full (seules `factual`/`substance`/`full` permettent promotion `BETA → FINAL`, cf `docs/PARCOURS.md` §Axe 1) |
| [notebook-metadata/editorial-review-registry.md](notebook-metadata/editorial-review-registry.md) | **KEEP** | Pilote fondateur c.764 (phase 2 issue #8051 critère #4) — registre whitelist YAML curé manuellement des revues éditoriales tierces. Sans signal `editorial_reviewed_by` non-null dans ce registre, `classify_editorial()` n'émet jamais `FINAL` (entrées historiques rétrogradées par défaut, design anti-auto-promotion). Consommé par `scripts/audit/check_editorial_review.py` |
| [notebook-metadata/production-scope.md](notebook-metadata/production-scope.md) | **KEEP** | Dérivation **mécanique** v1 du périmètre PRODUCTION (Epic #11259, tâches T1 + T1b) : quels notebooks du dépôt sont du matériel de production, par un critère reproductible plutôt que par jugement au cas par cas. 25 Ko — la pièce de référence quand une règle dit « sur les notebooks de production » |
| [notebook-metadata/pedagogical-roles-registry.md](notebook-metadata/pedagogical-roles-registry.md) | Registre des rôles pédagogiques — pedagogical_role |

## Lecture transversale

| Fichier | Description |
|---------|-------------|
| [cadrage/README.md](cadrage/README.md) | Index des documents épistémiques de cadrage — un document par communauté interlocutrice (Leiden/SAIR, *Magnifica Humanitas*, Singapore Consensus, AIMA ; clé de lecture grothendieckienne), chaque texte rattaché daté, la veille explicite. Renvoi unique #17525 : les documents ne sont plus listés ici un par un |

## Internationalisation & Traduction (docs/i18n/, docs/translation/)

Infrastructure de synchronisation et moteur de traduction du dépôt (EPIC #4957, #6949, parent #1650).

| Fichier | Description |
|---------|-------------|
| [i18n/CSV-by-series-design.md](i18n/CSV-by-series-design.md) | Design doc infra CSV-by-series (EPIC #4957 Phase 1) |
| [translation-engine.md](translation-engine.md) | Présentation publique du moteur de traduction (T1/T2/T3, langues cibles, verrous, fournisseur Anthropic et traitement par lot) — #34358, #35372 |
| [translation/argumentum-fork-mapping.md](translation/argumentum-fork-mapping.md) | Référence pérenne couche T3 (moteur `translate_csv.py`, #6949/#6976) |
| [translation/epic-4957-status.md](translation/epic-4957-status.md) | Référence pérenne — état de clôture Phase 1 infra traduction (#4957 → #1650), continuation Phase 2 |
| [transients/2026-08-06-translations-root-diagnostic.md](transients/2026-08-06-translations-root-diagnostic.md) | Diagnostic du répertoire `translations/` à la racine : état des lieux et options de disposition. **Doc-only, sans action destructive** — le diagnostic est écrit et arbitrable avant qu'une ligne ne soit supprimée |
| [translation/translation-override-protocol.md](translation/translation-override-protocol.md) | Voie normale du double-clé `translation-override` : quand resynchroniser un CSV par `T1 --update`, à qui le demander, motif type. Transpose l'arbitrage ai-01 du dispatch `c2760` (#20232) |
| [reference/localized-repos-generation-plan.md](reference/localized-repos-generation-plan.md) | Plan de génération des dépôts localisés `CoursIA-<lang>` (Epic #29530) : arborescence cible, copié / rendu / exclu, sens aller et retour, règle de conflit, état mesuré du corpus, décisions ouvertes |

## Recherche (docs/research/)

Documents de recherche durables fondant les EPICs de R&D (grade A-recherche). Distinct de `archive/research/` (recherche close/archivée) — ici vit la recherche active.

| Fichier | Description |
|---------|-------------|
| [research/yang-mills-openai-20261028-analyse.md](research/yang-mills-openai-20261028-analyse.md) | Cartographie sourcée de la soumission formelle `yang-mills-group/OpenAI-YM-20261028` (Apache-2.0, `main` @ 2026-11-05) issue #25826 — ce qui est formalisé et où (`fichier:ligne`), ce qui est **hors périmètre** (gap de masse, unicité de la prescription : ce n'est pas le problème Clay), et l'obstacle assumé (compilation Lean non rejouée localement). Outil de relecture rejouable : `scripts/ym_openai_20261028/inventory.py` (9 contrôles, aucun Lean requis) |
| [research/cartier-miller-p0-cartography.md](research/cartier-miller-p0-cartography.md) | Cartographie énoncés ↔ code de la distillation Cartier-Miller (#19452, modèle #17845). Brique P0 = lecture intégrale + pin du dépôt externe (`bbrhuft/Cartier-Miller-...` @ `37a9b72`). P1+ explicitement hors scope. Statut auteur « unrefereed draft, AI-assisted » auto-déclaré. |
| [research/fallacy-detection-survey.md](research/fallacy-detection-survey.md) | Survey SOTA détection de sophismes + argument mining, fondant l'EPIC #10355 (Phase 1 livrable 1). 10 sources primaires (Logic/LogicClimate, MAFALDA 23 classes, IBM-Rank-30k, AraucariaDB), constat clé : taxonomie Argumentum 1408/8 familles écrase les datasets académiques 13-23 → mapping d'étiquettes = livrable de recherche à part entière |
| [transients/2026-10-23-17578-hard-distractors-measurement.md](transients/2026-10-23-17578-hard-distractors-measurement.md) | Mesure deux-taux du contrôle aller-retour du choix de distracteurs (#17578, PR #22220) — même échantillon (`--split val --limit 40 --votes 3 --seed 7`) confronté au contrôle aléatoire propre vs distracteurs difficiles, répondant au point 2 de la revue amont (c.6327388489) |
| [research/quant-prose-residual-machine-dep.md](research/quant-prose-residual-machine-dep.md) | Inventaire résiduel des timings machine-dépendants cités en prose (#10158) — scan `check_machine_dep_timing.py --all` sur l'arbre des notebooks du dépôt. Recense ce qui reste après passage de l'organe, pour que le résidu soit une liste et non une impression |
| [research/c1111-hoel-pearl-ict32-verdict.md](research/c1111-hoel-pearl-ict32-verdict.md) | Verdict de la confrontation Hoel/Pearl sur ICT-32 (c.1111, #19508, P6 #16620) : **ne tient pas** — substrat B3/S23 déterministe ($P(Y\mid X) = \delta$ distribution delta) → coïncidence triviale des deux lectures, DAG non-trivial absent ; ICT-33 (random soups, $\det = 0.334$) est le substrat où la confrontation redevient non-triviale |
| [research/schwartz-andrews-shapiro-nber-w35782-veille.md](research/schwartz-andrews-shapiro-nber-w35782-veille.md) | Note de veille sur le working paper NBER 35782 (Schwartz, Andrews et Shapiro, septembre 2026 ; veine V4 de #20428) — un flux de travail à base de LLM reproduit, améliore et étend des articles d'économie depuis leur package de réplication : 4 452 packages de cinq revues, 11,2 % intégralement reproduits, 963 articles dont une estimation change de plus de 100 % quand on retire une observation. Chiffre par chiffre avec sa section, statut de la source (non évalué par les pairs, travail en cours), dépôt public `MetaEconomics/AIDataEditorWorkflow` (MIT) mesuré, résonances avec le dépôt vérifiées par chemin. Aucun carnet ouvert |
| [research/thurston-1982-questions-verdicts.md](research/thurston-1982-questions-verdicts.md) | Inventaire verdict par verdict des questions de Thurston (1982) (Bull. AMS 6(3), #29238, pli 7 de l'EPIC #20404) : pour chaque question, la page de la copie archivée du gisement, le verdict — établi hors du dépôt, établi dans le dépôt, calculable en un carnet, hors de portée — et son fondement ; deux questions établies hors du dépôt, une établie dans le dépôt (KNOTS-04), deux calculables (le carnet KNOTS-08 est désigné), le reste hors de portée faute de source archivée |
| [research/cartier-miller-p1-plus-scoping.md](research/cartier-miller-p1-plus-scoping.md) | Scoping P1+ ground truth 92 du dépôt bbrhuft/Cartier-Miller-evaluation-of-genus-one-coefficient-sums au pin `37a9b72` (#19452). Cible 92 premiers admissibles `range(7, 500) ∩ is_prime`, architecture pipeline 3-archi (Cornacchia/Schoof/BSGS/Harvey C++), RÈGLE F NTL/Sage RECOVERABLE-MACHINE po-2027/ai-01, plan 4 phases ~80 min. c.1100 (1ère rédaction, §1 erronée corrigée) |
| [research/cartier-miller-p1-plus-results.md](research/cartier-miller-p1-plus-results.md) | Résultats P1+ ground truth 92 (Python-only slice, #19452) — vendoring verbatim `pilot.py` + `elliptic_prefix.py` (SPDX GPL-2.0-or-later), 4/4 critères PASS (92 / 10809 stopping indices / 2130 exact_binomial_checks / 43 quarter_cross_checks subset of 328 upstream), 0 désaccord inter-backends Python sur 100% des 10809 stopping indices. c.1101 |
| [research/cartier-miller-p1-cpp.md](research/cartier-miller-p1-cpp.md) | Cartier-Miller P1 ancrage amont C++ (EPIC #19452) — table d'ancres (algorithme amont au pin `37a9b72` → `fichier:ligne` → reconstruction Python/C# CoursIA → vérification), pureté des fichiers upstream, I/O cantonnée à harvey_adapter.cpp. |
| [research/cartier-miller-p1-elliptic-prefix.md](research/cartier-miller-p1-elliptic-prefix.md) | Lecture ligne-par-ligne de elliptic_prefix.py (P1 elliptic curve Cartier-Miller, EPIC #19452) — composante Schoof+BSGS quarter-point, stdlib only, 8 composants documentés. Suite #19487 (P0 cartography). |
| [research/cartier-miller-p1-pilot.md](research/cartier-miller-p1-pilot.md) | Lecture ligne-par-ligne de pilot.py (P1 elliptic curve Cartier-Miller, EPIC #19452) — orchestration, hash, per-call math, validation cross-prime 7 premiers, garde flush-après-chaque-prime. Suite PRs #19487 / #19488. |
| [research/cartier-miller-p1-point-count.md](research/cartier-miller-p1-point-count.md) | Lecture ligne-par-ligne de `point_count.py` (P1 Schoof + BSGS, EPIC #19452) — stdlib only, 0 import, 9 composants documentés. Suite des PRs #19487 (P0 cartography), #19488 (P1 elliptic_prefix), #19493 (P1 pilot). |
| [research/cartier-miller-p1-integration.md](research/cartier-miller-p1-integration.md) | Cross-check 4 backends de la P1 Cartier-Miller (EPIC #19452) : elliptic_prefix + pilot + point_count + C++ pseudocode, confrontation littérale aux `output.json` du pin reproductible `37a9b72`. P1+ à venir (P2 Lean Mathlib, P3+ multi-cycle) |
| [research/cartier-miller-p2-mathlib-survey.md](research/cartier-miller-p2-mathlib-survey.md) | Enquête d'organes Mathlib 4 et arbitrage des candidats de formalisation pour la P2 Cartier-Miller (EPIC #19452) — couverture des trois piliers du papier (courbes elliptiques, Frobenius, opérateur de Cartier) mesurée sur le **contenu commit** du Mathlib vendé (`git grep … HEAD -- Mathlib/`, citations `file:line`), les fichiers working-tree étant purgés pour cause de crise disque. Verdict d'arbitrage et garde de portée : le papier reste un draft non relu, la validation numérique est une corroboration et non une preuve |
| [research/cartier-miller-p3-quarter-point-oracle.md](research/cartier-miller-p3-quarter-point-oracle.md) | Oracle numérique P3 Cartier-Miller (EPIC #19452) — les identités quarter-point (32)–(36) du manuscrit confrontées à l'exécution des récurrences vendoriées sur les 92 premiers du ground truth : 43 187 vérifications, 0 désaccord, cas chiffré p=97 reproduit depuis le PDF archivé, 2 mutations réfutées. Le vérificateur indépendant désigné de la brique Lean P3 à venir, jamais sa preuve. |
| [research/cartier-miller-p4-trace-identification.md](research/cartier-miller-p4-trace-identification.md) | Oracle numérique P4 Cartier-Miller (EPIC #19452) — identification de la trace de Frobenius de la courbe de j = 1728 : trace recalculée par deux méthodes indépendantes (comptage de points, somme de caractères), sans Cornacchia ; (37) exhibé 43/43, trace = 2u 43/43 ; **la phrase de prose du manuscrit (« the unique even integer in the Hasse interval with residue a_n ») est réfutée sur 35 des 43 premiers**, y compris à p = 97, et l'équivalence mesurée « phrase vraie ssi 8^n = 1 (mod p) » est vérifiée premier par premier ; énoncé corrigé (trace = représentant de Hasse de C(2n,n)) vert 43/43 ; 4 contrôles négatifs divergents. Vérificateur indépendant de la brique Lean à venir, jamais sa preuve. |
| [research/percolation-03-critique-scoping.md](research/percolation-03-critique-scoping.md) | Scoping du carnet `Percolation-03-Critique-Python.ipynb` (palier 3 *finite-size scaling*) — plan 4 phases ~70 min wall-clock, ~700 l. carnet + 250 l. rapport, 640 simulations `L × p × seeds`. Suite directe de #19494. c.1103 |
| [research/slide-agents-marptoslidev-scoping.md](research/slide-agents-marptoslidev-scoping.md) | Scoping Marp→Slidev pour les agents de slides (c.1110, #19578) — inventaire firsthand (12 Marp coexistants avec 18 Slidev, configs et outils legacy), diagnostic des fronts communs (format Marp, PNG rendering mort-né, sk-agent vision périmé), 4 voies arbitrées (réécrire/fusionner/retirer/legacy), recommandation voie 1 (réécrire pour Slidev, 3 raisons mesurées). **Statut post-#21318 (2026-10-19) : voie 1 retenue et exécutée — 11 sources Marp retirées, 1 conservée en `_archive/`, config + outils Marp retirés.** |
| [research/percolation-03-critique-results.md](research/percolation-03-critique-results.md) | Résultats d'exécution du palier 03 critique Percolation (#19494, c.1104) — mesure des exposants critiques (`β/ν`, `τ'`, `p_c(L) → 1/2`) par sweep `L × p × seeds` sur `networkx`. Verdict : tendances conformes mais convergence asymptotique non atteinte, corrections d'échelle finie dominantes. |
| [research/percolation-03b-critique-results.md](research/percolation-03b-critique-results.md) | Extension du palier 03 aux tailles `L ∈ {128, 256}` (#19494, c.1105) — vérifie la convergence asymptotique `β/ν → 5/48` et `τ' → 187/91`. Verdict : `β/ν` compatible avec la cible corrigée dès 6 points, `τ'` encore biaisé par le bulk. |
| [research/percolation-03c-critique-results.md](research/percolation-03c-critique-results.md) | Extension du palier 03 à `L = 512` (#19494, c.1106) — pousse le sweep au plus grand réseau du plan. Verdict : `β/ν` mesuré dans la barre de la cible corrigée `5/48` ; `τ'` reste biaisé par le bulk. |
| [research/percolation-04-sharpness-scoping.md](research/percolation-04-sharpness-scoping.md) | Mémo de cadrage du palier 04 sharpness (#19494, c.1107) — mesure de la vitesse de disparition du géant en régime supercritique au regard du théorème de Diskin–Easo–Radhakrishnan–Sudakov–Tassion (arXiv:2603.03257). Définit l'architecture du sweep et les critères d'acceptation du palier. |
| [research/percolation-04-sharpness-results.md](research/percolation-04-sharpness-results.md) | Résultats du palier 04 sharpness (#19494, c.1108, corrigés le 23/12/2026) — queue des amas finis `P(n ≤ |C_o| < ∞)` sur tores supercritiques. La décroissance en `exp(-α·√n)` du théorème est visible dès `L ≤ 512`, et le taux `α` s'annule au seuil avec un exposant compatible avec 91/72. La première version mesurait `P(|C_o| ≥ n)`, amas géant compris, et concluait à tort que le palier n'était pas mesurable. |
| [research/cooperation-llm-16h-protocole.md](research/cooperation-llm-16h-protocole.md) | Mémo de gel du protocole `GameTheory-16h` (coopération LLM sur IPD, #20884, carnet livré par #21021) — ce qui est figé avant le premier appel d'agent (payoffs, 4 hétérogénéités, seeds `{0,1,7,42,99}`, seuils H0/H1, modèle nul, contrôle négatif), les chiffres tels que les sorties du carnet les portent, et **ce qu'ils ne disent pas** (proxy scripté ⇒ les 1,0000 sont un point fixe trivial). c.2344 |
| [research/pan2-world-model-analyse.md](research/pan2-world-model-analyse.md) | Distillation sourcée de la **technique** PAN 2 (IFM/MBZUAI, arXiv 2507.05169 *Critique of World Model*) : thèse « le modèle du monde est un simulateur de possibilités actionnables », les 5 dimensions de design, l'architecture **GLP** (bottleneck génératif + backbone LLM + prédicteur de next-embedding par diffusion) et son instanciation PAN (encodeur / monde / décodeur, factorisation $p_{PAN}=p_h\,p_f\,p_g$ — le décodeur $g$ absent de JEPA ferme la boucle), faits firsthand de la model card (29 B MMDiT, vLLM). Outil rejouable [`scripts/genai/pan2/world_model_formalism.py`](../scripts/genai/pan2/world_model_formalism.py) (CPU, `--check` 7/7). #25846. Le « carnet sur la technique » est planifié (issue #26151, lane myia-po-2027:CoursIA-2). |
| [research/qui-peut-changer-le-jeu-note-de-conception.md](research/qui-peut-changer-le-jeu-note-de-conception.md) | Note de conception « Qui peut changer le jeu, et qui en paie le prix ? » (#27437) : quatre rôles séparés (auteur de la règle, décideur, bénéficiaire, porteur du coût), carte d'emprunt dans les séries GameTheory/Métajeux/Dynamics/SocialChoice, et trois expériences falsifiables. Deux calculs de référence importables la fixent : [oracle_paquets.py](../MyIA.AI.Notebooks/GameTheory/examples/oracle_paquets.py) (vote à la carte contre vote sur paquets) et [oracle_derivation.py](../MyIA.AI.Notebooks/GameTheory/examples/oracle_derivation.py) (retouche du classement de l'autre sur les 576 jeux 2×2 ordinaux, lectures R/I, seuils de dérivation). #27437. |
| [research/nagisanzenin-nagi-quant-analyse.md](research/nagisanzenin-nagi-quant-analyse.md) | Rejeu indépendant des 24 piliers Lean 4 du dépôt `nagisanzenin/nagi-quant` (issue #35632, HEAD `702c1c15`) : compilation ici sous Lean 4.37.1 épinglé — le commit des receipts amont, sur une autre plateforme —, 318 commandes `#print axioms` lues par le parseur natif du dépôt, 107 déclarations sans axiome, 211 sur les trois axiomes standard du noyau, 0 écart avec les 24 receipts ; les deux réserves de l'issue relues à ce HEAD, et ce que ces preuves établissent ou non (objets définis dans chaque pilier, sans `import`). Organe de rejeu [`scripts/research/nagi_quant_lean_replay.py`](../scripts/research/nagi_quant_lean_replay.py), sans lake, avec ses témoins négatifs. |

| [research/sudoku-frontiere-inference-pre-enregistrement.md](research/sudoku-frontiere-inference-pre-enregistrement.md) | Pré-enregistrement scellé avant tout code de mesure — la prédiction du mainteneur (les derniers gestes d'inférence pure des sudokus de niveau ≥ 13 sont plus lourds, et cela se lit dans la topologie des états) opérationnalisée en 4 hypothèses et une lecture topologique exploratoire, règle de décision fixée, trois objets séparés (catalogue sourcé, couverture mesurée, arrêts résiduels), jambe L0 non satisfaite (échelle des 15 niveaux non sourcée, aucun corpus étiqueté), solveur exact employé seulement comme oracle. #27214, Epic #26242 ; instrument `MyIA.AI.Notebooks/Sudoku/scripts/path_profile.py`. |
| [research/sudoku-frontiere-inference-v2-protocole.md](research/sudoku-frontiere-inference-v2-protocole.md) | Version 2 du protocole de la frontière de l'inférence pure (#27214) — appliquée par le repli que le protocole scellé prévoit lui-même (§6.1) : l'échelle des quinze niveaux n'étant pas dans le dépôt, l'étude porte sur une **échelle opérationnelle** (effort de recherche mesuré, l'instrument qui calibre déjà les paliers du corpus certifié), avec strates définies par l'échelle, manifeste des grilles étiquetées committé avant l'exécution, règle de décision reprise sans changement et analyse de sensibilité sur le seuil. #27214, Epic #26242 ; instrument `MyIA.AI.Notebooks/Sudoku/scripts/frontier_v2.py`. |
| [research/sudoku-frontiere-inference-v2-resultats.md](research/sudoku-frontiere-inference-v2-resultats.md) | Résultat de l'étude v2 sur les 186 grilles des six corpus du dépôt, triées par effort mesuré — verdict primaire **NON CONCLUANTE** (médiane `rank_last` 9,0 contre 5,0, écart 4,0 dans le sens prédit, mais p = 0,62), secondaires sans signal après Holm, lecture topologique `tangle` exploratoire (p = 0,08), porte de faisabilité franchie (62 grilles de la strate haute résolues avec geste final) et 26 arrêts résiduels nommés. Ce n'est pas un test des niveaux 13 à 15 : l'échelle des quinze niveaux n'est pas dans le dépôt. #27214, Epic #26242. |
| [research/kniazev-fijalkow-sudoku-modele-monde-analyse.md](research/kniazev-fijalkow-sudoku-modele-monde-analyse.md) | Distillation sourcée de Kniazev et Fijalkow (NeurIPS 2026, OpenReview `8RPfEpnyrk`, contribution du mainteneur sur #27214) : un transformer entraîné sur des traces où ne figurent que deux règles humaines plus la recherche représente l'état de contrainte par sous-structure (sondes 1,0 aux couches 4–6) et non par case (0,572), avec un circuit de 91 neurones pour le naked single. Limites mesurées : aucune stratification par difficulté, un seul circuit identifié, architecture unique. Apport au volet 3 : le langage de recettes du dépôt est au même niveau que l'état représenté, la v2 scellée peut pré-enregistrer des sondes par technique |
## Captures de rendu (docs/captures/)

Preuves visuelles attachées à un chantier : elles ne vivent pas dans `transients/` parce qu'elles portent les images elles-mêmes (captures au canvas du scanner — 980×552 par défaut — et planches de comparaison), pas un compte rendu.

| Fichier | Description |
|---------|-------------|
| [captures/22286/README.md](captures/22286/README.md) | Preuve de rendu des classes `dense-list` / `xl-dense` / `img-fit` sur les decks 02, 06, S3 et S8 (#22286) — sélection par le DOM rendu, capture au canvas du scanner (980×552), comparaison à l'original PPTX par titre, scan de composition |
| [captures/24171/README.md](captures/24171/README.md) | Premier relevé de rendu du lot L2 sous forme **opposable** (#24171, EPIC #11508) — le relevé est archivé comme artefact versionné (hash de chaque image mesurée, empreinte de la machine) et non comme un compteur rejoué ; mesure du deck `06-apprentissage` (124 diapositives rendues) et **deux contraintes d'export mesurées** que la documentation du dépôt ne portait pas (`--range` obligatoire, `--output` effacé à chaque invocation) |
| [captures/24171-point3/README.md](captures/24171-point3/README.md) | Relevé de composition **après correction** du deck `06-apprentissage` (point 3 de #24171) — 7 diapositives corrigées, 0 élément hors canvas sur 124, marges sous canvas mesurées, et le résidu à douze diapositives que la compression ne peut plus lever |
| [captures/27751/README.md](captures/27751/README.md) | Preuve **visuelle** de la correction CSS qui retire le cadre vide de 150 px des vignettes de listing sans image (#10921, PR #27751) — deux copies du même site rendu servies en HTTP (avant/après), captures navigateur de la page de listing `Search` : 56 placeholders visibles sur 56 avant, **0** après, 56 cartes et leurs titres intacts dans les deux cas |
| [captures/31407-vignettes-sudoku/README.md](captures/31407-vignettes-sudoku/README.md) | Ce que les vignettes de carte Sudoku livrées par #31407 sont réellement : la **première figure committée** de chaque carnet, grille ou non (2 grilles sur 7, les autres des courbes et des barres) ; capture de la page de listing Quarto rendue en témoin, et explication du décalage d'index de la citation arXiv du carnet Sudoku-16 |
| [captures/29869/README.md](captures/29869/README.md) | Quatre captures exactes des sorties committées du carnet GROTH-07b ; les figures 1 et 2 varient entre exécutions malgré un code inchangé (#29869) |

## Film du dépôt (docs/film-du-depot/)

Le film de l'historique du dépôt — une animation [Gource](https://gource.io/) de son historique git —, les trames qui le racontent et les mesures qu'on en tire. C'est un sujet du dépôt entier : il vivait jusqu'ici dans le README de la série Vibe-Coding (#36235). Le film lui-même vit hors dépôt ; l'outillage est dans `scripts/gource/`.

| Fichier | Description |
|---------|-------------|
| [film-du-depot/README.md](film-du-depot/README.md) | Page d'accueil du film : où le trouver, ce qu'il montre et ce qu'il ne montre pas, les jalons de l'historique, les huit trames clés |
| [film-du-depot/releves.md](film-du-depot/releves.md) | Relevé hebdomadaire de l'équilibre de la structuration du dépôt (#31751), le plus récent en haut : une paire de trames et une lecture en chiffres par relevé |
| [film-du-depot/fabrication.md](film-du-depot/fabrication.md) | Binaire Gource compilé avec trois patches, tables de variantes, lectures OCR et journal du moteur, recette de la capture du journal au rendu hebdomadaire |

## Audit sémantique cross-famille (docs/audit/)

Cadrage **méthodologique** de l'audit sémantique (grade B-méthodologique, EPIC #4208 + #8052). Les **comptes-rendus** de cycle et les **findings** ne vivent pas ici : dashboard RooSync pour l'éphémère, issue GitHub pour l'actionnable (règle HARD [audit-cross-source-distillation.md](../.claude/rules/audit-cross-source-distillation.md)).

| Fichier | Description |
|---------|-------------|
| [audit/audit-sampling-protocol.md](audit/audit-sampling-protocol.md) | Protocole d'audit d'échantillonnage sémantique cross-famille : ≥5%/famille par cycle mensuel, env-vierge (pas cache), confrontation claims-markdown ↔ sorties réelles, détection fallback silencieux (TenSEAL CKKS incident fondateur). 5 litmus + grille outillée `scripts/audit/extract_claims_vs_outputs.py`, avec état de validation par litmus (2/5 jamais déclenchés) et limite connue du matching numérique. Grade B-méthodologique, #8052. |

### Audit path-filters des workflows (docs/audit/workflow-path-filters/)

Exception assumée au préambule ci-dessus, et la distinction vaut d'être nommée : il ne s'agit pas d'un compte-rendu de cycle mais d'un **artefact régénéré par la CI** — `.github/workflows/workflow-path-filter-audit.yml` appelle `scripts/notebook_tools/audit_workflow_path_filters.py` et réécrit `latest.md` à chaque passage. Un état de couverture qu'une machine recalcule n'a pas la même durée de vie qu'un finding d'agent, et sa place est donc dans l'arbre.

| Fichier | Description |
|---------|-------------|
| [audit/workflow-path-filters/latest.md](audit/workflow-path-filters/latest.md) | **Généré** — dernier état de couverture `pull_request.paths` / `paths-ignore` des workflows, horodaté en tête. Ne pas éditer à la main : la prochaine exécution l'écrase |
| [transients/2026-08-14-audit-workflow-path-filters.md](transients/2026-08-14-audit-workflow-path-filters.md) | Compagnon rédigé du précédent (#10600). Consigne surtout que la prémisse fondatrice — « 74 workflows se déclenchent sur chaque PR, 0 filtre de chemin » — s'est révélée **partiellement fausse** à la mesure (62/72 déjà filtrés, 10 non) : le document garde la réfutation plutôt que la prémisse |

## Ledgers cumulatifs (docs/ledgers/)

Tables d'audit cumulatives par Epic (mandat user, format longue durée).

| Fichier | Description |
|---------|-------------|
| [ledgers/3801-sota-axe2.md](ledgers/3801-sota-axe2.md) | Ledger axe-2 SOTA par famille, 5 verdicts (EPIC #3801) |
| [ledgers/4362-mathlib-mutualization.md](ledgers/4362-mathlib-mutualization.md) | EPIC #4362 — états de couverture Mathlib par machine, chaque entrée citant la sortie du scan lu-seul (`setup_shared_mathlib.ps1 -Mode Scan`) ; po-2023 : 34 lakes, 3.06 Go d'économie potentielle, 13 junctions périmées |
| [ledgers/10466-candidate-delivered-cleanup.md](ledgers/10466-candidate-delivered-cleanup.md) | EPIC #10466 — apurement du label `candidate-delivered`, cluster par cluster. Une table par cycle worker : ratio du cluster, issues traitées, leçons. Le compte d'issues ne baisse que si quelqu'un tient la trace de ce qui a été vérifié |
| [transients/2026-08-13-10678-interp-positioning-audit.md](transients/2026-08-13-10678-interp-positioning-audit.md) | EPIC #10678 Phase 1 — audit des cellules d'interprétation mal positionnées. La table nomme chaque cas : c'est ce qui rend la règle [cell-interpretation-ordering](../.claude/rules/cell-interpretation-ordering.md) applicable au lieu d'être un principe |
| [transients/2026-08-15-10678-orphan-interp-scan.md](transients/2026-08-15-10678-orphan-interp-scan.md) | EPIC #10678 Phase 1b — interprétations orphelines en fin de notebook. Prolonge le précédent : cellules `MISPLACED` relevées au scan c.237 |
| [ledgers/11690-ict-consolidation.md](ledgers/11690-ict-consolidation.md) | Consolidation ICT (contenu × résultats × critiques) — **support de travail partagé et durable** sur lequel le user et les lanes arbitrent les corrections de la série (mandat user 2026-08-18). Exception explicite au tier « éphémère → dashboard » : ce ledger est fait pour survivre aux cycles |
| [ledgers/11690-ict-puissance-seuil-z.md](ledgers/11690-ict-puissance-seuil-z.md) | ICT-35 — **puissance réelle du seuil `\|z\| > 3`** de l'instrument d'humour : 80 % de puissance exigent un effet à ~79 % du plafond théorique `sqrt(n)`, et le « zéro feature » d'ICT-35d est une propriété de l'instrument, pas des données. Complète la lecture « null global sur le maximum » (#27208) par la mesure de la puissance |
| [ledgers/12204-ict-chantier-1-a2.md](ledgers/12204-ict-chantier-1-a2.md) | EPIC #12204, tranche A2 — l'opération 1 (*Recoordonner*) passe de `RAPPORTÉ` à `FIRSTHAND`. Le ledger porte la mesure qui autorise le changement de label, pas le label seul |
| [ledgers/12204-ict-chantier-1-a3.md](ledgers/12204-ict-chantier-1-a3.md) | EPIC #12204, tranche A3 — vérification des opérations 3 et 9 (`teorth/pfr`, `planning_lean` sans `sorry`) : les deux que le tour d'horizon précédent n'avait pas atteintes |
| [ledgers/12204-ict-chantier-1-audit-froid.md](ledgers/12204-ict-chantier-1-audit-froid.md) | EPIC #12204, tranche audit-froid — trois labels par opération, **quatre entrées tombées**. Un audit dont le livrable est ce qui ne survit pas à la relecture est plus utile qu'un audit qui confirme |
| [ledgers/12204-ict-chantier-1-a5.md](ledgers/12204-ict-chantier-1-a5.md) | Chantier 1 — tranche A5 : opérations 2, 6, 10 après la distillation Sandholm |
| [ledgers/12204-ict-chantier-1-a6.md](ledgers/12204-ict-chantier-1-a6.md) | Chantier 1 — tranche A6 : statuation des opérations 11-13 (promotions TABLE) et de la file d'attente |
| [ledgers/12204-ict-chantier-1-a7.md](ledgers/12204-ict-chantier-1-a7.md) | Chantier 1 — tranche A7 : relecture froide — statuation des opérations 2 et 6, verdict « la table est-elle un catalogue ? », quatrième loi |
| [ledgers/12204-ict-chantier-1-a8.md](ledgers/12204-ict-chantier-1-a8.md) | Chantier 1 — tranche A8 : rétro-équipement des conditions de rétrogradation — une condition de sortie exécutable par entrée TABLE (12 écrites, aucune entrée non falsifiable) |
| [ledgers/12204-ict-chantier-1-a9.md](ledgers/12204-ict-chantier-1-a9.md) | Chantier 1 — tranche A9 : seconde attestation in-repo de l'op 2 « Abstraire à dette bornée » (Frontieres-11, plus court chemin) — promotion proposée |
| [ledgers/12204-ict-chantier-1-a10.md](ledgers/12204-ict-chantier-1-a10.md) | Chantier 1 — tranche A10 : statuation de la promotion de l'op 2 « Abstraire à dette bornée » au format d'admission (deux témoins re-mesurés + condition de rétrogradation) — verdict TABLE |
| [ledgers/12204-ict-chantier-1-a11.md](ledgers/12204-ict-chantier-1-a11.md) | Chantier 1 — tranche A11 : statuation des opérations 3 « Quotienter/fibrer » et 5 « Recoller » au format d'admission — la table numérotée du premier jet est complète et instruite |
| [ledgers/12204-ict-chantier-1-a12.md](ledgers/12204-ict-chantier-1-a12.md) | Chantier 1 — tranche A12 : statuation de l'opération « réviser une croyance » — pesée d'origine sur les trois axes du Correctif A7, deux témoins re-mesurés + condition de rétrogradation, troisième usage mesuré mais non compté (collision vivante) |
| [ledgers/12204-ict-chantier-1-a13.md](ledgers/12204-ict-chantier-1-a13.md) | Chantier 1 — tranche A13 : re-mesure du témoin `Argumentation-06c` — la limite (i) tient, `method='dalal'` est un alias documenté du chemin Levi, donc pas de troisième lignée |
| [ledgers/12204-ict-chantier-1-a14.md](ledgers/12204-ict-chantier-1-a14.md) | Chantier 1 — tranche A14 : statution de l'opération « inhiber » au format d'admission — l'annotation « pas de banc » réfutée par deux bancs mesurés (ICT-12d et ICT-30), définition écrite de l'opération, condition de rétrogradation — verdict TABLE |
| [ledgers/12204-ict-chantier-1-a15.md](ledgers/12204-ict-chantier-1-a15.md) | Chantier 1 — tranche A15 : statuation de l'opération « institutionnaliser » — le motif « DAO seulement » est faux (le banc institutionnel atteste, le carnet de DAO n'atteste rien), le contraste quantitatif du banc est nul, condition de promotion écrite en deux voies — verdict FILE D'ATTENTE |
| [ledgers/12204-ict-chantier-1-a16.md](ledgers/12204-ict-chantier-1-a16.md) | Chantier 1 — tranche A16 : le second témoin de la loi V (substrat argumentation) est un **témoin de contrôle** — la capture du premier poseur y est effacée au point fixe, il n'y a pas de gains divisibles ; condition de rétrogradation écrite |
| [ledgers/12204-ict-chantier-1-a17.md](ledgers/12204-ict-chantier-1-a17.md) | Chantier 1 — tranche A17 : **seconde attestation** de la loi V sur le jeu coopératif — gains divisibles, allocation séquentielle non commutative (1.0 puis 0.5), cœur du jeu **vide** ; la condition de rétrogradation devient discriminante |
| [ledgers/12204-ict-chantier-1-a18.md](ledgers/12204-ict-chantier-1-a18.md) | Chantier 1 — tranche A18 : la loi V contient **deux** énoncés, l'ordre laisse une trace et le second est réduit ; le signe de la différence seconde les sépare. Le jeu du trésor n'atteste que le premier, l'Assemblée de 2024 atteste les deux ; le cœur vide n'est un diagnostic exact qu'à deux joueurs |
| [ledgers/13746-tests-eclates-dissipation.md](ledgers/13746-tests-eclates-dissipation.md) | EPIC #13746 — Ledger dissipation câblage tests éclatés |
| [ledgers/14169-g1-recouvrement.md](ledgers/14169-g1-recouvrement.md) | Ledger G1 — Recouvrement 28 PRs amont endjin/Z3.Linq vs fork MyIntelligenceAgency/Z3.Linq |
| [ledgers/14169-z3linq-upstream-overlap.md](ledgers/14169-z3linq-upstream-overlap.md) | Z3.Linq — recouvrement fork / amont |
| [ledgers/14442-chronology-sweep-2026-10-26.md](ledgers/14442-chronology-sweep-2026-10-26.md) | Issue #14442 (défaut 3) — sweep de la chronologie de livraison Git dans les carnets GameTheory : mesure, classification contextuelle provenance / chronologie, cas analogues nommés |
| [ledgers/14549-tensorsharp-multimodal.md](ledgers/14549-tensorsharp-multimodal.md) | Issue #14549 — TensorSharp multimodal axe Image/Vidéo — ledger unique c.257→c.259 |
| [ledgers/14591-volet-bc-mesure.md](ledgers/14591-volet-bc-mesure.md) | 14591 Volets B + C — mesure chiffrée |
| [ledgers/14598-ict-tests-timeout-dissipation.md](ledgers/14598-ict-tests-timeout-dissipation.md) | EPIC #14598 — Ledger dissipation timeout ICT tests/ |
| [ledgers/15159-wan-video-inv.md](ledgers/15159-wan-video-inv.md) | Issue #15159 — axe Vidéo Wan 2.1/2.2 sur TensorSharp .NET — ledger d'investigation |
| [ledgers/15573-cadrage-granulaire.md](ledgers/15573-cadrage-granulaire.md) | Ledger — Issue #15573 (cadrage granulaire) |
| [ledgers/15615-gradation-foundations.md](ledgers/15615-gradation-foundations.md) | Ledger — Issue #15615 (gradation GameTheory, strate "Fondations") |
| [ledgers/15615-gradation-fournee-a.md](ledgers/15615-gradation-fournee-a.md) | Ledger — Issue #15615 (gradation GameTheory, fournée A : blocs 01/04/05) |
| [ledgers/15615-gradation-fournee-b.md](ledgers/15615-gradation-fournee-b.md) | Ledger — Issue #15615 (gradation GameTheory, fournée B : blocs 06-10) |
| [ledgers/15615-gradation-fournee-c.md](ledgers/15615-gradation-fournee-c.md) | Ledger — Issue #15615 (gradation GameTheory, fournée C : blocs 11-15) |
| [ledgers/15615-gradation-fournee-d.md](ledgers/15615-gradation-fournee-d.md) | Ledger — Issue #15615 (gradation GameTheory, fournée D : blocs 16-20) |
| [ledgers/15615-gradation-reprise-blocs-06-21.md](ledgers/15615-gradation-reprise-blocs-06-21.md) | Ledger — Issue #15615 (reprise à tête commune de la gradation GameTheory) |
| [ledgers/15615-ordre-cible.md](ledgers/15615-ordre-cible.md) | Ledger — Issue #15615 (ordre cible de gradation de la série GameTheory : descentes mesurées sur la séquence réelle des carnets de la racine, règles d'ordre proposées et gestes nommés un par un ; aucune renumérotation exécutée) |
| [ledgers/16473-consolidation-acceptance-2-log.md](ledgers/16473-consolidation-acceptance-2-log.md) | EPIC #16473 acceptance 2 — suivi des rattachements nominatifs des sous-grains des axes A-F, par lot livré (snapshots de compteur réconciliés dans le document) |
| [ledgers/17375-md-content-loss-justified.md](ledgers/17375-md-content-loss-justified.md) | Ledger #17375 -- md-content-loss justification |
| [ledgers/18493-counter-scan-classification.md](ledgers/18493-counter-scan-classification.md) | Issue #18493 — Scan des compteurs littéraux dans commentaires code |
| [ledgers/18741-qualification-14-notebooks.md](ledgers/18741-qualification-14-notebooks.md) | Qualification des notebooks GenAI sous le seuil du compteur canonique |

## Coordination runtime (docs/coordination/)

Protocoles opérationnels de la coordination flotte (registres, tenanciers, liaisons cross-machine).

| Fichier | Description |
|---------|-------------|
| [coordination/gpu-reservation.md](coordination/gpu-reservation.md) | Protocole de réservation GPU — schéma du ledger, garde 85 % charge hôte, CUDA devices explicites, GPU 2 dédié ai-01, fold hebdomadaire, liaison picker / file #1454. Chantier #16737. |
| [coordination/gpu-ledger-transport.md](coordination/gpu-ledger-transport.md) | Transport git du ledger `gpu-reservation` — publication en ajout seul, remote paramétrable, garde de lancement et sources des verdicts, sans changement de l'autorité déclarée. |
| [coordination/gpu-dispatch.md](coordination/gpu-dispatch.md) | Dispatch GPU de la flotte — occupation **dans la durée** reconstruite depuis la référence (fenêtres `held`→`released` en union), porte de **fraîcheur de la preuve** (une observation vieille de 27 jours n'est pas un état vivant) et plan de routage qui nomme ses refus. Mesuré au 28/12 : `myia-ai-01#gpu2` à 18,9 % d'occupation sur 1386 h, les deux autres machines de la flotte invisibles faute de publication. |
| [coordination/ci-overflow-controller.md](coordination/ci-overflow-controller.md) | Contrôleur automatique de la variable de dépôt `CI_OVERFLOW_LOCAL` (phase B du débordement CI) — file hébergeuse saturée → `true`, file drainée → `false`, mesure illisible → aucune écriture ; le job automatisé **écrit** la variable via le secret dédié `ACTIONS_VARIABLES_PAT` (canal séparé du jeton de mesure, aucun repli : secret absent → verdict rendu, rien d'écrit, cause nommée dans le résumé du job). Chantier #22937. |
| [transients/2026-10-31-dns-rate-measurement.md](transients/2026-10-31-dns-rate-measurement.md) | Mesure du débit de requêtes UDP des runners éphémères (volet 5.1 de Maintenance#196) — compteur `Udp.OutDatagrams` lu dans chaque conteneur, distinction recyclage / remise à zéro, verdict `UNREADABLE` quand aucune mesure n'est exploitable. Chantier #22937. |
| [transients/2026-11-10-ci-two-tier.md](transients/2026-11-10-ci-two-tier.md) | Inventaire mesuré des workflows de CI (phase P0 du plan « CI à deux étages ») — census des déclencheurs lus dans le bloc `on:`, médiane et p90 par workflow sur une fenêtre bornée et annoncée, et l'ensemble des jobs que le PR gate exige aujourd'hui ; reproduction par `scripts/ci/measure_ci_two_tier.py`. Chantier #22937. |

## Cadrage épistémique (docs/cadrage/)

Documents qui positionnent le dépôt face à un texte externe (déclarations, manifestes, consensus) ou face à un courant de pensée qui irrigue plusieurs séries. Règle d'agrégation par **communauté interlocutrice** (cf #17525) ; le nom du document porte sa **relation** (`-lens`, `-dialogue`, `-position`, `-self-audit`, `-armature`).

| Fichier | Description |
|---------|-------------|
| [cadrage/README.md](cadrage/README.md) | Index agrégateur (tableau par communauté, veilles, règles d'agrégation) — l'entrée canonique de la famille |
| [cadrage/singapore-consensus-self-audit.md](cadrage/singapore-consensus-self-audit.md) | Audit du cluster selon les 10 principes agentic du Singapore Consensus (R11 companion, P1-P10, #16757) |
| [cadrage/cout-visible-production-jetons.md](cadrage/cout-visible-production-jetons.md) | Page de mesure (hors agrégation par communauté : ce n'est pas un document de position) — ce que le dépôt a produit et consommé depuis 2025, chaque chiffre avec la commande qui le recalcule, son niveau (vérifié / rapporté / non mesuré) et la période couverte ; les dépenses y sont dites « relevé en cours, publié après validation » ; relevés agrégés dans `cadrage/donnees-cout-visible/`. Issue #34979 |

Migration par tranches close (#17525) : Grothendieck lens et Leiden position (tranche 2, #19022), puis Magnifica Humanitas dialogue (tranche 3, #19283) vivent désormais tous dans `docs/cadrage/` — l'index agrégateur est l'entrée canonique de la famille.

## CI & workflows (docs/ci/)

| Fichier | Description |
|---------|-------------|
| [ci/slow-lane.md](ci/slow-lane.md) | Voie asynchrone (tranche 1, #12856) — sortir du `pull_request` les contrôles lourds **et idempotents** pour les payer ailleurs. Le critère d'éligibilité (idempotence) est ce qui distingue un déplacement légitime d'un contournement de garde |
| [ci/po2024-topology-baseline.md → transients/2026-09-15-…](transients/2026-09-15-po2024-topology-baseline.md) | Topologie baseline hôte myia-po-2024 (sous-grain #15574), mesurée le 2026-09-15 — déplacé en lane transiente ; les règles de lecture durables vivent dans [ci/self-hosted-runners.md](ci/self-hosted-runners.md), section « Ce que l'OS local peut dire d'une topologie — et ce qu'il ne peut pas » (vague 4 #14623) |
| [ci/scripts-tests-triage.md](ci/scripts-tests-triage.md) | Scripts Tests (CPU) — point de triage unique |

## Harnais (docs/harness/)

| Fichier | Description |
|---------|-------------|
| [harness/global-rules-detail.md](harness/global-rules-detail.md) | **Stub de redirection** : le détail des règles globales machine vit désormais dans `roo-extensions`, à côté du harnais global dont il porte le détail. Le fichier reste ici parce qu'il est cité depuis le `~/.claude/CLAUDE.md` **global** — un lien entrant qu'aucun parcours limité à ce dépôt ne peut voir |
| [harness/backup-plan.md](harness/backup-plan.md) | Plan de sauvegarde des données **hors git** du workspace `CoursIA-2` — familles, canal, cadence, rétention et tests de restauration datés ([jsboige/Maintenance#126](https://github.com/jsboige/Maintenance/issues/126)) |
| [harness/bootloops-protocols-crossread.md](harness/bootloops-protocols-crossread.md) | Lecture croisée des 12 protocoles de revue `BootLoops-ai/skills` contre nos règles — 4 déjà là en substance, 5 écarts qualifiés (E1–E5), 3 adoptions proposées une par PR, refus motivés pour les autres (issue #20428) |

## ML (docs/ml/)

| Fichier | Description |
|---------|-------------|
| [ml/tsad-benchmark-flaws.md](ml/tsad-benchmark-flaws.md) | Défauts des benchmarks TSAD (détection d'anomalies sur séries temporelles) et place du *Matrix Profile* — note de référence compagnon des notebooks ML-10. Sert à ne pas présenter comme un résultat ce qui est un artefact de protocole d'évaluation |
| [ml/bdh-evaluation.md → transients/2026-09-15-…](transients/2026-09-15-bdh-evaluation.md) | Évaluation BDH (Dragon Hatchling) — verdict daté (mesures du 2026-09-03 au 2026-09-15, révision due ~2027-03 sous quatre conditions) — déplacé en lane transiente ; le noyau durable (la source réelle d'un claim n'est pas le papier qu'une issue cite, et la distinction *fidèle mais complaisant* / *fabriqué*) vit dans [reference/sota-verdicts-detail.md](reference/sota-verdicts-detail.md) §5 (vague 4 #14623) |

## Autres répertoires (docs/xai-shap-strategy/, docs/test-fixtures/)

Répertoires de documentation sans section propre (stratégie de série, fixtures de test).

| Fichier | Description |
|---------|-------------|
| [test-fixtures/md-table-guard/fixture-17306.md](test-fixtures/md-table-guard/fixture-17306.md) | Fixture md-table-guard #17306 |
| [xai-shap-strategy/c655-xai-shap-attribution.md](xai-shap-strategy/c655-xai-shap-attribution.md) | Stratégie — XAI-Shap-Attribution : le pont Shap ↔ do-calculus |


## .NET (docs/dotnet/)

Deltas runtime et digests de performance .NET, mesurés sur les bancs et les carnets types du dépôt.

| Fichier | Description |
|---------|-------------|
| [dotnet/net11-runtime-deltas.md](dotnet/net11-runtime-deltas.md) | .NET 9 → 10 → 11 — Deltas runtime mesurés sur les bancs et carnets types du dépôt |
| [dotnet/banc4-regime-25644.md](dotnet/banc4-regime-25644.md) | Banc 4 — contrôle du régime d’invocation et du tiering sur .NET 9 et 10, avec profils par itération |
| [dotnet/net11-async-ffi-deltas.md](dotnet/net11-async-ffi-deltas.md) | .NET 10 → 11 — Delta runtime mesuré sur l'axe 1 (awaits profonds) du carnet Aspire AsyncFFI — compatibilité .NET 11 établie, verdict à n=25 |
| [dotnet/net11-toub-digest.md](dotnet/net11-toub-digest.md) | .NET 11 — Digest de performance |
| [dotnet/net11-axis1-async.md](dotnet/net11-axis1-async.md) | .NET 10 vs 11 — axe 1 (awaits profonds / Runtime Async) : mesure rejouable sur un carnet, runtime prouvé par sonde et non déduit du nom de variante |


## Rapports transients (docs/transients/)

Lane des comptes rendus et audits **datés** : un transient y naît, s'y conserve le temps que sa conclusion soit distillée dans le document pérenne qui la porte, puis sort. Ce n'est **pas** `docs/archive/` — un stock à résorber, où l'on ne dépose pas un rapport de plus pour qu'il y reste. Convention et organe : [transients/README.md](transients/README.md), `scripts/check_docs_transients_lane.py` (#14623).

| Fichier | Description |
|---------|-------------|
| [transients/README.md](transients/README.md) | Convention de la lane : nom daté `<YYYY-MM-DD>-<slug>.md`, en-tête gelé `> RAPPORT — <date> — <périmètre> — figé`, règle « née ici, sort par distillation », **critère de sortie de `docs/archive/`** (trois voies + interdiction d'entrée des rapports datés neufs, organe `--base`), périmètre et hors-périmètre. Lane **vide à dessein** à l'ouverture : la re-vérification des fichiers listés par #14623 a mesuré que la majorité n'est pas transiente |
| [transients/2026-12-22-resorption-archive-lot-a.md](transients/2026-12-22-resorption-archive-lot-a.md) | Résorption de `docs/archive/`, lot A (procédures et catalogues d'infrastructure) : `submodule-lfs-bypass.md` distillé au § 6 de `reference/submodule-maintenance-detail.md`, `po2026-local-build-troubleshooting.md` absorbé par `scripts/lean/po2026_recover_build.py` (3 référents périmés recâblés, baseline régénérée), `H7_P2_DOCKER_ERROR_CATALOG.md` et `REVERSE_PROXY_CIRCUIT.md` morts (mesures datées dépassées) ; aucune suppression dans l'archive. Chantier #14623. |
| [transients/2026-12-25-resorption-archive-lot-b.md](transients/2026-12-25-resorption-archive-lot-b.md) | Résorption de `docs/archive/`, lot B (audits et états de la série QuantConnect, mai 2026) : `qc-broken-strategies-audit.md` distillé (quatre leçons transverses → `qc/qc-pieges-mesures.md`, section « Stratégies cassées »), `qc-league-ece.md`, `qc-stabilization-phase2.md` et `stabilization-phase1-matrix.md` morts (mesures datées dépassées, référent vivant intact) ; aucune suppression dans l'archive. Chantier #14623. |

## Archive (docs/archive/)

Documents conservés pour référence mais inactifs. Index complet : [archive/INDEX.md](archive/INDEX.md). L'archive est un **stock à résorber, pas une destination** : critère de sortie (distillation / restauration / retrait, preuve exigée) et interdiction d'entrée des rapports datés neufs — [transients/README.md §Sortie d'archive](transients/README.md#sortie-darchive-docsarchive) (#14623).

| Fichier | Description |
|---------|-------------|
| [archive/ml-trading-state.md](archive/ml-trading-state.md) | État ML trading (historique) |
| [archive/visitor-navigation-guide.md](archive/visitor-navigation-guide.md) | Carte du visiteur |
| [archive/research/dl_predictability_finance_2026.md](archive/research/dl_predictability_finance_2026.md) | Prédictibilité DL finance 2026 |
| [archive/analysis/qc-notebooks-exec-classification.md](archive/analysis/qc-notebooks-exec-classification.md) | Classification exécution notebooks QC |

**Sous-répertoires archives** :

- [archive/investigation-mcp-nuget/](archive/investigation-mcp-nuget/INDEX.md) — Investigation MCP Jupyter / NuGet
- [archive/genai/](archive/genai/README.md) — Infrastructure GenAI détaillée
- [archive/suivis/genai-image/](archive/suivis/genai-image/INDEX.md) — Suivi ComfyUI/Qwen (suivi par phases)

## Pérenne vs transient — où chercher quoi

Critère de classement (#19283), opposable pour tout nouveau fichier : est **transient** un document dont la valeur meurt avec son contexte (suivi de chantier, état daté, compte rendu, plan exécuté) ; est **pérenne** un document qu'un lecteur d'ici un an ouvre encore pour comprendre le dépôt.

| Ce que vous cherchez | Où |
|---|---|
| Une règle, une procédure, une référence durable | les foyers thématiques (`reference/`, `lean/`, `genai/`, `qc/`, `ci/`, `curriculum/`, …) |
| Le positionnement du dépôt face à un texte externe | `cadrage/` (index par communauté interlocutrice) |
| L'état d'un chantier à une date donnée | `transients/` (en-tête gelé, convention #14623) |
| Un document inactif, remplacé ou périmé | `archive/` (figée à dessein, jamais purge) |

## Carte rapide

```
docs/
  reference/         Docs vivantes liées depuis CLAUDE.md / rules
  audit/             Audit sémantique cross-famille (sampling-protocol + history/) — #8052
                     + workflow-path-filters/ (artefact régénéré par la CI)
  genai/             Infrastructure GenAI
  qc/                QuantConnect reference (+ mémoires d'agents QC relocalisées)
  lean/              Prover itération + endpoints
  ml/                Notes de référence ML (benchmarks TSAD, Matrix Profile)
  ci/                Voie asynchrone et politique de déclenchement CI (#12856)
  harness/           Stub de redirection vers le harnais global (roo-extensions)
  notebook-metadata/ Schémas de métadonnées par notebook + périmètre PRODUCTION
  research/          Recherche active (grade A) — surveys et inventaires résiduels
  curriculum/        Parcours pédagogiques + stages
  i18n/              Infrastructure i18n CSV-by-series (#4957, #6949)
  translation/       Moteur de traduction T3 + état Epic (#6949, #4957)
  ict/               Synthèses transversales IIT → ICT (#4588)
                     + pré-enregistrements grade T (protocoles scellés avant mesure)
  ledgers/           Ledgers d'audit cumulatifs par Epic (#3801, #10466, #10678, #11690, #12204)
  transients/        Rapports transients datés (en-tête gelé) — convention + organe (#14623)
  cadrage/           Documents épistémiques de cadrage — index par communauté interlocutrice (#17525)
  PARCOURS.md        Schéma maturité 3 axes (éditorial / reproductibilité / revue) — #8051
  TUTORIEL-GITHUB-TP.md  Tutoriel débutant : soumettre une correction d'exercice par PR
  archive/           Documents inactifs (ex-_archives)
```

Pour la vue d'ensemble pédagogique du dépôt, voir le [README principal](../README.md) ; pour les instructions de travail des agents, [CLAUDE.md](../CLAUDE.md).
