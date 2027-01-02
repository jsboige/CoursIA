# 📚 Index des Notebooks CoursIA

Ce document sert de **portail d'entrée éditorial** vers le contenu pédagogique du dépôt CoursIA. Il ne maintient **plus** de liste de liens vers les notebooks individuels (cause racine historique de rot : chemins à la main non resynchronisés après les restructurations de séries).

> **Catalogue à jour** — Pour l'inventaire exhaustif et toujours synchronisé (total à jour, comptes exacts par série, statuts, maturité, owner), consultez **[`COURSE_CATALOG.generated.md`](COURSE_CATALOG.generated.md)** (en-tête « Total notebooks », régénéré automatiquement chaque jour par le workflow `catalog-cron.yml`). Le catalogue fait foi sur les chiffres et les statuts.

## 🚀 Démarrer sans rien installer

[![Ouvrir dans GitHub Codespaces](https://github.com/codespaces/badge.svg)](https://github.com/codespaces/new?hide_repo_select=true&repo=jsboige%2FCoursIA&ref=main&machine=basicLinux32gb&devcontainer_path=.devcontainer%2Fdevcontainer.json)

Un clic, et le Codespace porte déjà les noyaux Python, .NET Interactive (C#/F#/PowerShell) et Rust, via l'image Codespaces publiée sur GHCR ; Lean 4 s'y installe à la demande en une commande (`sh docker-configurations/notebook-runner/coursia_lean_install.sh`). **Le quota consommé est celui de votre compte GitHub** (120 heures-cœur gratuites par mois sur un compte personnel, soit 60 heures sur la machine à 2 cœurs de ce bouton) ; le repli local sans Codespace est une seule commande `docker run` — détail dans le [`README.md`](README.md#démarrer-sans-rien-installer).

## 🎯 Quatre niveaux de lecture

- **Entrée** (le présent fichier, [`index.md`](index.md)) — portail éditorial : thématiques + parcours. Maintenance manuelle, modifications rares.
- **Vue d'ensemble** ([`README.md`](README.md)) — cartographie rapide du dépôt + parcours d'apprentissage par niveau. Maintenance manuelle, vue pédagogique consolidée.
- **Parcours d'apprentissage** ([`PARCOURS.md`](PARCOURS.md)) — trois parcours narratifs (accéléré GenAI, IA symbolique, lecture AIMA) qui indiquent public, durée et sortie concrète, et cinq pages **vues du catalogue** (IA classique, symbolique, GenAI, trading, recherche) **générées** depuis le catalogue par `catalog-cron.yml`. Les pages générées disent *ce qui existe*, pas *dans quel ordre le faire*.
- **Catalogue à jour** ([`COURSE_CATALOG.generated.md`](COURSE_CATALOG.generated.md)) — inventaire exhaustif : total à jour (en-tête « Total notebooks »), décompte par série, statuts, maturités, owners. Maintenance **automatique** (workflow `catalog-cron.yml` quotidien).

Les quatre niveaux sont complémentaires : l'`index.md` répond à *« quelles thématiques ? »*, le `README.md` à *« par où commencer ? »*, `PARCOURS.md` à *« quel enchaînement suivre ? »*, le catalogue à *« quel notebook précis dans quelle série ? »*.

> **Cadence de maintenance** : les liens de ces fichiers racine (`index.md`, `PARCOURS.md`, `README.md`) sont vérifiés par la CI à chaque PR (`docs-link-check.yml`), les comptes et statuts vivent dans les artefacts générés (catalogue + pages de parcours, régénérés quotidiennement) — la prose manuelle ne porte ni chiffres ni listes de notebooks, ce qui est précisément ce qui lui permet de rester juste sans entretien calendaire.

## 🗂️ Thématiques pédagogiques

Chaque série est introduite par son thème central, ses prérequis et un pointeur vers son README détaillé. Aucun lien direct vers un notebook individuel n'est maintenu ici — pour la liste exhaustive, voir le catalogue auto.

### Algorithmes de recherche et résolution de contraintes

- **[Search](MyIA.AI.Notebooks/Search/README.md)** — BFS, A*, métaheuristiques (recuit simulé, algorithmes génétiques), propagation de contraintes. Point d'entrée idéal pour découvrir les paradigmes de recherche sans prérequis IA. *Débutant.*
- **[Sudoku](MyIA.AI.Notebooks/Sudoku/README.md)** — Résolution multi-paradigme d'un même problème NP-complet (36 notebooks C#/Python, voir `CATALOG-STATUS`) : backtracking, métaheuristiques, CP (OR-Tools, Choco), SMT (Z3), inférence probabiliste. Excellent fil rouge pour comparer les approches sur un terrain commun. *Intermédiaire.*

### Apprentissage automatique

- **[ML](MyIA.AI.Notebooks/ML/README.md)** — Machine Learning avec ML.NET et agents ADK : régression, feature engineering, entraînement, évaluation, TP de prévision de ventes. *Intermédiaire.*
- **[RL](MyIA.AI.Notebooks/ML/ApprentissageParRenforcement/README.md)** — Reinforcement Learning (PPO, DQN, Stable Baselines3). *Avancé.*

### Intelligence artificielle générative

- **[GenAI](MyIA.AI.Notebooks/GenAI/README.md)** — IA générative multimodale : Image, Audio, Vidéo, Texte, Semantic Kernel, Vibe Coding. L'une des plus vastes séries du dépôt (SymbolicAI est la plus vaste ; voir `COURSE_CATALOG.generated.md` pour les comptes exacts). *Intermédiaire à avancé selon les sous-séries ; nécessite des clés API (OpenAI, Anthropic) pour les volets LLM.*

### Raisonnement formel et symbolique

- **[SymbolicAI](MyIA.AI.Notebooks/SymbolicAI/README.md)** — Lean 4 (preuves formelles), Tweety (argumentation), Semantic Web (RDF, OWL), Smart Contracts, Planners, SMT (Z3), Argument Analysis, Symbolic Learning. La plus vaste série du dépôt. *Avancé.*
- **[Probas](MyIA.AI.Notebooks/Probas/README.md)** — Programmation probabiliste (Infer.NET, PyMC). *Intermédiaire à avancé.*
- **[GameTheory](MyIA.AI.Notebooks/GameTheory/README.md)** — Théorie des jeux, équilibres de Nash, mechanism design, social choice (Arrow, Sen, Voting) avec ports Lean. *Intermédiaire à avancé.*

### Domaines connexes

- **[IIT](MyIA.AI.Notebooks/IIT/README.md)** — Théorie de l'information intégrée (Tononi) avec PyPhi. *Avancé / recherche.*
- **[QuantConnect](MyIA.AI.Notebooks/QuantConnect/README.md)** — Trading algorithmique : notebooks pédagogiques + stratégies backtestées + pipeline ML. *Intermédiaire à avancé.*
- **[CaseStudies](MyIA.AI.Notebooks/CaseStudies/README.md)** — Études de cas interdisciplinaires.
- **[cross-series](MyIA.AI.Notebooks/cross-series/README.md)** — Applications transverses (matching-cv : data science multi-domaines).

## 🚀 Comment choisir son point d'entrée

Pour un plan d'apprentissage guidé par niveau (débutant, intermédiaire, avancé), consultez la section **[Parcours recommandés](README.md#parcours-recommandés)** du `README.md` racine. Pour un parcours narratif précis (public, durée, sortie concrète), consultez la section *Parcours narratifs* de **[`PARCOURS.md`](PARCOURS.md)**. Pour un choix par contraintes d'infrastructure, voir **[`parcours.qmd`](docs/parcours.qmd)**. Pour un chemin court qui se joue de bout en bout dans un environnement mesuré, suivez **[le parcours phare](docs/curriculum/parcours-phare-accueil.md)**.

Pour un inventaire technique exhaustif (notebook par notebook, statuts d'exécution, owners), consultez **[`COURSE_CATALOG.generated.md`](COURSE_CATALOG.generated.md)**.

## 📖 Documentation projet

Le répertoire **[docs/](docs/README.md)** centralise les règles de travail, l'infrastructure du dépôt, les procédés récurrents (workflow PR, dispatch d'agents, validation notebook) et les guides d'apprentissage. Cette documentation est destinée aux contributeurs internes du cluster et aux coordinateurs IA.
