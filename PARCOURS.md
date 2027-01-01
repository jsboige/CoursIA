# Parcours d'apprentissage CoursIA

Sept parcours narratifs — objectif, public, durée et sortie concrète — sont
livrés par l'équipe `docs/curriculum/`, rejoints par cinq **parcours verticaux**
organisés par métier (section suivante). Cinq autres pages listent les notebooks
par domaine thématique ; ce sont des **vues du catalogue**, pas des parcours
d'apprentissage, et elles sont régénérées chaque jour par `catalog-cron.yml`.

## Commencer par un objectif

Que souhaitez-vous savoir faire à la fin de votre visite ? Notez une action
concrète, puis choisissez ci-dessous un parcours dont la sortie s'en rapproche.
Ouvrez sa section « Public visé » et vérifiez les prérequis avant de commencer.
Pour une première séance, retenez une étape et prévoyez de montrer ou d'expliquer
le résultat obtenu ; les durées des parcours complets ne sont pas celles d'une
séance unique.

Vous pouvez aussi copier cette amorce dans l'assistant de votre choix :

> Je souhaite être capable de [objectif]. Je dispose de [temps, matériel et
> budget] ; mes acquis sont [à préciser]. À partir du guide public des parcours
> de CoursIA, propose une première activité, ses prérequis, son coût éventuel
> et un résultat observable. Laisse-moi essayer avant de donner la solution.
> Distingue ce que tu as vérifié dans les sources de ce qui reste à vérifier.
> Guide : https://github.com/jsboige/CoursIA/blob/main/PARCOURS.md

Si l'assistant ne peut pas ouvrir le lien, fournissez-lui les extraits publics
pertinents : il ne doit pas prétendre avoir lu le guide. Ne transmettez ni
secret ni donnée personnelle ; la consultation ne l'autorise pas à modifier des
fichiers ou à engager une dépense.

## Parcours narratifs

| # | Parcours | Public | Durée | Sortie |
|---|---------|--------|-------|--------|
| 1 | [Accéléré vers GenAI](docs/curriculum/genai-rush.md) | Développeur Python qui veut être opérationnel sur les APIs d'IA générative sans GPU | ~8-10 h | Boucle agentique texte, chaîne image, voix bidirectionnelle, agents `AgentGroupChat`, RAG Qdrant embarqué |
| 2 | [IA Symbolique et Formalisation](docs/curriculum/symbolic-formalization.md) | Étudiant ou ingénieur qui veut passer du symbolique « qui marche » à la formalisation vérifiée par machine | ~20 h | Quatre familles logiques Tweety, SMT Z3 avec capstone d'optimisation, planification Fast-Downward, trois preuves Lean 4 rejouées |
| 3 | [Recherche et Corpus (AIMA-inspired)](docs/curriculum/aima-walk.md) | Lecteur qui veut retraverser l'IA classique avec un manuel de référence (Russel & Norvig) et vérifier chaque concept sur du code | ~25-30 h | A*, CSP, logiques Tweety, Bayes PyMC, Nash, CFR, RL, pipeline LLM — plus la carte de ce que le corpus ajoute à AIMA |
| 4 | [IA hybride : LLM + solveurs + vérificateurs](docs/curriculum/ia-hybride.md) | Développeur qui sait prompter un LLM et veut apprendre à le fiabiliser avec des moteurs formels | ~5-7 h | Pipeline argumentatif LLM→Tweety orchestré SK, théorème d'impossibilité prouvé par SAT-Z3, verdict trois bras LLM vs évolution |
| 5 | [IA, société et responsabilité](docs/curriculum/ia-societe-responsabilite.md) | Étudiant ou praticien qui veut interroger ce qu'un système fait **aux personnes**, pas seulement ce qu'il prédit | 16 étapes, durée publiée à l'étape | Équité mesurée par sous-groupes, donnée-responsabilité (attaque d'appartenance, confidentialité différentielle), théorèmes d'impossibilité du choix social, argumentation de Dung, oversight chiffré |
| 6 | [Le décideur face à un système d'IA](docs/curriculum/decideur.md) | Manager, élu ou direction qui arbitre un projet d'IA — acheter une étude, valider un modèle, autoriser un déploiement — sans en écrire le code | 16 étapes, durée publiée aux étapes 10, 11 et 13 | Prix de l'information (EVPI, EVSI), coût attendu de l'erreur, prime et spirale d'antisélection, probabilité de ruine, prix en accuracy de l'équité, comité dans le core, axiome d'Arrow abandonné, signal de persuasion, coût local par million de jetons, dérive au déploiement, refus expliqué |
| 7 | [Matching RH équitable](docs/curriculum/matching-rh.md) | Recruteur, responsable RH, ou toute personne qui confie un tri de candidatures à un outil d'appariement | 5 étapes, ~1 h | Taux de sélection mesurés par seniorité et par localisation, intervalles de Clopper-Pearson, deux rapports de disparité (0,636 et 0,865) et leurs limites |

Les sept parcours suivent le modèle « Parcours alternatifs » du
[README GameTheory](MyIA.AI.Notebooks/GameTheory/README.md) : durée annoncée,
liste numérotée, clause de prérequis qui dit ce qui est supposé **et ce qui ne
l'est pas**. La matière première est l'inventaire des embryons de parcours
([`docs/transients/2026-09-02-curriculum-inventory.md`](docs/transients/2026-09-02-curriculum-inventory.md), EPIC
[#13844](https://github.com/jsboige/CoursIA/issues/13844)).

### Parcours verticaux (par métier)

Cinq parcours **verticaux** complètent les sept parcours narratifs : là où ceux-ci
traversent le dépôt en suivant un fil, les verticaux le traversent en suivant un
**métier**. Ils sont déclarés en JSON — chaque branche énumère des carnets **existants**,
exécutés avec leurs sorties, et ne crée aucun carnet nouveau :

| Parcours | Manifeste | Branches | Carnets | Question à laquelle il répond |
|----------|-----------|----------|---------|-------------------------------|
| AI Engineer | [`ai-engineer.json`](docs/curriculum/ai-engineer.json) | 8 | 46 | construire un produit qui **appelle** des modèles sans les ré-entraîner |
| LLM Engineer | [`llm-engineer.json`](docs/curriculum/llm-engineer.json) | 8 | 39 | l'arc profond du texte-modèle : tokenisation, RAG, inférence, agents, adaptation |
| ML Engineer | [`ml-engineer.json`](docs/curriculum/ml-engineer.json) | 7 | 25 | apprentissage classique, de la donnée à la mise en service |
| Recherche | [`recherche-vertical.json`](docs/curriculum/recherche-vertical.json) | 7 | 33 | reproduire un mécanisme publié, découvrir une loi, prouver un théorème |
| Développeur .NET | [`dotnet-developer.json`](docs/curriculum/dotnet-developer.json) | 5 | 39 | écrire le produit d'IA en C# de bout en bout : ML.NET, Infer.NET, Semantic Kernel, Aspire, Z3 — les étapes sans jumeau C# deviennent des détours Python déclarés |

Chaque manifeste a son jumeau compilé (`*.compiled.json`), qui fige les transitions de
noyau déclarées et sert aux tests de cohérence du parcours.

**Articulation avec le reste du dépôt.** Deux volets prolongent ces parcours sans en
faire partie, et il faut savoir où ils se traitent :

- **Entraîner plutôt qu'utiliser.** Les verticaux partent de modèles existants ; le
  ré-entraînement, le fine-tuning et le post-entraînement (PPO, distillations,
  comparaisons multi-graines) relèvent de l'EPIC
  [#1454 — Training & Post-Training](https://github.com/jsboige/CoursIA/issues/1454).
  Le parcours **Recherche** est son principal débouché : reproduire un mécanisme, puis
  conduire des ablations et des entraînements mesurés, c'est exactement l'aller-retour
  que cet EPIC organise.
- **Lire ces parcours sur le site.** Les pages de `docs/curriculum/` rendues sur
  `jsboige.github.io/CoursIA` sont listées dans [`_quarto.yml`](_quarto.yml). Les cinq
  manifestes verticaux n'y figurent **pas encore** : ils sont lisibles dans le dépôt, pas
  sur le site. Leur rendu — navigation, mise en page des parcours, affichage des carnets —
  relève de l'EPIC [#10921 — Site GitHub Pages](https://github.com/jsboige/CoursIA/issues/10921),
  et non de cette page.

### Parcours par contraintes d'infrastructure

`[parcours.qmd](docs/parcours.qmd)` répond à une question différente : *« avec quel
matériel puis-je avancer ? »*. Trois profils y sont documentés :

1. **Local sobre** — Python + Jupyter, sans GPU, sans Docker.
2. **ML.NET + symbolique** — ajout de .NET Interactive pour C# et Lean 4.
3. **GenAI complet** — Docker (ComfyUI, Qwen), GPU RTX 3090, services cloud.

C'est un axe orthogonal : les sept parcours narratifs ci-dessus sont chacun
réalisables dans le profil *Local sobre*, à l'exception de `genai-rush.md` qui
exige une clé OpenAI directe pour les étapes image et voix (deux endpoints non
relayés par les tiers), de `ia-hybride.md` dont deux étapes (la section 5 de
l'étape 2 et le bras LLM de l'étape 8) appellent un LLM et de `decideur.md` dont
l'étape 13 mesure une carte graphique et un serveur de modèles local (Ollama) —
toutes les autres tournent sans clé.

Avant d'ouvrir le premier notebook d'un parcours, exécuter le préflight :

```bash
python scripts/notebook_tools/curriculum/learner_preflight.py --parcours <local|dotnet|genai>
```

Le script vérifie la présence (jamais la valeur) de Python, Jupyter, des
noyaux attendus, de .NET SDK, de Lean 4 (natif sous Linux et macOS, via WSL
sous Windows), du GPU NVIDIA et de
Docker selon le profil, et liste pour chaque manque la commande de
remédiation. Sortie humaine par défaut, JSON via `--json`. Code retour
`0` = prêt, `1` = au moins un manque, `2` = profil inconnu.

## Relier expérimentation et vérification

Un même sujet peut se lire par des expériences et par des propriétés formelles.
Les deux approches se complètent : tester des exemples peut révéler un défaut,
mais ne prouve pas une propriété pour tous les cas. Inversement, une preuve
porte sur son modèle et ses hypothèses ; elle ne certifie pas automatiquement
un programme voisin.

| Fil | Expérimenter | Examiner les garanties |
|---|---|---|
| **Recherche sur graphes** | [Weighted A*](MyIA.AI.Notebooks/Search/Part1-Foundations/InformedSearch/Search-03d-WeightedAstar-Python.ipynb) compare coût et exploration quand le poids de l'heuristique varie. | [A* et bornes admissibles](MyIA.AI.Notebooks/Search/Part1-Foundations/InformedSearch/Search-03e-AStar-Optimality-Lean-Python.ipynb) présente les hypothèses et les bornes du modèle Lean. Ces bornes ne constituent pas une preuve de l'implémentation Python ni de sa variante pondérée. |
| **Choix social** | [Méthodes de vote](MyIA.AI.Notebooks/GameTheory/SocialChoice/ChoixSocial-03-Voting-Methods-Python.ipynb) explore des profils et illustre les tensions d'Arrow et de Sen. | La [rampe Lean du choix social](docs/curriculum/symbolic-formalization.md#lean-pour-le-choix-social--trois-parcours) conduit aux définitions et aux énoncés ; comparer leurs hypothèses à celles des exemples Python. Une simulation finie ne démontre pas un théorème général. |
| **Contrats intelligents** | [Fuzz et invariants](MyIA.AI.Notebooks/SymbolicAI/SmartContracts/03-Foundry-Testing/SC-13-Fuzz-Invariants-Python.ipynb) cherche des contre-exemples par tests générés. | [Vérification formelle](MyIA.AI.Notebooks/SymbolicAI/SmartContracts/03-Foundry-Testing/SC-14-Formal-Verification-Python.ipynb) présente les spécifications et le vérificateur SMT du compilateur : lire les verdicts avec les limites et hypothèses de chaque vérification. |

Pour prolonger ces rapprochements, la [clé de lecture inter-séries](docs/cadrage/grothendieckian-lens.md) explore notamment les changements de représentation et le passage du local au global. Le [guide historique](docs/archive/visitor-navigation-guide.md) conserve les parcours et ponts d'origine ; ses chiffres et ses liens ne sont pas maintenus.

## Vues du catalogue (par domaine)

Cinq pages listent les notebooks par thème. Elles sont **régénérées
automatiquement** chaque jour par
[`scripts/notebook_tools/generate_parcours.py`](scripts/notebook_tools/generate_parcours.py)
depuis `COURSE_CATALOG.generated.json`, et ne définissent aucun ordre
pédagogique : elles disent *ce qui existe*, pas *dans quel ordre le faire*.

| Page | Domaine |
|------|---------|
| [IA Classique](docs/curriculum/ia-classique.md) | Recherche, CSP, Sudoku |
| [IA Symbolique](docs/curriculum/ia-symbolique.md) | Lean, Tweety, SemanticWeb, Planning |
| [GenAI Multimodale](docs/curriculum/genai.md) | Image, Audio, Vidéo, Texte |
| [Trading Algorithmique](docs/curriculum/trading.md) | QuantConnect, ML, Probas |
| [Recherche Avancée](docs/curriculum/recherche.md) | Infer.NET, Pyro, IIT, RL, GameTheory |

Les comptes vivent dans les pages générées elles-mêmes — ils ne sont pas
épinglés ici, ou ils dériveraient silencieusement (constat 2026-08-05 : la
colonne manuelle était fausse d'un ordre de grandeur).

## Légende maturité

| Statut | Description |
|--------|-------------|
| PRODUCTION | Complets, exécutés, structure pédagogique finalisée |
| BETA | Fonctionnels, outputs présents, structure partielle |
| ALPHA | En cours de développement, outputs partiels |
| DRAFT | Non exécutés ou structure minimale |

## Niveaux de difficulté

- **Débutant** : PRODUCTION/BETA sans prérequis techniques (pas d'API/GPU/cloud)
- **Intermédiaire** : BETA/ALPHA avec configuration requise (clés API, Docker)
- **Avancé** : ALPHA/RESEARCH avec infrastructure spécialisée (GPU, QC Cloud, WSL)

## Comment choisir un parcours narratif

1. Lire la section « Public visé » du parcours pour vérifier que votre profil correspond.
2. Vérifier les prérequis : chaque pilote porte une table « Prérequis vérifiables en ~10 min » avec commande et succès attendu.
3. Suivre les étapes dans l'ordre : chaque étape porte explicitement ce qu'elle *suppose acquis* — la précédence n'est pas une convention, elle est lue sur la section Prérequis réelle du notebook (marquée « déclaré ») ou déduite de son contenu.
4. Si un parcours vous semble trop ambitieux ou pas assez, le tableau « Prolongements » à la fin de chaque pilote liste les briques voisines qui le prolongent.

## Génération des vues catalogue

Les pages `genai.md`, `ia-classique.md`, `ia-symbolique.md`, `trading.md` et `recherche.md` sont générées automatiquement via :

```bash
python scripts/notebook_tools/generate_parcours.py          # Générer tout
python scripts/notebook_tools/generate_parcours.py --check   # Vérifier couverture
python scripts/notebook_tools/generate_parcours.py --dry-run # Aperçu sans écriture
```

Source : `COURSE_CATALOG.generated.json` (mis à jour par `generate_catalog.py`).

Les pages narratives `genai-rush.md`, `aima-walk.md`, `symbolic-formalization.md`,
`ia-hybride.md`, `ia-societe-responsabilite.md`, `decideur.md` et l'inventaire
`2026-09-02-curriculum-inventory.md` suivent la convention des pages
manuelles (préfixe underscore ou hors liste des cinq ids du générateur) : elles
n'appartiennent **pas** au catalogue et ne sont jamais écrasées par
`catalog-cron.yml`.

## Voir aussi

- [`README.md`](README.md) — racine du dépôt, section *Parcours recommandés*.
- [`index.md`](index.md) — index des thématiques, *« quelles thématiques ? »*.
- [`parcours.qmd`](docs/parcours.qmd) — choix par contraintes d'infrastructure, *« avec quel matériel ? »*.
- [`COURSE_CATALOG.generated.md`](COURSE_CATALOG.generated.md) — catalogue vivant, *« quel notebook précis dans quelle série ? »*.
