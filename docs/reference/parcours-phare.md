# Parcours phare — ce qui se joue vraiment dans un Codespace neuf

<!-- Fichier généré par scripts/notebook_tools/build_parcours_phare.py — ne pas éditer à la main. -->

> REFERENCE — vivante — dernière révision 01/01/2027

Issue : [#27553](https://github.com/jsboige/CoursIA/issues/27553) (pli 3.2 de l'Epic Origami [#27543](https://github.com/jsboige/CoursIA/issues/27543)).
Table de sélection : [#27552](https://github.com/jsboige/CoursIA/issues/27552) (« table v3 », mesurée le 14/12/2026).

Cette page est la **partie mesurée** du pli 3.2 : elle dit, carnet par carnet, ce qui
s'exécute vraiment dans un Codespace neuf, sans installation et sans clé d'API. Elle
ne propose pas le parcours (c'est le pli 3.3) : elle en mesure l'état.

## Le dispositif de mesure

| Élément | Valeur |
|---|---|
| Codespace | neuf, créé le 01/01/2027 sur `main` = `dbaee2537d7`, machine `basicLinux32gb` |
| Image | `ghcr.io/jsboige/coursia-learning:codespaces` (celle de `.devcontainer/devcontainer.json`) |
| Noyau | `python3` (3.12.3) |
| Clés d'API | **aucune** — `GITHUB_TOKEN` est présent, aucune clé de modèle (relevé au démarrage du lot) |
| Exécution | `python3 -m papermill <carnet> <sortie> --kernel python3`, `timeout 900` |
| Répertoire de travail | le dossier du carnet (voir « obstacle 2 ») |

La mesure est **une exécution réelle** : pas de sortie de repli, pas de « exécution
sautée ». Un carnet qui échoue est un échec, avec sa cause nommée.

## Le résultat : 20 modules mesurés, 15 jouables

Les 15 modules ci-dessous s'exécutent de bout en bout dans un Codespace neuf, sans
clé d'API et sans installation préalable. Le temps est le temps de mur du carnet
(kernel compris), mesuré sur la machine `basicLinux32gb`.

| Module | Chemin sur `main` (relatif à `MyIA.AI.Notebooks/`) | Temps |
|---|---|---|
| Search-02-Uninformed | `Search/Part1-Foundations/Search-02-Uninformed-Python.ipynb` | 22 s |
| Search-03-Informed | `Search/Part1-Foundations/Search-03-Informed-Python.ipynb` | 15 s |
| Search-06-AdversarialSearch | `Search/Part1-Foundations/Search-06-AdversarialSearch-Python.ipynb` | 18 s |
| Search-11-Metaheuristics | `Search/Part1-Foundations/Search-11-Metaheuristics-Python.ipynb` | 48 s |
| Z3-01-Introduction | `SymbolicAI/SolveursSMT/Z3/Z3-01-Introduction-Python.ipynb` | 15 s |
| SW-06-RDFS | `SymbolicAI/SemanticWeb/SW-06-RDFS-Python.ipynb` | 5 s |
| Argumentation-06-JTMS | `SymbolicAI/ArgumentAnalysis/Argumentation-06-JTMS/Argumentation-06-JTMS-Python.ipynb` | 5 s |
| Planners-02-PDDL-Basics | `SymbolicAI/Planners/01-Foundation/Planners-02-PDDL-Basics-Python.ipynb` | 3 s |
| SC-14-Formal-Verification | `SymbolicAI/SmartContracts/03-Foundry-Testing/SC-14-Formal-Verification-Python.ipynb` | 5 s |
| DecPyMC-07-Sequential | `Probas/DecisionTheory/DecPyMC/DecPyMC-07-Sequential-Python.ipynb` | 8 s |
| GameTheory-02-NormalForm | `GameTheory/GameTheory-02-NormalForm-Python.ipynb` | 13 s |
| GameTheory-07-ExtensiveForm | `GameTheory/GameTheory-07-ExtensiveForm-Python.ipynb` | 5 s |
| GameTheory-11-BayesianGames | `GameTheory/GameTheory-11-BayesianGames-Python.ipynb` | 5 s |
| MLC-03-Regression-lineaire-logistique | `ML/DataScienceWithAgents/02-ML-Cours/MLC-03-Regression-lineaire-logistique-Python.ipynb` | 15 s |
| SL-01-LogicalLearning | `ML/ApprentissageSymbolique/SL-01-LogicalLearning-Python.ipynb` | 4 s |

Les 15 carnets ensemble tiennent en **3 min 06 s** de temps de carnet.

## Les 5 modules qui ne se jouent pas encore

| Module | Cause mesurée | Nature de l'obstacle |
|---|---|---|
| Tweety-02-Basic-Logics | `RuntimeError: Installation Tweety incomplète` — ni JVM (`java` absent de l'image) ni JARs TweetyProject | image + **repli dans le carnet** (voir obstacle 3) |
| PyMC-13-Sequences-Python | `ModuleNotFoundError: No module named 'pymc'` | image |
| PyMC-16b-Modeles-Bayesiens-Dynamiques | `ModuleNotFoundError: No module named 'pymc'` | image |
| DecPyMC-01-Utility-Foundations | `ModuleNotFoundError: No module named 'pymc'` | image |
| GameTheory-16-MechanismDesign | la cellule « Installation des dependances » appelle `subprocess.check_call([sys.executable, '-m', 'pip', 'install', '-q', pkg])` pour `numpy`, `matplotlib` et `scipy` ; refusé par **PEP 668** (environnement géré par le système) | carnet |

## Trois obstacles, trois mesures

### 1. Les chemins de la table v3 sont périmés (19 lignes sur 34)

Sur les 34 lignes de la table v3 de [#27552](https://github.com/jsboige/CoursIA/issues/27552),
**15 chemins existent encore** sur `main` au 01/01/2027 et **19 sont périmés** : les
renommages de décembre ont déplacé les carnets (`Search-02-Uninformed` →
`Search-02-Uninformed-Python`, `2.3-Regression-lineaire-logistique` →
`MLC-03-Regression-lineaire-logistique-Python`, `SymbolicAI/SymbolicLearning/` →
`ML/ApprentissageSymbolique/`, `Argumentation-06-JTMS` → un dossier de son nom, etc.).

Une table de parcours qui cite des chemins périmés ne se joue pas : **c'est la première
chose à corriger** avant toute rédaction du parcours (pli 3.3).

### 2. Cinq carnets échouent selon le répertoire de travail

Exécutés depuis la racine du dépôt, `Search-03-Informed`, `Argumentation-06-JTMS`, `GameTheory-11-BayesianGames`,
`SL-01-LogicalLearning` et `SW-06-RDFS` échouent
(`ModuleNotFoundError: No module named 'search_helpers'`, `argumentation_lib`,
`aima_knowledge`, et `bayesian_equilibria.py introuvable : lancer le notebook depuis
MyIA.AI.Notebooks/GameTheory.`). **Les cinq passent** quand on les lance depuis leur
propre dossier : le carnet lui-même le demande (`lancer le notebook depuis
MyIA.AI.Notebooks/GameTheory.`).

La règle qui en découle : **le lanceur du parcours se place dans le dossier du carnet**,
jamais à la racine du dépôt. C'est gratuit — aucun correctif de carnet n'est nécessaire.

### 3. Trois dépendances manquent, et l'une d'elles est un repli

- `pymc` n'est pas dans l'image `codespaces` : les 3 carnets Probas/DecPyMC qui en
  dépendent ne s'exécutent pas. La politique
  `docker-configurations/notebook-runner/learning_image_policy.json` borne le
  volume de l'image à 7,0 Go pour les Codespaces ; ajouter PyMC et une JVM n'est donc
  pas un geste gratuit — c'est un **arbitrage de volume** qui appartient au mainteneur.
- `Tweety-02` lève une `RuntimeError` quand la JVM n'est pas prête. C'est une **sortie
  de repli** : le critère du pli 3.2 l'exclut explicitement (« jamais une sortie de
  repli du type « exécution sautée, API non configurée » »). Le carnet devrait
  s'exécuter quand les outils sont là, et le dire clairement quand ils ne le sont pas.
- `GameTheory-16` installe `numpy` à l'exécution : sa cellule « Installation des
  dependances » appelle `subprocess.check_call([sys.executable, '-m', 'pip',
  'install', '-q', pkg])` pour `numpy`, `matplotlib` et `scipy`. Sur une image dont le
  Python est géré (PEP 668), l'installation est refusée. `numpy` est **déjà** dans
  l'image : le carnet n'a rien à installer.

## Ce qui est jouable aujourd'hui

Avec les 15 modules verts, la première signature du parcours phare existe déjà : un
apprenant ouvre le bouton Codespaces de [la page des parcours](../parcours.qmd), et
le parcours se joue, chapitre par chapitre, sans installer ni configurer quoi que ce
soit :

`Search-02` (22 s) → `Search-03` (15 s) → `Search-06` (18 s)
`Search-11` (48 s) → `Z3-01` (15 s) → `SW-06` (5 s) → `Argumentation-06` (5 s)
`Planners-02` (3 s) → `SC-14` (5 s) → `DecPyMC-07` (8 s)
`GameTheory-02` (13 s) → `GameTheory-07` (5 s) → `GameTheory-11` (5 s)
`MLC-03` (15 s) → `SL-01` (4 s)

Le bloc Probas/DecPyMC complet et la fin « osée » restent hors de portée tant que
`pymc` n'est pas dans l'image et que `Tweety-02` n'a pas de JVM.

## Reproduction

```bash
# 1. un Codespace neuf sur l'image publiee
gh codespace create -R jsboige/CoursIA -b main -m basicLinux32gb \
  -d coursia-parcours --idle-timeout 20m --retention-period 1h

# 2. dans le Codespace : chaque carnet, depuis SON dossier
cd /workspaces/CoursIA/MyIA.AI.Notebooks/Search/Part1-Foundations
python3 -m papermill Search-02-Uninformed-Python.ipynb /tmp/out.ipynb --kernel python3

# 3. le lot complet (20 modules) et ses journaux
#    /workspaces/CoursIA/.parcours-27553/resultats*.jsonl et logs/<module>.log
```

Le lot complet (résolution des chemins, exécution, mesure du temps de mur, relevé de
la cause d'échec) est écrit par les scripts de mesure de la lane, qui vivent **hors du
dépôt** ; les journaux bruts et le relevé des temps sont joints au commentaire de
l'issue [#27553](https://github.com/jsboige/CoursIA/issues/27553).

## Ce que cette page ne dit pas

- Elle ne dit pas que les 15 modules sont **bons pédagogiquement** : elle dit qu'ils
  s'exécutent, et combien de temps ils prennent. Le jugement pédagogique est le pli 3.3.
- Elle ne remplace pas la table v3 : elle en mesure l'état au 01/01/2027 et en montre
  la dérive. La table v3 doit être remise à jour avant d'être reprise.
- Elle ne dit pas que `pymc` doit entrer dans l'image : elle dit que **sans** lui,
  trois carnets ne se jouent pas, et que l'arbitrage de volume est à trancher.
