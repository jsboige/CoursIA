# Le parcours phare : un chemin court qui se joue de bout en bout

<!-- Fichier généré par scripts/notebook_tools/build_parcours_phare.py — ne pas éditer à la main. -->

Le parcours phare n'ajoute **aucun carnet** au dépôt : il assemble des carnets qui
existent déjà, dans un ordre, et il ne promet que ce qui a été **exécuté pour de
vrai**. Chaque module a tourné de bout en bout dans un Codespace neuf, sans
installation et sans clé d'API ; le temps affiché est le temps de mur mesuré, et le
résultat obtenu est le carnet entier — jamais une sortie de repli.

Cette page est l'**accueil** du parcours. La **mesure** qui la fonde, module par
module, est dans [la page de mesure](../reference/parcours-phare.md) ; les deux pages
lisent le même artefact, `docs/reference/parcours-phare-mesures.json`.

[![Ouvrir dans GitHub Codespaces](https://github.com/codespaces/badge.svg)](https://github.com/codespaces/new?hide_repo_select=true&repo=jsboige%2FCoursIA&ref=main&machine=basicLinux32gb&devcontainer_path=.devcontainer%2Fdevcontainer.json){.parcours-cta}

**En bref**

| Élément | Valeur |
|---|---|
| Carnets jouables de bout en bout | **15** |
| Modules mesurés au total | 20 |
| Modules qui ne se jouent pas encore | 5 |
| Temps de carnet cumulé | **3 min 06 s** |
| Machine de mesure | `basicLinux32gb` |
| Image | `ghcr.io/jsboige/coursia-learning:codespaces` |
| Noyau | `python3` (3.12.3) |
| Clés d'API | **aucune** |
| Mesure du | 01/01/2027 |

## Prérequis

Le parcours demande deux choses : un environnement et un niveau.

**L'environnement** est mesuré. Un Codespace neuf sur l'image de la mesure — le
bouton ci-dessus l'ouvre —, le noyau `python3`, aucune clé d'API, aucune
installation préalable : c'est l'environnement dans lequel chaque module a tourné.
Le carnet se lance **depuis son dossier**, jamais depuis la racine du dépôt (voir
[Comment lancer un carnet](#comment-lancer-un-carnet)).

**Le niveau**, lui, n'est pas mesuré : il vient du référentiel des niveaux de
sortie, [`niveaux.json`](niveaux.json). Le référentiel classe
2 des 15 modules du parcours :

| Module | Strate | Prérequis |
|---|---|---|
| Search-02-Uninformed | decouverte | — |
| MLC-03-Regression-lineaire-logistique | licence | decouverte |

Les 13 autres modules du parcours ne sont pas encore classés par le référentiel : cette page ne leur attribue aucun niveau.

## Ce qu'on y construit

Quatre mouvements, quatre gestes. Chacun part d'un carnet qui existe déjà et se
termine par un résultat que le lecteur peut rejouer dans le même environnement.

### 1. Chercher dans un espace d'états

Formuler un problème en états et en actions, puis le résoudre : recherche non
informée, recherche informée, recherche adversariale, puis métaheuristiques. C'est le
geste de base de toute l'IA appliquée — formuler, explorer, arbitrer.

Modules : `Search-02-Uninformed`, `Search-03-Informed`, `Search-06-AdversarialSearch`, `Search-11-Metaheuristics`

### 2. Dire le problème à une machine

Le même problème, écrit pour une machine : des contraintes pour le solveur SMT, des
règles pour le web sémantique, une justification pour la maintenance de vérité, un
plan pour le planificateur, une propriété pour la vérification formelle de contrats.

Modules : `Z3-01-Introduction`, `SW-06-RDFS`, `Argumentation-06-JTMS`, `Planners-02-PDDL-Basics`, `SC-14-Formal-Verification`

### 3. Décider et jouer

Décider et jouer : les processus de décision markoviens (planification, contrôle) d'un
côté, les jeux en forme normale, en forme étendue et bayésiens de l'autre. La décision
et le jeu sont le même problème vu de deux angles.

Modules : `DecPyMC-07-Sequential`, `GameTheory-02-NormalForm`, `GameTheory-07-ExtensiveForm`, `GameTheory-11-BayesianGames`

### 4. Apprendre à partir de données

Le dernier mouvement est le plus court : la régression linéaire et logistique, puis
l'apprentissage logique (la recherche par espace de versions). Le lien entre les deux
est celui du dépôt entier — la donnée et le formalisme se répondent.

Modules : `MLC-03-Regression-lineaire-logistique`, `SL-01-LogicalLearning`

## Les modules, dans l'ordre du parcours

L'ordre est celui qui a été joué, du premier carnet au dernier. La colonne
**Lancer** ouvre le Codespace dans lequel la mesure a été prise ; la colonne
**Dossier** dit où ouvrir le carnet, et le nom du module mène à sa page sur le site.

| # | Module | Dossier | Temps | Lancer |
|---|---|---|---|---|
| 1 | [Search-02-Uninformed](../../MyIA.AI.Notebooks/Search/Part1-Foundations/Search-02-Uninformed-Python.ipynb) | `Search/Part1-Foundations` | 22 s | [Codespaces](https://github.com/codespaces/new?hide_repo_select=true&repo=jsboige%2FCoursIA&ref=main&machine=basicLinux32gb&devcontainer_path=.devcontainer%2Fdevcontainer.json){.btn .btn-primary} |
| 2 | [Search-03-Informed](../../MyIA.AI.Notebooks/Search/Part1-Foundations/Search-03-Informed-Python.ipynb) | `Search/Part1-Foundations` | 15 s | [Codespaces](https://github.com/codespaces/new?hide_repo_select=true&repo=jsboige%2FCoursIA&ref=main&machine=basicLinux32gb&devcontainer_path=.devcontainer%2Fdevcontainer.json){.btn .btn-primary} |
| 3 | [Search-06-AdversarialSearch](../../MyIA.AI.Notebooks/Search/Part1-Foundations/Search-06-AdversarialSearch-Python.ipynb) | `Search/Part1-Foundations` | 18 s | [Codespaces](https://github.com/codespaces/new?hide_repo_select=true&repo=jsboige%2FCoursIA&ref=main&machine=basicLinux32gb&devcontainer_path=.devcontainer%2Fdevcontainer.json){.btn .btn-primary} |
| 4 | [Search-11-Metaheuristics](../../MyIA.AI.Notebooks/Search/Part1-Foundations/Search-11-Metaheuristics-Python.ipynb) | `Search/Part1-Foundations` | 48 s | [Codespaces](https://github.com/codespaces/new?hide_repo_select=true&repo=jsboige%2FCoursIA&ref=main&machine=basicLinux32gb&devcontainer_path=.devcontainer%2Fdevcontainer.json){.btn .btn-primary} |
| 5 | [Z3-01-Introduction](../../MyIA.AI.Notebooks/SymbolicAI/SolveursSMT/Z3/Z3-01-Introduction-Python.ipynb) | `SymbolicAI/SolveursSMT/Z3` | 15 s | [Codespaces](https://github.com/codespaces/new?hide_repo_select=true&repo=jsboige%2FCoursIA&ref=main&machine=basicLinux32gb&devcontainer_path=.devcontainer%2Fdevcontainer.json){.btn .btn-primary} |
| 6 | [SW-06-RDFS](../../MyIA.AI.Notebooks/SymbolicAI/SemanticWeb/SW-06-RDFS-Python.ipynb) | `SymbolicAI/SemanticWeb` | 5 s | [Codespaces](https://github.com/codespaces/new?hide_repo_select=true&repo=jsboige%2FCoursIA&ref=main&machine=basicLinux32gb&devcontainer_path=.devcontainer%2Fdevcontainer.json){.btn .btn-primary} |
| 7 | [Argumentation-06-JTMS](../../MyIA.AI.Notebooks/SymbolicAI/ArgumentAnalysis/Argumentation-06-JTMS/Argumentation-06-JTMS-Python.ipynb) | `SymbolicAI/ArgumentAnalysis/Argumentation-06-JTMS` | 5 s | [Codespaces](https://github.com/codespaces/new?hide_repo_select=true&repo=jsboige%2FCoursIA&ref=main&machine=basicLinux32gb&devcontainer_path=.devcontainer%2Fdevcontainer.json){.btn .btn-primary} |
| 8 | [Planners-02-PDDL-Basics](../../MyIA.AI.Notebooks/SymbolicAI/Planners/01-Foundation/Planners-02-PDDL-Basics-Python.ipynb) | `SymbolicAI/Planners/01-Foundation` | 3 s | [Codespaces](https://github.com/codespaces/new?hide_repo_select=true&repo=jsboige%2FCoursIA&ref=main&machine=basicLinux32gb&devcontainer_path=.devcontainer%2Fdevcontainer.json){.btn .btn-primary} |
| 9 | [SC-14-Formal-Verification](../../MyIA.AI.Notebooks/SymbolicAI/SmartContracts/03-Foundry-Testing/SC-14-Formal-Verification-Python.ipynb) | `SymbolicAI/SmartContracts/03-Foundry-Testing` | 5 s | [Codespaces](https://github.com/codespaces/new?hide_repo_select=true&repo=jsboige%2FCoursIA&ref=main&machine=basicLinux32gb&devcontainer_path=.devcontainer%2Fdevcontainer.json){.btn .btn-primary} |
| 10 | [DecPyMC-07-Sequential](../../MyIA.AI.Notebooks/Probas/DecisionTheory/DecPyMC/DecPyMC-07-Sequential-Python.ipynb) | `Probas/DecisionTheory/DecPyMC` | 8 s | [Codespaces](https://github.com/codespaces/new?hide_repo_select=true&repo=jsboige%2FCoursIA&ref=main&machine=basicLinux32gb&devcontainer_path=.devcontainer%2Fdevcontainer.json){.btn .btn-primary} |
| 11 | [GameTheory-02-NormalForm](../../MyIA.AI.Notebooks/GameTheory/GameTheory-02-NormalForm-Python.ipynb) | `GameTheory` | 13 s | [Codespaces](https://github.com/codespaces/new?hide_repo_select=true&repo=jsboige%2FCoursIA&ref=main&machine=basicLinux32gb&devcontainer_path=.devcontainer%2Fdevcontainer.json){.btn .btn-primary} |
| 12 | [GameTheory-07-ExtensiveForm](../../MyIA.AI.Notebooks/GameTheory/GameTheory-07-ExtensiveForm-Python.ipynb) | `GameTheory` | 5 s | [Codespaces](https://github.com/codespaces/new?hide_repo_select=true&repo=jsboige%2FCoursIA&ref=main&machine=basicLinux32gb&devcontainer_path=.devcontainer%2Fdevcontainer.json){.btn .btn-primary} |
| 13 | [GameTheory-11-BayesianGames](../../MyIA.AI.Notebooks/GameTheory/GameTheory-11-BayesianGames-Python.ipynb) | `GameTheory` | 5 s | [Codespaces](https://github.com/codespaces/new?hide_repo_select=true&repo=jsboige%2FCoursIA&ref=main&machine=basicLinux32gb&devcontainer_path=.devcontainer%2Fdevcontainer.json){.btn .btn-primary} |
| 14 | [MLC-03-Regression-lineaire-logistique](../../MyIA.AI.Notebooks/ML/DataScienceWithAgents/02-ML-Cours/MLC-03-Regression-lineaire-logistique-Python.ipynb) | `ML/DataScienceWithAgents/02-ML-Cours` | 15 s | [Codespaces](https://github.com/codespaces/new?hide_repo_select=true&repo=jsboige%2FCoursIA&ref=main&machine=basicLinux32gb&devcontainer_path=.devcontainer%2Fdevcontainer.json){.btn .btn-primary} |
| 15 | [SL-01-LogicalLearning](../../MyIA.AI.Notebooks/ML/ApprentissageSymbolique/SL-01-LogicalLearning-Python.ipynb) | `ML/ApprentissageSymbolique` | 4 s | [Codespaces](https://github.com/codespaces/new?hide_repo_select=true&repo=jsboige%2FCoursIA&ref=main&machine=basicLinux32gb&devcontainer_path=.devcontainer%2Fdevcontainer.json){.btn .btn-primary} |

## Comment lancer un carnet

1. Ouvrir un Codespace avec le bouton ci-dessus, ou avec celui de la ligne du
   module visé — c'est l'environnement dans lequel la mesure a été prise.
2. Ouvrir le carnet **depuis son dossier**, jamais depuis la racine du dépôt :
   5 carnets du parcours échouent lancés depuis la racine, et
   passent lancés depuis leur propre dossier. Le carnet le demande lui-même.
3. Exécuter toutes les cellules, avec le noyau `python3`.

En ligne de commande, dans le dossier du carnet :

```bash
python3 -m papermill <carnet> <sortie> --kernel python3
```

## Ce qui ne se joue pas encore

5 modules ne se jouent pas encore. La page ne les maquille pas :
elle dit de quelle nature est l'obstacle.

| Nature de l'obstacle | Modules |
|---|---|
| image + **repli dans le carnet** | 1 |
| image | 3 |
| carnet | 1 |

Les obstacles ne sont pas du même ordre : l'**image** du Codespace (elle ne porte ni
`pymc` — 3 carnets en dépendent — ni la JVM qu'exige un carnet), le
**carnet** lui-même (l'un d'eux installe ses dépendances à l'exécution, ce que
l'environnement géré refuse), et le **repli** (le carnet qui exige la JVM lève une
erreur au lieu de s'exécuter). La cause mesurée de chaque obstacle, module par
module, est dans [la page de mesure](../reference/parcours-phare.md#trois-obstacles-trois-mesures).

## Ce que cette page ne dit pas

- Elle ne dit pas que le temps affiché est un temps d'**apprentissage** : c'est le
  temps de mur du carnet, noyau compris, sur la machine de mesure.
- Elle ne dit pas que les modules jouables sont **pédagogiquement** complets : ce
  jugement n'est pas dans l'artefact de mesure, qui ne le porte pas.
- Elle ne dit pas ce qu'il faut ajouter à l'image : l'arbitrage de volume (`pymc`,
  une JVM) appartient au mainteneur.
- Elle ne remplace pas la table de sélection des carnets : elle donne un **ordre**
  qui a été exécuté.

## Retrouver la mesure

- La page de mesure, module par module :
  [parcours-phare.md](../reference/parcours-phare.md).
- L'artefact qui fonde les deux pages :
  `docs/reference/parcours-phare-mesures.json`.
- Les issues : [#27554](https://github.com/jsboige/CoursIA/issues/27554) (cette
  page), [#27553](https://github.com/jsboige/CoursIA/issues/27553) (la mesure),
  [#27552](https://github.com/jsboige/CoursIA/issues/27552) (la table de sélection),
  [#27543](https://github.com/jsboige/CoursIA/issues/27543) (l'Epic).
- La base de la mesure : `main` = `dbaee2537d7`, le 01/01/2027.
- Rejouer le contrôle :

```bash
python scripts/notebook_tools/build_parcours_phare.py --check
```

La page est **générée** : la modifier à la main est sans effet, le contrôle
`--check` la régénère et compare. Un module renommé ou déplacé rend le contrôle
rouge — c'est voulu : une table qui cite des chemins périmés ne se joue pas.
