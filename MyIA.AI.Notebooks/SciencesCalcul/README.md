---
pagetitle: "Sciences et calcul"
---

[← Parcours de notebooks](../README.md)

# Sciences et calcul

Comment passer d'une question scientifique à un calcul que l'on peut contrôler ? Ce parcours rassemble quatre portes d'entrée : les mathématiques construisent des objets et des méthodes ; la physique et la biologie proposent des modèles de phénomènes ; les sciences de l'information étudient ce qu'une machine peut représenter, transmettre et calculer. Les disciplines restent distinctes : un calcul exact, une simulation et une preuve ne répondent pas nécessairement à la même question.

## Comment lire ce README

Choisissez une discipline et ouvrez sa première étape. Les parcours sont indépendants : revenez ensuite aux rapprochements proposés dans les approfondissements.

## Choisir son entrée

| Parcours | Ce qu'on y apprend | Prérequis | Première étape |
|---|---|---|---|
| **Mathématiques** | Calcul symbolique et numérique, équations différentielles, comparaison entre solution exacte, approximation et énoncé formel. | Dérivées et intégration ; Python pour les exemples numériques. | [Parcours Calcul scientifique](Mathematiques/CalculScientifique/README.md), puis [équation différentielle linéaire](Mathematiques/CalculScientifique/Calcul-01-Equation-Differentielle-Lineaire-Python.ipynb) ; le [triangle scalaire](../Physique/Integrales/Integrales-01-Triangle-Scalaire-Python.ipynb) présente les intégrales par plusieurs voies de calcul. |
| **Physique** | Lois de conservation, symétries, intégrales et information quantique : confronter un modèle à un calcul et à ses limites. | Python et calcul différentiel pour débuter ; algèbre linéaire ou mécanique selon la branche. | [Parcours Physique](../Physique/README.md), puis [équation de Burgers et volumes finis](../Physique/Numerique/Numerique-01-Burgers-Volumes-Finis-Python.ipynb). |
| **Biologie** | Croissance des populations, épidémies et structures moléculaires : contrôler un modèle du vivant par une référence indépendante. | Python et équations différentielles pour les dynamiques ; géométrie spatiale pour les structures. | [Bio & Médecine](../BioMedecine/README.md), puis [populations et épidémies](../BioMedecine/Dynamiques/Dynamiques-01-Populations-et-Epidemies-Python.ipynb). |
| **Information et calcul** | Entropie, compression, canaux bruités, automates et complexité : mesurer l'information et le coût des opérations. | Python et probabilités élémentaires pour l'entrée par l'entropie. | [Information et calcul](../InformationCalcul/README.md), puis [entropie et information mutuelle](../InformationCalcul/InformationTheory/InformationTheory-01-Entropie-Et-Information-Mutuelle.ipynb). |

## Approfondissements — relier les parcours

Une équation différentielle relie les dynamiques de population aux modèles physiques : les carnets invitent à comparer une solution de référence et une approximation, sans confondre accord numérique et preuve générale. L'information fournit une autre perspective sur les mêmes questions de représentation et de mesure ; les applications quantiques relient notamment algèbre linéaire, physique et théorie de l'information.

Les séries liées restent à leurs emplacements actuels pendant la construction de ce hub. Les preuves Lean restent dans leurs séries et sont reliées depuis les sujets qu'elles éclairent, sans déplacement de leurs bibliothèques.

## Lean appliqué — classer « apprendre Lean » et « apprendre un sujet en utilisant Lean »

Cette section est le livrable du jalon 2 du hub (Lean appliqué). Elle répond à une question simple : parmi les carnets Lean du dépôt, lesquels enseignent **Lean lui-même**, et lesquels mettent Lean au service d'un **sujet** — les nœuds, une fonction de Riemann, un théorème de Serre, une stratégie de jeu. La réponse sert la navigation : un lecteur qui veut apprendre la théorie des nœuds ne doit pas tomber sur un tutoriel de tactiques.

### La mesure

Commande, depuis la racine du dépôt :

```
git ls-files 'MyIA.AI.Notebooks/**/*Lean*.ipynb' 'MyIA.AI.Notebooks/**/*_lean*.ipynb'
```

Elle rend **259 carnets**. Deux remarques de méthode conditionnent la lecture des chiffres :

- le motif `*Lean*` attrape aussi les **répertoires** nommés `Lean` : le décompte mêle donc des carnets au kernel Lean et des carnets Python ou C# logés dans une série Lean — un carnet de géométrie computée, par exemple. C'est la réalité du dépôt, pas un bruit de mesure ;
- la classification porte sur le **contenu des deux premières cellules markdown** de chaque carnet, jamais sur son nom. Un carnet dont le titre annonce un sujet mais dont l'ouverture est un cours de syntaxe Lean serait mal classé par le nom ; c'est précisément ce que la lecture du contenu évite.

| classe | ce que le carnet enseigne | effectif |
|---|---|---|
| **sujet** | un sujet mathématique, scientifique ou économique, que Lean sert d'instrument | 239 |
| **outil** | Lean lui-même : installation, types dépendants, propositions, quantificateurs, tactiques, Mathlib, intégration d'un assistant, agents de preuve | 13 |
| **ambigu** | les deux à la fois : capstone, atelier, compagnon formel d'un sujet | 7 |

Les **13 carnets « outil »** forment l'arc d'apprentissage de Lean et restent dans la série `SymbolicAI/Lean/` :

- `SymbolicAI/Lean/Lean-01-Setup-Lean-Python.ipynb`
- `SymbolicAI/Lean/Lean-02-Dependent-Types-Lean.ipynb`
- `SymbolicAI/Lean/Lean-03-Propositions-Proofs-Lean.ipynb`
- `SymbolicAI/Lean/Lean-04-Quantifiers-Lean.ipynb`
- `SymbolicAI/Lean/Lean-05-Tactics-Lean.ipynb`
- `SymbolicAI/Lean/Lean-06-Mathlib-Essentials-Lean.ipynb`
- `SymbolicAI/Lean/Lean-07-LLM-Integration-Lean-Python.ipynb`
- `SymbolicAI/Lean/Lean-07b-Examples-Python.ipynb`
- `SymbolicAI/Lean/Lean-08-Agentic-Proving-Python.ipynb`
- `SymbolicAI/Lean/Lean-09-SK-Multi-Agents-Lean-Python.ipynb`
- `SymbolicAI/Lean/Lean-10-LeanDojo.ipynb`
- `SymbolicAI/Lean/Lean-10b-LeanDojo-v2-Pantograph-Lean-Python.ipynb`
- `SymbolicAI/Lean/VERIF/VERIF-01-Confiance-Preuves-Native.ipynb`

Les **cas ambigus** sont laissés à l'arbitrage d'une lecture humaine, pas rangés d'office :

- `SymbolicAI/Lean/Analyse/ANALYSE-11-Synthese-Transverse-Digestions-Python.ipynb` — une synthèse de l'outillage qui porte pourtant les sujets digérés ;
- `SymbolicAI/Lean/Grothendieck/GROTH-03-Atelier-Python.ipynb` — un atelier pratique : de l'outillage sur un sujet ;
- `SymbolicAI/Lean/Grothendieck/GROTH-04-Companion-Lean.ipynb` — le compagnon formel d'un atelier ;
- `SymbolicAI/Lean/Lean-20-Capstone-Digestions-Tao-Python.ipynb` — un capstone qui digère un travail formel ;
- `SymbolicAI/Lean/Lean-20-Capstone-Digestions-Tao-CSharp.ipynb` — le même capstone, jumeau C# ;
- `SymbolicAI/Lean/Lean-37-Capstone-Serre100.ipynb` — le capstone d'une sous-série ;
- `SymbolicAI/Lean/VERIF/VERIF-04-Calibration-Native-Companion.ipynb` — la calibration de la confiance dans les preuves, appliquée à un sujet.

### Comment la classification a été vérifiée

La passe de classification a été exécutée par un sous-agent sur un digest du dépôt (deux premières cellules markdown de chaque carnet), puis **re-vérifiée par la lane** contre ce digest : les 259 chemins du résultat concordent un à un avec ceux du digest, aucun chemin inventé, aucun carnet omis. Trois fragments portaient un artefact de guillemets doublés, sans changement de contenu. Deux cas limites ont été relus dans le digest et confirmés comme « sujet » : le tour des catégories en Mathlib et le tour de Serre en Mathlib — dans les deux, Mathlib est l'instrument, pas le sujet.

### Échantillon retenu

L'échantillon compte **13 carnets « sujet »** répartis sur **douze séries** : `Noeuds`, `Riemann200`, `Serre100`, `Grothendieck`, `Langlands`, `Analyse`, `Geometry`, `JeuDeLaVie`, `Galois`, `GameTheory`, `DecInfer`, `Planners`. Pour chacun, la table donne le chemin actuel, l'entrée proposée dans le hub, et les dépendances à préserver.

####  ancien -> nouveau (echantillon de 13 carnets « sujet »)

| # | chemin actuel | discipline proposee | entree proposee dans le hub |
|---|---|---|---|
| 1 | `MyIA.AI.Notebooks/SymbolicAI/Lean/Noeuds/KNOTS-05-Dynamique-Tresses-CSharp.ipynb` | Geometrie et topologie | `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Noeuds/KNOTS-05-Dynamique-Tresses-CSharp.ipynb` |
| 2 | `MyIA.AI.Notebooks/SymbolicAI/Lean/Riemann200/08-riemann-mapping.ipynb` | Analyse | `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Riemann200/08-riemann-mapping.ipynb` |
| 3 | `MyIA.AI.Notebooks/SymbolicAI/Lean/Serre100/25-groupe-galois-calcule.ipynb` | Arithmetique et algorithmique | `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Serre100/25-groupe-galois-calcule.ipynb` |
| 4 | `MyIA.AI.Notebooks/SymbolicAI/Lean/Grothendieck/GROTH-01-Categories-Mathlib-Lean.ipynb` | Algebre et geometrie | `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Grothendieck/GROTH-01-Categories-Mathlib-Lean.ipynb` |
| 5 | `MyIA.AI.Notebooks/SymbolicAI/Lean/Langlands/02-monstrous-moonshine-invariant-j.ipynb` | Arithmetique et algorithmique | `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Langlands/02-monstrous-moonshine-invariant-j.ipynb` |
| 6 | `MyIA.AI.Notebooks/SymbolicAI/Lean/Analyse/ANALYSE-13-Smoothing-Local-Kakeya.ipynb` | Analyse | `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Analyse/ANALYSE-13-Smoothing-Local-Kakeya.ipynb` |
| 7 | `MyIA.AI.Notebooks/SymbolicAI/Lean/Analyse/ANALYSE-14-Euler-Navier-Stokes-Python.ipynb` | Analyse | `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Analyse/ANALYSE-14-Euler-Navier-Stokes-Python.ipynb` |
| 8 | `MyIA.AI.Notebooks/SymbolicAI/Lean/Geometry/Geometry-05-Pont-Formel-Python.ipynb` | Algebre et geometrie | `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Geometry/Geometry-05-Pont-Formel-Python.ipynb` |
| 9 | `MyIA.AI.Notebooks/SymbolicAI/Lean/JeuDeLaVie/GOL-04-Canons.ipynb` | Combinatoire et algorithmique | `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/JeuDeLaVie/GOL-04-Canons.ipynb` |
| 10 | `MyIA.AI.Notebooks/SymbolicAI/Lean/Galois/GALOIS-01-Probleme-Inverse-M23-Python.ipynb` | Arithmetique et algorithmique | `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Galois/GALOIS-01-Probleme-Inverse-M23-Python.ipynb` |
| 11 | `MyIA.AI.Notebooks/GameTheory/GameTheory-08b-Lean-CombinatorialGames-Lean.ipynb` | Jeux et decision | `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/GameTheory/GameTheory-08b-Lean-CombinatorialGames-Lean.ipynb` |
| 12 | `MyIA.AI.Notebooks/Probas/DecisionTheory/DecInfer/DecInfer-01c-Lean-Coherence.ipynb` | Jeux et decision | `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/DecInfer/DecInfer-01c-Lean-Coherence.ipynb` |
| 13 | `MyIA.AI.Notebooks/SymbolicAI/Planners/02-Classical/Planners-05b-Lean-Relaxation-Lean.ipynb` | Planification | `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Planners/Planners-05b-Lean-Relaxation-Lean.ipynb` |

####  dependances mesurees

| chemin actuel | lac Lean (serie) | reference au lac dans le carnet | jumeau runtime | liens entrants (`git grep`) | PRs ouvertes qui bloquent |
|---|---|---|---|---|---|
| `MyIA.AI.Notebooks/SymbolicAI/Lean/Noeuds/KNOTS-05-Dynamique-Tresses-CSharp.ipynb` | SymbolicAI/Lean/Noeuds/knot_lean | Conway, knot_lean | KNOTS-05-Dynamique-Tresses-Python.ipynb | 5 | #28352, #29053, #29292, #29350, #29366 |
| `MyIA.AI.Notebooks/SymbolicAI/Lean/Riemann200/08-riemann-mapping.ipynb` | SymbolicAI/Lean/Riemann200/riemann200_lean | Memoire1859, riemann200_lean | - | 9 | - |
| `MyIA.AI.Notebooks/SymbolicAI/Lean/Serre100/25-groupe-galois-calcule.ipynb` | SymbolicAI/Lean/Serre100/serre100_lean | aucune reference directe | - | 9 | #29304, #29356, #29413 |
| `MyIA.AI.Notebooks/SymbolicAI/Lean/Grothendieck/GROTH-01-Categories-Mathlib-Lean.ipynb` | SymbolicAI/Lean/Grothendieck/formal_groups_lean, SymbolicAI/Lean/Grothendieck/gkdim_lean, SymbolicAI/Lean/Grothendieck/grothendieck_lean | Adjunction, Basic, CategoryAndSites, Hom, grothendieck_lean | - | 8 | #29053, #29192, #29342 |
| `MyIA.AI.Notebooks/SymbolicAI/Lean/Langlands/02-monstrous-moonshine-invariant-j.ipynb` | SymbolicAI/Lean/Langlands/hecke_lean | aucune reference directe | - | 13 | #29192 |
| `MyIA.AI.Notebooks/SymbolicAI/Lean/Analyse/ANALYSE-13-Smoothing-Local-Kakeya.ipynb` | SymbolicAI/Lean/Analyse/kls_lean | aucune reference directe | ANALYSE-13-Smoothing-Local-Kakeya_en.ipynb | 8 | #28352 |
| `MyIA.AI.Notebooks/SymbolicAI/Lean/Analyse/ANALYSE-14-Euler-Navier-Stokes-Python.ipynb` | SymbolicAI/Lean/Analyse/kls_lean | aucune reference directe | - | 7 | #28352 |
| `MyIA.AI.Notebooks/SymbolicAI/Lean/Geometry/Geometry-05-Pont-Formel-Python.ipynb` | SymbolicAI/Lean/Geometry/geometry_lean | MidpointHypotenuse, Ritt, geometry_lean | - | 8 | #29192 |
| `MyIA.AI.Notebooks/SymbolicAI/Lean/JeuDeLaVie/GOL-04-Canons.ipynb` | SymbolicAI/Lean/JeuDeLaVie/conway_lean | Computation, Life, RLE, conway_lean | - | 9 | #29192 |
| `MyIA.AI.Notebooks/SymbolicAI/Lean/Galois/GALOIS-01-Probleme-Inverse-M23-Python.ipynb` | SymbolicAI/Lean/Galois/galois_lean | AdicCompletionLocalRing, LowerRamificationGroup, M23Lean4Web, galois_lean | - | 16 | #29192, #29341 |
| `MyIA.AI.Notebooks/GameTheory/GameTheory-08b-Lean-CombinatorialGames-Lean.ipynb` | GameTheory/SocialChoice/social_choice_core_lean, GameTheory/assignment_lean, GameTheory/asymmetric_information_lean, GameTheory/conway_cgt_lean, GameTheory/game_theory_lean, GameTheory/minimax_lean, GameTheory/social_choice_lean | Basic | GameTheory-08-CombinatorialGames-CSharp.ipynb, GameTheory-08-CombinatorialGames-Python.ipynb, GameTheory-08-CombinatorialGames-Rust.ipynb, GameTheory-08c-CombinatorialGames-CSharp.ipynb, GameTheory-08c-CombinatorialGames-Python.ipynb | 15 | #26915, #27119, #28250, #28352, #28361, #28427, #28609, #28798, #28967, #29050, #29067, #29069, #29086, #29192, #29207, #29279, #29422 |
| `MyIA.AI.Notebooks/Probas/DecisionTheory/DecInfer/DecInfer-01c-Lean-Coherence.ipynb` | Probas/DecisionTheory/decision_theory_lean | Coherence | - | 13 | #28124, #28352, #29069 |
| `MyIA.AI.Notebooks/SymbolicAI/Planners/02-Classical/Planners-05b-Lean-Relaxation-Lean.ipynb` | SymbolicAI/Planners/planning_lean | Strips, Relaxation, Admissibility | - | 12 | #28352 |

#### Les fichiers qui citent ces carnets

- `KNOTS-05-Dynamique-Tresses-CSharp.ipynb` (5) : COURSE_CATALOG.generated.md, SymbolicAI/Lean/Noeuds/KNOTS-06-Empilements-Cercles-CSharp.ipynb, SymbolicAI/Lean/Noeuds/README.md, _quarto.yml, docs/curriculum/ia-symbolique.md
- `08-riemann-mapping.ipynb` (9) : COURSE_CATALOG.generated.md, SymbolicAI/Lean/Noeuds/KNOTS-06-Empilements-Cercles-CSharp.ipynb, SymbolicAI/Lean/Noeuds/KNOTS-06-Empilements-Cercles-Python.ipynb, SymbolicAI/Lean/Riemann200/07-geometrie-riemannienne.ipynb, SymbolicAI/Lean/Riemann200/09-riemann-lebesgue-fourier.ipynb, SymbolicAI/Lean/Riemann200/README.md
- `25-groupe-galois-calcule.ipynb` (9) : COURSE_CATALOG.generated.md, SymbolicAI/Lean/Langlands/07-chabauty-kim-iwasawa-python.ipynb, SymbolicAI/Lean/Langlands/README.md, SymbolicAI/Lean/Serre100/24-hasse-minkowski-principe-local-global.ipynb, SymbolicAI/Lean/Serre100/26-trois-carres-legendre.ipynb, SymbolicAI/Lean/Serre100/README.md
- `GROTH-01-Categories-Mathlib-Lean.ipynb` (8) : COURSE_CATALOG.generated.md, SymbolicAI/Lean/Grothendieck/GROTH-05-MvPowerSeries-Lean.ipynb, SymbolicAI/Lean/Grothendieck/GROTH-07-Capacity-Python.ipynb, SymbolicAI/Lean/Grothendieck/README.md, SymbolicAI/Lean/Langlands/README.md, SymbolicAI/Lean/README.md
- `02-monstrous-moonshine-invariant-j.ipynb` (13) : COURSE_CATALOG.generated.md, SymbolicAI/Lean/Langlands/01-formes-modulaires-sl2z-hecke.ipynb, SymbolicAI/Lean/Langlands/03-chaine-de-modularite-vers-fermat.ipynb, SymbolicAI/Lean/Langlands/04-umbral-moonshine-reseaux-niemeier.ipynb, SymbolicAI/Lean/Langlands/README.md, SymbolicAI/Lean/Lean-15-Lean-Grothendieck-Visuel-Python.ipynb
- `ANALYSE-13-Smoothing-Local-Kakeya.ipynb` (8) : COURSE_CATALOG.generated.md, SymbolicAI/Lean/Analyse/ANALYSE-12-Comptage-Matching-Lean-Python.ipynb, SymbolicAI/Lean/Analyse/ANALYSE-13-Smoothing-Local-Kakeya_en.ipynb, SymbolicAI/Lean/Analyse/README.md, SymbolicAI/Lean/Lean-20-Capstone-Digestions-Tao-CSharp.ipynb, SymbolicAI/Lean/Lean-20-Capstone-Digestions-Tao-Python.ipynb
- `ANALYSE-14-Euler-Navier-Stokes-Python.ipynb` (7) : COURSE_CATALOG.generated.md, SymbolicAI/Lean/Analyse/README.md, SymbolicAI/Lean/README.md, SymbolicAI/Lean/Riemann200/10-ondes-riemann.ipynb, _quarto.yml, docs/curriculum/ia-symbolique.md
- `Geometry-05-Pont-Formel-Python.ipynb` (8) : COURSE_CATALOG.generated.md, SymbolicAI/Lean/Geometry/Geometry-02b-Saturation-Nullstellensatz-Python.ipynb, SymbolicAI/Lean/Geometry/Geometry-04b-IMO-AG-30-Python.ipynb, SymbolicAI/Lean/Geometry/README.md, SymbolicAI/README.md, _quarto.yml
- `GOL-04-Canons.ipynb` (9) : COURSE_CATALOG.generated.md, InformationCalcul/Complexity/COURSE-BUSY-BEAVER.md, SymbolicAI/Lean/JeuDeLaVie/GOL-03-Vie-Native.ipynb, SymbolicAI/Lean/JeuDeLaVie/GOL-05-Pattern-Tour.ipynb, SymbolicAI/Lean/JeuDeLaVie/README.md, SymbolicAI/Lean/Lean-39-Capstone-GOL.ipynb
- `GALOIS-01-Probleme-Inverse-M23-Python.ipynb` (16) : COURSE_CATALOG.generated.md, SymbolicAI/Lean/Galois/README.md, SymbolicAI/Lean/Galois/galois_lean/README.md, SymbolicAI/Lean/Grothendieck/GROTH-02-Tribut-Python.ipynb, SymbolicAI/Lean/Langlands/README.md, SymbolicAI/Lean/Lean-21-Capstone-MIMO-Python.ipynb
- `GameTheory-08b-Lean-CombinatorialGames-Lean.ipynb` (15) : COURSE_CATALOG.generated.md, GameTheory/GameTheory-08-CombinatorialGames-Python.ipynb, GameTheory/GameTheory-08-CombinatorialGames-Rust.ipynb, GameTheory/GameTheory-08c-CombinatorialGames-CSharp.ipynb, GameTheory/GameTheory-08c-CombinatorialGames-Python.ipynb, GameTheory/GameTheory-08d-Lean-CGT-Lean.ipynb
- `DecInfer-01c-Lean-Coherence.ipynb` (13) : COURSE_CATALOG.generated.md, Probas/DecisionTheory/Actuariat/README.md, Probas/DecisionTheory/DecInfer/DecInfer-01-Utility-Foundations.ipynb, Probas/DecisionTheory/DecInfer/DecInfer-01b-Lean-ExpectedUtility.ipynb, Probas/DecisionTheory/DecInfer/README.md, Probas/DecisionTheory/DecPyMC/README.md
- `Planners-05b-Lean-Relaxation-Lean.ipynb` (12) : COURSE_CATALOG.generated.md, SymbolicAI/Planners/02-Classical/Planners-05-Heuristics-Python.ipynb, SymbolicAI/Planners/02-Classical/Planners-05c-Differentiel-Atteignabilite-CSharp.ipynb, SymbolicAI/Planners/02-Classical/Planners-05c-Differentiel-Atteignabilite-Python.ipynb, SymbolicAI/Planners/02-Classical/Planners-05c-Differentiel-Atteignabilite-Rust.ipynb, SymbolicAI/Planners/02-Classical/README.md

### Ce qui bloquerait chaque fournée

Le nombre de PRs ouvertes qui touchent les carnets Lean se compte de trois façons, et les trois chiffres diffèrent — c'est le critère qu'il faut citer, pas un total :

| critère | PRs ouvertes |
|---|---|
| touchant au moins un des 259 carnets listés par la commande | 13 |
| touchant `MyIA.AI.Notebooks/SymbolicAI/Lean/` | 15 |
| touchant un chemin dont le nom contient `Lean` (jumeaux et lacs hors de la série) | 20 |

Le dispatch annonçait dix-huit PRs ouvertes sur `SymbolicAI/Lean/` : la mesure ne retrouve ce nombre sous aucun des trois critères ci-dessus, et le tableau des dépendances cite les PRs **par numéro** pour chaque carnet, de sorte que la fournée puisse être vérifiée ligne à ligne au moment où elle est ouverte. Les PRs les plus présentes sont `#29192` (renommage des suffixes de noyau sur un large front Lean) et `#28352` (balayage du résidu de découverte), qui toucheront plusieurs séries de l'échantillon.

### Rien n'a été déplacé

Cette section est une **table**, pas un déplacement : aucun carnet n'a bougé, aucun lac de preuve n'a bougé. Les libs de preuve restent dans leurs séries — un lac ne se déplace pas pour un changement de navigation — et les liens entrants sont comptés pour que la fournée qui appliquera la table puisse les réécrire un à un.

