---
pagetitle: "Sciences et calcul"
---

[← Parcours de notebooks](../README.md)

# Sciences et calcul

Comment passer d'une question scientifique à un calcul que l'on peut contrôler ? Ce parcours rassemble cinq portes d'entrée : les mathématiques construisent des objets et des méthodes ; la physique et la biologie proposent des modèles de phénomènes ; les sciences de l'information étudient ce qu'une machine peut représenter, transmettre et calculer ; le droit apporte des règles écrites, dont la formalisation mesure ce que la mécanisation peut trouver — et ce qu'elle ne peut pas décider. Les disciplines restent distinctes : un calcul exact, une simulation et une preuve ne répondent pas nécessairement à la même question.

## Comment lire ce README

Choisissez une discipline et ouvrez sa première étape. Les parcours sont indépendants : revenez ensuite aux rapprochements proposés dans les approfondissements. La [carte Sciences et calcul](index.qmd) présente les cinq entrées et leurs prérequis.

## Choisir son entrée

| Parcours | Ce qu'on y apprend | Prérequis | Première étape |
|---|---|---|---|
| **Mathématiques** | Objets et structures : l'énoncé exact d'un problème, sa solution fermée, et ce qu'une preuve ajoute au calcul. Le parcours se construit ; le calcul exact s'apprend avec l'outil, dans la série SymPy. | Dérivées et intégration ; Python pour les exemples numériques. | L'outil d'abord : la [série SymPy](../SymbolicAI/SymPy/README.md), dont l'étape sur [l'équation différentielle linéaire](../SymbolicAI/SymPy/SymPy-05-Equation-Differentielle-Lineaire-Python.ipynb) obtient une forme close, la contrôle et mesure l'écart d'un solveur ; le [triangle scalaire](../Physique/Integrales/Integrales-01-Triangle-Scalaire-Python.ipynb) présente les intégrales par plusieurs voies de calcul. |
| **Physique** | Lois de conservation, symétries, intégrales et information quantique : confronter un modèle à un calcul et à ses limites. | Python et calcul différentiel pour débuter ; algèbre linéaire ou mécanique selon la branche. | [Parcours Physique](../Physique/README.md), puis [équation de Burgers et volumes finis](../Physique/Numerique/Numerique-01-Burgers-Volumes-Finis-Python.ipynb). |
| **Biologie** | Croissance des populations, épidémies et structures moléculaires : contrôler un modèle du vivant par une référence indépendante. | Python et équations différentielles pour les dynamiques ; géométrie spatiale pour les structures. | [Bio & Médecine](Biologie/README.md), puis [populations et épidémies](Biologie/Dynamiques/Dynamiques-01-Populations-et-Epidemies-Python.ipynb). |
| **Information et calcul** | Entropie, compression, canaux bruités, automates et complexité : mesurer l'information et le coût des opérations. | Python et probabilités élémentaires pour l'entrée par l'entropie. | [Information et calcul](../InformationCalcul/README.md), puis [entropie et information mutuelle](../InformationCalcul/InformationTheory/InformationTheory-01-Entropie-Et-Information-Mutuelle.ipynb). |
| **Droit** | Règles écrites traduites en hypothèses déclarées : frontières de conformité, chaînes maximales et témoins — et la frontière où l'interprétation, qui n'est pas un calcul, commence. | Python et logique élémentaire. | [Droit](Droit/README.md), pilote de la recette [#29888](https://github.com/jsboige/CoursIA/issues/29888), puis [successions de CDD, recherche bornée](Droit/Droit-01-Successions-CDD-Recherche-Bornee-Python.ipynb). |

## Approfondissements — relier les parcours

Une équation différentielle relie les dynamiques de population aux modèles physiques : les carnets invitent à comparer une solution de référence et une approximation, sans confondre accord numérique et preuve générale. L'information fournit une autre perspective sur les mêmes questions de représentation et de mesure ; les applications quantiques relient notamment algèbre linéaire, physique et théorie de l'information.

Les séries liées restent à leurs emplacements actuels pendant la construction de ce hub. Les preuves Lean restent dans leurs séries et sont reliées depuis les sujets qu'elles éclairent, sans déplacement de leurs bibliothèques.

Le calcul exact a sa série d'outil dans la famille SymbolicAI : [SymPy](../SymbolicAI/SymPy/README.md) apprend à construire, transformer et résoudre des expressions, puis à passer au numérique et à lire une preuve. Les carnets de ce hub s'en servent ; ils n'enseignent pas l'outil.

## Lean appliqué — apprendre Lean, ou apprendre un sujet avec Lean

Parmi les carnets Lean du dépôt, deux familles se distinguent : ceux qui enseignent **Lean lui-même** — installation, types dépendants, propositions, quantificateurs, tactiques, Mathlib, intégration d'un assistant, agents de preuve — et ceux qui **mettent Lean au service d'un sujet** : les nœuds, une fonction de Riemann, un théorème de Serre, une stratégie de jeu. Cette section donne l'entrée de chaque famille, pour que le lecteur arrive au bon carnet.

### Apprendre Lean

L'arc d'apprentissage de Lean, dans l'ordre :

1. [Lean-01-Setup-Lean](../SymbolicAI/Lean/Lean-01-Setup-Lean-Python.ipynb)
2. [Lean-02-Dependent-Types-Lean](../SymbolicAI/Lean/Lean-02-Dependent-Types-Lean.ipynb)
3. [Lean-03-Propositions-Proofs-Lean](../SymbolicAI/Lean/Lean-03-Propositions-Proofs-Lean.ipynb)
4. [Lean-04-Quantifiers-Lean](../SymbolicAI/Lean/Lean-04-Quantifiers-Lean.ipynb)
5. [Lean-05-Tactics-Lean](../SymbolicAI/Lean/Lean-05-Tactics-Lean.ipynb)
6. [Lean-06-Mathlib-Essentials-Lean](../SymbolicAI/Lean/Lean-06-Mathlib-Essentials-Lean.ipynb)
7. [Lean-07-LLM-Integration-Lean-Python](../SymbolicAI/Lean/Lean-07-LLM-Integration-Lean-Python.ipynb)
8. [Lean-07b-Examples-Python](../SymbolicAI/Lean/Lean-07b-Examples-Python.ipynb)
9. [Lean-08-Agentic-Proving-Python](../SymbolicAI/Lean/Lean-08-Agentic-Proving-Python.ipynb)
10. [Lean-09-SK-Multi-Agents-Lean-Python](../SymbolicAI/Lean/Lean-09-SK-Multi-Agents-Lean-Python.ipynb)
11. [Lean-10-LeanDojo](../SymbolicAI/Lean/Lean-10-LeanDojo.ipynb)
12. [Lean-10b-LeanDojo-v2-Pantograph-Lean-Python](../SymbolicAI/Lean/Lean-10b-LeanDojo-v2-Pantograph-Lean-Python.ipynb)
13. [VERIF-01-Confiance-Preuves-Native](../SymbolicAI/Lean/VERIF/VERIF-01-Confiance-Preuves-Native.ipynb)

### Apprendre un sujet avec Lean

Par série, un carnet où Lean sert un sujet :

- **Nœuds** — [KNOTS-05-Dynamique-Tresses-CSharp](../SymbolicAI/Lean/Noeuds/KNOTS-05-Dynamique-Tresses-CSharp.ipynb)
- **Riemann 200** — [08-riemann-mapping](../SymbolicAI/Lean/Riemann200/08-riemann-mapping.ipynb)
- **Serre 100** — [25-groupe-galois-calcule](../SymbolicAI/Lean/Serre100/25-groupe-galois-calcule.ipynb)
- **Grothendieck** — [GROTH-01-Categories-Mathlib-Lean](../SymbolicAI/Lean/Grothendieck/GROTH-01-Categories-Mathlib-Lean.ipynb)
- **Langlands** — [02-monstrous-moonshine-invariant-j](../SymbolicAI/Lean/Langlands/02-monstrous-moonshine-invariant-j.ipynb)
- **Analyse** — [ANALYSE-13-Smoothing-Local-Kakeya](../SymbolicAI/Lean/Analyse/ANALYSE-13-Smoothing-Local-Kakeya.ipynb) · [ANALYSE-14-Euler-Navier-Stokes-Python](../SymbolicAI/Lean/Analyse/ANALYSE-14-Euler-Navier-Stokes-Python.ipynb)
- **Géométrie** — [Geometry-05-Pont-Formel-Python](../SymbolicAI/Lean/Geometry/Geometry-05-Pont-Formel-Python.ipynb)
- **Jeu de la vie** — [GOL-04-Canons](../SymbolicAI/Lean/JeuDeLaVie/GOL-04-Canons.ipynb)
- **Galois** — [GALOIS-01-Probleme-Inverse-M23-Python](../SymbolicAI/Lean/Galois/GALOIS-01-Probleme-Inverse-M23-Python.ipynb)
- **Théorie des jeux** — [GameTheory-08b-Lean-CombinatorialGames-Lean](../GameTheory/GameTheory-08b-Lean-CombinatorialGames-Lean.ipynb)
- **Théorie de la décision** — [DecInfer-01c-Lean-Coherence](../Probas/DecisionTheory/DecInfer/DecInfer-01c-Lean-Coherence.ipynb)
- **Planification** — [Planners-05b-Lean-Relaxation-Lean](../SymbolicAI/Planners/02-Classical/Planners-05b-Lean-Relaxation-Lean.ipynb)

### À la frontière des deux

Quelques carnets mêlent l'outillage et un sujet — capstones, ateliers, compagnons formels :

- [ANALYSE-11-Synthese-Transverse-Digestions-Python](../SymbolicAI/Lean/Analyse/ANALYSE-11-Synthese-Transverse-Digestions-Python.ipynb) — une synthèse de l'outillage qui porte les sujets digérés
- [GROTH-03-Atelier-Python](../SymbolicAI/Lean/Grothendieck/GROTH-03-Atelier-Python.ipynb) — un atelier pratique sur un sujet
- [GROTH-04-Companion-Lean](../SymbolicAI/Lean/Grothendieck/GROTH-04-Companion-Lean.ipynb) — le compagnon formel d'un atelier
- [Lean-20-Capstone-Digestions-Tao-Python](../SymbolicAI/Lean/Lean-20-Capstone-Digestions-Tao-Python.ipynb) — un capstone qui digère un travail formel
- [Lean-20-Capstone-Digestions-Tao-CSharp](../SymbolicAI/Lean/Lean-20-Capstone-Digestions-Tao-CSharp.ipynb) — le même capstone, en C#
- [Lean-37-Capstone-Serre100](../SymbolicAI/Lean/Lean-37-Capstone-Serre100.ipynb) — le capstone d'une sous-série
- [VERIF-04-Calibration-Native-Companion](../SymbolicAI/Lean/VERIF/VERIF-04-Calibration-Native-Companion.ipynb) — la calibration de la confiance dans les preuves, appliquée à un sujet
