---
pagetitle: "PhysiqueML — apprendre avec les lois physiques"
---

[↑ Parcours de notebooks](../README.md)

**AI-assisted, human-curated** — cette série a été préparée avec l'aide d'outils d'IA, puis relue, rejouée et organisée pour l'enseignement. Les méthodes et exemples ont leurs auteurs propres : cette curation ne revendique pas leur invention.

## Provenance et résultats honnêtes

Le point de départ est le dépôt [Physics ML: The Classic Examples](https://github.com/ktgster/physics-informed-ml), dont le README et les sources de référence sont conservés hors du dépôt pour vérifier leur provenance. Ce dépôt amont est publié sous licence MIT. Son README signale aussi une adaptation de l'exemple « spiral » de `torchdiffeq` (copyright 2018 Ricky Tian Qi Chen, MIT) ; si cette adaptation est reprise dans un carnet CoursIA, son avis tiers doit accompagner ce carnet. La licence amont ne remplace ni les crédits aux auteurs des méthodes ni les avis de tiers.

Les résultats présentés ici sont rejoués dans CoursIA avant publication ; ils ne sont pas repris comme s'ils avaient été mesurés dans notre environnement. Chaque carnet se termine par une lecture explicite de **ce que l'expérience permet de conclure**, notamment lorsque la méthode sous-performe ou que le résultat diffère de la source. Une concordance sur un exemple ne vaut pas validation générale de la méthode. Les conditions, paramètres, sorties et limites doivent rester visibles.

Le tableau ci-dessous cartographie les 21 entrées de la source (00–20) vers des ressources déjà présentes dans CoursIA. Il s'agit d'une carte de prérequis, de comparaison ou de référence, **pas d'une déclaration que les 21 carnets source sont déjà portés ici**. Les socles liés ne sont pas réécrits dans cette série.

## Parcours et cartographie des 21 méthodes

| Nº | Méthode et exemple de la source | Socle CoursIA existant — lien de comparaison, pas de duplication |
|---:|---|---|
| 00 | Révision mathématique : SVD, moindres carrés, EDO, différences finies, FFT, conditionnement gaussien et autodiff | [SignalProcessing-01](../../Informatique/SignalProcessing/SignalProcessing-01-Le-Signal-Dans-Le-Domaine-Frequentiel-Python.ipynb) à [SignalProcessing-06](../../Informatique/SignalProcessing/SignalProcessing-06-Le-Signal-Multidimensionnel-Image-Python.ipynb) pour le signal et la FFT ; [Numérique-01](../Numerique/Numerique-01-Burgers-Volumes-Finis-Python.ipynb) pour le calcul numérique |
| 01 | Solveurs numériques : oscillateur harmonique, Van der Pol, équation de la chaleur | [Numérique-01](../Numerique/Numerique-01-Burgers-Volumes-Finis-Python.ipynb) et [Numérique-01b](../Numerique/Numerique-01b-Schemas-Ordre-Deux-MUSCL-Richtmyer-Python.ipynb) |
| 02 | POD et DMD : sillage de von Kármán, DMD de Hankel sur Van der Pol | [Dynamiques-01](../../Biologie/Dynamiques/Dynamiques-01-Populations-et-Epidemies-Python.ipynb) — systèmes dynamiques comme point de comparaison |
| 03 | SINDy : systèmes de Lorenz et pendule | [Dynamiques-01](../../Biologie/Dynamiques/Dynamiques-01-Populations-et-Epidemies-Python.ipynb) — modèles dynamiques existants, sans prétendre qu'ils font de l'identification SINDy |
| 04 | Équations différentielles neuronales : spirale définie par une EDO | [PhysiqueML-04 — EDO neuronales](PhysiqueML-04-EDO-Neurales-Python.ipynb) — le champ appris, son intégration et le coût des solveurs ; [Dynamiques-01](../../Biologie/Dynamiques/Dynamiques-01-Populations-et-Epidemies-Python.ipynb) — dynamique de référence |
| 05 | Modèles hybrides et EDO universelles : Lotka–Volterra avec interactions inconnues | [PhysiqueML-05 — EDO universelles](PhysiqueML-05-EDO-Universelles-Python.ipynb) — le modèle universel et le résidu qu'il n'explique pas ; [Dynamiques-01](../../Biologie/Dynamiques/Dynamiques-01-Populations-et-Epidemies-Python.ipynb) — modèle de population |
| 06 | PINN direct : oscillateur amorti et équation de Burgers | [Numérique-01](../Numerique/Numerique-01-Burgers-Volumes-Finis-Python.ipynb) et [Numérique-01b](../Numerique/Numerique-01b-Schemas-Ordre-Deux-MUSCL-Richtmyer-Python.ipynb) comme témoin numérique classique ; [Fourier Features](../../../ML/DataScienceWithAgents/03-Deep-Learning/3.4d-Fourier-Features-Biais-Spectral-Python.ipynb) pour le biais spectral |
| 07 | PINN inverse : identification de paramètres dans Burgers | [Numérique-01](../Numerique/Numerique-01-Burgers-Volumes-Finis-Python.ipynb) et [Fourier Features](../../../ML/DataScienceWithAgents/03-Deep-Learning/3.4d-Fourier-Features-Biais-Spectral-Python.ipynb) ; le problème inverse n'est pas présenté comme déjà couvert par ces socles |
| 08 | Opérateurs neuronaux FNO et DeepONet : opérateur d'antidérivation et Burgers | [Numérique-01b](../Numerique/Numerique-01b-Schemas-Ordre-Deux-MUSCL-Richtmyer-Python.ipynb) pour le témoin de Burgers ; [Fourier Features](../../../ML/DataScienceWithAgents/03-Deep-Learning/3.4d-Fourier-Features-Biais-Spectral-Python.ipynb) pour les représentations fréquentielles |
| 09 | Processus gaussiens et optimisation bayésienne : régression 1D, fonctions de Forrester et Branin | [PyMC-16](../../../Probas/PyMC/PyMC-16-Kalman-Filter.ipynb) et [Infer-16](../../../Probas/Infer/Infer-16-Kalman-Filter.ipynb) comme références probabilistes, sans les assimiler à l'optimisation bayésienne |
| 10 | Filtre de Kalman et EKF : suivi à vitesse constante, pendule observé par sin θ | [PyMC-16](../../../Probas/PyMC/PyMC-16-Kalman-Filter.ipynb) et [Infer-16](../../../Probas/Infer/Infer-16-Kalman-Filter.ipynb) |
| 11 | Assimilation de données : Lorenz-96 et filtre de Kalman d'ensemble | [PyMC-16](../../../Probas/PyMC/PyMC-16-Kalman-Filter.ipynb) et [Infer-16](../../../Probas/Infer/Infer-16-Kalman-Filter.ipynb) comme socles de filtrage ; l'assimilation d'ensemble reste un sujet distinct |
| 12 | PySINDy : Lorenz, Lotka–Volterra forcé, SINDy contraint et PDE-FIND sur Burgers | [Numérique-01](../Numerique/Numerique-01-Burgers-Volumes-Finis-Python.ipynb) pour Burgers ; [Dynamiques-01](../../Biologie/Dynamiques/Dynamiques-01-Populations-et-Epidemies-Python.ipynb) pour les systèmes dynamiques |
| 13 | DeepXDE : équation de la chaleur, diffusion inverse et Burgers avec échantillonnage adaptatif | [Numérique-01](../Numerique/Numerique-01-Burgers-Volumes-Finis-Python.ipynb) et [Numérique-01b](../Numerique/Numerique-01b-Schemas-Ordre-Deux-MUSCL-Richtmyer-Python.ipynb) comme références classiques ; [Fourier Features](../../../ML/DataScienceWithAgents/03-Deep-Learning/3.4d-Fourier-Features-Biais-Spectral-Python.ipynb) |
| 14 | PhysicsNeMo et opérateurs neuronaux : écoulement de Darcy et opérateur informé par la physique | [Fourier Features](../../../ML/DataScienceWithAgents/03-Deep-Learning/3.4d-Fourier-Features-Biais-Spectral-Python.ipynb) — représentation fréquentielle, pas un opérateur neuronal existant |
| 15 | Réseaux de neurones sur graphes : diffusion sur maillage et MeshGraphNet | Aucun des socles canoniques F0 ne fournit directement MeshGraphNet ; ce sujet reste distinct |
| 16 | `torchdiffeq`, BoTorch et FilterPy : spirale, Hartmann-6, Branin contraint et suivi radar UKF | [PyMC-16](../../../Probas/PyMC/PyMC-16-Kalman-Filter.ipynb) et [Infer-16](../../../Probas/Infer/Infer-16-Kalman-Filter.ipynb) pour le volet filtrage ; les exemples d'optimisation restent distincts |
| 17 | Régression symbolique : troisième loi de Kepler et gravitation de Newton | [SL-14 — AI Feynman](../../../ML/ApprentissageSymbolique/SL-14-AIFeynman-Discover-Equations-Python.ipynb) |
| 18 | Symétrie : amas de Lennard-Jones et réseau hamiltonien pour le pendule | [Jauge-01 — théorème de Noether](../Jauge/Jauge-01-Theoreme-Noether-Python.ipynb) pour le lien symétrie-conservation ; [Dynamiques-01](../../Biologie/Dynamiques/Dynamiques-01-Populations-et-Epidemies-Python.ipynb) pour les systèmes dynamiques |
| 19 | FFT et analyse spectrale : repliement, fuite, densité spectrale, spectrogramme et vibrations | [SignalProcessing-01](../../Informatique/SignalProcessing/SignalProcessing-01-Le-Signal-Dans-Le-Domaine-Frequentiel-Python.ipynb) à [SignalProcessing-06](../../Informatique/SignalProcessing/SignalProcessing-06-Le-Signal-Multidimensionnel-Image-Python.ipynb) |
| 20 | Modèles génératifs : flot normalisant, diffusion, générateur de Boltzmann et prévision probabiliste de Lorenz | Aucun socle du mapping F0 ne couvre directement ces quatre usages ; ils ne sont pas présentés comme déjà portés |

## Jalons et navigation

**Premier jalon : F2 — PINN**, livré en Python via [PhysiqueML-06 — PINN direct](PhysiqueML-06-PINN-Forward-Python.ipynb), [PhysiqueML-07 — PINN inverse](PhysiqueML-07-PINN-Inverse-Python.ipynb) et [PhysiqueML-13 — DeepXDE](PhysiqueML-13-DeepXDE-Python.ipynb) : [issue #32269](https://github.com/jsboige/CoursIA/issues/32269). [Numérique-01](../Numerique/Numerique-01-Burgers-Volumes-Finis-Python.ipynb) et [Numérique-01b](../Numerique/Numerique-01b-Schemas-Ordre-Deux-MUSCL-Richtmyer-Python.ipynb) sont des références classiques pour les schémas numériques ; leurs exemples de Burgers sont inviscides et ne constituent pas des comparateurs d’erreur pour Burgers visqueuse. [Fourier Features](../../../ML/DataScienceWithAgents/03-Deep-Learning/3.4d-Fourier-Features-Biais-Spectral-Python.ipynb) éclaire le biais spectral des cas 06, 07 et 13.

**Deuxième jalon : F3 — EDO neuronales et EDO universelles**, livré en Python via [PhysiqueML-04 — EDO neuronales](PhysiqueML-04-EDO-Neurales-Python.ipynb) et [PhysiqueML-05 — EDO universelles](PhysiqueML-05-EDO-Universelles-Python.ipynb) : [issue #34427](https://github.com/jsboige/CoursIA/issues/34427). Le premier carnet apprend le champ vectoriel d'une EDO à la spirale, l'intègre avec un pas adaptatif puis un pas fixe, et compare coût et erreur des trois solveurs ; le second apprend un modèle universel sur Lotka–Volterra dont les coefficients d'interaction sont cachés, et mesure le résidu que le modèle ne sait pas expliquer. Les deux carnets séparent les usages (ajustement, choix des paramètres, évaluation), et un témoin reproductible indique où la méthode sous-performe.

| Grain | Famille | Carnet déjà présent | Issue fille |
|---|---|---|---|
| F0 | Portail et revue mathématique | [PhysiqueML-00 — Révision mathématique](PhysiqueML-00-Revue-Mathematique-Python.ipynb) | [#32268](https://github.com/jsboige/CoursIA/issues/32268) |
| F1 | Identification parcimonieuse (SINDy) : Lotka–Volterra sert de référence indépendante ; le carnet sépare ajustement, choix du seuil et test, puis compare le champ et les trajectoires avec et sans interaction. | [PhysiqueML-03 — SINDy](PhysiqueML-03-SINDy-Python.ipynb) | [#33121](https://github.com/jsboige/CoursIA/issues/33121) |
| F2 | PINN sur Burgers | — | [#32269](https://github.com/jsboige/CoursIA/issues/32269) |
| F3 | EDO neuronales : le champ vectoriel appris sur une spirale, puis intégré avec trois solveurs comparés au coût et à la précision ; EDO universelles : un modèle universel sur Lotka–Volterra à interactions cachées, dont on mesure le résidu inexpliqué | [PhysiqueML-04 — EDO neuronales](PhysiqueML-04-EDO-Neurales-Python.ipynb) et [PhysiqueML-05 — EDO universelles](PhysiqueML-05-EDO-Universelles-Python.ipynb) | [#34427](https://github.com/jsboige/CoursIA/issues/34427) |
| F4 | Opérateurs neuronaux (FNO, DeepONet, PINO) | — | [#34428](https://github.com/jsboige/CoursIA/issues/34428) |
| F5 | MeshGraphNet sur maillage : FEM P1 en témoin, propagation de messages from scratch, rollouts sur maillages non vus et généralisation en résolution (résolutions mixtes). | [PhysiqueML-15 — Graphes et maillage](PhysiqueML-15-Graphes-Maillage-Python.ipynb) | [#34429](https://github.com/jsboige/CoursIA/issues/34429) |
| F6 | Réseaux hamiltoniens : symétrie, équivariance et conservation — invariance d'un amas de Lennard-Jones, forces tirées de l'énergie, équivariance par translation, puis pendule avec réseau hamiltonien comparé à un témoin non contraint. | [PhysiqueML-18 — Symétrie et réseau hamiltonien](PhysiqueML-18-Symetrie-Reseau-Hamiltonien-Python.ipynb) | [#34430](https://github.com/jsboige/CoursIA/issues/34430) |
| F7 | Régression symbolique et PDE-FIND | — | [#34431](https://github.com/jsboige/CoursIA/issues/34431) |
| F8 | Assimilation de données (EKF et EnKF) | — | [#32578](https://github.com/jsboige/CoursIA/issues/32578) |
| F9 | FFT, analyse spectrale et vibrations : alias et repliement, fuite et fenêtres, résolution contre zéro-remplissage, densité spectrale (périodogramme et Welch), puis chaîne à trois masses avec essai au marteau comparé à une formule fermée. | [PhysiqueML-19 — FFT et vibrations](PhysiqueML-19-FFT-Vibrations-Python.ipynb) | [#34432](https://github.com/jsboige/CoursIA/issues/34432) |
| F10 | Modèles génératifs : générateur de Boltzmann sur un double puits en 2D — flot normalisant entraîné par l'énergie seule, par des exemples, puis les deux, repondération et comparaison à Metropolis et à Laplace ; la diffusion et la prévision probabiliste de Lorenz ne sont pas traitées. | [PhysiqueML-20 — Modèles génératifs](PhysiqueML-20-Modeles-Generatifs-Python.ipynb) | [#34433](https://github.com/jsboige/CoursIA/issues/34433) |

Le suivi des familles se fait dans ces issues filles ; leur présence dans la feuille de route ne signifie pas que leurs carnets sont livrés.


## Jumeaux C# et niveau de parité

Le premier jalon F2 est livré en Python ; son jumeau C# constitue un grain distinct. Le jalon F3 suit la même règle : les deux carnets sont livrés en Python seul, et leur jumeau C# — à parité sémantique réduite (passage avant, perte, contrôle par différences finies) — reste un grain distinct, non inclus dans l'issue #34427. Pour les méthodes autodiff concernées (05, 06, 07, 13 et 18), le jumeau C# vise une **parité sémantique** : passage avant, calcul de la perte et contrôle des gradients par différences finies, sans prétendre fournir un moteur d'autodiff .NET. Les différences avec l'implémentation Python restent explicites dans le carnet et dans les métadonnées de conformité (`parity_level: semantic`).

## Objectifs d'apprentissage

À l'issue du parcours, vous pourrez distinguer une discrétisation classique d'un modèle appris, identifier où une loi physique entre dans l'objectif ou l'architecture, comparer une prédiction à un témoin numérique, mesurer la sensibilité aux données et aux hypothèses, puis formuler les limites que l'expérience permet réellement d'établir.
