# Lentilles — trente et un carnets, cinq escaliers de lecture d'un substrat

Dossier de la [série ICT](../README.md) qui rassemble les carnets mesurant chacun **une lecture d'un substrat** : la géométrie factorisée d'un F-Lens, l'auto-localisation d'un S-Lens, les catastrophes de features d'un dictionnaire SAE, l'ignition du workspace, la bifurcation d'une représentation sous inoculation. Ces carnets partagent un objet — les traces internes d'un modèle — et diffèrent par l'instrument qui les lit. Le rangement suit cet instrument : un escalier par famille de lentilles.

Le dossier est né de la fournée G5 de l'Epic [#20298](https://github.com/jsboige/CoursIA/issues/20298) : les carnets étaient dispersés à la racine de la série et dans `ICT-20-FeatureCatastrophes/` ; ils sont désormais ici, **sans changement de numéro ni de nom**. Le capstone qui mesurera l'accord entre deux lentilles, `ICT-16-Capstone-Lentilles-Accord`, reste à la racine de la série : il est le point d'entrée du dossier, pas un membre d'un escalier, et il arrive après la fusion de G4 (#28195), qui libère le numéro 16.

## Comment exécuter un carnet du dossier

Le package `ict/` vit à la racine de la série (`../ict/`), pas dans ce dossier. Deux voies, celles de la série :

- **installation** : `pip install -e MyIA.AI.Notebooks/IIT/ICT-Series` depuis la racine du clone — `from ict import …` résout alors depuis n'importe quel répertoire de travail ;
- **repli historique** : sans installation, lancer le carnet **depuis `ICT-Series/`** (`jupyter nbconvert --execute` avec ce répertoire de travail, ou Papermill `--cwd ../`) pour que les imports résolvent.

Les liens relatifs des carnets pointent vers le parent (`../`) — package `ict/`, README de série, carnets restés à la racine : c'est la conséquence directe du rangement en dossier, et rien d'autre n'a changé dans les carnets.

## Escalier SAE — six carnets

Le dictionnaire creux comme instrument : on lit un modèle par les features qu'un auto-encodeur parcimonieux en extrait, puis on mesure ce que ce dictionnaire fait, et ce qu'il rate.

| Carnet | Ce qu'il mesure |
|---|---|
| [ICT-20-FeatureCatastrophes-Python](ICT-20-FeatureCatastrophes-Python.ipynb) | **Calibration** — changepoints, EWS (*early-warning signals*) et hystérésis en feature-space |
| [ICT-21-SAETrajectoires-Python](ICT-21-SAETrajectoires-Python.ipynb) | **Le substrat SAE** — des features SAE aux trajectoires d'états discrets (Qwen + Qwen-Scope, jalon 9B ici ; réplication cross-échelle dans #5105 / #7396) |
| [ICT-21b-SAECalibration-Python](ICT-21b-SAECalibration-Python.ipynb) | **Calibration des SAE par échelle** — vérité-terrain de reconstruction (FVU corpus, L0 mesuré, features mortes) des SAE officiels Qwen-Scope, à profondeur appariée |
| [ICT-21c-SAECatastrophes-Python](ICT-21c-SAECatastrophes-Python.ipynb) | **Catastrophes du dictionnaire SAE — forme et dynamique** : perturbations appariées à trois échelles × deux régimes (trained/control) |
| [ICT-43-Calibration-MultiEchelle-Python](ICT-43-Calibration-MultiEchelle-Python.ipynb) | **Calibration multi-échelle, Phase 0** — inventaire des SAE (ouverture de l'Epic #8236) |
| [ICT-SAE-JLens-TeteATete-Python](ICT-SAE-JLens-TeteATete-Python.ipynb) | **Tête-à-tête SAE↔J-space** (couche 16, 9B-Base) — les deux lentilles du workspace global confrontées sur le même modèle |

## Escalier substrat LLM et persona — cinq carnets

Le modèle de langue lui-même comme substrat : ce qu'il porte (persona, workspace, self-model) et ce qu'une intervention sur ses activations y change.

| Carnet | Ce qu'il mesure |
|---|---|
| [ICT-22-LLMSubstrat-Python](ICT-22-LLMSubstrat-Python.ipynb) | **Le LLM comme quatrième substrat** du banc cross-substrat — des stratégies d'Axelrod (ICT-13) aux représentations internes qui les motivent |
| [ICT-22b-CausalInterventionEngine-Python](ICT-22b-CausalInterventionEngine-Python.ipynb) | **Moteur d'intervention causal — opérer, contrôler, mesurer** : `ablate`, `clamp`, `patch`, `steer`, `interchange` sous un contrat commun, avec contrôles appariés obligatoires |
| [ICT-23-PersonaCatastrophe-Python](ICT-23-PersonaCatastrophe-Python.ipynb) | **Désalignement émergent par fronce**, énergie libre et MDL — capstone de l'escalier |
| [ICT-24-WorkspaceIgnition-Python](ICT-24-WorkspaceIgnition-Python.ipynb) | **WorkspaceIgnition** — l'axe *Global Workspace* (Dehaene, Baars) comme cinquième jambe : pics d'emergence-gain et événements d'ignition |
| [ICT-Dissociation-DehaeneF2-SelfReport-Python](ICT-Dissociation-DehaeneF2-SelfReport-Python.ipynb) | **Le self-model survit-il au vidage du store étendu ?** — volet direct du test F2 de Dehaene (Part of #8182) |

**Pourquoi ICT-22 et ICT-22b sont ici, et non dans l'escalier SAE.** La carte v2 de #20298 les rangeait avec les SAE ; relus par leur contenu, aucun des deux ne mesure le dictionnaire : ICT-22 installe le LLM comme substrat et se sert des features SAE comme d'une entrée, ICT-22b outille l'intervention causale sur les activations de ce substrat, indépendamment de la lentille qui les a nommées. Ils suivent donc le substrat, et l'escalier SAE garde les six carnets dont l'instrument **est** le dictionnaire. Le choix est écrit ici, comme l'arbitrage le demandait, plutôt que déduit du nom de fichier — les deux carnets portent d'ailleurs « LLMSubstrat » et « CausalInterventionEngine », qui disent la même chose que cette table.

## Escalier F-Lens et S-Lens — quatorze carnets

La géométrie interne lue par sous-espaces et par sondes : le F-Lens factorise l'espace des représentations, le S-Lens demande si la représentation porte la bonne référence, et les accrétions lettrées (36b à 36i) montent des instruments externes sur le même terrain factorisé.

| Carnet | Ce qu'il mesure |
|---|---|
| [ICT-36-FLens-FactoredGeometry-Python](ICT-36-FLens-FactoredGeometry-Python.ipynb) | **F-Lens, mode factored-geometry** — sous-espaces et additivité, primitives numpy seules, CPU |
| [ICT-36b-RuzsaOnFactorGeometry-Python](ICT-36b-RuzsaOnFactorGeometry-Python.ipynb) | **Distance de Ruzsa appliquée à la factor geometry** — greffe des primitives entropiques de PFR (#18405) |
| [ICT-36c-FLens-HiguchiBridge-Python](ICT-36c-FLens-HiguchiBridge-Python.ipynb) | **Pont F-Lens × Higuchi** — quatre instruments de dimensionnalité sur terrain à facteurs contrôlés |
| [ICT-36d-FLens-DecorrelationTemporelle-Python](ICT-36d-FLens-DecorrelationTemporelle-Python.ipynb) | **Pont F-Lens × HFD, jambe 2** — la décorrélation temporelle à carte de facteurs constante |
| [ICT-36e-FLens-SNR-Python](ICT-36e-FLens-SNR-Python.ipynb) | **Pont F-Lens × SNR, jambe 3** — la référence au plancher de bruit |
| [ICT-36f-FLens-SpecParam-Python](ICT-36f-FLens-SpecParam-Python.ipynb) | **Pont F-Lens × specparam, jambe 4** — l'instrument spectral du papier LSD |
| [ICT-36g-FLens-InteractionTransmodal-Python](ICT-36g-FLens-InteractionTransmodal-Python.ipynb) | **Pont F-Lens × interaction transmodale, jambe 5** — les instruments H3/H4 du papier LSD |
| [ICT-36h-FLens-RFNestedCV-Python](ICT-36h-FLens-RFNestedCV-Python.ipynb) · [jumeau C#](ICT-36h-FLens-RFNestedCV-CSharp.ipynb) | **Pont F-Lens × décodeur Random Forest, jambe 6** — la validation de la section 2.10 du papier LSD |
| [ICT-36i-FLens-TroisSpectres-Python](ICT-36i-FLens-TroisSpectres-Python.ipynb) | **Trois spectres sur un même processus, jambe 7** — dimension des croyances, exposant temporel et spectre de valeurs propres mesurés côte à côte, un témoin exact par instrument |
| [ICT-37-FLens-BeliefState-Python](ICT-37-FLens-BeliefState-Python.ipynb) | **F-Lens, mode belief-state** — probing linéaire et géométrie prédictive held-out |
| [ICT-38-SLens-SelfLocation-Python](ICT-38-SLens-SelfLocation-Python.ipynb) | **S-Lens — la représentation porte-t-elle la bonne référence ?** Quand la valeur à produire se trouve à un emplacement déterminé par la question |
| [ICT-39-CompositionRegards-Python](ICT-39-CompositionRegards-Python.ipynb) | **Composition de regards** — distinguer la lecture avant (`get`/`play`) de la demande arrière (`put`/`coplay`) |
| [ICT-40a-TriangulationCausale-Python](ICT-40a-TriangulationCausale-Python.ipynb) | **Triangulation causale : SAE × J-Lens × F-Lens** sur banc factorisé — premier verdict causal multi-instrument |
| [ICT-49-JLensFideliteCrossTaille-Python](ICT-49-JLensFideliteCrossTaille-Python.ipynb) · [jumeau C#](ICT-49-JLensFideliteCrossTaille-CSharp.ipynb) | **La fidélité J-Lens tient-elle quand le modèle grossit ?** — classement stable, magnitude non monotone |

**ICT-49, entrée postérieure à la carte v2.** Le carnet n'appartient à aucun escalier de la carte parce qu'il a été produit après elle. Son sujet est la fidélité du J-Lens d'une taille de modèle à l'autre : il se range avec les lentilles qu'il compare, et non dans un escalier neuf qui ne contiendrait que lui.

## Escalier inoculation — six carnets

Une représentation se laisse-t-elle déplacer par un préfixe, et à quel prix ? L'escalier part du pilote, monte à la troisième échelle, isole l'hystérésis, puis sépare la position de l'histoire avant d'installer un témoin négatif et une grille de lecture corrigée.

| Carnet | Ce qu'il mesure |
|---|---|
| [ICT-42-InoculationBifurcation-Pilot-Python](ICT-42-InoculationBifurcation-Pilot-Python.ipynb) | **Inoculation et bifurcation représentationnelle — pilote multi-échelle** |
| [ICT-42b-InoculationBifurcation-9B-Python](ICT-42b-InoculationBifurcation-9B-Python.ipynb) | **3e échelle (9B) + fidélité J-lens sur cinq échelles** |
| [ICT-42c-InoculationHysteresis-Python](ICT-42c-InoculationHysteresis-Python.ipynb) | **Hystérésis de l'inoculation** — insertion contrastive séquentielle |
| [ICT-42d-InoculationMatchedPair-Python](ICT-42d-InoculationMatchedPair-Python.ipynb) | **Contrôle apparié** — la divergence dépend-elle de l'histoire ou de la position ? |
| [ICT-42e-InoculationNegativeWitness-Python](ICT-42e-InoculationNegativeWitness-Python.ipynb) | **Témoin négatif** — la signature d'histoire survit-elle à un préfixe vierge ? |
| [ICT-42f-ReadingGrid-SignedArea-Sham-Python](ICT-42f-ReadingGrid-SignedArea-Sham-Python.ipynb) | **Grille de lecture corrigée** — aire signée, seuil sur l'aire, sham de discrétisation |

## Escalier douleur — un carnet

| Carnet | Ce qu'il mesure |
|---|---|
| [ICT-47-PainAxisDistillation-Python](ICT-47-PainAxisDistillation-Python.ipynb) | **L'axe douleur — direction linéaire unique ou conglomérat ?** (Tagliabue, Dung et Berg, arXiv 2609.16247, adapté à l'échelle de la série) |

Un seul carnet aujourd'hui : l'escalier est ouvert, et il est nommé comme tel plutôt que fondu dans un voisin dont il ne partage pas l'instrument.

## Ce que le dossier ne contient pas

- **Le capstone 16** (`ICT-16-Capstone-Lentilles-Accord`) : à la racine de la série, point d'entrée du dossier, livré après G4 (#28195).
- **Les carnets transverses** — le banc de recollement (ICT-34), la synthèse cross-substrat, la strate 7 (ICT-46) — qui ne mesurent pas une lentille unique et restent à la racine.
- **Le package `ict/`** : il sert tout le dossier depuis `../ict/`, et reste hors de ce répertoire pour que les trente et un carnets partagent une seule installation.

Le retour vers la [série ICT](../README.md) se fait depuis n'importe quel carnet.
