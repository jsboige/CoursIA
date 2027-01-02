# Vision (04) — Vision par ordinateur : du neurone convolutif au transfer learning

[← ML (famille parente)](../README.md) | [03-Deep-Learning (prérequis)](../ApprentissageProfond/README.md) | [OrchestrationAgents (07) →](../OrchestrationAgents/README.md)

**Kernel** : Python 3 (`coursia-ml-training` compatible ; les jumeaux C# et Rust du CV-01 tournent sous `.net-csharp` et le noyau Rust `evcxr`, le CV-02b sous `lean4-wsl`, le CV-06c sous `py310-gpu`) · **Bibliothèques** : NumPy (implémentations from scratch), PyTorch (parité), matplotlib, Pillow · **Niveau** : intermédiaire (post 03-Deep-Learning) · **CPU** : exécutable là où le carnet l'annonce (CV-02, CV-03, CV-04, CV-04c, CV-05, CV-05b) ; les exécutions committées des carnets CV-04 à CV-06c sont mesurées sur GPU CUDA, chaque carnet imprimant son `device` ; CV-02 et CV-03 calculent toujours sur CPU : ils impriment un `device` sans jamais y placer leurs tenseurs

## Pourquoi cette série — découverte

[`03-Deep-Learning`](../ApprentissageProfond/README.md) a ouvert la rétropropagation sur des **vecteurs** tabulaires : MLP, gradient vérifié, parité NumPy ↔ torch. Le passage à l'image demande une primitive nouvelle — le neurone **convolutif** — qui partage ses poids spatialement, et la question se pose immédiatement : quand on empile 20 couches convolutives, pourquoi le gradient s'effondre-t-il ? Et comment ResNet résout-il ce problème avec une addition résiduelle ?

Cette série suit la **même discipline que 03** : *from scratch PUIS framework, parité epsilon machine*. Chaque mécanisme est d'abord implémenté en NumPy pur (sans autograd), vérifié (gradient numérique par différence finie, parité pas-à-pas avec l'équivalent PyTorch), puis relié à l'API PyTorch que consomment les autres séries.

## Comment lire ce README — découverte

Le principe [« Choisir sa vitesse de lecture »](../../../README.md#choisir-sa-vitesse-de-lecture) distingue trois vitesses de lecture, qui suivent le même fil : le parcours principal, les approfondissements et la recherche.

- **Vous découvrez** : lisez les numéros nus du parcours principal, dans l'ordre, sans ouvrir une seule lettre. Ils forment à eux seuls le fil de la série, du neurone convolutif écrit à la main au détecteur évalué sur terrain hostile.
- **Vous creusez un palier** : la section « Approfondissements » présente, palier par palier, ce que le carnet du palier montre, puis ce que chaque carnet lettré y ajoute et les prérequis qu'il suppose en plus.
- **Vous cherchez la recherche ou l'outillage** : « Pour aller plus loin » rassemble le lien avec les autres séries, les formalisations Lean et la feuille de route ; « Installation » donne l'environnement.

Chaque section annonce son public dans son titre : découverte, Licence, recherche ou tous niveaux. Les jumeaux Python et C# d'un même carnet partagent leur numéro : choisissez l'implémentation, pas le contenu.

## Parcours principal — Licence

Le parcours suit l'ordre des numéros : chaque carnet suppose les précédents lus, sauf mention contraire dans sa colonne. Les carnets lettrés d'un palier ne sont pas des étapes : ils en approfondissent un aspect et se lisent sous « Approfondissements ». Les carnets Python tournent sous un noyau Python 3 (voir « Installation ») ; les jumeaux C# et Rust du CV-01, sous `.net-csharp` et le noyau Rust `evcxr`.

| # | Notebook | Ce qu'on y apprend | Public et prérequis | Pour approfondir |
|---|---|---|---|---|
| CV-01 | [CV-01 — Le neurone convolutif from scratch](CV-01-Conv-NumPy-Torch-Allclose-Python.ipynb) · [C#](CV-01-Conv-NumPy-Torch-Allclose-CSharp.ipynb) · [Rust](CV-01-Conv-NumPy-Torch-Allclose-Rust.ipynb) | Le neurone convolutif écrit à la main : corrélation, gradient vérifié par différence finie, parité NumPy ↔ torch, puis ce que le pooling fait aux caractéristiques. | Licence. Entrée de la série : sa navigation cite 03-Deep-Learning comme prérequis. Les jumeaux C# et Rust tournent sous `.net-csharp` et le noyau Rust `evcxr`. | [Autour de CV-01](#autour-de-cv-01) : les mesures du carnet. |
| CV-02 | [CV-02 — ConvNet profonde : pourquoi les résiduelles](CV-02-ConvNet-Profonde-Residuelles-Python.ipynb) | Pourquoi le gradient meurt dans une pile de convolutions nues, ce que le skip naïf répare et casse, et ce que le bloc pré-norme répare. | Licence. Après CV-01, que sa navigation cite ; elle renvoie aussi au 3.4 de 03-Deep-Learning. | [Autour de CV-02](#autour-de-cv-02) : [CV-02b](#autour-de-cv-02). |
| CV-03 | [CV-03 — Transfer learning : réutiliser un ResNet18 pré-entraîné](CV-03-TransferLearning-ResNet-Python.ipynb) | Le transfer learning : greffer une tête sur un ResNet18 pré-entraîné, comparer le régime gelé au régime fine-tuné, mesurer l'écart apparié. | Licence. Sa navigation cite CV-01, CV-02 et le 3.4 de 03-Deep-Learning. | [Autour de CV-03](#autour-de-cv-03) : les mesures du carnet. |
| CV-04 | [CV-04 — Détection d'objets from scratch : la grille d'anchors](CV-04-Detection-Anchor-From-Scratch-Python.ipynb) | La détection d'objets from scratch : une grille d'anchors, une loss, un décodage par NMS et un mAP calculé à la main. | Licence. Sa navigation cite CV-02 et CV-02b. Entraînement mesuré sur GPU CUDA, le même budget restant exécutable sur CPU (voir « Installation »). | [Autour de CV-04](#autour-de-cv-04) : [CV-04b](#autour-de-cv-04) · [CV-04c](#autour-de-cv-04). |
| CV-05 | [CV-05 — Détection SOTA : fine-tuner torchvision](CV-05-Detection-SOTA-Torchvision-Python.ipynb) | Fine-tuner les détecteurs pré-entraînés de `torchvision` avec un pattern d'usine uniforme, sur le terrain du CV-04. | Licence. Sa navigation cite CV-04 et CV-03. Entraînement mesuré sur GPU CUDA, l'inférence restant exécutable sur CPU (voir « Installation »). | [Autour de CV-05](#autour-de-cv-05) : [CV-05b](#autour-de-cv-05) · [CV-05c](#autour-de-cv-05) · [CV-05d](#autour-de-cv-05). |
| CV-06 | [CV-06 — Détection SOTA : YOLO sous ultralytics, scènes difficiles](CV-06-Detection-Ultralytics-Difficult-Scenes-Python.ipynb) | Un générateur de scènes difficiles (occlusion, multi-échelle), et la lecture d'un protocole de mesure qui peut masquer la dégradation. | Licence. Sa navigation cite CV-05d. Entraînement mesuré sur GPU CUDA (voir « Installation »). | [Autour de CV-06](#autour-de-cv-06) : [CV-06b](#autour-de-cv-06) · [CV-06c](#autour-de-cv-06). |

## Approfondissements — Licence et lectures avancées

Chaque palier a sa sous-section : ce que le carnet du palier montre et mesure, puis ce que chaque carnet lettré y ajoute.

### Autour de CV-01

La série ouvre par la primitive nouvelle que l'image demande : le neurone convolutif, écrit à la main avant d'être confié à PyTorch.

**CV-01** — [CV-01 — Le neurone convolutif from scratch](CV-01-Conv-NumPy-Torch-Allclose-Python.ipynb) · [C#](CV-01-Conv-NumPy-Torch-Allclose-CSharp.ipynb) · [Rust](CV-01-Conv-NumPy-Torch-Allclose-Rust.ipynb)

- *Périmètre* : Corrélation manuelle, gradient, comparaison Conv2d f32/f64, équivariance et pooling sensible à la phase.
- *Concept-phare* : Mêmes poids et données comparés avec des tolérances explicites ; Pillow prépare l’image figée dans les deux versions ; le jumeau Rust ajoute le témoin `candle` (candle-core / candle-nn 0.11.1) et imprime des grilles textuelles à la place des figures.
- *Mesures dans le carnet* : Écarts de gradient et Conv2d mesurés, positions et cartes distinguées pour les translations.

### Autour de CV-02

La primitive en main, la profondeur pose sa question : pourquoi le gradient s'effondre-t-il, et que répare une addition résiduelle ?

**CV-02** — [CV-02 — ConvNet profonde : pourquoi les résiduelles](CV-02-ConvNet-Profonde-Residuelles-Python.ipynb)

- *Périmètre* : 20 conv2d empilées nues (effondrement du gradient), skip naïf (gradient réparé mais passe avant qui dérive), bloc pré-norme (les deux réparés), même protocole transposé à 20 blocs d'attention, puis accuracy CIFAR-10 sur 3 graines.
- *Concept-phare* : **Le skip-connection n'est pas un détail architectural** : c'est le mécanisme qui rend les réseaux profonds entraînables. **C'est le même bloc que l'attention pré-norme dans [DL-04](../ApprentissageProfond/DL-04-Attention-Transformer-From-Scratch-Python.ipynb)**.
- *Mesures dans le carnet* : rapport de gradients `g_0/g_19` : `plain` 2,16e-08 contre `prenorm` 1,01 ; effondrement exponentiel en la profondeur (D = 4 → 28 : 1,47e-01 → 2,02e-12) ; `res_naif` répare le gradient mais `\|h\|` dérive d'un facteur 88 et la perte initiale monte à 17,4 au lieu de `ln 5` ; attention nue : rapport **plat** (0,92) alors que `\|h\|` est divisé par 2,1e+07 ; CIFAR-10 (5 classes, 3 graines) : `prenorm` 61,7 % ± 2,0 contre `plain` 34,0 % ± 10,0, soit +27,6 points pour un bruit de ±10,2 (rapport 2,7).

Les carnets suivants approfondissent ce palier.

- **CV-02b** — [CV-02b — Lean : le gradient qui meurt, le gradient qui survit](CV-02b-Lean-GradientFlow-Vanishing-Lean.ipynb)
  - *Périmètre* : Companion kernel `lean4-wsl` du lake `learning_theory_lean` : la paire plafond/plancher `c ^ n` (pile plain) vs `(1-c) ^ n` (pile résiduelle) `#check`ée depuis le lake, anti-triangulaire au pire cas `t = ±2/5`, ancres numériques `norm_num`, balayage en profondeur rejoué en `Float`, 3 exercices.
  - *Concept-phare* : **La mesure du CV-02 devient un théorème** : `abs_deriv_plainStack_le` majore, `abs_deriv_residualStack_ge` minore — le raccourci identité garantit un plancher géométrique là où la pile nue a un plafond qui s'effondre.
  - *Mesures dans le carnet* : table `boundTable 0.4 [5,10,15,20]` : `c^n` 0,010240 → 0,000000 contre `(1-c)^n` 0,077760 → 0,000037 ; à n = 24 le plancher résiduel tient encore à 5e-06 ; exécution kernel lean4-wsl, 0 erreur (See #13106).
  - *Prérequis en plus* : le CV-02, dont il est le compagnon natif Lean pour la moitié théorique ; le kernel `lean4-wsl` et le lake `learning_theory_lean`, dont il importe le module `GradientFlow`. Même montage que le [MLC-08d de 02-ML-Cours](../DataScienceWithAgents/02-ML-Cours/MLC-08d-Novikoff-Convergence-Lean.ipynb) pour l'autre moitié du lake.

### Autour de CV-03

Un détour avant la détection : ce qu'un réseau pré-entraîné apporte, et le prix de ne pas l'adapter.

**CV-03** — [CV-03 — Transfer learning : réutiliser un ResNet18 pré-entraîné](CV-03-TransferLearning-ResNet-Python.ipynb)

- *Périmètre* : Charger ResNet18 pré-entraîné ImageNet, greffer une tête (5 130 params), comparer gelé vs fine-tuné sur EuroSAT (Sentinel-2, 10 classes d'occupation du sol, 80+30 imgs/classe), 3 graines appariées + test de permutation des signes.
- *Concept-phare* : **Le feature extractor pré-entraîné est réutilisable — et le prix de ne pas l'adapter se mesure** : le gelé fait déjà ~89 % ; le fine-tuné ajoute ~6 points, mais seulement avec un taux décroissant (à taux constants, l'optimiseur oscille et finit sous le gelé).
- *Mesures dans le carnet* : backbone gelé 11,18 M params (99,95 % du réseau) ; gelé 89,3 % ± 1,3 (5 130 params entraînés) vs fine-tuné 95,1 % ± 0,4 (Adam différencié 3e-4/3e-3, décroissance x0,3/époque, batch 64, 5 époques) ; écart apparié +5,8 pts sur 3 graines (bruit inter-graines 1,7 pts, rapport 3,4 ; p = 0,250 au test de permutation des signes — plancher bilatéral 2/8 à n = 3).

### Autour de CV-04

La détection d'objets ouvre un chantier qui occupe le reste de la série : elle commence from scratch, par une grille d'anchors.

**CV-04** — [CV-04 — Détection d'objets from scratch : la grille d'anchors](CV-04-Detection-Anchor-From-Scratch-Python.ipynb)

- *Périmètre* : Terrain synthétique contrôlé (1-3 objets, largeurs 14-44 px, ratios 0,35-2,9, bruit gaussien + blobs de fond), grille d'anchors 5 184 (3 tailles × 3 ratios, stride 4), IoU vectorisée + garde-fous, assignation 0,5/0,35 + zone d'ombre + meilleur anchor par GT forcé, échantillonnage 1:3, encode/decode (dx, dy, dw, dh), loss BCE + 2×SmoothL1, NMS gloutonne, mAP VOC07/VOC10 calculé à la main, ablation grille carrée, 3 exercices.
- *Concept-phare* : **Le réseau ne devine pas des boîtes, il corrige des hypothèses** : la détection anchor-based réduit la localisation à une régression de petits décalages contre des priors géométriques — et l'ablation mesure que la diversité des ratios y est absorbée par l'assignation forcée et la plage log ±3.
- *Mesures dans le carnet* : aller-retour encode/decode à 7,63e-06 px près ; 1,2 % des anchors ≥ 0,5 (le déséquilibre que le 1:3 compense) ; AnchorNet 74 717 paramètres ; 12 époques, loss 13,19 → 1,06 ; mAP@0.5 (400 images / 817 GT) : VOC07 0,853 / VOC10 0,914 ; ablation : grille carrée (1 728 anchors) 0,873/0,931 contre grille complète 0,853/0,914, soit −2,0 pts de mAP07 et −1,7 pt de mAP10 pour la complète (See #16057).

Les carnets suivants approfondissent ce palier.

- **CV-04b** — [CV-04b — Détection anchor-free : le renversement CenterNet](CV-04b-Detection-AnchorFree-From-Scratch-Python.ipynb)
  - *Périmètre* : CenterNet-like à la main sur le terrain du CV-04 : cible gaussienne (rayon canonique CornerNet, 3 cas de recouvrement, garde-fou causal IoU ≥ 0,7 sur grille exhaustive 30×30), offset sous-cellulaire, régression de taille, focal loss modifiée (facteurs (1−p)², p², (1−y)⁴) avec garde-fous analytiques, décodage par max-pool 3×3 + top-K, NMS, mAP VOC07/VOC10 au même harnais que CV-04, ablation de l'offset, mesure des collisions de centres, 3 exercices.
  - *Concept-phare* : **Prédire un point, pas une boîte** : l'anchor-free supprime la grille et ses cinq hyperparamètres — la contrepartie mesurée est la quantification (l'offset vaut 13,8 points de mAP07 et 10,7 de mAP10) et une capacité mono-échelle qui rend 18,3 points de mAP07 et 23,0 de mAP10 à la grille d'anchors sur ce terrain de tailles étalées.
  - *Mesures dans le carnet* : 83 621 paramètres contre 74 717 au CV-04 (léger avantage de capacité côté anchor-free : l'écart mesure la méthode) ; 12 époques ; focal loss vérifiée au garde-fou (faux positif confiant sur un voisin à y = 0,6 : poids du voisin 0,0258, pour une théorie de (1−0,6)⁴ = 0,0256) ; mAP@0.5 (mêmes 400 images / 817 GT) : VOC07 0,670 / VOC10 0,684 contre 0,853 / 0,914 à la grille 3×3 d'anchors ; ablation sans offset : 0,532 / 0,577 ; collisions de centres : 0 sur 817 GT, contrôle positif forcé détecté (See #16057).
  - *Prérequis en plus* : le CV-04, dont il reprend le terrain pour que la comparaison ait un sens ; noyau `coursia-ml-training`, exécution mesurée sur GPU CUDA.
- **CV-04c** — [CV-04c — Détection d'objets from scratch : la Focal Loss](CV-04c-Detection-FocalLoss-From-Scratch-Python.ipynb)
  - *Périmètre* : Dérivation mathématique de $FL(p_t) = -\alpha_t (1 - p_t)^\gamma \log p_t$ depuis la BCE pondérée, implémentation PyTorch vectorisée sans lib, preuve numérique sur le régime 1000:1 (950 easy negatives + 50 hard negatives + 1 positif) que la contribution des easy negatives passe de 29 % du total BCE à 0,0 % en FL (γ=2), comparaison d'entraînement BCE vs focal sur classifieur binaire pathologique (80 positifs vs 8000 négatifs), 3 exercices (gradient analytique vs autograd, focal multi-classe, mini-détecteur avec focal).
  - *Concept-phare* : **Le déséquilibre pos:neg n'est pas qu'un problème de ratio — c'est un problème de loss** : la BCE pondère tous les exemples pareillement, et les easy negatives continuent d'accumuler leur contribution. Le modulateur $(1-p_t)^\gamma$ écrase les easy examples et préserve les hard — c'est la troisième voie après le sous-échantillonnage (CV-04) et la heatmap gaussienne (CV-04b anchor-free).
  - *Mesures dans le carnet* : sur batch pathologique 1000:1, BCE = 64,8 (29 % easy neg / 70 % hard neg / 0,2 % pos) vs FL(γ=2) = 8,2 (0,0 % easy neg / 99,9 % hard neg / 0,0 % pos) — easy neg **entièrement éliminés** ; entraînement 30 époques sur MLP 2→32→1, deux entraînements (batch 80 positifs / 8 000 négatifs, BCE contre FL(γ=2, α=0,5), lr 1e-2, Adam) : BCE → rappel sur positifs **= 0,00** (classifieur prédit tout comme négatif), FL(γ=2, α=0,5) → rappel **= 0,84** — la loss seule, sans aucun sous-échantillonnage, suffit à détecter la classe rare (See #16057).
  - *Prérequis en plus* : le CV-04, dont il reprend le déséquilibre entre positifs et négatifs ; noyau `python3`, aucune cellule ne requiert de GPU dédié.

### Autour de CV-05

Le pattern d'usine prend le relais : on ne réinvente plus le détecteur, on le fine-tune, sur le terrain du CV-04.

**CV-05** — [CV-05 — Détection SOTA : fine-tuner torchvision](CV-05-Detection-SOTA-Torchvision-Python.ipynb)

- *Périmètre* : Le terrain exact du CV-04 (générateur et graines repris verbatim : mêmes images, mêmes 817 GT de validation), trois familles `torchvision.models.detection` fine-tunées (Faster R-CNN two-stage, RetinaNet one-stage anchors, FCOS anchor-free) via le pattern d'usine uniforme (`num_classes=2, weights=None, weights_backbone=ImageNet`, seuils 0,5/0,45 posés à la construction, `min_size=320` commun), gris → RGB, cibles xyxy/labels, `ap_voc` et matching glouton repris verbatim, comparatif final contre AnchorNet (nombres committés), 3 exercices.
- *Concept-phare* : **Le pré-entraînement transfère hors domaine** : sur des images grises synthétiques jamais vues d'ImageNet, la moitié du budget du from scratch (1 000 img × 6 ép. contre 2 000 × 12) achète un mAP essentiellement complet — le vrai livrable est le pattern d'usine, vocabulaire de tout pipeline réel.
- *Mesures dans le carnet* : Faster R-CNN 18,9 M · RetinaNet 32,2 M · FCOS 32,1 M paramètres (contre 75 k) ; mAP@0.5 sur les mêmes 400 images : 0,909/0,999 pour les trois, contre AnchorNet 0,853/0,914 ; latence mesurée en inférence mono-image GPU (See #16057).

Les carnets suivants approfondissent ce palier.

- **CV-05b** — [CV-05b — Détection SOTA : YOLO sous ultralytics](CV-05b-Detection-SOTA-Ultralytics-Python.ipynb)
  - *Périmètre* : Terrain et protocole du CV-04 inchangés, conversion au format YOLO imposé par le pipeline (images uint8 + labels normalisés + `data.yaml`, répertoire temporaire, décomptes imprimés sans chemin machine), quatre modèles YOLO fine-tunés au budget exact du CV-05 (1 000 × 6, `imgsz=96`, `workers=0`) : yolo11n, yolo11s, puis yolov5nu et yolov8s (la famille historique et son upgrade), évaluation `ap_voc` maison à seuils 0,5/0,45 (jamais le mAP auto-rapporté seul), **tableau final bloc A vs B** (AnchorNet, 3 torchvision, 4 YOLO : mAP, latence, paramètres, GFLOPs à 96, lignes de code), 3 exercices.
  - *Concept-phare* : **Le wrapper est un choix d'ingénieur, pas un raccourci** : le wrapper est plus court que le from scratch pour le même terrain (cf. lignes de code du tableau bloc A vs B) ; à ce budget, le meilleur rapport latence/précision du comparatif YOLO n'est pas signé par le nano (`yolov8s` : VOC10 0,994, contre 0,983 pour `yolo11n`) — en échange : format de données imposé, hyperparamètres enfouis, mAP auto-rapporté à protocole interne (l'exercice 3 le confronte au nôtre).
  - *Mesures dans le carnet* : yolo11n 2,59 M · yolo11s 9,43 M paramètres (yolov5nu 2,51 M · yolov8s 11,14 M) ; mAP@0.5 mêmes 400 images : yolo11n 0,909/0,983 · yolo11s 0,909/0,995 · yolov5nu 0,909/0,979 · yolov8s 0,909/0,994 ; GFLOPs à `imgsz=96` : 0,1 / 0,5 (0,2 / 0,6) ; latence mesurée sur GPU (See #16057).
  - *Prérequis en plus* : le CV-05, dont il reprend le budget de fine-tuning ; noyau `python3`, exécution mesurée sur GPU CUDA, le nano restant entraînable sur CPU en quelques minutes.
- **CV-05c** — [CV-05c — Bench YOLOv5 sur ultralytics](CV-05c-YOLOv5-Bench-Ultralytics-Python.ipynb)
  - *Périmètre* : Mêmes terrain et protocole que le CV-05b, générateur et graines identiques (2 000 train / 400 val / 817 GT) — chunk 2/3 de l'EPF #16057 ; `yolov5nu.pt` fine-tuné au budget canonique 1 000 × 6 `imgsz=96` (la version « u » est la ré-implémentation Ultralytics unifiée de l'archi YOLOv5, pas l'archi 2020 d'origine) ; `ap_voc` maison à seuils 0,5/0,45, latence mesurée sur GPU, mAP@0.5:0.95 intégré (10 seuils d'IoU), tableau comparatif face aux lignes `yolo11n` et `yolo11s` du CV-05b.
  - *Concept-phare* : **Le retrofit d'une vieille architecture sur le pipeline moderne est un test d'écart de génération** : même budget, même protocole — `yolov5nu` tient le même VOC07 (0,909) et se place, en VOC10, entre les deux yolo11 (0,989, contre 0,983 pour `yolo11n` et 0,995 pour `yolo11s`). Le CV-05 livre le pattern d'usine torchvision, le CV-05b la fratrie YOLO (yolo11n, yolo11s, yolov5nu, yolov8s) ; ce carnet creuse le bench sur le seul `yolov5nu`, en y ajoutant le mAP@0.5:0.95 sur dix seuils d'IoU.
  - *Mesures dans le carnet* : `yolov5nu` 2,51 M paramètres (vs 2,59 / 9,43 M pour yolo11n/s) ; GFLOPs 0,2 ; mAP@0.5 VOC07 0,909 / VOC10 0,989 ; mAP@0.5:0.95 (COCO intégré, 10 IoU) 0,894 ; latence mesurée sur GPU, dans la même exécution que le CV-05b (See #16346).
  - *Prérequis en plus* : le CV-05b, dont il reprend le terrain et le protocole ; noyau `coursia-ml-training`, exécution committée sur GPU CUDA.
- **CV-05d** — [CV-05d — Détection SOTA : un second wrapper, LibreYOLO, et la leçon comparative](CV-05d-Detection-SOTA-LibreYOLO-Python.ipynb)
  - *Périmètre* : Terrain et protocole du CV-04 inchangés (générateur verbatim, mêmes graines, mêmes 817 GT), convertisseur YOLO du CV-05b réutilisé (split canonique de 1000 images matérialisé sur disque — pas d'option `fraction` dans ce paquet), deux modèles au budget 1000 × 6 `imgsz=96` : **YOLOv9-tiny** (parité directe avec les lignes YOLO du CV-05b) et **YOLOv9-tiny End-to-End** (sans NMS, appariement un-pour-un — l'idée centrale de DETR au gabarit identique : un seul facteur varie), `ap_voc` maison aux seuils 0,5/0,45, GFLOPs mesurés par `FlopCounterMode` (builtin PyTorch), **cellule licence** lisant licence + SHA de chaque checkpoint à la source (API Hugging Face) avant usage avec refus assertif des non-permissifs, tableau final étendu (lignes committées CV-04/CV-05/CV-05b + deux nouvelles, colonnes licence code et checkpoint), 3 exercices.
  - *Concept-phare* : **Le portage d'un wrapper à l'autre est quasi gratuit** (même format YOLO, même API à trois lignes) — c'est le format qui est le standard, pas l'enseigne ; la fenêtre « détection sans NMS » s'ouvre à variables égales via YOLOv9E2E, les DETR-family modernes restant derrière un plancher de résolution mesuré (topk sur carte 3×3 : crash à 96 comme à 128 px, DETR classique livré inférence-seule) ; **la licence est une colonne du tableau** : AGPL côté ultralytics, MIT + checkpoints permissifs vérifiés à la source côté LibreYOLO.
  - *Mesures dans le carnet* : YOLOv9t 2,76 M params · 0,17 GFLOPs@96 · mAP@0.5 (mêmes 400 images / 817 GT) VOC07 0,909 / VOC10 0,984 ; YOLOv9t-e2e 2,60 M · 0,17 GFLOPs@96 · VOC07 0,906 / VOC10 0,914 ; latence mesurée sur GPU (See #18403, EPIC #16057).
  - *Prérequis en plus* : le CV-05b, dont il réutilise le convertisseur au format YOLO ; noyau `python3`, exécution mesurée sur GPU CUDA.

#### Frontières CV-05b / CV-05c — verdict de l'audit #16834 (v2)

Le verdict ci-dessous est conservé tel quel : il décrit l'état de `main` au moment de l'audit #16834, où ses axes 2 et 3 étaient conditionnels à la fusion de la PR #16715.

**Question initiale** (#16834, candidat 1) : faut-il fusion CV-05b et CV-05c (deux benches Ultralytics livrés à deux jours d'écart) ?

**Verdict : frontières nettes, pas de fusion.** Les deux notebooks se recouvrent sur le **modèle** (`yolov5nu`) et le **terrain** (générateur du CV-04 verbatim, graines identiques), mais se distinguent sur trois axes mesurables qui justifient le split. **Note importante** : les axes 2 et 3 sont **conditionnels à la fusion de la PR #16715** — sur `main` à l'instant de cette re-mesure, CV-05c est encore GPU comme CV-05b, et ni CV-05b ni CV-05c n'exposent `ap_coco_per_image`. Le verdict projette l'état post-#16715, qui est l'état où les frontières sont nettes.

1. **Couverture de la fratrie (axe solide sur main).** CV-05b §4bis (« YOLOv5nu et YOLOv8s : la famille historique et son upgrade ») inclut déjà yolov5nu dans la cellule 16 (`RESULTS = {}` itère sur yolo11n, yolo11s, **yolov5nu**, yolov8s) avec mAP VOC07/VOC10 dans son tableau final §6. Sur main, CV-05b tabule yolov5nu à **0,909 / 0,986** (VOC07 / VOC10). CV-05c tabule le même modèle à **0,909 / 0,972** (cellule 9). **La valeur ajoutée de CV-05c sur main n'est ni le modèle (déjà couvert) ni son mAP (déjà tabulé)** : c'est la profondeur du bench sur ce modèle unique (fine-tune + AP COCO si #16715 merge), pas la complétude d'une fratrie.

2. **Dispositif CPU reproductible (axe projeté, conditionnel à #16715).** Sur main, CV-05c est aussi GPU que CV-05b (mêmes machine et seed). PR #16715 bascule CV-05c vers CPU-only (`myia-po-2026`, `torch 2.13.0+cpu`, 7,4 ms/img yolov5nu) — la **valeur ajoutée post-#16715** est cette baseline CPU reproductible sur machine non-GPU, ce que CV-05b ne prétend pas mesurer. Tant que #16715 n'est pas mergée, cet axe n'existe pas sur main.

3. **Protocole AP COCO intégré (axe projeté, conditionnel à #16715).** Sur main, ni CV-05b ni CV-05c n'exposent `ap_coco_per_image`. PR #16715 l'ajoute en CV-05c §4bis (boucle `ap_voc` 11-points × 10 seuils IoU ∈ {0.50, 0.55, …, 0.95}) avec la liste explicite des trois écarts au COCO canonique (101-points, seuil de confiance, domaine de détection). Cette cellule est référencée par l'issue #16666 comme prérequis pour promouvoir mAP50-95 en protocole principal de la famille. Tant que #16715 n'est pas mergée, cet axe n'existe pas sur main.

**Conclusion** : la duplication apparente est une **complémentarité conditionnelle** — elle n'est mesurable comme frontière nette qu'après la fusion de #16715. Une fusion de CV-05b et CV-05c effacerait la baseline CPU (axe 2) et supprimerait le prérequis #16666 (axe 3). **Acceptance #16834 candidat 1 livrée en PR : verdict rendu, frontières documentées, ordre de merge dépendant de #16715.**

### Autour de CV-06

Le terrain devient hostile, et la question se déplace : ce que le protocole de mesure laisse voir, ou masque.

**CV-06** — [CV-06 — Détection SOTA : YOLO sous ultralytics, scènes difficiles](CV-06-Detection-Ultralytics-Difficult-Scenes-Python.ipynb)

- *Périmètre* : **Générateur hostile** : 30 % d'images avec occlusion par grand rectangle sombre + multi-échelle (40 % petits 8-18 px, 60 % gros 30-60 px), 600 imgs train × 4 époques fine-tune, 3 modèles pré-entraînés comparés : **YOLOv5nu** (anchor-based, 2,5 M params), **YOLOv8s** (anchor-free + C2f, 11,1 M params), **YOLO11m** (C3k2, 20 M params), frise chronologique YOLO 2016-2024 dans la section "Récit YOLO", 3 exercices (taux d'occlusion, dominance petits, combiné).
- *Concept-phare* : **Le protocole de mesure peut masquer la dégradation** : à mAP@0.1, tous les modèles ≥ 0,95 ; le protocole COCO (mAP@0.5:0.95) révélé par `model.val()` capture les vraies différences (YOLOv8s 0,836 contre YOLOv5nu 0,778, YOLO11m 0,716). Leçon de méthodologie d'évaluation : un seuil IoU trop tolérant (= 0,1 style VOC originel) cache les stresseurs.
- *Mesures dans le carnet* : YOLOv5nu 2,51 M · YOLOv8s 11,14 M · YOLO11m 20,05 M paramètres ; mAP@0.1 sur les images de validation difficiles : 0,950 / 0,979 / 0,962 ; recall : 0,957 / 0,990 / 0,983 ; mAP@0.5:0.95 : 0,778 / 0,836 / 0,716 ; latence mesurée sur GPU en batch 1 (See #16337).
- *Identifiants encore en code* : les cellules du CV-06 affichent et commentent encore les anciens identifiants internes `4.6` (ce carnet) et `4.5b` (le CV-05b), et une fois `4.4` ; ils ne partent qu'avec une ré-exécution du carnet, suivie dans #36677.

Les carnets suivants approfondissent ce palier.

- **CV-06b** — [CV-06b — Détection SOTA : le renversement — le camouflage adversarial contre YOLO](CV-06b-Detection-Adversarial-Camouflage-Python.ipynb)
  - *Périmètre* : **Boucle adversariale de Thys et al. 2019 from scratch** contre `yolov5nu` gelé : patch 3×96×96 paramétré sigmoïde (27 648 pixels, le seul objet optimisé), collage différentiable par `grid_sample` à grille affine inverse, EOT (échelle 0,50–0,90 × largeur boîte, rotation ±15°, luminosité, bruit, jitter), perte = somme des scores personne des **ancres dans la boîte du porteur** — avec le diagnostic mesuré qui la fonde (l'ancre maximale de l'image est souvent hors du piéton, 0,83 mesuré sur un arbre-plan : une perte max-global ne descend pas), Adam lr 0,15, 2000 iters batch 8 sur 100 images Penn-Fudan (piétons réels, cible = plus grand piéton, témoins = les autres) ; mesure sur 59 images jamais vues, transfert `yolo11n`, balayage de seuil 0,10–0,50, 3 exercices (taille de patch, EOT réduit vs complet, défense par fine-tuning adversarial) ; encart stance Weckert (Digital Camouflage) / Harvey (CV Dazzle) ↔ privacy computationnelle SC-15/16/17.
  - *Concept-phare* : **Le porteur du patch échappe au détecteur pendant que les témoins restent détectés** — le renversement complet de la lignée : on ne comprend vraiment un détecteur qu'en l'attaquant ; l'attaque est **spécifique** (transfert quasi nul chez un détecteur jamais attaqué) ; le seuil de confiance déplace le problème (il rejette le porteur dans la même plage de confiance que les détections légitimes des scènes difficiles) ; écart digital/physique nommé sans le simuler.
  - *Mesures dans le carnet* : Recall cible 1,000 → **0,525** (chute 0,475) · témoins 0,952 → 0,929 · confiance max in-box 0,783 → 0,350 · transfert `yolo11n` 0,983 → 0,932 (chute 0,051) · dataset via chaîne de repli vérifiée byte-identique (URL canonique UPenn cassée le 05/10/2026, miroir Hugging Face sha256 9095a961…) (See #18990, EPIC #16057).
  - *Prérequis en plus* : le CV-06, que sa navigation cite comme précédent ; noyau `python3`, boucle adversariale mesurée sur GPU CUDA et annoncée à une quinzaine de minutes sur CPU.
- **CV-06c** — [CV-06c — Du patch collé au vêtement porté : le dazzle à l'épreuve du style génératif](CV-06c-Detection-Dazzle-Garment-StyleTransfer-Python.ipynb)
  - *Périmètre* : Le patch dazzle de CV-06b *(ex-4.2k, renuméroté par #19386)* régénéré avec les mêmes réglages (graine 7, EOT complet, Adam 2000 iters), puis demandé **comme texture même du tissu** à Qwen Image Edit 2509 (img2img ComfyUI distant, Bearer depuis `.env`, 3 essais + backoff, graine 12 345), protocole d'attribution à **quatre conditions** — A vêtement non traité, B patch collé (ancre CV-06b), C vêtement stylé, **D contrôle génératif** (même pipeline sur l'image non patchée, prompt sans motif : le placebo de C) —, cap de coût déclaré n = 8 cibles (`RandomState(7)`), `denoise` 0,60 figé après balayage 0,45/0,60/0,75, 3 exercices (seuil de confiance, corrélation B↔C par image, fidélité L2 vs coût).
  - *Concept-phare* : **La mesure, pas l'image, est le livrable — et elle ne donne pas la réponse attendue** : le patch collé rend 44 porteurs sur 59 invisibles (six sur les huit du sous-ensemble), mais le même motif re-rendu comme tissu n'en efface que deux sur huit, quand le pipeline génératif sans motif en efface trois (C 0,750, D 0,625 sur le sous-ensemble) — le médium porte l'essentiel du coût de détection et le motif n'y ajoute rien ; l'écart inverse C−D (+0,125) tient à une image et ne se lit pas comme un effet protecteur ; la scène, elle, paie la régénération (témoins 0,333 en C, 0,167 en D) ; sans la condition D, toute lecture de C aurait été fausse.
  - *Mesures dans le carnet* : A (n = 59) 1,000 / 0,952 / 0,783 · B 0,254 / 0,881 / 0,199 (recall cible / témoins / confiance in-box), contre l'ancre lue dans les sorties committées de CV-06b (0,525 / 0,929 / 0,350) — même profil, magnitude différente : à graine égale, le patch ne se reproduit pas d'un apprentissage à l'autre · sous-ensemble (n = 8) : A 1,000 / 1,000 / 0,786 · B 0,250 / 1,000 / 0,157 · C **0,750** / 0,333 / 0,607 · D 0,625 / 0,167 / 0,589 · **attribution** (recall / conf) : C−A −0,250 / −0,179 · D−A −0,375 / −0,197 · C−D +0,125 / +0,019 · 19 appels génératifs distants (balayage inclus), de 112 à 227 s l'édition sur le service partagé (kernel `py310-gpu`) (See #19387).
  - *Prérequis en plus* : le CV-06b, dont il régénère le patch avec les mêmes réglages et lit l'ancre dans les sorties committées ; noyau `py310-gpu`, et le bras génératif appelle ComfyUI en distant.

## Prérequis — découverte

- [`03-Deep-Learning`](../ApprentissageProfond/README.md) en entier — en particulier [DL-04 (Attention-Transformer from scratch)](../ApprentissageProfond/DL-04-Attention-Transformer-From-Scratch-Python.ipynb) qui partage le mécanisme résiduel.
- NumPy niveau [PythonDonnees (01), carnet 1.2](../PythonDonnees/PyDS-02-Manipulation_de_Donnees_avec_NumPy-Python.ipynb) (broadcast, produits matriciels).
- PyTorch CPU (installé via `pip install torch torchvision`).

## Installation — pratique, tous niveaux

```bash
pip install numpy matplotlib torch torchvision pillow
```

Les carnets CV-02 et CV-03 calculent sur CPU, que la machine ait un GPU ou non (entraînements bornés ; EuroSAT ~94 Mo au premier run pour CV-03 — cache partagé `~/.cache/coursia-datasets`). Les seuils d'entraînement sont calibrés pour la démonstration pédagogique, pas pour la performance ImageNet — voir les notebooks pour les budgets exacts par époque et par taille de sous-ensemble. Les entraînements de CV-04 à CV-06b exigent un GPU pour la recette complète (recette CPU réduite sinon) ; les durées se lisent dans les sorties des carnets et changent à chaque ré-exécution. aucune cellule ne requiert de GPU dédié.

## Pour aller plus loin — recherche

### Lien avec les autres séries

- **`03-Deep-Learning` ↔ Vision (04)** : la résiduelle du CV-02 est exactement le bloc pré-norme du mini-GPT du 3.4. Du MLP tabulaire au Transformer en passant par le CNN, **les mêmes primitives** (forward, backward, résiduelle) se réécrivent sans surprise.
- **[Orchestration d'agents](../OrchestrationAgents/README.md) ↔ Vision (04)** : les notebooks de Track2 chargent des modèles pré-entraînés via des outils ADK ; le CV-03 est la version *from scratch* de la même idée (ResNet18 pré-entraîné, sans orchestration agentique).
- **[Scattering (sous-série 05)](Scattering/README.md) ↔ Vision (04)** : le scattering de la sous-série 05, voisin du CV-01 dans cette même famille, est **la théorie de l'invariance par translation des réseaux convolutifs** — la cascade ondelette-module-moyenne locale construit à la main ce que les couches convolutives du CV-01 acquièrent par apprentissage. Les carnets CV-01 et CV-02 y renvoient dans leur navigation.

### Formalisations Lean

Les lakes ne sont jamais une étape du parcours : la table du parcours principal n'en nomme aucun. Le seul carnet Lean de la série, le CV-02b, est présenté sous « Autour de CV-02 ». Il importe le module `GradientFlow` du lake `learning_theory_lean` : ce lake est décrit dans son [README](../learning_theory_lean/README.md), et l'inventaire transverse des formalisations Lean de la série ML est tenu dans [LEAN_INVENTORY.md](../LEAN_INVENTORY.md), sans être recopié ici.

### Feuille de route

L'Epic #12422 *« Série Vision 04 (à décider) — Évolution des architectures CNN »* est livrée par cette série :
- CV-01 — [le neurone convolutif from scratch](CV-01-Conv-NumPy-Torch-Allclose-Python.ipynb) (livré)
- CV-02 — [pourquoi la profondeur échoue sans résiduelles](CV-02-ConvNet-Profonde-Residuelles-Python.ipynb) (livré)
- CV-02b — [companion Lean : le gradient qui meurt, le gradient qui survit](CV-02b-Lean-GradientFlow-Vanishing-Lean.ipynb) (livré)
- CV-04 — [détection anchor-based from scratch](CV-04-Detection-Anchor-From-Scratch-Python.ipynb) (livré, See #16057)
- CV-04b — [détection anchor-free from scratch](CV-04b-Detection-AnchorFree-From-Scratch-Python.ipynb) (livré — bloc A.2 de #16057, See #16145)
- CV-04c — [détection from scratch : la Focal Loss](CV-04c-Detection-FocalLoss-From-Scratch-Python.ipynb) (livré, See #16057 — bloc A.3 trilogie anchor / anchor-free / focal)
- CV-03 — [transfer learning ResNet](CV-03-TransferLearning-ResNet-Python.ipynb) (livré)

La famille **détection d'objets** poursuit sur l'Epic #16057 (même terrain, même protocole d'évaluation) :

- CV-02b — [Lean : le gradient qui meurt](CV-02b-Lean-GradientFlow-Vanishing-Lean.ipynb), CV-04 — [la détection from scratch à la grille d'anchors](CV-04-Detection-Anchor-From-Scratch-Python.ipynb) (livrés)
- CV-04b — [la détection anchor-free from scratch](CV-04b-Detection-AnchorFree-From-Scratch-Python.ipynb) (livré — bloc A.2 de #16057, See #16145) ; CV-04c — [la Focal Loss dédiée](CV-04c-Detection-FocalLoss-From-Scratch-Python.ipynb) (livré — bloc A.3, See #16165)
- CV-05 — [la détection SOTA torchvision fine-tunée](CV-05-Detection-SOTA-Torchvision-Python.ipynb) (livré — bloc B.1 de #16057) ; CV-05b — [YOLO sous ultralytics + tableau final bloc A vs B](CV-05b-Detection-SOTA-Ultralytics-Python.ipynb) (livré — bloc B.2) ; [CV-05c — Bench YOLOv5](CV-05c-YOLOv5-Bench-Ultralytics-Python.ipynb) (livré, #16346) ; CV-06 — [YOLO sur scènes difficiles (occlusions + multi-échelle)](CV-06-Detection-Ultralytics-Difficult-Scenes-Python.ipynb) (bloc B.3 : extension scènes difficiles, leçon méthodologie, See #16337) ; CV-05d — [second wrapper LibreYOLO + fenêtre sans-NMS E2E](CV-05d-Detection-SOTA-LibreYOLO-Python.ipynb) (bloc B.4 : parité inter-enseignes, colonne licence, See #18403) ; CV-06b — [le camouflage adversarial, capstone de renversement](CV-06b-Detection-Adversarial-Camouflage-Python.ipynb) (See #18990)

Chaque notebook est atomique (1 sujet vérifiable, périmètre et taille conformes aux seuils de découpage du dépôt), avec outputs commités (C.2) et ≥ 3 exercices par notebook (C.1, jamais `raise NotImplementedError`).

## Ressources — tous niveaux

Les sources sont portées par les carnets, auprès des expériences qui s'y appuient. Le CV-01 ouvre en fin de carnet une section « References », le CV-06 une section « Références et provenance », le CV-06b et le CV-06c une section « Références ». Le CV-05d consacre sa section 4 à la licence des checkpoints, vérifiée à la source avant usage.
