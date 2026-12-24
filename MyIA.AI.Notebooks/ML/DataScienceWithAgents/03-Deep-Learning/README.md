# 03-Deep-Learning — Le deep learning from scratch : ouvrir la boîte noire couche par couche

[← DataScienceWithAgents (série parente)](../README.md) | [02-ML-Cours (prérequis)](../02-ML-Cours/README.md) | [PythonDonnees (01, fondations) →](../../PythonDonnees/README.md)

**Kernel** : Python 3 (`coursia-ml-training` pour 3.4c, 3.7, 3.9, 3.9d, 3.12 et 3.13) · **Bibliothèques** : NumPy (implémentations from scratch), matplotlib, torch (moteur principal de 3.6b à 3.13 ; parité ailleurs), torchvision, diffusers (3.10) · **Niveau** : intermédiaire (post socle ML) · **CPU** : oui (exceptions : famille compression 3.9b/3.9d/3.9e/3.9g, recette complète ResNet-20 sur GPU, recette CPU de 6 époques sinon — 3.9, formats flottants, s'exécute entièrement sur CPU ; [3.7](3.7-Distillation-Maitre-Eleve.ipynb), dont la recette complète (40 époques, 3 graines, balayage de température) tourne sur GPU et la recette CPU compte 6 époques sur 1 graine ; 3.6c tourne sur CPU ; 3.13b : deux cartes CUDA et conteneur Linux requis — `nccl` n'existe pas sous Windows, exécution via l'image PyTorch officielle, dite comme tel dans le carnet)

## Pourquoi cette série — découverte

Le socle [`02-ML-Cours`](../02-ML-Cours/README.md) laisse un chaînon ouvert. La descente de
gradient y est ouverte à la main ([2.2](../02-ML-Cours/MLC-02-Descente-de-gradient-Python.ipynb)) — mais
sur **une droite** ; le premier réseau de neurones de la formation
([2.9](../02-ML-Cours/2.9-Grokking-Generalisation.ipynb)) est entraîné en PyTorch **boîte
noire** : `loss.backward()` et tout suit. Entre les deux, personne n'a écrit la
**rétropropagation** à la main — l'étape où l'on comprend réellement *pourquoi* un réseau apprend.

Cette série ouvre cette mécanique, un concept par notebook, avec une discipline constante :
**from scratch PUIS framework**. Chaque mécanisme est d'abord implémenté en NumPy pur (sans
autograd), **vérifié** (gradient numérique par différence finie, parité pas-à-pas avec
l'équivalent PyTorch), et seulement ensuite relié à l'API PyTorch que consomment nos autres
séries (RL, PostTraining, ML-Training-Pipeline). L'entraînement final du 2.9 et les
`optimizer = Adam(...)` des séries appliquées deviennent lisibles par construction.

## Comment lire ce README — découverte

Le principe [« Choisir sa vitesse de lecture »](../../../../README.md#choisir-sa-vitesse-de-lecture) distingue trois vitesses de lecture, qui suivent le même fil : le parcours principal, les approfondissements et la recherche.

- **Vous découvrez** : lisez les numéros nus du parcours principal, dans l'ordre, sans ouvrir une seule lettre. Ils forment à eux seuls le fil de la série, du gradient écrit à la main au réseau récurrent, en passant par le diagnostic d'un entraînement qui n'apprend pas.
- **Vous creusez un palier** : la section « Approfondissements » présente, palier par palier, ce que chaque carnet ajoute, ce qu'il mesure et les prérequis qu'il suppose en plus.
- **Vous cherchez la recherche ou l'outillage** : « Pour aller plus loin » rassemble la feuille de route de la série et la famille compression ; « Installation » donne l'environnement.

Chaque section annonce son public dans son titre : découverte, Licence, recherche ou tous niveaux. Les jumeaux Python et C# d'un même carnet partagent leur numéro : choisissez l'implémentation, pas le contenu.

## Parcours principal — Licence

Le parcours suit l'ordre des numéros : chaque carnet suppose les précédents lus, sauf mention contraire dans sa colonne. Les carnets lettrés d'un palier ne sont pas des étapes : ils en approfondissent un aspect et se lisent sous « Approfondissements ». Les jumeaux C# (3.0, 3.0b, 3.1, 3.2 et 3.4d) tournent sous le noyau `.net-csharp` ; les carnets Python, sous un noyau Python 3 (voir « Installation »).

| # | Notebook | Ce qu'on y apprend | Public et prérequis | Pour approfondir |
|---|---|---|---|---|
| 3.0 | [3.0-Théorie-Information](DL-00-Theorie-Information-Python.ipynb) · [C#](DL-00-Theorie-Information-CSharp.ipynb) | Entropie, cross-entropy et KL sur un texte français ; classification, température et pont DPO/GRPO | Licence. Après 2.3, 2.8 et 2.9 de 02-ML-Cours, que sa navigation cite. | [Autour de 3.0](#autour-de-30) : [3.0b](#autour-de-30) · [3.0c](#autour-de-30). |
| 3.1 | [3.1 — Rétropropagation](DL-01-Retropropagation-Python.ipynb) · [C#](DL-01-Retropropagation-CSharp.ipynb) | Le MLP et la rétropropagation à la main (NumPy pur, sans autograd) | Licence. Après 2.2 et 2.9 de 02-ML-Cours, que sa navigation cite. | [Autour de 3.1](#autour-de-31) : les mesures du carnet. |
| 3.2 | [3.2 — Optimisateurs](DL-02-Optimisateurs-Python.ipynb) · [C#](DL-02-Optimisateurs-CSharp.ipynb) | Momentum, Adagrad, RMSProp, Adam et schedules, écrits en NumPy pur puis validés pas à pas contre `torch.optim` | Licence. Après 3.1. | [Autour de 3.2](#autour-de-32) : les mesures du carnet. |
| 3.3 | [3.3 — Régularisation](DL-03-Regularisation-Python.ipynb) | Dropout, weight decay et early stopping écrits à la main sur un MLP construit pour surapprendre (17 000 paramètres, 100 points d'entraînement, 12 étiquettes fausses) | Licence. Après 3.2. | [Autour de 3.3](#autour-de-33) : les mesures du carnet. |
| 3.4 | [3.4 — Attention et Transformer](3.4-Attention-Transformer-From-Scratch.ipynb) | De l'attention mono-tête lisible sur l'inversion de séquence au mini-GPT de 1,25 M entraîné dans le notebook | Licence. Après 3.3. | [Autour de 3.4](#autour-de-34) : [3.4c](#autour-de-34) · [3.4d](#autour-de-34). |
| 3.5 | [3.5 — Phénomènes de généralisation](DL-05-Phenomenes-de-Generalisation-Python.ipynb) | Grokking et double descente reproduits en NumPy pur (MLP à embeddings + Adam à la main), confrontés à la borne PAC du 2.8 | Licence. Sa navigation cite 2.9 et 2.8 de 02-ML-Cours. | [Autour de 3.5](#autour-de-35) : les mesures du carnet. |
| 3.6 | [3.6 — Modèles génératifs](3.6-Modeles-Generatifs.ipynb) | VAE, GAN et diffusion (DDPM) écrits en NumPy pur, même cible (huit modes sur un cercle), même budget (6 000 pas, batch 256, largeur 64), face à une baseline GMM ajustée par EM | Licence. Après 3.5. | [Autour de 3.6](#autour-de-36) : [3.6b](#autour-de-36) · [3.6c](#autour-de-36) · [3.6d](#autour-de-36) · [3.6e](#autour-de-36). |
| 3.7 | [3.7 — Distillation maître-élève](3.7-Distillation-Maitre-Eleve.ipynb) | Distillation teacher/student : un maître entraîné distille son savoir (dark knowledge) vers un élève 3,5× plus petit | Licence. Après 3.6. Noyau `coursia-ml-training`. | [Autour de 3.7](#autour-de-37) : les mesures du carnet. |
| 3.8 | [3.8 — Représentations contrastives](DL-08-Representations-Contrastives-Python.ipynb) | Pré-entraînement contrastif moderne sur vues continues : augmentations contrôlées du sac-de-mots (mask/swap/identité), encodeur MLP et loss InfoNCE écrits from scratch sans autograd, pont explicite vers le skip-gram (cooccurrence discrète vs vue continue) | Licence. Après 3.7. | [Autour de 3.8](#autour-de-38) : [3.8b](#autour-de-38) · les mesures du carnet. |
| 3.9 | [3.9-Compression-Quantization-FP](3.9-Compression-Quantization-FP.ipynb) | La quantification des formats **flottants**, bit à bit : le layout binaire, puis la réduction de largeur FP32 → FP16/BF16 (arrondi, troncature, découpe mantisse/exposant) vérifiée contre `torch.half()` et `torch.bfloat16`, et le débordement mesuré — la partie I, dont la partie entière (INT8, calibration, falaise INT4) est le carnet 3.9d | Licence. Après 3.8. Noyau `coursia-ml-training` ; s'exécute entièrement sur CPU. | [Autour de 3.9](#autour-de-39) : [3.9b](#autour-de-39) · [3.9c](#autour-de-39) · [3.9d](#autour-de-39) · [3.9e](#autour-de-39) · [3.9f](#autour-de-39) · [3.9g](#autour-de-39). |
| 3.9d | [3.9d-Quantization-INT8-Calibration-Python](3.9d-Quantization-INT8-Calibration-Python.ipynb) | La partie entière de la quantification : l'INT8 affine et la fake quantification, les granularités per-tensor et per-channel, les activations dynamiques par hooks et statiques calibrées par min/max puis par divergence de KL (port fidèle TensorRT), et la falaise INT4 — sur ResNet-20/CIFAR-10 entraîné dans le carnet | Licence. Après 3.9, dont il est la partie II. Noyau `coursia-ml-training` ; la recette complète demande un GPU, une recette CPU plus courte est décrite dans le carnet. | [Autour de 3.9](#autour-de-39) : les mesures du carnet. |
| 3.10 | [3.10-Modeles-Generatifs-Diffusion-SOTA](3.10-Modeles-Generatifs-Diffusion-SOTA.ipynb) | Le pendant SOTA de 3.6c/d/e : la bibliothèque `diffusers` (DDPM, DDIM, UNet outillé, pipelines) face aux implémentations maison | Licence. Après 3.6c, 3.6d et 3.6e, dont il est le pendant ; sa navigation le rattache au 3.9g. | [Autour de 3.10](#autour-de-310) : les mesures du carnet. |
| 3.11 | [3.11-Budget-Memoire-Entrainement](3.11-Budget-Memoire-Entrainement.ipynb) | Le budget mémoire d'un entraînement — poids, gradients, états d'optimiseur, activations — **calculé à la main puis confronté à la mesure** sur un mini-GPT réel, chaque écart servant à corriger le modèle (premier volet de #18210) | Licence. Sa navigation ne cite aucun carnet précédent de la série. | [Autour de 3.11](#autour-de-311) : les mesures du carnet. |
| 3.12 | [3.12-Les-Collectives](3.12-Les-Collectives.ipynb) | L'anneau `all-reduce` écrit à la main (reduce-scatter puis all-gather, `batch_isend_irecv`) contre l'appel natif `dist.all_reduce`, sur `gloo`/CPU à 2 et 4 rangs — exactitude, éléments sur le fil, messages, puis chronométrage (deuxième volet de #18210) | Licence. Après 3.11. Noyau `coursia-ml-training`. | [Autour de 3.12](#autour-de-312) : les mesures du carnet. |
| 3.13 | [3.13-Decouper-le-Modele-DDP-ZeRO-FSDP](3.13-Decouper-le-Modele-DDP-ZeRO-FSDP.ipynb) | Où va la mémoire quand on découpe : `DistributedDataParallel`, `ZeroRedundancyOptimizer` (ZeRO-1) et `FullyShardedDataParallel` (ZeRO-2 `SHARD_GRAD_OP` et ZeRO-3 `FULL_SHARD`) mesurés sur le même modèle à 2 et 4 rangs, puis l'occupation du parallélisme de pipeline — GPipe contre 1F1B — comptée par `saved_tensors_hooks` (troisième volet de #18210) | Licence. Après 3.12. Noyau `coursia-ml-training`. | [Autour de 3.13](#autour-de-313) : [3.13b](#autour-de-313). |
| 3.14 | [3.14-Debug-Entrainement-N-Apprend-Pas](3.14-Debug-Entrainement-N-Apprend-Pas-Python.ipynb) | Diagnostiquer un entrainement qui boucle sans faire baisser la perte : loss qui stagne, oscille, explose ou plafonne. Cinq controles systematiques appliques dans l ordre -- data pipeline (shape/range/NaN), loss adaptee a la tache, gradient (norme non-NaN et raisonnable), learning rate (ni trop petit ni trop grand), initialisation (poids pas tous a zero). Le carnet utilise `SGDClassifier` de scikit-learn (CPU strict) sur une classification binaire jouet, la perte mesuree explicitement par `log_loss` a chaque passe -- un diagnostic **avant** l installation de la pile GPU ; les checks 2, 3 et 5 sont outilles sur un petit **MLP PyTorch** (CPU, 1 thread) ou la loss, le gradient et l initialisation deviennent observables | Licence. Sa navigation cite 3.13b comme précédent. | [Autour de 3.14](#autour-de-314) : les mesures du carnet. |
| 3.15 | [3.15-Reseau-Recurrent-a-la-Main](3.15-Reseau-Recurrent-a-la-Main.ipynb) | Le réseau récurrent écrit à la main (NumPy pur) : cellule d'état et BPTT vérifiées par gradient numérique puis parité avec `torch.nn.RNN` ; mémoire mesurée sur un rappel différé (précision contre délai, trois graines) ; gradient qui s'évanouit lu comme un produit de Jacobiens ; cellule à portes (LSTM) écrite à la main, en parité avec `torch.nn.LSTM`, même tâche rejouée, porte d'oubli mesurée puis fermée | Licence. Après 3.1 et 3.2 (BPTT manuelle, Adam en NumPy) ; suit 3.14 dans le parcours. | [Autour de 3.15](#autour-de-315) : les mesures du carnet. |

## Approfondissements — Licence et lectures avancées

Chaque palier a sa sous-section : ce que le carnet du palier montre, puis ce que chaque lettre y ajoute.

### Autour de 3.0

La série commence par les pertes : on ne comprend un réseau qui apprend que si l'on sait ce qu'il minimise.

**3.0** — [3.0-Théorie-Information](DL-00-Theorie-Information-Python.ipynb) · [C#](DL-00-Theorie-Information-CSharp.ipynb) — Les pertes et leurs gradients, la KL comme divergence asymétrique. *Mesures dans le carnet* : H empirique 4,533 bits/caractère, redondance 22,9 % ; KL ≥ 0 ; lissage additif normalisé ; CE et demi-MSE comparées en saturation ; KL minimale à T=1.

Les carnets suivants approfondissent ce palier.

- **3.0b** — [3.0b-Tenseurs-Strides-Vues](3.0b-Tenseurs-Strides-Vues-Python.ipynb) · [C#](3.0b-Tenseurs-Strides-Vues-CSharp.ipynb) — Le support mémoire du tenseur ouvert à la main : buffer, offset, forme et strides en NumPy pur, puis parité mesurée avec PyTorch (vues, `expand` à stride nul, `view` et le gradient qui traverse). **L'adresse comme formule** : toute opération « sans copie » (transposée, slicing, diffusion, fenêtres glissantes/im2col) ne fait que réécrire les pas. *Mesures dans le carnet* : formule d'adresse vérifiée à la main sur chaque construction `as_strided` ; transposée = pas échangés, `shares_memory` vrai ; broadcast 3×4 stocké sur 32 octets (repeat : 96) ; parité torch/numpy des constructions ; `view` sur non contigu → `RuntimeError` capturé ; débit par élément utile dégradé ×2,9 (1 élément par ligne de 64 o, buffer 128 Mo > cache) ; 16 patchs `im2col` égaux à la double boucle ; 4 exercices. *Prérequis en plus* : la navigation du carnet le place entre le 3.0 et le 3.1 ; il manipule des tableaux NumPy (buffer, offset, forme, strides).

- **3.0c** — [3.0c-Le-Neurone-Formel](3.0c-Le-Neurone-Formel-Python.ipynb) — Le neurone formel (perceptron) écrit à la main : biais et fonctions d'activation (step, sigmoide, tanh, ReLU), puis le plafond du neurone seul sur XOR qui motive la couche cachée non linéaire ; parité avec `torch.nn.Linear` et pont explicite vers le MLP qui résout XOR. *Mesures dans le carnet* : plafond XOR du neurone seul 75,00 % ; taux d'erreur 50,00 % sans biais ; parité NumPy / `torch.nn.Linear` à 2,76e-07 (seuil 1e-5) ; le MLP résout les quatre points de XOR (pont vers 3.1) ; 3 exercices. *Prérequis en plus* : la navigation du carnet le place entre le 3.0b et le 3.1 ; il suppose les formes et l'axe du lot vus en 3.0b ; il manipule des tableaux NumPy et torch (CPU, aucun calcul n'exige de GPU).

#### 3.0b — Parité Python / C# et contrats de stockage

[Python — Tenseurs, strides et vues](3.0b-Tenseurs-Strides-Vues-Python.ipynb) · [C# — TorchSharp et témoin NumPy](3.0b-Tenseurs-Strides-Vues-CSharp.ipynb). Le jumeau utilise TorchSharp pour le stockage et l’autograd, et le vrai NumPy via Python.NET pour les témoins et le benchmark.

**Correction de la ligne historique 3.0b ci-dessus.** Les formulations « `view` sur non contigu → `RuntimeError` » et « buffer 128 Mo > cache » y sont trop générales. Les contrats vérifiés dans les deux carnets les remplacent : `view` exige des strides compatibles avec la forme demandée ; certains sous-échantillons non contigus acceptent une vue, tandis que la transposée testée la refuse. Le buffer de 128 Mo ne garantit pas un dépassement du cache L3. Les débits utiles et leur rapport sont mesurés sur cinq essais, avec sommes consommées ; les durées C# incluent Python.NET et dépendent de la machine.

Les alias sont contrôlés par mutation/restauration, la diffusion stocke 32 octets contre 96 pour `repeat`, et les quatre exercices vérifient indices, vues, contiguïté et patchs 2D.

### Autour de 3.1

Le gradient, écrit à la main, est le moteur de tout ce qui suit.

**3.1** — [3.1 — Rétropropagation](DL-01-Retropropagation-Python.ipynb) · [C#](DL-01-Retropropagation-CSharp.ipynb) — **Le gradient vérifié** : différence finie vs analytique, parité exacte avec PyTorch. *Mesures dans le carnet* : écart 1,3e-11 (seuil 1e-6) ; loss initiale, premier pas et trajectoire 3000 iters identiques à 1,1e-16 près ; init nulle = gradient nul (0,500 figé).

### Autour de 3.2

Avec un gradient juste, la question devient comment s'en servir.

**3.2** — [3.2 — Optimisateurs](DL-02-Optimisateurs-Python.ipynb) · [C#](DL-02-Optimisateurs-CSharp.ipynb) — **La parité exacte** : les 5 mises à jour sont celles de torch. *Mesures dans le carnet* : GD/momentum/Adam à 1,11e-16, Adagrad bit-à-bit (0,00e+00), RMSProp à 2,22e-16 (float64, 1 pas) ; Beale : 5 trajectoires superposées (facteur 200 entre lr utilisables) ; MLP du 3.1 : 5 optimisateurs × 3 graines (RMSProp 0,059 < Adam 0,061 < … < GD 0,070) ; schedules : coût en full-batch déterministe, gain sous le plancher de bruit en mini-batch.

### Autour de 3.3

Le modèle suivant est construit pour surapprendre : c'est le terrain des trois remèdes.

**3.3** — [3.3 — Régularisation](DL-03-Regularisation-Python.ipynb) — **Corriger la variance sans changer le modèle** : trois remèdes appliqués au même surapprentissage fabriqué. *Mesures dans le carnet* : sans régularisation : val acc 84,0 % (les 12 erreurs mémorisées) ; dropout p=0,3 : 89,0 % ; early stopping : +4,5 % ; gradient check du dropout (masque gelé) et invariants du dropout inverse (p=0,4, 2000×50).

### Autour de 3.4

L'attention amène la série du perceptron au Transformer.

**3.4** — [3.4 — Attention et Transformer](3.4-Attention-Transformer-From-Scratch.ipynb) — **L'attention jusqu'au bout, sur CPU** : attention + masque causal + multi-têtes + bloc pré-norme, équivalence numérique avec `torch.nn`, mini-GPT char-level entraîné (117 s) sur le *Horla* (Maupassant, domaine public, 59 k caractères). *Mesures dans le carnet* : sac de mots A = B pour phrases opposées (1-9) ; inversion : poids requete 0 = `[0,007 0,007 0,007 0,007 0,007 0,967]` ; multi-têtes maison vs `torch.nn.MultiheadAttention` à 2,38e-07 (assert allclose 1e-5) ; mini-GPT 1 251 040 paramètres : perte ln(85)=4,44 → train 2,46 / val 2,45 en 800 étapes (117 s), perplexité val 11,5 ; 4 têtes spécialisées post-entraînement (diagonale 0,110 / 0,172 / 0,133 / 0,102).

Les carnets suivants approfondissent ce palier.

- **3.4c** — [3.4c-MoE-from-scratch](3.4c-MoE-from-scratch.ipynb) — La couche Mixture of Experts écrite à la main (routeur top-k, capacité par expert avec jetons jetés, loss d'équilibrage `E·Σ f_i·P_i`), son coût mesuré en millisecondes contre deux FFN denses d'équivalence (iso-calcul, iso-paramètres) puis son entraînement dense contre MoE sur la tâche jouet du TV-00b (série TransformerVariants). **Découpler paramètres et calcul** : E experts dont seuls k travaillent par jeton — le banc entrelacé mesure ce que la promesse vaut réellement, routage compris. *Mesures dans le carnet* : routeur vérifié sur cas contrôlés (entropie uniforme 2,0794 = ln 8, tie-break de `topk` exposé) ; banc de coût : MoE E=8 k=2 (1 054 720 params) à 0,96× le temps du dense-32d iso-paramètres et 3,90× celui du dense-8d iso-calcul (rapports calculés dans la même cellule ; ils varient avec la machine et la version de PyTorch, et l'économie peut s'annuler) — le routage top-k a un coût propre qui mange presque toute l'économie théorique ; qualité : la tâche jouet ne discrimine pas (acc 1,000 partout, dit comme tel) — l'information est dans les routeurs : sans loss d'équilibrage, parts de premiers choix 0,309…0,000 ; avec α=0,01, parts 0,118–0,134 quasi uniformes (L_aux 1,315 → 0,997) ; une figure montre, jeton par jeton, les deux experts activés et leur poids ; 3 exercices. *Prérequis en plus* : la navigation du carnet le place juste après le 3.4 ; il s'appuie sur la tâche jouet du TV-00b (série TransformerVariants).
- **3.4d** — [3.4d-Fourier-Features-Biais-Spectral](3.4d-Fourier-Features-Biais-Spectral-Python.ipynb) · [jumeau C#](3.4d-Fourier-Features-Biais-Spectral-CSharp.ipynb) — Le **biais spectral** d'un MLP tanh reproduit empiriquement (Rahaman et al. 2019) face à un signal 1D à 13 cycles, puis débloqué par le mapping de Fourier `γ(x) = [cos(2πB x), sin(2πB x)]` avec `B ~ N(0, σ²)` (Tancik et al. 2020, geste NeRF) — trois régimes mesurés (sous-ajustement, bande utile, aliasing) plus un témoin négatif qui combine σ=50 et h=256 : la capacité mémorise le train sans récupérer le test. **Le MLP n'apprend pas les hautes fréquences** : la NTK tanh a une bande passante trop étroite pour la cible 13 cycles ; un mapping `B ~ N(0, σ²)` adapté la débloque, σ excessif re-sur-ajuste — la MSE comme bande à dépasser, pas comme optimum ponctuel. *Mesures dans le carnet* : garde gradient 2,08e-07 (seuil 1e-5) ; balayage σ (64 pts train / 400 test, seed 0) : baseline 3,23e-01 (plafond spectral), σ=1 1,40e-02, σ=2 minimum à 8,33e-03, σ=5 1,21e-02, σ=10 9,70e-03, σ=20 7,41e-02 (aliasing), σ=50 4,42e-01 ; témoin négatif σ=50 + h=256 (99 073 paramètres) : MSE train 1,36e-07 contre test 4,32e-01, rapport 3,2e-07 — la capacité mémorise le train sans gain au test ; 3 exercices. *Prérequis en plus* : la navigation du carnet le place après le 3.4c ; il travaille un MLP tanh et son gradient.

### Autour de 3.5

Le grokking et la double descente, rouverts à la main après le 2.9 de 02-ML-Cours.

**3.5** — [3.5 — Phénomènes de généralisation](DL-05-Phenomenes-de-Generalisation-Python.ipynb) — **Le phénomène sans la boîte noire** : mémorisation → transition abrupte, et le W de la double descente. *Mesures dans le carnet* : garde gradient ≤ 1e-6 (embeddings inclus) ; grok mesuré : train saturé ~500 pas, test 100 % des dizaines de milliers de pas plus tard (wd = 1) ; contre-témoin wd = 0 ; double descente : pic au seuil M ≈ n (×5 le creux), asymptote moderne sous le creux classique, 20 graines.

### Autour de 3.6

Trois familles génératives écrites sur la même cible, puis chacune creusée.

**3.6** — [3.6 — Modèles génératifs](3.6-Modeles-Generatifs.ipynb) — **Trois objectifs, trois échecs** : le VAE couvre mais moyenne, le GAN s'effondre, la diffusion raffine au prix de 100 passes par échantillon. *Mesures dans le carnet* : garde gradient 1,4e-08 (ELBO + reparamétrisation) et 3,2e-10 (eps-net) ; multi-4-graines : GMM 8/8 disp 0,99 (2,2 s) ; VAE 8/8 disp 6,0 ; GAN 1,5 ± 0,5 modes ; DDPM 8/8 disp 1,51 ; trajectoire de denoising en 5 instantanés (t = 99 → 0).

Les carnets suivants approfondissent ce palier.

- **3.6b** — [3.6b-Modeles-Generatifs-PyTorch](3.6b-Modeles-Generatifs-PyTorch.ipynb) — Versant **framework** du 3.6 : VAE, GAN et DDPM (diffusion) entraînés sur une même cible 2D à 4 modes (mélange de Gaussiennes, PyTorch CPU) puis comparés — ELBO vs adversarial vs débruitage. **Le compromis qualité/diversité** : 4 mécanismes génératifs sur les mêmes métriques (couverture de modes, entropie effective), le GMM empirique en référence « modèle exact ». *Mesures dans le carnet* : médiane sur 3 graines (budget de pas commun) : GMM cov 4/4 ESS 3,96 · VAE cov 4/4 ESS 3,95 · GAN cov 3/4 ESS 2,99 (perte de diversité, un mode jamais couvert) · Diff cov 4/4 ESS 1,62 (couvre mais sous-échantillonne le mode le plus faible) — verdict nuancé, pas de « gagnant » unique. *Prérequis en plus* : le 3.6, dont il est le versant framework ; PyTorch, sur CPU.
- **3.6c** — [3.6c-Modeles-Generatifs-Diffusion-from-scratch](3.6c-Modeles-Generatifs-Diffusion-from-scratch.ipynb) — Le DDPM écrit à la main : schedule β, forme fermée du forward, réseau ε_θ, loss MSE sur le bruit, sampler ancestral — sans librairie de diffusion. **La diffusion sans boîte noire** : chaque pièce du DDPM démontrée et mesurée, schedules linéaire et cosinus comparés à budget égal. *Mesures dans le carnet* : 16 entraînements + échantillonnages (17,7 min CPU) ; MMD médiane sur 4 graines par budget × bande passante : le cosinus domine aux petites σ (budget 24, σ 0,25 : 0,00197), le linéaire reprend aux grandes (budget 12, σ 2,0 : 0,02087 vs 0,02359). *Prérequis en plus* : la navigation du carnet le place après le 3.6b ; il écrit le DDPM sans librairie de diffusion.
- **3.6d** — [3.6d-Modeles-Generatifs-Score-SDE-from-scratch](3.6d-Modeles-Generatifs-Score-SDE-from-scratch.ipynb) — Le passage à la limite continue du DDPM : réseau de score, formulation SDE, et trois solveurs (Euler-Maruyama, Langevin recuit, prédicteur-correcteur) écrits à la main. **La vue continue de la diffusion** : mêmes cibles, plusieurs solveurs, tous mesurés contre un plancher vrai/vrai. *Mesures dans le carnet* : plancher vrai/vrai MMD 1,6e-4 ; Euler-Maruyama (réseau) 0,00156, modes 5/5, 1,0 s ; prédicteur-correcteur 0,00259 ; Langevin recuit 0,00894 (12,6 s) ; contre-exemple « mauvais signe » : 0,680, modes 1/5. *Prérequis en plus* : la navigation du carnet le place après le 3.6c ; il passe le DDPM à la limite continue et écrit ses trois solveurs.
- **3.6e** — [3.6e-Modeles-Generatifs-Conditionnels-from-scratch](3.6e-Modeles-Generatifs-Conditionnels-from-scratch.ipynb) — Génération conditionnelle et classifier-free guidance from scratch : le DDPM conditionné par classe, balayage du poids de guidance w. **Guider sans classifieur** : le compromis adhérence/diversité du CFG mesuré sur le même générateur. *Mesures dans le carnet* : meilleur w = 1,0 sur les trois bandes passantes (MMD 0,009 à 0,029) ; w = 5,0 : adhérence 0,991 mais la diversité s'effondre (MMD jusqu'à 0,27). *Prérequis en plus* : la navigation du carnet le place après le 3.6d ; il introduit le DDPM conditionné et le classifier-free guidance.

### Autour de 3.7

Le savoir d'un maître passe dans un élève plus petit.

**3.7** — [3.7 — Distillation maître-élève](3.7-Distillation-Maitre-Eleve.ipynb) — **Le facteur T² vérifié** : la norme du gradient de la KL brute chute en ~1/T², la KL scalée reste constante ; à budget égal (40 époques, même recette, 3 graines), la distillation fait gagner +1,82 point à l'élève, soit 7,3 σ inter-graines — mais le test apparié par exemple ne conclut pas pour la seule KD logit (p = 0,53) : les deux axes sont mesurés et se lisent séparément. *Mesures dans le carnet* : maître ResNet-20 0,9023 ; élève from scratch 0,8438 ± 0,0009 contre élève distillé 0,8620 ± 0,0023 et élève distillé + hint FitNets 0,8637 ± 0,0020 ; ECE 0,0188 (from scratch) contre 0,0526 (distillé) ; 272 474 paramètres contre 78 042 (ratio 3,5×) ; balayage de température T ∈ {1, 2, 4, 8} sur une graine : 0,8494 / 0,8649 / 0,8613 / 0,8613.

### Autour de 3.8

Les étiquettes s'effacent : la structure du texte apprend la représentation.

**3.8** — [3.8 — Représentations contrastives](DL-08-Representations-Contrastives-Python.ipynb) — **Apprendre des représentations sans étiquettes** : deux vues d'une même phrase attirent leurs embeddings, les autres phrases les repoussent. *Mesures dans le carnet* : sonde linéaire 0,432 (chance 1/7 = 0,143 ; aléatoire gelé 0,161 ; skip-gram BoW 0,154 ; supervisé from scratch 0,368) ; contre-témoin de collapse mesuré (verdict NON) ; ablations température × augmentations × graines avec écart-type inter-graines ; 3 exercices.

Les carnets suivants approfondissent ce palier.

- **3.8b** — [3.8b — Effondrement des représentations JEPA](DL-08b-JEPA-Collapse-Python.ipynb) — **Comprendre l'effondrement des représentations JEPA** : séparer la variation entre exemples d'un décalage partagé par le lot, montrer qu'une normalisation par lot ne voit pas un décalage commun (sortie et gradient mesurés), puis suivre la fraction de variation, le rang effectif et la norme moyenne du lot. Un objectif jouet sur la sortie projetée est comparé à une contrainte directe sur la représentation avant projecteur, sur plusieurs graines avec une classification inspirée de SADL v1 et ses cas synthétiques de contrôle. *Prérequis en plus* : après 3.8 ; le carnet déclare aussi ses liens vers 3.9 et vers JEPA — prédiction latente, Système 1.

### Autour de 3.9

La famille compression part d'un constat et le mesure méthode par méthode : réduire un format soi-même, puis confier le même geste à l'écosystème.

**3.9** — [3.9-Compression-Quantization-FP](3.9-Compression-Quantization-FP.ipynb) — **Un geste, une leçon** : réduire la largeur d'un format flottant soi-même et mesurer exactement ce qu'on perd. *Mesures dans le carnet* : arrondi maison = torch.half()/bfloat16 exactement (0 écart sur 20 000 valeurs) ; troncature = facteur 2,0 en erreur moyenne (FP16 2,009, BF16 1,981) ; erreurs sous les bornes théoriques (FP16 arrondi 4,85e-4 ≤ 4,88e-4) ; falaise FP16 à 65 520 (inf), BF16 la franchit (9,97e37). La partie entière — INT8, calibration, falaise INT4 — est le carnet 3.9d.

Les carnets suivants approfondissent ce palier.

- **3.9b** — [3.9b-Compression-Pruning-from-scratch](3.9b-Compression-Pruning-from-scratch.ipynb) — L'élagage construit à la main : masque de magnitude (`kthvalue`) par couche et global, le piège « sparse n'est pas smaller » (octets et MACs du tenseur dense inchangés), puis élagage **structuré** — filtres entiers, transfert de poids sous la contrainte de couplage résiduel, contrôle d'identité bit-à-bit, recalibrage BatchNorm — et la loterie (LTH), sur le même ResNet-20/CIFAR-10 que `3.9d` Contrepoint §9 : l'outil standard `torch.nn.utils.prune` (`l1_unstructured`) sur le même réseau, `prune.remove` pour replier le masque ; comparatif quatre voies à 90 % gardés (§10) : dense, élagage simple, LTH, outil standard. **Sparse n'est pas smaller** : la sparsité est une propriété des *valeurs*, la taille une propriété des *formes* ; seuls les filtres entiers coupés réduisent réellement poids et MACs. *Mesures dans le carnet* : Référence 0,8980 ; à 80 % gardés sans réentraînement : 0,8965 (par couche) / 0,8994 (global) ; 10 % de zéros : 270 896 valeurs stockées (1058,2 Kio) et 40,81 M MACs inchangés ; structuré keep=0,50 : 80 762 poids (−70,4 %) et 21,48 M MACs (−47,4 %), transfert brut 0,1000 → recalibré BN 0,1000 → réentraîné 0,8402, init aléatoire à largeur égale 0,6944 ; keep=0,75 réentraîné 0,8901 ; LTH 90 % gardés reset+réentraîné 0,8182 ; contrôle d'identité à keep=1,0 : écart max 0 \| Contrepoint §9 : accord des masques manuel/outil 100 % (couche stem ; sparsités 9,999 % / 10,000 %), coupe sans réentraînement 0,8983 ; §10 quatre voies : dense 0,8980 / élagage simple 0,9006 / outil standard 0,8976 / LTH 0,8182. *Prérequis en plus* : la navigation du carnet le place après le 3.9 ; il travaille le même ResNet-20/CIFAR-10 que 3.9d, et la recette complète de ses bras de réentraînement exige un GPU.
- **3.9c** — [3.9c-Pruning-From-Scratch](3.9c-Pruning-From-Scratch.ipynb) — **Compagnon CPU de `3.9b`** : ses trois familles d'élagage (magnitude non structurée, filtres structurés L1, Lottery Ticket) écrites en numpy pur sur MLP 784-256-128-10 / MNIST subset 20k — définitions et mécanismes renvoyés aux §2-§7 de `3.9b`, le carnet ne les re-définit pas — puis confrontation avec `torch.nn.utils.prune` (Bloc B.2 #16060) ; comparatif quatre voies à sparsité contrôlée, le coût CPU (~7 s/époque) rendant possibles les allers-retours que le terrain ResNet-20 interdit. **Sur terrain léger, garder les poids entraînés gagne** : à 20 % de poids conservés (mask réappliqué après `opt.step()`), `torch.nn.utils.prune` 0.9719 et Pruning simple 0.9704 passent devant LTH 0.9678 (0.15 point entre les deux premiers, trop mince pour les départager ; hook `forward_pre_hook` natif, pool global) ; une figure montre où sont les poids gardés, pixel par pixel, et ce que coûte le masque avant ré-entraînement ; l'avantage LTH documenté (Frankle & Carbin 2019) joue sur modèles plus grands — `3.9b` §7. *Mesures dans le carnet* : Dense 0.9675, `torch.nn.utils.prune` 0.9719, LTH 0.9678, Pruning simple 0.9704 ; 235 146 paramètres, ~7s/epoch CPU, 5 epochs/méthode ; 3 exercices C.1. *Prérequis en plus* : la navigation du carnet le place après le 3.9b ; il en est le compagnon CPU et renvoie ses définitions aux sections 2 à 7 du 3.9b.
- **3.9d** — [3.9d-Quantization-INT8-Calibration-Python](3.9d-Quantization-INT8-Calibration-Python.ipynb) — **La partie entière de la quantification** : l'INT8 affine écrit à la main (pas, point zéro, fake quantification), les granularités per-tensor et per-channel, les activations dynamiques par hooks et statiques calibrées par min/max puis par divergence de KL (port fidèle TensorRT), et la falaise INT4 — sur ResNet-20/CIFAR-10 entraîné dans le carnet (40 époques sur GPU). *Mesures dans le carnet* : témoin FP32 0,8984 ; poids INT8 per-tensor 0,8983 / per-channel 0,8983 (erreur relative sur `s3.1.conv1` : 1,020e-02 → 7,667e-03) ; dynamique w-tensor 0,8998 / w-channel 0,8975 ; statique min/max 0,8974 (+0,0010) ; statique KL 0,8982 (+0,0002), seuils de 57 à 100 % du range (médiane 77 %, masse coupée ≤ 0,002 %) ; INT4 0,8686 (−2,98 pt, erreur relative ×18) ; 270 906 poids : 1,08 Mo → 0,27 Mo en INT8 (4,0×), 0,14 Mo en INT4. *Prérequis en plus* : la navigation du carnet le place après le 3.9, dont il est la partie II ; il entraîne le même ResNet-20/CIFAR-10, et la recette complète de 40 époques exige un GPU.
- **3.9e** — [3.9e-Compression-SOTA](3.9e-Compression-SOTA.ipynb) — Le pendant SOTA de 3.9d : la même INT8 par l'écosystème torch.ao — quantification dynamique, FX graphes statiques (MinMax, Histogramme), observateurs déclarés. **L'écosystème contre la main** : même exactitude à ±0,001 (contre son propre témoin), zéro mécanique écrite. *Mesures dans le carnet* : témoin FP32 0,7896 (recette CPU 6 époques) ; dynamique fc INT8 0,7898 (+0,0002) ; FX MinMax 0,7900 (+0,0004, 10 conv fusionnés) ; FX Histogramme 0,7901 (+0,0005) ; taille 1071 Ko → 267 Ko (4,0×) ; latence médiane batch 64 : FP32 19,2 ms → FX INT8 11,1 ms (1,74×) ; chaque écart se lit contre son propre témoin — le repère 3.9d (0,8984, run GPU 40 époques) n'est pas un témoin. *Prérequis en plus* : 3.9d, dont il est le pendant SOTA : la même INT8 par l'écosystème `torch.ao`.
- **3.9f** — [3.9f-Compression-Pruning-SOTA (archive)](_archive/3.9f-Compression-Pruning-SOTA.ipynb) — Le pendant élagage de la famille compression : magnitude pruning écrit à la main (quelques lignes) puis déclaré à l'API `torch.nn.utils.prune` (`l1_unstructured`, `global_unstructured`, `random_unstructured` en contre-témoin, `ln_structured` par canaux), sur le même témoin ResNet-20/CIFAR-10. **Un masque, quatre décisions** : critère, allocation locale/globale, granularité, persistance — l'API garantit le masque (hooks), la main donne le contrôle. *Mesures dans le carnet* : témoin FP32 0,7896 (recette CPU 6 époques) ; main 50 % : 0,5775 ≈ API L1 50 % : 0,5791 (même sélection, écart 0,0016 = ordres flottants) ; global L1 75 % : 0,4031 vs random 75 % : 0,1000 — l'allocation bat l'uniforme à budget égal ; structuré 50 % canaux : 0,1000 (336 canaux morts) ; state_dict 1071 Ko → 2129 Ko (orig+masque) → 1071 Ko après `remove()` ; latence 30,7 → 33,8 ms : rien gagné sans format épars. *Prérequis en plus* : aucun : le carnet est archivé, son contenu est fondu dans le 3.9e (registre : [_archive/README.md](_archive/README.md)).
- **3.9g** — [3.9g-Compression-Comparatif-A-vs-B](3.9g-Compression-Comparatif-A-vs-B.ipynb) — Le capstone comparatif de la famille compression (bloc 7 de #16060) : le même ResNet-20 entraîné une fois (40 époques GPU), passé sous chaque méthode avec les mêmes instruments — accuracy, taille brute + compressée zlib, latence CPU médiane batch 64, FLOPs par hooks, LOC par `inspect.getsource` — INT8 dynamique manuel (per-tensor uint8) vs `quantize_dynamic`, pruning magnitude 50 % post-training par couche (manuel, `kthvalue`) vs `global_unstructured` (sélection globale L1), FP16. **La vraie différence A-vs-B n'est pas l'outillage, c'est la politique** : INT8 dynamique sur un CNN à dominance conv ne touche que 0,2 % des poids (±0,02 pt, aucune accélération — le gain INT8 des CNN vit dans le FX statique de 3.9e) ; à budget de coupes égal, l'allocation globale conserve 5,96 pts de plus que la par couche. *Mesures dans le carnet* : FP32 0,9036 ; INT8 manuel 0,9038 (+0,02, 25 LOC) ≈ torch.ao 0,9036 (0,00, 1 LOC) ; pruning par couche 0,8122 (−9,14, 14 LOC) vs global 0,8718 (−3,18, 1 LOC) ; tailles brutes 1070,6 Ko partout sauf FP16 535,4 Ko (×2,0, 0,9038) ; zlib 1003,6 → 597,2/594,9 Ko pour le pruning (×1,7) ; latence CPU 25,7-30,3 ms sans gain structurel pour aucune méthode ; FLOPs 40,8 M partout ; 3 exercices C.1 (per-channel, taux de coupure par dichotomie, pipeline combiné). *Prérequis en plus* : la navigation du carnet le place après le 3.9e ; le comparatif passe le même ResNet-20 sous les méthodes des carnets précédents de la famille.

### Autour de 3.10

La bibliothèque prend le relais des moteurs écrits à la main.

**3.10** — [3.10-Modeles-Generatifs-Diffusion-SOTA](3.10-Modeles-Generatifs-Diffusion-SOTA.ipynb) — **La librairie : moins de code, plus d'outils, mêmes maths** — et la stochasticité de η rendue visible. *Mesures dans le carnet* : maison ancestral 31 LOC, 92,7 ms/img, MMD 0,0419 ; maison DDIM(20) 22 LOC, 1,6 ms/img ; lib DDIM(20) 8 LOC, 7,0 ms/img, 0,0448 ; classes couvertes 10/10 (maison) vs 9/10 (lib) ; η=1,0 : écart 0,34 entre 2 runs de même x_T.

### Autour de 3.11

Premier volet de l'entraînement distribué : le compte de la mémoire.

**3.11** — [3.11-Budget-Memoire-Entrainement](3.11-Budget-Memoire-Entrainement.ipynb) — **Les activations ne sont pas proportionnelles au lot** : la rétropropagation retient les matrices engagées dans les multiplications, donc la loi est affine, A = A₀ + k·lot — et le terme constant A₀ vaut, à 0,87 % près, les poids eux-mêmes. *Mesures dans le carnet* : formule des paramètres corrigée par la mesure : les termes omis (plongement positionnel, LayerNorms) valaient +4 736/+10 496/+17 280 selon la taille, résidu **0** après correction et décomposé terme à terme (12 288 + 4 608 + 384) ; ajustement affine sur lots 1-32 : A₀ = 3 667 524 o, k = 2 815 488 o/lot, **résidus nuls**, A₀/P = 0,9913, coefficient c = 21,48 valeurs retenues par élément (littérature en précision mixte : 34, rapport 0,63) ; le rapport naïf A/(lot·s·d·L) surestime c à petit lot (49,46 au lot 1 → 22,35 au lot 32) ; lois vérifiées en s (écart ≤ 0,1 %) et en d (A₀ ×3,50/×3,72, k ×1,69/×1,81 — sous-linéaire, dit comme tel) ; budget à lot 8 : petit 8,36 GiB, moyen 56,68 GiB, grand 209,84 GiB, lot maximal 24 GiB → 29 / 1 / ne tient pas ; mesure sur RTX 3090 : après modèle +22,17 MiB contre 22,15 attendus, et pic de rétropropagation 346,56 MiB **inférieur** à la somme analytique 368,52 (rapport 0,940) ; 3 exercices C.1.

### Autour de 3.12

Le deuxième : la communication entre rangs.

**3.12** — [3.12-Les-Collectives](3.12-Les-Collectives.ipynb) — **Le compte, pas la durée** : le volume par rang de l'anneau, 2(p−1)n/p, tend vers 2n quand p grandit — la moitié du schéma naïf à 4 rangs — mais la somme flottante n'étant pas associative, les deux implémentations ne rendent pas le même résultat. *Mesures dans le carnet* : égalité **au bit** avec l'appel natif sur des entiers ; à 4 rangs 12 messages (= 4(p−1)) et 18 éléments envoyés par rang contre 36 pour le schéma naïf (exactement p/2), à 2 rangs 12 contre 12 (aucun gain) ; la non-associativité est d'abord établie hors réseau — ((1e16+1,0)−1e16)+3,0 = 3,0 contre (1e16−1e16)+(1,0+3,0) = 4,0 — puis **retrouvée dans la mesure** : à 4 rangs l'anneau rend 3,0 et le natif 4,0 (écart 1,0), à 2 rangs les deux coïncident (1e16, le petit terme absorbé) ; chronométrage : à 4 rangs et 2 Mo l'anneau est plus lent sans recouvrement (facteur 1,3-1,6 selon la série), à 32 Mo les deux plages se recouvrent (inséparables, dit comme tel) ; inversion mesurée que le carnet n'explique pas — à 32 Mo le natif à 2 rangs (0,102-0,284 s) est ~1,8× plus lent qu'à 4 rangs (0,068-0,119 s) ; noyau `coursia-ml-training` **requis** (`gloo` échoue à créer son périphérique sous le noyau générique — mesuré) ; 3 exercices C.1.

### Autour de 3.13

Le troisième : le découpage du modèle.

**3.13** — [3.13-Decouper-le-Modele-DDP-ZeRO-FSDP](3.13-Decouper-le-Modele-DDP-ZeRO-FSDP.ipynb) — **Ce qui est découpé décide de tout, et deux stratégies peuvent coïncider au repos** : ZeRO-2 et ZeRO-3 rendent le même total à l'arrêt, parce que la différence documentée entre elles est *quand* FSDP resharde les paramètres — donc dans le pic, invisible sur un relevé au repos, et dit comme tel. *Mesures dans le carnet* : par rang sur 526 336 paramètres (4P = 2 105 344 o) : DDP 8 421 440 o (4,00 P) à 2 **comme** à 4 rangs — répliqué, insensible au monde ; ZeRO-1 6 316 064 o (3,00 P) puis 5 263 376 o (2,50 P), seul l'état d'optimiseur (8P) se divisant ; ZeRO-2 et ZeRO-3 identiques, 4 210 692 o (2,00 P) puis 2 105 348 o (1,00 P) ; deux pièges de mesure documentés — l'état de ZeRO-1 vit dans l'optimiseur **local** (`opt.optim.state`), une lecture sur l'enveloppe rend 0 et fabrique une économie totale qui n'existe pas, et FSDP refuse le CPU dans sa seule branche d'auto-détection, qu'un `device_id=torch.device("cpu")` explicite contourne légitimement ; pipeline à 2 rangs : pic de tenseurs vivants du dernier étage 5 × horizon pour GPipe (10 / 20 / 40 aux horizons 2 / 4 / 8) contre **constant à 5** pour 1F1B, pour 40 sauvegardes dans les deux cas — et `mb_args` attend un **micro-lot**, le lot complet faisant bloquer `gloo` sans message ; 3 exercices C.1.

Les carnets suivants approfondissent ce palier.

- **3.13b** — [3.13b-Deux-Cartes-Reelles-DDP-FSDP-nccl](3.13b-Deux-Cartes-Reelles-DDP-FSDP-nccl.ipynb) — Le même dispositif que 3.13 transporté sur deux vraies cartes hétérogènes (RTX 3090 et RTX 3080 Ti) sous `nccl`, dans un conteneur Linux : DDP puis FSDP `FULL_SHARD` à 2 rangs, un par carte — le **pic CUDA** mesuré (`max_memory_allocated`, pas recalculé) et le **temps par pas** s'ajoutent aux octets détenus, puis le diagnostic du rang lent : une pause de 50 ms injectée après chaque pas sur un seul rang (quatrième volet de #18210, sous #19256). **Le découpage paie en mémoire et facture en temps — et dans un couple déséquilibré, celui qui attend n'est pas celui qui traîne** : le sharding divise l'état détenu mais rallonge le pas, car chaque couche se regroupe à la volée ; et l'attente du all-reduce se lit chez la carte **saine**, pas chez la lente. *Mesures dans le carnet* : par rang sur 134 M paramètres : DDP détient 4,00 P et pointe à 3 091 Mo, FSDP retombe à 2,00 P et pointe à 1 299 Mo — **au-dessus** du 2P nu (1 074 Mo) : les tampons de regroupement vivent par-dessus l'état découpé ; le pas médian est d'environ 70 % plus long sous FSDP que sous DDP (rang 0), pour un pic réduit d'un facteur d'environ 2,4 — un arbitrage, pas un gain gratuit ; rang lent : avec la pause de 50 ms sur le rang 0, le rang sain attend un peu plus que la pause de l'autre à chaque pas ; exécution via l'image PyTorch officielle CUDA (`--gpus all`, `--shm-size 8g`) ; 3 exercices C.1. *Prérequis en plus* : le même dispositif que le 3.13, sur deux cartes CUDA et un conteneur Linux : `nccl` n'existe pas sous Windows.

### Autour de 3.14

Le socle feedforward se referme sur le diagnostic : reconnaître lequel des mécanismes précédents est cassé.

**3.14** — [3.14-Debug-Entrainement-N-Apprend-Pas](3.14-Debug-Entrainement-N-Apprend-Pas-Python.ipynb) — **Tout entrainement qui tourne sans apprendre releve d un des cinq controles casse** -- lr trop petit (stagne a la perte initiale), lr trop grand (oscille puis explose), data pipeline (X et y de shapes incompatibles ou normalisation absente), initialisation (matrices de poids a zero), ou loss non adaptee a la tache (`squared_loss` sur classification, par exemple). Les **cinq** checks sont outilles dans le carnet -- 1 et 4 sur le modele lineaire, 2, 3 et 5 sur un reseau reel -- et le diagnostic tient en moins de cinq minutes sur CPU, avant de bruler du budget GPU. *Mesures dans le carnet* : mesure a graine fixe (random_state=42) -- lr=1e-6 : la perte reste au niveau du hasard, 0.6931 a 0.6896 en 50 passes -- lr=10.0 : la perte oscille (0.66, 0.24, 0.53) sans converger -- lr=50.0 : la perte depasse 1, le modele se trompe avec confiance -- lr=0.01 : 0.69 des la premiere passe a 0.38, puis 0.11 en 30 passes. Le diagnostic tranche les six taux testes (stagne / converge / oscille / explose). Sur le reseau (MLP tanh 2x16, 337 parametres) : initialisation nulle -> gradients de poids exactement nuls (perte 0.693147 -> 0.693035, exactitude 203/400 = classe majoritaire) ; profondeur 10 -> gradient de 6.917583e-04 sur la 1re couche contre 2.535290e-02 sur la derniere (rapport 36.65), mais convergence a 5000 pas (perte 0.000566, exactitude 1.0000) ; MSE(sigmoid) -> perte affichee 0.047013 meilleure que la BCE (0.102390) mais log_loss 0.193940 contre 0.102249. Exercices C.1 : reproduire les deux patterns symptomatiques, puis appliquer le diagnostic a un modele lineaire malade.

### Autour de 3.15

**3.15** — [3.15-Reseau-Recurrent-a-la-Main](3.15-Reseau-Recurrent-a-la-Main.ipynb) — **La mémoire d'un réseau récurrent se mesure, et sa limite se lit dans le gradient** : la cellule simple $h_t = \tanh(x_t W_x + h_{t-1} W_h + b_h)$ et sa rétropropagation à travers le temps (BPTT) sont écrites en NumPy pur — gradient numérique, puis parité avec `torch.nn.RNN` — puis entraînées sur une tâche de rappel différé (un symbole au pas 0, $k$ pas de silence, un signal au pas $k + 1$) où la précision ne décroît pas progressivement : **elle tire au sort** selon la graine. La cause est mesurée pas par pas : le gradient qui remonte vers le passé est un **produit de Jacobiens** $\mathrm{diag}(1 - h_t^2)\, W_h^\top$, dont le facteur par pas suit le rayon spectral de la matrice récurrente. La **cellule à portes** (LSTM : trois sigmoïdes autour d'un état de cellule additif, écrite à la main et en parité avec `torch.nn.LSTM`) rejoue la même tâche au même budget ; sa porte d'oubli est mesurée sur les modèles entraînés, puis fermée après coup. *Mesures dans le carnet* (CPU, `float64`, graines fixées) : BPTT de la cellule simple vérifiée à $2,4 \times 10^{-11}$ (gradient numérique) et $5,6 \times 10^{-17}$ (parité `torch.nn.RNN`) ; cellule simple ($H = 32$, 1 608 paramètres) : trois graines sur trois jusqu'à $k = 8$, puis 1,000 / 0,248 / 0,251 à $k = 12$, 0,115 / 0,884 / 1,000 à $k = 30$ et 0,115 / 0,633 / 0,113 à $k = 50$ ; gradient : rapport $5,65 \times 10^{-8}$ entre le pas initial et le pas final sur 31 Jacobiens, facteur 0,5837 par pas pour un rayon spectral de 0,608 — budget doublé : 1,000 / 0,856 / 0,504 ; matrice récurrente orthogonale d'échelle 0,9 : 1,000 sur trois graines ; cellule à portes ($H = 16$, 1 800 paramètres) : trois graines sur trois jusqu'à $k = 30$, 1,000 / 1,000 / 0,251 à $k = 40$ ; porte d'oubli : ouverture moyenne entre 0,986 et 0,994 pendant le silence quel que soit le délai, rétention moyenne 0,538 à $k = 50$ ; porte fermée après coup (biais décalé de $-100$) : précision 0,115 dès $k = 8$. Exercices C.1 : BPTT tronquée, produit des Jacobiens explicite, précision quand on fige la porte d'oubli.

## Prérequis — découverte

- [02-ML-Cours](../02-ML-Cours/README.md) en entier — en particulier [2.2 (descente de
  gradient)](../02-ML-Cours/MLC-02-Descente-de-gradient-Python.ipynb), [2.8 (théorie PAC, la borne que
  ce notebook confronte)](../02-ML-Cours/MLC-08-Theorie-PAC-Python.ipynb) et
  [2.9 (le grokking boîte noire que le 3.5 rouvre à la main)](../02-ML-Cours/2.9-Grokking-Generalisation.ipynb)
- NumPy niveau [1.2](../../PythonDonnees/notebooks/PyDS-02-Manipulation_de_Donnees_avec_NumPy-Python.ipynb)
  (produits matriciels, broadcast)

## Installation — pratique, tous niveaux

```bash
pip install numpy matplotlib
# torch : parité en 3.1-3.4 et 3.15, moteur principal en 3.6b, 3.7, 3.9-3.9g, 3.10 à 3.13
# (kernel coursia-ml-training pour 3.4c, 3.7, 3.9, 3.9d, 3.12 et 3.13) ; 3.10 exige en plus diffusers :
# 3.12 utilise torch.distributed (gloo, CPU) : rien à installer de plus, mais le
# noyau doit être un torch dont gloo sait créer son périphérique — le noyau
# générique échoue là-dessus (le carnet le documente, la mesure à l'appui).
# 3.13 ajoute torch.distributed.fsdp et torch.distributed.pipelining, livrés avec
# torch : rien à installer non plus.
pip install torch torchvision
pip install diffusers
```

Tous les notebooks tournent sur CPU — la plupart en moins de dix minutes. Exceptions : la famille compression ([3.9b](3.9b-Compression-Pruning-from-scratch.ipynb), [3.9d](3.9d-Quantization-INT8-Calibration-Python.ipynb), [3.9e](3.9e-Compression-SOTA.ipynb), [3.9f](_archive/3.9f-Compression-Pruning-SOTA.ipynb), [3.9g](3.9g-Compression-Comparatif-A-vs-B.ipynb)) entraîne ResNet-20 sur CIFAR-10 — la recette complète (40 époques, bras de réentraînement compris pour 3.9b) exige un GPU ; sur CPU ces notebooks tournent une recette réduite de 6 époques (3 pour les bras de 3.9b), le témoin GPU de 3.9d (0,8984) servant de référence croisée. [3.9](3.9-Compression-Quantization-FP.ipynb), lui, s'exécute entièrement sur CPU : ses mesures portent sur les formats flottants, sans entraînement de ResNet-20 (la partie entière est le carnet 3.9d). [3.7](3.7-Distillation-Maitre-Eleve.ipynb) s'exécute sur les deux : sa recette complète (40 époques, 3 graines, balayage de température) est celle de l'exécution committée, sur GPU — et le carnet passe seul à une recette réduite (6 époques, 1 graine) sans GPU. Et [3.6c](3.6c-Modeles-Generatifs-Diffusion-from-scratch.ipynb) s'exécute sur CPU pour ses 16 entraînements.

## Pour aller plus loin — recherche

### Voir aussi : la compression des modèles

La famille `3.9-*` est recomposée en **vue d'ensemble** dans la série Compression :
[Compression-05 — Compression des modèles : quantifier, élaguer, distiller](../../../SciencesCalcul/Informatique/Compression/Compression-05-MLCompression-Python.ipynb)
reprend ses cellules essentielles (quantification FP16/INT8, élagage par
magnitude, distillation) sur un terrain synthétique léger, mesure chaque
technique avant/après sur une même référence CPU, et relie la boucle au
compression-progress de Schmidhuber (ICT-17b). Les carnets `3.9-*` restent la
version complète — ResNet-20/CIFAR-10, from scratch puis écosystème.

### Feuille de route

Les deux chantiers annoncés par cette feuille de route sont livrés : théorie de l'information
appliquée — entropie, KL, cross-entropy (#12420, livrée par #12640 → notebook
[3.0](DL-00-Theorie-Information-Python.ipynb)) ; régularisation — dropout, weight decay, early stopping
(#12409, livrée par #12527 → notebook [3.3](DL-03-Regularisation-Python.ipynb)). Le fil directeur n'a
pas changé et vaut pour la suite : chaque mécanisme écrit à la main, vérifié contre torch,
puis consommé via l'API officielle.

**Bloc A — Compression de modèles from scratch** (EPIC #16060, clos — sous-notebooks par technique, tous livrés) :
- Bloc A.1 — Quantification FP32→FP16 [3.9] (#16127, MERGED 2026-09-15)
- Bloc A.2 — Quantification INT8 [3.9d] (#16094, MERGED po-2023 — absorbé dans le carnet [3.9d](3.9d-Quantization-INT8-Calibration-Python.ipynb), la partie II de la famille)
- Bloc A.3 — Pruning from scratch [3.9b], et son compagnon CPU [3.9c] (MERGED po-2025 le 2026-10-21 par #21649 — unstructured magnitude, structured filter pruning, Lottery Ticket Hypothesis ; partition des rôles entre les deux carnets livrée par #21648)
- Bloc A.4 — Distillation teacher/student [3.7] (#12675, MERGED — teacher/student sur MLP, puis le terrain ResNet-20/CIFAR-10 du carnet de distillation archivé fusionné dedans : hints FitNets et section température approfondie)

**Bloc B — Confrontation au SOTA** (mêmes techniques, via les libs standard) :
- Bloc B.2 — `torch.ao.quantization` + `torch.nn.utils.prune` [3.9e] (fusion ; 3.9f archivé).
- Bloc 7 — Comparatif capstone A vs B [3.9g] : le même ResNet-20 sous chaque méthode, mêmes instruments (accuracy, taille brute/zlib, latence CPU, FLOPs, LOC) — ferme l'EPIC #16060.

**Bloc C — Entraînement distribué** (#18210, livré — prolongé par #19256) — ce qu'un pas
d'entraînement coûte quand le modèle ne tient plus sur une machine :
- Volet 1 — Budget mémoire d'un entraînement [3.11] (#18210) : les quatre postes, calculés puis mesurés, et la loi affine des activations.
- Volet 2 — Les collectives [3.12] (#18210) : l'anneau all-reduce à la main contre l'appel natif, comptes sur le fil à l'appui.
- Volet 3 — DDP / ZeRO / FSDP et parallélisme de pipeline (GPipe contre 1F1B) [3.13] (#18210) : la mémoire par rang selon la stratégie de découpage, et l'occupation en vol des activations selon l'ordre des micro-lots.
- Volet 4 — Deux vraies cartes : DDP et FSDP sous `nccl`, et le rang qui fait attendre l'autre [3.13b] (#19256) : le pic CUDA et le temps par pas mesurés sur cartes hétérogènes, et la signature du déséquilibre — l'attente se lit chez la carte saine.

## Ressources — tous niveaux

Le [glossaire de la série](GLOSSAIRE.md) fixe le vocabulaire des cinq premiers carnets (3.0 à 3.4), tel qu'il est prouvé par leurs mesures.

Cette série ancre ses carnets dans la **référence canonique du deep learning** : *Deep Learning* (Goodfellow, Bengio & Courville, MIT Press, 2016). Les chapitres cités par les carnets de la série :

| Chapitre | Sujet | Carnet(s) d'ancrage |
|---|---|---|
| ch. 5 | Machine learning de base | [3.0-Théorie-Information](DL-00-Theorie-Information-Python.ipynb) (entropie, KL) |
| ch. 6 (6.5) | Réseaux feedforward, backprop | [3.1-Rétropropagation Python](DL-01-Retropropagation-Python.ipynb) · [C#](DL-01-Retropropagation-CSharp.ipynb) — gradients manuels et témoin autograd TorchSharp ; données et baseline sklearn via Python.NET en C# |
| ch. 7 (5.2.2, 7.5, 7.8) | Régularisation | [3.3-Régularisation](DL-03-Regularisation-Python.ipynb) |
| ch. 8 (8.1-8.3) | Optimisation pour le deep learning | [MLC-02-Descente-de-gradient-Python](../02-ML-Cours/MLC-02-Descente-de-gradient-Python.ipynb) (carnet 02, ancrage par [#19329](https://github.com/jsboige/CoursIA/pull/19329)) |
| ch. 9 | Réseaux convolutifs | [CV-01-Conv-NumPy-Torch-Allclose-Python](../../Vision/CV-01-Conv-NumPy-Torch-Allclose-Python.ipynb) |
| ch. 10 (10.7, 10.10.1, 10.10.2) | Réseaux récurrents, dépendances à long terme, cellules à portes | [3.15-Reseau-Recurrent-a-la-Main](3.15-Reseau-Recurrent-a-la-Main.ipynb) |
| ch. 14 | Autoencodeurs | (passerelle vers [3.6](3.6-Modeles-Generatifs.ipynb) / [3.6b](3.6b-Modeles-Generatifs-PyTorch.ipynb), ch. 20) |
| ch. 20 (20.10.3, 20.10.4, 20.10.5) | Modèles génératifs profonds (VAE, GAN, débruitage) | [3.6 — Modèles génératifs](3.6-Modeles-Generatifs.ipynb), [3.6b-Modeles-Generatifs-PyTorch](3.6b-Modeles-Generatifs-PyTorch.ipynb) |

**Lecture recommandée du livre** pour cette série : ch. 6 (pour [3.1](DL-01-Retropropagation-Python.ipynb)), ch. 8 (pour [2.2](../02-ML-Cours/MLC-02-Descente-de-gradient-Python.ipynb) et [3.2](DL-02-Optimisateurs-Python.ipynb)), ch. 9 (pour [4.1](../../Vision/CV-01-Conv-NumPy-Torch-Allclose-Python.ipynb)), ch. 10 (pour [3.15](3.15-Reseau-Recurrent-a-la-Main.ipynb)), ch. 20 (pour [3.6](3.6-Modeles-Generatifs.ipynb), [3.6b](3.6b-Modeles-Generatifs-PyTorch.ipynb), [3.6c](3.6c-Modeles-Generatifs-Diffusion-from-scratch.ipynb), [3.6d](3.6d-Modeles-Generatifs-Score-SDE-from-scratch.ipynb), [3.6e](3.6e-Modeles-Generatifs-Conditionnels-from-scratch.ipynb)). Le carnet [3.2 Optimisateurs Python](DL-02-Optimisateurs-Python.ipynb) et son [jumeau C#](DL-02-Optimisateurs-CSharp.ipynb) comparent les règles manuelles à PyTorch ou TorchSharp, avec le jeu scikit-learn transmis via Python.NET côté C#. Le livre est **PDF archivé** dans le gisement partagé — voir [docs/reference/bibliography-hygiene.md](../../../../docs/reference/bibliography-hygiene.md).

**Survey unificateur** (à lire en complément pour la série 3.6) : Luo, C. (2022), *Understanding Diffusion Models: A Unified Perspective* — démontre dans « Three Equivalent Interpretations » (p. 15-17, éq. 115-118) que prédire $\epsilon$, prédire $x_0$ et régresser le score sont trois réparamétrisations du même objectif ; c'est l'arc de fond des carnets 3.6, 3.6c, 3.6d, 3.6e. Ancré par le [3.6d](3.6d-Modeles-Generatifs-Score-SDE-from-scratch.ipynb) (passerelle vers le score) et le [3.10-Modeles-Generatifs-Diffusion-SOTA](3.10-Modeles-Generatifs-Diffusion-SOTA.ipynb) (librerie `diffusers`).
