# FineTuning — adapter les modèles de langue à vos tâches

<!-- CATALOG-STATUS
series: GenAI-FineTuning
pedagogical_count: 22
breakdown: FineTuning=22
maturity: BETA=22
-->

[↑ GenAI](../README.md) · [→ PostTraining](../PostTraining/README.md)

Adapter un modèle de langage à une tâche, puis savoir dire si l'adaptation l'améliore. La série part du mécanisme — l'adaptation de bas rang écrite à la main — passe par la variante qui tient dans la mémoire d'un GPU portable, et va jusqu'à l'alignement sur des préférences, à la fusion d'adaptateurs et au budget mémoire d'un pas d'entraînement.

Elle s'adresse aux étudiants et enseignants qui savent programmer en Python et connaissent les bases de PyTorch : tenseurs, `nn.Linear`, boucle d'entraînement. Les carnets 01 à 06 chargent un modèle et l'entraînent ; leurs sorties committées ont été produites sur des cartes portables de 8,6 Go (17,2 Go pour le carnet 01). Les carnets 02 à 06 demandent un GPU. Le carnet 01 s'exécute aussi sur CPU, plus lentement, de même que les carnets du socle from-scratch, de 00a à 00d, et le carnet 07, qui est un calcul. La table du parcours donne ce besoin carnet par carnet.

La série est sœur de [PostTraining](../PostTraining/README.md) : ici, les recettes ; là, la raison pour laquelle elles marchent.

> **Le préfixe `00` désigne ici le socle from-scratch.** Ailleurs dans le dépôt, `00` signifie le plus souvent « environnement » ; cette série est l'exception locale : les carnets `00a` à `00d` démontent le mécanisme, et le parcours commence à `01`.

## Comment lire ce README — découverte

Le parcours suit le principe [« Choisir sa vitesse de lecture »](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture) : les numéros nus donnent la progression, les lettres approfondissent un palier.

- **Vous découvrez** : suivez le parcours principal, de 01 à 07. Chaque étape suppose la précédente ; la colonne des prérequis dit à partir de quoi elle se lit.
- **Vous creusez un palier** : ouvrez le socle from-scratch — quatre carnets lettrés (`00a`, `00b`, `00c`, `00d`) qui démontent le mécanisme avant de le déléguer à la bibliothèque.
- **Vous cherchez des prolongements** : « Pour aller plus loin » rassemble les concepts clés, les questions fréquentes, les ponts avec les autres séries et les ressources.

Le fil du parcours : le mécanisme d'adaptation et son réglage (`00a`, `00b`), sa mise en œuvre par la bibliothèque et sa version quantifiée (`00c`, `00d`), puis l'adaptation appliquée — introduction (`01`), quantification (`02`), supervision (`03`), préférences (`04`), fusion et routage (`05`), vision-langage (`06`) — et enfin le budget mémoire d'un pas d'entraînement (`07`).

## Objectifs d'apprentissage

À l'issue de la série, vous serez capable de :

1. **Appliquer** LoRA et QLoRA pour adapter un modèle de langage sur un GPU portable
2. **Transformer** un modèle de base en modèle instructif par SFT, en enseignant un format de réponse
3. **Aligner** un modèle sur des préférences humaines avec DPO
4. **Combiner** plusieurs adaptateurs spécialisés — vecteurs de tâche, interpolation, TIES, DARE — ou router chaque requête vers l'expert compétent
5. **Calculer** le budget mémoire d'un pas d'entraînement et dire ce que la parallélisation échange contre de la communication

### Quelle partie du modèle doit changer ?

Gardez un jeu d’exemples que l’entraînement ne verra jamais. Faites répondre le modèle de départ avec une consigne explicite, puis avec les informations nécessaires dans le contexte. Un échec dû à l’absence d’un document conduit naturellement vers [la recherche documentaire](../RAG-et-Memoire-Semantique/README.md). Si les informations sont là et que le modèle reproduit mal la forme ou la tâche, vous disposez d’une base pour mesurer l’effet d’un ajustement.

Avec [LoRA construit à la main](FT-00a-LoRA-from-scratch-Python.ipynb), repérez la matrice qui reste gelée et les deux matrices entraînables dont le produit fournit la correction. [Les hyperparamètres](FT-00b-LoRA-Hyperparams-from-scratch-Python.ipynb) méritent deux expériences distinctes. Fixez le rang et faites varier le facteur d’échelle. Puis changez le rang tout en maintenant ce facteur constant. Sinon, augmenter la capacité de l’adaptateur modifie en même temps l’amplitude appliquée.

Le transfert sur Fashion-MNIST donne un contrôle visible. Pour les deux extrêmes des trois réglages à rang 4, lorsque `alpha/r` passe de 0,5 à 2, la norme du produit `BA` divisée par le rang descend de 0,3592 à 0,2353, tandis que la norme de la correction effectivement ajoutée monte de 0,7184 à 1,8824. Il faut donc retrouver dans le code la quantité multipliée par `alpha/r` avant d’interpréter une courbe de normes.

## Parcours principal — parcours et prérequis

| # | Notebook | Ce qu'on y apprend | Public et prérequis | Calcul | Pour approfondir |
|---|---|---|---|---|---|
| 01 | [Introduction au fine-tuning](FT-01-Introduction-FineTuning-Python.ipynb) | Trois façons d'adapter le même modèle — plein, partiel, LoRA — comparées sur des nombres entraînables ; puis un fine-tuning de style sur un corpus court, où l'on sépare ce que l'adaptation change de ce qu'elle ne change pas. | Bases PyTorch. Débutant. | CPU possible, plus lentement, ou GPU — modèle chargé en pleine précision | Le mécanisme écrit à la main, en [00a](#approfondissements--le-socle-from-scratch). |
| 02 | [QLoRA et quantification](FT-02-QLoRA-Quantization-Python.ipynb) | La quantification NF4 et la double quantification, puis QLoRA sur un modèle de 1,3 milliard de paramètres : la précision achète de la mémoire, pas de la qualité ; le rang achète de la capacité, pas un meilleur modèle. | Après 01. Intermédiaire. | GPU — modèle de base en 4-bit (QLoRA), comparé au même en 16 bits | Ce que la quantification atteint réellement, mesuré d'avance, en [00d](#approfondissements--le-socle-from-scratch). |
| 03 | [SFT supervisé](FT-03-Supervised-FineTuning-SFT-Python.ipynb) | Enseigner un contrat de format de réponse à un modèle de base : jeu de supervision, template de conversation, tokenisation, puis ce qu'un jeu de supervision trop petit produit à l'inférence. | Après 01. Intermédiaire. | GPU — modèle de base en 4-bit | Le rôle exact du format, dans [00c](#approfondissements--le-socle-from-scratch). |
| 04 | [RLHF et DPO](FT-04-RLHF-DPO-Python.ipynb) | Le pipeline RLHF, le modèle de récompense, puis DPO et sa perte dérivée sans critique ; l'évaluation sépare l'exactitude sur des préférences vues de celle sur des préférences jamais vues. | Après 02 et 03. Avancé. | GPU — un seul modèle, en 4-bit ; les log-probs de référence sont calculées une fois avant l'entraînement | — |
| 05 | [Fusion et routage de modèles](FT-05-ModelMerging-Routing-Python.ipynb) | Combiner des adaptateurs spécialisés sans nouvel entraînement : vecteurs de tâche, interpolation linéaire et sphérique, TIES et DARE, puis un routeur qui choisit l'expert par domaine. | Après 03 et 04. Avancé. | GPU — modèle de base en 4-bit, adaptateurs fusionnés | — |
| 06 | [LoRA vision-langage](FT-06-Vision-Language-LoRA-Python.ipynb) | Adapter le décodeur d'un modèle vision-langage sur une tâche image vers texte bornée par un contrat de sortie, et mesurer ce que l'adaptation gagne sur le modèle de base. | Après 02. Avancé. | GPU — modèle de base en 4-bit | — |
| 07 | [Anatomie mémoire et parallélismes](FT-07-Anatomie-Memoire-Entrainement-Parallelismes-Python.ipynb) | Le budget d'un pas d'entraînement poste par poste, le poids des activations, le recomputing, puis ZeRO et l'anneau all-reduce : ce que la parallélisation échange contre de la communication. | Après 01. Intermédiaire. | CPU — calcul pur | — |

## Approfondissements — le socle from-scratch

Quatre carnets lettrés démontent l'adaptation de bas rang avant de la déléguer à la bibliothèque. Leur numéro porte la lettre de l'étape qu'ils creusent. Les quatre tiennent sur CPU ; les deux premiers ont un jumeau C#, lié à côté de leur nom.

| Palier | Notebook | Ce qu'il approfondit | Calcul |
|---|---|---|---|
| 00a | [LoRA from scratch](FT-00a-LoRA-from-scratch-Python.ipynb) ([C#](FT-00a-LoRA-from-scratch-CSharp.ipynb)) | Le mécanisme à la main : `LoRALinear` en PyTorch pur, initialisation canonique, budget de paramètres entraînables, gel des autres poids, puis la fusion `W + (alpha/r) · B @ A` et la dérive de précision flottante qu'elle introduit. | CPU |
| 00b | [Réglage rang × alpha](FT-00b-LoRA-Hyperparams-from-scratch-Python.ipynb) ([C#](FT-00b-LoRA-Hyperparams-from-scratch-CSharp.ipynb)) | L'ablation du réglage `r × alpha` sur une mini-tâche Fashion-MNIST : ce que le rang achète, ce que l'échelle `alpha/r` dégrade, et la trajectoire d'exactitude sur six époques. | CPU |
| 00c | [La même adaptation avec `peft`](FT-00c-LoRA-SOTA-Comparison-Python.ipynb) | L'adaptation déléguée à `peft.LoraConfig` : mêmes invariants sans écrire la classe, puis le format portable de l'adaptateur — sauvegarde, rechargement, fusion dans le modèle de base. | CPU |
| 00d | [LoRA et QLoRA face à face](FT-00d-LoRA-QLoRA-SOTA-Comparison-Python.ipynb) | La question que la quantification 4-bit ne tranche pas : `bitsandbytes` ne convertit que les couches `Linear`. Ce qu'elle atteint se mesure donc avant d'exécuter — la part convertible d'un modèle donné, comparée sur trois architectures. | CPU |

### Choisir ce que l’exemple enseigne

[La quantification avec QLoRA](FT-02-QLoRA-Quantization-Python.ipynb) porte sur la représentation du modèle de base et son coût mémoire. [L’ajustement supervisé](FT-03-Supervised-FineTuning-SFT-Python.ipynb) apprend à reproduire une réponse de démonstration. Dans [l’apprentissage de préférences](FT-04-RLHF-DPO-Python.ipynb), deux réponses à la même demande peuvent être comparées sans que l’une soit une référence parfaite. Un changement de budget mémoire et un changement de signal pédagogique sont donc deux choix séparables.

Pour préparer le [post-entraînement](../PostTraining/README.md), conservez le modèle de départ, l’adaptateur, les données de validation et quelques erreurs typiques avant et après ajustement. Réservez des formulations nouvelles pour éprouver ce qui se transfère au-delà du format de vos démonstrations.

## Installation

```bash
pip install torch torchvision transformers peft datasets accelerate
pip install bitsandbytes   # quantification 4-bit : 00d, 02, 03, 04, 05, 06
```

`bitsandbytes` exige CUDA : le paquet s'installe sur une machine sans GPU, mais son stub CPU ne quantifie rien. FT-00d exige `bitsandbytes >= 0.43` et signale cette limite.

Les carnets 00a, 00b et 00c téléchargent Fashion-MNIST par `torchvision` ; leur exécution ne demande pas de GPU. Les jumeaux C# lisent les archives originales : placer les quatre fichiers du [dépôt Fashion-MNIST](https://github.com/zalandoresearch/fashion-mnist/tree/master/data/fashion) (`train-images-idx3-ubyte.gz`, `train-labels-idx1-ubyte.gz`, `t10k-images-idx3-ubyte.gz`, `t10k-labels-idx1-ubyte.gz`) dans un dossier et pointer `COURSIA_FASHION_MNIST` vers ce dossier. Le jumeau C# de `00b` lit en plus les indices figés dans [FT-00b-fashion-indices.json](FT-00b-fashion-indices.json) et en vérifie l'empreinte.

Les jumeaux C# s'exécutent dans .NET Interactive, avec `#r "nuget:TorchSharp-cpu, 0.107.0"`.

## Pour aller plus loin

### Concepts clés

**LoRA (adaptation de bas rang)** — la mise à jour des poids est écrite comme le produit de deux matrices de bas rang, de rang `r` bien inférieur à la dimension du poids : l'adaptateur ne transporte qu'une fraction du modèle, et il s'ajoute à des poids gelés. FT-01 affiche le rapport de taille entre l'adaptateur et le modèle complet ; FT-00a écrit le mécanisme et mesure sa fusion.

**QLoRA** — la quantification 4-bit (NF4 et double quantification) appliquée au modèle de base, sur laquelle on pose les adaptateurs LoRA : le modèle tient dans la mémoire d'un GPU portable. FT-02 compare les précisions et les rangs sur plusieurs graines, et montre que le gain porte sur la mémoire, non sur la qualité.

**SFT (supervision)** — un modèle de base n'a jamais vu de notion d'instruction ; on lui apprend une réponse en lui montrant des paires instruction-réponse formatées par un template de conversation. FT-03 travaille le format du contrat, puis l'effet d'un jeu de supervision trop petit.

**DPO (optimisation directe des préférences)** — une alternative au RLHF qui optimise directement sur les paires de préférences, sans modèle de récompense explicite. FT-04 compare les deux, et mesure l'écart entre exactitude sur préférences vues et exactitude sur préférences jamais vues.

**Fusion et routage** — plusieurs adaptateurs spécialisés se combinent sans nouvel entraînement : vecteurs de tâche, interpolation linéaire ou sphérique, TIES et DARE. Le routage prend le chemin inverse : un routeur envoie chaque requête à l'expert compétent. FT-05 implémente les deux et les compare.

### Questions fréquentes

**« Out of memory » pendant l'entraînement.** Une implémentation DPO générique garde deux modèles en mémoire, la politique et sa référence. FT-04 ne le fait pas : il charge un seul modèle, en 4-bit, et calcule une fois, avant l'entraînement, les log-probs de référence, qui servent ensuite de constante. FT-02 documente les lignes de configuration qui décident de la mémoire (`load_in_4bit`, `prepare_model_for_kbit_training`). Le levier le plus simple reste de réduire `per_device_train_batch_size` à 1 et de compenser par `gradient_accumulation_steps`.

**Cette série ou PostTraining ?**

| Aspect | FineTuning | PostTraining |
|---|---|---|
| Question | « Comment faire » : chaque carnet est une boîte à outils qui s'exécute et se mesure | « Pourquoi ça marche » : la perte et ses hypothèses sont dérivées |
| Terrain | L'adaptation sur une tâche, appliquée à un modèle | Le comportement de la perte et de l'alignement, avec leurs conditions de validité |

Les deux séries se suivent : faire FineTuning d'abord pour la pratique, puis PostTraining pour les fondamentaux.

**Quel rang `r` choisir ?** Le rang borne le budget de paramètres entraînables, et l'échelle `alpha/r` décide de l'amplitude effective de la mise à jour. FT-00b mesure ce compromis sur une mini-tâche, en croisant exactitude, budget et scaling ; FT-01 compare des rangs sur un modèle de langage ; FT-02 balaie le rang sur plusieurs graines. Un rang élevé n'améliore pas le modèle : il achète de la capacité.

**`bitsandbytes` ne s'installe pas sur Windows.** Le paquet exige CUDA. Le diagnostic tient en deux vérifications : `torch.version.cuda` doit être défini, et `CUDA_HOME` doit pointer sur l'installation CUDA. Sans GPU, le paquet s'installe mais ne fait rien — c'est ce que FT-00d mesure sur trois architectures.

**Peut-on faire cette série sans GPU ?** Oui pour une partie. Le socle from-scratch s'exécute sur CPU : les sorties committées de 00c portent la mention d'un run sur CPU. FT-01 reste fonctionnel sans GPU, plus lentement, et FT-07 est un calcul pur. Les carnets 02 à 06 chargent et entraînent un modèle : ils demandent un GPU, et leurs sorties committées ont été produites sur des cartes portables de 8,6 Go.

### Ponts avec les autres séries

| Série | Ce qu'elle apporte | Détails |
|-------|-------|---------|
| **[GenAI/PostTraining](../PostTraining/README.md)** | La math derrière le loss | Série sœur : SFT, DPO, GRPO et RLVR traités en profondeur. FineTuning donne les recettes, PostTraining dit pourquoi elles fonctionnent. |
| **[RL — RL-05 MDP / Q-Learning](../../ML/ApprentissageParRenforcement/RL-05-MDP-Programmation-Dynamique-Q-Learning-Python.ipynb)** | Les fondations policy/value | Le socle Bellman et Q est réutilisé par tout post-training. |
| **[RL — RL-06c PPO from scratch](../../ML/ApprentissageParRenforcement/RL-06c-PPO-Depuis-Zero-Python.ipynb)** | L'optimiseur du RLHF | PPO écrit pas à pas, y compris dans sa forme appliquée au post-training. |
| **[RL — RL-09 offline RL](../../ML/ApprentissageParRenforcement/RL-09-RL-Offline-Behavior-Cloning-Python.ipynb)** | SFT comme behavior cloning | DPO comme apprentissage de préférences hors ligne, avec sa contrainte de support. |
| **[RL — RL-10 reward shaping](../../ML/ApprentissageParRenforcement/RL-10-Reward-Shaping-Curriculum-Python.ipynb)** | Le modèle de récompense | Le reward shaping comme récompense apprise, et le reward hacking qu'il préfigure. |

### Ressources

- **Hugging Face PEFT** : https://huggingface.co/docs/peft
- **QLoRA (paper)** : https://arxiv.org/abs/2305.14314
- **DPO (paper)** : https://arxiv.org/abs/2305.18290
- **`bitsandbytes`** : https://github.com/TimDettmers/bitsandbytes
- **MergeKit** : https://github.com/arcee-ai/mergekit — en production, l'outillage industrialise les fusions que FT-05 implémente à la main
- **Fashion-MNIST** : https://github.com/zalandoresearch/fashion-mnist — les archives originales, pour les jumeaux C#
