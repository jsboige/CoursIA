# FineTuning — qu'a appris le modèle en changeant si peu de poids ?

<!-- CATALOG-STATUS
series: GenAI-FineTuning
pedagogical_count: 22
breakdown: FineTuning=22
maturity: BETA=22
-->

[↑ GenAI](../README.md) · [Le mécanisme de LoRA](#approfondissements--licence-avancée) · [→ PostTraining](../PostTraining/README.md)

Un disque jaune apparaît sur une image. Le modèle se lance dans une description. Après adaptation, il écrit `[IMG] forme=disque couleur=jaune [FIN]`. Qu'a-t-il appris ? À reconnaître le disque, à nommer sa couleur, à s'arrêter au bon endroit ? Une seule réponse réussie laisse ces questions ouvertes. Le [carnet de vision](FT-06-Vision-Language-LoRA-Python.ipynb) en fait trois mesures distinctes. Les scores de forme et de couleur portent sur les champs extraits de la réponse. Si le texte échappe à l'analyseur, ces scores ne suffisent donc pas à juger ce que le modèle a reconnu.

Cette distinction guide toute la série. On commence par compter les paramètres qu'on autorise à changer. On choisit ensuite les exemples et le signal d'apprentissage. Au moment d'évaluer, il faut revenir à l'usage attendu. Livrer un petit adaptateur, produire un texte facile à analyser et répondre correctement à une question nouvelle sont trois réussites différentes.

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture). Si vous connaissez les tenseurs et une boucle d'entraînement PyTorch, ouvrez **01**. Si vous voulez savoir pourquoi le modèle donne exactement la même réponse au moment où on lui ajoute l'adaptateur, partez de **00a**. Les lettres **00a à 00d** désignent ici le travail sur le mécanisme. Pour préparer une séance sans carte graphique, voyez [l'environnement](#préparer-la-séance).

### Objectifs d'apprentissage

1. **Construire** une adaptation de bas rang (LoRA), vérifier les poids gelés et recharger l'adaptateur.
2. **Choisir** entre supervision, préférences et routage selon le comportement à obtenir.
3. **Mesurer** le coût d'un pas d'entraînement et évaluer le résultat sur des exemples tenus à l'écart.

## Parcours principal — Licence

Les liens principaux ouvrent la version Python en français. Les éditions anglaises reprennent les sorties de la même expérience.

| # | Notebook | Ce qu'on y apprend | Public et prérequis | Pour approfondir |
|---|---|---|---|---|
| 01 | [Adapter un modèle de langue](FT-01-Introduction-FineTuning-Python.ipynb) · [EN](FT-01-Introduction-FineTuning-Python_en.ipynb) | Comparer adaptation complète, partielle et de bas rang, puis examiner deux textes après un entraînement de style. | Bases de PyTorch, CPU ou GPU | [00a et 00b · écrire et régler LoRA](#approfondissements--licence-avancée) |
| 02 | [Quantifier avec QLoRA](FT-02-QLoRA-Quantization-Python.ipynb) · [EN](FT-02-QLoRA-Quantization-Python_en.ipynb) | Réduire la précision des poids de base, puis faire varier le rang et mesurer la perplexité sur du texte réservé. | Après 01, GPU | [00c et 00d · vérifier ce que transforme la bibliothèque](#approfondissements--licence-avancée) |
| 03 | [Enseigner un format par supervision](FT-03-Supervised-FineTuning-SFT-Python.ipynb) · [EN](FT-03-Supervised-FineTuning-SFT-Python_en.ipynb) | Transformer des échanges en exemples d'entraînement supervisé (SFT) et rechercher les balises attendues dans le texte généré. | Après 01, GPU | [Lire les dénominateurs](#le-format-et-la-préférence) |
| 04 | [Apprendre des préférences](FT-04-RLHF-DPO-Python.ipynb) · [EN](FT-04-RLHF-DPO-Python_en.ipynb) | Optimiser directement le choix entre deux réponses par DPO et comparer les paires connues aux paires inédites. | Après 02 et 03, GPU | [Écart de généralisation](#le-format-et-la-préférence) |
| 05 | [Fusionner ou choisir un spécialiste](FT-05-ModelMerging-Routing-Python.ipynb) · [EN](FT-05-ModelMerging-Routing-Python_en.ipynb) | Combiner les modifications de poids, puis apprendre à orienter chaque question vers un adaptateur. | Après 03 et 04, GPU | [Évaluer le routeur](#deux-décisions-à-évaluer-séparément) |
| 06 | [Passer de l'image au texte](FT-06-Vision-Language-LoRA-Python.ipynb) · [EN](FT-06-Vision-Language-LoRA-Python_en.ipynb) | Adapter le décodeur en laissant la partie visuelle fixe. Mesurer séparément le format, la forme et la couleur. | Après 02 et 03, GPU | [Changer le test](#deux-décisions-à-évaluer-séparément) |
| 07 | [Où passe la mémoire ?](FT-07-Anatomie-Memoire-Entrainement-Parallelismes-Python.ipynb) | Compter poids, gradients, états de l'optimiseur et activations. Simuler les échanges entre cartes. | Après 01, CPU | [Recalcul et parallélisme](#du-fichier-à-la-mémoire-de-travail) |

## Approfondissements — Licence avancée

Une couche linéaire applique une matrice de poids $W$. Avec LoRA, on garde $W$ fixe et on apprend deux matrices plus petites. Leur produit ajoute une correction $W' = W + (\alpha/r) BA$. Le rang $r$ borne le nombre de directions que peut emprunter la correction. Le facteur $\alpha/r$ règle son échelle. Quand $B$ est nul, on peut installer l'adaptateur et vérifier la sortie du modèle avant même d'apprendre.

| Palier | Notebook | Expérience à refaire | Calcul |
|---|---|---|---|
| 00a | [LoRA à la main](FT-00a-LoRA-from-scratch-Python.ipynb) · [C#](FT-00a-LoRA-from-scratch-CSharp.ipynb) · [EN](FT-00a-LoRA-from-scratch-Python_en.ipynb) | Vérifier l'égalité initiale, l'absence de gradient sur le poids de base, puis l'écart d'arrondi après fusion. | CPU |
| 00b | [Rang et échelle](FT-00b-LoRA-Hyperparams-from-scratch-Python.ipynb) · [C#](FT-00b-LoRA-Hyperparams-from-scratch-CSharp.ipynb) · [EN](FT-00b-LoRA-Hyperparams-from-scratch-Python_en.ipynb) | Garder les mêmes images et faire varier séparément le rang $r$ et le facteur $\alpha/r$. | CPU |
| 00c | [Confier LoRA à PEFT](FT-00c-LoRA-SOTA-Comparison-Python.ipynb) · [EN](FT-00c-LoRA-SOTA-Comparison-Python_en.ipynb) | Retrouver les 3 752 paramètres de l'adaptateur de 00a et contrôler la sortie après sauvegarde puis rechargement. | CPU |
| 00d | [Quelles couches peut-on quantifier ?](FT-00d-LoRA-QLoRA-SOTA-Comparison-Python.ipynb) | Compter les poids des couches linéaires avant de comparer LoRA et QLoRA sur plusieurs architectures. | Comptage sur CPU, essais quantifiés avec CUDA |

Avec les mêmes indices d'images, les deux versions de **00b** ne donnent pas exactement la même courbe d'apprentissage. Comparez d'abord les dimensions, le nombre de paramètres et les opérations sur des entrées fixes. Pour comparer des performances d'entraînement, prévoyez ensuite plusieurs initialisations.

### Le rang et le texte inédit

Sur GPT-2, **01** entraîne 294 912 paramètres sur 124 439 808 au rang 8. L'adaptateur occupe 1,18 Mo et s'utilise avec les poids de base. Avec sept segments de texte littéraire, l'expérience suffit pour inspecter les générations et le fichier obtenu. Pour juger de la fidélité au style, il faudrait encore décider quels traits chercher dans des textes inédits.

Le carnet **02** fournit une première façon de juger sur du texte réservé. Plus la perplexité est basse, moins les mots du texte surprennent le modèle. Sur trois initialisations par réglage, elle passe en moyenne de 24,964 au rang 4 à 34,383 au rang 64, alors même que la perte d'entraînement diminue. Lequel des deux réglages choisiriez-vous si vous ne voyiez que cette perte ?

### Le format et la préférence

En **03**, le modèle de base respecte le format demandé dans 0 cas sur 3 et le modèle adapté dans 6 cas sur 6. Les dénominateurs diffèrent. Si vous voulez établir ce qui a changé pour une question donnée, rapprochez d'abord ses deux réponses. Masquez ensuite les balises et relisez le contenu.

En **04**, la supervision porte sur la préférence entre deux réponses au même problème. Le carnet calcule à l'avance les probabilités logarithmiques du modèle de référence pour conserver un seul modèle en mémoire pendant l'apprentissage. Après trois époques, le modèle place la réponse attendue en tête pour 105 des 108 paires vues et pour 10 des 18 paires inédites. L'écart explique pourquoi il faut séparer les problèmes avant de fabriquer leurs variantes.

### Deux décisions à évaluer séparément

En **05**, on peut interpoler deux modifications de poids, en ligne droite ou sur une sphère, ou en écarter une partie avant de les combiner avec DARE. La méthode TIES reste à programmer en exercice. On peut aussi laisser les spécialistes intacts et choisir lequel interroger. Quand chaque exemple est retiré à son tour de l'apprentissage, le routeur choisit le bon domaine dans 13 cas sur 14, contre 12 pour le centre le plus proche. Lisez maintenant les réponses produites. Une erreur de contenu peut subsister même si la question est arrivée au bon endroit.

**Exercice.** Revenez au disque jaune de **06**. Après apprentissage sur 24 images synthétiques, les six images réservées satisfont les trois critères. Ajoutez une étoile comme le propose le carnet. Que devrait faire le modèle devant une forme inconnue si le format de réponse n'autorise que des formes connues ?

### Du fichier à la mémoire de travail

Dans le petit réseau convolutif de **00d**, les couches linéaires visées par la quantification contiennent 19,85 % des paramètres. Dans le grand réseau entièrement connecté, elles les contiennent tous. Avant d'annoncer un gain de mémoire, il faut donc regarder sur quoi porte le changement de précision.

La comparaison de chargement en **02** affiche 7,39 Go en demi-précision et 8,06 Go pour la base quantifiée sur quatre bits (NF4). Ces pics de mémoire vidéo allouée par PyTorch dépendent des objets déjà présents et du placement automatique des poids. Pour mesurer l'effet propre du format, repartez d'un processus neuf pour chaque chargement et relevez aussi la part transférée au processeur.

Avec **07**, ajoutez les activations conservées pour le calcul des gradients. Sur l'essai à 512 jetons, en recalculer une partie divise par 7,30 leur empreinte mesurée et multiplie le temps par 1,03. Le carnet passe ensuite au partage des états de l'optimiseur, des gradients et des poids avec ZeRO. La simulation en anneau vérifie le volume échangé. Pour en déduire une durée, il faudrait encore connaître le débit des liaisons entre cartes.

## Préparer la séance

| Matériel | Parcours et dépendances |
|---|---|
| CPU, Python | 00a à 00c, 01 et 07. Prévoyez `torch`, `torchvision`, `numpy`, puis `peft` pour 00c. Le 01 charge les poids du modèle et peut être lent. |
| CPU, C# | 00a et 00b avec .NET Interactive et `TorchSharp-cpu` 0.107.0. |
| GPU avec CUDA | Pour reprendre les entraînements quantifiés de 00d et 02 à 06, vérifiez `torch.cuda.is_available()` dans le noyau choisi. La mémoire nécessaire dépend notamment du modèle, de la longueur des séquences et de la taille des lots. |

Installez la distribution de PyTorch adaptée au matériel. Dans l'environnement du noyau, ajoutez ensuite les bibliothèques du parcours. La seconde commande sert aux expériences quantifiées.

```bash
python -m pip install torchvision numpy pandas matplotlib transformers peft datasets accelerate pillow
python -m pip install "bitsandbytes>=0.43"
```

Prévoyez un accès aux poids des modèles ou une copie locale. Les premiers carnets Python téléchargent Fashion-MNIST. Pour le C#, placez les [quatre archives compressées](https://github.com/zalandoresearch/fashion-mnist/tree/master/data/fashion) des images et étiquettes d'entraînement et de test dans un dossier et faites pointer `COURSIA_FASHION_MNIST` vers celui-ci. Le **00b** contrôle aussi les [indices enregistrés](FT-00b-fashion-indices.json).

## Pour aller plus loin — Recherche

Le parcours [PostTraining](../PostTraining/README.md) reprend les objectifs d'apprentissage et en dérive les pertes. Pour comprendre ce qui change lorsque le modèle peut agir, partez de la [valeur d'une action](../../ML/ApprentissageParRenforcement/RL-05-MDP-Programmation-Dynamique-Q-Learning-Python.ipynb) et de [PPO pas à pas](../../ML/ApprentissageParRenforcement/RL-06c-PPO-Depuis-Zero-Python.ipynb). Pour interroger les limites des exemples de **03** et **04**, rapprochez [l'apprentissage hors ligne](../../ML/ApprentissageParRenforcement/RL-09-RL-Offline-Behavior-Cloning-Python.ipynb) de la [construction de la récompense](../../ML/ApprentissageParRenforcement/RL-10-Reward-Shaping-Curriculum-Python.ipynb).

### Ressources

- [Documentation de PEFT](https://huggingface.co/docs/peft) et [quantification avec bitsandbytes](https://huggingface.co/docs/bitsandbytes) pour les couches et les formats pris en charge.
- Articles sur [QLoRA](https://arxiv.org/abs/2305.14314) et [DPO](https://arxiv.org/abs/2305.18290) pour retrouver les hypothèses derrière les expériences de **02** et **04**.
- [MergeKit](https://github.com/arcee-ai/mergekit) pour comparer les opérations de fusion de **05** à une implémentation outillée.
