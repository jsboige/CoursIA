# 05-History — Racines pré-Stable-Diffusion

[← Image Applications](../04-Applications/) | [↑ Image](../README.md)

Ce parcours rétrospectif commence par les règles écrites à la main. Les GANs marquent le passage aux générateurs appris sur un corpus. Les deux derniers carnets montrent deux usages de CLIP : guider une diffusion en espace pixel avec DiscoDiffusion ou optimiser directement les traits d’une esquisse avec CLIPasso.

**Sources.** Chaque carnet cite l'identifiant durable de ses publications (auteurs, année, lien arXiv) et, quand la copie est archivée, le chemin du gisement partagé qui la rouvre sans la retélécharger. Ce chemin est un localisateur : la citation reste la référence si le gisement bouge. Convention complète : [docs/reference/bibliography-hygiene.md](../../../../docs/reference/bibliography-hygiene.md).

## Comment lire ce README

Le parcours principal suit les numéros nus. Pour approfondir un palier, ouvrez les notebooks lettrés associés ; les prérequis et les sources restent indiqués avec chaque description.

## Parcours principal

| # | Notebook | Contenu | Publication | Pour approfondir |
|---|----------|---------|-------------|------------------|
| 0 | [05-0-Generateurs-Symboliques](05-0-Generateurs-Symboliques.ipynb) | Les moteurs symboliques d'avant l'apprentissage : tortue Logo (rosace), L-systèmes (Koch quadratique), automates cellulaires (règle 110, Game of Life), groupes de symétrie du plan (motif infini engendré par deux générateurs, invariants déduits en arithmétique rationnelle) — la description courte engendre l'image riche, mesuré comme un ratio de compression (x1030 / x2365) | Abelson & diSessa (Turtle, années 60-80) ; Lindenmayer 1968 ; Conway 1970 ; Wolfram 1982 | [0b](05-0b-Demoscene-Intros-Procedurales-Python.ipynb) · [0c](05-0c-Low-Complexity-Art-Python.ipynb) · [0d](05-0d-Groupes-De-Frise-Python.ipynb) · [0e](05-0e-MDL-Mesure-Unique-Python.ipynb) · [0f](05-0f-Groupes-De-Pavage-Python.ipynb) |
| 1 | [05-1-GANs-Portraits-Moment-NFT](05-1-GANs-Portraits-Moment-NFT.ipynb) | Les GANs, de Goodfellow à *Edmond de Belamy* (Christie’s, 2018) : un DCGAN entraîné sur les portraits Olivetti et une marche dans l’espace latent. Trois mesures distinguent la copie (photos vues ou jamais vues de la même personne), l’empreinte spectrale (test de Durall et al.) et la taille du générateur face au corpus compressé. La vente de 2018 est distinguée du boom NFT de 2021, qui a surtout couronné l’art génératif par code | Goodfellow et al. 2014 ([arXiv:1406.2661](https://arxiv.org/abs/1406.2661)) ; Radford et al. 2015 ([arXiv:1511.06434](https://arxiv.org/abs/1511.06434)) ; Durall et al. 2020 ([arXiv:2003.01826](https://arxiv.org/abs/2003.01826)) | — |
| 2 | [05-2-DiscoDiffusion-CLIP-Guided-Diffusion](05-2-DiscoDiffusion-CLIP-Guided-Diffusion.ipynb) | La CLIP-guided diffusion pré-Stable-Diffusion : UNet KL-openai 512 pixel-space + CLIP ViT-L/14 comme fonction de perte (cutouts, distance sphérique), conditionnement de Song et al., grille `clip_gs` × `sat_scale`, même prompt contre Z-Image (ce que l'espace latent a changé) | Crowson 2021 ; Dhariwal & Nichol 2021 ([arXiv:2105.05233](https://arxiv.org/abs/2105.05233)) ; Radford et al. 2021 ([arXiv:2103.00020](https://arxiv.org/abs/2103.00020)) | — |
| 3 | [05-3-CLIPasso-Semantic-Sketching](05-3-CLIPasso-Semantic-Sketching.ipynb) | Le sketching sémantique : abstraction contrôlée par le nombre de traits (grilles 32/16/8/4 — chameau du papier + robot masqué U²-Net), coût du fond non extrait (A/B masqué/brut), contraste sémantique vs signal (Canny) | Vinker et al., SIGGRAPH 2022 ([arXiv:2202.05822](https://arxiv.org/abs/2202.05822)) | — |

## Approfondissements

### Autour de 0

| # | Notebook | Ce qu'il ajoute | Publication |
|---|----------|-----------------|-------------|
| 0b | [05-0b-Demoscene-Intros-Procedurales-Python](05-0b-Demoscene-Intros-Procedurales-Python.ipynb) · [C#](05-0b-Demoscene-Intros-Procedurales-CSharp.ipynb) | La démoscène comme argument de compression : cinq effets canoniques rejoués en NumPy au format VGA 13h (plasma, tunnel, feu, rotozoom, raymarching SDF), puis mesure les noyaux (via `inspect.getsource`) face aux frames LZMA, sur 8 à 128 frames. Le code est 200 à 5 000 fois plus court — analogie de compression, pas une borne universelle | Future Crew, *Second Reality* (1993) ; Farbrausch, *fr-08* (2000) ; Rgba & TBC, *Elevated* (2009) |
| 0c | [05-0c-Low-Complexity-Art-Python](05-0c-Low-Complexity-Art-Python.ipynb) · [C#](05-0c-Low-Complexity-Art-CSharp.ipynb) | La beauté comme description courte : reconstruction des cercles fractals de Schmidhuber (règles appliquées à la lettre, comptes 12/31 du papier reproduits, facteur « ×4 » entre niveaux mesuré comme une limite), coût en bits d'une rosace, d'un visage et d'un témoin aléatoire, symétrie (65 → 19 bits), puis deux observateurs (cercles contre pixels LZMA) qui inversent le classement de deux rosaces de même forme | Schmidhuber, *Leonardo* 30:2, 1997 |
| 0e | [05-0e-MDL-Mesure-Unique-Python](05-0e-MDL-Mesure-Unique-Python.ipynb) | Les trois mesures du rayon ne se parlent pas : 05-0 divise des octets PNG par des caractères, 05-0b compare du compressé à du compressé, 05-0c oppose un modèle de coût maison à un LZMA de rendu. Le carnet leur applique **une seule règle** — le code en deux parties `L(H) + L(D\|H)` de Rissanen, sur le codec réel de la série Compression importé par son pont — et rend un verdict par chiffre : ×2365 et ×5462 sont justes et reproductibles à l'identique, ×1030 se reproduit mais n'est pas récupérable (le rendu de Koch n'a jamais été mesuré sous le codec de sa description, et sous ce codec la description pèse 26 bits, pas 12). Il établit aussi que le ratio n'est pas une propriété de l'artefact (le même plasma passe de ×810 à ×10 435 de 8 à 128 frames) et que ce n'est pas le rendu qui sépare la rosace du hasard — 4 % d'écart — mais la description | Rissanen 1978 (MDL) ; Wallace & Boulton 1968 (MML) ; série [Compression](../../../InformationCalcul/Compression/README.md) pour l'organe |
| 0d | [05-0d-Groupes-De-Frise-Python](05-0d-Groupes-De-Frise-Python.ipynb) | Le cas 1D de la quatrième famille de 05-0 : les **7 groupes de frise**, dessinés en art génératif (un motif de base tiré au hasard, son orbite sous chaque groupe, une figure à sept bandeaux), puis la **signature** qui les distingue (copies par période, glissement, miroir vertical, miroir horizontal) et le **comptage des coloriages distincts** d'une cellule puis d'une bande par le lemme de Burnside, contrôlé contre l'énumération exhaustive des coloriages ; quatre exercices pour reconnaître un groupe, l'enrichir d'une symétrie, compter les copies et compter les coloriages. Les généralisations sont déjà dans le rayon : les 17 groupes de pavage en section 6 de 05-0 et, en détail, dans le carnet [05-0f](05-0f-Groupes-De-Pavage-Python.ipynb) (moteur exact [`scripts/symmetry/`](../../../../scripts/symmetry/README.md)), les rosaces `C_n` et `D_n` dans [`symmetry_art.py`](symmetry_art.py) | Idée de [aberke/coloring-book](https://github.com/aberke/coloring-book) (« A Coloring Book about Group Theory »), citée comme inspiration et ré-implémentée indépendamment : aucun code ni asset repris (#25324, voie a) |
| 0f | [05-0f-Groupes-De-Pavage-Python](05-0f-Groupes-De-Pavage-Python.ipynb) | Le cas 2D de la quatrième famille de 05-0 : les **17 groupes de pavage**, dont l'**ensemble fermé** — le quotient par le réseau de translation — est reconstruit par composition des seuls générateurs, puis la **signature** lue sur cet ensemble (ordre du groupe ponctuel, droites de miroir, axes de glisse, centres par ordre et leur position relative), avec trois exercices (ordre maximal, chiralité, champs divergents). Deux mesures portent le carnet : `p3m1` et `p31m` ont les mêmes comptes et des signatures différentes — la différence tient à la position des centres par rapport aux miroirs — et `cm` porte un miroir et une glisse dans la même direction, les deux pièges que le moteur documente. Moteur importé, jamais recopié : [`scripts/symmetry/`](../../../../scripts/symmetry/README.md) | Idée de [aberke/coloring-book](https://github.com/aberke/coloring-book) (« A Coloring Book about Group Theory »), citée comme inspiration et ré-implémentée indépendamment : aucun code ni asset repris (#25324) |

![Paysage gothique DiscoDiffusion — UNet KL-openai 512 pixel-space guidé par CLIP ViT-L/14](assets/disco/hero_gothic.png)

*Le look DD rejoué du notebook 05-2 : UNet de diffusion en espace pixel (checkpoint d'époque `diffusion.pt`, sha256 vérifié contre le manifeste DD v5.7) guidé par la distance sphérique CLIP sur cutouts — 100 pas DDIM, ~90 s sur RTX 3090, là où un rendu Colab 2021 demandait 1-3 h.*

![Même prompt, pré-SD contre post-SD : DiscoDiffusion pixel 512 face à Z-Image en espace latent](assets/disco/dd_vs_modern.png)

*Même prompt, même graine : la CLIP-guided diffusion d'époque (gauche) vise la reconnaissabilité globale — compositions monumentales, textures d'estampe — quand Z-Image (droite), entraînée avec alignement texte-image natif, suit le prompt mot à mot.*

![Grille d'abstraction CLIPasso — la cible chameau et ses esquisses à 32, 16, 8 puis 4 traits](assets/clipasso/grid_abstraction.png)

*Grille d'abstraction du notebook 05-3 : à mesure que le budget de traits baisse, l'esquisse abandonne le signal (contours) et ne conserve que la sémantique (l'« idée » du chameau) — sortie des runs officiels CLIPasso sur GPU.*

![Grille d'abstraction CLIPasso sur le robot (fond masqué par U²-Net)](assets/clipasso/grid_robot_abstraction.png)

*Même grille sur une seconde cible — le robot généré de la série, fond retiré par U²-Net avant optimisation (`mask_object=1`) : chaque trait travaille pour le sujet.*

![A/B CLIPasso à 16 traits : fond masqué contre fond brut](assets/clipasso/ab_fond_masque_brut.png)

*A/B du coût du fond : à budget égal (16 traits, mêmes graines), l'esquisse masquée gagne +0.062 de similarité CLIP (0.652 contre 0.590) — sans extraction du fond l'esquisse fonctionne, mais une fraction du budget part dans le décor.*

## Prérequis

- 05-0, 05-0b, 05-0c et 05-0d en Python : NumPy et Matplotlib, sur CPU.
- 05-0b et 05-0c en C# : .NET Interactive (.NET 9+), Roslyn 4.14.0, XZ Utils (commande `xz`) et ImageMagick 7 (commande `magick`). 05-0c demande aussi librsvg (commande `rsvg-convert`). Les deux carnets s’exécutent depuis leur dossier sur CPU. Les ratios du tableau ci-dessus décrivent les sorties Python. Les carnets C# recalculent leurs propres rapports avec les mêmes budgets.
- 05-0e : numpy et matplotlib, sur CPU, plus le pont de la série [Compression](../../../InformationCalcul/Compression/README.md) (`symbol_codec_bridge.py`, importé par chemin — aucune dépendance installée) ;
- 05-0f : Python 3 et le dépôt lui-même — le carnet importe le paquet `scripts/symmetry/` (bibliothèque standard seule) par chemin, sans recopier une ligne de l'organe et sans dépendance installée ;
- 05-1 : la base de portraits Olivetti se télécharge au premier appel de `sklearn.datasets.fetch_olivetti_faces` ; le notebook tourne aussi sur CPU, plus lentement ;
- Environnement Python du cours (torch CUDA) pour 05-2 et 05-3 ;
- Outils locaux hors repo (voir la cellule d'installation du notebook) : clone du [code officiel CLIPasso](https://github.com/yael-vinker/CLIPasso) (MIT) + compilation MSVC de [diffvg](https://github.com/BachiLi/diffvg) — les adaptations d'exécution sont documentées dans le notebook.
