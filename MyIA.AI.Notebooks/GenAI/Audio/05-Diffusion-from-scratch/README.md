# Diffusion audio · Où le son change-t-il ?

[← Applications audio](../04-Applications/README.md) · [↑ Audio](../README.md) · [Modèles préentraînés →](../06-Diffusion-SOTA/README.md)

Sur le graphique, les sons se rangent en quatre groupes si distincts qu’on pourrait tracer les frontières à la règle. Pourtant, quand le modèle invente de nouveaux sons, il place trop d’énergie dans les hautes fréquences. À quel moment la couleur du son a-t-elle changé ?

Pour le découvrir, vous allez suivre un son à l’aller, de la vibration à sa représentation compacte, puis au retour, de cette représentation aux échantillons que l’on peut écouter. Le premier carnet permet de fabriquer des sons dont on connaît les paramètres. Le second s’attarde sur le retour à la forme d’onde, cette fois avec de la parole enregistrée.

Pour lire les figures, partez de la [forme d’onde et du spectrogramme](../01-Foundation/Audio-01-3-Basic-Audio-Operations-Python.ipynb). Pour modifier les modèles, il est utile de savoir suivre la forme d’un tenseur, une convolution et une boucle d’apprentissage en PyTorch.

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture).

- **Découverte** — Lisez la carte des sons, puis écoutez les reconstructions de la même phrase en 02.
- **Licence** — Suivez les deux expériences et repérez chaque fois la référence qui permet de chiffrer une erreur.
- **Recherche** — Examinez ce qui change entre les entraînements de 01 avant de concevoir une comparaison à conditions égales.

## Parcours principal — Licence

| # | Notebook | Ce qu'on y apprend | Public | Pour approfondir |
|---|---|---|---|---|
| 01 | [Diffusion dans un espace latent](Audio-05-1-AudioDiffusion-Latent-From-Scratch-Python.ipynb) | Comprimer des sons connus, apprendre à retirer le bruit et localiser un biais de génération. | Licence avancée | [Carte](#carte-des-sons) · [Contrôles](#contrôles-de-génération) |
| 02 | [Construire un vocodeur](Audio-05-2-Vocoder-From-Scratch-Python.ipynb) | Reconstruire la parole à partir de son spectrogramme et comparer les résultats à une méthode sans apprentissage. | Licence avancée | [Parole](#retour-à-la-parole) · [Évaluation](#écouter-et-mesurer) |

## Approfondissements — Licence avancée

### Carte des sons

Le premier carnet croise deux fréquences fondamentales, 120 et 320 Hz, avec deux vitesses de modulation. Chaque son dure un peu plus d’une demi-seconde. On en tire un spectrogramme de 40 bandes mel sur 65 instants. L’encodeur le résume dans un petit ensemble de nombres, le **code latent**. Le décodeur tente de reconstituer le spectrogramme à partir de ce seul code.

Sur les sons du carnet, l’erreur quadratique moyenne de reconstruction vaut 0,0312. Si l’on rendait à tout le monde le spectrogramme moyen du corpus, elle vaudrait 0,4821. Qu’a conservé le code pour faire tellement mieux ?

![Quatre groupes de signaux dans le plan des deux premières composantes principales. La fréquence fondamentale sépare la gauche de la droite et la modulation sépare le haut du bas.](assets/readme/latent.png)

Chaque point représente un son du corpus. L’analyse en composantes principales projette les codes sur les directions où ils varient le plus. En suivant la première, on retrouve la hauteur de départ. Sur la seconde, on distingue les deux modulations. Ce dessin explique ce que l’encodeur sépare. Il reste à voir si le générateur peut peupler les mêmes régions.

### Contrôles de génération

Le carnet ajoute du bruit aux codes, puis entraîne un réseau en U à prédire ce bruit à différentes étapes. Au dernier des 300 pas, la part de variance attribuable au signal initial vaut encore 4,8 %. Commencer le trajet inverse par du bruit pur introduit donc déjà un écart avec les conditions d’apprentissage.

Pour suivre la couleur du son, on mesure son **centroïde spectral**, la fréquence autour de laquelle se répartit le spectre pondéré. Dans la première classe, il passe en moyenne de 491,7 Hz pour les sons du corpus à 696,1 Hz pour les sons générés. Sur les quatre classes, l’écart relatif moyen atteint 28,8 %.

Où chercher la cause ? Reprenez des sons connus et faites-leur franchir les seules étapes de conversion et de reconstruction. Les écarts finaux par classe vont alors de 2,8 à 3,5 %. Le détour par la génération mérite donc une enquête. Gardez aussi le contrôle sur une sinusoïde pure. Dans le grave, l’erreur atteint 15,7 %, ce qui empêche d’étendre le premier constat à tous les signaux.

La suite remplace l’encodeur déterministe par un encodeur variationnel. Le coefficient $\beta$ règle le poids donné à la proximité entre la distribution des codes et une loi de référence. Deux lignes du tableau final demandent une lecture attentive.

- À $\beta=0$, le carnet réutilise le débruiteur initial avec le décodeur et les statistiques de la nouvelle expérience. L’écart atteint 51,1 %. On comprend ainsi pourquoi cette ligne ne reproduit pas les 28,8 % du premier circuit.
- À $\beta=0{,}1$, le débruiteur est entraîné sur les codes correspondants. L’écart tombe à 6,0 %. L’appariement des modèles a changé en même temps que la régularisation.

Un dernier calcul compare la dispersion de 64 codes générés pour la classe 0 à celle des codes standardisés du corpus entier. Le rapport des écarts-types vaut 69,5 %. Comme le corpus mêle quatre classes, il reste à refaire la comparaison avec les seuls sons de la classe 0 pour juger de la diversité au sein de cette classe.

### Retour à la parole

Le vocodeur de 02 part de son propre corpus. Pour suivre l’expérience, regardez la pause qui précède la forte reprise de la voix autour d’une seconde. Que faudra-t-il reproduire pour que cette reprise garde son attaque et son timbre ?

![Trois secondes de parole du premier extrait de LJ Speech, avec une pause peu après la demi-seconde.](assets/readme/parole.png)

Un spectrogramme mel résume la répartition de l’énergie et laisse plusieurs formes d’onde possibles. Le générateur inspiré de HiFi-GAN apprend à en proposer une. Des discriminateurs examinent les répétitions à différentes périodes, d’autres écoutent le signal à plusieurs échelles. Trois objectifs guident ensemble le générateur. Il doit rendre la reconstruction plausible pour les discriminateurs, retrouver leurs représentations intermédiaires et rester proche du spectrogramme cible.

### Écouter et mesurer

Le carnet réserve six extraits témoins et entraîne le générateur sur les 94 autres clips. La distorsion mel-cepstrale (MCD) mesure l’écart entre les représentations spectrales de la référence et de la reconstruction. Une valeur plus basse indique ici un meilleur accord.

![La perte de reconstruction baisse à gauche. À droite, la distorsion mesurée sur les extraits témoins passe sous la référence en pointillé.](assets/readme/distorsion.png)

Avant la première mise à jour, la distorsion vaut 71,58 dB. Le premier point rouge du suivi intervient après une mise à jour. Dès le relevé à 300 pas, la courbe est passée sous la référence de Griffin–Lim, à 32,31 dB. À 1 500 pas, elle atteint 16,27 dB. Revenez maintenant aux extraits sonores. Comparez les attaques des consonnes et le souffle dans les pauses. La mesure porte sur des segments d’une seule voix. Pour juger du naturel de la parole, il reste à organiser une [évaluation par des auditeurs](../04-Applications/04-Voix/README.md).

## Installation — tous niveaux

Suivez le [guide d’environnement](../../00-GenAI-Environment/README.md) et vérifiez les [dépendances audio](../../requirements-audio.txt). Les expériences s’appuient sur PyTorch, torchaudio, NumPy et Matplotlib. Choisissez des versions compatibles de PyTorch et torchaudio dans le même noyau.

Le premier carnet fabrique ses signaux. Le second télécharge des extraits de [LJ Speech](https://keithito.com/LJ-Speech-Dataset/). Les mesures d’entraînement enregistrées proviennent d’un GPU. Sur processeur, prévoyez davantage de temps ou commencez par les figures et les écoutes intégrées.

## Pour aller plus loin — Recherche

Pour isoler l’effet de $\beta$, entraînez un débruiteur neuf pour chaque encodeur, avec le même budget et plusieurs graines. Conservez les mêmes sons témoins et le même procédé de conversion en forme d’onde. Relevez pour chaque classe le biais du centroïde, la dispersion des codes et la distance au son d’entraînement le plus proche. Un modèle qui répéterait toujours un bon représentant de chaque classe pourrait-il réussir ces trois épreuves ?

## Ressources — tous niveaux

- [Provenance des figures](assets/readme/MANIFEST.md) et [parcours audio](../README.md).
- [Denoising Diffusion Probabilistic Models](https://arxiv.org/abs/2006.11239) pour le processus de bruitage et son inversion.
- [HiFi-GAN](https://arxiv.org/abs/2010.05646) pour le rôle des périodes dans la discrimination du signal.
- [Diffusion avec des modèles préentraînés](../06-Diffusion-SOTA/README.md) pour retrouver ces choix dans des systèmes de plus grande taille.
