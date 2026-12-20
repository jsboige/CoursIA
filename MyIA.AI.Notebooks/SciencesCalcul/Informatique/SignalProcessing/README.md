# Traitement du signal — ce que l’on garde d’un son ou d’une image

[↑ Information et calcul](../README.md) · [Tous les parcours](../../../README.md) · [Théorie de l’information](../InformationTheory/README.md)

Jouez une note grave puis une note aiguë. Inversez leur ordre. À l’oreille, le mouvement de la mélodie a changé. Sur le graphique des fréquences, les deux pics restent à 50 et 200 Hz, et leurs hauteurs semblent identiques. **Où est passée la différence que vous entendez si bien ?**

Pour la retrouver, on va construire le signal échantillon par échantillon. On pourra alors le déformer à volonté, lui ajouter un parasite, arrondir ses valeurs, le transmettre et mesurer à chaque étape ce qui reste de l’original. La réponse à la question des deux notes tient au choix du graphique. Elle conduit à une autre manière de regarder un signal, assez souple pour faire apparaître aussi le contour d’un carré.

Ce parcours s’adresse à qui sait lire une boucle, tracer une courbe et interpréter la fréquence d’une sinusoïde. Un peu de trigonométrie suffit pour entrer. Les carnets introduisent le spectre, le décibel et les filtres à mesure que l’expérience les réclame.

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture). Suivez le trajet d’une mesure ou partez d’une question précise.

- **Découvrir** · Parcourez les [étapes principales](#parcours-principal--licence) en choisissant un langage par ligne.
- **Approfondir** · Pour retrouver les deux notes, passez du spectre de 01 au [spectrogramme de 05](#autour-de-05--retrouver-la-mélodie). Pour les images, passez du filtre de 02 aux [bords de 06](#autour-de-06--voir-les-bords).
- **Explorer** · Prolongez la mesure du bruit par une [expérience de codage](#pour-aller-plus-loin--recherche).

## Parcours principal — Licence

| # | Notebook | Ce qu'on y apprend | Public | Pour approfondir |
|---|---|---|---|---|
| 01 | Spectre · [Python](SignalProcessing-01-Le-Signal-Dans-Le-Domaine-Frequentiel-Python.ipynb) · [C#](SignalProcessing-01-Le-Signal-Dans-Le-Domaine-Frequentiel-CSharp.ipynb) · [Rust](SignalProcessing-01-Le-Signal-Dans-Le-Domaine-Frequentiel-Rust.ipynb) | Retrouver la fréquence d’un son et reconnaître une fréquence apparente créée par l’échantillonnage. | Licence | [Repliement](#autour-de-01--reconnaître-un-faux-pic) |
| 02 | Convolution et filtrage · [Python](SignalProcessing-02-Convolution-Et-Filtrage-Python.ipynb) · [C#](SignalProcessing-02-Convolution-Et-Filtrage-CSharp.ipynb) | Atténuer un parasite et mesurer ce que le filtre enlève au signal utile. | Après 01 | [Écart à la référence](#autour-de-02--écouter-ce-que-le-filtre-retire) |
| 03 | Quantification · [Python](SignalProcessing-03-Quantification-Python.ipynb) · [C#](SignalProcessing-03-Quantification-CSharp.ipynb) | Relier la précision d’une amplitude, le bruit d’arrondi et le coût en bits. | Après 01 | [Bruit de quantification](#autour-de-03--payer-la-précision-en-bits) |
| 04 | Canal bruité · [Python](SignalProcessing-04-Le-Signal-Dans-Le-Canal-Python.ipynb) · [C#](SignalProcessing-04-Le-Signal-Dans-Le-Canal-CSharp.ipynb) | Calculer une capacité à partir d’une bande passante et d’un rapport signal sur bruit. | Après 01 et 02 | [Débit et erreurs](#autour-de-04--faire-passer-des-symboles) |
| 05 | Temps et fréquence · [Python](SignalProcessing-05-Temps-Frequence-Spectrogramme-Ondelettes-Python.ipynb) · [C#](SignalProcessing-05-Temps-Frequence-Spectrogramme-Ondelettes-CSharp.ipynb) | Localiser une note puis choisir une durée d’analyse qui sépare deux sons voisins. | Après 01 | [Fenêtres et ondelettes](#autour-de-05--retrouver-la-mélodie) |
| 06 | Image · [Python](SignalProcessing-06-Le-Signal-Multidimensionnel-Image-Python.ipynb) · [C#](SignalProcessing-06-Le-Signal-Multidimensionnel-Image-CSharp.ipynb) | Passer du temps aux coordonnées d’un pixel pour lisser une image et en isoler les bords. | Après 01 et 02 | [Gradient et spectre](#autour-de-06--voir-les-bords) |

## Approfondissements — Licence avancée

### Autour de 01 — Reconnaître un faux pic

Un son de 400 Hz, mesuré mille fois par seconde, donne un pic à 400 Hz. Réduisez la cadence à 700 mesures par seconde. La transformée de Fourier rapide (FFT) trouve maintenant **300 Hz**. À cette cadence, les oscillations de 400 Hz se replient sous la limite de Nyquist de 350 Hz. Les seuls échantillons ne permettent plus de lever l’ambiguïté. La fenêtre de Hann aide à contenir l’étalement d’un pic entre fréquences voisines, mais elle ne restitue pas les mesures perdues.

Une seconde surprise attend qui veut filtrer en multipliant deux spectres. La transformée inverse ramène la fin du résultat au début, comme si le signal se répétait. Sur les 900 paires de suites binaires de longueurs 1 à 4 testées, cette convolution circulaire diffère 388 fois du résultat linéaire sans remplissage. Compléter les suites de longueurs $N$ et $M$ par des zéros jusqu’à $N+M-1$ supprime tous ces écarts. Pourquoi une longueur plus courte suffit-elle dans 588 cas ? Cherchez le dernier échantillon non nul de chaque suite.

### Autour de 02 — Écouter ce que le filtre retire

Un filtre à moyenne glissante remplace chaque valeur par la moyenne de ses voisines. Un filtre récursif peut faire intervenir sa sortie précédente. Pour comparer leur action, le carnet fait varier la fréquence d’entrée. Attention au seuil choisi pour lire une coupure. Une amplitude divisée par deux et une puissance divisée par deux désignent des points différents de la courbe.

Sur un électrocardiogramme synthétique, une raie parasite à 50 Hz atteint une amplitude de 0,800. Une moyenne sur dix points la ramène à 0,0015. Un filtre qui vise précisément cette fréquence la réduit à l’erreur d’arrondi. Faut-il se soucier de la différence ? Regardez plutôt la réponse de la moyenne à **40 Hz**. Elle n’y conserve qu’environ 24 % de l’amplitude alors que cette fréquence appartient à la bande que l’on voulait préserver.

![ECG synthétique filtré et écarts à la référence, avec des pointes plus fortes aux extrémités pour la moyenne glissante.](assets/readme/filtrage.png)

Le tracé inférieur soustrait chaque résultat du signal de référence. Une déformation locale devient visible là où la superposition des courbes du haut laissait croire à un accord presque parfait.

### Autour de 03 — Payer la précision en bits

Une fois les instants fixés, il faut encore choisir les amplitudes représentables. Si l’erreur d’arrondi est uniforme sur un intervalle de largeur $Δ$, sa variance vaut $Δ^2/12$. Ajouter un bit divise approximativement le pas par deux et la puissance de cette erreur par quatre. De là viennent les quelque 6 décibels gagnés par bit.

À huit bits, le rapport entre variance mesurée et variance prévue vaut **1,01** pour l’entrée uniforme et **1,82** pour la sinusoïde du carnet. Quand les mêmes points de l’onde rencontrent périodiquement les mêmes niveaux, l’erreur prend elle aussi un rythme. Pour le vérifier, changez la fréquence de l’onde sans toucher au quantificateur et examinez le spectre de la différence.

### Autour de 04 — Faire passer des symboles

La bande $B$ du filtre et le rapport des puissances du signal et du bruit $S/N$ se rencontrent dans la formule de Shannon et Hartley, $C=B\log_2(1+S/N)$. Pour 3 000 Hz et un rapport mesuré de 10,134, exprimé en valeur linéaire, le calcul donne environ **10,4 kbit/s**. Doubler la bande double la capacité si le rapport reste fixe. Avec une puissance émise et une densité de bruit blanc fixées, élargir le filtre laisse aussi entrer plus de bruit. La capacité tend alors vers 43 281 bit/s avec les paramètres retenus.

Le carnet passe ensuite à une transmission sans codage. Il envoie un million de symboles répartis sur huit niveaux. Le taux d’erreur mesuré vaut 0,00371 en Python et 0,00384 en C#, autour de la prévision de 0,00374. La capacité borne le débit auquel un codage approprié permettrait de rendre l’erreur arbitrairement faible. Cette expérience mesure le comportement d’un récepteur particulier.

### Autour de 05 — Retrouver la mélodie

Dans l’expérience d’ouverture, les **modules** des deux spectres globaux coïncident à environ $4{,}1×10^{-12}$ près. Le graphique a laissé de côté la phase, que la transformée complexe conserve. Pour lire directement l’ordre des notes, faites glisser une fenêtre le long du son et rangez côte à côte les spectres successifs. Chaque colonne du spectrogramme donne alors une tranche de temps.

![Le spectrogramme situe la note de 50 Hz vers 0,3 seconde, puis celle de 200 Hz vers 1,3 seconde.](assets/readme/spectrogramme.png)

Le segment grave apparaît vers 0,3 seconde, l’aigu vers 1,3 seconde. Allonger la fenêtre de Hann de 64 à 512 millisecondes fait passer l’espacement des fréquences calculées de 15,62 à 1,95 Hz. Pour savoir si deux notes se séparent vraiment, regardez le creux entre leurs pics. En contrepartie, la largeur apparente d’un clic passe de 32 à 256 millisecondes. L’ondelette de Haar permet un autre compromis en faisant varier la durée d’analyse avec l’échelle. Sa largeur de bande reste approximativement proportionnelle à sa fréquence centrale sur les échelles testées.

### Autour de 06 — Voir les bords

Sur une image, la moyenne s’étend aux pixels voisins dans deux directions. Le filtre carré de côté neuf étale la transition de l’image d’essai sur huit pixels. Si le noyau se factorise, une passe sur les lignes et une autre sur les colonnes suffisent. On passe de **81 à 18 multiplications par pixel** pour le noyau séparable étudié. Pour en déduire un gain de temps, il faudrait encore chronométrer les deux calculs.

Remplacez maintenant la moyenne par une différence. Sur un bord vertical, c’est en avançant horizontalement que l’intensité change. Voilà pourquoi la composante horizontale du gradient fait ressortir les lignes verticales.

![Un petit carré et une marche verticale, puis leurs bords verticaux et horizontaux isolés par les deux composantes du gradient.](assets/readme/bords.png)

La boucle directe applique les coefficients dans leur ordre d’origine, ce qui calcule une corrélation. Pour le noyau symétrique comparé à la FFT, retourner les coefficients ne change rien. Essayez un noyau de dérivation asymétrique et examinez le **signe** de la réponse avant d’en prendre la valeur absolue. Pour revenir au spectre du début, observez enfin les bandes périodiques de l’image. Sur 128 pixels, une période de 16 pixels écarte le pic de huit cases du centre.

[Provenance des figures et cellules des carnets](assets/readme/MANIFEST.md)

## Installation — tous niveaux

Les signaux sont construits dans les carnets et les calculs tournent sur processeur. Depuis la racine du dépôt, dans un environnement Python 3.10 ou plus récent, lancez par exemple les commandes suivantes.

```bash
python -m pip install jupyterlab ipykernel numpy matplotlib
jupyter lab MyIA.AI.Notebooks/SciencesCalcul/Informatique/SignalProcessing/SignalProcessing-01-Le-Signal-Dans-Le-Domaine-Frequentiel-Python.ipynb
```

Pour les variantes C# de 01 à 06, choisissez le noyau `.net-csharp` de .NET Interactive avec .NET 9 ou ultérieur. Elles utilisent la bibliothèque standard. Le premier carnet propose aussi le noyau `rust`. On peut ainsi lire l’algorithme de transformation en C# ou en Rust et confronter ses sorties à celles de `numpy.fft`. Les [commandes de référence](../../../../docs/reference/common-commands.md) détaillent la mise en place de Jupyter.

## Pour aller plus loin — Recherche

Le récepteur de 04 commet des erreurs. Que gagne-t-on à consacrer une partie de la transmission à les corriger ? [InformationTheory](../InformationTheory/README.md) permet de poser la question pour un canal binaire symétrique et d’expérimenter le code de Hamming. Pour comparer les débits, comptez seulement les bits utiles et précisez comment les décisions du récepteur se traduisent en erreurs binaires.

À l’autre extrémité de la chaîne, [Compression](../Compression/README.md) demande combien de bits il faut vraiment transmettre quand les échantillons quantifiés se ressemblent. La [cryptographie](../Cryptography/README.md) introduit une autre exigence, la confidentialité du message. Du côté du filtrage, une expérience à prolonger serait de faire dériver la fréquence du parasite de 02 et de comparer un filtre fixe à un filtre adaptatif.

## Ressources — tous niveaux

- **Échantillonnage et filtres** · *Discrete-Time Signal Processing*, 3ᵉ édition (2010), accompagne les expériences de 01 à 03.
- **Du spectre à la fenêtre** · *Fourier and Wavelet Signal Processing* (2013) et *Think DSP — Digital Signal Processing in Python* (2014) éclairent les choix de 01 et 05.
- **Du symbole au débit** · *Transmission of Information* (1928) et *A Mathematical Theory of Communication* (1948) permettent de reprendre le comptage des niveaux de 04.
- **Images** · *The Scientist and Engineer’s Guide to Digital Signal Processing*, 2ᵉ édition (1997), prolonge les constructions de 06.
