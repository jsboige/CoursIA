# Traitement du signal — ce que l’on garde d’un son ou d’une image

[↑ Information et calcul](../README.md) · [Tous les parcours](../../../README.md) · [Théorie de l’information](../InformationTheory/README.md)

Jouez une note grave puis une note aiguë. Inversez leur ordre. À l’oreille, le mouvement de la mélodie a changé. Sur le graphique des fréquences, les deux pics restent à 50 et 200 Hz, et leurs hauteurs semblent identiques. **Où est passée la différence que vous entendez si bien ?**

Pour la retrouver, on va construire le signal échantillon par échantillon. On pourra alors le déformer à volonté, lui ajouter un parasite, arrondir ses valeurs, le transmettre et mesurer à chaque étape ce qui reste de l’original. La réponse à la question des deux notes tient au choix du graphique. Elle conduit à une autre manière de regarder un signal, assez souple pour faire apparaître aussi le contour d’un carré.

Ce parcours s’adresse à qui sait lire une boucle, tracer une courbe et interpréter la fréquence d’une sinusoïde. Un peu de trigonométrie suffit pour entrer. Les carnets introduisent le spectre, le décibel et les filtres à mesure que l’expérience les réclame.

## Objectifs

À la fin de ce parcours, vous saurez :

- lire un signal dans le domaine fréquentiel : reconnaître une fréquence, un alias et une fuite spectrale, et choisir la fenêtre qui convient ;
- filtrer en fréquence et en temps : appliquer le théorème de la convolution, comparer FIR et IIR, et mesurer ce qu’un filtre enlève au signal utile ;
- quantifier un signal : relier le pas de quantification, le bruit $\Delta^2/12$ et la loi des 6,02 dB par bit ;
- transmettre sur un canal bruité : calculer une capacité de Shannon–Hartley et mesurer le rapport signal/bruit en décibels ;
- localiser une note dans le temps et la fréquence, puis passer au signal bidimensionnel que forme une image.

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture). Suivez le trajet d’une mesure ou partez d’une question précise.

- **Découvrir** · Parcourez les [étapes principales](#parcours-principal--licence) en choisissant un langage par ligne.
- **Approfondir** · Pour retrouver les deux notes, passez du spectre de 01 au [spectrogramme de 05](#autour-de-05--retrouver-la-mélodie). Pour les images, passez du filtre de 02 aux [bords de 06](#autour-de-06--voir-les-bords).
- **Explorer** · Prolongez la mesure du bruit par une [expérience de codage](#pour-aller-plus-loin--recherche).

## Parcours principal — Licence

| # | Notebook | Ce qu'on y apprend | Public | Pour approfondir |
|---|---|---|---|---|
| 01 | Spectre · [Python](SignalProcessing-01-Le-Signal-Dans-Le-Domaine-Frequentiel-Python.ipynb) · [C#](SignalProcessing-01-Le-Signal-Dans-Le-Domaine-Frequentiel-CSharp.ipynb) · [Rust](SignalProcessing-01-Le-Signal-Dans-Le-Domaine-Frequentiel-Rust.ipynb) | Retrouver la fréquence d’un son et reconnaître une fréquence apparente créée par l’échantillonnage. | Licence | [Repliement](#autour-de-01--reconnaître-un-faux-pic) |
| 02 | Convolution et filtrage · [Python](SignalProcessing-02-Convolution-Et-Filtrage-Python.ipynb) · [C#](SignalProcessing-02-Convolution-Et-Filtrage-CSharp.ipynb) · [Rust](SignalProcessing-02-Convolution-Et-Filtrage-Rust.ipynb) | Atténuer un parasite et mesurer ce que le filtre enlève au signal utile. | Après 01 | [Écart à la référence](#autour-de-02--écouter-ce-que-le-filtre-retire) |
| 03 | Quantification · [Python](SignalProcessing-03-Quantification-Python.ipynb) · [C#](SignalProcessing-03-Quantification-CSharp.ipynb) · [Rust](SignalProcessing-03-Quantification-Rust.ipynb) | Relier la précision d’une amplitude, le bruit d’arrondi et le coût en bits. | Après 01 | [Bruit de quantification](#autour-de-03--payer-la-précision-en-bits) |
| 04 | Canal bruité · [Python](SignalProcessing-04-Le-Signal-Dans-Le-Canal-Python.ipynb) · [C#](SignalProcessing-04-Le-Signal-Dans-Le-Canal-CSharp.ipynb) · [Rust](SignalProcessing-04-Le-Signal-Dans-Le-Canal-Rust.ipynb) | Calculer une capacité à partir d’une bande passante et d’un rapport signal sur bruit. | Après 01 et 02 | [Débit et erreurs](#autour-de-04--faire-passer-des-symboles) |
| 05 | Temps et fréquence · [Python](SignalProcessing-05-Temps-Frequence-Spectrogramme-Ondelettes-Python.ipynb) · [C#](SignalProcessing-05-Temps-Frequence-Spectrogramme-Ondelettes-CSharp.ipynb) · [Rust](SignalProcessing-05-Temps-Frequence-Spectrogramme-Ondelettes-Rust.ipynb) | Localiser une note puis choisir une durée d’analyse qui sépare deux sons voisins. | Après 01 | [Fenêtres et ondelettes](#autour-de-05--retrouver-la-mélodie) |
| 06 | Image · [Python](SignalProcessing-06-Le-Signal-Multidimensionnel-Image-Python.ipynb) · [C#](SignalProcessing-06-Le-Signal-Multidimensionnel-Image-CSharp.ipynb) · [Rust](SignalProcessing-06-Le-Signal-Multidimensionnel-Image-Rust.ipynb) | Passer du temps aux coordonnées d’un pixel pour lisser une image et en isoler les bords. | Après 01 et 02 | [Gradient et spectre](#autour-de-06--voir-les-bords) |
| 07 | Liaisons à trois · [Python](SignalProcessing-07-Liaisons-A-Trois-Substituts-Multivaries-Python.ipynb) | Reconnaître trois signaux indépendants deux à deux et liés à trois, et le tester avec des substituts multivariés à phases communes. | Après 01 | [Substituts à phases communes](#autour-de-07--tester-une-liaison-à-trois) |

## Approfondissements — Licence avancée

Les quatre carnets lettrés 04b, 05b, 06b et 06c prolongent le parcours principal : 04b descend un étage après 04, en transmettant de vrais bits sur un canal bruité et en mesurant le décodage itératif ; 05b, 06b et 06c construisent les ondelettes 1D puis 2D à la main et comparent les estimateurs de débruitage, avant le pont vers le scattering de Vision. Les exercices des carnets nus restent des approfondissements intégrés au fil.

| # | Notebook | Ce qu'on y apprend | Public | Pour approfondir |
|---|---|---|---|---|
| 04b | [Canal bruité, LLR et décodage turbo](SignalProcessing-04b-Canal-Bruite-LLR-Turbo-Python.ipynb) | Transmettre des bits en BPSK sur un canal gaussien, dériver le LLR de la réception, et mesurer le décodage itératif BCJR contre le témoin non codé. | Licence ; après 04. | [InformationTheory](../InformationTheory/README.md) : le même décodage du côté des théorèmes. |
| 05b | [Ondelettes 1D from scratch](SignalProcessing-05b-Ondelettes-1D-From-Scratch-Python.ipynb) · [Rust](SignalProcessing-05b-Ondelettes-1D-From-Scratch-Rust.ipynb) | Construire la transformée en ondelettes orthonormale à la main : Haar par paires, puis un moteur général par filtrage et sous-échantillonnage (`db2`, `db4`) dont la synthèse est l’adjoint exact de l’analyse, validé coefficient par coefficient contre PyWavelets. Le profil d’énergie par échelle sert d’empreinte du signal ; un duel de débruitage oppose le seuillage des coefficients à un passe-bas de Fourier. | Découverte à Licence ; après 01, NumPy, PyWavelets. | [Scattering](../../../ML/Vision/Scattering/README.md) : la même ondelette, étendue en cascade d’invariance par translation. |
| 06b | [Ondelettes 2D from scratch](SignalProcessing-06b-Ondelettes-2D-From-Scratch-Python.ipynb) · [Rust](SignalProcessing-06b-Ondelettes-2D-From-Scratch-Rust.ipynb) | Étendre le moteur 1D à l’image par produit séparable : une approximation et trois bandes de détail, chaque bande un détecteur d’orientation. Validation contre PyWavelets, puis comparaison de la compression par ondelettes à une DCT par blocs 8×8 à nombre égal de coefficients conservés. | Licence ; après 05b et 06, NumPy, PyWavelets, SciPy, matplotlib. | [Scattering](../../../ML/Vision/Scattering/README.md) : la cascade ondelette-module-moyenne qui transforme ces bandes en descripteur stable. |
| 06c | [Débruitage d’images : seuillage et estimateurs](SignalProcessing-06c-Debruitage-Images-Seuillage-Estimateurs-Python.ipynb) | À transformée 2D identique, comparer le seuil universel aux estimateurs adaptatifs par sous-bande (VisuShrink, BayesShrink, SureShrink implémenté à la main) : l’écart de qualité vient du choix du seuil, pas du moteur. Banc croisé sur quatre images de `skimage.data`, trois niveaux de bruit et trois graines. | Licence ; après 06b, scikit-image en plus. | [Scattering](../../../ML/Vision/Scattering/README.md) : du débruitage (reconstruire) au descripteur (comparer). |

### Exercices des carnets numérotés

Les carnets 01 à 03 regroupent leurs exercices sous une section « Exercices » ; ceux des carnets 04 à 07 les intercalent entre les parties. Chaque squelette s’exécute sans erreur tant qu’il n’est pas complété. Tous les carnets proposent en fin de parcours une section « Vérifiez votre compréhension ».

- **01** : la phase que la magnitude du spectre oublie, le filtre passe-haut et passe-bande, le rapport signal sur bruit avant et après filtrage.
- **02** : la réponse d’un moyenneur de longueur impaire à la fréquence de Nyquist, ce qu’un filtre à réponse impulsionnelle finie laisse passer en haute fréquence, le coefficient d’un filtre récursif pour une coupure visée, le passe-haut par inversion spectrale, un notch trop étroit ou décentré.
- **03** : le nombre de bits pour un pas donné, le rapport signal sur bruit d’un convertisseur 10 bits, le modèle uniforme mis en défaut par un signal constant, le prix en bits et en taille de 10 dB de fidélité.
- **04** : le récepteur plus étroit, la ligne téléphonique à bande doublée, le gain de puissance à bruit égal sur le débit sans codage, la capacité linéaire en puissance quand le signal devient faible.
- **05** : l’instant d’un clic, la plus petite fenêtre qui sépare deux tons distants de 10 Hz, l’échelle d’un ton donné, la pente de la crête d’un signal dont la fréquence monte.
- **06** : la largeur d’un flou gaussien, la ligne exacte d’un bord horizontal vu par `gy`, la période d’un réseau lue dans son spectre.
- **07** : le retard d’une voie cible décalée, un lien à deux que la corrélation ne voit pas, l’ajustement par rangs d’un substitut.

### Autour de 01 — Reconnaître un faux pic

Un son de 400 Hz, mesuré mille fois par seconde, donne un pic à 400 Hz. Réduisez la cadence à 700 mesures par seconde. La transformée de Fourier rapide (FFT) trouve maintenant **300 Hz**. À cette cadence, les oscillations de 400 Hz se replient sous la limite de Nyquist de 350 Hz. Les seuls échantillons ne permettent plus de lever l’ambiguïté. La fenêtre de Hann aide à contenir l’étalement d’un pic entre fréquences voisines, mais elle ne restitue pas les mesures perdues.

Convoluer dans le temps équivaut à multiplier dans le spectre : c’est le théorème de convolution. Une seconde surprise attend qui veut filtrer en multipliant deux spectres. La transformée inverse ramène la fin du résultat au début, comme si le signal se répétait. Sur les 900 paires de suites binaires de longueurs 1 à 4 testées, cette convolution circulaire diffère 388 fois du résultat linéaire sans remplissage. Compléter les suites de longueurs $N$ et $M$ par des zéros jusqu’à $N+M-1$ supprime tous ces écarts. Pourquoi une longueur plus courte suffit-elle dans 588 cas ? Cherchez le dernier échantillon non nul de chaque suite.

### Autour de 02 — Écouter ce que le filtre retire

Un filtre à moyenne glissante remplace chaque valeur par la moyenne de ses voisines. C’est un passe-bas, dont la réponse en fréquence a la forme d’un sinus cardinal. Un filtre récursif du premier ordre peut faire intervenir sa sortie précédente ; il coupe là où la puissance est divisée par deux, à −3 dB. Pour comparer leur action, le carnet fait varier la fréquence d’entrée. Attention au seuil choisi pour lire une coupure. Une amplitude divisée par deux et une puissance divisée par deux désignent des points différents de la courbe. Filtrer dans le temps et filtrer dans le spectre laissent le même signal, à l’erreur d’arrondi près.

Sur un électrocardiogramme synthétique, une raie parasite à 50 Hz atteint une amplitude de 0,800. Une moyenne sur dix points la ramène à 0,0015. Un filtre qui vise précisément cette fréquence la réduit à l’erreur d’arrondi. Faut-il se soucier de la différence ? Regardez plutôt la réponse de la moyenne à **40 Hz**. Elle n’y conserve qu’environ 24 % de l’amplitude alors que cette fréquence appartient à la bande que l’on voulait préserver.

![ECG synthétique filtré et écarts à la référence, avec des pointes plus fortes aux extrémités pour la moyenne glissante.](assets/readme/filtrage.png)

Le tracé inférieur soustrait chaque résultat du signal de référence. Une déformation locale devient visible là où la superposition des courbes du haut laissait croire à un accord presque parfait.

### Autour de 03 — Payer la précision en bits

Une fois les instants fixés, il faut encore choisir les amplitudes représentables : $n$ bits donnent $2^n$ niveaux, et le quantiseur arrondit chaque échantillon au plus proche. Si l’erreur d’arrondi est uniforme sur un intervalle de largeur $Δ$, sa variance vaut $Δ^2/12$. Ajouter un bit divise approximativement le pas par deux et la puissance de cette erreur par quatre. De là viennent les quelque 6 décibels gagnés par bit. Pour un sinus pleine échelle, la loi s’écrit $6{,}02\,n+1{,}76$ décibels, mesurée bit par bit.

À huit bits, le rapport entre variance mesurée et variance prévue vaut **1,01** pour l’entrée uniforme et **1,82** pour la sinusoïde du carnet. Quand les mêmes points de l’onde rencontrent périodiquement les mêmes niveaux, l’erreur prend elle aussi un rythme. Pour le vérifier, changez la fréquence de l’onde sans toucher au quantificateur et examinez le spectre de la différence.

### Autour de 04 — Faire passer des symboles

La bande $B$ du filtre et le rapport des puissances du signal et du bruit $S/N$ se rencontrent dans la formule de Shannon et Hartley, $C=B\log_2(1+S/N)$. Pour 3 000 Hz et un rapport mesuré de 10,134, exprimé en valeur linéaire, le calcul donne environ **10,4 kbit/s**. Doubler la bande double la capacité si le rapport reste fixe ; doubler la puissance ne la multiplie que par un logarithme. Avec une puissance émise et une densité de bruit blanc fixées, élargir le filtre laisse aussi entrer plus de bruit, $N=N_0B$. La capacité tend alors vers le plafond $(S/N_0)\log_2 e$, soit 43 281 bit/s avec les paramètres retenus.

Le carnet passe ensuite à une transmission sans codage. Il envoie un million de symboles répartis sur huit niveaux. Le taux d’erreur mesuré vaut 0,00371 en Python et 0,00384 en C#, autour de la prévision de 0,00374. La capacité borne le débit auquel un codage approprié permettrait de rendre l’erreur arbitrairement faible. Le comptage de Hartley, $2B\log_2 s$ pour $s$ niveaux distinguables, retrouve déjà la forme de cette formule. Cette expérience mesure le comportement d’un récepteur particulier.

### Autour de 05 — Retrouver la mélodie

Dans l’expérience d’ouverture, les **modules** des deux spectres globaux coïncident à environ $4{,}1×10^{-12}$ près. Le graphique a laissé de côté la phase, que la transformée complexe conserve. Pour lire directement l’ordre des notes, faites glisser une fenêtre le long du son et rangez côte à côte les spectres successifs. Chaque colonne du spectrogramme donne alors une tranche de temps.

![Le spectrogramme situe la note de 50 Hz vers 0,3 seconde, puis celle de 200 Hz vers 1,3 seconde.](assets/readme/spectrogramme.png)

Le segment grave apparaît vers 0,3 seconde, l’aigu vers 1,3 seconde. Allonger la fenêtre de Hann de 64 à 512 millisecondes fait passer l’espacement des fréquences calculées de 15,62 à 1,95 Hz. Pour savoir si deux notes se séparent vraiment, regardez le creux entre leurs pics. En contrepartie, la largeur apparente d’un clic passe de 32 à 256 millisecondes. L’ondelette de Haar permet un autre compromis en faisant varier la durée d’analyse avec l’échelle. Sa largeur de bande **relative** reste presque constante, autour de 135 % de la fréquence centrale, et sa bande est divisée par deux quand l’échelle double : la note grave occupe une grande échelle, la note aiguë une petite.

### Autour de 06 — Voir les bords

Sur une image, la moyenne s’étend aux pixels voisins dans deux directions. Le filtre carré de côté neuf étale la transition de l’image d’essai sur huit pixels. La loi est exactement $n-1$ pour un noyau de largeur $n$ : `2`, `4`, `6` et `8` pour les noyaux `3 x 3` à `9 x 9`. Si le noyau se factorise, une passe sur les lignes et une autre sur les colonnes suffisent. On passe de **81 à 18 multiplications par pixel** pour le noyau séparable étudié, avec le même résultat qu’en un seul pavé, à l’erreur d’arrondi près. Pour en déduire un gain de temps, il faudrait encore chronométrer les deux calculs.

Remplacez maintenant la moyenne par une différence. Sur un bord vertical, c’est en avançant horizontalement que l’intensité change. Voilà pourquoi la composante horizontale du gradient fait ressortir les lignes verticales. Cette différence décalée est le détecteur de Smith. Le noyau de Sobel en est la version pondérée ; `gx` isole les bords verticaux et `gy` les bords horizontaux.

![Un petit carré et une marche verticale, puis leurs bords verticaux et horizontaux isolés par les deux composantes du gradient.](assets/readme/bords.png)

La boucle directe applique les coefficients dans leur ordre d’origine, ce qui calcule une corrélation. Pour le noyau symétrique comparé à la FFT, retourner les coefficients ne change rien. Avec un remplissage qui empêche le repliement périodique, la convolution par FFT retrouve le résultat du pavé à moins de $6\times10^{-16}$ près. Essayez un noyau de dérivation asymétrique et examinez le **signe** de la réponse avant d’en prendre la valeur absolue. Pour revenir au spectre du début, observez enfin les bandes périodiques de l’image. Sur 128 pixels, une période de 16 pixels écarte le pic de huit cases du centre. C’est la loi $N/p$ : un motif de période $p$ place son pic à l’indice $N/p$ du centre, la même relation qu’au carnet 01 entre période et indice de raie. Elle est vérifiée sur trois octaves : les périodes de 64, 32, 16 et 8 pixels placent leur pic à 2, 4, 8 et 16 cases du centre.

### Autour de 07 — Tester une liaison à trois

Trois signaux tirés au hasard : `s` et `u` à ±1, puis leur produit `w = s * u`. Deux à deux, aucune corrélation ne dépasse le seuil de fluctuation $2/\sqrt{N}$ : 0,0166 entre `s` et `u`, −0,02 entre `s` et `w`, 0,0018 entre `u` et `w`, pour un seuil de 0,0312. Le lien à trois, lui, est entier : `w` est exactement le produit, `|w - s * u|` vaut 0. Les huit combinaisons de signes de `(s, u, w)` n’en comptent que quatre, peuplées chacune d’environ un quart de `N` — de 985 à 1060 observations — quand l’indépendance à trois en attendrait un huitième, 512, dans chacune des huit. Un lien à trois voies ne se lit pas sur les couples.

Les substituts multivariés de Prichard et Theiler gardent le spectre de chaque voie **et** les spectres croisés entre voies, à l’erreur d’arrondi près ($3{,}7\times10^{-16}$ sur `V1`–`V2`), tout en défaisant le lien à trois : le lien de l’original vaut `1.0`, celui du substitut `0.0051`. Des phases tirées séparément pour chaque voie, elles, détruisent aussi les corrélations croisées — `V1`–`V2` passe de `+0.8046` à `−0.0497` — ce qui montre ce que les phases communes achètent. Sur 99 substituts à phases communes, aucun n’atteint le lien de l’original : la p-valeur au rang, `(1 + rang) / 100`, tombe à son plancher de 0,01. Le contrôle négatif, un mélange linéaire gaussien où l’hypothèse nulle est vraie, laisse passer : 69 substituts sur 99 sont au moins aussi liés, p-valeur 0,7. Le test écarte donc l’hypothèse d’un bruit gaussien linéairement corrélé entre les voies, sans dire quelle est la liaison.

[Provenance des figures et cellules des carnets](assets/readme/MANIFEST.md)

## Installation — tous niveaux

Les signaux sont construits dans les carnets, sauf les images d’essai de 06b et 06c, fournies par `pywt.data` et `skimage.data`. Les calculs tournent sur processeur, sans clé d’API. Les carnets numérotés n’emploient que `numpy`, `matplotlib` (pour les figures de 02 à 07) et la bibliothèque standard. Les carnets lettrés d’ondelettes ajoutent `PyWavelets` (05b, 06b, 06c), `matplotlib` (06b, 06c), `scipy` (06b) et `scikit-image` (06c). Depuis la racine du dépôt, dans un environnement Python 3.10 ou plus récent, lancez par exemple les commandes suivantes.

```bash
python -m pip install jupyterlab ipykernel numpy matplotlib PyWavelets scipy scikit-image
jupyter lab MyIA.AI.Notebooks/SciencesCalcul/Informatique/SignalProcessing/SignalProcessing-01-Le-Signal-Dans-Le-Domaine-Frequentiel-Python.ipynb
```

Pour les variantes C# de 01 à 06, choisissez le noyau `.net-csharp` de .NET Interactive avec .NET 9 ou ultérieur ; les sorties enregistrées du carnet 06 affichent `Microsoft.NET 10.0.16`. Elles utilisent la bibliothèque standard. Les carnets 01 à 06 ont aussi un jumeau Rust, ainsi que 05b et 06b, avec le noyau `rust`. On peut ainsi lire l’algorithme de transformation en C# ou en Rust et confronter ses sorties à celles de `numpy.fft`. Les [commandes de référence](../../../../docs/reference/common-commands.md) détaillent la mise en place de Jupyter.

## Pour aller plus loin — Recherche

Le récepteur de 04 commet des erreurs. Que gagne-t-on à consacrer une partie de la transmission à les corriger ? [InformationTheory](../InformationTheory/README.md) permet de poser la question pour un canal binaire symétrique. Son carnet 01 donne la capacité de ce canal, $C=1-H_b(\delta)$ : le rapport signal sur bruit du carnet 04 y devient un taux d’erreur par symbole. Son carnet 03 construit le code de Hamming, la redondance qui approche la capacité. Pour comparer les débits, comptez seulement les bits utiles et précisez comment les décisions du récepteur se traduisent en erreurs binaires.

À l’autre extrémité de la chaîne, [Compression](../Compression/README.md) demande combien de bits il faut vraiment transmettre quand les échantillons quantifiés se ressemblent. La [cryptographie](../Cryptography/README.md) introduit une autre exigence, la confidentialité du message. Du côté du filtrage, une expérience à prolonger serait de faire dériver la fréquence du parasite de 02 et de comparer un filtre fixe à un filtre adaptatif. Le filtre adaptatif reste annoncé sur la [feuille de la série](https://github.com/jsboige/CoursIA/issues/27086) — algorithme LMS, réduction de bruit et annulation d’écho — pour un carnet à venir. Le [carnet 07](SignalProcessing-07-Liaisons-A-Trois-Substituts-Multivaries-Python.ipynb) ouvre un autre fil : les liaisons entre trois voies.

**[Scattering (ML/Vision)](../../../ML/Vision/Scattering/README.md) — pour aller plus loin.** Les carnets 05b et 06b construisent la transformée en ondelettes à la main et s’arrêtent à la reconstruction et au débruitage. La sous-série Scattering prolonge exactement ce geste : au lieu de reconstruire le signal, elle empile l’ondelette dans une cascade ondelette-module-moyenne locale pour obtenir un descripteur **invariant par translation** — la théorie de l’invariance des réseaux convolutifs. C’est le prolongement naturel des carnets 05b/06b/06c quand on veut passer de « représenter pour reconstruire » à « représenter pour comparer ».

## Ressources — tous niveaux

Les carnets citent leurs références au fil des constructions : A. V. Oppenheim et R. W. Schafer, *Discrete-Time Signal Processing* (3ᵉ éd., 2010), pour le spectre, le filtrage et la quantification en [01](SignalProcessing-01-Le-Signal-Dans-Le-Domaine-Frequentiel-Python.ipynb), [02](SignalProcessing-02-Convolution-Et-Filtrage-Python.ipynb) et [03](SignalProcessing-03-Quantification-Python.ipynb) ; M. Vetterli, J. Kovačević et V. Goyal, *Fourier and Wavelet Signal Processing* (2013), pour le passage du temps à la fréquence en [01](SignalProcessing-01-Le-Signal-Dans-Le-Domaine-Frequentiel-Python.ipynb) et pour la transformée de Fourier locale et l'ondelette de Haar en [05](SignalProcessing-05-Temps-Frequence-Spectrogramme-Ondelettes-Python.ipynb) ; A. B. Downey, *Think DSP — Digital Signal Processing in Python* (2014), pour la limite de Gabor et la fenêtre glissante en [05](SignalProcessing-05-Temps-Frequence-Spectrogramme-Ondelettes-Python.ipynb) ; C. E. Shannon, *A Mathematical Theory of Communication* (1948), et R. V. L. Hartley, *Transmission of Information* (1928), cités page à page en [04](SignalProcessing-04-Le-Signal-Dans-Le-Canal-Python.ipynb) ; S. W. Smith, *The Scientist and Engineer's Guide to Digital Signal Processing* (2ᵉ éd., 1997), pour la convolution d'images, la séparabilité d'un noyau et la détection de bords par décalage et soustraction en [06](SignalProcessing-06-Le-Signal-Multidimensionnel-Image-Python.ipynb) ; D. Prichard et J. Theiler, *Generating surrogate data for time series with several simultaneously measured variables* (manuscrit de 1994, arXiv:comp-gas/9405002), pour les substituts multivariés à phases communes en [07](SignalProcessing-07-Liaisons-A-Trois-Substituts-Multivaries-Python.ipynb). Ces ouvrages et articles sont lus dans les copies archivées au gisement bibliographique partagé.

[↑ Information et calcul](../README.md) · [Catalogue du dépôt](../../../../COURSE_CATALOG.generated.md)
