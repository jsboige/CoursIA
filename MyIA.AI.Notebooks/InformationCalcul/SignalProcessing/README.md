# SignalProcessing — le signal qui porte l'information

[↑ Hub Information et calcul](../README.md) · [Tous les notebooks](../../README.md) · [InformationTheory : l'information comme objet calculable](../InformationTheory/README.md)

Avant d'être un nombre de bits, une information voyage comme un **signal** : une mesure, un son, une tension sur un câble. Cette série suit ce signal de bout en bout. Elle le lit d'abord dans le domaine des fréquences, puis le fait traverser un filtre, le rend discret en amplitude, et l'envoie enfin dans un canal à bande limitée et bruité, où la formule de Shannon-Hartley borne ce qu'il peut transporter. Chaque notion est **mesurée sur un signal construit dans le carnet**, puis confrontée à ce que la théorie prédit : le pic de la FFT tombe à la fréquence émise, la puissance d'un bruit filtré à la valeur attendue, la capacité calculée au comptage de niveaux de Hartley.

Les calculs s'exécutent sur CPU avec `numpy` et `matplotlib`, sans GPU ni clé d'API. L'entrée est accessible avec Python et un peu de trigonométrie : chaque carnet introduit l'outil qu'il emploie, du spectre au décibel.

## Objectifs

À l'issue du parcours, vous saurez :

- **Lire un spectre** (carnet 01) : localiser une fréquence par la FFT, reconnaître l'alias d'un échantillonnage trop lent (théorème de Nyquist), limiter la fuite spectrale par une fenêtre de Hann, et vérifier que convoluer dans le temps revient à multiplier dans le spectre.
- **Filtrer** (carnet 02) : construire un filtre à réponse impulsionnelle finie (moyenne glissante) et un filtre récursif du premier ordre, lire leur réponse en fréquence, mesurer leur fréquence de coupure, et constater que filtrer dans le temps et filtrer dans le spectre donnent le même signal.
- **Quantifier** (carnet 03) : réduire une amplitude réelle à des niveaux, mesurer le bruit de quantification contre le modèle `Δ²/12`, retrouver la loi des 6 dB par bit, et peser la fidélité gagnée contre la taille payée.
- **Borner un canal** (carnet 04) : mesurer la bande passante et le rapport signal sur bruit d'un canal simulé, calculer sa capacité `C = B·log₂(1 + S/N)`, distinguer ses deux leviers, et retrouver la forme de la formule dans le comptage de Hartley.

## Comment lire ce README — Découverte

Le principe [« Choisir sa vitesse de lecture »](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture) permet de choisir sa profondeur de lecture.

- **Vous découvrez** : suivez les numéros dans l'ordre. Le 01 fait voir où l'énergie d'un signal se cache ; le 02 montre qu'un filtre est une multiplication dans le spectre ; le 03 explique ce que coûte le passage au numérique ; le 04 répond à la question qui relie la série au reste du hub — combien de bits par seconde un canal laisse-t-il passer ?
- **Vous creusez un carnet** : les exercices vivent dans les carnets eux-mêmes, souvent avec une valeur de contrôle à retrouver par le calcul — la phase que la magnitude oublie, le résidu qu'un filtre laisse, le nombre de bits d'un convertisseur, la ligne téléphonique.
- **Vous cherchez des prolongements** : « Pour aller plus loin » relie la série au canal discret d'InformationTheory, au codage de source de Compression et au canal adversarial de Cryptography.

## Parcours principal — Découverte et Licence

| # | Notebook | Ce qu'on y apprend | Public | Pour approfondir |
|---|---|---|---|---|
| 01 | [Le signal dans le domaine fréquentiel](SignalProcessing-01-Le-Signal-Dans-Le-Domaine-Frequentiel.ipynb) | Passer du temps aux fréquences avec `np.fft` : une sinusoïde à 50 Hz devient un pic à 50 Hz ; un ton échantillonné trop lentement réapparaît à une fausse fréquence ; un passe-bas met une composante à zéro dans le spectre ; la fenêtre de Hann concentre l'énergie sur le pic ; la convolution directe et la convolution par FFT donnent le même résultat. | Découverte ; Python, numpy. | Les exercices du carnet : pourquoi la phase est indispensable à la reconstruction, le passe-haut et le passe-bande, le rapport signal sur bruit avant et après filtrage. |
| 02 | [La convolution et le filtrage](SignalProcessing-02-Convolution-Et-Filtrage-Python.ipynb) · [jumeau C#](SignalProcessing-02-Convolution-Et-Filtrage-CSharp.ipynb) | Faire traverser un système au signal : la sortie est l'entrée convoluée avec la réponse impulsionnelle. Une moyenne glissante est un passe-bas dont la réponse en fréquence est un sinus cardinal ; un filtre récursif du premier ordre coupe à −3 dB ; le théorème de convolution se vérifie à l'erreur d'arrondi près. | Licence ; après 01. | La réponse d'un moyenneur à la fréquence de Nyquist, le résidu qu'un filtre FIR laisse à haute fréquence, le choix du coefficient d'un filtre récursif pour une coupure visée, le passe-haut par inversion spectrale. |
| 03 | [La quantification](SignalProcessing-03-Quantification-Python.ipynb) · [jumeau C#](SignalProcessing-03-Quantification-CSharp.ipynb) | Rendre le signal discret en amplitude : un quantiseur à `2ⁿ` niveaux, le bruit de quantification comparé au modèle uniforme `Δ²/12` (et l'écart d'une sinusoïde cohérente, dont le bruit devient tonal), la loi `6,02·n + 1,76` dB mesurée bit par bit, et la tension entre la fidélité, qui gagne environ 6 dB par bit, et la taille, qui croît en proportion du nombre de bits. | Licence ; après 01. | Le nombre de bits pour un pas donné, le rapport signal sur bruit d'un convertisseur 10 bits, le modèle uniforme mis en défaut par un signal constant, le prix en bits et en taille de 10 dB de fidélité. |
| 04 | [Le signal dans le canal : la capacité](SignalProcessing-04-Le-Signal-Dans-Le-Canal-Python.ipynb) | Modéliser un canal comme une bande idéale plus un bruit blanc : le bruit reçu vaut `N₀·B`, le rapport signal sur bruit se lit en décibels, et la capacité de Shannon-Hartley s'en déduit. À rapport fixé, doubler la bande double la capacité ; doubler la puissance ne la multiplie que par un logarithme ; à densité de bruit fixée, élargir la bande bute sur le plafond `(S/N₀)·log₂ e`. Le comptage de niveaux de Hartley, `2B·log₂ s`, retrouve la même capacité, et une transmission sans codage s'en éloigne à mesure qu'on exige une erreur plus rare. | Licence ; après 01 et 02, décibels. | Le récepteur plus étroit, la ligne téléphonique (bande doublée à densité de bruit fixe), le gain de 6 dB de puissance sur le débit sans codage, la capacité linéaire en puissance quand le signal devient faible ; une section « Vérifiez votre compréhension » clôt le carnet. |

### Le fil qui relie les carnets

Le 01 pose l'outil : la FFT fait d'un signal une répartition d'énergie entre des fréquences, et l'échantillonnage y impose sa limite, celle de Nyquist. Le 02 s'en sert pour agir : un filtre multiplie le spectre par une réponse en fréquence, et sa bande passante, ce qu'il laisse traverser, est la grandeur que le 04 appellera `B`. Le 03 fait l'autre moitié du passage au numérique : après le temps, l'amplitude ; chaque bit de plus achète de la fidélité et coûte de la place, et ce plancher de bruit de quantification est un premier rapport signal sur bruit. Le 04 réunit les deux grandeurs, la bande du filtre et le rapport signal sur bruit, en un seul nombre, la capacité, et montre ce qu'elle ne dit pas : comment l'atteindre. Cette question est celle du codage de canal, que la série InformationTheory traite.

## Approfondissements — Recherche

La série n'a pas encore de carnets d'approfondissement repérés par une lettre : ses approfondissements vivent dans les carnets eux-mêmes, sous forme d'exercices dont beaucoup portent une valeur de contrôle.

- **01** ouvre sur ce que la magnitude du spectre oublie et que la phase garde, comment écrire un passe-haut et un passe-bande avec le masque du carnet, et pourquoi filtrer fait monter le rapport signal sur bruit.
- **02** pousse le filtre dans ses retranchements : un moyenneur de longueur impaire ne s'annule pas à la fréquence de Nyquist, on mesure ce qu'un FIR laisse de la haute fréquence, et le coefficient d'un filtre récursif se règle numériquement pour une coupure visée.
- **03** chiffre le compromis du convertisseur : bits nécessaires pour un pas donné, rapport signal sur bruit prédit pour 10 bits, signal constant qui met le modèle uniforme en défaut, coût en taille d'un gain de fidélité.
- **04** sort de la formule par ses exercices : le récepteur plus étroit, la ligne téléphonique, la puissance supplémentaire à bruit égal, et la limite des signaux faibles, où la capacité devient linéaire en puissance.

La progression de la série ([#27086](https://github.com/jsboige/CoursIA/issues/27086)) annonce la suite : l'analyse temps-fréquence (transformée de Fourier à court terme, spectrogramme, ondelettes), le filtrage adaptatif (algorithme LMS, réduction de bruit, annulation d'écho) et l'image (transformée de Fourier bidimensionnelle, filtrage, détection de bords).

## Installation — Découverte et pratique

Utiliser un noyau Python 3.10 ou ultérieur dans un environnement virtuel, avec `numpy` et `matplotlib`. Les carnets n'emploient que `numpy`, `matplotlib` (pour les figures des carnets 02 à 04) et la bibliothèque standard ; ils tournent sur CPU, sans clé d'API. Les instructions générales sont dans les [commandes de référence](../../../docs/reference/common-commands.md).

Commencer par [01](SignalProcessing-01-Le-Signal-Dans-Le-Domaine-Frequentiel.ipynb). Le [04](SignalProcessing-04-Le-Signal-Dans-Le-Canal-Python.ipynb) suppose le spectre du 01 et le filtrage du 02 ; le [03](SignalProcessing-03-Quantification-Python.ipynb) ne suppose que l'échantillonnage du 01.

## Pour aller plus loin — Recherche

- [InformationTheory](../InformationTheory/README.md) calcule l'autre face du même budget. Son carnet 01 donne la capacité du **canal binaire symétrique**, `C = 1 − H_b(δ)` : le rapport signal sur bruit du carnet 04 y devient un taux d'erreur par symbole. Son carnet 03 construit le code de Hamming, la redondance qui fait remonter le rapport « débit sur capacité » que le carnet 04 voit baisser sans codage.
- [Compression](../Compression/README.md) traite le versant **source** : combien de bits par échantillon faut-il vraiment, une fois la quantification du carnet 03 faite. Entropie, codes préfixes et prédiction y cassent le compromis fidélité contre taille.
- [Cryptography](../Cryptography/README.md) garde le canal mais change l'adversaire : ce n'est plus le bruit qui dégrade le message, c'est un tiers qui l'observe.

## Ressources — tous niveaux

Les carnets citent leurs références au fil des constructions : A. V. Oppenheim et R. W. Schafer, *Discrete-Time Signal Processing* (3ᵉ éd., 2010), pour le spectre, le filtrage et la quantification en [01](SignalProcessing-01-Le-Signal-Dans-Le-Domaine-Frequentiel.ipynb), [02](SignalProcessing-02-Convolution-Et-Filtrage-Python.ipynb) et [03](SignalProcessing-03-Quantification-Python.ipynb) ; M. Vetterli, J. Kovačević et V. Goyal, *Fourier and Wavelet Signal Processing* (2013), pour le passage du temps à la fréquence en 01 ; C. E. Shannon, *A Mathematical Theory of Communication* (1948), et R. V. L. Hartley, *Transmission of Information* (1928), cités page à page en [04](SignalProcessing-04-Le-Signal-Dans-Le-Canal-Python.ipynb), copies archivées au gisement bibliographique partagé.

[Retour au hub](../README.md) · [Catalogue du dépôt](../../../COURSE_CATALOG.generated.md)
