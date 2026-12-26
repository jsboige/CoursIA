# InformationTheory — l'information comme objet calculable

[↑ Hub Information et calcul](../README.md) · [Tous les notebooks](../../../README.md) · [Compression : contracter sans perdre](../Compression/README.md)

Combien d'information transporte une source, combien un canal bruité peut-il en transmettre, et comment approche-t-on cette borne en pratique ? La série fait des questions de Shannon des **objets calculables** : d'abord la mesure (entropie, information mutuelle, capacité d'un canal), puis la correction (distance de Hamming, décodage par syndrome), puis l'**approche de la capacité** (turbocodes, information extrinsèque), enfin le réseau, où un seul émetteur vers un seul récepteur ne suffit plus. Tous les calculs s'exécutent sur CPU avec numpy, sans GPU.

L'entrée est accessible avec Python et les probabilités discrètes : l'entropie se construit dès le carnet 01, et chaque carnet suivant introduit les outils qu'il emploie. La série est en cours de constitution : les carnets publiés couvrent la mesure (01 et 01b), la correction (03), l'approche de la capacité (07) et les réseaux (08), et la numération laisse les places des carnets suivants.

## Objectifs

À l'issue du parcours, en exécutant les carnets publiés, vous saurez :

- **Mesurer l'information** (carnet 01) : calculer l'entropie de Shannon, l'entropie conditionnelle, l'information mutuelle, la divergence de Kullback-Leibler, l'inégalité de traitement de l'information et la capacité d'un canal bruité, sur des distributions concrètes.
- **Mesurer le coût d'une langue** (carnet 01b) : calculer le nombre de bits que paie un caractère d'anglais — pour un modèle de n-grammes qui apprend, pour un modèle qui oublie son contexte, pour les codecs de production — et comparer le tout aux bornes que Shannon publia en 1951.
- **Corriger les erreurs** (carnet 03) : construire la distance de Hamming, la distance minimale d'un code et le budget de détection/correction qu'elle achète, le code de parité, le code de Hamming (7,4) avec décodage par syndrome, et la borne de Hamming qui rend le (7,4) parfait.
- **Approcher la capacité** (carnet 07) : construire le codeur RSC de Berrou et son treillis, valider le décodage BCJR contre une énumération exhaustive, puis mesurer un turbocode — l'information extrinsèque échangée entre deux décodeurs, l'entrelacement, l'amortissement — et le comparer à deux témoins non codés et au MAP exact du code concaténé.
- **Raisonner sur les réseaux** (carnet 08) : calculer les régions de capacité au-delà du canal unique — le canal à accès multiple (pentagone), le canal de diffusion dégradé (codage par superposition), le codage de Slepian-Wolf pour des sources corrélées, et le codage réseau par coupe minimale.

Chaque objectif se vérifie par le calcul dans le carnet correspondant (CPU, numpy, sans clé d'API). Les carnets sont autonomes ; la sous-série n'appelle pas de capstone.

## Comment lire ce README — Découverte

Le principe [« Choisir sa vitesse de lecture »](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture) permet de choisir sa profondeur de lecture.

- **Vous découvrez** : suivez les numéros nus. Le 01 fait d'« c'est informatif » un nombre ; le 01b mesure ce que coûte un caractère d'anglais ; le 03 montre ce que la distance d'un code achète ; le 07 construit le code qui approche la capacité ; le 08 étend la mesure aux situations où il y a plusieurs émetteurs, plusieurs récepteurs ou des sources corrélées.
- **Vous creusez un palier** : les exercices vivent dans les carnets eux-mêmes — le régime asymptotique du théorème du codage de canal, la borne de Hamming, le poinçonnage et l'entrelacement d'un turbocode, le pentagone du canal à accès multiple — et chacun porte un contrôle par le calcul.
- **Vous cherchez des prolongements** : « Pour aller plus loin » relie la série à la compression (l'entropie y est la même grandeur), à la complexité et aux garanties formelles du codage.

À l'issue du parcours, vous saurez calculer l'entropie et la capacité d'une source ou d'un canal, vérifier sur des mots réels le budget de détection et de correction d'un code, mesurer le taux d'erreur d'un code qui approche la capacité, et raisonner sur les régions de capacité d'un canal à accès multiple.

## Parcours principal — Découverte et Licence

| # | Notebook | Ce qu'on y apprend | Public | Pour approfondir |
|---|---|---|---|---|
| 01 | [Entropie et information mutuelle](InformationTheory-01-Entropie-Et-Information-Mutuelle-Python.ipynb) · [jumeau C#](InformationTheory-01-Entropie-Et-Information-Mutuelle-CSharp.ipynb) · [jumeau Rust](InformationTheory-01-Entropie-Et-Information-Mutuelle-Rust.ipynb) | Calculer l'entropie de Shannon, l'entropie conditionnelle, l'information mutuelle, la divergence de Kullback-Leibler, l'inégalité de traitement de l'information et la capacité d'un canal bruité, sur des exemples exécutables. | Découverte ; Python et probabilités discrètes. | Les exercices du carnet : le théorème du codage de canal en régime asymptotique, l'entropie de taux d'une source avec mémoire, l'entropie différentielle ; [01b](InformationTheory-01b-Cout-En-Bits-De-L-Anglais-Python.ipynb) — le coût en bits de l'anglais. |
| 03 | [Code de Hamming et décodage par syndrome](InformationTheory-03-Code-de-Hamming-Et-Decodage-Par-Syndrome-Python.ipynb) · [jumeau C#](InformationTheory-03-Code-de-Hamming-Et-Decodage-Par-Syndrome-CSharp.ipynb) · [jumeau Rust](InformationTheory-03-Code-de-Hamming-Et-Decodage-Par-Syndrome-Rust.ipynb) | Construire en numpy pur la distance de Hamming, la distance minimale et ce qu'elle achète en détection et correction, le code de parité, le code de Hamming (7,4) avec décodage par syndrome, et la borne de Hamming qui le rend parfait. | Licence ; après 01, numpy. | Dans le carnet, le budget d'une distance minimale 3 sur un code de 16 mots, et le pavage exact 16 × 8 = 128 = 2⁷. |
| 07 | [Turbocodes : l'information extrinsèque en boucle](InformationTheory-07-Turbo-Codes-Et-Information-Extrinseque-Python.ipynb) · [jumeau C#](InformationTheory-07-Turbo-Codes-Et-Information-Extrinseque-CSharp.ipynb) | Construire le RSC de Berrou et son treillis, valider le décodeur BCJR contre une énumération exhaustive, puis mesurer un turbocode : information extrinsèque, entrelacement, amortissement, et comparaison à deux témoins non codés et au MAP exact du code concaténé. | Licence ; après 01 et 03, numpy. | Dans le carnet, la réponse impulsionnelle du code récursif et sa périodicité, le contrôle croisé BCJR / énumération, et les trois exercices : poinçonnage, effet de l'entrelacement, balayage de l'amortissement. |
| 08 | [Théorie de l'information des réseaux](InformationTheory-08-Theorie-De-L-Information-Des-Reseaux-Python.ipynb) · [jumeau C#](InformationTheory-08-Theorie-De-L-Information-Des-Reseaux-CSharp.ipynb) · [jumeau Rust](InformationTheory-08-Theorie-De-L-Information-Des-Reseaux-Rust.ipynb) | Calculer les bornes de capacité de quatre situations au-delà du canal unique : le canal à accès multiple, le canal de diffusion dégradé, le codage de Slepian-Wolf pour des sources corrélées, le codage réseau et la coupe minimale. | Recherche ; après 01, numpy. | Dans le carnet, le pentagone du MAC binaire, le contrôle de puissance qui atteint la capacité somme du MAC gaussien, et l'XOR du réseau papillon. |

### Le fil qui relie les paliers

Le 01 pose la mesure : l'entropie est le nombre de bits qu'une source produit réellement, l'information mutuelle ce qu'une observation apprend, la capacité la borne supérieure du débit fiable d'un canal. Le 01b revient sur cette mesure avec une question plus dure : l'entropie d'une *langue* entière, non d'une distribution choisie — combien de bits paie un caractère d'anglais, selon que c'est un humain qui devine, un modèle qui a appris, ou un codec qui ne sait rien du texte. Le 03 répond à la question qu'elle laisse ouverte — comment approcher cette borne ? Un code allonge le message pour qu'une poignée d'erreurs du canal devienne détectable, voire corrigible : une distance minimale de 3 détecte 2 erreurs et en corrige 1, et la borne de Hamming montre que le (7,4) ne gaspille aucune place. Le 07 construit le code qui approche réellement cette capacité : deux codeurs récursifs faibles, entrelacés et décodés en boucle, dont chaque décodeur transmet à l'autre sa seule information extrinsèque ; le BCJR y est validé contre l'énumération exacte avant toute mesure, et le turbocode est comparé à deux témoins non codés et au MAP exact du code concaténé. Le 08 multiplie les objets : avec plusieurs émetteurs, plusieurs récepteurs ou des sources corrélées, la capacité n'est plus un nombre mais une *région* — et le codage réseau montre qu'un relais qui combine les flux obtient ce que le routage ne peut pas.

## Approfondissements — Recherche

Les approfondissements de ce parcours vivent dans les carnets eux-mêmes : chaque palier s'achève sur des exercices dont les énoncés portent la question suivante.

- **01** ouvre plusieurs fronts : pourquoi la capacité est une borne de régime asymptotique, pourquoi les corrélations font baisser l'entropie par symbole (entropie de taux), et pourquoi l'entropie différentielle peut être négative.
- **01b** ouvre le versant empirique de la série : ce que coûte un caractère d'anglais, mesuré sur un texte publié dont l'empreinte est vérifiable, avec le prix de l'oubli du contexte et le témoin i.i.d. qui prouve que le gain vient des dépendances — et la question du codage réel, confiée à la série Compression.
- **03** prépare les codes réels : les codes cycliques, Reed-Solomon et BCH (ceux des disques, des QR et de la 5G), puis les LDPC et turbo qui approchent la capacité de Shannon — le carnet 07 en réalise la première moitié (turbocodes).
- **07** ouvre trois exercices : le poinçonnage du code concaténé (qui ramène le rendement vers celui des articles), l'effet de l'entrelaceur (permutation, période, variance de l'extrinsèque) et le balayage de l'amortissement ; il renvoie aux articles pour ce que le carnet ne reproduit pas — les grands blocs de Berrou et son entrelaceur non uniforme.
- **08** s'achève sur des exercices sur les régions MAC (atteignabilité d'un point du pentagone, choix du coefficient de contrôle de puissance) et annonce un carnet sur la sécurité au sens de l'information (canal wiretap, accord de clé secrète).

## Installation — Découverte et pratique

Utiliser un noyau Python 3.10 ou ultérieur dans un environnement virtuel, avec NumPy. Les carnets n'emploient que numpy et la bibliothèque standard, à une exception près : le codec zstd du 01b est optionnel — `pip install zstandard`, ou Python 3.14 et plus qui fournit `compression.zstd` ; sans lui, le carnet le signale et les autres codecs restent mesurés. Les expériences tournent sur CPU, sans clé d'API. Les instructions générales sont dans les [commandes de référence](../../../../docs/reference/common-commands.md).

Le jumeau C# du 07 s'exécute avec le noyau `.NET` (C# interactif) : il ne demande aucun paquet externe, seulement le noyau.

Commencer par [01](InformationTheory-01-Entropie-Et-Information-Mutuelle-Python.ipynb), puis recalculer l'entropie d'une distribution de son choix. Le [01b](InformationTheory-01b-Cout-En-Bits-De-L-Anglais-Python.ipynb) lit un corpus anglais versionné dans le dépôt ([`data/alice_en.txt`](data/alice_en.txt), *Alice's Adventures in Wonderland*, 1865, domaine public) : il ne télécharge rien, et l'empreinte `sha256` du corpus est imprimée par le carnet lui-même. Le [07](InformationTheory-07-Turbo-Codes-Et-Information-Extrinseque-Python.ipynb) est autonome lui aussi : il construit le RSC, le treillis, le canal et le décodeur en numpy pur, et ses exercices sont des cellules à compléter sur les mêmes fonctions. Le [08](InformationTheory-08-Theorie-De-L-Information-Des-Reseaux-Python.ipynb) est autonome : il redéfinit les fonctions qu'il emprunte au 01 pour s'exécuter seul.

## Pour aller plus loin — Recherche

- [Compression](../Compression/README.md) partage la même mesure : les codes préfixes s'y construisent contre l'entropie que le 01 calcule, et le critère MDL y paie le modèle en plus des données.
- [Complexity](../Complexity/README.md) mesure le coût de **calculer** les objets que cette série mesure — la complexité de Kolmogorov y apparaît comme miroir de la compression.
- [SignalProcessing](../SignalProcessing/README.md) calcule la capacité du canal **continu** : son carnet 04 mesure la bande passante et le rapport signal sur bruit d'un canal simulé et vérifie la formule de Shannon-Hartley, `C = B·log₂(1 + S/N)`, là où le 01 d'ici calcule celle du canal binaire symétrique, `C = 1 − H_b(δ)`. Le même carnet mesure aussi l'écart entre la capacité et le débit d'une transmission sans codage, l'écart que les codes du 03 viennent combler et que le turbocode du 07 referme en partie.
- [Cryptography](../Cryptography/README.md) change la nature du canal : le tiers ne dégrade plus le message, il l'observe. Son carnet sur le post-quantique y construit un chiffrement à base de codes (McEliece), qui renvoie au code de Hamming du 03 ; la sécurité au sens de l'information qu'annonce le 08 (canal *wiretap*) est le pont entre les deux séries.
- [Information quantique](../../Physique/InformationQuantique/README.md) transporte l'entropie et le codage aux états quantiques.

## Ressources — tous niveaux

Les carnets citent les références au fil des constructions : Shannon, *A Mathematical Theory of Communication* (1948) et Cover–Thomas, *Elements of Information Theory* (2ᵉ éd., 2006) en [01](InformationTheory-01-Entropie-Et-Information-Mutuelle-Python.ipynb) ; El Gamal et Kim, *Lecture Notes on Network Information Theory*, copie archivée au gisement, citée page à page en [08](InformationTheory-08-Theorie-De-L-Information-Des-Reseaux-Python.ipynb) ; Shannon, *Prediction and Entropy of Printed English*, Bell System Technical Journal 30-1 (1951), p. 50-64, exemplaire archivé au gisement, dont le [01b](InformationTheory-01b-Cout-En-Bits-De-L-Anglais-Python.ipynb) cite les bornes page à page ; Berrou, Glavieux et Thitimajshima, *Near Shannon Limit Error-Correcting Coding and Decoding: Turbo-Codes*, ICC'93, pp. 1064-1070, et Berrou et Glavieux, *Near Optimum Error Correcting Coding and Decoding: Turbo-Codes*, IEEE Trans. Communications 44(10), 1996, pp. 1261-1271, exemplaires archivés au gisement, dont le [07](InformationTheory-07-Turbo-Codes-Et-Information-Extrinseque-Python.ipynb) cite les équations et les pages.

[Retour au hub](../README.md) · [Catalogue du dépôt](../../../../COURSE_CATALOG.generated.md)
