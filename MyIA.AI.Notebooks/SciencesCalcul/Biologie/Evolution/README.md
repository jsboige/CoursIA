# Évolution — l'indice d'assemblage : ce qu'un objet coûte à construire, et ce que ses copies révèlent

[↑ Bio & Médecine](../README.md)

Un objet complexe n'est pas seulement un objet rare. Un cristal de glace peut être aussi improbable qu'une protéine, et pourtant personne n'y voit de fabrique. La théorie de l'assemblage propose une autre mesure : le nombre minimal de jonctions nécessaires pour construire l'objet à partir de pièces libres, en réutilisant les intermédiaires déjà bâtis. Ce nombre se calcule sur des chaînes, il ne dépend d'aucun modèle physique, et il a une propriété que les mesures de compression n'ont pas — il grandit avec le nombre d'étapes qu'une fabrique doit exécuter, pas avec la quantité d'information à transmettre.

Ce carnet prend la définition au sérieux et la calcule. Il construit une chaîne caractère par caractère, joint deux morceaux, et cherche le plus court programme de jonctions qui atteint l'objet visé. Il le fait de deux façons indépendantes, puis il établit ce que l'indice sépare et ce qu'il ne sépare pas : de l'entropie, du code de Huffman, d'une compression `zlib`, et d'un comptage de phrases LZ78 — dont on tire une borne démontrable, `ai ≤ 2c − s − 1`, vérifiée sur toutes les chaînes binaires de longueur au plus dix. Il joue ensuite l'équation de la feuille fondatrice, $A = \sum_i e^{a_i}(n_i-1)/N_T$, sur deux ensembles d'objets de longueur douze : l'un tiré au hasard, l'autre fait de formes recopiées dix fois. Une dernière section retourne la question — non plus ce qu'un objet coûte à construire, mais ce qu'il rend constructible une fois assemblé : l'horizon d'un objet, compté en tours de jonctions parallèles, croît avec son indice en moyenne, sans en être une fonction.

Le résultat qui porte la sous-série est celui-là : sur ces deux ensembles, l'indice maximal et l'indice moyen de l'ensemble sélectionné sont **plus faibles** que ceux de l'ensemble aléatoire, et l'assemblage est pourtant vingt fois plus grand. L'indice seul ne détecte pas la sélection ; l'indice combiné au nombre de copies la détecte. Et l'objet le plus contraint de l'ensemble aléatoire, celui d'indice `9`, ne contribue pas du tout — il n'apparaît qu'une fois.

Une seconde feuille prend cette mesure à l'échelle et pose la question qui manque à la première : quelle valeur $A$ produit un échantillonnage **sans aucune sélection** ? Elle démontre cette espérance neutre, la vérifie deux fois de façon indépendante — énumération exhaustive d'un modèle à trois types, Monte Carlo sur cinq couples d'échantillon et de catalogue —, puis elle montre que la taille du recensement déplace $A$ d'un facteur dix et la taille de l'échantillon d'un facteur cinq, sans qu'aucune sélection n'agisse. Ce qui en sort est un mode d'emploi négatif : $A$ brut ne se compare pas entre deux échantillons, et « $A$ élevé » n'est pas « sélection ».

Le carnet ne réimplémente pas le calcul : la série [ICT](../../../IIT/ICT-Series/README.md) porte déjà l'organe, `ict/assembly_index.py`, scellé par son pré-enregistrement (cas 20 de #8182). Le carnet l'importe, écrit en regard une recherche en largeur naïve sur des ensembles de morceaux, et les confronte. Les deux écritures doivent donner le même nombre — et le donnent sur les `510` chaînes binaires de longueur au plus huit, sans un désaccord. La copie pédagogique déclarée se limite aux mesures de comparaison : entropie de Shannon, code de Huffman, compression `zlib` et factorisation LZ78, réécrites ici pour que la borne soit vérifiable ligne à ligne.

Le carnet s'adresse à un étudiant de licence avancée qui connaît Python et les probabilités élémentaires. Aucune connaissance préalable de la théorie de l'assemblage n'est supposée : la définition est posée avant d'être calculée, et la borne est démontrée avant d'être mesurée. Aucune donnée biologique n'est lue : toutes les chaînes sont construites par le carnet.

## Comment lire ce README — Découverte

Le principe [« Choisir sa vitesse de lecture »](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture) distingue le parcours principal, les approfondissements et les prolongements de recherche.

- **Vous découvrez** : lisez Evolution-01 d'un bout à l'autre. Les sections 1 à 3 suffisent à comprendre la définition et à la voir calculer ; les sections 4 à 7 construisent la borne et la confrontent aux mesures de compression ; les sections 8 et 9 portent la thèse de la feuille, sur l'équation et sur la sélection ; la section 10 demande ce qu'un objet assemblé rend constructible à son tour. Evolution-02 prend la suite sans rien redémontrer de l'indice : elle demande ce que vaut l'équation quand **rien** n'est sélectionné, puis elle mesure les trois artefacts qui font varier le résultat sans sélection aucune.
- **Vous creusez un palier** : la section « Approfondissements » dit ce que chaque expérience mesure, ce qu'elle démontre et ce qu'elle laisse ouvert.
- **Vous cherchez la recherche en cours** : « Pour aller plus loin » dit ce que le modèle ne peut pas encore faire — passer d'une chaîne à une molécule, calculer l'indice sans énumérer, et définir un horizon qui ne dépende pas du témoin choisi.

## Parcours principal — Licence avancée

| # | Notebook | Ce qu'on y apprend | Public | Pour approfondir |
|---|---|---|---|---|
| 01 | [Evolution-01 — Théorie de l'assemblage : l'indice exact, sa borne et l'équation de sélection](Evolution-01-Theorie-Assemblage-Python.ipynb) | La définition de l'indice d'assemblage calculée exactement sur des chaînes, par deux écritures indépendantes. La réutilisation du pool : `aabaa` vaut `3` et son découpage équilibré `4`, `abababab` vaut `3` contre `7` ; `abcd` atteint le majorant `n−1 = 3`. Un accord parfait des trois voies — parcours naïf, organe, solveur multiensemble — sur les `510` chaînes binaires de longueur au plus huit, et `2 046` indices exacts sur celles de longueur au plus dix. Une borne démontrée par construction, `ai ≤ 2c − s − 1` : `0` violation sur `2 046` chaînes, marge nulle sur `94`, médiane `2`, maximale `5` ; et son cas extrême, la famille unarienne, où l'indice vaut exactement $k$ pour $n = 2^k$ quand la borne vaut `88` à mille vingt-quatre caractères, soit un rapport de `8,8`. Un contre-témoin d'ordre : à vingt caractères, `11111000011000011101` a un indice de `10` et la chaîne périodique de `5`, pour `840 744` états parcourus. La paire publiée `zbzbzc` / `zzzbbc`, identique pour l'entropie (`1,4591` bit), Huffman (`9` bits), `zlib` (`14` octets) et même le comptage LZ78 (`4`), et séparée par l'indice seul : `4` contre `5`. L'équation d'assemblage, vérifiée linéaire en $m$ de pente `4,034288`, égale à $e^{a}/N_T$, et nulle en $m=1$ par le facteur $n_i-1$. Deux ensembles de longueur douze : `A(S) = 968,47` contre `A(R) = 46,26` — vingt fois plus — alors que l'ensemble sélectionné a un indice maximal **plus faible** (`8` contre `9`) et un indice moyen plus faible (`6,789` contre `7,010`). Une dernière mesure, la section 10 : l'**horizon combinatoire** d'un objet, c'est-à-dire le nombre d'objets inédits qu'apporte le deuxième tour de jonctions parallèles depuis le pool que laisse son témoin — `31` pour la chaîne unaire de seize caractères et `595` pour la chaîne périodique, de même indice `4` (au coût de deux jonctions séquentielles : `16` et `131`) ; sur `254` chaînes binaires, l'horizon croît avec l'indice en moyenne (ρ = `0,94`) sans en être une fonction. | Licence avancée : Python, probabilités élémentaires, notions de compression sans prérequis (LZ78 et Huffman sont introduits). Outils : numpy, matplotlib, l'organe `ict/assembly_index.py` de la série ICT. | Les trois exercices, puis la section « Ce que le carnet n'établit pas ». |
| 02 | [Evolution-02 — L'équation de sélection à l'échelle : espérance, recensement, artefacts](Evolution-02-Equation-Selection-Echelle-Python.ipynb) | L'espérance de $A$ sous un tirage **neutre**, démontrée par linéarité de l'espérance — sans hypothèse d'indépendance sur les copies, qui forment un multinomial — puis vérifiée deux fois de façon indépendante : énumération exhaustive des `729` tirages d'un modèle à trois types (écart à la formule `3,6 × 10⁻¹⁵`) et Monte Carlo sur cinq couples $(N_T, K)$ de l'univers des `1024` chaînes de longueur `10` (écart maximal `1,11` erreur-type). Le piège de la somme, mesuré sur le même échantillon : `41,84` en sommant sur les objets présents, `−2458,55` en sommant sur tout le catalogue, et l'écart `2500,40` vaut exactement $\frac{1}{N_T}\sum_{\text{absents}} e^{a_i}$ sur `840` types absents. Trois artefacts qui déplacent $A$ sans aucune sélection : la taille du catalogue (`525,58` à $K = 16$, `54,08` à $K = 1024$ — rapport mesuré `9,72` contre `10,09` prédit, à `1,41` erreur-type, la totalité du facteur 10 étant expliquée par les copies excédentaires, `184` contre `18,2`) ; la taille de l'échantillon (identité exacte $A(M) = A_0\,N_0/(N_0+M)$, vérifiée à `0,00 × 10⁰` près, facteur `5` pour `800` objets neufs ajoutés à `200`) ; et le **signe** du test apparié, où un biais qui favorise les objets d'indice faible fait **baisser** $A$ sous la dérive (`0,094` de victoires parmi les comparaisons non nulles à $\beta = -0,2$, $N_T = 500$), là où favoriser les objets coûteux le fait monter (`0,981` à $\beta = +0,3$). L'étalonnage à $\beta = 0$ tient : `0,480` à `0,505`, aucun écart au-delà de `1,26` erreur-type binomiale. | Licence avancée : les prérequis de 01, plus l'espérance et le tirage multinomial. Outils : numpy, matplotlib, l'organe `ict/assembly_index.py` de la série ICT. | Les trois exercices, la section « Statut de ce que ce carnet établit » et ses « Limites ». |
| 03 Python | [Evolution-03 — L'avantage du sexe : un cliquet mesuré sur une population finie](Evolution-03-Avantage-Sexe-Python.ipynb) · [jumeau Rust](Evolution-03-Avantage-Sexe-Rust.ipynb) | Le modèle de population finie, les contrôles d'opérateurs, les régimes asexué et recombinant, la récursion déterministe et le calcul simplifié des prélèvements circulaires. Sur six graines, le cliquet asexué cumule `40` clics sans sauvetage : la charge moyenne finale (`7.847`) dépasse de `4.847` la référence sans dérive (`3.000`). Quand `N` passe de `100` à `20 000`, l'écart entre les régimes se resserre de `4.748` à `0.046`; à `N = 20 000`, la simulation asexuée reste à au plus `0.046` de la récursion exacte aux générations mesurées. Pour le calcul des prélèvements, les six mesures restent à `1.11` erreur-type au plus de `L/c`. Ces résultats sont ceux des paramètres et graines du carnet Python ; ils ne sont pas transférés au jumeau C#. | Licence avancée : Python, sélection et espérance d'un tirage géométrique. Outils : numpy, matplotlib. | Les trois exercices, la section « Statut de ce que ce carnet établit » et ses « Limites ». |
| 03 C# | [Evolution-03 — version C#](Evolution-03-Avantage-Sexe-CSharp.ipynb) | Port pédagogique BCL exécuté sur .NET 10. Les contrôles du croisement et de la sélection concordent avec leurs témoins (`256` cas, écart maximal `0.0072` ; `0/40000` porteurs après sélection létale). Sur quatre graines, le cliquet asexué totalise `17` clics sans sauvetage ; les charges finales moyennes sous `r = 0`, `0.1`, `0.5`, `1` sont `5.590`, `5.027`, `4.180`, `4.004`. L'écart entre régimes aux tailles `64`, `128`, `256`, `512` vaut `1.586`, `2.129`, `1.126`, `0.297` : diminution globale, non monotone. Pour les prélèvements circulaires, six moyennes Monte Carlo restent à `1.33` erreur-type au plus de `L/c`. Ces sorties C# utilisent `System.Random` et ne sont pas les mesures du carnet Python. | Licence avancée : notions de fonctions, tableaux et probabilités discrètes. Outils : C# BCL, noyau `.net-csharp`. | Les trois exercices laissés en stubs et la section « En résumé — et limites ». |
| 04 | [Evolution-04 — De l'alphabet de caractères à l'alphabet chimique](Evolution-04-Alphabet-Chimique-Python.ipynb) | Les fragments cessent d'être des lettres : ce sont des résidus de masse connue (`G` `57`, `A` `71`, `S` `87`, `V` `99` Da), et l'indice d'assemblage est mesuré sur un alphabet pondéré. L'invariance de renommage, d'abord, comme théorème et comme témoin négatif : `0` désaccord sur `510` chaînes binaires de longueur au plus huit et `1 092` chaînes ternaires de longueur au plus six. La masse comme projection, ensuite : `4 096` séquences de longueur six tombent dans `64` masses alors que `84` compositions distinctes existent ; la classe médiane compte `60` membres, la plus peuplée `210`, avec des indices `4` pour `36` objets et `5` pour `174`. L'indice varie à l'intérieur d'une classe : étendue `2` à n = 6 (masse `384`, `26` objets, indices `3` à `5`) et `3` à n = 8 sur trois résidus (masse `512`, `70` objets, indices `3` à `6`). Trois paires d'isomères — même longueur, même composition, même masse, indices différents, tous les témoins rejoués par `validate_witness` : `AGGAGG` (`3`) contre `GGGAAG` (`5`), `SVVSVV` (`3`) contre `VVVSSV` (`5`), `ASASASAS` (`3`) contre `SSSASAAA` (`6`). Enfin la masse ne prédit pas l'indice : corrélation de rang de Spearman `−0,0010` sur les `4 096` séquences, nuage de même épaisseur à toute abscisse. | Licence avancée : Python, probabilités élémentaires. Aucun prérequis de chimie — les masses sont une convention du modèle, et l'écart avec une masse moléculaire réelle est explicité en section 7. Outils : matplotlib, l'organe `ict/assembly_index.py` de la série ICT. | Les trois exercices, puis la section 7 — ce que la feuille n'établit pas. |

## Approfondissements — Licence avancée

### Autour de 01 : une définition, deux écritures, et un juge

La définition ne dit pas comment calculer. Le carnet en donne deux écritures. La première est un parcours en largeur sur des ensembles de morceaux déjà construits : l'état est l'ensemble des pièces disponibles, chaque état engendre les jonctions possibles, et la profondeur de la première apparition de l'objet est son indice. La seconde est l'organe de la série ICT, qui cherche par approfondissement itératif avec une borne supérieure et une mémoire des échecs.

Sur `zzzbbc`, le parcours naïf visite `240` états et l'organe `70` ; sur `0010110011`, `6123` contre `949`. La différence n'est pas une optimisée cosmétique : elle vient de la borne de doublement et de l'élagage. Le carnet ne demande pas au lecteur de croire l'organe — il le confronte, sur les `510` chaînes binaires de longueur au plus huit, au parcours naïf **et** à `brute_force_ai`, un solveur multiensemble écrit dans la série : `0` désaccord, trois écritures. La durée totale et l'objet le plus lent pour le parcours naïf varient d'une machine à l'autre : le carnet les imprime à chaque exécution, et ce README ne les recopie pas.

Le carnet imprime aussi les bornes inférieure et supérieure de l'organe. Elles ne coïncident pas toujours : pour `abcd`, `2` et `3` ; pour `zzzbbc`, `3` et `5`. Seule la valeur exacte est confrontée.

### Autour de 01 : ce que le pool partage, et ce que le découpage perd

L'indice n'est pas une longueur de description : deux constructions du même objet peuvent différer d'un facteur deux selon qu'elles partagent leurs intermédiaires. Le carnet mesure l'écart sur trois objets.

`aabaa` vaut `3` : `aa`, puis `aab`, puis `aabaa` — le `aa` est payé une fois. Le découpage équilibré, qui coupe au milieu et reconstruit chaque moitié indépendamment, en coûte `4`. `abababab` vaut `3` (`ab`, `abab`, `abababab`) et son découpage `7` : chaque moitié reconstruit à l'identique ce que l'autre possède déjà. À l'inverse, `abcd` vaut `3`, soit exactement `n − 1` : quatre caractères tous distincts ne s'assemblent que par accumulation, et aucun partage n'est possible.

C'est cette différence entre partage et répétition qui rend l'indice utile — et c'est aussi ce qui le rend coûteux à calculer.

### Autour de 01 : une borne qui se démontre

Le carnet ne se contente pas de vérifier une borne sur des exemples : il la démontre, puis il la mesure.

La démonstration tient en deux temps. Une factorisation LZ78 découpe l'objet en `c` phrases, dont `s` d'une seule lettre. Chaque phrase non triviale est de la forme *amorce + lettre*, où l'amorce est une phrase déjà écrite : elle coûte une jonction. Les `c − s` phrases non triviales coûtent donc `c − s` jonctions. Il reste à mettre bout à bout `c` phrases, de gauche à droite, ce qui coûte `c − 1` jonctions. La construction terminée, l'indice — qui est le minimum sur toutes les constructions — ne peut pas dépasser $2c - s - 1$.

La mesure suit, sur les `2 046` chaînes binaires de longueur au plus dix : `0` violation. La borne est parfois exacte — `94` objets sur `2 046` ont une marge nulle, dont `0`, `000`, `000001`, `0000010010` et `0000010011` —, mais elle ne **sait** pas qu'elle l'est : elle donne la même valeur à marge nulle et à marge grande. La marge médiane vaut `2`, la maximale `5` : `101101101` a un indice de `4` pour une borne de `9`.

Le carnet écrit la conclusion sans détour : **une borne n'est pas un estimateur**. Une famille entière le montre.

### Autour de 01 : la famille unarienne, l'écart le plus large

Sur `a` répété $n = 2^k$ fois, l'indice vaut exactement $k$ — doubler, c'est une jonction, et il n'y a pas mieux. La borne de doublement est exacte elle aussi. La borne LZ78, non : elle vaut `2` pour `n = 2`, puis `4`, `6`, `10`, `14`, `20`, `30`, `44`, `62`, `88` — et à $n = 1024$, l'indice vaut `10` quand la borne vaut `88`, soit un rapport de `8,8`.

La lecture est directe : LZ78 compte des phrases nouvelles, qui se multiplient sur un objet presque entièrement redondant, alors que l'indice d'assemblage n'y voit qu'une suite de doublements. La borne reste vraie — elle est simplement sans portée sur cette famille. C'est le cas extrême de l'avertissement de la section précédente.

### Autour de 01 : l'indice n'est pas l'ordre

Un objet régulier peut être plus « ordonné » et plus complexe à construire qu'un objet tiré au hasard, et l'inverse aussi. Le carnet prend trois familles de même longueur — aléatoire semée, périodique, unarienne — et mesure.

Pour la chaîne montrée à chaque longueur : à douze caractères, aléatoire `8`, périodique `4`, unarienne `4` ; à seize, `8`, `4`, `4` ; à vingt, `10`, `5`, `5`. Les trois chaînes aléatoires sont les préfixes d'un même tirage. Des tirages indépendants donnent la dispersion : de `5` à `8` sur quarante chaînes de douze caractères (moyenne `6,95`), `8` ou `9` sur dix chaînes de seize (moyenne `8,60`). Tous dépassent le `4` de la chaîne périodique.

Le prix se lit dans la colonne des états : `9 812` pour l'aléatoire de douze caractères, `6 309` pour celui de seize — moins, parce que la chaîne tirée est plus facile —, et `840 744` pour celui de vingt. Un algorithme exact ne passe pas à l'échelle par la seule force.

### Autour de 01 : la paire publiée, et ce qu'elle sépare vraiment

La feuille fondatrice donne deux objets de même longueur et de même composition, qui n'ont pourtant pas le même indice : `zbzbzc` et `zzzbbc`. Le carnet la reprend et mesure chaque colonne.

Les quatre premières sont identiques : même longueur `6`, même composition (trois `z`, deux `b`, un `c`), même entropie de Shannon `1,4591` bit, même longueur de code de Huffman `9` bits, même longueur compressée par `zlib` `14` octets. La colonne des phrases LZ78 ne les sépare pas non plus : `4` pour l'une comme pour l'autre. Seule la dernière diffère : `4` contre `5`.

Une nuance est écrite dans le carnet, et elle compte : la borne de la section 4 vaut `5` pour **les deux** objets, donc elle ne les sépare pas non plus. La paire n'établit donc pas que l'indice échappe à toute mesure de compression au sens large — elle établit qu'il n'est pas une fonction de l'entropie, du code optimal, de `zlib`, ni du comptage LZ78.

### Autour de 01 : l'équation, et le facteur qui annule les objets uniques

L'équation de la feuille est $A = \sum_i e^{a_i}(n_i - 1)/N_T$, où $a_i$ est l'indice de l'objet $i$, $n_i$ son nombre de copies, et $N_T$ le nombre total d'objets de l'ensemble. Le carnet la joue sur un ensemble de `100` objets tirés au hasard, dont l'un — `0010110011`, indice `6` — est copié $m$ fois.

Le résultat est une droite : `0,0000` en $m=1$, `4,0343` en $m=2$, `36,3086` en $m=10$, `399,3945` en $m=100$. La pente mesurée vaut `4,034288`, exactement $e^6/100$. Les autres objets, présents une seule fois, ne contribuent pas : le carnet peut leur attribuer un indice fictif de `0` sans fausser le résultat, ce qui est une démonstration du facteur $n_i - 1$ plutôt qu'une commodité.

Ce facteur porte la thèse : un objet isolé ne pèse rien, quel que soit son indice. Pour qu'une fabrique se voie, il faut au moins deux copies — et c'est exactement ce que la feuille dit des objets « one-off » produits au hasard.

### Autour de 01 : deux ensembles, et le sens inverse de ce qu'on attend

La section 9 construit deux ensembles d'objets binaires de longueur douze, tous deux déterministes. Le premier, `R`, est un tirage de `200` objets indépendants : `195` distincts, indice maximal `9`, indice moyen `7,010`, $A = 46,26$. Le second, `S`, est fait de vingt formes recopiées dix fois : `190` objets pour `19` distincts, indice maximal `8`, indice moyen `6,789`, $A = 968,47$.

L'ensemble sélectionné a donc la plus faible complexité objet par objet, et l'assemblage vingt fois plus grand. Aucune statistique par objet ne le voit : seul le nombre de copies le voit. Le carnet imprime aussi la contribution de l'objet le plus contraint de `R` — `010000001110`, indice `9`, une seule copie — et elle vaut `0,0000`.

Une observation du tirage mérite d'être conservée : `S` compte `19` formes et non `20`, parce que deux des vingt tirages ont coïncidé. À cette taille d'espace, le hasard produit lui aussi des répétitions, et une copie de plus n'est pas une fabrique. Ce qui distingue `S`, c'est le motif de copies, pas une répétition isolée.

### Autour de 01 : ce qu'un objet assemblé rend constructible

Les sections qui précèdent traitent un objet comme un coût. La section 10 le traite comme un point de départ : une fois $x$ construit, le pool contient son alphabet et les pièces de son témoin, et d'autres objets deviennent constructibles en un ou deux **tours de jonctions parallèles**, où tous les couples disponibles sont joints à la fois. Le carnet appelle **horizon** le nombre d'objets inédits qu'apporte chaque tour, et le calcule sur cinq objets de longueur seize, depuis le témoin que rend l'organe — rejoué par `validate_witness`, et de longueur égale à l'indice.

À indice égal, les horizons divergent : la chaîne unaire et la chaîne périodique valent `4` toutes deux, et rendent `11` puis `31` objets au premier et au second tour pour l'une, `26` puis `595` pour l'autre. La raison est combinatoire : chaque tour a pour plafond le nombre de couples ordonnés qui mettent en jeu une pièce née au tour précédent, soit le carré du pool — et la concaténation de chaînes unaires ne tient pas compte de l'ordre. Pour la chaîne aléatoire, le pool passe de `10` à `94` puis `6 515` pièces en deux tours ; pour la chaîne unaire, de `5` à `16` puis `47`.

L'unité compte. Un objet du second tour peut demander trois jonctions faites l'une après l'autre ; le carnet refait donc le calcul au **coût de jonctions séquentielles**. À deux jonctions exactement, les chaînes unaire et périodique ouvrent `16` et `131` objets : le rapport passe de `19,19` en tours à `8,19` (`5,81` en comptant au plus deux jonctions). Il ne dépasse dix qu'en tours de jonctions parallèles.

Le contrôle porte sur les `254` chaînes binaires de longueur au plus sept. L'horizon croît avec l'indice en moyenne (ρ de Spearman `0,94` à un tour, `0,93` à deux), mais les plages d'indices voisins se recouvrent de l'indice `1` à l'indice `4` : à l'indice `3`, l'horizon à deux tours va de `10` à `504`. Et il dépend du témoin : le parcours en largeur de la section 1 rend lui aussi un témoin minimal, et il laisse le même pool dans `122` cas sur `254` seulement, le même horizon à deux tours dans `134` — l'écart relatif atteint `42 %` (`0111111` : `553` contre `961`).

### Ce que le carnet n'établit pas

L'objet étudié est une **chaîne sur un alphabet fini**, pas une molécule. Le modèle est celui du pré-enregistrement de l'organe : caractères libres, jonction par concaténation, pool partagé. Rien dans le carnet ne relie cette mesure à un spectre de masse, à une réaction chimique ou à une structure moléculaire réelle — c'est le sujet de la littérature expérimentale de la théorie, et il n'est pas traité ici.

Le calcul exact est **borné par la taille**. L'organe travaille avec un budget d'états ; le carnet rapporte honnêtement que `0` budget a été dépassé sur les `2 046` chaînes binaires de longueur au plus dix, mais l'énumération ne dit rien de ce qui se passe au-delà, et le parcours naïf sur vingt caractères visite déjà `840 744` états. Un indice exact à grande échelle est un problème ouvert d'algorithmique, que le carnet ne résout pas.

La borne `2c − s − 1` est un **majorant** et rien de plus : marge médiane `2`, maximale `5`, rapport `8,8` sur la famille unarienne. Elle ne sert pas à estimer un indice inconnu ; elle sert de garde-fou et de point d'appui pour une démonstration.

La comparaison avec les mesures de compression porte sur **une paire** et sur les `2 046` chaînes de la borne. Elle établit que l'indice n'est pas une fonction de ces mesures ; elle ne tranche pas le débat de fond sur la relation asymptotique entre indice d'assemblage et complexité algorithmique, que la littérature discute et que le carnet ne fait qu'instruire sur un cas.

Les deux ensembles sont **simulés**, et leur comparaison est un modèle de la thèse de la feuille, pas une expérience de sélection. Le carnet le dit : la mesure dépend du décompte des copies, donc de l'échantillonnage, et un échantillon plus petit ou plus grand déplacerait les valeurs sans changer la conclusion qualitative.

L'**horizon** de la section 10 est celui d'un témoin, pas d'un objet. L'indice d'un objet est unique ; le témoin minimal ne l'est pas, et deux témoins rendent deux horizons à deux tours de jonctions parallèles dans `120` cas sur `254`. Une grandeur qui ne dépendrait que de l'objet demanderait de balayer tous les témoins minimaux. L'horizon compte en outre des possibles — ce qui devient constructible — et non des objets construits ou sélectionnés : il ne mesure pas la sélection. Il s'arrête à deux tours ; le troisième n'a qu'un plafond. Enfin, la phrase de l'exposé qui motive la section (« The future is bigger than the past in assembly theory », Sara Walker, *Theories of Everything*, 2024) est un dire d'antenne horodaté, lu dans une piste de sous-titres sans étiquette de locuteur : le carnet lui emprunte une question, pas un résultat.

Enfin, le carnet ne lit **aucune donnée biologique** : ni génome, ni protéine, ni spectre. L'organe et la feuille fournissent le formalisme, le carnet les calculs, et les objets étudiés sont construits par le carnet.

Ses exercices ouvrent trois pistes : la borne LZ78 sur un alphabet de trois lettres, l'indice quand le pool ne partage rien — où l'indice rejoint une longueur de description —, et la construction d'un ensemble sélectionné dont l'indice maximal reste plus faible que celui d'un ensemble aléatoire.

### Autour de 02 : l'espérance neutre, et pourquoi elle est exacte

La question que 01 laisse ouverte est celle de la référence : $A$ vaut `968,47` sur un ensemble et `46,26` sur un autre, mais quelle valeur produirait un tirage **sans aucune fabrique** ? La feuille répond en écrivant $A$ comme une différence de deux moyennes — la moyenne de $e^{a}$ sur les copies, moins une correction d'un $e^{a_i}$ par type présent, divisée par $N_T$ — puis en prenant l'espérance de chaque terme séparément. Le premier ne demande que $\mathbb{E}[c_i] = N_T/K$ ; le second, que la probabilité qu'un type soit présent, $1 - (1-1/K)^{N_T}$. D'où

$$\mathbb{E}[A] = \overline{e^{a}}\;\frac{N_T - \mathbb{E}[K_{\text{obs}}]}{N_T},\qquad \mathbb{E}[K_{\text{obs}}] = K\left(1 - \left(1 - \tfrac{1}{K}\right)^{N_T}\right).$$

L'argument ne suppose **aucune** indépendance entre les copies : la linéarité de l'espérance ne demande que des espérances marginales, et la dépendance multinomiale n'affecte que la variance, pas la moyenne. C'est pourquoi l'égalité est exacte et non approchée.

La vérification est double et indépendante. Sur un modèle de trois types et $N_T = 6$, les `729` tirages possibles sont énumérés **tous** : la moyenne vaut `12,600057`, la formule donne la même valeur à `3,6 × 10⁻¹⁵` près. Sur l'univers réel, cinq couples $(N_T, K)$ vont de `200` copies dans `64` types à `2000` copies dans `1024` types : l'écart maximal à la formule vaut `1,11` erreur-type, pour cinq accords sur cinq. Les deux limites se lisent dans la formule et se voient dans les mesures : quand $N_T \gg K$, $A$ tend vers $\overline{e^{a}}$ — `582,54` sur l'univers complet — ; quand $K \gg N_T$, presque chaque objet est unique et $A$ tend vers zéro.

### Autour de 02 : le piège de la somme

L'équation somme sur les objets **présents** : $N$ est le nombre d'objets uniques de l'ensemble, pas le nombre de types du catalogue. La traduction spontanée — une boucle sur le dictionnaire d'indices, avec un compteur de copies qui vaut zéro pour un type absent — fait entrer chaque absent avec $n_i = 0$, et chacun soustrait alors $e^{a_i}/N_T$.

Le carnet mesure l'écart sur un même échantillon de `200` copies tirées dans les `1024` types : `41,8441` avec la somme juste, `−2458,5533` avec la somme sur le catalogue. L'écart, `2500,3974`, vérifie l'identité $\Delta = \frac{1}{N_T}\sum_{\text{absents}} e^{a_i}$ à `10⁻⁹` près sur les `840` types absents. Ce n'est donc pas une petite correction : c'est soixante fois la valeur correcte, de signe opposé, et de la même forme. Le modèle jouet donne la version lisible du même mécanisme : biais de `−1,017` sur une espérance de `12,600057`, soit 8 % — un biais qui suit exactement $-(K - \mathbb{E}[K_{\text{obs}}])\,\overline{e^{a}}/N_T$.

### Autour de 02 : la confusion de recensement

$K$ n'est pas une propriété de l'échantillon : c'est une propriété de **l'instrument** qui l'a caractérisé. Un spectromètre qui résout mal regroupe des objets distincts sous un même type ; une méthode plus fine les sépare. Le catalogue change de taille, et $A$ avec lui.

Le carnet balaie $K$ de `16` à `1024` à échantillon fixe ($N_T = 200$, `200` tirages par point) : $A$ passe de `525,58` à `54,08`. Le rapport mesuré `9,72` (erreur-type `0,26`) s'écarte de `10,09` prédit de `1,41` erreur-type, et le rapport `64/1024` vaut `7,47` pour `7,61` prédit, à `0,74` erreur-type. Toute la variation est donc attribuable au modèle neutre. La lecture en est limpide dans la dernière colonne du tableau : à $K = 16$, un échantillon de `200` copies n'observe que `16` types, soit `184` copies excédentaires ; à $K = 1024$, il en observe `181,8`, soit `18,2` copies excédentaires — et `184/18,2 = 10,09`, exactement le rapport des $A$ prédits. La formule n'a pas d'autre contenu que ce rapport.

### Autour de 02 : le test apparié, et le signe de l'effet

Comparer deux échantillons à $K$ et $N_T$ égaux ne dit toujours pas si la différence est de la sélection. La feuille construit donc un test apparié : à chaque répétition, deux échantillons de même taille sont tirés, l'un biaisé par des poids $e^{\beta a_i}$, l'autre uniforme ; on compte les victoires **parmi les comparaisons non nulles**, les ex æquo étant comptés à part.

À $\beta = 0$, les deux échantillons suivent la même loi et la probabilité conditionnelle doit valoir `0,5`. Elle vaut `0,481`, `0,491`, `0,505`, `0,480` pour $N_T = 50, 100, 200, 500$ — des écarts de `−1,10`, `−0,57`, `+0,32`, `−1,26` erreur-type : l'étalonnage tient, le test ne fabrique pas d'effet. Le résultat qui compte est ailleurs : le **signe** dépend de ce qui est sélectionné. Un biais qui favorise les objets à indice faible fait baisser $A$ sous la dérive — `0,094` de victoires à $N_T = 500$ — aussi sûrement qu'un biais qui favorise les objets coûteux le fait monter (`0,981` au même point). « $A$ élevé = sélection » n'est donc pas une règle, et un processus de sélection réelle peut passer pour de la dérive si l'on ne regarde que la valeur.

Deux précautions sont écrites dans le carnet. Les ex æquo dominent aux petits échantillons : à $N_T = 50$ et $\beta = 0$, `15,4 %` des répétitions donnent $A = 0$ des deux côtés, et la fréquence brute de victoires vaut `0,407` contre `0,481` en conditionnel — confondre les deux est l'erreur naturelle du test. Et la puissance dépend vite de $N_T$ : à $N_T = 50$, le même $\beta = +0,3$ ne donne que `0,592`. Un test apparié sur de petits échantillons ne prouvera pas l'absence d'effet ; il ne pourra pas le voir.

### Autour de 02 : l'artefact de taille d'échantillon

Le troisième artefact tient en une ligne. Ajouter $M$ objets **neufs**, chacun en un seul exemplaire, ne change pas le numérateur — leur contribution $e^{a_i}(1-1)$ est nulle — et ne change que le dénominateur, de $N_0$ à $N_0 + M$. Donc $A(M) = A_0\,N_0/(N_0+M)$, exactement, pour tout $M$.

Le carnet le vérifie sur une base de `200` copies ($A_0 = 39,020934$, `185` types) en ajoutant `50`, `100`, `200`, `400` et `800` types libres pris parmi les `839` absents : l'écart à l'identité vaut `0,00 × 10⁰` aux cinq points, et $A$ tombe à `7,80419` — divisé par `5` — sans qu'aucune sélection n'ait agi. Élargir une collecte, ou filtrer les singletons pour « nettoyer » ses données, produit exactement ce déplacement. Les deux gestes sont légitimes ; les conclusions tirées d'un changement de $A$ ne le sont pas.

### Ce que le carnet 02 n'établit pas

Le catalogue y est **fermé et connu** : les `1024` chaînes de longueur dix sont énumérables, ce qui rend $K$ et $N_T$ mesurables. Un échantillon réel vient d'un catalogue ouvert, et la formule n'y donne alors qu'une espérance conditionnelle à un $K$ qui reste une hypothèse. C'est la raison pour laquelle le carnet qualifie de « neutre » le seul tirage **uniforme** : un processus sans sélection peut parfaitement produire certains objets plus souvent que d'autres, par abondance des précurseurs ou par cinétique, et le modèle ne le représente pas.

Le modèle de sélection est à **un paramètre** ($e^{\beta a_i}$) : il capture la direction de l'effet, pas sa mécanique, qui est chemin-dépendante. Les objets sont des **chaînes**, où une jonction est une concaténation — rien ne se transporte à des molécules sans un modèle de réactions. Enfin toutes les valeurs viennent d'un germe unique (`20261204`) : ce qui est robuste est la structure — l'identité de dilution, la forme de l'espérance, le signe de l'effet selon $\beta$ — et les rapports individuels (`9,72`, `7,47`) varieraient d'un germe à l'autre dans la limite de leur erreur-type.

### Autour de 03 : le cliquet, et ce qui le rend visible

Le carnet 03 change de sujet : il quitte l'assemblage et prend une population. Le modèle est minimal — `N` génomes haploïdes de `L` locus, un booléen par locus, une mutation délétère par locus, une fitness $(1-s)^k$ — et il est construit pour rendre visible un mécanisme qu'il est difficile de voir autrement : dans une population asexuée, le génome le moins chargé ne redescend jamais.

La mesure est un compteur, pas une impression. Sur six populations asexuées distinctes, la charge du meilleur génome ne descend à aucun moment : `40` clics au total, `0` sauvetage. La charge moyenne finale vaut `7.847`, contre une référence sans dérive de `3.000` mutations par génome — soit un écart de `4.847` que le seul hasard n'explique pas.

Cette référence n'est pas une convention : elle est obtenue deux fois, par deux voies qui ne partagent ni code ni tirage. D'abord par la dérivation $q^\* = u/s$, qui donne `L u / s = 3.000` mutations par génome. Ensuite par une récursion déterministe sur la distribution de la charge, qui recalcule la même valeur à la génération `300`. Les deux voies coïncident à `0.000` près.

Le cliquet ne se comprend qu'avec son contre-témoin : dès qu'une fraction `r` de la descendance est recombinée, le sauvetage apparaît. À `r = 0.1`, la charge moyenne tombe à `5.070` et le compte des sauvetages atteint `84` ; à `r = 1`, la charge vaut `3.098` et le cliquet a presque disparu — `180` sauvetages pour `182` clics.

Les opérateurs sont contrôlés avant d'être crus. Le croisement est confronté à l'énumération exhaustive de ses `256` cas — seize couples de parents, seize masques de locus — et les fréquences exactes et simulées divergent au plus de `0.0053`, sous le seuil de lecture de `0.0100`. La sélection est confrontée à un comptage : sur une population de `40 000` génomes où `30 000` portent une mutation, la sélection létale (`s = 1`) ne laisse aucun porteur, et la sélection neutre (`s = 0`) en laisse `29 957`.

### Autour de 03 : l'avantage du sexe, et ce qui le fait disparaître

La question que le carnet pose au cliquet est simple : l'avantage mesuré est-il celui du sexe, ou celui de la petite population ? La réponse est mesurée, pas affirmée. L'écart entre le mode asexué et le mode recombinant vaut `4.748` mutations par génome à `N = 100` ; il ne vaut plus que `0.046` à `N = 20 000`. La population a été multipliée par deux cents, l'écart par cent. Le cliquet tient donc à la taille de la population, pas à l'absence de sexe en soi.

La dernière section met en calcul un second argument, celui de Nick Lane sur le transfert latéral. Sur un génome circulaire de `L` gènes, un gène cassé dont la position est inconnue, et un prélèvement aléatoire d'un fragment de `c` gènes contigus, la probabilité de tomber sur le bon morceau vaut `c / L` et l'espérance du nombre de prélèvements vaut `L / c`. La simulation et la valeur exacte coïncident à moins de `1.11` erreur-type. Un génome cinq fois plus grand coûte alors cinq fois plus de prélèvements par gène cassé — rapports mesurés `4.96`, `5.04` et `4.97` selon la taille du fragment — et, à taux de mutation par gène égal, il casse cinq fois plus de gènes par génération : vingt-cinq fois plus de prélèvements par génération.

### Ce que le carnet 03 n'établit pas

Le carnet 03 est un carnet de modèle, et son résultat vaut ce que vaut le modèle.

Le cliquet qu'il mesure est **construit** : dans le mode asexué du carnet, rien ne répare jamais une mutation — ni recombinaison, ni mutation inverse. La fitness est multiplicative et sans épistasie, une seule classe de mutations, toutes délétères, pas de structure spatiale. Les paramètres `L`, `N`, `u` et `s` sont choisis pour que le contraste soit net en trois cents générations, et rien dans le carnet ne les relie à des valeurs mesurées. La section 5 le dit d'ailleurs : la taille de la population change la réponse.

Le carnet ne conclut donc pas que le sexe l'emporte. Il mesure que, **dans son modèle**, la recombinaison l'emporte toujours — et il le mesure sans jamais payer le coût du sexe, qui y est gratuit. L'argument « le sexe doit compenser un coût » n'est pas dans le carnet.

La dernière section n'est pas non plus un résultat de biologie : elle met en forme un argument oral, sous trois hypothèses explicites — génome circulaire, position du gène cassé inconnue, environnement contenant une copie intacte. Le facteur vingt-cinq par génération est une conséquence de cet argument à taux de mutation par gène égal, pas une mesure. Les deux articles que l'entretien annonce ne sont pas ouverts, et le carnet ne leur attribue rien.

Enfin, aucune donnée biologique n'est lue : ni génome, ni protéine, ni séquence. Le modèle des sections 1 à 5 est écrit pour le carnet, et son vocabulaire — charge, clic, sauvetage, meilleur génome — lui appartient.

Ses exercices ouvrent trois pistes : la date des clics — à quelles générations la charge du meilleur génome monte-t-elle, et les intervalles s'allongent-ils —, la distribution des `16` enfants possibles d'un croisement, et l'espérance de réparation sur un génome **linéaire**, où un gène proche d'un bout est couvert par moins de départs qu'un gène du milieu.
### Autour de 04 : l'invariance, et le témoin négatif qu'elle fixe

Le carnet 04 garde l'indice de la première feuille et change la nature des pièces : les symboles ne sont plus des lettres mais des résidus de masse connue — `G` à `57` Da, `A` à `71`, `S` à `87`, `V` à `99`, des daltons entiers pris comme convention du modèle. Donner une masse à un symbole ne change rien à l'algorithme, qui ne teste que l'égalité : renommer l'alphabet préserve l'indice et transporte les témoins. C'est un théorème, démontré dans le carnet.

La vérification qui suit n'établit donc pas le théorème — elle contrôle que l'organe le respecte, et elle vaut par ce qu'elle fixe : un **témoin négatif**. Sur les `510` chaînes binaires de longueur au plus huit et les `1 092` chaînes ternaires de longueur au plus six, l'indice calculé sur l'alphabet renommé et l'indice calculé sur l'alphabet d'origine ne désaccordent jamais. Une évolution future de l'organe qui introduirait une dépendance au symbole lui-même — un ordre imposé sur l'alphabet, par exemple — tomberait au premier désaccord, là où les tests unitaires de l'organe, écrits sur des mots imposés, ne verraient rien : c'est ce que le carnet écrit. La borne est explicite : $n \le 8$ en binaire, $n \le 6$ en ternaire ; le théorème, lui, n'en a pas.

### Autour de 04 : la masse est une projection, et l'ordre reste

Ce que la masse ajoute n'est pas dans l'indice mais à côté : une seconde description du même objet, plus grossière. À longueur fixée sur quatre résidus, le nombre de masses distinctes croît moins vite que le nombre de séquences : `31` masses à $n = 4$ pour `256` séquences, `46` à $n = 5$ pour `1 024`, `64` à $n = 6$ pour `4 096`. La comparaison qui compte est celle des **compositions** : `84` compositions à $n = 6$, soit `C(9, 3)`, se répartissent sur `64` masses, et chaque collision rassemble sous une même valeur deux familles entières d'isomères.

Si la masse suffisait à décrire l'objet, l'indice serait constant sur une classe. Il ne l'est pas. Sur la classe la plus peuplée de $n = 6$ (masse `470`, `210` membres), l'indice ne prend que deux valeurs : `4` pour `36` objets, `5` pour `174` — la masse ne fixe pas l'indice. L'étendue maximale vaut `2` à $n = 6$ (masse `384`, `26` objets, indices `3` à `5`) et `3` à $n = 8$ sur trois résidus (masse `512`, `70` objets, indices `3` à `6`), et les témoins des deux extrêmes passent `validate_witness`.

Le contre-témoin serre encore : trois paires de même longueur, même composition et même masse, dont seul l'ordre des fragments distingue les membres — `AGGAGG` (indice `3`) contre `GGGAAG` (`5`) à la masse `370`, `SVVSVV` (`3`) contre `VVVSSV` (`5`) à `570`, `ASASASAS` (`3`) contre `SSSASAAA` (`6`) à `632`. Sur l'ensemble des `4 096` séquences de longueur six, le `rho` de Spearman entre la masse et l'indice vaut `−0,0010` : la masse ne classe pas les objets par difficulté d'assemblage. La formulation compte — la masse n'est pas inutile ; elle ne **détermine pas** l'objet.

### Ce que le carnet 04 n'établit pas

La masse sommée n'est pas une masse moléculaire : la table additionne des masses de résidus, et une chaîne de $n$ résidus pèse cette somme plus une molécule d'eau, soit un écart constant d'environ `18` Da — non mesuré dans le carnet, et sans effet sur les classes. Écrire « masse `470` » comme une masse lue au spectromètre serait faux.

L'alphabet chimique n'est pas modélisé : aucune réaction n'est simulée, ni énergétique, ni barrière d'activation, ni réseau métabolique. Les fragments sont des pièces que l'on colle, comme les lettres l'étaient ; ce que le carnet teste est la théorie de l'assemblage sur un alphabet pondéré, pas une chimie.

Les vérifications sont bornées : invariance contrôlée exhaustivement jusqu'à $n = 8$ en binaire et $n = 6$ en ternaire, classes et isomères explorés jusqu'à $n = 8$ sur trois résidus et $n = 6$ sur quatre. Rien n'est extrapolé à des longueurs de protéines réelles.

Rien n'est dit de l'abondance : le carnet énumère des objets possibles, pas ceux qui existent dans une cellule, et la question de la sélection — celle des feuilles 02 et 03 — n'y est pas reprise. L'isomérie y est combinatoire : des permutations de symboles, sans stéréochimie ni ramification, et la feuille ne prétend pas que ce sont des isomères au sens du chimiste. Enfin, aucune publication n'est citée : les mesures sont produites par l'organe du dépôt sur des objets générés.

Ses exercices ouvrent trois pistes : l'effet de deux fragments de plus (`L` à `113`, `T` à `119`) sur le nombre de classes à la longueur quatre, l'étendue maximale à la longueur cinq sur `GASV` comparée à celle mesurée en section 4, et une troisième paire d'isomères de la masse `370` absente de la section 5, dont les deux membres diffèrent d'indice.

## Installation — pratique, tous niveaux

Les deux carnets tournent sur le noyau `python3`, sans GPU, et ils sont déterministes : toutes les chaînes sont tirées avec une graine fixée, et chaque exécution rejoue les mêmes nombres. Comptez de deux à quatre minutes pour Evolution-01, selon la machine — l'essentiel passe dans le calcul des `2 046` indices exacts, la vérification de la borne et le contre-témoin d'ordre à vingt caractères — et `23,1` s pour Evolution-02, dont l'essentiel passe dans le calcul des `1024` indices (durée de l'exécution committée de ce carnet ; elle varie d'une machine à l'autre).

Les carnets importent l'organe de la série ICT, `MyIA.AI.Notebooks/IIT/ICT-Series/ict/` (module `ict.assembly_index`). Ils résolvent le chemin de deux façons — depuis le dossier du carnet (`../../../IIT/ICT-Series`) et depuis la racine du dépôt (`MyIA.AI.Notebooks/IIT/ICT-Series`) — et lèvent une erreur explicite sinon : lancez Jupyter depuis la racine du dépôt ou depuis le dossier du carnet.

```bash
python -m pip install jupyterlab ipykernel numpy matplotlib
jupyter lab MyIA.AI.Notebooks/SciencesCalcul/Biologie/Evolution/Evolution-01-Theorie-Assemblage-Python.ipynb
jupyter lab MyIA.AI.Notebooks/SciencesCalcul/Biologie/Evolution/Evolution-02-Equation-Selection-Echelle-Python.ipynb
```

L'environnement commun aux sous-séries est décrit dans la section « Installation » de [Bio & Médecine](../README.md).

Le carnet 03 tourne sur le même noyau `python3`, sans GPU, et il est lui aussi déterministe : chaque population est tirée avec une graine fixée, et l'exécution committée rejoue les mêmes nombres. Ses cellules de calcul prennent une vingtaine de secondes au total (durée de l'exécution committée ; elle varie d'une machine à l'autre). Il n'importe aucun organe du dépôt — tout ce qu'il utilise est installé par la commande ci-dessus — et il se lance comme les autres :

Le carnet 04 tourne sur le même noyau `python3`, sans GPU, et il est déterministe : la table des masses est fixe et toutes les énumérations sont exhaustives, donc deux exécutions donnent les mêmes nombres. Comptez environ `71` s, dont `66,65` s pour la cellule qui explore la classe la plus peuplée et la classe d'étendue maximale (durée de l'exécution committée ; elle varie d'une machine à l'autre). Il importe le même organe, `ict.assembly_index`, résolu depuis le dossier du carnet comme depuis la racine du dépôt.

```bash
jupyter lab MyIA.AI.Notebooks/SciencesCalcul/Biologie/Evolution/Evolution-03-Avantage-Sexe-Python.ipynb
jupyter lab MyIA.AI.Notebooks/SciencesCalcul/Biologie/Evolution/Evolution-04-Alphabet-Chimique-Python.ipynb
```

## Pour aller plus loin — Recherche

**Extensions prévues.** La dépendance à la taille d'échantillon, que 01 signale sans la mesurer, est mesurée par 02 — ainsi que celle à la taille du recensement. Le passage d'un alphabet de caractères à un alphabet chimique est livré par 04 : la masse y est une projection du même objet, et le carnet mesure ce qu'elle laisse indéterminé. Ce qui reste ouvert est l'estimation de $K$ sur un catalogue **ouvert**, où l'on ne sait jamais combien de types existent.

**Questions ouvertes.** Peut-on calculer l'indice exact sans énumérer, et à quelle taille la question devient-elle praticable ? La borne `2c − s − 1` peut-elle être resserrée par une structure de factorisation mieux choisie que LZ78 — et si oui, sur quelle famille cesse-t-elle d'être lâche ? Quel est l'effet du partage du pool sur des objets qui ne sont pas des chaînes, où deux morceaux peuvent s'assembler de plusieurs façons ? Et la question de fond de la feuille : quel nombre de copies faut-il observer pour distinguer une fabrique du hasard, en fonction de la taille de l'espace des objets possibles ?

**Ponts.** La série [ICT](../../../IIT/ICT-Series/README.md) porte l'organe importé ici et le pré-enregistrement qui le scelle ; l'indice d'assemblage y côtoie des mesures causales et des marches sur des réseaux booléens. La compression et la complexité algorithmique sont traitées par la série [Search](../../../Search/README.md) et par [SymbolicAI](../../../SymbolicAI/README.md) ; la borne du carnet est un exercice de théorie de l'information autant que de bio-informatique. La sous-série [Dynamiques](../Dynamiques/README.md) pose la question symétrique : ce qu'une population fait au cours du temps, là où l'assemblage mesure ce qu'une collection contient à un instant.

## Ressources — tous niveaux

- Modèle et équation : Sharma, Czégel, Lachmann, Kempes, Walker et Cronin, *Assembly theory explains and quantifies selection and evolution*, **Nature** 622:321-328 (2023), qui pose le pool indexé par contenu, l'indice, la borne de doublement et l'équation $A$. Les passages utilisés et la copie archivée sont donnés dans la section « Références » du carnet.
- Comparaison avec la complexité algorithmique : Kempes, Lachmann, Iannaccone, Fricke, Walker et Cronin, *Assembly theory and its relationship with computational complexity*, **npj Complexity** 2:27 (2025), qui donne la paire publiée et compare l'indice d'assemblage à la compression LZW sur un caractère répété.
- Critique : Abrahão, Hernández-Orozco, Kiani, Tegner et Zenil, *Assembly Theory is an approximation to algorithmic complexity based on LZ compression that does not explain selection or evolution*, **PLOS Complex Systems** 1(1):e0000014 (2024), dont l'argument d'approximation par schémas LZ est discuté par la section 7 du carnet, sans que le débat soit tranché.
- Entretien : Lee Cronin, *Lex Fridman Podcast* (épisode 404), dont les passages sur la mesure de la sélection et sur l'écart avec la complexité de Kolmogorov sont cités dans le carnet ; le transcript archivé et sa provenance sont donnés dans la section « Références ».
- Entretien : Fridman, L. (entretien) avec Lane, N. — épisode 318, dont l'argument du transfert latéral — un génome circulaire, un fragment de gènes contigus, un prélèvement qui doit couvrir le gène cassé — est mis en calcul par la dernière section du carnet 03 ; le transcript archivé et sa provenance sont donnés dans la section « Références » du carnet. L'entretien est cité pour l'argument qu'il énonce, non comme une source de résultats : les travaux qu'il annonce ne sont pas consultés par le carnet.
- [IIT/ICT-Series](../../../IIT/ICT-Series/README.md) : la série qui porte l'organe `ict/assembly_index.py` et son pré-enregistrement.
- [Bio & Médecine](../README.md) : présentation de la série, contrat de méthode, plis à venir.
- [Catalogue du dépôt](../../../../COURSE_CATALOG.generated.md) : inventaire exhaustif avec noyaux et statuts.

[↑ Bio & Médecine](../README.md) · [Catalogue du dépôt](../../../../COURSE_CATALOG.generated.md)
