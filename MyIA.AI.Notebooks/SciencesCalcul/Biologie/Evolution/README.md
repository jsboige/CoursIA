# Évolution — l'indice d'assemblage : ce qu'un objet coûte à construire, et ce que ses copies révèlent

[↑ Bio & Médecine](../README.md)

Un objet complexe n'est pas seulement un objet rare. Un cristal de glace peut être aussi improbable qu'une protéine, et pourtant personne n'y voit de fabrique. La théorie de l'assemblage propose une autre mesure : le nombre minimal de jonctions nécessaires pour construire l'objet à partir de pièces libres, en réutilisant les intermédiaires déjà bâtis. Ce nombre se calcule sur des chaînes, il ne dépend d'aucun modèle physique, et il a une propriété que les mesures de compression n'ont pas — il grandit avec le nombre d'étapes qu'une fabrique doit exécuter, pas avec la quantité d'information à transmettre.

Ce carnet prend la définition au sérieux et la calcule. Il construit une chaîne caractère par caractère, joint deux morceaux, et cherche le plus court programme de jonctions qui atteint l'objet visé. Il le fait de deux façons indépendantes, puis il établit ce que l'indice sépare et ce qu'il ne sépare pas : de l'entropie, du code de Huffman, d'une compression `zlib`, et d'un comptage de phrases LZ78 — dont on tire une borne démontrable, `ai ≤ 2c − s − 1`, vérifiée sur toutes les chaînes binaires de longueur au plus dix. Il termine par l'équation de la feuille fondatrice, $A = \sum_i e^{a_i}(n_i-1)/N_T$, et la joue sur deux ensembles d'objets de longueur douze : l'un tiré au hasard, l'autre fait de formes recopiées dix fois.

Le résultat qui porte la sous-série est celui-là : sur ces deux ensembles, l'indice maximal et l'indice moyen de l'ensemble sélectionné sont **plus faibles** que ceux de l'ensemble aléatoire, et l'assemblage est pourtant vingt fois plus grand. L'indice seul ne détecte pas la sélection ; l'indice combiné au nombre de copies la détecte. Et l'objet le plus contraint de l'ensemble aléatoire, celui d'indice `9`, ne contribue pas du tout — il n'apparaît qu'une fois.

Le carnet ne réimplémente pas le calcul : la série [ICT](../../../IIT/ICT-Series/README.md) porte déjà l'organe, `ict/assembly_index.py`, scellé par son pré-enregistrement (cas 20 de #8182). Le carnet l'importe, écrit en regard une recherche en largeur naïve sur des ensembles de morceaux, et les confronte. Les deux écritures doivent donner le même nombre — et le donnent sur les `510` chaînes binaires de longueur au plus huit, sans un désaccord. La copie pédagogique déclarée se limite aux mesures de comparaison : entropie de Shannon, code de Huffman, compression `zlib` et factorisation LZ78, réécrites ici pour que la borne soit vérifiable ligne à ligne.

Le carnet s'adresse à un étudiant de licence avancée qui connaît Python et les probabilités élémentaires. Aucune connaissance préalable de la théorie de l'assemblage n'est supposée : la définition est posée avant d'être calculée, et la borne est démontrée avant d'être mesurée. Aucune donnée biologique n'est lue : toutes les chaînes sont construites par le carnet.

## Comment lire ce README — Découverte

Le principe [« Choisir sa vitesse de lecture »](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture) distingue le parcours principal, les approfondissements et les prolongements de recherche.

- **Vous découvrez** : lisez Evolution-01 d'un bout à l'autre. Les sections 1 à 3 suffisent à comprendre la définition et à la voir calculer ; les sections 4 à 7 construisent la borne et la confrontent aux mesures de compression ; les sections 8 et 9 portent la thèse de la feuille, sur l'équation et sur la sélection.
- **Vous creusez un palier** : la section « Approfondissements » dit ce que chaque expérience mesure, ce qu'elle démontre et ce qu'elle laisse ouvert.
- **Vous cherchez la recherche en cours** : « Pour aller plus loin » dit ce que le modèle ne peut pas encore faire — passer d'une chaîne à une molécule, et calculer l'indice sans énumérer.

## Parcours principal — Licence avancée

| # | Notebook | Ce qu'on y apprend | Public | Pour approfondir |
|---|---|---|---|---|
| 01 | [Evolution-01 — Théorie de l'assemblage : l'indice exact, sa borne et l'équation de sélection](Evolution-01-Theorie-Assemblage-Python.ipynb) | La définition de l'indice d'assemblage calculée exactement sur des chaînes, par deux écritures indépendantes. La réutilisation du pool : `aabaa` vaut `3` et son découpage équilibré `4`, `abababab` vaut `3` contre `7` ; `abcd` atteint le majorant `n−1 = 3`. Un accord parfait des trois voies — parcours naïf, organe, solveur multiensemble — sur les `510` chaînes binaires de longueur au plus huit, et `2 046` indices exacts sur celles de longueur au plus dix, la cellule qui les calcule et vérifie la borne bouclée en `23,6` s sur l'exécution committée. Une borne démontrée par construction, `ai ≤ 2c − s − 1` : `0` violation sur `2 046` chaînes, marge nulle sur `94`, médiane `2`, maximale `5` ; et son cas extrême, la famille unarienne, où l'indice vaut exactement $k$ pour $n = 2^k$ quand la borne vaut `88` à mille vingt-quatre caractères, soit un rapport de `8,8`. Un contre-témoin d'ordre : à vingt caractères, `11111000011000011101` a un indice de `10` et la chaîne périodique de `5`, pour `840 744` états parcourus. La paire publiée `zbzbzc` / `zzzbbc`, identique pour l'entropie (`1,4591` bit), Huffman (`9` bits), `zlib` (`14` octets) et même le comptage LZ78 (`4`), et séparée par l'indice seul : `4` contre `5`. L'équation d'assemblage, vérifiée linéaire en $m$ de pente `4,034288`, égale à $e^{a}/N_T$, et nulle en $m=1$ par le facteur $n_i-1$. Deux ensembles de longueur douze : `A(S) = 968,47` contre `A(R) = 46,26` — vingt fois plus — alors que l'ensemble sélectionné a un indice maximal **plus faible** (`8` contre `9`) et un indice moyen plus faible (`6,789` contre `7,010`). | Licence avancée : Python, probabilités élémentaires, notions de compression sans prérequis (LZ78 et Huffman sont introduits). Outils : numpy, matplotlib, l'organe `ict/assembly_index.py` de la série ICT. | Les trois exercices, puis la section « Ce que le carnet n'établit pas ». |
| 04 | [Evolution-04 — De l'alphabet de caractères à l'alphabet chimique](Evolution-04-Alphabet-Chimique-Python.ipynb) | Les fragments cessent d'être des lettres : ce sont des résidus de masse connue (`G` `57`, `A` `71`, `S` `87`, `V` `99` Da), et l'indice d'assemblage est mesuré sur un alphabet pondéré. L'invariance de renommage, d'abord, comme théorème et comme témoin négatif : `0` désaccord sur `510` chaînes binaires de longueur au plus huit et `1 092` chaînes ternaires de longueur au plus six. La masse comme projection, ensuite : `4 096` séquences de longueur six tombent dans `64` masses alors que `84` compositions distinctes existent ; la classe médiane compte `60` membres, la plus peuplée `210`, avec des indices `4` pour `36` objets et `5` pour `174`. L'indice varie à l'intérieur d'une classe : étendue `2` à n = 6 (masse `384`, `26` objets, indices `3` à `5`) et `3` à n = 8 sur trois résidus (masse `512`, `70` objets, indices `3` à `6`). Trois paires d'isomères — même longueur, même composition, même masse, indices différents, tous les témoins rejoués par `validate_witness` : `AGGAGG` (`3`) contre `GGGAAG` (`5`), `SVVSVV` (`3`) contre `VVVSSV` (`5`), `ASASASAS` (`3`) contre `SSSASAAA` (`6`). Enfin la masse ne prédit pas l'indice : corrélation de rang de Spearman `−0,0010` sur les `4 096` séquences, nuage de même épaisseur à toute abscisse. | Licence avancée : Python, probabilités élémentaires. Aucun prérequis de chimie — les masses sont une convention du modèle, et l'écart avec une masse moléculaire réelle est explicité en section 7. Outils : matplotlib, l'organe `ict/assembly_index.py` de la série ICT. | Les trois exercices, puis la section 7 — ce que la feuille n'établit pas. |

La feuille suivante de la sous-série viendra s'ajouter ici.

<!-- ordre de la table : les feuilles 02 et 03 sont livrées par des PRs ouvertes ; la ligne 04 est placée à sa position finale après leur fusion. -->

## Approfondissements — Licence avancée

### Autour de 01 : une définition, deux écritures, et un juge

La définition ne dit pas comment calculer. Le carnet en donne deux écritures. La première est un parcours en largeur sur des ensembles de morceaux déjà construits : l'état est l'ensemble des pièces disponibles, chaque état engendre les jonctions possibles, et la profondeur de la première apparition de l'objet est son indice. La seconde est l'organe de la série ICT, qui cherche par approfondissement itératif avec une borne supérieure et une mémoire des échecs.

Sur `zzzbbc`, le parcours naïf visite `240` états et l'organe `70` ; sur `0010110011`, `6123` contre `949`. La différence n'est pas une optimisée cosmétique : elle vient de la borne de doublement et de l'élagage. Le carnet ne demande pas au lecteur de croire l'organe — il le confronte, sur les `510` chaînes binaires de longueur au plus huit, au parcours naïf **et** à `brute_force_ai`, un solveur multiensemble écrit dans la série : `0` désaccord, trois écritures. Les deux mesures qui varient d'une machine à l'autre sont celles de l'exécution committée : `3,1` s au total, l'objet le plus lent étant `10001100`, à `20` ms pour le parcours naïf.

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

À douze caractères : aléatoire `8`, périodique `4`, unarienne `4`. À seize : `8`, `4`, `4`. À vingt : aléatoire `10`, périodique `5`, unarienne `5`. L'indice croît avec la longueur pour la famille aléatoire et pas pour les deux autres, ce qui est attendu — mais les valeurs ne se déduisent pas les unes des autres, et le carnet le dit.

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

La dernière section construit deux ensembles d'objets binaires de longueur douze, tous deux déterministes. Le premier, `R`, est un tirage de `200` objets indépendants : `195` distincts, indice maximal `9`, indice moyen `7,010`, $A = 46,26$. Le second, `S`, est fait de vingt formes recopiées dix fois : `190` objets pour `19` distincts, indice maximal `8`, indice moyen `6,789`, $A = 968,47$.

L'ensemble sélectionné a donc la plus faible complexité objet par objet, et l'assemblage vingt fois plus grand. Aucune statistique par objet ne le voit : seul le nombre de copies le voit. Le carnet imprime aussi la contribution de l'objet le plus contraint de `R` — `010000001110`, indice `9`, une seule copie — et elle vaut `0,0000`.

Une observation du tirage mérite d'être conservée : `S` compte `19` formes et non `20`, parce que deux des vingt tirages ont coïncidé. À cette taille d'espace, le hasard produit lui aussi des répétitions, et une copie de plus n'est pas une fabrique. Ce qui distingue `S`, c'est le motif de copies, pas une répétition isolée.

### Ce que le carnet n'établit pas

L'objet étudié est une **chaîne sur un alphabet fini**, pas une molécule. Le modèle est celui du pré-enregistrement de l'organe : caractères libres, jonction par concaténation, pool partagé. Rien dans le carnet ne relie cette mesure à un spectre de masse, à une réaction chimique ou à une structure moléculaire réelle — c'est le sujet de la littérature expérimentale de la théorie, et il n'est pas traité ici.

Le calcul exact est **borné par la taille**. L'organe travaille avec un budget d'états ; le carnet rapporte honnêtement que `0` budget a été dépassé sur les `2 046` chaînes binaires de longueur au plus dix, mais l'énumération ne dit rien de ce qui se passe au-delà, et le parcours naïf sur vingt caractères visite déjà `840 744` états. Un indice exact à grande échelle est un problème ouvert d'algorithmique, que le carnet ne résout pas.

La borne `2c − s − 1` est un **majorant** et rien de plus : marge médiane `2`, maximale `5`, rapport `8,8` sur la famille unarienne. Elle ne sert pas à estimer un indice inconnu ; elle sert de garde-fou et de point d'appui pour une démonstration.

La comparaison avec les mesures de compression porte sur **une paire** et sur les `2 046` chaînes de la borne. Elle établit que l'indice n'est pas une fonction de ces mesures ; elle ne tranche pas le débat de fond sur la relation asymptotique entre indice d'assemblage et complexité algorithmique, que la littérature discute et que le carnet ne fait qu'instruire sur un cas.

Les deux ensembles sont **simulés**, et leur comparaison est un modèle de la thèse de la feuille, pas une expérience de sélection. Le carnet le dit : la mesure dépend du décompte des copies, donc de l'échantillonnage, et un échantillon plus petit ou plus grand déplacerait les valeurs sans changer la conclusion qualitative.

Enfin, le carnet ne lit **aucune donnée biologique** : ni génome, ni protéine, ni spectre. L'organe et la feuille fournissent le formalisme, le carnet les calculs, et les objets étudiés sont construits par le carnet.

Ses exercices ouvrent trois pistes : la borne LZ78 sur un alphabet de trois lettres, l'indice quand le pool ne partage rien — où l'indice rejoint une longueur de description —, et la construction d'un ensemble sélectionné dont l'indice maximal reste plus faible que celui d'un ensemble aléatoire.

### Autour de 04 : l'invariance, et le témoin négatif qu'elle fixe

Le carnet 04 garde l'indice de la première feuille et change la nature des pièces : les symboles ne sont plus des lettres mais des résidus de masse connue — `G` à `57` Da, `A` à `71`, `S` à `87`, `V` à `99`, des daltons entiers pris comme convention du modèle. Donner une masse à un symbole ne change rien à l'algorithme, qui ne teste que l'égalité : renommer l'alphabet préserve l'indice et transporte les témoins. C'est un théorème, démontré dans le carnet.

La vérification qui suit n'établit donc pas le théorème — elle contrôle que l'organe le respecte, et elle vaut par ce qu'elle fixe : un **témoin négatif**. Sur les `510` chaînes binaires de longueur au plus huit et les `1 092` chaînes ternaires de longueur au plus six, l'indice calculé sur l'alphabet renommé et l'indice calculé sur l'alphabet d'origine ne désaccordent jamais. Une évolution future de l'organe qui introduirait une dépendance au symbole lui-même — un ordre imposé sur l'alphabet, par exemple — tomberait au premier désaccord, là où les tests unitaires de l'organe, écrits sur des mots imposés, ne verraient rien : c'est ce que le carnet écrit. La borne est explicite : $n \le 8$ en binaire, $n \le 6$ en ternaire ; le théorème, lui, n'en a pas.

### Autour de 04 : la masse est une projection, et l'ordre reste

Ce que la masse ajoute n'est pas dans l'indice mais à côté : une seconde description du même objet, plus grossière. À longueur fixée sur quatre résidus, le nombre de masses distinctes croît moins vite que le nombre de séquences : `31` masses à $n = 4$ pour `256` séquences, `46` à $n = 5$ pour `1 024`, `64` à $n = 6$ pour `4 096`. La comparaison qui compte est celle des **compositions** : `84` compositions à $n = 6$, soit `C(9, 3)`, se répartissent sur `64` masses, et chaque collision rassemble sous une même valeur deux familles entières d'isomères.

Si la masse suffisait à décrire l'objet, l'indice serait constant sur une classe. Il ne l'est pas. Sur la classe la plus peuplée de $n = 6$ (masse `470`, `210` membres), l'indice ne prend que deux valeurs : `4` pour `36` objets, `5` pour `174` — la masse contraint fortement, sans fixer. L'étendue maximale vaut `2` à $n = 6$ (masse `384`, `26` objets, indices `3` à `5`) et `3` à $n = 8$ sur trois résidus (masse `512`, `70` objets, indices `3` à `6`), et les témoins des deux extrêmes passent `validate_witness`.

Le contre-témoin serre encore : trois paires de même longueur, même composition et même masse, dont seul l'ordre des fragments distingue les membres — `AGGAGG` (indice `3`) contre `GGGAAG` (`5`) à la masse `370`, `SVVSVV` (`3`) contre `VVVSSV` (`5`) à `570`, `ASASASAS` (`3`) contre `SSSASAAA` (`6`) à `632`. Sur l'ensemble des `4 096` séquences de longueur six, le `rho` de Spearman entre la masse et l'indice vaut `−0,0010` : la masse ne classe pas les objets par difficulté d'assemblage. La formulation compte — la masse n'est pas inutile, elle contraint ; elle ne **détermine pas** l'objet.

### Ce que le carnet 04 n'établit pas

La masse sommée n'est pas une masse moléculaire : la table additionne des masses de résidus, et une chaîne de $n$ résidus pèse cette somme plus une molécule d'eau, soit un écart constant d'environ `18` Da — non mesuré dans le carnet, et sans effet sur les classes. Écrire « masse `470` » comme une masse lue au spectromètre serait faux.

L'alphabet chimique n'est pas modélisé : aucune réaction n'est simulée, ni énergétique, ni barrière d'activation, ni réseau métabolique. Les fragments sont des pièces que l'on colle, comme les lettres l'étaient ; ce que le carnet teste est la théorie de l'assemblage sur un alphabet pondéré, pas une chimie.

Les vérifications sont bornées : invariance contrôlée exhaustivement jusqu'à $n = 8$ en binaire et $n = 6$ en ternaire, classes et isomères explorés jusqu'à $n = 8$ sur trois résidus et $n = 6$ sur quatre. Rien n'est extrapolé à des longueurs de protéines réelles.

Rien n'est dit de l'abondance : le carnet énumère des objets possibles, pas ceux qui existent dans une cellule, et la question de la sélection — celle des feuilles 02 et 03 — n'y est pas reprise. L'isomérie y est combinatoire : des permutations de symboles, sans stéréochimie ni ramification, et la feuille ne prétend pas que ce sont des isomères au sens du chimiste. Enfin, aucune publication n'est citée : les mesures sont produites par l'organe du dépôt sur des objets générés.

Ses exercices ouvrent trois pistes : l'effet de deux fragments de plus (`L` à `113`, `T` à `119`) sur le nombre de classes à la longueur quatre, l'étendue maximale à la longueur cinq sur `GASV` comparée à celle mesurée en section 4, et une troisième paire d'isomères de la masse `370` absente de la section 5, dont les deux membres diffèrent d'indice.

## Installation — pratique, tous niveaux

Le carnet tourne sur le noyau `python3`, sans GPU, et il est déterministe : toutes les chaînes sont tirées avec une graine fixée, et chaque exécution rejoue les mêmes nombres. Comptez de trois à cinq minutes, dont `23,6` s pour la cellule qui calcule les indices exacts et vérifie la borne sur les `2 046` chaînes (durée de l'exécution committée ; elle varie d'une machine à l'autre).

Le carnet importe l'organe de la série ICT, `MyIA.AI.Notebooks/IIT/ICT-Series/ict/` (module `ict.assembly_index`). Il résout le chemin de deux façons — depuis le dossier du carnet (`../../../IIT/ICT-Series`) et depuis la racine du dépôt (`MyIA.AI.Notebooks/IIT/ICT-Series`) — et lève une erreur explicite sinon : lancez Jupyter depuis la racine du dépôt ou depuis le dossier du carnet.

```bash
python -m pip install jupyterlab ipykernel numpy matplotlib
jupyter lab MyIA.AI.Notebooks/SciencesCalcul/Biologie/Evolution/Evolution-01-Theorie-Assemblage-Python.ipynb
```

L'environnement commun aux sous-séries est décrit dans la section « Installation » de [Bio & Médecine](../README.md).

Le carnet 04 tourne sur le même noyau `python3`, sans GPU, et il est déterministe : la table des masses est fixe et toutes les énumérations sont exhaustives, donc deux exécutions donnent les mêmes nombres. Comptez environ `71` s, dont `66,65` s pour la cellule qui explore la classe la plus peuplée et la classe d'étendue maximale (durée de l'exécution committée ; elle varie d'une machine à l'autre). Il importe le même organe, `ict.assembly_index`, résolu depuis le dossier du carnet comme depuis la racine du dépôt.

```bash
jupyter lab MyIA.AI.Notebooks/SciencesCalcul/Biologie/Evolution/Evolution-04-Alphabet-Chimique-Python.ipynb
```

## Pour aller plus loin — Recherche

**Extensions prévues.** L'équation d'assemblage sur des ensembles plus grands, avec l'étude de la dépendance à la taille d'échantillon que la section 9 signale sans la mesurer.

**Questions ouvertes.** Peut-on calculer l'indice exact sans énumérer, et à quelle taille la question devient-elle praticable ? La borne `2c − s − 1` peut-elle être resserrée par une structure de factorisation mieux choisie que LZ78 — et si oui, sur quelle famille cesse-t-elle d'être lâche ? Quel est l'effet du partage du pool sur des objets qui ne sont pas des chaînes, où deux morceaux peuvent s'assembler de plusieurs façons ? Et la question de fond de la feuille : quel nombre de copies faut-il observer pour distinguer une fabrique du hasard, en fonction de la taille de l'espace des objets possibles ?

**Ponts.** La série [ICT](../../../IIT/ICT-Series/README.md) porte l'organe importé ici et le pré-enregistrement qui le scelle ; l'indice d'assemblage y côtoie des mesures causales et des marches sur des réseaux booléens. La compression et la complexité algorithmique sont traitées par la série [Search](../../../Search/README.md) et par [SymbolicAI](../../../SymbolicAI/README.md) ; la borne du carnet est un exercice de théorie de l'information autant que de bio-informatique. La sous-série [Dynamiques](../Dynamiques/README.md) pose la question symétrique : ce qu'une population fait au cours du temps, là où l'assemblage mesure ce qu'une collection contient à un instant.

## Ressources — tous niveaux

- Modèle et équation : Sharma, Czégel, Lachmann, Kempes, Walker et Cronin, *Assembly theory explains and quantifies selection and evolution*, **Nature** 622:321-328 (2023), qui pose le pool indexé par contenu, l'indice, la borne de doublement et l'équation $A$. Les passages utilisés et la copie archivée sont donnés dans la section « Références » du carnet.
- Comparaison avec la complexité algorithmique : Kempes, Lachmann, Iannaccone, Fricke, Walker et Cronin, *Assembly theory and its relationship with computational complexity*, **npj Complexity** 2:27 (2025), qui donne la paire publiée et la borne LZ78 reprise ici.
- Critique : Abrahão, Hernández-Orozco, Kiani, Tegner et Zenil, *Assembly Theory is an approximation to algorithmic complexity based on LZ compression that does not explain selection or evolution*, **PLOS Complex Systems** 1(1):e0000014 (2024), dont l'argument d'approximation par schémas LZ est discuté par la section 7 du carnet, sans que le débat soit tranché.
- Entretien : Lee Cronin, *Lex Fridman Podcast* (épisode 404), dont les passages sur la mesure de la sélection et sur l'écart avec la complexité de Kolmogorov sont cités dans le carnet ; le transcript archivé et sa provenance sont donnés dans la section « Références ».
- [IIT/ICT-Series](../../../IIT/ICT-Series/README.md) : la série qui porte l'organe `ict/assembly_index.py` et son pré-enregistrement.
- [Bio & Médecine](../README.md) : présentation de la série, contrat de méthode, plis à venir.
- [Catalogue du dépôt](../../../../COURSE_CATALOG.generated.md) : inventaire exhaustif avec noyaux et statuts.

[↑ Bio & Médecine](../README.md) · [Catalogue du dépôt](../../../../COURSE_CATALOG.generated.md)
