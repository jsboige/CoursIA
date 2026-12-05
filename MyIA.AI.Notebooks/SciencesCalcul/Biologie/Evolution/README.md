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
| 03 | [Evolution-03 — L'avantage du sexe : un cliquet mesuré sur une population finie](Evolution-03-Avantage-Sexe-Python.ipynb) | Un modèle de population finie — `N` génomes haploïdes de `L` locus, une mutation délétère par locus, une recombinaison à taux `r` — et le cliquet qu'il produit : dans une population asexuée, le génome le moins chargé **ne redescend jamais** (`40` clics, `0` sauvetage sur six graines), et la charge finale dépasse de `4.847` mutations la référence sans dérive (`3.000`, obtenue par la dérivation $q^\* = u/s$ puis vérifiée par une récursion déterministe de population infinie qui ne partage ni code ni tirage avec la simulation). Les opérateurs sont contrôlés avant d'être crus : le croisement est confronté à l'énumération exhaustive de ses `256` cas (écart maximal `0.0053` sur les fréquences), la sélection létale à un comptage de porteurs (aucun ne reste sur `40 000` génomes). Le contre-témoin de taille : l'écart entre les deux modes tombe de `4.748` à `0.046` mutations par génome quand `N` passe de `100` à `20 000` — l'avantage mesuré appartient à la population finie, pas au sexe en soi. La dernière section met en calcul l'argument de transfert latéral de Nick Lane : l'espérance de prélèvements vaut `L/c` sur un génome circulaire (cellule simulée contre valeur exacte, à moins de `1.11` erreur-type), donc cinq fois plus cher par gène cassé sur un génome cinq fois plus grand, et vingt-cinq fois plus par génération. | Licence avancée : les prérequis de 01, plus la sélection et l'espérance d'un tirage géométrique. Outils : numpy, matplotlib. | Les trois exercices, la section « Statut de ce que ce carnet établit » et ses « Limites ». |

La feuille suivante de la sous-série — l'équation sur un alphabet chimique, l'estimation de `K` sur un catalogue ouvert, et le prix du sexe — viendra s'ajouter ici.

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

## Installation — pratique, tous niveaux

Le carnet tourne sur le noyau `python3`, sans GPU, et il est déterministe : toutes les chaînes sont tirées avec une graine fixée, et chaque exécution rejoue les mêmes nombres. Comptez de trois à cinq minutes, dont `23,6` s pour la cellule qui calcule les indices exacts et vérifie la borne sur les `2 046` chaînes (durée de l'exécution committée ; elle varie d'une machine à l'autre).

Le carnet importe l'organe de la série ICT, `MyIA.AI.Notebooks/IIT/ICT-Series/ict/` (module `ict.assembly_index`). Il résout le chemin de deux façons — depuis le dossier du carnet (`../../../IIT/ICT-Series`) et depuis la racine du dépôt (`MyIA.AI.Notebooks/IIT/ICT-Series`) — et lève une erreur explicite sinon : lancez Jupyter depuis la racine du dépôt ou depuis le dossier du carnet.

```bash
python -m pip install jupyterlab ipykernel numpy matplotlib
jupyter lab MyIA.AI.Notebooks/SciencesCalcul/Biologie/Evolution/Evolution-01-Theorie-Assemblage-Python.ipynb
```

L'environnement commun aux sous-séries est décrit dans la section « Installation » de [Bio & Médecine](../README.md).

Le carnet 03 tourne sur le même noyau `python3`, sans GPU, et il est lui aussi déterministe : chaque population est tirée avec une graine fixée, et l'exécution committée rejoue les mêmes nombres. Ses cellules de calcul prennent une vingtaine de secondes au total (durée de l'exécution committée ; elle varie d'une machine à l'autre). Il n'importe aucun organe du dépôt — tout ce qu'il utilise est installé par la commande ci-dessus — et il se lance comme les autres :

```bash
jupyter lab MyIA.AI.Notebooks/SciencesCalcul/Biologie/Evolution/Evolution-03-Avantage-Sexe-Python.ipynb
```

## Pour aller plus loin — Recherche

**Extensions prévues.** L'équation d'assemblage sur des ensembles plus grands, avec l'étude de la dépendance à la taille d'échantillon que la section 9 signale sans la mesurer. Le passage d'un alphabet de caractères à un alphabet chimique, où les « pièces libres » ne sont plus des lettres mais des fragments de masse connue — c'est là que la théorie quitte le modèle et rencontre la mesure.

**Questions ouvertes.** Peut-on calculer l'indice exact sans énumérer, et à quelle taille la question devient-elle praticable ? La borne `2c − s − 1` peut-elle être resserrée par une structure de factorisation mieux choisie que LZ78 — et si oui, sur quelle famille cesse-t-elle d'être lâche ? Quel est l'effet du partage du pool sur des objets qui ne sont pas des chaînes, où deux morceaux peuvent s'assembler de plusieurs façons ? Et la question de fond de la feuille : quel nombre de copies faut-il observer pour distinguer une fabrique du hasard, en fonction de la taille de l'espace des objets possibles ?

**Ponts.** La série [ICT](../../../IIT/ICT-Series/README.md) porte l'organe importé ici et le pré-enregistrement qui le scelle ; l'indice d'assemblage y côtoie des mesures causales et des marches sur des réseaux booléens. La compression et la complexité algorithmique sont traitées par la série [Search](../../../Search/README.md) et par [SymbolicAI](../../../SymbolicAI/README.md) ; la borne du carnet est un exercice de théorie de l'information autant que de bio-informatique. La sous-série [Dynamiques](../Dynamiques/README.md) pose la question symétrique : ce qu'une population fait au cours du temps, là où l'assemblage mesure ce qu'une collection contient à un instant.

## Ressources — tous niveaux

- Modèle et équation : Sharma, Czégel, Lachmann, Kempes, Walker et Cronin, *Assembly theory explains and quantifies selection and evolution*, **Nature** 622:321-328 (2023), qui pose le pool indexé par contenu, l'indice, la borne de doublement et l'équation $A$. Les passages utilisés et la copie archivée sont donnés dans la section « Références » du carnet.
- Comparaison avec la complexité algorithmique : Kempes, Lachmann, Iannaccone, Fricke, Walker et Cronin, *Assembly theory and its relationship with computational complexity*, **npj Complexity** 2:27 (2025), qui donne la paire publiée et la borne LZ78 reprise ici.
- Critique : Abrahão, Hernández-Orozco, Kiani, Tegner et Zenil, *Assembly Theory is an approximation to algorithmic complexity based on LZ compression that does not explain selection or evolution*, **PLOS Complex Systems** 1(1):e0000014 (2024), dont l'argument d'approximation par schémas LZ est discuté par la section 7 du carnet, sans que le débat soit tranché.
- Entretien : Lee Cronin, *Lex Fridman Podcast* (épisode 404), dont les passages sur la mesure de la sélection et sur l'écart avec la complexité de Kolmogorov sont cités dans le carnet ; le transcript archivé et sa provenance sont donnés dans la section « Références ».
- Entretien : Fridman, L. (entretien) avec Lane, N. — épisode 318, dont l'argument du transfert latéral — un génome circulaire, un fragment de gènes contigus, un prélèvement qui doit couvrir le gène cassé — est mis en calcul par la dernière section du carnet 03 ; le transcript archivé et sa provenance sont donnés dans la section « Références » du carnet. L'entretien est cité pour l'argument qu'il énonce, non comme une source de résultats : les travaux qu'il annonce ne sont pas consultés par le carnet.
- [IIT/ICT-Series](../../../IIT/ICT-Series/README.md) : la série qui porte l'organe `ict/assembly_index.py` et son pré-enregistrement.
- [Bio & Médecine](../README.md) : présentation de la série, contrat de méthode, plis à venir.
- [Catalogue du dépôt](../../../../COURSE_CATALOG.generated.md) : inventaire exhaustif avec noyaux et statuts.

[↑ Bio & Médecine](../README.md) · [Catalogue du dépôt](../../../../COURSE_CATALOG.generated.md)
