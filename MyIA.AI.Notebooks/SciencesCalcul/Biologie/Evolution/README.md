# Évolution — ce que coûte un objet et ce que révèlent ses copies

[↑ Biologie](../README.md) · [Dynamiques](../Dynamiques/README.md) · [Séquences](../Sequences/README.md) · [Calculs de la série ICT](../../../IIT/ICT-Series/README.md)

Vous disposez des lettres `a` et `b`. À chaque tour, vous pouvez joindre deux morceaux déjà disponibles et garder le résultat pour la suite. Combien de tours vous faut-il pour écrire `aabaa` ?

Construisez `aa`, ajoutez-lui un `b`, puis ressortez le premier `aa` et placez-le à la fin de `aab`. Trois jonctions ont suffi. Deux auraient été impossibles, car même en doublant la longueur à chaque tour on n'aurait obtenu que quatre lettres. Vous venez de trouver **l'indice d'assemblage** du mot et de prouver que votre construction est optimale.

Imaginez maintenant une boîte pleine de mots. Vous voulez savoir si certaines formes y ont été privilégiées. Faut-il regarder le mot le plus difficile à construire, compter les exemplaires de chaque mot ou comparer la boîte à ce que donnerait un tirage au hasard ? Le passage de l'objet à la collection change la question. Il oblige à préciser ce que l'on a compté et ce que le hasard pouvait déjà produire.

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture). Pour suivre le fil de l'assemblage, lisez 01 et 02 puis retrouvez les mots pondérés de 04. Pour étudier directement l'évolution d'une population finie, vous pouvez entrer par 03. Les expériences utilisent des chaînes et des populations synthétiques. Les résultats s'interprètent dans les hypothèses que chaque carnet rend explicites.

## Parcours principal — Licence avancée

| # | Notebook | Ce qu'on y apprend | Public | Pour approfondir |
|---|---|---|---|---|
| 01 | [Théorie de l'assemblage](Evolution-01-Theorie-Assemblage-Python.ipynb) | Chercher une construction minimale, en contrôler les étapes et comparer son coût à plusieurs mesures de compression, puis compter les objets qu'elle rend constructibles. | Licence, Python et recherche sur graphe | [Démontrer une borne](#une-borne-constructive) · [Compter les possibles](#ce-quun-objet-assemblé-rend-constructible) |
| 02 | [L'équation de sélection à l'échelle](Evolution-02-Equation-Selection-Echelle-Python.ipynb) | Construire une référence neutre et mesurer comment le recensement des types modifie le résultat. | Licence avancée, espérance et échantillonnage | [Retrouver les objets absents](#autour-de-02--les-objets-absents) |
| 03 | L'avantage du sexe dans une population finie en [Python](Evolution-03-Avantage-Sexe-Python.ipynb), en [C#](Evolution-03-Avantage-Sexe-CSharp.ipynb) ou en [Rust](Evolution-03-Avantage-Sexe-Rust.ipynb) | Distinguer une propriété imposée par les règles du modèle d'un effet mesuré sur plusieurs tirages. | Licence avancée, processus aléatoires | [Comprendre le cliquet](#autour-de-03--le-cliquet-et-la-taille-de-la-population) |
| 04 | [De l'alphabet de caractères à l'alphabet chimique](Evolution-04-Alphabet-Chimique-Python.ipynb) | Démontrer ce que conserve un changement de noms et observer ce que perd une somme de poids. | Licence, combinatoire et statistiques descriptives | [Comparer des mots de même poids](#autour-de-04--changer-les-noms-ou-additionner-les-poids) |

## Approfondissements — Licence avancée

### Autour de 01 — La valeur d'un morceau déjà construit

Une coupe au milieu de `aabaa` peut conduire à construire séparément deux fragments qui ont une partie commune. Le calcul de l'indice conserve tous les morceaux déjà produits. Un état de la recherche est donc un ensemble de morceaux disponibles. Une jonction fait passer à un nouvel ensemble.

Sur les petits exemples, un parcours en largeur donne directement le nombre minimal d'étapes. Le [module de calcul partagé avec ICT](../../../IIT/ICT-Series/ict/assembly_index.py) utilise aussi des bornes pour éviter une partie de l'exploration. Pour `0010110011`, le carnet rapporte 6 123 états visités par le parcours simple, contre 949 pour le module. Trois recherches concordent sur les 510 mots binaires non vides de longueur au plus huit.

Distinguez le rôle des contrôles. Rejouer les jonctions avec `validate_witness` vérifie que la construction proposée atteint le mot visé. Il reste à exclure l'existence d'une construction plus courte. Le premier exemple de ce README y parvient par la longueur maximale atteignable. Dans les cas plus difficiles, le coût de la recherche exacte devient lui-même un résultat à examiner.

### Une borne constructive

La factorisation LZ78 fournit une liste de phrases. Supposons qu'elle en compte $c$, dont $s$ réduites à une lettre. Dans la convention du carnet, chaque phrase nouvelle de longueur supérieure à un prolonge une phrase connue par une lettre. On peut donc préparer ces phrases en au plus $c-s$ jonctions. Il faut encore $c-1$ jonctions pour mettre les phrases bout à bout. Puisque l'indice est le plus petit coût possible, on obtient

$$a\leq 2c-s-1.$$

Le carnet contrôle cette inégalité sur les 2 046 mots binaires non vides de longueur au plus dix. L'argument de construction explique pourquoi elle vaut au-delà de ces essais. Il n'indique pas si la borne est proche du minimum.

Prenez un mot constitué de 1 024 fois la même lettre. Dix doublements suffisent et, par l'argument de longueur, il en faut au moins dix. La borne issue de LZ78 vaut 88. La différence vient de la possibilité de joindre un morceau à lui-même plutôt que de l'allonger d'une lettre à chaque fois.

### Deux mots que plusieurs mesures confondent

| Mot | Entropie par lettre en bits | Longueur de Huffman en bits | Taille avec `zlib` en octets | Phrases LZ78 | Indice d'assemblage |
|---|---:|---:|---:|---:|---:|
| `zbzbzc` | 1,4591 | 9 | 14 | 4 | 4 |
| `zzzbbc` | 1,4591 | 9 | 14 | 4 | 5 |

Les deux mots ont la même composition. Dans le premier, le fragment `bz` se répète et peut être réutilisé. Ce contre-exemple établit que les quatre résumés du tableau ne suffisent pas à déterminer l'indice. La relation générale entre assemblage et complexité algorithmique demande un argument plus large.

### Ce qu'un objet assemblé rend constructible

La dernière section du premier carnet retourne la question. Une fois un mot construit, les morceaux de sa construction restent disponibles. Combien de nouveaux mots deviennent alors accessibles ? Partez des lettres et des pièces d'une construction minimale, puis joignez à chaque **tour** tous les couples disponibles à la fois. Le carnet appelle **horizon** le nombre d'objets nouveaux qu'apporte un tour.

| Mot de seize lettres | Indice d'assemblage | Premier tour | Deuxième tour |
|---|---:|---:|---:|
| La même lettre seize fois | 4 | 11 | 31 |
| Deux lettres qui alternent | 4 | 26 | 595 |

Les deux mots ont le même indice et des horizons très différents : au second tour, le rapport est d'environ 19. Un tour n'est pourtant pas une jonction. Un objet du second tour peut en demander trois, faites l'une après l'autre. En comptant les objets qui coûtent exactement deux jonctions, on en trouve 16 et 131, soit un rapport d'environ 8.

Sur les 254 mots binaires non vides de longueur au plus sept, l'horizon croît avec l'indice en moyenne sans en être une fonction : à l'indice 3, il va de 10 à 504 objets au second tour. Il dépend aussi de la construction retenue. Les deux constructions minimales que calcule le carnet donnent le même horizon au second tour pour 134 mots sur 254 seulement ; pour `0111111`, elles donnent 553 et 961 objets. L'horizon compte des possibles. Il ne dit pas lesquels seront construits ni sélectionnés.

### De l'objet à la collection

Pour un type d'objet $i$, notez $a_i$ son indice et $n_i$ son nombre d'exemplaires. La mesure d'assemblage d'une collection de $N_T$ objets est

$$A=N_T^{-1}\sum_{n_i>0} e^{a_i}(n_i-1).$$

Le facteur $n_i-1$ annule la contribution de tout objet présent une seule fois. Dans la collection aléatoire du carnet, le mot le plus coûteux a un indice de 9 et ne contribue donc en rien à la somme. Dans l'autre collection, on a délibérément répété des formes moins coûteuses.

| Collection simulée de mots de longueur douze | Exemplaires | Types distincts | Indice maximal | Indice moyen rapporté | Mesure $A$ |
|---|---:|---:|---:|---:|---:|
| Tirages aléatoires | 200 | 195 | 9 | 7,010 | 46,26 |
| Formes répétées | 190 | 19 | 8 | 6,789 | 968,47 |

Les indices maximal et moyen classent les collections dans un sens et la mesure d'assemblage les classe dans l'autre. Les effectifs diffèrent eux aussi. Cette comparaison illustre le rôle des copies sans en isoler l'effet. Pour interpréter une valeur aussi élevée, encore faut-il savoir combien de répétitions on pouvait attendre d'un tirage ordinaire.

### Autour de 02 — Les objets absents

Le deuxième carnet prélève 200 exemplaires parmi 1 024 types possibles. Il en observe 184 distincts. La somme sur les types présents donne 41,8441. Appliquer mécaniquement la même expression aux 1 024 types donne −2 458,5533. Chacun des 840 absents aurait apporté une contribution négative en remplaçant $n_i$ par zéro dans $n_i-1$.

Pour prendre correctement en compte l'absence, écrivez la contribution en nombre de copies comme **l'effectif moins l'indicatrice de présence**. Un type absent vaut alors zéro et un type représenté trois fois vaut deux. Cette écriture permet de calculer directement l'espérance de la mesure.

Dans un catalogue de $K$ types équiprobables, après $N_T$ tirages indépendants avec remise, un type donné reste absent avec probabilité $(1-1/K)^{N_T}$. Le nombre moyen de types observés vaut donc

$$\mathbb E[K_{\mathrm{obs}}]=K\big[1-(1-1/K)^{N_T}\big].$$

Pour obtenir la moyenne de $A$, multipliez la moyenne des poids $e^{a_i}$ du catalogue par la fraction moyenne d'exemplaires qui restent après avoir retiré une première copie de chaque type présent, soit $1-\mathbb E[K_{\mathrm{obs}}]/N_T$. Cette déduction utilise la linéarité de l'espérance. Les effectifs des différents types ne sont pourtant pas indépendants, puisque leur somme est fixée.

Sur trois types et six tirages, on peut encore énumérer les 729 résultats possibles. Leur moyenne rejoint la formule à environ $3{,}6\times10^{-15}$ près. Sur les exemples plus grands, le carnet utilise l'erreur-type de la moyenne simulée pour apprécier l'écart à la formule.

### Ce que change le recensement

- **La taille du catalogue.** Pour 200 tirages, passer de 16 à 1 024 types possibles divise la moyenne mesurée de $A$ par environ 9,7 dans l'expérience. Plus le répertoire est vaste, moins il est courant de tirer deux fois le même type.
- **Les objets uniques.** Ajoutez $M$ types nouveaux présents une seule fois à une boîte de $N$ objets. Le numérateur reste le même. La mesure est exactement multipliée par $N/(N+M)$.
- **Le sens du biais.** À taille et catalogue fixés, un tirage qui privilégie les objets de faible indice peut donner une mesure inférieure à celle du tirage uniforme. Le carnet compare les tirages par paires et compte les ex æquo à part. Quand les deux tirages suivent la même loi, chacun gagne environ une fois sur deux parmi les paires départagées.

Avant d'invoquer une sélection, il faut ainsi décrire le catalogue, l'échantillon et le mécanisme de référence. Ici, l'ensemble des types possibles est connu intégralement. Dans un recensement incomplet, cette information manquerait.

### Autour de 03 — Le cliquet et la taille de la population

Les deux premiers carnets étudient une collection à un instant donné. Le troisième suit des populations simulées au fil des générations. Chaque individu porte une charge entière. Regardez la plus petite charge de la population, puis demandez-vous si elle peut diminuer au tour suivant.

Dans le régime sans recombinaison du carnet, les copies héritent de la charge de leur parent et aucune mutation inverse n'est prévue. Si les derniers individus de charge minimale disparaissent, cette classe est perdue. On appelle *clic* chaque hausse du minimum. L'impossibilité d'une baisse découle des règles du modèle. La fréquence des hausses dépend des tirages.

Les six répétitions Python enregistrent 40 clics au total et aucune baisse dans ce régime. Le carnet C# en compte 17 sur quatre répétitions avec son propre générateur. Comparer les totaux sans regarder le nombre de répétitions conduirait à attribuer au langage une différence de protocole.

Lorsque la recombinaison est permise, le minimum peut redescendre. La comparaison des charges moyennes entre les régimes dépend alors fortement de l'effectif. Dans le balayage Python, l'écart passe de 4,748 pour 100 individus à 0,046 pour 20 000. La version C# utilise une autre grille et montre une tendance générale à la baisse avec des fluctuations. La récurrence déterministe fournit une référence pour les grandes tailles. Ces observations ne permettent pas de conclure à un avantage universel d'un mode de reproduction.

Un dernier exercice de géométrie probabiliste ramène une question de couverture à un cercle. Pour un point fixé parmi $L$ positions et un arc de $c$ positions dont le départ est uniforme, la probabilité de couvrir le point vaut $c/L$. Il faut en moyenne $L/c$ essais indépendants pour le rencontrer. Sur un segment, la proximité d'une extrémité change le calcul.

### Autour de 04 — Changer les noms ou additionner les poids

Remplacez chaque lettre par un symbole distinct. Toute construction de l'ancien mot se traduit en une construction du nouveau de même coût. Le renommage inverse donne l'inégalité opposée. L'indice est donc invariant par renommage bijectif. Les contrôles sur 510 mots binaires et 1 092 mots ternaires vérifient que le programme respecte cette propriété.

L'addition de poids perd davantage d'information. Sur les 4 096 mots de longueur six de l'alphabet à quatre symboles du carnet, on ne trouve que 64 sommes distinctes. Même à composition fixée, deux ordres différents peuvent coûter un nombre différent de jonctions. La corrélation de rang entre poids et indice vaut environ −0,001 sur cet ensemble fini. Ce chiffre ne démontre ni indépendance générale ni absence de relation pour d'autres alphabets.

Le terme *masse* désigne ici une convention additive sur des symboles. Le programme ne simule aucune réaction chimique. Une construction vérifiée atteste qu'une suite de jonctions produit le mot désiré dans le modèle.

## Installation — Pratique

Depuis la racine du dépôt, installez les outils de calcul et le module partagé de la série ICT, puis ouvrez le dossier des carnets.

```bash
python -m pip install jupyterlab ipykernel numpy matplotlib
python -m pip install -e MyIA.AI.Notebooks/IIT/ICT-Series
python -m jupyter lab MyIA.AI.Notebooks/SciencesCalcul/Biologie/Evolution
```

Utilisez `python3` pour les versions Python. Le carnet 03 existe aussi pour le noyau [.NET Interactive](../../../../docs/reference/kernels-runtime.md) `.net-csharp` et utilise la bibliothèque standard de .NET. Les graines permettent de retrouver les conditions de tirage dans chaque environnement. La durée d'une recherche dépend aussi de la machine et du budget d'états explorés.

## Pour aller plus loin — Recherche

Essayez de construire deux collections dont les objets ont des indices proches mais dont les nombres de copies diffèrent. Comment évolue la comparaison si le catalogue n'est connu qu'à travers les types effectivement observés ? Pour le troisième carnet, relevez les dates des clics puis comparez leur espacement entre répétitions. Pour le dernier, cherchez la plus petite longueur à laquelle une somme de poids regroupe deux mots de même composition et d'indices différents. Peut-on enfin définir un horizon qui ne dépende pas de la construction retenue pour le mot ?

La série [Recherche](../../../Search/README.md) fournit des méthodes pour réduire l'espace exploré. Les [outils de raisonnement symbolique](../../../SymbolicAI/README.md) permettent d'aborder la question des bornes. [Dynamiques](../Dynamiques/README.md) prolonge la comparaison des lois de population et de leurs équilibres.

## Ressources

- *Assembly theory explains and quantifies selection and evolution* (2023) présente la mesure de collection. La section bibliographique du premier carnet précise les passages étudiés.
- *Assembly Theory is an approximation to algorithmic complexity based on LZ compression that does not explain selection or evolution* (2024) et *Assembly theory and its relationship with computational complexity* (2025) exposent les termes du débat sur la compression.
- Les carnets 01 et 03 indiquent les extraits des entretiens 404 et 318 qui ont motivé les expériences. Les calculs sur les mots et les populations sont réalisés dans les carnets.
- [Module d'assemblage](../../../IIT/ICT-Series/ict/assembly_index.py) · [Tests du module](../../../IIT/ICT-Series/ict/tests/test_assembly_index.py) · [Catalogue du dépôt](../../../../COURSE_CATALOG.generated.md)
