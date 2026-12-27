# Information quantique — tester l'intrication d'états mixtes par le calcul

[↑ Physique](../README.md)

Un état quantique partagé entre deux systèmes est-il intriqué ? Pour un état pur, la réponse se lit sur un spectre. Pour un état mixte, elle demande des critères, et certains restent ouverts. Cette sous-série fait calculer ces critères sur des matrices explicites : états de Werner, transposition partielle, témoins de distillabilité, matrice de Choi d'un canal. Chaque seuil cité est d'abord retrouvé numériquement, puis confronté à l'énoncé de la source.

Le mot « intrication » a ici son sens habituel en information quantique : un état composé qui ne s'écrit pas comme un mélange de produits. La sous-série voisine [Chaînes](../Chaines/README.md) emploie le même mot pour un axiome combinatoire sur des paires. Le carnet commence par séparer les deux emplois. Il s'adresse à un lecteur qui connaît l'algèbre linéaire (matrices hermitiennes, spectre, valeurs singulières) et numpy ; aucun cours de physique quantique n'est supposé.

Un troisième carnet ouvre une direction voisine : [InfoQuant-03](InfoQuant-03-Spectre-Asymptotique-Tenseurs-Intrication-Python.ipynb) · [jumeau Rust](InfoQuant-03-Spectre-Asymptotique-Tenseurs-Intrication-Rust.ipynb) lit le **spectre asymptotique des tenseurs** par le prisme de l'intrication, en faisant le lien avec [Complexity-03n](../../Informatique/Complexity/Complexity-03n-PrixEuclidiens-Tenseurs-Python.ipynb), qui lit le même texte du côté des prix.

Un quatrième carnet change d'objet : [InfoQuant-04](InfoQuant-04-Theoreme-Hudson-Spherique-Noyau-Auto-Dual-Python.ipynb) prend un seul spin, dont la sphère tient lieu d'espace des phases, et étudie la négativité de sa **fonction de Wigner**. Il se lit après [Chaînes-07](../Chaines/Chaines-07-Fonction-Wigner-Signe-N-Corps-Python.ipynb), qui lit un signe à $N$ corps.

## Comment lire ce README — Découverte

Le principe [« Choisir sa vitesse de lecture »](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture) distingue le parcours principal, les approfondissements et les prolongements de recherche.

- **Vous découvrez** : lisez les carnets du parcours principal dans l'ordre. Chaque section pose un cadre court, calcule, puis commente le nombre obtenu.
- **Vous creusez** : la section « Approfondissements » décrit les deux parties les plus fines du carnet, la distillabilité et les canaux, puis les exercices.
- **Vous cherchez la recherche en cours** : « Pour aller plus loin » nomme les deux questions ouvertes que le carnet rencontre et dit ce qu'il ne démontre pas.

## Parcours principal — Licence avancée et Master

| # | Notebook | Ce qu'on y apprend | Public | Pour approfondir |
|---|---|---|---|---|
| 01 | [InfoQuant-01 — Intrication quantique : états mixtes, Werner, PPT, distillabilité](InfoQuant-01-Intrication-Werner-PPT-Distillation-Python.ipynb) · [jumeau C#](InfoQuant-01-Intrication-Werner-PPT-Distillation-CSharp.ipynb) · [jumeau Rust](InfoQuant-01-Intrication-Werner-PPT-Distillation-Rust.ipynb) | Les états mixtes et leur purification : un mélange de trois états purs a une pureté de `0.54`, et sa purification redonne l'état de départ par trace partielle. La décomposition de Schmidt, qui lit l'intrication d'un état pur sur le spectre de son état réduit. Les états de Werner, famille à un paramètre : le seuil de séparabilité, $p = 1/3$ à deux qubits, s'écrit $\lambda = 1/2$ dans la paramétrisation valable en toute dimension. Le critère PPT : la transposée partielle d'un état séparable reste positive. Les spectres calculés coïncident avec ceux publiés par Peres, et un mélange à 99 % de produit local reste détecté comme intriqué (valeur propre minimale `-0.000025`). Le critère suffit en dimensions $2 \times 2$ et $2 \times 3$, pas au-delà. | Licence avancée et Master : algèbre linéaire, numpy. Les notions physiques sont introduites sur place. | La distillabilité et les canaux à rupture d'intrication, dans le même carnet (voir « Autour de 01 »). |
| 02 | [InfoQuant-02 — Trois copies de Werner : la frontière de distillabilité](InfoQuant-02-Trois-Copies-Werner-Distillabilite-Python.ipynb) | La question ouverte laissée par 01 — un état NPT peut-il résister à la distillation ? — testée sur son premier étage : trois copies du Werner $\rho_\alpha$. Le critère devient une forme matricielle $q_\alpha(C)$ calculable en numpy, le minimiseur explicite $C^\star = 2^{-1/2}P_E \otimes \lvert u\rangle\langle u\rvert \otimes \lvert v\rangle\langle v\rvert$ atteint la courbe exacte $(1-2\alpha)(1-\alpha)^2$ au flottant près (`2.22e-16`), et des milliers de tirages aléatoires de rang deux restent loin au-dessus (marge $\geq 0.39$ en $d = 3$, $\geq 0.52$ en $d = 4$). Le résultat cité : trois copies distillent si et seulement si $\alpha > 1/2$ en $d = 3, 4$, et la borne uniforme $37/80$ en toute dimension — le digest d'un préprint PSI 2026 lu depuis sa copie archivée. | Master : avoir lu 01 (paramétrisation, PPT) ; algèbre linéaire des tenseurs. | Les exercices (forme à deux copies, descente de gradient, pont $\lambda \leftrightarrow \alpha$) et la carte des zones ouvertes en $d \geq 5$. |
| 03 | [InfoQuant-03 — Le spectre asymptotique des tenseurs lu par l'intrication](InfoQuant-03-Spectre-Asymptotique-Tenseurs-Intrication-Python.ipynb) | Le pont vers la sous-série voisine [Complexity](../../Informatique/Complexity/README.md) : un tenseur à trois indices est aussi un état tripartite, et le « bit partagé » de la figure 1 de l'article se lit comme l'état de Bell à trois sites. Le carnet calcule le point spectral et le prix $H=\log_2 F$ de l'article (échelle `0.0000` pour le produit, `1.0000` pour l'état de Bell à trois sites, `1.5850` pour les deux familles de trois qutrits), vérifie les deux règles lues dans la source — $F(X\otimes Y)=F(X)F(Y)$ donne `F = 6`, `H = 2.584963`, soit la somme des deux prix ; $F(X\oplus Y)=F(X)+F(Y)$ donne `F = 5`, `H = 2.321928`, qui n'est **pas** la somme — puis l'encadrement $1 \le F(T) \le R(T)$. Côté quantique : spectres de Schmidt (GHZ `0.7071, 0.7071`), rangs d'aplatissement, transposée partielle (le Werner et l'antisymétrique sont NPT, avec `-0.3333333333` pour l'antisymétrique à trois qutrits) et critère de Nielsen par majorisation des **carrés** des coefficients de Schmidt, dont le verdict est **biparti** : GHZ et Bell ont le même spectre sur les coupures `1\|23` et `2\|13` (convertibles l'un en l'autre), mais sur `3\|12` les verdicts divergent selon la direction — GHZ vers Bell : oui, Bell vers GHZ : non. | Master : algèbre linéaire, numpy ; les notions de spectres de Schmidt, de majorisation et de transposée partielle sont introduites sur place, avec leur source archivée citée. | Le lien vers [Complexity-03n](../../Informatique/Complexity/Complexity-03n-PrixEuclidiens-Tenseurs-Python.ipynb), qui lit le même preprint du côté des prix, et la distinction entre prix euclidien (une longueur dans le plan) et point spectral (un nombre sans échelle). |
| 04 | [InfoQuant-04 — Le théorème de Hudson sphérique : noyau auto-dual et négativité](InfoQuant-04-Theoreme-Hudson-Spherique-Noyau-Auto-Dual-Python.ipynb) | La fonction de Wigner d'un seul spin, posée sur la sphère : les noyaux de Stratonovich–Weyl auto-duaux, tous construits pour $j = \tfrac12$ et $j = 1$, et le théorème qui interdit à tout état pur d'y être partout positif. La source est un preprint (Anand, novembre 2026) **non validé indépendamment**, accompagné d'une formalisation Lean 4 que le carnet lit sans la compiler. | Master : qubit, sphère de Bloch, moment cinétique ; numpy, sympy, scipy, matplotlib. Les harmoniques sphériques sont introduites sur place. | La mécanique de la preuve, et la différence entre un énoncé concret et un énoncé sur interface (voir « Autour de 04 »). |
| 05 | [InfoQuant-05 — Intrication liée : un état intriqué que la transposée partielle ne voit pas](InfoQuant-05-Intrication-Liee-Bases-Produit-Inextensibles-Python.ipynb) | L'exemple explicite que 01 nommait sans le construire : la base produit inextensible **Tiles** de Bennett et al. (1999), cinq états produits orthogonaux de deux qutrits. Le carnet vérifie l'inextensibilité par l'énumération exacte des 32 partitions (rangs calculés sur des fractions, sans seuil numérique), construit l'état complémentaire $\bar\rho$, de rang 4, et constate que sa transposée partielle lui est égale, donc positive. L'intrication est ensuite établie par deux voies qui ne partagent aucune étape : un témoin $W = P - \epsilon\,\mathbb{1}$, avec $\epsilon \approx$ `0.028416` obtenu par minimisation, et le critère de réalignement, dont la norme vaut `1.087412`, au-dessus de 1. L'état est intriqué et non distillable : son intrication est liée. Un contre-témoin retire le cinquième état de la base et retrouve un état séparable, décomposition explicite à l'appui ; une table de bruit blanc situe les deux seuils de détection (`0.948851` pour le témoin, `0.889687` pour le réalignement) et la zone où aucun critère ne tranche. | Master : avoir lu 01 (transposée partielle, états de Werner, distillabilité) ; algèbre linéaire, numpy. | Les exercices (la base Pyramid, son état complémentaire, le retrait d'une autre tuile) et ce que le carnet lit dans l'article sans le recalculer (voir « Autour de 05 »). |

La [version C# d’InfoQuant-02](InfoQuant-02-Trois-Copies-Werner-Distillabilite-CSharp.ipynb) calcule les traces partielles et la valeur du témoin en arithmétique rationnelle exacte, sans dépendance externe. Un opérateur complexe commun permet de comparer les contractions avec NumPy ; les campagnes aléatoires illustrent la même question mais ne partagent pas la même loi de tirage.

## Approfondissements — Master

La sous-série n'a pas de palier lettré. Ses approfondissements sont les deux dernières parties du carnet et ses exercices.

### Autour de 01 : la distillabilité et son trou

Distiller, c'est extraire des paires presque parfaites à partir de nombreuses copies d'un état bruité, par des opérations locales. Le carnet calcule le critère sur les états de Werner. À deux qubits, tout état de Werner intriqué est distillable avec une seule copie. Le témoin n'est pourtant pas l'état qui compose le mélange : sur le singulet, la valeur d'attente reste positive pour tout $p$.

En dimension 3, un intervalle apparaît. Pour $1/2 < \lambda \leq 3/5$, l'état est intriqué mais aucun témoin à une copie n'existe. Le minimum numérique suit la forme fermée $(3 - 5\lambda)/12$, nulle au seuil `0.600000` de Dür et al. Le carnet suit ensuite le poids antisymétrique des copies successives. Parti de `0.550000`, il passe à `0.495000`, puis `0.500500` : il oscille en s'amortissant autour de $1/2$, sans dépasser sa valeur de départ sur les copies calculées. Les protocoles de distillation ne peuvent donc pas compter sur un simple effet de cumul.

### Autour de 01 : les canaux à rupture d'intrication

Un canal « casse » l'intrication quand il détruit toute intrication partagée avec un tiers. Le critère passe par la matrice de Choi du canal : le canal casse l'intrication si et seulement si cette matrice est séparable. Pour le canal dépolarisant, le carnet retrouve le seuil $p \geq d/(d+1)$ : la valeur propre minimale de la transposée partielle change de signe à `0.6667` en dimension 2 et à `0.7500` en dimension 3. Il calcule enfin l'indice de rupture, c'est-à-dire le nombre d'applications en série qui suffisent. Le calcul direct coïncide en tout point avec la formule de Lami et al. (éq. 34).

### Autour de 01 : exercices

Trois exercices reprennent les fonctions du carnet : vérifier le seuil $\lambda = 1/2$ des états de Werner en dimension 4, purifier un état de Werner à deux qubits, et balayer le seuil de rupture d'intrication du canal dépolarisant en dimension 3. Les cellules s'exécutent sans erreur tant qu'elles ne sont pas complétées.

### Autour de 02 : trois copies, une courbe exacte et une borne

Le premier carnet fermait sa section distillabilité sur un intervalle mystérieux : des Werner intriqués (NPT) qu'aucun témoin à une copie ne détecte. Le deuxième demande ce que **trois** copies disent de cet intervalle. Le critère de distillabilité y devient une inégalité sur les matrices de rang deux, $q_\alpha(C) = \sum_S (-\alpha)^{|S|}\|\mathrm{Tr}_S C\|^2 < 0$, que le carnet calcule par traces partielles sur les trois sites.

Le résultat digéré (MacCormack et Bao, préprint PSI du 23 octobre 2026, non relu) : en dimensions 3 et 4, le minimum de cette forme vaut exactement $(1-2\alpha)(1-\alpha)^2$, atteint par un minimiseur produit que le carnet construit et vérifie au flottant près ; trois copies distillent donc si et seulement si $\alpha > 1/2$ — le même seuil qu'à une copie, un indice que l'escalade en nombre de copies ne gagne rien. En toute dimension, une borne uniforme pousse la non-distillabilité jusqu'à $\alpha \leq 37/80$ : des Werner NPT survivant à trois copies existent partout. Le joueur numérique du carnet confirme la frontière en $d = 3, 4, 5$ sans jamais la toucher, et la zone $37/80 < \alpha \leq 1/2$, $d \geq 5$, reste ouverte.

### Autour de 03 : un tenseur, un état, deux lectures du même preprint

Le troisième carnet change d'objet sans changer de méthode. Les deux premiers calculent sur des **états** ; celui-ci calcule sur des **tenseurs**, et montre que les deux lectures coexistent sur le même texte : un tenseur à trois indices s'écrit $\sum_{i_1 i_2 i_3} T_{i_1 i_2 i_3}\, e_{i_1}\otimes e_{i_2}\otimes e_{i_3}$, la décomposition d'un état pur de trois sites.

Trois résultats se lisent côte à côte dans le carnet. Le **prix** de l'article, $H=\log_2 F$, est un nombre sans échelle : `0.0000` pour un produit, `1.0000` pour l'état de Bell à trois sites, `1.5850` pour les deux familles de trois qutrits ; les deux règles que l'article énonce sont vérifiées numériquement, dont une qui **ne passe pas** sous forme de prix — $F(X\oplus Y)=F(X)+F(Y)$ est vraie pour $F$ (`5 = 2 + 3`) mais fausse pour $H$ (`2.321928` contre `2.584963` attendu). Le **spectre de Schmidt** donne la même hiérarchie du côté quantique : GHZ `0.7071, 0.7071`, W `0.8165, 0.5774`. Et la **conversion d'états** par majorisation des **carrés** des coefficients de Schmidt (les probabilités de Schmidt) donne un verdict qu'il faut lire avec sa portée et sa direction : GHZ et Bell ont le même spectre sur les coupures `1|23` et `2|13`, mais sur `3|12` GHZ se convertit en Bell et l'inverse est **impossible** (spectres au carré `(0.5, 0.5)` contre `(1.0)` ; la somme des carrés vaut `1` partout et ne discrimine jamais — ce sont les sommes partielles qui décident). Le critère de Nielsen est un critère bipartite ; sa version tripartite n'est pas traitée.

Le carnet dit aussi ce qu'il ne prouve pas : le preprint ne contient ni SLOCC, ni invariant d'intrication tripartite, ni distillation — son vocabulaire quantique entre par des travaux cités, non relus, que le carnet cite sans leur attribuer aucun énoncé.

### Autour de 04 : un spin, une sphère, une négativité inévitable

Sur le plan, la fonction de Wigner d'un état pur n'est positive que pour les états gaussiens (Hudson, 1974). Sur la sphère, le preprint d'Anand annonce une conclusion plus forte : pour $j \geq \tfrac12$, aucun état pur n'a de fonction de Wigner partout positive, quel que soit le noyau auto-dual choisi. Le carnet construit les objets de cet énoncé. Un noyau $\Delta(n)$ associe un opérateur à chaque direction $n$, et $W_\psi(n) = \langle\psi\vert\Delta(n)\vert\psi\rangle$ en est la lecture sur l'état $\psi$. Les axiomes ne désignent pas un noyau unique : il y en a exactement $2^{2j}$ auto-duaux, construits par trois routes (définition harmonique, forme spectrale, route polynomiale) qui rendent le même opérateur, puis contrôlés champ par champ.

Au spin ½, tout se calcule à la main : $W(n) = \frac{1 \pm \sqrt3\, n\cdot r}{2}$, de minimum $\frac{1-\sqrt3}{2}$, avec une calotte négative d'intégrale $\frac{2-\sqrt3}{2\sqrt3}$. Au spin 1, l'état cohérent porte une bande négative intérieure, de minimum $\frac{10-4\sqrt{10}}{30}$ en $u = -1/\sqrt5$.

Les preuves ne sont pas refaites. Le carnet rejoue leur mécanique — le demi-tour qui envoie un état sur un état orthogonal, l'identité de recouvrement — et s'arrête au pas qui n'a pas de contrepartie numérique. Il signale enfin ce que le dépôt n'établit que sur des interfaces abstraites : la généralisation aux groupes compacts, dont les instances lues sont toutes de dimension 2.

### Autour de 05 : une intrication que la transposée partielle ne voit pas

Le premier carnet s'arrêtait sur un mot : l'intrication *liée*, celle d'un état intriqué dont on ne peut distiller aucune paire pure. Le cinquième en construit un exemple, celui de Bennett et al. (1999). Cinq états produits orthogonaux de deux qutrits, dessinés comme des dominos sur un damier $3\times3$, forment une base produit **inextensible** : aucun état produit n'est orthogonal aux cinq. L'état uniforme sur le complément n'a alors aucun vecteur produit dans son support, donc ne peut pas être un mélange d'états produits ; et sa transposée partielle, égale à l'état lui-même, est positive.

Le carnet sépare ce qui est démontré de ce qui est mesuré. L'inextensibilité est établie exactement, par le lemme de partition de l'article joué sur les 32 répartitions des cinq états entre les deux parties. La constante du témoin, `0.028416`, sort d'une minimisation numérique : c'est une mesure, pas une preuve, et le carnet le dit. Le critère de réalignement sert de contrôle indépendant — il conclut à l'intrication de l'état lié mais reste muet sur un état de Werner que la transposée partielle détecte : aucun des deux critères ne contient l'autre.

Deux expériences bornent le résultat. Retirer le cinquième état de la base, le « bouchon », rend le complément accessible à six vecteurs produits, et l'état correspondant est séparable. Ajouter du bruit blanc éteint le témoin dès `5.11 %` de bruit, le réalignement à `11.03 %` ; en dessous de ce second seuil, aucun des critères calculés ne tranche, et le carnet n'affirme pas pour autant que l'état y est séparable. Les valeurs d'intrication de formation publiées dans l'article sont citées, pas recalculées.

## Installation — pratique, tous niveaux

Les versions Python tournent sur le noyau `python3` avec NumPy ; InfoQuant-04 ajoute SymPy, SciPy et Matplotlib. La version C# d’InfoQuant-02 utilise le noyau `.net-csharp` de .NET Interactive et uniquement la bibliothèque standard. Aucun des carnets ne nécessite de bibliothèque de calcul quantique ni de GPU.

```bash
python -m pip install jupyterlab ipykernel numpy sympy scipy matplotlib
jupyter lab MyIA.AI.Notebooks/SciencesCalcul/Physique/InformationQuantique/InfoQuant-01-Intrication-Werner-PPT-Distillation-Python.ipynb
```

L'environnement commun aux sous-séries est décrit dans la section « Installation » de [Physique](../README.md).

## Pour aller plus loin — Recherche

**Ce qui est calculé, ce qui est cité.** Le carnet produit des nombres : spectres, seuils, frontières. Il ne démontre pas les théorèmes qu'il met en œuvre. La suffisance du critère PPT en petites dimensions, la non-distillabilité des états PPT et la caractérisation des canaux à rupture d'intrication sont cités avec leur référence, puis vérifiés sur des exemples.

**Deux questions ouvertes.** Le carnet les repère dans la revue de Horodecki et al. (2009). La question n° 2 : tout état dont la transposée partielle a une valeur propre négative est-il distillable ? L'intervalle $1/2 < \lambda \leq 3/5$ en dimension 3 en est le cas d'école. La question n° 38 demande si un canal dont la matrice de Choi est PPT casse toujours l'intrication quand on l'applique deux fois ; l'indice de rupture lui donne son vocabulaire.

**Une question laissée par 04.** La version aux groupes compacts du théorème de Hudson sphérique porte sur des interfaces abstraites : qu'elles soient habitées au-delà de la dimension 2 n'est pas montré par les instances que le carnet a lues.

**Ce que le carnet laisse de côté.** Il nomme l'enchevêtrement lié, ces états intriqués et non distillables, et en donne le mécanisme. Il n'en construit pas d'exemple explicite : c'est l'objet d'[InfoQuant-05](InfoQuant-05-Intrication-Liee-Bases-Produit-Inextensibles-Python.ipynb), qui en construit un à transposée partielle positive. La question ouverte porte sur l'autre versant, celui des états à transposée partielle négative — [InfoQuant-02](InfoQuant-02-Trois-Copies-Werner-Distillabilite-Python.ipynb) en approche le premier étage : des Werner NPT qui résistent à trois copies, en toute dimension, sans que la question générale (un nombre quelconque de copies) soit refermée.

**Formalisations Lean.** La violation d'une inégalité de Bell est le témoin opérationnel de l'intrication. Elle est démontrée formellement dans [Lean-13b — la borne de Tsirelson](../../../SymbolicAI/Lean/Lean-13b-CHSH-Tsirelson-Lean.ipynb) et [Lean-13c — la saturation de Tsirelson](../../../SymbolicAI/Lean/Lean-13c-CHSH-Landau-Saturation-Lean.ipynb). Le carnet les cite sans les réimplémenter ; la série est présentée dans [SymbolicAI](../../../SymbolicAI/README.md).

**Ponts.** [Constructeur-01](../Constructeur/Constructeur-01-Lois-Comme-Taches-Python.ipynb) utilise une mesure d'intrication, la négativité, comme témoin de non-classicité. [Chaînes-01](../Chaines/Chaines-01-Axiome-Intrication-Constante-Structure-Fine-Python.ipynb) porte l'autre emploi du mot « intrication ».

**Le pont vers Complexity.** [Complexity-03n](../../Informatique/Complexity/Complexity-03n-PrixEuclidiens-Tenseurs-Python.ipynb) lit le même preprint du côté des **prix** : la géométrie euclidienne du spectre asymptotique, le point spectral comme longueur dans le plan. [InfoQuant-03](InfoQuant-03-Spectre-Asymptotique-Tenseurs-Intrication-Python.ipynb) en fait la lecture **quantique** : le point spectral comme nombre sans échelle, le tenseur comme état tripartite. Les deux carnets se renvoient mutuellement, et aucun des deux ne transforme le prix en quantité physique — le carnet 03 écrit à quel endroit la conversion cesse d'être licite.

## Ressources — tous niveaux

La bibliographie complète figure à la fin du carnet, avec les équations utilisées. Les sources principales :

- A. Peres, *Separability Criterion for Density Matrices*, 1996 — [arXiv:quant-ph/9604005](https://arxiv.org/abs/quant-ph/9604005). Critère PPT et exemples.
- C. H. Bennett et al., *Unextendible Product Bases and Bound Entanglement*, 1999 — [arXiv:quant-ph/9808030](https://arxiv.org/abs/quant-ph/9808030). Bases produit inextensibles Tiles et Pyramid, lemme de partition, état complémentaire à intrication liée ; lu depuis la copie archivée (le carnet 05 cite le chemin).
- W. Dür et al., *Distillability and Partial Transposition in Bipartite Systems*, 2000 — [arXiv:quant-ph/9910022](https://arxiv.org/abs/quant-ph/9910022). Seuil de distillabilité à une copie.
- R. Horodecki et al., *Quantum Entanglement*, 2009 — [arXiv:quant-ph/0702225](https://arxiv.org/abs/quant-ph/0702225). Revue : états de Werner, critère de distillabilité, questions ouvertes.
- Lami et al., *Entanglement-Breaking Indices*, 2015 — [arXiv:1411.2517](https://arxiv.org/abs/1411.2517). Seuil et indice du canal dépolarisant.
- I. MacCormack, N. Bao, *Three copies of the Werner state: the sharp curve in dimensions three and four and a bound in every dimension*, 2026 — préprint PSI non relu, archivé au gisement partagé (le carnet 02 cite le chemin). Courbe exacte $d = 3, 4$ et borne $37/80$ en toute dimension.
- OpenAI, *Euclidean geometry in the asymptotic spectrum of tensors*, preprint, 2026 — lu depuis la copie archivée (le carnet 03 cite le chemin et l'empreinte). Point spectral, prix $H=\log_2 F$, deux règles de composition, figure 1.
- P. Anand, *Hudson's Theorem on Compact Phase Spaces*, 2026 — preprint non validé indépendamment, accompagné du dépôt Lean `princeanand099/hudson` ; lu depuis la copie archivée (le carnet 04 cite le chemin et l'empreinte). Théorème de Hudson sphérique, noyaux auto-duaux, bornes de négativité.

[↑ Physique](../README.md) · [Catalogue du dépôt](../../../../COURSE_CATALOG.generated.md)
