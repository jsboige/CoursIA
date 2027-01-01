# Conway en Lean — jusqu’où peut-on prédire le Jeu de la Vie ?

[↑ Jeu de la Vie](../README.md) · [Lean](../../../../SymbolicAI/Lean/README.md) · [English](README.en.md)

Posez trois cellules vivantes côte à côte sur une grille vide. À la génération suivante, la rangée se dresse en colonne. Encore un pas et la rangée revient. Vous connaissez désormais l’état du monde à la millionième génération. Pour y parvenir, vous avez remplacé un million de calculs par une observation sur la période du clignotant.

Un planeur complique aussitôt cette prédiction. Il retrouve sa forme au bout de quatre générations, une case plus loin sur la diagonale. Si l’on ne garde en mémoire que la forme, on peut avoir raison sur chaque cellule du dessin et se tromper sur **l’endroit où le dessin se trouve**. C’est la difficulté qui relie ici le jeu sur papier, les expériences en Python et les preuves de correction de Hashlife en Lean.

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture).

- **Pour jouer le premier tour à la main**, suivez [les règles](#de-la-règle-au-mouvement), puis choisissez un motif dans [l’archive](patterns/README.md).
- **Pour étudier le calcul rapide**, comparez [les mesures Python](#ce-que-le-cache-économise) et [les théorèmes de correction](#du-centre-à-la-grille-entière). Le même planeur permet de lire les deux.
- **Pour entrer par l’hommage**, partez d’un [programme fait de fractions](#calculer-avec-des-fractions) ou d’une [contradiction de parité](#colorier-des-directions).

Pour les lecteurs du Jeu de la Vie, le parcours va de cette expérience à la [question de la marge](#ce-qui-reste-à-prouver-pour-le-cadre-initial). On peut s’arrêter là. Le projet Lean est aussi l’atelier d’un hommage à John Horton Conway (1937–2020). Il héberge d’autres travaux que l’on peut aborder séparément.

| Point de départ | Expérience à tenter | Où retrouver les preuves et leur histoire |
|---|---|---|
| [Jeu de la Vie](../README.md) | Prévoir où sera le planeur, puis contrôler la position que rend un moteur rapide. | [Motifs et calcul](https://github.com/jsboige/CoursIA/issues/1647) et [correction de Hashlife](https://github.com/jsboige/CoursIA/issues/2162) |
| Portrait de Conway en [Python](../../../../SymbolicAI/Lean/Lean-16-Conway-Homme-et-Oeuvre-Lean-Python.ipynb) ou en [C#](../../../../SymbolicAI/Lean/Lean-16-Conway-Homme-et-Oeuvre-Lean-CSharp.ipynb) | Retrouver un jour de la semaine, décrire les chiffres d’un entier ou programmer avec des fractions. | [Algorithmes](https://github.com/jsboige/CoursIA/issues/1151) et [guide des modules](#modules) |
| [Kochen–Specker](../../../Physique/InformationQuantique/Lean-13-Kochen-Specker-Lean-Python.ipynb) | Essayer d’attribuer une réponse à chaque direction indépendamment de la mesure choisie. | [Théorème du libre arbitre](https://github.com/jsboige/CoursIA/issues/1651) et [voie statistique](../../../Physique/InformationQuantique/Lean-13d-CHSH-Indeterminisme-Lean.ipynb) |

## Parcours principal — De la découverte à l’expérimentation

| Étape | Source | Ce qu'on y apprend | Public | Pour approfondir |
|---|---|---|---|---|
| 01 | [La règle de vie](Conway/Life.lean) | Calculer une génération simultanément et reconnaître le retour d’une configuration. | Découverte | [GOL-01](../GOL-01-Regles-Vie-Lean-Python.ipynb) |
| 02 | [Oscillateurs](Conway/Life/Oscillators.lean) et [vaisseaux](Conway/Life/Spaceships.lean) | Préciser si l’on attend un retour à l’identique ou à une translation près. | Découverte | [GOL-03 en Lean](../GOL-03-Vie-Lean.ipynb) |
| 03 | [Lecture des motifs RLE](Conway/Life/RLE.lean) | Retrouver les cellules vivantes dans un texte qui décrit des suites de cases. | Licence | [GOL-05, visite des motifs](../GOL-05-Pattern-Tour-Lean.ipynb) |
| 04 | [Recherche d’un translateur](Conway/Life/Translateur.lean) | Comparer un exemple qui marche à une recherche exhaustive dans une boîte finie. | Licence | [Certificat Lean](../GOL-08b-Certificat-Translateur-Lean.ipynb) |
| 05 | [MacroCell](Conway/Life/MacroCell.lean) et [Hashlife](Conway/Life/Hashlife.lean) | Découper l’espace en carrés emboîtés, puis avancer de plusieurs générations en un saut. | Master | [Expériences Python](scripts/README.md) |
| 06 | [Preuves de correction](Conway/Life/HashlifeCorrectness.lean) | Déterminer ce qu’un saut conserve et comment replacer son résultat dans la grille. | Recherche | [GOL-07](../GOL-07-Hashlife-Correctness-Lean.ipynb) |

### De la règle au mouvement

Une case vide naît si elle a trois voisines vivantes. Une case vivante survit si elle en a deux ou trois. La notation **B3/S23** condense ces deux clauses. Pour la rangée de départ, chaque extrémité n’a qu’une voisine vivante et s’éteint. La cellule centrale en a deux et survit. Au-dessus et au-dessous d’elle, deux naissances donnent la colonne. Toute la décision se prend sur la génération précédente.

Dans [Life.lean](Conway/Life.lean), lisez `blinker_step`, puis `blinker_period_two`. Le premier résultat décrit le passage à la colonne, le second le retour au point de départ. Sur le planeur, `glider_spaceship` ajoute un déplacement $(1,-1)$ à la période. On peut alors prédire le déplacement après plusieurs périodes par addition, comme le fait `evolve_spaceship_mul` dans [HashlifeCorrectness.lean](Conway/Life/HashlifeCorrectness.lean).

### Reconnaître ce que l’on vient de charger

Regardez le planeur dans [Golly](../GOL-02-Golly-Python.ipynb), puis ouvrez [RLE.lean](Conway/Life/RLE.lean). Un fichier RLE décrit les suites de cases mortes et vivantes ligne par ligne. On peut en tirer des conclusions de force croissante.

1. Le parseur accepte le texte. Les déclarations `glider_parse_ok`, `lwss_parse_ok`, `pulsar_parse_ok` et `gosper_gun_parse_ok` en donnent des exemples.
2. On peut comparer des cellules. Avec `lwss_rle_roundtrip` et `pulsar_rle_roundtrip`, on retrouve exactement les grilles définies à la main. Pour le [canon de Gosper](../GOL-04-Canons-Python.ipynb), `gosper_gun_cell_count` établit que la population initiale vaut 36. Le seul décompte laisserait passer une cellule déplacée et ne dit rien du rythme d’émission des planeurs.
3. On peut enfin laisser agir la règle. Dans [Pillars.lean](Conway/Life/Pillars.lean), `pulsar_period3` constate le retour du pulsar au troisième pas. Pourquoi ajouter `pulsar_period1_negative` et `pulsar_period2_negative` ? Essayez de certifier la période d’un bloc immobile à partir du seul retour au troisième pas. Les échecs aux temps intermédiaires sont précisément ce qui fait de trois la **plus petite** période du pulsar.

Refaites l’expérience avec le crapaud et le phare dans [Life.lean](Conway/Life.lean), puis avec le pentadécathlon dans [Oscillators](Conway/Life/Oscillators.lean). Pour les vaisseaux léger, moyen et lourd (LWSS, MWSS, HWSS), regardez quelle translation accompagne le retour à la même forme après quatre pas. La [variante sur un tore](Conway/Life/Torus.lean) change encore le sens du retour, puisqu’un motif peut ressortir par le bord opposé.

### Du motif au certificat

Le [carnet de synthèse](../GOL-06-Translateur-Life-Python.ipynb) inverse la question. Fixons le déplacement et le délai. Existe-t-il un motif qui les réalise ? Dans [Translateur.lean](Conway/Life/Translateur.lean), `family 3 5` parcourt les configurations non vides d’au plus cinq cellules dans un carré de trois cases de côté. Le planeur fournit un témoin pour la diagonale en quatre pas. Pour un déplacement de deux cases sur un axe en trois pas, `no_translator_two_thirds_c` exclut toute la famille. La taille de la boîte et la population maximale font partie de la conclusion que l’on peut en tirer.

[GOL-08](../GOL-08-Loi-II-Translateur-Life-Python.ipynb) pousse la recherche Python jusqu’au carré de cinq cases de côté et épuise 68 405 possibilités. Même en accordant un quatrième pas pour avancer de deux cases sur un axe, on ne trouve toujours rien dans cette famille. Or le [vaisseau léger](Conway/Life/Spaceships.lean) réalise ce déplacement. Avec ses neuf cellules vivantes, il échappe d’emblée au filtre sur la population.

### Ce que montrent les grands motifs

Avant d’interpréter un résultat, confrontez [la provenance du fichier](patterns/README.md) aux déclarations de [Pillars.lean](Conway/Life/Pillars.lean). Le cas du métapixel OTCA illustre ce que l’on risque de manquer en ne regardant que la silhouette.

- `unitcellRLE` lit [le motif p5760](patterns/p5760unitlifecell.rle). La période observée sur un tore de côté 500 concerne ce fichier. La cellule de Beluchenko de période 4 096 est une autre construction.
- Pour [la machine de Turing de Rendell](patterns/turingmachine.rle), la population initiale vaut 36 549. Une naissance en $(9,256)$ suffit à établir `turingmachine_not_stilllife`. La simulation d’une machine entière demanderait de décrire aussi ses entrées, ses transitions et la lecture du résultat.
- Les déclarations `gemini_witness` et `cpu_witness` utilisent encore des grilles vides. Le fichier Gemini se récupère séparément suivant les indications de l’archive. Ces deux déclarations laissent ouverte la vérification des constructions annoncées.

Pour [le métapixel OTCA](patterns/otcametapixel.rle), `otca_not_stilllife` garantit déjà un changement au premier pas. Que retrouve-t-on au bout de 35 328 générations ? Dans la [mesure du 14 décembre 2026](https://github.com/jsboige/CoursIA/issues/32165) consignée dans `Pillars.lean`, les deux moteurs donnent une population de 64 697 contre 64 691 au départ. La différence de population vaut six. Superposez les deux dessins et vous verrez **52 positions différentes**. Vingt-neuf cellules apparaissent et vingt-trois manquent.

Pourtant, les états enregistrés aux générations 70 656, 105 984 et 141 312 coïncident exactement. Une évolution déterministe qui repasse par le même état reprend ensuite la même trajectoire. Les relevés indiquent donc un cycle **après un régime transitoire**, dont la période divise 35 328. La période minimale reste à déterminer. Cet exemple donne une raison de conserver à la fois les grilles, les instants de mesure et les résultats négatifs.

## Approfondissements — Licence et master

### Conception de Conway.Life

Pour le calcul de référence, une grille est une liste de couples d’entiers, `List (Int × Int)`. Les tests de présence renvoient des booléens. Cette représentation permet d’évaluer des cas finis avec `decide` ou `native_decide`. La tentative avec `Finset` rencontrait des obstacles de réduction dans `Quot.lift` et `Eq.rec`. Le choix de la liste reporte une difficulté sur la preuve. Comment reconnaître deux listes qui décrivent les mêmes cellules dans des ordres différents ?

Dans [GridCanonical](Conway/Life/GridCanonical.lean), `canonical_sortDedup` garantit le tri lexicographique et l’absence de doublons. Sur ces listes, `Canonical.ext` ramène l’égalité à une question que la règle du jeu sait traiter localement. Pour toute position, la cellule appartient-elle aux deux grilles ou à aucune ? C’est ce qui permettra de comparer la sortie d’un arbre à celle d’un calcul sur des listes.

Hashlife représente un carré par un arbre dont les quatre enfants représentent ses quadrants. Deux sous-carrés identiques peuvent partager un calcul. Pour sauter plusieurs générations, le moteur exploite aussi la **localité** de la règle. En un pas, une case ne reçoit d’information que de ses voisines immédiates et d’elle-même. À l’issue du saut, on sait donc calculer exactement le centre d’un carré assez grand, même en ignorant le monde extérieur.

```mermaid
flowchart TD
    G["Grille initiale et horizon"] --> R["Évolution pas à pas"]
    G --> C["Carré avec son origine"]
    C --> S["Saut dans le carré"]
    S --> M["Résultat dans la fenêtre centrale"]
    M --> Q{"Toutes les cellules vivantes sont-elles dans la fenêtre ?"}
    Q -->|Oui| P["Replacer le centre dans le repère initial"]
    Q -->|Non| L["Le centre seul perd une partie du motif"]
    R --> V["Comparer les grilles entières"]
    P --> V
```

Le schéma représente le raisonnement qui justifie un saut. Le programme peut établir à l’avance une marge suffisante ou se rabattre sur la référence. Il reste à démontrer pourquoi la marge choisie suffit.

### Vérifier le moteur sur une table de travail

Dans [Hashlife.lean](Conway/Life/Hashlife.lean), lisez d’abord `step4x4`. Dessinez un carré de quatre cases de côté et entourez les quatre cases du centre. Leurs voisinages tiennent entièrement dans le carré. Après un pas on peut donc rendre ces quatre réponses sans rien supposer de l’extérieur. Le calcul récursif `hashlifeResult` conserve ce rapport entre la taille du carré reçu et celle du carré rendu. Quand on double le côté, on double aussi le nombre de générations que l’on peut franchir.

Le décalage entre les deux carrés a une conséquence pratique. Pour enchaîner les sauts, il faut dégager de la place autour des cellules et transporter l’origine avec elles. Repérez `padCenter2`, qui ajoute deux niveaux autour du dessin, puis `hashlifeJump`. La [variante mémoïsée](Conway/Life/HashlifeMemo.lean) conserve les résultats des sous-problèmes déjà rencontrés.

[Computation.lean](Conway/Life/Computation.lean) fournit des contrôles assez courts pour être refaits sur papier. Comparez `hashlife_glider_4` et `hashlife_fast_glider_4` à la même référence, puis suivez le planeur à huit et douze pas avec `glider_2periods` et `glider_3periods`. Les essais incluent aussi le bloc, le clignotant, le phare et le crapaud. Pour le motif en hameçon, distinguez `eater1_still_life`, qui vérifie sa stabilité, de `eater1_macrocell_roundtrip`, qui vérifie ce qu’on retrouve après un changement de représentation. Une faute de conversion peut rendre le second test faux alors que le premier continue de passer.

### Ce que le cache économise

Dans le [moteur Python](scripts/hashlife.py), deux appels qui assemblent les mêmes quadrants peuvent retrouver le même objet en mémoire. Le [premier script de mesure](scripts/novelty_probe.py) compte les nœuds distincts au fil du temps. Le [second](scripts/axis_orthogonality_probe.py) suit aussi leur position dans un repère fixe et compte les accès au cache. Tous deux commencent par comparer le moteur rapide à la règle élémentaire sur les premières générations.

Sur les points de mesure allant jusqu’à la génération 2 048, le front du canon de Gosper progresse de 0,243 case par génération, celui du pentomino R de 0,242. Les deux motifs gagnent du terrain presque au même rythme. Pourtant, sur l’intervalle le plus coûteux de chacun, le cache de `join` manque sa cible 483 fois pour le canon, 25 354 fois pour le pentomino. Le canon réutilise les structures qu’il émet. Le pentomino traverse une phase où il faut en construire beaucoup de nouvelles.

Le planeur pousse la distinction plus loin. Sa population reste constante, son front avance d’un quart de case par génération et le cache réutilise fréquemment ses calculs. Consultez [le protocole et les résultats](scripts/README.md) pour les seuils et les fenêtres de mesure. Le [carnet sur la perplexité structurelle](../GOL-09-Perplexite-Structurelle-Hashlife-Python.ipynb) et [Perplexity.lean](Conway/Life/Perplexity.lean) prolongent la question de la répétition à plusieurs échelles.

## Installation et prérequis

Depuis `conway_lean/`, les expériences suivantes utilisent Python 3 et les modules fournis dans `scripts/`. Les résultats dépendent du choix des motifs et des générations observées.

```bash
python scripts/novelty_probe.py
python scripts/axis_orthogonality_probe.py
```

Pour vérifier les sources formelles, installez Elan et suivez le [fichier de version](lean-toolchain). Le [projet Lake](lakefile.lean) utilise Lean et Mathlib 4.33.0 et inclut les modules anglais dans la compilation. Le [manifeste](lake-manifest.json) fixe Mathlib à la révision `db584cd6d46c92f209a44c0f1c829460d327499d`. En cas de divergence après un changement de version, comparez le manifeste et la dépendance indiquée dans le projet avant de régénérer le cache. Le premier téléchargement du cache Mathlib demande du réseau et de l’espace disque.

```bash
lake exe cache get
lake build
```

Commencez par [Conway.lean](Conway.lean) pour les imports et [Conway_en.lean](Conway_en.lean) pour leur pendant anglais. La [matrice Lean du dépôt](../../../../../.github/workflows/lean-ci-matrix.yml) automatise la compilation. Lean peut accepter une déclaration contenant `sorry`. Pour repérer les obligations restantes, complétez le build par le [compteur du dépôt](../../../../../scripts/lean/count_code_sorry.py) qui écarte les occurrences en commentaire et distingue les traductions.

## Pour aller plus loin — Recherche

### Du centre à la grille entière

Dans [HashlifeCorrectness.lean](Conway/Life/HashlifeCorrectness.lean), commencez par `hashlifeResult_central_correct`. Pour une cellule bien formée de niveau $k+2$, le calcul restitue le carré central de côté $2^{k+1}$ après $2^k$ générations. L’hypothèse `MacroCell.wf` exige que les sous-arbres aient les niveaux attendus. Le [socle de la preuve](Conway/Life/HashlifeCorrectness/Foundation.lean) contient un exemple où des feuilles mal placées suffisent à fausser le calcul. En dépliant `p4_unrestricted_counterexample`, on voit apparaître un désaccord sur la cellule $(1,1)$ dès le premier pas. Avant de tenter la récurrence, il fallait donc rectifier l’énoncé.

Pour retrouver le pas inductif P4 sans se perdre dans les coordonnées, suivez le trajet d’une cellule du coin nord-ouest.

1. `p4_double_nine_shape` expose la décomposition du carré. Les fenêtres se chevauchent pour que chaque partie reçoive aussi des informations de ses voisines.
2. `p4_wave1_ih` applique l’hypothèse de récurrence aux fenêtres de départ. Leurs centres servent à construire les carrés intermédiaires auxquels `p4_wave2_ih` applique la même hypothèse une seconde fois.
3. Dans [le coin nord-ouest](Conway/Life/HashlifeCorrectness/Walls/NW.lean), le point délicat est l’accord près des bords entre les carrés. Après les quatre vérifications régionales, `p4_succ_membership` donne le résultat position par position. `p4_ext_bridge` permet de retrouver l’égalité des listes grâce à leur forme canonique.

On sait maintenant calculer le centre. Que se passerait-il si, à la fin du saut, une seule cellule vivante se trouvait juste à l’extérieur ?

P5 pose la question de la grille entière. Pour lire les résultats, comparez le nom de la fonction à gauche de l’égalité et les hypothèses qui la précèdent.

| Théorème | Fonction étudiée | Portée |
|---|---|---|
| `hashlife_correct` | `evolveHashlifeFast` | Le cadre fixe exige `BoxAssezGrand`. Sur une grille non vide, elle limite l’horizon à deux générations quand le saut en demande au moins huit. C’est la contradiction de `p5_large_n_hyps_unsat`. |
| `hashlife_correctN` | `evolveHashlifeFast` | Pour chaque instant de référence jusqu’à l’horizon, le carré correspondant doit satisfaire `jumpCaptured`. Le cas du grand saut est traité par `p5_large_n_jumpN`. |
| `evolveHashlifeFastAtN_correct_uncond` | `evolveHashlifeFastAtN` | L’égalité avec `evolve` vaut pour toute grille et tout horizon. Cette variante recalcule le cadre à partir du temps restant et adapte la durée du saut. |

La [démonstration du cadrage](Conway/Life/HashlifeMarginDemo.lean) permet de voir le problème sur une cellule isolée en $(0,0)$. Pour un horizon de deux, les tests `box_assez_grand` et `box_assez_grandN` passent tous les deux. Changez l’horizon en trois puis en quatre. Seul le second test continue de passer. La cellule meurt pourtant dès la première génération. C’est la réserve d’espace exigée par l’argument qui varie ici.

[JumpCapture.lean](Conway/Life/JumpCapture.lean) donne un sens précis à la capture. À la fin du saut, toutes les cellules vivantes doivent tenir dans la fenêtre conservée. Le bloc et le planeur fournissent des exemples positifs. `jumpCaptured_not_trivial` montre comment cette condition peut échouer.

Pour la variante recadrée, ouvrez [Hashlife.lean](Conway/Life/Hashlife.lean) à `guardAt_viable_glider`. Pour huit générations du planeur, le cadre choisi atteint le niveau cinq et le saut de huit est possible. Si le test échoue, `evolveHashlifeFastAtAuxN` peut appeler directement `evolve`. L’égalité démontrée porte donc sur le résultat de la fonction, sans garantir un gain de temps.

### Ce qui reste à prouver pour le cadre initial

Une obligation subsiste dans [HashlifeMarginFragment.lean](Conway/Life/HashlifeMarginFragment.lean). Le corps de `hashlife_correct_margin` contient `sorry`, repris dans [sa traduction](Conway/Life/HashlifeMarginFragment_en.lean). L’énoncé revient à `evolveHashlifeFast`. Il suppose `centralCorrect` et une marge appelée `supportInMargin`. Un peu plus haut, `supportInMargin_trivial` montre que cette dernière condition est toujours satisfaite. Elle ne permet donc pas, à elle seule, de retenir les motifs qui restent dans le cadre. Les résultats sur la capture et la preuve de la variante recadrée permettent de mesurer précisément ce qui manque à cet argument.

Pour étudier les cas déjà accessibles, partez de `hashlife_correct_margin_of_hcap` et cherchez comment fournir son hypothèse de capture. `jumpCapturedF_of_still_life` traite un motif immobile. Pour un oscillateur, `jumpCapturedF_of_period_divides` exploite la divisibilité de la durée du saut par la période. Pour une flotte de vaisseaux, lisez les hypothèses de `hashlife_correct_margin_of_spaceship_fleet` avant de juxtaposer vos dessins. Pouvoir calculer le mouvement de chaque vaisseau isolé ne dispense pas de contrôler leurs interactions.

Le lecteur qui cherche à [reprendre la preuve générale](https://github.com/jsboige/CoursIA/issues/13483) trouvera aussi dans ce fichier les lemmes d’accord locaux tels que `wall_nw_agreement`. Il reste à justifier le passage des résultats locaux à la conclusion globale dans les hypothèses précises de `hashlife_correct_margin`.

## Autres parcours de l’hommage à Conway

### Calculer avec des fractions

[GOL-10](../GOL-10-Fractran-Python.ipynb) et [Lean-16b](../../../../SymbolicAI/Lean/Lean-16b-Conway-FRACTRAN-Lean.ipynb) permettent d’apprendre [FRACTRAN](Conway/Fractran.lean) sans avoir étudié les automates cellulaires. Le programme est une liste ordonnée de fractions. Multipliez l’entier courant par la première fraction qui donne encore un entier. Si aucune ne convient, le programme s’arrête.

Avec pour seul choix $3/2$, on passe de deux à trois, puis on s’arrête. Recommencez avec douze. Vous obtiendrez dix-huit, puis vingt-sept. Chaque multiplication a retiré un facteur deux et ajouté un facteur trois. C’est en lisant les exposants des nombres premiers comme des registres que l’on passe de ce calcul à l’écriture de programmes.

Dans [FractranLemmas](Conway/FractranLemmas.lean), comparez `fractranStep_empty`, `fractranRun_zero` et `fractranRun_single_trace`. Un programme vide ne peut faire un pas. Une limite de zéro pas interdit au moteur de commencer, même si une fraction convient. La trace de deux à trois permet de distinguer ces deux façons de terminer une expérience. [CollatzLike](Conway/CollatzLike.lean) donne ensuite des trajectoires bornées, notamment à partir de 6, 7 et 27. La conjecture de Collatz sur tous les entiers positifs reste ouverte.

### Colorier des directions

[KochenSpecker.lean](Conway/KochenSpecker.lean) reprend l’argument de Cabello, Estebaranz et García-Alcaine. Il faudrait choisir une direction dans chacun de neuf contextes, avec le même choix de couleur lorsqu’une direction réapparaît. Compter par contexte donne neuf occurrences sélectionnées. Compter par direction donne un nombre pair, puisque chaque direction appartient à deux contextes.

Le [carnet sur le théorème de Conway et Kochen](../../../Physique/InformationQuantique/Lean-13e-Conway-Theoreme-Libre-Arbitre-Lean-Python.ipynb) pose alors la question du déterminisme. [FreeWillTheorem.lean](Conway/FreeWillTheorem.lean) traduit cette contradiction en contrainte sur les fonctions de réponse déterministes. SPIN impose la coloration, TWIN relie les réponses des deux observateurs et la forme de la fonction encode MIN. Lisez la preuve finale pour repérer les hypothèses effectivement utilisées. La condition SPIN du côté d’Alice suffit déjà à obtenir la contradiction dans cet encodage.

Une autre voie part du [score CHSH classique](Conway/CHSH.lean), de valeur absolue deux pour les réponses déterministes. Suivez [le mélange de stratégies](Conway/CHSHRandomized.lean), [la borne quantique](Conway/CHSHQuantum.lean) et [le calcul matriciel](Conway/CHSHLandau.lean) avant de revenir au [lien avec les réponses locales](Conway/CHSHFreeWill.lean). Le [carnet de la borne de Tsirelson](../../../Physique/InformationQuantique/Lean-13b-CHSH-Tsirelson-Lean.ipynb) étudie la borne 2√2, et [celui de la saturation](../../../Physique/InformationQuantique/Lean-13c-CHSH-Landau-Saturation-Lean.ipynb) cherche quelles mesures permettent de l’atteindre.

Le [pilote de revue humaine](https://github.com/jsboige/CoursIA/issues/13106) porte d’abord sur CHSH et CHSHQuantum. Aucun avis signé n’est consigné ici. L’acte attendu précise le nom et l’affiliation du relecteur, la date, les modules examinés, les contrôles de structure, de preuve et de traduction, puis le verdict.

## Ressources — Tous niveaux

### Modules

Le [sommaire des imports](Conway.lean) donne les noms à ouvrir dans Lean. Voici des questions auxquelles revenir après une première expérience.

| Sujet | Manipulation ou résultat à retrouver |
|---|---|
| Calendrier | Avec [Doomsday](Conway/Doomsday.lean) et [ses lemmes](Conway/DoomsdayLemmas.lean), comparez les années 1900 et 2000, puis vérifiez que le 11 avril 2020, date de la mort de Conway, était un samedi. |
| Suite audioactive | Dites à voix haute les groupes de chiffres de 1211. [Look-and-Say](Conway/LookAndSay.lean) donne 111221. [Les conversions](Conway/LookAndSayLemmas.lean) permettent de distinguer l’exemple du résultat général sur l’aller-retour entier → chiffres → entier. |
| Jeux | Dans [Nim](Conway/Nim.lean), `winning_move_verified_357` ramène le premier tas de trois à deux et annule la somme de Nim. Dans [Angel](Conway/Angel.lean), `angelMoves_card` dénombre les déplacements à portée donnée. Il faut encore une stratégie pour gagner une partie. |
| Réécriture | Dans [Combinators](Conway/Combinators.lean), comparez `k_erasure_peak` à `s_duplication_peak`. Que devient une réduction engagée dans un argument quand la règle extérieure l’efface, puis quand elle le duplique ? |
| Bibliothèque | [MathlibMap](Conway/MathlibMap.lean) situe les objets mathématiques déjà disponibles dans Mathlib et les exemples propres au projet. |
| Localité de la Vie | [Cône d’influence](Conway/Life/LightCone.lean) et [géométrie de la fenêtre](Conway/Life/ConeGeometry.lean) précisent quelles cases peuvent influer sur une observation. [PatternTour](Conway/Life/PatternTour.lean) rassemble les motifs à essayer. |

### Références

#### Observer et calculer la Vie

- Martin Gardner, « The Fantastic Combinations of John Conway’s New Solitaire Game “Life” », *Scientific American*, 223 (4), octobre 1970, p. 120–123. La présentation publique du jeu permet de refaire les premières générations à la main.
- Paul Rendell, « A Universal Turing Machine in Conway’s Game of Life », dans Andrew Adamatzky (dir.), *Collision-Based Computing*, Springer, 2002. À lire avec le fichier RLE et les vérifications de `Pillars`.
- Tomas Rokicki, « An Algorithm for Compressing Space and Time », *Dr. Dobb’s Journal*, 2006. Pour retrouver le partage des sous-arbres et le calcul des sauts.

#### Jeux et programmes

- Charles L. Bouton, « Nim, a Game with a Complete Mathematical Theory », *Annals of Mathematics*, 2ᵉ série, 3 (1–4), 1901–1902, p. 35–39. L’analyse qui donne son sens au calcul du ou exclusif.
- John H. Conway, *On Numbers and Games*, Academic Press, 1976, deuxième édition chez A K Peters, 2001. Pour situer Nim dans la théorie des jeux combinatoires.
- John H. Conway, « The Weird and Wonderful Chemistry of Audioactive Decay », *Eureka*, 46, 1986, p. 5–16. Pour aller des premiers termes de la suite à la décomposition des motifs de chiffres.
- John H. Conway, « FRACTRAN: A Simple Universal Programming Language for Arithmetic », dans T. M. Cover et B. Gopinath (dir.), *Open Problems in Communication and Computation*, Springer, 1987. Pour comprendre comment programmer avec une liste ordonnée de fractions.
- John H. Conway, « The Angel Problem », *Games of No Chance*, MSRI Publications, 29, Cambridge University Press, 1996. L’énoncé du jeu complet permet de mesurer la distance entre le dénombrement des coups et l’existence d’une stratégie.

#### Contextualité et libre arbitre

- Simon Kochen et Ernst P. Specker, « The Problem of Hidden Variables in Quantum Mechanics », *Journal of Mathematics and Mechanics*, 17 (1), 1967, p. 59–87. L’article d’origine utilise une configuration de 117 directions.
- Asher Peres, « Two Simple Proofs of the Kochen-Specker Theorem », *Journal of Physics A*, 24 (4), 1991, p. L175–L178, et N. David Mermin, « Hidden Variables and the Two Theorems of John Bell », *Reviews of Modern Physics*, 65 (3), 1993, p. 803–815. Pour comparer plusieurs formulations de l’obstruction.
- Adán Cabello, José M. Estebaranz et Guillermo García-Alcaine, « Bell-Kochen-Specker Theorem: A Proof with 18 Vectors », *Physics Letters A*, 212, 1996, p. 183–187. C’est cette configuration que reprend `KochenSpecker.lean`.
- John H. Conway et Simon Kochen, « The Free Will Theorem », *Foundations of Physics*, 36 (10), 2006, p. 1441–1473, puis « The Strong Free Will Theorem », *Notices of the American Mathematical Society*, 56 (2), 2009, p. 226–232. Comparez les hypothèses des deux articles à la façon dont le module encode la dépendance des réponses.
