# Conway en Lean — jusqu’où peut-on prédire le Jeu de la Vie ?

[↑ Jeu de la Vie](../README.md) · [Lean](../../README.md) · [English](README.en.md)

Posez trois cellules vivantes côte à côte sur une grille vide. À la génération suivante, la rangée se dresse en colonne. Encore un pas et la rangée revient. Vous connaissez désormais l’état du monde à la millionième génération. Pour y parvenir, vous avez remplacé un million de calculs par une observation sur la période du clignotant.

Un planeur complique aussitôt cette prédiction. Il retrouve sa forme au bout de quatre générations, une case plus loin sur la diagonale. Si l’on ne garde en mémoire que la forme, on peut avoir raison sur chaque cellule du dessin et se tromper sur **l’endroit où le dessin se trouve**. C’est la difficulté qui relie ici le jeu sur papier, les expériences en Python et les preuves de correction de Hashlife en Lean.

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture).

- **Pour jouer le premier tour à la main**, suivez [les règles](#de-la-règle-au-mouvement), puis choisissez un motif dans [l’archive](patterns/README.md).
- **Pour étudier le calcul rapide**, comparez [les mesures Python](#ce-que-le-cache-économise) et [les théorèmes de correction](#du-centre-à-la-grille-entière). Le même planeur permet de lire les deux.
- **Pour explorer d’autres travaux de Conway**, partez d’un [programme fait de fractions](#calculer-avec-des-fractions) ou d’une [contradiction de parité](#colorier-des-directions).

## Parcours principal — De la découverte à l’expérimentation

| Étape | Source | Ce qu'on y apprend | Public | Pour approfondir |
|---|---|---|---|---|
| 01 | [La règle de vie](Conway/Life.lean) | Calculer une génération simultanément et reconnaître le retour d’une configuration. | Découverte | [GOL-01](../GOL-01-Regles-Vie-Lean-Python.ipynb) |
| 02 | [Oscillateurs](Conway/Life/Oscillators.lean) et [vaisseaux](Conway/Life/Spaceships.lean) | Préciser si l’on attend un retour à l’identique ou à une translation près. | Découverte | [GOL-03 en Lean](../GOL-03-Vie-Native.ipynb) |
| 03 | [Lecture des motifs RLE](Conway/Life/RLE.lean) | Retrouver les cellules vivantes dans un texte qui décrit des suites de cases. | Licence | [GOL-05, visite des motifs](../GOL-05-Pattern-Tour.ipynb) |
| 04 | [Recherche d’un translateur](Conway/Life/Translateur.lean) | Comparer un exemple qui marche à une recherche exhaustive dans une boîte finie. | Licence | [Certificat Lean](../GOL-08b-Certificat-Translateur-Lean.ipynb) |
| 05 | [MacroCell](Conway/Life/MacroCell.lean) et [Hashlife](Conway/Life/Hashlife.lean) | Découper l’espace en carrés emboîtés, puis avancer de plusieurs générations en un saut. | Master | [Expériences Python](scripts/README.md) |
| 06 | [Preuves de correction](Conway/Life/HashlifeCorrectness.lean) | Déterminer ce qu’un saut conserve et comment replacer son résultat dans la grille. | Recherche | [GOL-07](../GOL-07-Hashlife-Correctness.ipynb) |

### De la règle au mouvement

Une case vide naît si elle a trois voisines vivantes. Une case vivante survit si elle en a deux ou trois. La notation **B3/S23** condense ces deux clauses. Pour la rangée de départ, chaque extrémité n’a qu’une voisine vivante et s’éteint. La cellule centrale en a deux et survit. Au-dessus et au-dessous d’elle, deux naissances donnent la colonne. Toute la décision se prend sur la génération précédente.

Dans [Life.lean](Conway/Life.lean), lisez `blinker_step`, puis `blinker_period_two`. Le premier résultat décrit le passage à la colonne, le second le retour au point de départ. Sur le planeur, `glider_spaceship` ajoute un déplacement $(1,-1)$ à la période. On peut alors prédire le déplacement après plusieurs périodes par addition, comme le fait `evolve_spaceship_mul` dans [HashlifeCorrectness.lean](Conway/Life/HashlifeCorrectness.lean).

### Du motif au certificat

Le [carnet de synthèse](../GOL-06-Translateur-Life.ipynb) inverse la question. Fixons le déplacement et le délai. Existe-t-il un motif qui les réalise ? Dans [Translateur.lean](Conway/Life/Translateur.lean), `family 3 5` parcourt les configurations non vides d’au plus cinq cellules dans un carré de trois cases de côté. Le planeur fournit un témoin pour la diagonale en quatre pas. Pour un déplacement de deux cases sur un axe en trois pas, `no_translator_two_thirds_c` exclut toute la famille. La taille de la boîte et la population maximale font partie de la conclusion que l’on peut en tirer.

[GOL-08](../GOL-08-Loi-II-Translateur-Life.ipynb) pousse la recherche Python jusqu’au carré de cinq cases de côté et épuise 68 405 possibilités. Même en accordant un quatrième pas pour avancer de deux cases sur un axe, on ne trouve toujours rien dans cette famille. Or le [vaisseau léger](Conway/Life/Spaceships.lean) réalise ce déplacement. Avec ses neuf cellules vivantes, il échappe d’emblée au filtre sur la population.

Le passage aux grands dessins demande une autre précaution. Le fichier que l’on charge est-il bien le motif dont parle l’énoncé ? Confrontez [les provenances et les périodes](patterns/README.md) aux déclarations de [Pillars.lean](Conway/Life/Pillars.lean).

- `unitcellRLE` lit [le motif p5760](patterns/p5760unitlifecell.rle). La période observée sur un tore de côté 500 concerne ce fichier. La cellule de Beluchenko de période 4 096 est une autre construction.
- Pour [le métapixel OTCA](patterns/otcametapixel.rle) et [la machine de Turing de Rendell](patterns/turingmachine.rle), les preuves de naissance sur un site précis permettent d’écarter un état immobile. Vérifier le cycle annoncé du métapixel demanderait de retrouver tout le motif après 35 328 générations.
- Les déclarations `gemini_witness` et `cpu_witness` utilisent encore des grilles vides. Le fichier Gemini se récupère séparément suivant les indications de l’archive. Ces deux déclarations laissent ouverte la vérification des constructions annoncées.

## Approfondissements — Licence et master

### Conception de Conway.Life

Pour le calcul de référence, une grille est une liste de couples d’entiers. Deux listes peuvent décrire les mêmes cellules dans des ordres différents. [GridCanonical](Conway/Life/GridCanonical.lean) donne une forme triée sans doublons qui permet de comparer ces descriptions.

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

### Ce que le cache économise

Dans le [moteur Python](scripts/hashlife.py), deux appels qui assemblent les mêmes quadrants peuvent retrouver le même objet en mémoire. Le [premier script de mesure](scripts/novelty_probe.py) compte les nœuds distincts au fil du temps. Le [second](scripts/axis_orthogonality_probe.py) suit aussi leur position dans un repère fixe et compte les accès au cache. Tous deux commencent par comparer le moteur rapide à la règle élémentaire sur les premières générations.

Sur les points de mesure allant jusqu’à la génération 2 048, le front du canon de Gosper progresse de 0,243 case par génération, celui du pentomino R de 0,242. Les deux motifs gagnent du terrain presque au même rythme. Pourtant, sur l’intervalle le plus coûteux de chacun, le cache de `join` manque sa cible 483 fois pour le canon, 25 354 fois pour le pentomino. Le canon réutilise les structures qu’il émet. Le pentomino traverse une phase où il faut en construire beaucoup de nouvelles.

Le planeur pousse la distinction plus loin. Sa population reste constante, son front avance d’un quart de case par génération et le cache réutilise fréquemment ses calculs. Consultez [le protocole et les résultats](scripts/README.md) pour les seuils et les fenêtres de mesure. Le [carnet sur la perplexité structurelle](../GOL-09-Perplexite-Structurelle-Hashlife.ipynb) et [Perplexity.lean](Conway/Life/Perplexity.lean) prolongent la question de la répétition à plusieurs échelles.

## Installation et prérequis

Depuis `conway_lean/`, les expériences suivantes utilisent Python 3 et les modules fournis dans `scripts/`. Les résultats dépendent du choix des motifs et des générations observées.

```bash
python scripts/novelty_probe.py
python scripts/axis_orthogonality_probe.py
```

Pour vérifier les sources formelles, installez Elan et suivez le [fichier de version](lean-toolchain). Le [projet Lake](lakefile.lean) utilise Lean et Mathlib 4.33.0 et inclut les modules anglais dans la compilation. Le premier téléchargement du cache Mathlib demande du réseau et de l’espace disque.

```bash
lake exe cache get
lake build
```

Commencez par [Conway.lean](Conway.lean) pour les imports et [Conway_en.lean](Conway_en.lean) pour leur pendant anglais. La [matrice Lean du dépôt](../../../../../.github/workflows/lean-ci-matrix.yml) automatise la compilation. Lean peut accepter une déclaration contenant `sorry`. Pour repérer les obligations restantes, complétez le build par le [compteur du dépôt](../../../../../scripts/lean/count_code_sorry.py) qui écarte les occurrences en commentaire et distingue les traductions.

## Pour aller plus loin — Recherche

### Du centre à la grille entière

Dans [HashlifeCorrectness.lean](Conway/Life/HashlifeCorrectness.lean), commencez par `hashlifeResult_central_correct`. Pour une cellule bien formée de niveau $k+2$, le calcul restitue le carré central de côté $2^{k+1}$ après $2^k$ générations. L’hypothèse de bonne formation compte. Le [socle de la preuve](Conway/Life/HashlifeCorrectness/Foundation.lean) conserve un contre-exemple à une version trop générale. Le pas inductif P4 assemble des fenêtres qui se chevauchent. On peut en étudier [le coin nord-ouest](Conway/Life/HashlifeCorrectness/Walls/NW.lean) avant de suivre `p4_succ_membership`.

P5 pose la question de la grille entière. Pour lire les résultats, comparez le nom de la fonction à gauche de l’égalité et les hypothèses qui la précèdent.

| Théorème | Fonction étudiée | Portée |
|---|---|---|
| `hashlife_correct` | `evolveHashlifeFast` | Le cadre fixe exige `BoxAssezGrand`. Sur une grille non vide, elle limite l’horizon à deux générations quand le saut en demande au moins huit. C’est la contradiction de `p5_large_n_hyps_unsat`. |
| `hashlife_correctN` | `evolveHashlifeFast` | Pour chaque instant de référence jusqu’à l’horizon, le carré correspondant doit satisfaire `jumpCaptured`. Le cas du grand saut est traité par `p5_large_n_jumpN`. |
| `evolveHashlifeFastAtN_correct_uncond` | `evolveHashlifeFastAtN` | L’égalité avec `evolve` vaut pour toute grille et tout horizon. Cette variante recalcule le cadre à partir du temps restant et adapte la durée du saut. |

[JumpCapture.lean](Conway/Life/JumpCapture.lean) donne un sens précis à la capture. À la fin du saut, toutes les cellules vivantes doivent tenir dans la fenêtre conservée. Le bloc et le planeur fournissent des exemples positifs. `jumpCaptured_not_trivial` montre comment cette condition peut échouer.

Pour la variante recadrée, ouvrez [Hashlife.lean](Conway/Life/Hashlife.lean) à `guardAt_viable_glider`. Pour huit générations du planeur, le cadre choisi atteint le niveau cinq et le saut de huit est possible. Si le test échoue, `evolveHashlifeFastAtAuxN` peut appeler directement `evolve`. L’égalité démontrée porte donc sur le résultat de la fonction, sans garantir un gain de temps.

### Ce qui reste à prouver pour le cadre initial

Une obligation subsiste dans [HashlifeMarginFragment.lean](Conway/Life/HashlifeMarginFragment.lean). Le corps de `hashlife_correct_margin` contient `sorry`, repris dans [sa traduction](Conway/Life/HashlifeMarginFragment_en.lean). L’énoncé revient à `evolveHashlifeFast`. Il suppose `centralCorrect` et une marge appelée `supportInMargin`. Un peu plus haut, `supportInMargin_trivial` montre que cette dernière condition est toujours satisfaite. Elle ne permet donc pas, à elle seule, de retenir les motifs qui restent dans le cadre. Les résultats sur la capture et la preuve de la variante recadrée permettent de mesurer précisément ce qui manque à cet argument.

### Calculer avec des fractions

[GOL-10](../GOL-10-Fractran.ipynb) propose un autre jeu de règles locales. En [FRACTRAN](Conway/Fractran.lean), on multiplie le nombre courant par la première fraction de la liste qui donne un entier. Avec pour seul choix $3/2$, on passe de deux à trois, puis on s’arrête. Retrouvez cette trace dans [FractranLemmas](Conway/FractranLemmas.lean). Comparez-la aux trajectoires de [CollatzLike](Conway/CollatzLike.lean) et aux réécritures de [Combinators](Conway/Combinators.lean). Chaque exemple invite à préciser ce que l’on a démontré au-delà d’une exécution particulière.

### Colorier des directions

[KochenSpecker.lean](Conway/KochenSpecker.lean) reprend l’argument de Cabello, Estebaranz et García-Alcaine. Il faudrait choisir une direction dans chacun de neuf contextes, avec le même choix de couleur lorsqu’une direction réapparaît. Compter par contexte donne neuf occurrences sélectionnées. Compter par direction donne un nombre pair, puisque chaque direction appartient à deux contextes.

[FreeWillTheorem.lean](Conway/FreeWillTheorem.lean) traduit cette contradiction en contrainte sur les fonctions de réponse déterministes. SPIN impose la coloration, TWIN relie les réponses des deux observateurs et la forme de la fonction encode MIN. Lisez la preuve finale pour repérer les hypothèses effectivement utilisées. La condition SPIN du côté d’Alice suffit déjà à obtenir la contradiction dans cet encodage.

Une autre voie part du [score CHSH classique](Conway/CHSH.lean), de valeur absolue deux pour les réponses déterministes. Suivez [le mélange de stratégies](Conway/CHSHRandomized.lean), [la borne quantique](Conway/CHSHQuantum.lean) et [le calcul matriciel](Conway/CHSHLandau.lean) avant de revenir au [lien avec les réponses locales](Conway/CHSHFreeWill.lean). Le [pilote de revue humaine](https://github.com/jsboige/CoursIA/issues/13106) porte d’abord sur CHSH et CHSHQuantum. Aucun avis signé n’est consigné ici. L’acte attendu précise le nom et l’affiliation du relecteur, la date, les modules examinés, les contrôles de structure, de preuve et de traduction, puis le verdict.

## Ressources — Tous niveaux

### Modules

- [Doomsday](Conway/Doomsday.lean) et [ses lemmes](Conway/DoomsdayLemmas.lean) pour le calendrier, [Look-and-Say](Conway/LookAndSay.lean) et [les conversions de chiffres](Conway/LookAndSayLemmas.lean) pour le passage d’une description à la suivante.
- [Nim](Conway/Nim.lean) pour les positions gagnantes et [Angel](Conway/Angel.lean) pour dénombrer les déplacements possibles. [MathlibMap](Conway/MathlibMap.lean) situe les outils de la bibliothèque.
- [Cône d’influence](Conway/Life/LightCone.lean), [géométrie de la fenêtre](Conway/Life/ConeGeometry.lean), [mémoïsation](Conway/Life/HashlifeMemo.lean) et [comparaisons avec la référence](Conway/Life/Computation.lean) pour reprendre la preuve par ses composants.

### Références

- Pour les jeux, Bouton, *Nim, a Game with a Complete Mathematical Theory* (1901–1902), puis Conway, *On Numbers and Games* (1976) et *The Angel Problem* (1996).
- Pour les suites et le calcul, Conway, *The Weird and Wonderful Chemistry of Audioactive Decay* (1986) et *FRACTRAN* (1987).
- Pour la Vie, Gardner, *Scientific American* (octobre 1970), Rendell, *A Universal Turing Machine in Conway’s Game of Life* (2002), et Rokicki, *An Algorithm for Compressing Space and Time* (2006).
- Pour la contextualité, Kochen et Specker (1967), Peres (1991), Mermin (1993), Cabello, Estebaranz et García-Alcaine (1996), puis Conway et Kochen, *The Free Will Theorem* (2006) et *The Strong Free Will Theorem* (2009).
