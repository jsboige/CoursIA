# Provenance et droits des corpus hérités

Trois des six corpus de ce dossier sont **hérités** : ils n'ont pas été produits
par la série, et le dépôt ne disait rien de leur origine ni de leurs droits.
Ce dossier comble ce vide pour `Sudoku_Easy51.txt`, `Sudoku_hardest.txt` et
`Sudoku_top95.txt`. Les trois corpus `Sudoku_gen_*.txt` sont produits par la
série et n'y sont pas traités.

C'est un **constat de provenance et une notice d'attribution** : il constate et
il cite, il ne constitue pas un avis juridique. Chaque affirmation ci-dessous
est de l'une de deux sortes — **mesurée** sur un fichier (empreinte,
comparaison octet à octet) ou **citée** d'une source nommée. Le sort d'un
corpus dont les droits ne sont pas établis appartient au mainteneur du dépôt :
il est signalé dans [Points ouverts](#points-ouverts), il n'est pas tranché ici.
Dossier établi le 30 décembre 2026.

## Vérifier ce dossier

Chaque empreinte de ce dossier est épingleée dans
`scripts/sudoku/core/provenance.py`, qui la compare au fichier du dépôt :

```bash
python scripts/sudoku/core/provenance.py             # sortie lisible
python scripts/sudoku/core/provenance.py --json      # sortie machine
```

La sortie vaut 0 quand les trois corpus sont conformes, 1 sinon ; un écart est
nommé (fichier, contenu, segment) et non seulement constaté. L'organe emprunte
ses définitions aux organes déjà présents plutôt que de les réécrire :

- l'empreinte d'un fichier est `path_profile.fingerprint` — le `sha256` des
  octets, fins de ligne CRLF réduites en LF —, la valeur publiée au §10.2 du
  [document de pré-enregistrement](../../../docs/research/sudoku-frontiere-inference-pre-enregistrement.md) ;
- la liste des corpus hérités et leur dossier viennent de
  `scripts/sudoku/core/corpus.py`.

Deux empreintes, deux usages :

- **empreinte du fichier** : dit si les octets ont changé ;
- **empreinte du contenu** : dit si les grilles ont changé. Chaque grille est
  écrite en notation `0` (le point devient un zéro), une par ligne, avec un
  saut de ligne final ; l'empreinte ne dépend donc ni de la notation ni des
  fins de ligne. Pour un fichier du dépôt, c'est ce que rend
  `tr . 0 < fichier | sha256sum`.

## Les trois corpus

Les trois fichiers sont entrés dans le dépôt ensemble, au commit
`bd282f424a445d36967303c2f7cc7a4042cefdd3` du 17 mai 2024, et n'ont pas été
modifiés depuis.

| Fichier | Grilles | Octets | Notation | Origine | Droits |
|---|---|---|---|---|---|
| `Sudoku_Easy51.txt` | 51 | 4 182 | `0` | [deux origines](#sudoku_easy51txt--deux-origines) | établis pour un segment seulement |
| `Sudoku_hardest.txt` | 11 | 902 | `.` | compilation de Peter Norvig | aucune licence déclarée |
| `Sudoku_top95.txt` | 95 | 7 790 | `.` | liste « top95 » de magictour | domaine public déclaré par le distributeur |

| Fichier | Empreinte du fichier | Empreinte du contenu |
|---|---|---|
| `Sudoku_Easy51.txt` | `95e49fd71fabfb916d0d586a554e0b9fca4b339fb0b54ad853456e885c3dc593` | `95e49fd71fabfb916d0d586a554e0b9fca4b339fb0b54ad853456e885c3dc593` |
| `Sudoku_hardest.txt` | `398e1e5df4f50723078e3b510e00ea7eb9e104c521a9a186b4c20cd066c0459f` | `81d040bf4531135725efbb9066373af7aa2119808c91ca02b3b4607d17e4c6e2` |
| `Sudoku_top95.txt` | `b16eff35fbe41fb7b122f21c5c6ba30b85861b47946d33257070df1a69cddd36` | `2f0dba64ec5d250bb6239189dcc134b099281619ab8ee1c1620bfeeb9f362367` |

Les deux empreintes de `Sudoku_Easy51.txt` sont égales : le fichier est déjà en
notation `0`, avec une grille par ligne et des fins de ligne LF, son contenu
est donc aussi ses octets.

Convention d'indice : l'**indice 0 de la ligne** du fichier, lignes vides et
commentées (`#`) passées. C'est l'indice de `effort_labels.csv` et de
`frontier_v2.charger_corpus`.

## `Sudoku_Easy51.txt` — deux origines

Le fichier porte 51 grilles qui viennent de deux sources différentes ; il n'a
pas d'auteur unique.

**Indice 0 — une grille isolée.** Empreinte du contenu :
`c2a9acea64a5b8ce8c7f2aae6e2af45b60849f24acd93017f7af50ec23559685`.
Cette grille ne figure dans aucune des listes consultées ci-dessous et son
auteur n'est pas établi. La plus ancienne copie publique repérée est le dépôt
[`jsboige/MSMIN4IN32-22-MIN1-Sudoku`](https://github.com/jsboige/MSMIN4IN32-22-MIN1-Sudoku)
(commit `b67bc9e05947`, du 24 janvier 2023 ; seul commit touchant ce
fichier) : son fichier `Puzzles/Sudoku_Easy51.txt` y porte le même identifiant
de blob Git que celui du dépôt (`62ff66b1ac5cfa4cd337bb544a2380be914894b9`),
donc les mêmes octets. Droits : non établis.

**Indices 1 à 50 — le bloc du problème 96 de Project Euler.** Empreinte du
contenu : `42e6745e6dad9c8a35e73254b9e3b5fcfb203995a72f87f5df6cf598f1c47d05`.
Ce sont les cinquante grilles du fichier `sudoku.txt` du
[problème 96 de Project Euler](https://projecteuler.net/problem=96), publié le
27 mai 2005, dans le même ordre ; seul le format diffère, le fichier de Project
Euler écrivant `Grid NN` puis neuf lignes de neuf. Mesuré le 30 décembre 2026 :
la ressource actuelle de Project Euler
(`p096_sudoku.txt`, 4 899 octets, empreinte canonique
`86a5f925807f8a0b9f96bb2924c779b2ce23df4ab0b5a93da78ba94c146b4ecb`) et la
copie `easy50.txt` de Peter Norvig portent toutes deux les mêmes cinquante
grilles, dans le même ordre, que ce bloc.

Droits — cités. La page [« Copyright » de Project Euler](https://projecteuler.net/copyright)
déclare : « All of the main problem content that appears in the Archives and
the Recent problems sections is licensed under a Creative Commons (CC) Licence:
Attribution-NonCommercial-ShareAlike 4.0 International (CC BY-NC-SA 4.0) ».
Elle précise l'attribution attendue : « If you choose to use the content as it
appears on the website, then you could say something like, "The following
problem is taken from Project Euler." »

Droits — ce qui n'est pas tranché par la source. La page ne nomme pas les
fichiers de données, et sa clause de réserve ne les nomme pas davantage :
« All other content, including bonus problem content and the statistics made
available to members, is subject to standard copyright laws and may not be
published or shared elsewhere. » Le rattachement du fichier `sudoku.txt` au
« main problem content » est la lecture la plus naturelle — il est lié par
l'énoncé du problème, qui le décrit —, mais c'est une lecture.

Un détail que la page du problème ne dit pas : elle annonce « fifty different
Su Doku puzzles », et deux grilles du fichier sont identiques (indices 9 et
41, soit les lignes 10 et 42 en numérotation à partir de 1). Ce doublon exact
est mesuré par `scripts/sudoku/core/symmetry.py` et figé par
`scripts/sudoku/tests/test_core_symmetry.py`.

## `Sudoku_hardest.txt` — une compilation sans licence déclarée

Les onze grilles sont celles du fichier `hardest.txt` que Peter Norvig publie
avec son essai [*Solving Every Sudoku Puzzle*](https://norvig.com/sudoku.html) :
le fichier du dépôt est identique octet pour octet à
[`https://norvig.com/hardest.txt`](https://norvig.com/hardest.txt).

L'essai les présente comme une compilation, non comme une création : « eleven
puzzles I found under a search for [hardest sudoku] ». Il nomme l'auteur des
deux premières : « Finnish mathematician Arto Inkala described his 2006 puzzle
as "the most difficult sudoku-puzzle known so far" and his 2010 puzzle as "the
most difficult puzzle I've ever created." », puis les résout sous le libellé
`'Inkala'` — `solve_all(from_file("hardest.txt")[0:2], 'Inkala')`.

Droits : la page de l'essai ne porte **aucune déclaration** de copyright ni de
licence (recherche de `Copyright`, `©` et `licen` dans la copie archivée :
aucune occurrence). Les onze grilles ne sont donc pas établies comme
redistribuables, et leur chaîne de propriété ne l'est pas davantage : Norvig
les tient lui-même d'une recherche sur le web. La licence MIT du dépôt couvre
les travaux du dépôt ; elle ne saurait couvrir ces grilles.

## `Sudoku_top95.txt` — la liste « top95 » de magictour

Les 95 grilles sont celles de la liste « top95 » du site magictour
(`http://magictour.free.fr/top95`), que sa page d'accueil présente comme
« created 2003 by Guenter Stertenbrink and Jean Charles Meyrignac ».

Mesuré le 30 décembre 2026. Le fichier du dépôt est identique octet pour
octet à la copie [`https://norvig.com/top95.txt`](https://norvig.com/top95.txt)
que Norvig publie avec son essai. L'original, tel qu'il répondait ce jour-là,
porte les mêmes 95 grilles et compte un octet de plus (7 791) : la marque de
fin de fichier du DOS (`0x1A`) en dernière position.

L'essai de Norvig renvoie lui-même sa liste à cette adresse : « Here is the
first example from a list of hard puzzles », l'ancre pointant sur
`http://magictour.free.fr/top95`.

Droits — cités. La [page sudoku du site](http://magictour.free.fr/sudoku.htm),
datée « last updated:21thNov.2005 », déclare : « no copyright on this webpage,
on the programs or sudokus ! all my programs are public domain. The sudokus are
gathered from webpages, forums or generated by myself. Some people claim
copyright on sudokus,and some of these might be included in some of my lists ».

Droits — ce que la déclaration ne couvre pas. Elle est celle du **distributeur**,
et l'avertissement qui la suit vient de lui : certaines des grilles ont pu être
publiées ailleurs par des tiers qui les revendiquent. C'est le cas le plus
clair des trois, pas une garantie absolue.

## Points ouverts

Trois constats, qu'aucun n'est tranché par ce dossier :

1. **Attribution manquante.** Les cinquante grilles de Project Euler sont
   redistribuées ici sans la mention que leur licence attend. La notice à
   reproduire figure ci-dessous.
2. **Droits non établis.** Les onze grilles de `Sudoku_hardest.txt` et la
   grille isolée d'`Sudoku_Easy51.txt` n'ont aucune licence connue.
3. **Un bloc à clauses.** Si la lecture CC BY-NC-SA 4.0 est la bonne, le bloc
   Project Euler est soumis à une clause de non-usage commercial et de partage
   dans les mêmes conditions, dans un dépôt sous licence MIT. Conserver le bloc
   sous sa licence avec attribution, le remplacer, ou le retirer, est une
   décision du mainteneur.

Le retrait ou le remplacement d'un corpus modifie les mesures publiées qui
s'appuient sur lui (par exemple `effort_labels.csv`) : ce dossier ne le fait
pas et ne le propose pas.

## Notice d'attribution

Texte à reproduire là où les corpus sont présentés :

> The following problem is taken from Project Euler. Les grilles d'indices 1
> à 50 de `Sudoku_Easy51.txt` sont extraites du problème 96 de Project Euler
> (https://projecteuler.net/problem=96) ; ce contenu est publié sous licence
> Creative Commons Attribution - Pas d'Utilisation Commerciale - Partage dans
> les Mêmes Conditions 4.0 International (CC BY-NC-SA 4.0).
>
> Les 95 grilles de `Sudoku_top95.txt` proviennent de la liste « top95 » du
> site magictour (http://magictour.free.fr/top95), que son distributeur
> déclare du domaine public.
>
> Les 11 grilles de `Sudoku_hardest.txt` sont la compilation publiée par
> Peter Norvig avec l'essai « Solving Every Sudoku Puzzle »
> (https://norvig.com/sudoku.html) ; aucune licence n'est déclarée pour elles.

## Sources

Pages et fichiers consultés le 30 décembre 2026. Les copies consultées sont
archivées dans le gisement bibliographique privé, rayon `Sudoku` ; l'essai de
Norvig l'était déjà, rayon `Constraint Programming`.

| Source | Adresse | Ce qui en est retenu |
|---|---|---|
| Project Euler, problème 96 | https://projecteuler.net/problem=96 | date de publication, description du fichier `sudoku.txt` |
| Project Euler, fichier du problème 96 | https://projecteuler.net/project/resources/p096_sudoku.txt | les cinquante grilles, et leur empreinte canonique |
| Project Euler, page « Copyright » | https://projecteuler.net/copyright | licence du contenu des problèmes, mention d'attribution, clause de réserve |
| Peter Norvig, *Solving Every Sudoku Puzzle* | https://norvig.com/sudoku.html | provenance des listes qu'il distribue ; absence de déclaration de licence |
| Peter Norvig, `easy50.txt` | https://www.norvig.com/easy50.txt | copie des cinquante grilles de Project Euler |
| Peter Norvig, `hardest.txt` | https://www.norvig.com/hardest.txt | fichier identique à `Sudoku_hardest.txt` |
| Peter Norvig, `top95.txt` | https://www.norvig.com/top95.txt | fichier identique à `Sudoku_top95.txt` |
| magictour, `top95` | http://magictour.free.fr/top95 | l'original : mêmes grilles, un octet de plus |
| magictour, page sudoku | http://magictour.free.fr/sudoku.htm | déclaration de domaine public et sa réserve |
| magictour, page d'accueil | http://magictour.free.fr/ | date de création et créateurs du site |
| copie dans `jsboige/MSMIN4IN32-22-MIN1-Sudoku` | https://github.com/jsboige/MSMIN4IN32-22-MIN1-Sudoku/blob/b67bc9e05947/Puzzles/Sudoku_Easy51.txt | plus ancienne copie publique repérée du fichier entier ; même blob Git |
| copie dans `touikss/cross-paradigm-solver-benchmark` | https://github.com/touikss/cross-paradigm-solver-benchmark/blob/main/data/sudoku/easy51.txt | copie tierce du fichier entier ; même blob Git |

Une empreinte indépendante pour le bloc Project Euler : l'Internet Archive a
capturé le 13 novembre 2007 le fichier `sudoku.txt` de Project Euler
(`https://web.archive.org/web/20071113095131/http://projecteuler.net/project/sudoku.txt`)
et publie pour cette capture la valeur `digest`
`FTSGK7COMTREV43BTPPUV6ZS7P3IENXL` — le SHA-1 de ses octets en base 32,
reproduit sur la copie capturée. Ce fichier et la ressource actuelle ne
diffèrent que par leurs fins de ligne (CRLF contre LF) : même empreinte
canonique, mêmes cinquante grilles.
