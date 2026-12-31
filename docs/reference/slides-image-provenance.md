# Provenance des images des decks Slidev — census (étape 0 de #28828)

REFERENCE — page **générée** : ne pas l'éditer à la main. Régénérer par

```bash
python slides/_tools/image_provenance.py
```

La table complète, une ligne par image, est dans
[`slides-image-provenance.tsv`](slides-image-provenance.tsv) ; les jugements s'écrivent dans
`slides/_tools/image_provenance_declarations.tsv`, que l'organe relit et refuse dès qu'une
ligne contredit l'arbre.

## Ce que mesure ce census

L'univers est **l'image qu'un lecteur voit** : tout fichier d'image qu'un `slides.md`
référence. Une image présente sur le disque mais montrée par aucun deck n'est pas une ligne
du census ; elle est comptée par deck, pour qu'une tranche sache ce qu'elle laisse dehors.

Sept colonnes, celles que l'EPIC demande :

| Colonne | Mesuré ou déclaré | Ce qu'elle dit |
|---|---|---|
| `image`, `deck` | mesuré | le fichier et son deck |
| `diapositive_slidev` | mesuré | les diapositives du deck qui montrent l'image |
| `diapositive_pptx` | reconstitué | la diapositive du PPTX d'origine, quand le cumul tient |
| `porteur` | mesuré | par quelle voie le fichier est entré dans l'arbre |
| `origine` | déclaré | la source nommée par le deck (texte `alt`) ou par une déclaration |
| `licence_etablie` | déclaré | `oui` seulement sur déclaration ; `non` par défaut |
| `remplacable` | déclaré | `oui` / `non` / `nc` (non tranché), jamais déduit |

## Méthode — et ce qu'elle ne mesure pas

Un `img_NNN` est un **média embarqué du PPTX**, copié par le convertisseur
`slides/_tools/pptx_to_marp.py` (retiré en #21361) depuis les médias extraits par
`slide_tools.extract_images`, lors d'un seul commit, la baseline `29531827cf9`
(679 ajouts, par aucun autre commit). Cinq `img_*` au nom descriptif sont
entrés plus tard par quatre commits (`img_pptx_52_aspirateur.png`, `img_pptx_53_belief.png`,
`img_043_local_search.png`, `img_robot_extracted.png`, `img_ga_8queens_solution.png`) :
l'organe les classe `nomme`, jamais `PPTX-media`. Ce n'est pas une découpe de page : aucun
`img_*` du deck 06 ne s'apparie aux rendus `pptx-reference/` (corrélation normalisée
maximale 0,89 sur 12 images essayées à sept échelles, pour un seuil de 0,98).

La diapositive PPTX d'origine se reconstitue en cumulant les `image_count` de
`extracted/inventory.json`. Elle n'est publiée que jusqu'au premier rang manquant sur le
disque — un fichier retiré décale tous les suivants, et l'organe préfère ne rien dire
plutôt que déplacer une image sur une mauvaise diapositive. Un deck est dit **certifié**
quand il porte exactement les `total_images` rangs de son inventaire.

**Pourquoi un deck est partiel.** Des médias sont sortis du dossier `images/` depuis la
baseline. Mesure du 27 novembre 2026 (`git ls-tree -r` de la baseline contre l'arbre) : 56 des
679 chemins ont quitté `images/` — 38 déplacés vers `public/images/` à nom et contenu identiques
(deck 01), 2 doublons retirés dont le contenu reste sous un autre nom (deck 01), 2 renommés
`slide_20_img_*` (deck 07), 14 retirés sans descendant (02 : 1, 08 : 3, S3 : 10).

Dans l'arbre courant, `01-introduction` en manque 2, `02-resolution-problemes` en manque 1,
`03-logique` en manque 6, `04-probabilites` en manque 46, `08-ia-generative` en manque 3,
`S3-acculturation` en manque 12 : rangs annoncés par l'inventaire qu'aucun fichier `img_NNN` ne
porte. `rang_manquant` mesure un retrait dans l'arbre (ou un rang jamais extrait), pas une
erreur de l'organe.

Témoin à réponse connue, rejoué par `pytest tests/test_image_provenance.py -k temoin` : un mot
de contenu de l'`alt` se retrouve dans le texte de la diapositive PPTX reconstituée **98 fois
sur 168 essais**, contre **21** pour une diapositive tirée au hasard (graine 7, 4 decks
certifiés). Sans cet écart, deux erreurs de cumul pourraient se compenser sans qu'on le voie.
L'écart agrégé ne dit pas qu'il tient deck par deck :

| Deck certifié | Essais | Touches | Hasard tiré | Hasard attendu | P(≥ ces touches) au hasard | Témoin |
|---|---|---|---|---|---|---|
| `05-theorie-des-jeux` | 47 | 19 | 2 | 3.0 | 2.6e-13 | soutient |
| `06-apprentissage` | 69 | 40 | 11 | 5.6 | 2.3e-31 | soutient |
| `S1-argumentation` | 8 | 1 | 1 | 0.3 | 0.247 | non concluant |
| `S2-ia-exploratoire-symbolique` | 44 | 38 | 7 | 9.3 | 2.1e-30 | soutient |

« Hasard tiré » est la part de chaque deck dans les 21 du tirage au sort ; « hasard attendu »
est l'espérance exacte du même tirage ; la colonne suivante est la probabilité d'obtenir au
moins autant de touches par hasard. Le témoin **soutient** un deck tant que cette probabilité
reste au plus de 1 %.

Sur `S1-argumentation` (1 touche sur 8 essais), le témoin est **non concluant** : la
certification « PPTX » de ce deck repose sur le compte des rangs, pas sur le témoin.

**Première piste d'origine, pour une image nommée à la main** : son commit d'entrée.

```bash
git log --diff-filter=A --format='%h %ad %s' --date=short -- slides/<deck>/<chemin>
```

C'est ainsi que les déclarations déjà versées ont été établies : les six images du deck 07
viennent d'un seul commit, `554062be033`, qui les dit « from Wikimedia Commons » ; les deux
QR codes d'Argumentum encodent la même URL ; le robot du deck S3 est extrait de son PPTX
(`05cba7e95fd`). Un commit qui nomme la source établit l'origine ; il n'établit pas la
licence par fichier, et c'est la distinction que portent les deux colonnes.

**Ce que l'arbre ne porte pas** : l'auteur d'une figure et sa licence. Un média du PPTX
peut être un schéma maison comme une figure recopiée d'un manuel ; seul un texte qui nomme
sa source, ou une déclaration, l'établit. La colonne `origine` reste donc vide pour la
grande majorité, et c'est la mesure, pas un oubli.

## Résultat — un deck, une ligne

| Deck | Images référencées | Origine non établie | Origine déclarée, licence non établie | Hors EPIC | Porteurs | PPTX | Médias PPTX non montrés | Sur disque, non référencées | Retirées (déclarées) |
|---|---|---|---|---|---|---|---|---|---|
| 01-introduction | 38 | 38 | 0 | 0 | PPTX-media 34, PPTX-rendu 4 | partiel (38/40) | 4 | 43 | 0 |
| 02-resolution-problemes | 52 | 48 | 0 | 4 | PPTX-media 46, genere 4, nomme 2 | partiel (55/56) | 9 | 106 | 0 |
| 03-logique | 40 | 0 | 33 | 7 | PPTX-media 38, nomme 2 | partiel (39/45) | 1 | 67 | 0 |
| 04-probabilites | 64 | 57 | 0 | 7 | PPTX-media 57, genere 7 | partiel (64/110) | 7 | 105 | 0 |
| 05-theorie-des-jeux | 47 | 46 | 0 | 1 | PPTX-media 47 | certifié | 7 | 36 | 0 |
| 06-apprentissage | 114 | 107 | 3 | 4 | PPTX-media 109, nomme 5 | certifié | 31 | 159 | 0 |
| 07-elargissements | 8 | 2 | 6 | 0 | PPTX-media 2, nomme 6 | — | — | 37 | 0 |
| 08-ia-generative | 33 | 33 | 0 | 0 | PPTX-media 33 | partiel (33/36) | 0 | 20 | 0 |
| 09-traitement-automatique-langues | 0 | 0 | 0 | 0 | — | — | — | 6 | 0 |
| S1-argumentation | 20 | 19 | 0 | 1 | PPTX-media 9, nomme 11 | certifié | 0 | 30 | 0 |
| S2-ia-exploratoire-symbolique | 54 | 54 | 0 | 0 | PPTX-media 54 | certifié | 0 | 54 | 0 |
| S3-acculturation | 125 | 118 | 3 | 4 | PPTX-media 120, genere 1, nomme 4 | partiel (123/135) | 3 | 66 | 0 |
| S4-trading-algorithmique | 0 | 0 | 0 | 0 | — | — | — | 243 | 0 |

**595 images référencées** : 522 d'origine non établie, 45 d'origine déclarée sans licence
établie, hors EPIC. Les fichiers d'image qu'aucun `slides.md` ne montre sont hors du census,
comptés par deck dans la colonne « Sur disque, non référencées » du tableau.

**62 médias du PPTX sont sur le disque sans être montrés** par le `slides.md` de leur deck
(`06-apprentissage` en porte 31) : un lecteur du PPTX les voit, pas un lecteur du deck. Ils ont
leur propre colonne et restent compris dans « sur disque, non référencées » ; l'univers des
lignes est l'image montrée.

## La liste — images dont l'origine n'est pas établie

C'est elle qui ouvre les tranches. Une image en sort par une déclaration qui nomme son
origine **et** une licence claire.

### 01-introduction — 38 image(s)

`img_002.png`, `img_004.png`, `img_005.jpg`, `img_006.jpg`, `img_007.png`, `img_008.png`, `img_009.png`, `img_010.png`, `img_011.jpg`, `img_012.png`, `img_013.png`, `img_014.png`, `img_015.png`, `img_016.png`, `img_017.png`, `img_018.png`, `img_019.png`, `img_020.png`, `img_021.png`, `img_023.png`, `img_027.jpg`, `img_028.png`, `img_029.png`, `img_030.png`, `img_031.png`, `img_032.png`, `img_033.png`, `img_034.png`, `img_035.png`, `img_036.png`, `img_037.png`, `img_038.png`, `img_039.png`, `img_040.png`, `slide-25.png`, `slide-27.png`, `slide-28.png`, `slide-29.png`

### 02-resolution-problemes — 48 image(s)

`img_001.png`, `img_002.png`, `img_003.png`, `img_004.png`, `img_005.png`, `img_006.png`, `img_007.png`, `img_009.png`, `img_010.png`, `img_013.png`, `img_014.png`, `img_016.png`, `img_017.png`, `img_018.png`, `img_019.png`, `img_020.png`, `img_021.png`, `img_022.png`, `img_023.png`, `img_024.png`, `img_025.png`, `img_026.png`, `img_027.png`, `img_028.png`, `img_032.png`, `img_033.gif`, `img_035.png`, `img_036.png`, `img_037.png`, `img_038.png`, `img_040.png`, `img_042.png`, `img_043.png`, `img_043_local_search.png`, `img_044.png`, `img_045.png`, `img_046.png`, `img_047.png`, `img_048.png`, `img_049.png`, `img_050.png`, `img_051.png`, `img_052.png`, `img_053.png`, `img_054.png`, `img_055.png`, `img_056.png`, `img_ga_8queens_solution.png`

### 04-probabilites — 57 image(s)

`img_001.png`, `img_002.png`, `img_003.png`, `img_004.png`, `img_005.png`, `img_006.png`, `img_007.png`, `img_008.png`, `img_009.png`, `img_010.png`, `img_011.png`, `img_012.png`, `img_013.png`, `img_014.png`, `img_015.png`, `img_016.png`, `img_017.png`, `img_018.png`, `img_019.png`, `img_020.png`, `img_023.png`, `img_024.png`, `img_027.jpg`, `img_029.png`, `img_032.png`, `img_033.png`, `img_034.png`, `img_035.png`, `img_037.png`, `img_038.png`, `img_039.png`, `img_040.png`, `img_045.png`, `img_046.png`, `img_047.png`, `img_048.png`, `img_049.png`, `img_050.png`, `img_057.png`, `img_058.png`, `img_059.png`, `img_060.png`, `img_061.png`, `img_062.png`, `img_063.png`, `img_064.png`, `img_072.png`, `img_073.png`, `img_075.png`, `img_076.png`, `img_085.png`, `img_086.png`, `img_090.png`, `img_093.png`, `img_098.png`, `img_108.png`, `img_109.png`

### 05-theorie-des-jeux — 46 image(s)

`img_004.png`, `img_006.png`, `img_007.png`, `img_008.png`, `img_009.png`, `img_010.png`, `img_011.png`, `img_012.png`, `img_013.png`, `img_014.png`, `img_015.png`, `img_016.png`, `img_017.png`, `img_018.png`, `img_019.png`, `img_020.png`, `img_021.png`, `img_025.png`, `img_026.png`, `img_027.png`, `img_028.png`, `img_029.png`, `img_030.png`, `img_031.png`, `img_032.png`, `img_033.png`, `img_034.png`, `img_035.png`, `img_036.png`, `img_037.png`, `img_039.png`, `img_040.png`, `img_041.png`, `img_042.png`, `img_043.png`, `img_044.png`, `img_045.png`, `img_046.png`, `img_047.png`, `img_048.png`, `img_049.png`, `img_050.png`, `img_051.png`, `img_052.png`, `img_053.png`, `img_054.png`

### 06-apprentissage — 107 image(s)

`img_001.png`, `img_002.png`, `img_003.png`, `img_004.png`, `img_005.png`, `img_006.png`, `img_008.png`, `img_009.png`, `img_010.png`, `img_011.png`, `img_014.png`, `img_015.png`, `img_018.png`, `img_019.png`, `img_022.png`, `img_023.png`, `img_025.png`, `img_026.png`, `img_027.png`, `img_028.png`, `img_029.png`, `img_030.png`, `img_033.png`, `img_034.png`, `img_035.jpg`, `img_036.png`, `img_037.png`, `img_038.png`, `img_039.png`, `img_040.png`, `img_041.png`, `img_042.png`, `img_043.png`, `img_044.png`, `img_045.png`, `img_046.png`, `img_047.png`, `img_048.png`, `img_049.png`, `img_050.png`, `img_051.png`, `img_052.png`, `img_053.png`, `img_054.png`, `img_055.png`, `img_056.png`, `img_057.png`, `img_058.png`, `img_059.png`, `img_060.png`, `img_061.png`, `img_062.png`, `img_063.jpg`, `img_064.jpg`, `img_065.png`, `img_066.png`, `img_067.png`, `img_068.png`, `img_069.png`, `img_070.png`, `img_071.png`, `img_072.png`, `img_073.png`, `img_074.png`, `img_080.png`, `img_081.png`, `img_083.png`, `img_084.png`, `img_085.png`, `img_088.png`, `img_089.png`, `img_090.png`, `img_091.png`, `img_092.png`, `img_093.png`, `img_098.png`, `img_099.png`, `img_100.png`, `img_101.png`, `img_105.png`, `img_106.png`, `img_109.png`, `img_110.png`, `img_111.png`, `img_112.png`, `img_113.png`, `img_114.png`, `img_115.png`, `img_116.png`, `img_117.png`, `img_124.png`, `img_125.png`, `img_126.png`, `img_127.png`, `img_128.png`, `img_129.png`, `img_130.png`, `img_131.png`, `img_132.png`, `img_133.png`, `img_134.png`, `img_135.png`, `img_136.png`, `img_137.gif`, `img_138.png`, `img_139.png`, `img_140.png`

### 07-elargissements — 2 image(s)

`slide_20_img_000.png`, `slide_20_img_001.png`

### 08-ia-generative — 33 image(s)

`img_001.png`, `img_002.png`, `img_003.png`, `img_004.png`, `img_005.png`, `img_006.png`, `img_007.png`, `img_008.png`, `img_009.png`, `img_010.png`, `img_011.png`, `img_012.png`, `img_013.png`, `img_015.png`, `img_016.png`, `img_017.png`, `img_018.jpg`, `img_019.jpg`, `img_020.png`, `img_021.png`, `img_022.jpg`, `img_023.png`, `img_024.png`, `img_026.png`, `img_027.png`, `img_028.png`, `img_029.png`, `img_031.jpg`, `img_032.png`, `img_033.png`, `img_034.png`, `img_035.png`, `img_036.png`

### S1-argumentation — 19 image(s)

`aristotle_bust.jpg`, `circular_reasoning.png`, `debate_pyramid.png`, `ethos_pathos_logos.png`, `fallacy_ad_hominem.png`, `fallacy_straw_man.png`, `ibis_argument_graph.png`, `img_001.jpg`, `img_002.png`, `img_003.jpg`, `img_004.png`, `img_005.png`, `img_006.png`, `img_007.png`, `img_008.png`, `img_009.png`, `inductive_deductive.png`, `modus_barbara.png`, `toulmin_model.gif`

### S2-ia-exploratoire-symbolique — 54 image(s)

`img_001.jpg`, `img_002.png`, `img_003.png`, `img_004.jpg`, `img_005.jpg`, `img_006.png`, `img_007.jpg`, `img_008.png`, `img_009.jpg`, `img_010.jpg`, `img_011.png`, `img_012.jpg`, `img_013.png`, `img_014.png`, `img_015.png`, `img_016.png`, `img_017.png`, `img_018.png`, `img_019.png`, `img_020.png`, `img_021.png`, `img_022.png`, `img_023.png`, `img_024.png`, `img_025.png`, `img_026.png`, `img_027.png`, `img_028.png`, `img_029.png`, `img_030.png`, `img_031.png`, `img_032.png`, `img_033.png`, `img_034.png`, `img_035.png`, `img_036.png`, `img_037.png`, `img_038.png`, `img_039.png`, `img_040.png`, `img_041.png`, `img_042.png`, `img_043.png`, `img_044.png`, `img_045.png`, `img_046.png`, `img_047.jpg`, `img_048.png`, `img_049.png`, `img_050.png`, `img_051.png`, `img_052.png`, `img_053.png`, `img_054.png`

### S3-acculturation — 118 image(s)

`img_001.png`, `img_002.png`, `img_003.png`, `img_005.png`, `img_006.png`, `img_007.jpg`, `img_008.jpg`, `img_009.png`, `img_010.png`, `img_011.png`, `img_012.png`, `img_013.jpg`, `img_014.png`, `img_015.jpg`, `img_018.png`, `img_019.png`, `img_021.png`, `img_023.png`, `img_024.png`, `img_025.png`, `img_026.png`, `img_027.png`, `img_028.png`, `img_029.png`, `img_030.png`, `img_031.png`, `img_032.png`, `img_033.png`, `img_035.png`, `img_036.png`, `img_037.png`, `img_038.png`, `img_039.png`, `img_040.png`, `img_041.jpg`, `img_043.png`, `img_044.png`, `img_045.png`, `img_046.png`, `img_048.png`, `img_049.png`, `img_050.png`, `img_051.png`, `img_052.png`, `img_053.png`, `img_054.png`, `img_055.png`, `img_056.png`, `img_057.png`, `img_058.png`, `img_059.png`, `img_061.png`, `img_062.png`, `img_063.png`, `img_064.png`, `img_067.png`, `img_068.png`, `img_069.png`, `img_070.png`, `img_072.png`, `img_073.png`, `img_074.png`, `img_075.png`, `img_076.png`, `img_078.png`, `img_080.png`, `img_081.png`, `img_082.png`, `img_083.png`, `img_084.png`, `img_085.png`, `img_086.png`, `img_087.png`, `img_088.png`, `img_089.png`, `img_090.png`, `img_091.png`, `img_092.png`, `img_093.png`, `img_094.png`, `img_095.png`, `img_096.png`, `img_097.png`, `img_098.png`, `img_099.png`, `img_100.png`, `img_102.png`, `img_103.png`, `img_104.png`, `img_105.jpg`, `img_106.png`, `img_107.png`, `img_108.png`, `img_109.png`, `img_110.png`, `img_111.png`, `img_112.png`, `img_113.png`, `img_114.png`, `img_115.png`, `img_116.png`, `img_117.png`, `img_118.png`, `img_119.png`, `img_120.png`, `img_121.png`, `img_122.png`, `img_123.png`, `img_124.png`, `img_125.png`, `img_126.png`, `img_127.png`, `img_128.png`, `img_129.png`, `img_130.png`, `img_131.png`, `img_132.png`, `img_133.png`

## Origine déclarée, licence non établie

La source est nommée dans le deck ; la licence de la figure ne l'est pas. C'est le cas des
figures d'AIMA, de Russell & Norvig, de Wikipedia : remplacer la figure par une sortie de
carnet est souvent la seule voie, et la déclaration doit le dire.

### 03-logique — 33 image(s)

- `images/img_002.png` (diapo Slidev 6) — schema du cours (PPTX source) : echange enonces en entree / conclusions en sortie entre l'utilisateur et l'agent a base de connaissances (monde, utilisateur, agent)
- `images/img_004.png` (diapo Slidev 9) — figure 7.4(b) d'AIMA (Russell et Norvig, 3e edition, p. 239) : etat des connaissances de l'agent apres le cinquieme deplacement, reprise du PPTX
- `images/img_007.png` (diapo Slidev 10) — schema du cours (PPTX source) : relation semantique entre un enonce et le monde reel, d'apres le chapitre 7 de Russell et Norvig, AIMA
- `images/img_008.png` (diapo Slidev 15) — figure de l'ouvrage de reference (Russell et Norvig, AIMA, 4e edition) : grammaire BNF de la logique propositionnelle, figure 7.7, reprise du PPTX translate en francais
- `images/img_010.png` (diapo Slidev 23) — figure de l'ouvrage de reference (Russell et Norvig, AIMA, 4e edition) : pseudocode des routines propositionnelles TT-ENTAILS et TT-CHECK-ALL, figure 7.10, reprise du PPTX translate en francais
- `images/img_011.png` (diapo Slidev 18) — figure de l'ouvrage de reference (Russell et Norvig, AIMA, 4e edition) : equivalences logiques, figure 7.11, reprise du PPTX translate en francais
- `images/img_012.png` (diapo Slidev 37) — figure de l'ouvrage de reference (Russell et Norvig, AIMA, 4e edition) : base de clauses Horn dessinee en graphe ET-OU, figure 7.16(b), reprise du PPTX translate en francais
- `images/img_013.png` (diapo Slidev 21) — figure de l'ouvrage de reference (Russell et Norvig, AIMA, 4e edition) : base de clauses Horn, figure 7.16(a), reprise du PPTX translate en francais
- `images/img_014.png` (diapo Slidev 21) — figure de l'ouvrage de reference (Russell et Norvig, AIMA, 4e edition) : algorithme de chainage avant PL-FC-ENTAILS, figure 7.15, reprise du PPTX translate en francais
- `images/img_015.png` (diapo Slidev 20) — figure de l'ouvrage de reference (Russell et Norvig, AIMA, 3e edition) : algorithme de resolution PL-RESOLUTION, figure 7.12, reprise du PPTX translate en francais
- `images/img_016.png` (diapo Slidev 24) — figure de l'ouvrage de reference (Russell et Norvig, AIMA, 4e edition) : algorithme DPLL-Satisfiable, figure 7.17, reprise du PPTX translate en francais
- `images/img_017.png` (diapo Slidev 26) — figure de l'ouvrage de reference (Russell et Norvig, AIMA, 4e edition) : algorithme de recherche locale WalkSAT, figure 7.18, reprise du PPTX translate en francais
- `images/img_018.png` (diapo Slidev 30) — figure de l ouvrage de reference (Russell et Norvig, AIMA, 3e edition) : programme d'agent hybride pour le monde du Wumpus, figure 7.20, reprise du PPTX translate en francais
- `images/img_019.png` (diapo Slidev 36) — figure de l'ouvrage de reference (Russell et Norvig, AIMA, 4e edition) : grammaire BNF de la logique du premier ordre, figure 8.3, reprise du PPTX
- `images/img_022.png` (diapo Slidev 55,59) — figure de l'ouvrage de reference (Russell et Norvig, AIMA, 4e edition) : arbre de preuve par chainage arriere, figure 9.7, reprise du PPTX
- `images/img_023.png` (diapo Slidev 67) — structure d'argumentation de l'exemple « Should we invade Syria? » (six enonces, liens Support et Conflict) : Bex, Lawrence, Snaith et Reed, « Implementing the Argument Web », Communications of the ACM 56(10), octobre 2013, figure 1, p. 68
- `images/img_024.png` (diapo Slidev 74,89) — variante du cours (PPTX source) : quatre situations S0, S1, S2, S3 du monde du Wumpus et leurs transitions (Forward, Turn(Right), Forward), d'apres Russell et Norvig, AIMA, 3e edition, figure 10.12
- `images/img_026.png` (diapo Slidev 82) — plan solution du transport de cargo aerien (Load(C1,P1,SFO) ... Unload(C2,P2,SFO)) : Russell et Norvig, AIMA 4e edition, section 11.1.1 ; la figure 11.1 de l'ouvrage est la description PDDL du domaine (Load, Unload, Fly), reprise du PPTX
- `images/img_028.png` (diapo Slidev 86) — schema d'action STRIPS Action(Slide) (precondition et effet) reproduit de Russell et Norvig, AIMA, 3e edition, section 10.2 (p. 375-377)
- `images/img_029.png` (diapo Slidev 93) — forme articulee en fil de fer, dressee sur un plan au sol ; origine non etablie, reprise du PPTX
- `images/img_031.png` (diapo Slidev 86) — figure de l'ouvrage de reference (Russell et Norvig, AIMA, 3e edition) : graphe de planification du probleme « have cake and eat cake too », figure 10.8, reprise du PPTX
- `images/img_032.png` (diapo Slidev 83) — figure de l'ouvrage de reference (Russell et Norvig, AIMA, 3e edition) : probleme « have cake and eat cake too », figure 10.7, reprise du PPTX
- `images/img_033.png` (diapo Slidev 90) — figure de l'ouvrage de reference (Russell et Norvig, AIMA, 3e edition) : composition des situations dans le monde du Wumpus, figure 10.12, reprise du PPTX
- `images/img_035.png` (diapo Slidev 92) — diagramme d'architecture du planificateur SIPE-2 (logo AI Center), repris du PPTX source du cours
- `images/img_036.png` (diapo Slidev 92) — schema de decomposition hierarchique HTN « Build House » (exemple canonique de la litterature HTN), repris du PPTX source du cours
- `images/img_037.png` (diapo Slidev 93) — figure de l'ouvrage de reference (Russell et Norvig, AIMA, 3e edition) : systemes vainqueurs de l'International Planning Competition, figure 10.11, reprise du PPTX
- `images/img_038.png` (diapo Slidev 97) — figure de l'ouvrage de reference (Russell et Norvig, AIMA, 3e edition) : ontologie superieure du monde, figure 12.1, reprise du PPTX
- `images/img_039.png` (diapo Slidev 98) — schema de la pile du Web semantique publie par le W3C (w3.org) : URI/IRI, Unicode, Namespaces, XML, XML Schema, XML Query, RDF Model & Syntax, ontologie, Rules/Query, logique, preuve, confiance, avec les colonnes Signature et Encryption
- `images/img_040.png` (diapo Slidev 98) — schema d'interpretation d'un triplet RDF (s p o) : fleches d'interpretation I, ressource IR (s^I, o^I), propriete IP (p^I), extension IEXT : Hitzler, Krotzsch et Rudolph, Foundations of Semantic Web Technologies, figure 3.4, p. 78
- `images/img_041.png` (diapo Slidev 98) — logo du projet BrightstarDB (brightstardb.com)
- `images/img_042.jpg` (diapo Slidev 98) — bandeau du projet dotNetRDF (dotnetrdf.org)
- `images/img_043.png` (diapo Slidev 98) — nuage des donnees liees (LOD cloud) publie sur lod-cloud.net, licence CC BY-SA
- `images/img_044.png` (diapo Slidev 99) — figure de l'ouvrage de reference (Russell et Norvig, AIMA, 4e edition) : reseau semantique, figure 10.4, reprise du PPTX

### 06-apprentissage — 3 image(s)

- `images/img_007.png` (diapo Slidev 14, PPTX 14) — alt : « Pseudocode APPRENTISSAGE-ARBRE-DECISION (AIMA) »
- `images/img_020.png` (diapo Slidev 34, PPTX 33) — alt : « Pseudocode ADABOOST (AIMA) »
- `images/neurone_biologique_fr.png` (diapo Slidev 38) — copie de slides/S3-acculturation/images/img_005.png (media du PPTX du deck S3-acculturation) : meme schema du neurone biologique, libelles en francais, sans le pointeur de la souris

### 07-elargissements — 6 image(s)

- `images/decision_tree_xai.png` (diapo Slidev 18) — Wikimedia Commons
- `images/federated_learning.png` (diapo Slidev 16) — Wikimedia Commons
- `images/gan_architecture.png` (diapo Slidev 29) — Wikimedia Commons
- `images/recursive_self_improvement.png` (diapo Slidev 32) — Wikimedia Commons
- `images/trolley_problem.png` (diapo Slidev 14) — Wikimedia Commons
- `images/turing_test.png` (diapo Slidev 8) — Wikimedia Commons

### S3-acculturation — 3 image(s)

- `images/img_004.png` (diapo Slidev 2, PPTX 2) — couverture de l'ouvrage de reference (Russell et Norvig, Intelligence artificielle : une approche moderne, 4e edition, Pearson), reprise du PPTX
- `images/img_020.png` (diapo Slidev 19, PPTX 15) — figure de l'ouvrage de reference (Russell et Norvig, AIMA) : arbre d'exploration Arad-Bucharest, reprise du PPTX
- `images/img_robot_extracted.png` (diapo Slidev 18) — extrait du PPTX du deck S3

## Hors EPIC — origine et licence établies

Ces images sortent de l'EPIC : leur origine est déclarée et leur licence est établie.

### 02-resolution-problemes — 4 image(s)

- `images/fig_andor_aspirateur.svg` — figure generee par slides/02-resolution-problemes/images/gen_fig_andor_aspirateur.py (arbre ET-OU de l aspirateur glissant) ; remplaçable : nc
- `images/fig_ga_pipeline.svg` — figure generee par slides/02-resolution-problemes/images/gen_fig_ga_pipeline.py (pipeline genetique des 8 reines, run seede) ; remplaçable : nc
- `images/img_bfs_arbre.png` — figure generee par slides/02-resolution-problemes/images/gen_img_bfs_arbre.py (BFS du carnet Search-02) ; remplaçable : nc
- `images/img_minimax_arbre.png` — figure generee par slides/02-resolution-problemes/images/gen_img_minimax_arbre.py (arbre Minimax, valeurs d'exemple) ; remplaçable : nc

### 03-logique — 7 image(s)

- `images/argumentum_qrcode.png` — QR code encodant https://www.argumentum.games/fallacies_fr.html ; remplaçable : nc
- `images/img_020.png` — carte de la taxonomie des sophismes produite par le projet Argumentum de l'auteur (argumentum.games) ; remplaçable : nc
- `images/img_021.jpg` — photographie du jeu de cartes Argumentum (argumentum.games), prise par l'auteur ; remplaçable : nc
- `images/img_027.png` — sortie de la cellule index 11 de MyIA.AI.Notebooks/SymbolicAI/Planners/01-Foundation/Planners-03-State-Space-Python.ipynb (execution_count 4) ; remplaçable : non
- `images/img_034.png` — sortie de la cellule index 31 de MyIA.AI.Notebooks/SymbolicAI/Planners/03-Advanced/Planners-08-Temporal-Python.ipynb (execution_count 12) ; remplaçable : non
- `images/img_045.png` — figure generee par slides/03-logique/images/gen_smart_contract_cycle.py : cycle de vie d'un smart contract (code source, compilation, deploiement, execution) ; remplaçable : non
- `images/wumpus_world_ours.png` — figure generee par slides/03-logique/images/gen_wumpus_world.py : monde decrit (puits en 3-1, 3-3 et 4-4 ; wumpus en 1-3 ; or en 2-3 ; depart en 1-1), percepts derives de l'adjacence, grille tracee par matplotlib ; remplaçable : non

### 04-probabilites — 7 image(s)

- `images/fig_chaine_markov_soleil_pluie.svg` — figure generee par slides/04-probabilites/images/gen_fig_chaine_markov_soleil_pluie.py : chaine de Markov a deux etats (pluie, soleil), les quatre probabilites de transition celles de la diapositive ; remplaçable : nc
- `images/fig_grille_43_modele.svg` — figure generee par slides/04-probabilites/images/gen_fig_grille_43_modele.py (dessin commun dans slides/04-probabilites/images/fig04_grille.py) : grille 4 x 3 (depart, mur, terminaux +1 et -1) et issues d'une action, 0,8 / 0,1 / 0,1 ; remplaçable : nc
- `images/fig_hmm_observation_courante.svg` — figure generee par slides/04-probabilites/images/gen_fig_hmm_observation_courante.py (geometrie commune dans slides/04-probabilites/images/fig04_hmm.py) : chaine cachee X_1..X_4 et observations E_1..E_4, anneau sur X_3, points d'interrogation sur X_2 et E_3 ; remplaçable : nc
- `images/fig_hmm_passe_futur.svg` — figure generee par slides/04-probabilites/images/gen_fig_hmm_passe_futur.py (geometrie commune dans slides/04-probabilites/images/fig04_hmm.py) : chaine cachee X_1..X_4 et observations E_1..E_4, anneau sur X_3, points d'interrogation sur X_2 et X_4 ; remplaçable : nc
- `images/fig_hmm_quiz.svg` — figure generee par slides/04-probabilites/images/gen_fig_hmm_quiz.py (geometrie commune dans slides/04-probabilites/images/fig04_hmm.py) : chaine cachee X_1..X_4 et observations E_1..E_4, sans anneau, points d'interrogation sous E_2 et E_3 ; remplaçable : nc
- `images/fig_politique_optimale_grille_43.svg` — figure generee par slides/04-probabilites/images/gen_fig_politique_optimale_grille_43.py : politique optimale de la grille 4 x 3, calculee par iteration de la valeur (facteur 1, transitions 0,8 / 0,1 / 0,1) ; remplaçable : nc
- `images/fig_politiques_grille_43_cout.svg` — figure generee par slides/04-probabilites/images/gen_fig_politiques_grille_43_cout.py (modele commun dans slides/04-probabilites/images/fig04_grille.py) : politiques optimales de la grille 4 x 3 pour R(s) = -0,04 et pour -0,4526 < R(s) < -0,0850, calculees par iteration de la valeur ; remplaçable : nc

### 05-theorie-des-jeux — 1 image(s)

- `images/img_001.png` — sortie de la cellule Morra de MyIA.AI.Notebooks/GameTheory/GameTheory-01-Setup-Python.ipynb (execution_count 25) ; remplaçable : non

### 06-apprentissage — 4 image(s)

- `images/double_descent_ours.png` — sortie de la cellule index 12 de MyIA.AI.Notebooks/ML/ApprentissageProfond/DL-05-Phenomenes-de-Generalisation-Python.ipynb (execution_count 8) ; remplaçable : non
- `images/kernel_trick_ours.png` — sortie de la cellule index 7 de MyIA.AI.Notebooks/ML/DataScienceWithAgents/02-ML-Cours/MLC-07-Modeles-Non-Parametriques-Python.ipynb (execution_count 4) ; remplaçable : non
- `images/learning_curve_ours.png` — sortie de la cellule index 13 de MyIA.AI.Notebooks/ML/ApprentissageProfond/DL-01-Retropropagation-Python.ipynb (execution_count 5) ; remplaçable : non
- `images/svm_lineaire_ours.png` — sortie de la cellule index 5 de MyIA.AI.Notebooks/ML/DataScienceWithAgents/02-ML-Cours/MLC-07-Modeles-Non-Parametriques-Python.ipynb (execution_count 3) ; remplaçable : non

### S1-argumentation — 1 image(s)

- `images/argumentum_qrcode.png` — QR code encodant https://www.argumentum.games/fallacies_fr.html ; remplaçable : nc

### S3-acculturation — 4 image(s)

- `images/france_csp_ours.png` — figure generee par slides/S3-acculturation/images/gen_france_csp.py : memes villes et routes que gen_france_map.py (noeuds OpenStreetMap 2026-12-05, (c) OpenStreetMap contributors, ODbL 1.0) ; coloration 3 couleurs resolue par MRV/LCV/AC3 par le script ; remplaçable : nc
- `images/france_map_ours.png` — figure generee par slides/S3-acculturation/images/gen_france_map.py : positions des villes = noeuds OpenStreetMap extraits le 2026-12-05 par l'API Overpass, distances routieres = table du routeur OSRM de demonstration (router.project-osrm.org) lue le 2026-12-05, (c) OpenStreetMap contributors, ODbL 1.0 ; dessin et plus court chemin calcules par le script ; remplaçable : nc
- `images/img_101.png` — figure generee par slides/S3-acculturation/images/gen_img_101.py ; remplaçable : nc
- `images/romania_map_ours.png` — figure generee par slides/S3-acculturation/images/gen_romania_map.py : villes et distances routieres d'AIMA (chapitre 3), dessin et plus court chemin calcules par le script ; remplaçable : nc

## Frontière du census

Ce qui n'est pas une ligne, et pourquoi :

- les **rendus de page** `pptx-reference/slide-NNN.png` que nul `slides.md` ne montre : ce
  sont des références de comparaison, pas du contenu de deck ;
- les **exports** `slidev-export/` et les **captures** `screenshots/` d'un deck qui ne les
  référence pas dans son `slides.md` ;
- les **sources `deck-*.md`** d'un deck multi-fichiers, l'énumération ne lisant que `slides.md`
  : 5 sources de ce nom sont hors census.
  Elles montrent 7 images distinctes (`S3-acculturation/deck-executif.md` 3,
  `S4-trading-algorithmique/deck-1-fondamentaux.md` 1,
  `S4-trading-algorithmique/deck-2-strategies.md` 3), dont 4 sans ligne — les autres sont déjà
  montrées par le `slides.md` de leur deck.
  Aucune n'est incluse par un `src:` d'un `slides.md` : ce ne sont pas des images qu'un lecteur
  voit, et elles entrent dans le census le jour où une source les inclut.

Reprise : `python slides/_tools/image_provenance.py --check` sort en 1 si cette page ou la
table ont dérivé de ce que l'organe produit.
