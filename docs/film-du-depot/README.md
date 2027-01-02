# Le film du dépôt

Le dépôt CoursIA, vu dans le temps : une animation de son historique git, l'arbre des carnets tel qu'il est aujourd'hui, les seize trames qui racontent sa croissance et les pages qui la mesurent. Cette page dit ce que montrent l'arbre et le film, comment les lire et quels jalons y sont ancrés ; deux autres pages la prolongent :

- [releves.md](releves.md) — le relevé hebdomadaire de l'équilibre de la structuration du dépôt, le plus récent en haut ;
- [fabrication.md](fabrication.md) — comment le film est fait et mesuré : binaire patché, tables de variantes, lectures OCR, recette complète.

L'outillage qui produit le film et les lectures est rangé dans `scripts/gource/` ([`render-film.sh`](../../scripts/gource/render-film.sh), [`build-gource.sh`](../../scripts/gource/build-gource.sh)) ; les images sont dans [`trames/`](trames/08-2026-11-etat-final.jpg).

## L'arbre des carnets

![Arbre des carnets de CoursIA : treize séries partent du centre, chaque point est un carnet, coloré selon son langage](arbre-par-langage.jpg)

*Les carnets de `main` au 1ᵉʳ janvier 2027, à la révision `17f47545ef`.*

**Comment le lire.** Chaque point est un carnet. Les branches partent du centre : d'abord les séries, puis leurs dossiers, jusqu'au dossier qui contient les carnets. La couleur dit le langage : bleu pour Python, violet pour C#, orange pour Rust, or pour Lean. Une grappe d'une seule couleur est une série écrite dans un seul langage. Une grappe de plusieurs couleurs réunit le plus souvent des **jumeaux**, le même carnet écrit dans deux ou trois langages : c'est le cas de sept carnets sur dix dans ces dossiers.

**Ce qu'il ne dit pas.** La taille d'une grappe compte des carnets, pas leur qualité ni leur longueur. La place des branches vient d'une simulation de forces : deux rendus du même historique montrent les mêmes carnets et les mêmes couleurs, avec une autre silhouette. Les autres fichiers du dépôt (scripts, documentation, preuves Lean hors carnet) n'y figurent pas.

L'arbre se refait avec [`render-arbre.sh`](../../scripts/gource/render-arbre.sh) ; la recette est dans [fabrication.md](fabrication.md#larbre-des-carnets-un-langage-une-couleur).

## Voir le dépôt vivre — animation Gource de l'historique

Avec plus de 22 000 commits sur quatre ans, l'historique git de CoursIA se prête à une **animation [Gource](https://gource.io/)** : le dépôt comme arbre qui pousse, chaque commit est une étincelle sur un fichier. C'est le même harnais que celui que décrit la série [Vibe-Coding](../../MyIA.AI.Notebooks/GenAI/Vibe-Coding/README.md) — vu de l'extérieur, dans le temps.

**Accès** : la vidéo (`gource-coursia-history-v4-2160p.mp4`, 3840×2160, 30 images par seconde, 5 474 images, 3 min 02,5, 293 120 563 octets) est stockée **hors dépôt** — une vidéo de cette taille n'entre pas dans le dépôt. Elle vit dans le Google Drive du mainteneur, dossier `MyIA/IA/CoursIA-artefacts/`, qui garde aussi les cinq rendus qui l'ont précédée, pour comparer les étiquetages : le film sans dé-collision (`gource-coursia-history-v2-2160p.mp4`, 350 406 615 octets), un rendu intermédiaire (`gource-coursia-history-v3-2160p.mp4`, 303 016 807 octets), le rendu 4K de la première version (`gource-coursia-history-2160p.mp4`, 252 631 744 octets), un rendu 1080p (`gource-coursia-history-1080p.mp4`, 127 858 763 octets) et le tout premier (`gource-coursia-history.mp4`, 119 041 199 octets, 1024×768) — demander l'accès au mainteneur pour les consulter. Un second rendu du même journal, `gource-coursia-history-v5-2160p-dirname03.mp4` (290 770 081 octets, mêmes 5 474 images et 182,5 s), n'en diffère que par la durée d'affichage d'un nom, 0,3 s au lieu de 0,6 s : c'est la variante `t03` mesurée dans [fabrication.md](fabrication.md), à regarder entre les secondes 150 et 172, là où le film est le plus dense. Le relevé hebdomadaire du 21/12/2026 y a ajouté un film rendu depuis un journal plus récent, au réglage de la variante `t03` : `gource-coursia-history-v6-2160p.mp4` (5 661 images, 188,7 s, 307 539 497 octets), qui va jusqu'à la révision `8b1fb40e8a40391087568bd99065e61be0a0cb6e` — `main` au 2026-12-21 10:07:13, 25 892 commits —, soit 119 584 événements de fichier (35 539 ajouts, 73 556 modifications, 10 489 suppressions) sur 24 769 instants et 99 noms d'auteur ; son journal est rangé à côté, sous `gource-main-8b1fb40e.log`. Le relevé du 28/12/2026 y ajoute le film du premier run du workflow `.github/workflows/gource-weekly.yml` — lancé à la main à 11:52 UTC, parce que le tir planifié de 05:07 UTC n'a été servi qu'à 14:05 UTC et a publié un second artéfact, du même nom, qui n'est pas lu ici (étape 4 de la recette, dans [fabrication.md](fabrication.md#comment-la-reproduire-procédure-reproductible)) —, rendu sur le serveur d'intégration continue au même réglage `t03` : `gource-coursia-history-v7-2160p.mp4` (5 750 images, 191,7 s, 306 378 917 octets), qui va jusqu'à la révision `da4345f28b3e78a823395f6b6b887b12eee4c7da` — `main` au 2026-12-28 11:52:05 UTC, 27 433 commits —, soit 133 857 événements de fichier (39 945 ajouts, 82 244 modifications, 11 668 suppressions) sur 26 251 instants et 103 noms d'auteur ; son journal est rangé à côté, sous `gource-main-da4345f2.log`, avec le journal des boîtes de ce rendu, `gource-boxes-da4345f2.tsv`. Les seize images sont dans le dépôt, sous `trames/` — huit trames clés réduites à 1600×900, plus bas sur cette page ; deux découpes à l'échelle 1 de la même seconde, avant et après dé-collision, dans [fabrication.md](fabrication.md#les-découpes-à-léchelle-1) ; et les trois paires de trames des relevés hebdomadaires (v5, v6, puis v7), dans [releves.md](releves.md) — pour que l'histoire reste lisible sans la vidéo.

**Ce qu'elle montre** : l'arborescence réelle du dépôt telle que git la connaît, à la révision `c65f61c8320afd7ed71b785a640644562941181e` — `main` au 2026-11-26 14:46:43, 22 732 commits —, et les auteurs git tels qu'ils sont enregistrés dans l'historique public. Le rendu compte 97 251 événements de fichier (28 283 ajouts, 60 491 modifications, 8 477 suppressions) produits par les 21 938 commits qui changent au moins un chemin ; les 794 autres — fusions et commits vides — n'y laissent aucune trace. Les 97 noms d'auteur distincts de l'historique y apparaissent comme des disques, **sans leur nom** : les réglages du rendu masquent les noms d'utilisateur (`--hide usernames`), et seul `--hide users` retirerait le disque lui-même. Ce qu'un spectateur peut donc y lire, ce sont les noms de répertoires — jusqu'au cinquième niveau — et le bandeau de date, que le moteur dessine en anglais ; aucune identité nominative, aucun nom de fichier, aucun chemin en dehors des noms de répertoires.

**Ce qu'elle ne montre pas** (bornes à garder en tête) :

- Gource ne distingue pas une contribution humaine d'une contribution agentique : sous un compte git partagé, les deux apparaissent mêlées.
- Les **sous-modules** (Z3.Linq, Argumentum, …) apparaissent comme un seul fichier (le *gitlink*) : leur historique interne ne se déploie pas dans l'animation.
- Un commit est un événement git, pas une mesure de valeur pédagogique.
- Le temps de la vidéo n'est **pas** proportionnel au temps calendaire : Gource saute les périodes sans commit. Mesuré sur le film livré par OCR du bandeau, une lecture par seconde (179 trames portent du texte, dont 171 une date complète ; 8 bandeaux sont illisibles) : la première trame porte le 2022-08-21, soit deux jours après le premier commit (2022-08-19, 15:38:09) ; les vingt et un mois qui séparent l'été 2022 des premiers carnets tiennent dans un seul saut, entre la 4ᵉ et la 5ᵉ seconde (2022-09-06 → 2024-05-16, 618 jours) ; 2025 commence à la seconde 33 (bandeau du 2025-01-07) et 2026 à la seconde 92 (2026-01-13) ; la date se fige à la seconde 172 sur le dernier commit du journal, 2026-11-26 14:46:43, et le reste pendant les dix dernières secondes. De 33 à 172 s, 139 s sur 182,5 font 76 % du film : les trois quarts de la durée couvrent 2025 et 2026. Deux reculs de date apparaissent dans la lecture (trames 33→34 et 41→42) : ce sont des erreurs de l'OCR, qui lit 2026 là où le bandeau porte 2025.

## Jalons de l'historique

Premier commit qui ajoute un fichier du périmètre, lu par `git log --reverse --no-renames --diff-filter=A --name-only -- <motif>` ; la date est celle de l'**auteur**, dans son fuseau :

| Date | Commit | Motif | Jalon |
|------|--------|-------|-------|
| 2022-08-19 | `9278c78` | `.` | Premier commit du dépôt |
| 2024-05-14 | `190682b` | `*.ipynb`, `*.csproj` | Premier carnet Jupyter et premier projet .NET |
| 2024-05-20 | `3d806da` | `*.cs` | Premier fichier C# |
| 2024-11-18 | `a15299d` | `MyIA.AI.Notebooks/Search/` | Première série Search (GeneticSharp) |
| 2025-01-31 | `a7848f0` | `MyIA.AI.Notebooks/GenAI/` | Première série GenAI |
| 2026-01-23 | `c3bf482` | `*.lean`, `MyIA.AI.Notebooks/SymbolicAI/Lean/` | Premier fichier Lean et dossier `SymbolicAI/Lean/` |
| 2026-01-27 | `ec61fd5` | `*GameTheory*` | Première série GameTheory |
| 2026-02-02 | `806ecf1` | `*QuantConnect*` | Premier projet QuantConnect |
| 2026-06-11 | `34d9dba` | `MyIA.AI.Notebooks/SymbolicAI/Z3/` | Première série Z3 / SMT, rangée sous `SMT/` le 2026-06-13 (`9aaad5c`) |

Un fichier **déplacé ou renommé** compte pour un ajout à son nouveau chemin, puisque aucun renommage n'est suivi. Un motif de nom (`*GameTheory*`) donne donc le premier instant où un fichier répondant au motif existe dans l'arbre, quel que soit son chemin ; un motif de dossier donne la création de ce dossier : le premier carnet nommé `Z3` date du 2024-05-19 (`1617c61`, `Sudoku-4-Z3.ipynb`), son dossier `Z3/` du 2026-06-11, et le dossier `SMT/` où il est rangé du 2026-06-13, jour du déplacement.

## Les huit trames clés

**Trames clés.** Chaque image est une trame extraite du film, réduite à 1600×900 pour le dépôt (de 15 à 198 Ko), et sa date est celle que Gource dessine lui-même en haut, en anglais comme le binaire le fait : la provenance est dans l'image, pas dans une correspondance externe. Six trames sont ancrées sur les jalons du tableau ci-dessus, la septième sur la zone la plus dense du film, la huitième sur la dernière seconde datée ; la neuvième et la dixième sont deux découpes à l'échelle 1 de la trame la plus dense — la première dans le film précédent, la seconde dans le film livré —, à voir dans [fabrication.md](fabrication.md#les-découpes-à-léchelle-1) : pour juger la lisibilité des étiquettes sans réduction, et l'effet de la dé-collision à l'identique. Pour chacune, deux mesures indépendantes se lisent côte à côte : la date et les noms lus par OCR sur la trame, et l'arbre que git avait à cet instant (`git ls-tree -r` sur le dernier commit antérieur à l'heure du bandeau).

![2022-08-21 : le premier commit, trois fichiers à la racine](trames/01-2022-08-naissance.jpg)

*Bandeau : dimanche 21 août 2022, 15:38:09. Trois fichiers à la racine, aucun répertoire — il n'y a donc rien à nommer, et l'OCR n'y lit aucune étiquette. L'arbre est exactement celui du premier commit, daté du 19 août à la même heure (15:38:09) : entre les deux, aucun fichier n'a été ajouté.*

![2024-05-16 : les premiers carnets, un seul répertoire](trames/02-2024-05-premiers-carnets.jpg)

*Bandeau : jeudi 16 mai 2024, 02:11:34. Six fichiers et un seul répertoire de premier niveau, `MyIA.AI.Notebooks` ; l'arbre est celui du commit du 14 mai, qui fait entrer le premier carnet Jupyter et le premier projet .NET — la trame tombe deux jours plus tard. L'OCR y lit deux fragments, dont un seul nom reconnaissable : `l. Notebooks`, la fin de `MyIA.AI.Notebooks` découpée par le fondu. Le répertoire est nommé parce qu'il vient de changer, et son nom s'éteint 0,6 s plus tard.*

![2024-11-20 : trois répertoires, la première série Search](trames/03-2024-11-premieres-series.jpg)

*Bandeau : mercredi 20 novembre 2024, 17:43:24. Cinquante-six fichiers et trois répertoires de premier niveau (`.vscode`, `MyIA.AI.Notebooks`, `MyIA.AI.Shared`), l'arbre laissé par le dernier commit du 19 novembre. La première série Search (GeneticSharp) est entrée le 18. Quatre étiquettes sont lues, dont une seule entière, `Search` ; les autres sont des fragments (`ylA.Al.Notebooks`, `DF.Net`, `Sem ntic-Ke ne`).*

![2025-01-31 : l'entrée de GenAI dans l'historique](trames/04-2025-02-entree-genai.jpg)

*Bandeau : samedi 1ᵉʳ février 2025, 01:10:06. Soixante-deux fichiers et trois répertoires, l'arbre du commit de 18:55 la veille — celui qui fait entrer la série GenAI ; la trame tombe plus de six heures plus tard. L'OCR y lit quatre lignes, dont une seule est un nom, `Search` ; les trois autres ne sont que des paquets de glyphes.*

![2026-01-25 : les premiers fichiers Lean](trames/05-2026-01-serie-lean.jpg)

*Bandeau : dimanche 25 janvier 2026, 23:07:53. Mille trente-sept fichiers et douze répertoires de premier niveau, seize fois plus que la trame précédente ; l'arbre est celui du dernier commit antérieur, daté du 24 janvier. Les premiers fichiers Lean sont entrés deux jours plus tôt (2026-01-23), sous `MyIA.AI.Notebooks/SymbolicAI/Lean/` : cinq à cette date. L'OCR y lit onze étiquettes, toutes partielles — un nom se découpe dès qu'un voisin le recouvre : `enai-image`, `ab3-CV crying`, `cripts`, `G hAl`, `N04-lmages-Applications`.*

![2026-06-14 : Z3 / SMT, au lendemain de son rangement sous SMT](trames/06-2026-06-z3-smt.jpg)

*Bandeau : dimanche 14 juin 2026, 22:56:51 — l'heure est celle du commit affiché, une mise à jour de sous-module. Cinq mille quatre cent soixante-quatre fichiers et onze répertoires de premier niveau ; la série Z3 / SMT a été rangée sous `SMT/` le 13, la veille. L'OCR y lit quatorze étiquettes : `docs` et `archive` entiers, des fragments — `sc•réenshots`, `oAf.Noteb o s`, `nners-fast-downward`, `Qiebook tools` — et des restes illisibles.*

![2026-09-06 : dix-huit répertoires, la densification](trames/07-2026-09-densification.jpg)

*Bandeau : dimanche 6 septembre 2026, 22:44:12. Neuf mille cent quarante-trois fichiers et dix-huit répertoires de premier niveau — le maximum des huit trames — et l'une des trames les plus denses du film : l'OCR y compte quarante étiquettes, juste sous le pic de la lecture (quarante et une, sur la trame 151). Les noms entiers y voisinent avec les fragments : `screenshots`, `Grothendieck`, `scripts`, à côté de `pro•er`, `ests`, `ra$ing.Backtester`, `-vs-me lpy`. C'est cette trame que découpent les images 09 et 10 de [fabrication.md](fabrication.md#les-découpes-à-léchelle-1), à l'échelle 1.*

![2026-11-26 14:46:43 : l'état final](trames/08-2026-11-etat-final.jpg)

*Bandeau : jeudi 26 novembre 2026, 14:46:43 — l'heure du dernier commit du rendu, et celle sur laquelle la date se fige pour les dix dernières secondes. Dix-neuf mille cent quarante et un fichiers et treize répertoires de premier niveau, les projets .NET repartis sous `dotnet/`. L'OCR y lit onze étiquettes, une seule entière : `Images` ; les autres sont des fragments de noms connus (`Ss Ereenshots`, `mages`, `rkflows`, `ests`, `otebookS tools`, `win_pairs.d`) ou des restes (`-metada`, `r •nation`, `o -ca paigns-2026q3`). Plus rien ne bouge, et les hubs restent nommés — c'est leur fonction.*
