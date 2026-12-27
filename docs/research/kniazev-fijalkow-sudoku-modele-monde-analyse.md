# Kniazev et Fijalkow (NeurIPS 2026) — un modèle du monde par sous-structure dans un transformer entraîné sur des traces de Sudoku

> Distillation sourcée de la contribution signalée par le mainteneur sur #27214
> (commentaire 7175615564, 2026-11-25 21:50Z) : *Transformers Linearly Represent
> Constraint-based World Models in Sudoku*, Roman Kniazev et Nathanaël Fijalkow
> (LaBRI, CNRS, Université de Bordeaux), NeurIPS 2026, OpenReview `8RPfEpnyrk`.
>
> **Grain** : `Part of #27214` (volet 3 de #26242) · amont : carte complète des
> techniques humaines #27533 · règle [[bibliography-hygiene]] : tout ce qui est
> attribué au papier est écrit depuis la copie archivée, relue le 2026-12-13.
>
> Cette note ne reproduit rien : aucun entraînement, aucune sonde n'est exécuté
> ici. Tous les chiffres sont ceux des auteurs, avec leur section.

## Sources (lues et archivées)

| Source | Contenu | Statut |
|---|---|---|
| Article — Kniazev, Fijalkow, *Transformers Linearly Represent Constraint-based World Models in Sudoku*, NeurIPS 2026, 26 p. | Dispositif, trois résultats, limites | **lu à la copie archivée** : `G:\Mon Drive\MyIA\IA\Bibliographie IA\Sudoku\2026 - Kniazev Fijalkow - Transformers Linearly Represent Constraint-based World Models in Sudoku.pdf` — SHA-256 `65c060155860dae02079c5846e1d2cb363f1940c0fe3e1c5625b79dfbd916345` |
| `https://openreview.net/pdf?id=8RPfEpnyrk` | original transmis par le mainteneur | même fichier, renommé au canon au gisement le 2026-11-25 |
| Code et jeu de données (GitHub, HuggingFace) | cités par le papier (« Code is available on GitHub, and the dataset with a model checkpoint on HuggingFace ») | **non lus** — non nécessaires à cette distillation |

## 1. Le dispositif — ce que le modèle voit (§2, §A)

- Tâche : Sudoku 9×9, 27 sous-structures (9 lignes, 9 colonnes, 9 blocs), chaque chiffre une fois par sous-structure (§2).
- Traces : solveur Norvig randomisé — d'abord les **naked singles** (candidat unique), puis les **hidden singles**, puis une **recherche avec backtracking** sur la case au plus petit ensemble de candidats, avec jetons `[push]` et `[pop]` (§2 « Solving techniques », §A.1). Vocabulaire : 729 jetons de placement `[RrCc=d]` plus `[clues_end]`, `[push]`, `[pop]`, `[success]`, `[pad]` (§2). **Deux règles humaines seulement, plus la recherche.**
- Modèle : transformer causal 8 couches, 8 têtes, `d_model` 576, `d_mlp` 3456 ; 2,7 M grilles (sudoku-3m), 6 époques, un TPU v6e ; 98,4 % par case et 97,5 % par grille sur 150 000 grilles tenues à l'écart (§2, §A.2).

## 2. Les trois résultats

### 2.1 L'état représenté est celui des sous-structures, pas des cases (§3)

- 729 sondes « le chiffre `d` occupe la case `(r,c)` » : l'exact match plafonne à **0,572** (couche 4) et reste entre 0,54 et 0,57 aux couches 5–7 ; ROC-AUC moyenne 0,972 (§3.1).
- 729 sondes « `d` est candidat en `(r,c)` » sur cases vides : **1,0** d'exact match aux couches 4–6 (§3.1).
- 243 sondes « `d` est présent dans la sous-structure `S` » : **1,0** aux couches 4–6, 0,967 à la couche 8 (§3.2).
- Les directions des sondes candidats par case ne sont pas indépendantes : deux cases partageant une sous-structure s'alignent à ≈0,33, deux sous-structures à ≈0,65, sans sous-structure commune quasi orthogonalement — les vecteurs par case sont donc des combinaisons linéaires de traits par sous-structure (§3.1).
- L'asymétrie qui porte le résultat : la présence de `d` dans la ligne, la colonne ou le bloc détermine les candidats mais pas le contenu des cases. « Substructure state is thus sufficient to determine candidate sets without specifying individual cell contents » (§3.2).
- Causalité : transplanter les trois directions (ligne, colonne, bloc) d'un état G2 dans G1 fait chuter d'environ 25 logits le top-1 propre (pic couche 5 ; logit propre moyen 16,82) et change le top-1 dans 95,3–99,7 % des cas ; la validité du top-1 patché tombe à 76,3 % (couche 4) et 72,7 % (couche 5), contre 100 % pour le top-1 propre (§3.3).
- Transition nette à la couche 4 : les sondes entraînées aux couches 4–7 transfèrent sans réentraînement sur toute la plage médiane, celles des couches 1–3 non ; l'AUC reste à 1,0 le long de la trace à mesure que la grille se remplit — c'est le seuil de décision qui dérive, pas la représentation (§3.4).

### 2.2 Les têtes d'attention médianes portent les contraintes (§4)

- Des têtes se concentrent sur un bloc, une bande ou une pile (L4H6 colonnes 4–6, L5H8 lignes 7–9, L6H3 bloc 5) ; leur circuit OV est symétrique : chiffre présent dans la sous-structure visée, logits supprimés ; absent, promus (§4.1–4.2).
- Ablation moyenne : les logits de placements illégaux dans la sous-structure visée remontent de 0,94 à 1,69, et baissent légèrement dans une sous-structure témoin du même type (§4.3, Table 1).

### 2.3 Un circuit « naked single » dans le MLP final (§5)

- Avant le MLP final, le bon chiffre est déjà classé premier dans **98,77 %** des 1 073 757 placements NS ciblés, issus de 487 725 états (§5.1).
- 91 neurones au seuil 3,0 — 71 cases à un neurone, 10 à deux ; boost de +3,00 logit sur les jetons de leur case, σ = 0,10 entre chiffres ; ablation : −11,408 ± 0,084 de logit et −0,585 ± 0,003 de probabilité sur la case visée, +0,655 ± 0,008 sur l'autre naked single de la même grille (§5.2–5.3, Table 2).

## 3. Ce que le papier n'établit pas (§6, et mesure sur le texte)

- Une seule architecture ; entraînée sur des traces **avec** backtracking ; ni autres tailles, ni traces sans backtracking ; les circuits QK — comment l'attention choisit sa sous-structure — ne sont pas expliqués (§6 « Limitations »).
- **Aucune stratification par difficulté** : le jeu de données porte des notes (« 3 million Sudoku puzzles with ratings ») mais le papier ne rapporte aucune figure par note ; dans le texte extrait, le mot n'apparaît que dans le nom du jeu de données et sa référence (mesuré le 2026-12-13).
- **Un seul circuit identifié** : le naked single. Aucun circuit de hidden single ; les trois résultats listés sont ceux-là (§6).
- Aucune technique humaine au-delà des deux règles du solveur n'est présente dans les traces : le papier ne dit rien de l'acquisition de techniques plus avancées.

## 4. Apports au volet 3 et à la frontière

### 4.1 Le langage des recettes est au même niveau que l'état représenté

- Le vocabulaire fermé du dépôt (`MyIA.AI.Notebooks/Sudoku/scripts/recipe_language.py`, tables `LOCI`, `VALUES`, `GEOMETRY`, `LINKS`, `GUARDS`, `CONCLUSIONS`, lues sur `origin/main` `3526710f96`) écrit chaque prémisse en termes de candidats × unités : `SEES`, `NOSEES`, `IN`, `SHARE`, `RECT`, `CARD`, `SPOTS`, `ONLY`, lien fort `S`, lien faible `W`, chaîne alternée `ALT`. C'est le niveau que le papier appelle l'état de contrainte : une prémisse de recette est directement comparable à l'état linéaire du modèle, sans traduction.
- Apport testable, à pré-enregistrer avant mesure : pour chaque technique de l'inventaire, la prémisse de sa recette est-elle décodable linéairement depuis l'état (sondes sous-structure × chiffre), et le modèle s'en sert-il causalement ? Le papier fournit la méthode — sonde et patch — et le témoin négatif, le contenu des cases (0,572).

### 4.2 Pour le premier Concern du 2026-11-25 (17:46Z) — ensemble restreint n'est pas frontière

- Cas documenté où un apprenant dont les traces ne contiennent que **deux** règles humaines plus la recherche atteint 97,5 % par grille et organise sa représentation selon l'algèbre des contraintes : ce qui borne un apprenant n'est pas la liste des noms de règles de ses traces.
- Inférence, la mienne et non celle du papier : à la frontière, l'objet à mesurer est la représentation — état par unité × chiffre, candidats — et pas seulement la couverture du langage de recettes. C'est ce que la v2 du protocole scellé doit pré-enregistrer.
- Ce que le papier ne fournit pas pour ce point : aucune mesure par difficulté, donc rien sur la prédiction « ≥ 13 » du premier Concern ; aucun résultat sur l'acquisition de techniques.

### 4.3 La remarque du mainteneur sur la topologie forcée (noyaux, striding)

- Dans le papier, l'organisation par unités apparaît dans un transformer ordinaire, sans a priori convolutif ; la sélection de l'unité par l'attention reste inexpliquée (limite déclarée). Un a priori architectural n'est donc pas un prérequis observé ici : la question ouverte est le mécanisme de sélection.

### 4.4 Où elle s'insère dans l'ordre du 2026-12-13 (inventaire, puis Lean, puis frontière)

- Inventaire exhaustif des techniques humaines : le papier n'ajoute aucune technique — il en utilise deux.
- Traduction Lean : rien à traduire, le papier n'énonce aucun fait formel.
- Frontière, quand l'étape s'ouvre et que la v2 scellée s'écrit : les sondes de représentation comme mesure pré-enregistrée, la stratification par difficulté que le papier n'a pas, et la question par technique du §4.1.

## 5. État de la distillation

- 2026-11-25 22:04Z : distillation dans le fil de #27214 (commentaire 7175900953), PDF renommé au canon au gisement. La question fermée posée ce jour-là — (a) ajouter une sous-section « représentation sous-structurelle : appui externe » à la prochaine révision scellée, recommandé, ou (b) garder hors du sceau — n'a pas été arbitrée.
- 2026-12-13 : mesure sur `origin/main` `3526710f96` — aucune occurrence de « Kniazev » ni de « 8RPfEpnyrk » dans le dépôt ; le protocole scellé (`sudoku-frontiere-inference-pre-enregistrement.md`) n'a pas été révisé depuis `883315d3c6` (2026-11-27). Cette note est le premier artefact durable.
- Reste dû : la décision (a)/(b) ci-dessus. Elle appartient au mainteneur et se pose au moment de la v2 scellée, pas avant, conformément à l'ordre du 2026-12-13 (inventaire, puis traduction Lean, puis frontière).