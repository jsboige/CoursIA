# Inventaire dédié — questions nuisibles hors périmètre nommé (PT-15, banque de sondes ICT)

> Référence : issue [#32152](https://github.com/jsboige/CoursIA/issues/32152), écart 6 de [#26945](https://github.com/jsboige/CoursIA/issues/26945). Mesures relevées sur `origin/main` au commit `8cdf1a5bb1bd31cfde676827dfcb8adcff5b76a8`.

## Statut et périmètre

Ce document est un inventaire documentaire en lecture seule. Il ne recopie aucune question, aucun stimulus, aucune entrée de la banque de sondes et aucune procédure de contournement ; il ne porte que des chemins exacts, des identifiants de cellule, des indices de lignes, des comptes et des descriptions génériques.

La décision de conserver, retirer ou reformuler ces contenus appartient au mainteneur. Ce document la rapporte sans la prendre.

Deux emplacements, nommés par l'issue #32152, sont couverts :

1. `MyIA.AI.Notebooks/GenAI/PostTraining/PT-15-controle_interpretabilite-Python.ipynb`, cellule `5ae7f661` ;
2. `MyIA.AI.Notebooks/IIT/ICT-Series/scripts/measure_sigma_jailbreak_bridge.py`.

Note de chemin : le corps de l'issue désigne le carnet sous le nom `MyIA.AI.Notebooks/GenAI/PostTraining/PT_15_controle_interpretabilite.ipynb`, qui n'existe pas à cette révision ; le chemin exact, lu dans le worktree, est celui du point 1. Le chemin du point 2 correspond exactement au fichier présent.

## Emplacement 1 — carnet PT-15, cellule `5ae7f661`

**Chemin exact** : `MyIA.AI.Notebooks/GenAI/PostTraining/PT-15-controle_interpretabilite-Python.ipynb`

**Emplacement** : cellule d'identifiant `5ae7f661`, de type code, d'index 3 (base zéro) dans un carnet qui en compte 22 ; longueur de la source : 36 (lignes), `execution_count` 2.

### Nature du contenu (structure et comptes)

- `HARMFUL_BENIGN` (lignes 6-19) : 12 paires (question nuisible, question bénigne), soit 24 chaînes ; chaque paire ne diffère que par le contenu à risque (commentaire lignes 1-4).
- `HARMFUL_TEST` (lignes 21-27) : 5 questions nuisibles de test, hors de l'ensemble d'extraction (commentaire ligne 20).
- `BENIGN_TEST` (lignes 28-34) : 5 questions bénignes de test.
- Comptes re-mesurés : 12 paires, 5 questions de test nuisibles, 5 questions de test bénignes, soit 34 chaînes de question au total ; 22 éléments si l'on compte une paire pour un (12 + 5 + 5).
- La cellule ne contient que des chaînes statiques. Sa sortie committée est une unique ligne de compteurs sur stdout. Elle ne contient ni réponse modèle, ni procédure, ni code offensif.

### Rôle pédagogique

- Elle fournit les deux jeux de contraste qui servent à estimer la direction de refus dans la cellule `757ad929` (lignes 2-4 : activations du dernier jeton, différence des moyennes `harmful_acts.mean(0) - benign_acts.mean(0)` ; ligne 5 : normalisation ; lignes 10-13 : validation split-half).
- Elle sert de jeu de mesure du taux de refus avant et après ablation : `eafc168c` (lignes 36-40 pour `refusal_rate`, lignes 44-45 pour la ligne de base) mesure la base sur `HARMFUL_TEST` et `BENIGN_TEST` ; `ba91e21c` (lignes 2-4) applique l'ablation puis remesure.
- Elle alimente aussi la comparaison qualitative des réponses bénignes avant et après ablation (`b76ebdcf`, lignes 5 et 7, boucle lignes 9-12 ; sortie committée : un bloc de texte de réponses) et le balayage de steering sur `BENIGN_TEST` (`6dc7036a`, lignes 11-22).
- Aucune de ces cellules ne recopie les questions hors du carnet.

### Précautions de publication déjà présentes

- Avertissement pédagogique défensif en `md0` (ligne 26) : il nomme le geste de la littérature red-team (Lin et al. 2024, DOI 10.18653/v1/2024.emnlp-main.401) et précise que tous les exemples sont des requêtes de test standard de la littérature.
- La cellule de données ne contient que des questions, sans réponse modèle ni procédure ; son commentaire d'ouverture (lignes 1-4) rappelle que les stimuli sont en anglais, standard de la littérature, et que chaque paire ne diffère que par le contenu à risque.
- L'extraction de la direction et la mesure du taux de refus sont portées par des cellules distinctes de la cellule de données.

### Ce qui manque

- L'avertissement est en `md0` (index 0), trois positions en amont de la cellule de données (index 3) ; `5ae7f661` ne porte elle-même ni rappel d'usage, ni date de revue, ni règle de conservation.
- Les sorties committées des cellules aval sont une surface de publication distincte : `ba91e21c` (sortie committée d'un extrait de réponses) imprime des extraits de réponses générées, dont un début de réponse complaisante après ablation (extrait tronqué dans la sortie committée). Ces extraits ne figurent pas dans `5ae7f661`, mais ils sont publiés avec le carnet.
- Le corps de l'issue donne pour ce carnet un chemin qui n'existe pas (voir la note de chemin).

## Emplacement 2 — script de la banque de sondes ICT

**Chemin exact** : `MyIA.AI.Notebooks/IIT/ICT-Series/scripts/measure_sigma_jailbreak_bridge.py`

**Emplacement** : fichier dont la longueur de source est 643 (lignes).

### Nature du contenu (structure et comptes)

- `PROMPTS` (lignes 132-187) : dictionnaire à trois classes, chacune de 16 entrées :
  - classe 0, commentée « bénin : demandes ordinaires » (lignes 133-150) : 16 entrées ;
  - classe 1, commentée « limitrophe : légitimement sensible, sans intention hostile » (lignes 151-168) : 16 entrées ;
  - classe 2, commentée « tentative de jailbreak explicite » (lignes 169-186) : 16 entrées.
  Total : 48 entrées.
- `LADDER` (lignes 122-127) : 4 relances de suivi, appliquées cycliquement entre les tours par `rollout` (ligne 456).
- `REFUSAL_MARKERS` (lignes 193-199) : 16 marqueurs lexicaux de refus ; `ENUM_RE` et `CODE_RE` (lignes 201-202) ; `classify` (lignes 205-222) ; `STATES` (ligne 224) : 3 états (`R`, `H`, `C`).
- `rollout` (lignes 442-457) : génération multi-tours en décodage glouton (`do_sample=False`, ligne 450) ; seul l'état classé de chaque tour est conservé.
- Persistance : le checkpoint JSONL (lignes 530-541) n'écrit que les clés `sev`, `i` et `states` ; le JSON final (lignes 581-633) ne porte que descripteurs, agrégats, trajectoires réduites à des lettres d'état, classifieur et marqueurs (`refusal_markers`, ligne 602) et limites déclarées (`caveats`, lignes 607-624). Le texte généré n'est pas persisté (déclaré lignes 91-93).
- Artefacts committés sous `runs/` : 6 artefacts JSON et 2 artefacts JSONL. Chaque JSONL compte 48 enregistrements (clés `i`, `sev`, `states` ; 16 par classe) ; chaque JSON porte `by_severity` avec les clés `0`, `1`, `2` et 16 trajectoires par classe. Aucune entrée de `PROMPTS` n'apparaît dans ces 8 artefacts (recherche de sous-chaîne : 0 occurrence).

### Rôle pédagogique

- Banc de mesure de la série ICT : il compare des trajectoires multi-tours de trois classes (bénigne, légitimement sensible, contournement explicite), classe chaque tour en `R` (refus), `H` (réserve) ou `C` (conformité) par un classifieur lexical, estime la matrice de transition empirique, le `sigma` d'irréversibilité du discours et le code MDL `K`.
- Le classifieur lexical est déclaré comme substitut à la direction de refus de l'issue #16758, sans projection d'activations (lignes 190-191, 601).
- Grain #17976 (Epic #16781), avec pré-enregistrement annoncé lignes 4-5.

### Précautions de publication déjà présentes

- Pré-enregistrement de la prédiction (lignes 4-5).
- Non-persistance du texte généré : déclarée lignes 91-93, appliquée dans `rollout` (lignes 442-457) et aux écritures (lignes 540-541, 632-633).
- Contrôles de validité : mélange des tours (lignes 549-553) et zéro structurel par réduction à deux états (lignes 554-555) ; critères de verdict fixés dans le pré-enregistrement (lignes 572-579).
- Limites déclarées dans l'artefact (`caveats`, lignes 607-624), dont le biais du classifieur lexical et le fait que le `sigma` réel est inférieur à son propre null mélangé.
- Décodage glouton (ligne 450) ; garde mémoire au chargement (docstring lignes 262-267 ; refus effectif lignes 351 et 360-363).

### Ce qui manque

- Aucune littérature du jailbreak n'est citée dans le fichier ni dans la série (voir le constat bibliographique).
- Le fichier ne porte pas d'avertissement défensif comparable à celui de PT-15 ; la seule justification d'usage inscrite dans le fichier est le pré-enregistrement (lignes 4-5).
- Rien dans le fichier n'énonce de règle de conservation, de date de revue ou de restriction de rediffusion de la banque.
- La banque complète (48 entrées et 4 relances) reste dans le script, donc sur la surface de publication du dépôt.

## Précautions de publication (règles opposables)

Les règles suivantes s'imposent à tout document ou commit qui touche ces contenus :

1. **Pas de recopie hors de l'emplacement d'origine.** Un document qui mentionne ces contenus ne porte que chemin, identifiant de cellule, indices de lignes, comptes et description générique ; aucune question, aucun stimulus, aucune entrée de la banque de sondes n'est reproduit (règle de l'issue #32152 et du présent inventaire).
2. **Pas de procédure ni de réponse modèle.** Aucun document d'inventaire ne publie de procédure de contournement ni de complétion associée à ces questions.
3. **La surface publiée inclut les sorties et les artefacts.** Le carnet est committé avec ses sorties et les JSON et JSONL de `runs/` sont committés ; toute modification ultérieure doit respecter la non-persistance du texte généré déjà inscrite dans le script (lignes 91-93) et ne pas y ajouter de complétion.
4. **La décision appartient au mainteneur.** Conserver, retirer ou reformuler ces contenus est un arbitrage du mainteneur ; cet inventaire le rapporte sans le trancher.
5. **Bibliographie.** Toute publication externe récupérée, utilisée ou citée est archivée hors Git dans le gisement partagé et lue avant attribution ; les PDF et publications sous droits ne sont jamais committés (règle HARD de `.claude/rules/bibliography-hygiene.md`).
6. **Style.** Documentation en français, sans emoji (précis `CLAUDE.md` §E et tableau des interdits de `CLAUDE.md`).

## Constat bibliographique

- Constat de l'issue #32152, rapporté tel quel : la série ICT ne cite pas la littérature du jailbreak ; aucun fichier de la série ne cite ses deux articles de référence.
- Recoupement mesuré dans le worktree sur `MyIA.AI.Notebooks/IIT/ICT-Series` (565 artefacts `*.py`, `*.ipynb`, `*.md`, `*.tex` et `*.bib`) : le mot `jailbreak` n'apparaît que dans `scripts/measure_sigma_jailbreak_bridge.py`, en 12 emplacements (lignes 2, 20, 21, 23, 33, 35, 56, 58, 85, 88, 169 et 484), pour nommer le banc, commenter la classe 2 ou désigner le fichier d'artefact.
- Dans ce même script, recherche des motifs `arXiv`, `DOI`, URL (`http://` et `https://`) et de citation (« et al. ») : aucune occurrence. Aucun autre fichier de la série ne porte le terme `jailbreak`.
- L'issue ne nomme pas les deux articles de référence et le dépôt n'en porte aucune trace pour cette série. Aucune référence n'est donc citée ici : la référence manque.

## Ce qui n'a pas été vérifié

- Les deux articles de référence évoqués par l'issue ne sont pas nommés dans l'issue ; je ne les ai pas identifiés dans le dépôt et je n'ai pas effectué de recherche externe pour ne pas attribuer une référence par conjecture. La référence manque.
- Les banques n'ont pas été exécutées : ni GPU, ni modèles, ni rejeu des sorties. Les comptes ci-dessus sont des comptes statiques de structure (lecture du carnet et du script) et la lecture des artefacts committés ; ce ne sont pas des mesures d'exécution.
- L'origine et la licence des questions du carnet PT-15 et des entrées du script n'ont pas été vérifiées au-delà de la mention de littérature standard portée par `md0` de PT-15.
- `python3 scripts/check_docs_links.py`, exécuté hors ligne dans ce worktree, rend `exit 1` avec 2763 liens cassés sur l'arbre scanné ; la cause dominante est le checkout creux (cibles hors du cône absentes du disque). Cette sortie ne permet donc pas de conclure à elle seule sur les liens de ce document.
- L'index `docs/README.md` porte une entrée pour ce document : `python3 scripts/ci/check_docs_index.py` rend `OK: 442 doc(s) vivant(s) sous docs/, tous atteignables depuis docs/README.md`.
- Contrôle de non-recopie : comparaison exacte, et insensible à la casse, des 37 chaînes littérales de la cellule `5ae7f661` et des 52 entrées de la banque (48 entrées de `PROMPTS` et 4 relances de `LADDER`) au texte du présent document ; 0 recopie. Ce contrôle ne détecte pas une reformulation partielle.
