> REFERENCE — vivante — dernière révision 2026-12-28

# Registre des rôles pédagogiques — `pedagogical_role`

**Issue parente** : [#15080](https://github.com/jsboige/CoursIA/issues/15080) — critère 4 (le compteur d'exercices s'inverse)
**Pattern de** : `scientific-review-registry.md` (c.997, axe 3) — whitelist curée, même mécanique de chargement
**Auteur du registre** : myia-po-2027 / lane `myia-po-2027:CoursIA`
**Date de fondation** : 2026-09-23
**Base SHA** : `d762eb527a14` (origin/main)

***

## 1. Purpose

Aucun champ du catalogue ne dit **à quoi sert le notebook pour un étudiant**. `status: READY` signifie « s'exécute proprement » et se lit à tort « prêt à être confié à un étudiant » : un corrigé entièrement résolu est parfaitement `READY` et parfaitement inutilisable comme sujet ; réciproquement, un énoncé sans support de code peut porter `forensic_category: NO_CODE` et être un vrai sujet ouvert (mesures #15080 §1-§3).

Le rôle pédagogique est un **jugement éditorial** — il n'est pas dérivable du fichier (un `# TODO etudiant` survit dans une solution complète). Il vit donc dans ce registre whitelist curé, lu par `generate_catalog.py` (`_load_pedagogical_roles_registry`), fail-OPEN : une entrée absente ou invalide laisse le champ `""`, elle ne devine jamais.

**Pourquoi un registre et pas une heuristique** : même raison que le registre axe 3 — l'instrument lit la présence d'un marqueur, jamais l'état du travail. Seule une décision de lecture humaine distingue « trois sujets sans endroit pour écrire » de « pas d'exercice du tout », qui rendaient le même couple `(0, false)` à la sortie de `count_exercises.py` avant #15092.

## 2. Format YAML — schéma

```yaml
- notebook_path: <chemin relatif depuis MyIA.AI.Notebooks/>
  role: <open_subject|worked_solution|method_demo>
  justification: <preuve de lecture, mesurée firsthand>
```

### Vocabulaire fermé (3 valeurs)

| Token | Sens (issue #15080 : « a minima ») | Contre-exemple qui le distingue |
|---|---|---|
| `open_subject` | sujet ouvert — l'étudiant a un travail à produire | un énoncé **sans** cellule où écrire reste un sujet ouvert (le défaut est l'absence de support, pas l'absence de sujet) |
| `worked_solution` | corrigé — solution complète, référence à lire | les marqueurs `# TODO` y survivent alors que le corps répond à l'énoncé |
| `method_demo` | démonstration de méthode — grain de cours, pas un exercice | mérite son `0` au compteur d'exercices ; c'est lui qui rend le `0` des autres diagnostiquable |

Une valeur hors vocabulaire est écartée avec avertissement à la génération (jamais silencieusement acceptée).

## 3. Entrées (les cinq notebooks lus firsthand dans #15080)

```yaml
- notebook_path: GenAI/RAG-et-Memoire-Semantique/RAG-05-Stockage-Vectoriel-Python.ipynb
  role: worked_solution
  justification: "3 exercices entièrement résolus et exécutés (ec 12/13/14, sorties présentes) ; mur_latence_exo/prix_du_rappel/filtre_multiple répondent à leur énoncé (mesuré #15080 §1)"

- notebook_path: GenAI/Integrations-DotNet/CopilotSDK/CopilotSDK-01-GitHub-Binding-CSharp.ipynb
  role: open_subject
  justification: "3 sujets réellement ouverts, aucune cellule où écrire — le défaut est l'absence de support, pas l'absence de sujet (mesuré #15080 §1)"

- notebook_path: GenAI/RAG-et-Memoire-Semantique/RAG-05b-Stockage-Vectoriel-Serveur-Python.ipynb
  role: open_subject
  justification: "6 exercices énoncés et stubbés (cellules 18, 20, 26, 48, 50, 52 — marqueurs « TODO etudiant », corps exécutable) après la fusion #23588 qui a joint l'ancien 05c ; le corps du carnet porte la mesure complète (sections 2 à 7) mais l'étudiant a un travail à produire — le 0 du compteur d'exercices mesuré en #15080 §5 ne vaut plus (relu firsthand 2026-10-30)"

- notebook_path: GenAI/Video/01-Foundation/Video-01-1b-Video-Slideshow-Bonus-Python.ipynb
  role: open_subject
  justification: "énoncé de challenge (5 images nommées, OUTPUT_DIR, 0.5 pts, soumission par PR) ; a reçu depuis 5 cellules de code exécutées avec stubs C.1 (3 exercices « a completer », OUTPUT_DIR défini cells 4/7/12) — le livrable reste le travail étudiant. NB : chemin déplacé depuis GenAI/Texte/ (le catalogue référence déjà Video/01-Foundation/)"
  # role note: challenge enoncé + 3 exercices stubbés a completer -> le sujet est le livrable etudiant

- notebook_path: GenAI/Texte/Texte-10e-LLamaSharp_DotNet_BakeOff-Python.ipynb
  role: method_demo
  justification: "bake-off de méthode (benchmarks multi-configs), pas un exercice ; projet csproj reconstruit in-notebook (cell 3, #15570), modèle résolu relatif au harnais TOOLS — 0 chemin _scratch en code"
```

## 3a. Série NLP — rôles relus firsthand (2026-12-07)

Les rôles ci-dessous couvrent le parcours principal en Python et ses jumeaux C#, lus firsthand. Les sections et stubs d’exercices (`TODO`) appuient le classement `open_subject`. Les index de cellules cités sont ceux du notebook à cette date ; les cellules d’exercice peuvent contenir des sorties de contrôles, qui ne sont pas prises pour des solutions.

```yaml
- notebook_path: NLP/NLP-01-TAL_Du_Mot_Aux_Dependances-Python.ipynb
  role: open_subject
  justification: "Sections 9, exercices 1-3 : lemmes, sujets elliptiques et recherche morphosyntaxique ; stubs aux cellules 39, 41, 43."

- notebook_path: NLP/NLP-02-NGrammes_Modeles_De_Langue-Python.ipynb
  role: open_subject
  justification: "Exercices 1-3 : vocabulaire/OOV, lissage add-k et courbes de perplexité jusqu’à n=4 ; stubs aux cellules 18, 28, 38."

- notebook_path: NLP/NLP-05-CRF_Etiquetage_Sequentiel-Python.ipynb
  role: open_subject
  justification: "Exercices 1-3 : décodage marginal, balayage d’hyperparamètres et feature gazetteer ; stubs aux cellules 45, 47, 49."

- notebook_path: NLP/NLP-04-PCFG_CYK_Parsing-Python.ipynb
  role: open_subject
  justification: "Exercices 1-3 : lissage des règles, comptage des dérivations et renforcement de la lecture nominale ; stubs aux cellules 26, 39, 44."

- notebook_path: NLP/NLP-03-HMM-Viterbi-Python.ipynb
  role: open_subject
  justification: "Exercices 1-3 : backward/MPM, balayage du lissage alpha et extension du corpus avec « couche » ; stubs aux cellules 32, 37, 42."

- notebook_path: NLP/NLP-06-Recherche-Information-TFIDF-BM25-Python.ipynb
  role: open_subject
  justification: "Exercices 1-3 : recalculer idf, calculer une contribution BM25 et implémenter Recall@k ; stubs aux cellules 26, 28, 30, sans sortie de stub."

- notebook_path: NLP/NLP-07-Vecteurs-de-Mots-Coocc-PPMI-SVD-Python.ipynb
  role: open_subject
  justification: "Exercices 1-3 : co-occurrence, PPMI et voisins cosinus ; stubs aux cellules 16, 18, 20, sans sortie de stub."

- notebook_path: NLP/NLP-08-Word2Vec-CBOW-SkipGram-Python.ipynb
  role: open_subject
  justification: "Exercices 1-3 : vérification du gradient skip-gram, échantillonnage négatif pondéré et stabilité des mots rares ; stubs aux cellules 15, 30, 36."

- notebook_path: NLP/NLP-09-FastText-Subword-Vectors-Python.ipynb
  role: open_subject
  justification: "Exercices 1-3 : gradient de sortie, couverture OOV et coût du vocabulaire de sous-mots ; stubs aux cellules 12, 20, 26."

- notebook_path: NLP/NLP-10-Classement-Texte-NaiveBayes-FromScratch-Python.ipynb
  role: open_subject
  justification: "Exercices 1-3 : variante Bernoulli, explication d’une prédiction et mesure après retrait des mots vides ; stubs aux cellules 10, 15, 20."

- notebook_path: NLP/NLP-11-Classement-Texte-RegressionLogistique-FromScratch-Python.ipynb
  role: open_subject
  justification: "Exercices 1-3 : mini-lots, banc déséquilibré et bigrammes avec régularisation ; stubs aux cellules 14, 19, 24."

- notebook_path: NLP/NLP-02-NGrammes_Modeles_De_Langue-CSharp.ipynb
  role: open_subject
  justification: "Exercices 1-3 : vocabulaire/OOV, lissage add-k et courbes de perplexité ; stubs aux cellules 18, 28, 38."

- notebook_path: NLP/NLP-04-PCFG_CYK_Parsing-CSharp.ipynb
  role: open_subject
  justification: "Exercices 1-3 : lissage add-one, comptage des dérivations et extension du treebank ; stubs aux cellules 26, 40, 45."

- notebook_path: NLP/NLP-03-HMM-Viterbi-CSharp.ipynb
  role: open_subject
  justification: "Exercices 1-3 : backward/MPM, balayage alpha et extension du corpus ; stubs aux cellules 32, 37, 42."

- notebook_path: NLP/NLP-06-Recherche-Information-TFIDF-BM25-CSharp.ipynb
  role: open_subject
  justification: "Exercices 1-3 : recalculer IDF, contribution BM25 et Recall@k ; stubs aux cellules 13, 24, 32."

- notebook_path: NLP/NLP-07-Vecteurs-de-Mots-Coocc-PPMI-SVD-CSharp.ipynb
  role: open_subject
  justification: "Sections 3, 6 et 8 demandent co-occurrence, PPMI et classement de voisins ; stubs aux cellules 10, 18, 23, avec sorties de garde présentes."

- notebook_path: NLP/NLP-08-Word2Vec-CBOW-SkipGram-CSharp.ipynb
  role: open_subject
  justification: "Exercices 1-3 : gradient skip-gram, échantillonnage pondéré et stabilité des mots rares ; stubs aux cellules 15, 30, 36."

- notebook_path: NLP/NLP-09-FastText-Subword-Vectors-CSharp.ipynb
  role: open_subject
  justification: "Exercices 1-3 : gradient de sortie, couverture OOV et coût des sous-mots ; stubs aux cellules 12, 20, 26."

- notebook_path: NLP/NLP-10-Classement-Texte-NaiveBayes-FromScratch-CSharp.ipynb
  role: open_subject
  justification: "Exercices 1-3 : Bernoulli, contributions lexicales et mots vides ; stubs aux cellules 10, 15, 20."

- notebook_path: NLP/NLP-11-Classement-Texte-RegressionLogistique-FromScratch-CSharp.ipynb
  role: open_subject
  justification: "Exercices 1-3 : mini-lots, banc déséquilibré et bigrammes ; stubs aux cellules 14, 19, 24."

```

Les onze notebooks Python et les neuf jumeaux C# forment les **20 rôles du parcours principal** demandés par #30726. Le service HMM/Viterbi est porté par le carnet `NLP/NLP-03-HMM-Viterbi-Python.ipynb` lui-même (section 10) : il expose la route HTTP et vérifie le cœur de service, sans exercice étudiant. Aucun rôle n'est inféré pour ce service, qui reste hors des 20 entrées.

## 3b. Parcours principal ECE — GameTheory, paliers 01 à 17, côté Python — rôles relus firsthand (2026-12-28)

Les rôles ci-dessous couvrent les carnets du parcours principal ECE demandés par #29556 (fille #35050), lus firsthand : titres d’exercices, corps des cellules d’exercice et sorties de garde. Dix-huit entrées couvrent les paliers 01 à 17, le palier 02 en deux volets (une suite Part2 et le palier principal). Tous portent des exercices ouverts — l’étudiant a un travail à produire — d’où `open_subject`. Les index de cellules cités sont comptés à partir de 0 sur toutes les cellules du carnet à cette date. Depuis la fusion de #35073 et les éclatements d’énoncés de #35120 §1, chaque exercice dispose d’un énoncé propre dans sa propre cellule markdown ; les cellules de travail restent parfois partagées par plusieurs exercices (carnets 12, 13, 14, 16 et 17), et l’exercice 4 du carnet 12 reste énoncé sans cellule de travail propre. Les exemples guidés crédités à un auteur (04, 06, 08) sont des résolutions, lues comme telles et non comptées comme exercices ouverts.

```yaml
- notebook_path: GameTheory/GameTheory-01-Setup-Python.ipynb
  role: open_subject
  justification: "Exercices 1-3 : stratégie strictement dominée et élimination d’actions, équilibre mixte résolu à la main, vérification d’un équilibre par les meilleures réponses ; stubs aux cellules 60, 68 et 73."

- notebook_path: GameTheory/GameTheory-02-NormalForm-Part2-Python.ipynb
  role: open_subject
  justification: "Exercices 1-3 : trois équilibres de la bataille des sexes, matrice 5x5 de Pierre-Feuille-Ciseaux-Lézard-Spock et complexité de l’énumération des supports ; stubs aux cellules 31, 33 et 35."

- notebook_path: GameTheory/GameTheory-02-NormalForm-Python.ipynb
  role: open_subject
  justification: "Section 9, exercices 1-4 : variante à trois actions du dilemme du prisonnier, matching pennies à trois faces, coordination avec communication et élimination itérée des stratégies faiblement dominées ; stubs aux cellules 39, 41, 43 et 45."

- notebook_path: GameTheory/GameTheory-03-Topology2x2-Python.ipynb
  role: open_subject
  justification: "Exercices 11.1 et 11.2 (voisins de swap), 9.8 (lemme de Burnside, cartographie de quatre jeux célèbres, commutation du renommage et des swaps) et 11.3 (recensement des jeux 2x2 par structure de Nash) ; stubs aux cellules 17, 43, 72, 74, 76 et 80."

- notebook_path: GameTheory/GameTheory-04-NashEquilibrium-Python.ipynb
  role: open_subject
  justification: "Exercices 1-5 : élimination itérée des stratégies dominées, seuil de dégénérescence du RPS biaisé, équilibre mixte du jeu du poulet, jeu 3x3 à équilibre unique par élimination et chasse au cerf quand varie le gain du lièvre ; stubs aux cellules 9, 37, 47, 51 et 55 ; les exemples guidés de la section 10 sont des résolutions de TP créditées à leur auteur."

- notebook_path: GameTheory/GameTheory-05-ZeroSum-Minimax-Python.ipynb
  role: open_subject
  justification: "Exercices 1-4 : frontière du théorème minimax, Colonel Blotto à cinq soldats et deux champs de bataille, vérification du théorème minimax et détection d’un point-selle en stratégies pures ; stubs aux cellules 33, 43, 45 et 47."

- notebook_path: GameTheory/GameTheory-06-EvolutionTrust-Python.ipynb
  role: open_subject
  justification: "Exercices 1 et 2 (écart d’exploitabilité entre deux panels, seuil de coopération selon l’horizon) et exercices bonus de bruit uniforme, de taille de population et de Generous TitForTat ; stubs aux cellules 29, 53, 74, 76 et 78 ; les exemples guidés 2 à 4 sont des résolutions créditées (PR #28609)."

- notebook_path: GameTheory/GameTheory-07-ExtensiveForm-Python.ipynb
  role: open_subject
  justification: "Exercices 1-3 (section 8) : équilibre parfait en sous-jeux de l’ultimatum par induction arrière, arbre d’un jeu séquentiel à trois joueurs et vérification d’un profil candidat ; stubs aux cellules 28, 30 et 32."

- notebook_path: GameTheory/GameTheory-08-CombinatorialGames-Python.ipynb
  role: open_subject
  justification: "Exercices 1-3 : classification P/N d’un jeu de soustraction, théorème de Sprague-Grundy sur une somme de jeux et coup gagnant par la table de Grundy ; stubs aux cellules 6, 23 et 35 ; les exemples guidés de la section 6 sont des résolutions créditées à leur auteur."

- notebook_path: GameTheory/GameTheory-09-BackwardInduction-Python.ipynb
  role: open_subject
  justification: "Exercices 1-5 : ultimatum à trois tours, duel, duopole de Stackelberg (trois constructeurs stubbés dans une même cellule), induction arrière sur un jeu séquentiel et jeu de Take-Away ; stubs aux cellules 40, 42 et 44."

- notebook_path: GameTheory/GameTheory-10-ForwardInduction-SPE-Python.ipynb
  role: open_subject
  justification: "Exercices 1-5 : jeu Beer-Quiche, négociation avec option extérieure, engagement séquentiel, entrée avec signal de prix et identification des équilibres parfaits en sous-jeux ; stubs aux cellules 34, 36 et 38."

- notebook_path: GameTheory/GameTheory-11-BayesianGames-Python.ipynb
  role: open_subject
  justification: "Exercices 1-4 : enchère tout-payer bayésienne, enchère de Vickrey, sélection adverse et enchère au premier prix comme équilibre bayésien de Nash ; stubs aux cellules 49, 51, 53 et 55."

- notebook_path: GameTheory/GameTheory-12-ReputationGames-Python.ipynb
  role: open_subject
  justification: "Exercices 1, 2, 3 et 5 : jeu Beer-Quiche, réputation avec plusieurs adversaires simultanés, cheap talk avec vérification et dilemme du prisonnier répété ; stubs aux cellules 28, 31 (exercices 2 et 3 dans une même cellule) et 35 ; l’exercice 4 (paradoxe de la chaîne de magasins) est énoncé à la cellule 32 sans cellule de travail propre."

- notebook_path: GameTheory/GameTheory-13-ImperfectInfo-CFR-Python.ipynb
  role: open_subject
  justification: "Exercices 1-9 : distance L1 à l’équilibre de Nash, transformation affine, décomposition produit à quatre actions, composabilité du circuit CFR, CFR sur pierre-feuille-ciseaux, analyse de convergence, variantes MCCFR et jeu personnalisé, Kuhn poker ; stubs aux cellules 30, 55, 57, 59, 63, 67 (exercices 6 à 8 dans une même cellule) et 69."

- notebook_path: GameTheory/GameTheory-14-DifferentialGames-Python.ipynb
  role: open_subject
  justification: "Exercices 1-6 : Stackelberg asymétrique, jeu LQ à somme nulle, valeur de l’engagement, Stackelberg à trois joueurs, jeu de poursuite-évasion et duopole dynamique linéaire-quadratique ; stubs aux cellules 48 (exercice 3), 49 (exercices 1, 2 et 4 dans une même cellule), 51 et 53."

- notebook_path: GameTheory/GameTheory-15-CooperativeGames-Python.ipynb
  role: open_subject
  justification: "Exercices 1-4 : vote au Conseil de l’UE, noyau d’un partage d’héritage, contribution marginale dans un jeu de vote et programmation de la valeur de Shapley ; stubs aux cellules 59, 61, 63 et 65."

- notebook_path: GameTheory/GameTheory-16-MechanismDesign-Python.ipynb
  role: open_subject
  justification: "Exercices 1-6 : enchère tout-payer (en section 3, puis reprise en section 7), comptage des paires bloquantes d’un matching, VCG pour biens publics, manipulation dans Gale-Shapley et enchère combinatoire ; stubs aux cellules 15, 41 et 56 (exercices 3 à 6 dans une même cellule)."

- notebook_path: GameTheory/GameTheory-17-MultiAgent-RL-Python.ipynb
  role: open_subject
  justification: "Calcul d’exploitabilité, convergence du fictitious play sur matching pennies et exercices de la section 8 (RPS biaisé, PSRO appliqué à matching pennies, Q-learning indépendant, suivi du win rate) ; stubs aux cellules 14, 19, 41 (exercice 2) et 42 (exercices 1, 3 et 4 dans une même cellule)."
```

Ces entrées couvrent le seul parcours principal ECE en Python ; tout autre carnet de la série GameTheory reste hors du registre, son champ vide étant l’état honnête par défaut (§4). La difficulté ne se déclare pas ici : elle vient du manifeste de qualification (fille #35050, point 2).

## 4. Extension du registre

Le registre démarre aux cinq notebooks cités par #15080 (« je n'extrapole pas au reste du corpus »). Une nouvelle entrée exige :
1. une **lecture firsthand** du notebook (rôle par contenu, cf `exercise-example-labeling`) ;
2. une **justification mesurée** citée (compteur, cellules, ec) ;
3. un des trois tokens du vocabulaire — au-delà, proposer l'élargissement du vocabulaire dans l'issue parente.

909 entrées sur 1124 n'ont jamais été auditées sous cet angle : le champ vide est l'état honnête par défaut, pas un manque à combler en masse.

## 5. Voir aussi

- [#15080](https://github.com/jsboige/CoursIA/issues/15080) — audit fondateur (fiche D01, re-mesuré firsthand)
- `scripts/notebook_tools/generate_catalog.py` — loader `_load_pedagogical_roles_registry` + champ `pedagogical_role`
- `scientific-review-registry.md` — pattern whitelist curé (axe 3)
- `editorial-review-registry.md` — pattern whitelist curé (axe 1)
