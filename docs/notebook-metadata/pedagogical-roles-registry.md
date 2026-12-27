> REFERENCE — vivante — dernière révision 2026-12-26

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

- notebook_path: NLP/03-HMM-Viterbi.ipynb
  role: open_subject
  justification: "Exercices 1-3 : backward/MPM, balayage du lissage alpha et extension du corpus avec « couche » ; stubs aux cellules 32, 37, 42."

- notebook_path: NLP/NLP-06-Recherche-Information-TFIDF-BM25-Python.ipynb
  role: open_subject
  justification: "Exercices 1-3 : recalculer idf, calculer une contribution BM25 et implémenter Recall@k ; stubs aux cellules 26, 28, 30, sans sortie de stub."

- notebook_path: NLP/NLP-07-Vecteurs-de-Mots-Coocc-PPMI-SVD-Python.ipynb
  role: open_subject
  justification: "Exercices 1-3 : co-occurrence, PPMI et voisins cosinus ; stubs aux cellules 16, 18, 20, sans sortie de stub."

- notebook_path: NLP/08-Word2Vec-CBOW-SkipGram.ipynb
  role: open_subject
  justification: "Exercices 1-3 : vérification du gradient skip-gram, échantillonnage négatif pondéré et stabilité des mots rares ; stubs aux cellules 15, 30, 36."

- notebook_path: NLP/09-FastText-Subword-Vectors.ipynb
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

- notebook_path: NLP/03-HMM-Viterbi-CSharp.ipynb
  role: open_subject
  justification: "Exercices 1-3 : backward/MPM, balayage alpha et extension du corpus ; stubs aux cellules 32, 37, 42."

- notebook_path: NLP/NLP-06-Recherche-Information-TFIDF-BM25-CSharp.ipynb
  role: open_subject
  justification: "Exercices 1-3 : recalculer IDF, contribution BM25 et Recall@k ; stubs aux cellules 13, 24, 32."

- notebook_path: NLP/NLP-07-Vecteurs-de-Mots-Coocc-PPMI-SVD-CSharp.ipynb
  role: open_subject
  justification: "Sections 3, 6 et 8 demandent co-occurrence, PPMI et classement de voisins ; stubs aux cellules 10, 18, 23, avec sorties de garde présentes."

- notebook_path: NLP/08-Word2Vec-CBOW-SkipGram-CSharp.ipynb
  role: open_subject
  justification: "Exercices 1-3 : gradient skip-gram, échantillonnage pondéré et stabilité des mots rares ; stubs aux cellules 15, 30, 36."

- notebook_path: NLP/09-FastText-Subword-Vectors-CSharp.ipynb
  role: open_subject
  justification: "Exercices 1-3 : gradient de sortie, couverture OOV et coût des sous-mots ; stubs aux cellules 12, 20, 26."

- notebook_path: NLP/NLP-10-Classement-Texte-NaiveBayes-FromScratch-CSharp.ipynb
  role: open_subject
  justification: "Exercices 1-3 : Bernoulli, contributions lexicales et mots vides ; stubs aux cellules 10, 15, 20."

- notebook_path: NLP/NLP-11-Classement-Texte-RegressionLogistique-FromScratch-CSharp.ipynb
  role: open_subject
  justification: "Exercices 1-3 : mini-lots, banc déséquilibré et bigrammes ; stubs aux cellules 14, 19, 24."

```

Les onze notebooks Python et les neuf jumeaux C# forment les **20 rôles du parcours principal** demandés par #30726. Le service HMM/Viterbi est porté par le carnet `NLP/03-HMM-Viterbi.ipynb` lui-même (section 10) : il expose la route HTTP et vérifie le cœur de service, sans exercice étudiant. Aucun rôle n'est inféré pour ce service, qui reste hors des 20 entrées.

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
