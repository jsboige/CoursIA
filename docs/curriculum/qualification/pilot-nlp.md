# Série pilote `NLP` — qualification complète

> REFERENCE — vivante — dernière révision 2026-12-29

Vingt-trois carnets, vingt-trois valeurs justifiées. La série `MyIA.AI.Notebooks/NLP` a été
choisie comme pilote parce qu'elle est **assez petite pour être qualifiée
valeur par valeur** et **assez large pour couvrir l'étendue** des deux axes : du `D2`
au `D4`, du `R1` au `R2`.

Treize carnets Python, neuf jumeaux C# (carnets 02, 03, 04, 06, 07, 08, 09, 10 et 11)
et un jumeau Rust (carnet 06) : les vingt-trois sont qualifiés dans le manifeste et lus
ci-dessous, dans l'ordre du manifeste. La série continue de grandir — d'autres jumeaux
Rust sont en cours d'ajout : **le manifeste reste la liste de référence**, cette page est
datée.

Toutes les mesures vivent dans [manifest.json](manifest.json) et y sont
**relues sur l'arbre** par l'organe (`--check` / `--refresh`) ; aucune n'est
écrite à la main. Le manifeste porte aussi, par carnet, une justification courte, celle
que lit le générateur de catalogue. Ce document porte la lecture détaillée — pourquoi
cette difficulté, pourquoi cette dimension recherche, quelles sections et quels
exercices le fondent — et renvoie au manifeste pour les nombres.

## Vue d'ensemble

| Carnet | Difficulté | Recherche | P | O | A | Kernel |
|---|---|---|---|---|---|---|
| NLP-01-TAL_Du_Mot_Aux_Dependances-Python.ipynb | **D2** | R1 | 1 | 3 | 2 | Python 3 (coursia-ml-training) |
| NLP-02-NGrammes_Modeles_De_Langue-Python.ipynb | **D2** | R1 | 2 | 3 | 2 | coursia-ml-training |
| NLP-02-NGrammes_Modeles_De_Langue-CSharp.ipynb | **D2** | R1 | 2 | 3 | 2 | .NET (C#) |
| NLP-03-HMM-Viterbi-Python.ipynb | **D3** | R2 | 2 | 2 | 3 | Python 3 (ipykernel) |
| NLP-03-HMM-Viterbi-CSharp.ipynb | **D3** | R2 | 2 | 3 | 3 | .NET (C#) |
| NLP-04-PCFG_CYK_Parsing-Python.ipynb | **D3** | R1 | 3 | 2 | 3 | Python 3 (coursia-ml-training) |
| NLP-04-PCFG_CYK_Parsing-CSharp.ipynb | **D3** | R1 | 3 | 3 | 3 | .NET (C#) |
| NLP-05-CRF_Etiquetage_Sequentiel-Python.ipynb | **D3** | R2 | 3 | 2 | 3 | Python 3 (ipykernel) |
| NLP-05b-Joint-Discrete-Diffusion-Python.ipynb | **D3** | R1 | 3 | 2 | 3 | Python 3 |
| NLP-06-Recherche-Information-TFIDF-BM25-Python.ipynb | **D2** | R1 | 1 | 1 | 2 | Python 3 |
| NLP-06-Recherche-Information-TFIDF-BM25-CSharp.ipynb | **D2** | R1 | 1 | 1 | 2 | .NET (C#) |
| NLP-06-Recherche-Information-TFIDF-BM25-Rust.ipynb | **D2** | R1 | 1 | 1 | 2 | Rust |
| NLP-07-Vecteurs-de-Mots-Coocc-PPMI-SVD-Python.ipynb | **D2** | R1 | 2 | 1 | 2 | Python 3 |
| NLP-07-Vecteurs-de-Mots-Coocc-PPMI-SVD-CSharp.ipynb | **D2** | R1 | 2 | 2 | 2 | .NET (C#) |
| NLP-08-Word2Vec-CBOW-SkipGram-Python.ipynb | **D3** | R2 | 2 | 1 | 3 | Python 3 |
| NLP-08-Word2Vec-CBOW-SkipGram-CSharp.ipynb | **D3** | R2 | 2 | 2 | 3 | .NET (C#) |
| NLP-09-FastText-Subword-Vectors-Python.ipynb | **D3** | R2 | 2 | 1 | 3 | Python 3 |
| NLP-09-FastText-Subword-Vectors-CSharp.ipynb | **D3** | R2 | 2 | 2 | 3 | .NET (C#) |
| NLP-10-Classement-Texte-NaiveBayes-FromScratch-Python.ipynb | **D2** | R1 | 2 | 2 | 2 | Python 3 |
| NLP-10-Classement-Texte-NaiveBayes-FromScratch-CSharp.ipynb | **D2** | R1 | 2 | 3 | 2 | .NET (C#) |
| NLP-11-Classement-Texte-RegressionLogistique-FromScratch-Python.ipynb | **D4** | R2 | 3 | 2 | 4 | Python3 |
| NLP-11-Classement-Texte-RegressionLogistique-FromScratch-CSharp.ipynb | **D4** | R2 | 3 | 3 | 4 | .NET (C#) |
| NLP-12-Sens-Lexicaux-WordNet-Similarite-Python.ipynb | **D2** | R1 | 2 | 2 | 2 | Python 3 |

## Ce que la série montre

- **Aucun `D1`** : les vingt-trois carnets demandent au moins une adaptation et une
  vérification chiffrée. Onze sont `D2`, dix sont `D3`, deux sont `D4` — les deux
  versions du carnet 11. Un `D1` existe dans l'échelle, il n'a pas de
  représentant ici — c'est un fait mesuré, pas un trou de la grille.
- **Ni `R0` ni `R3`** : le composant « recherche » de la série est de l'outillage
  (`R1`, quatorze carnets) et de l'exploration contrôlée (`R2`, neuf carnets), pas
  du front.
- **Une seule exigence d'API, aucun GPU, ni cloud ni WSL** :
  `NLP-03-HMM-Viterbi-Python.ipynb` héberge un service Kernel Gateway (section 10) ;
  en exécution de cours, sa cellule d'endpoint reste inactive. La série est CPU-only.
- **Sept carnets en `O3`, par deux voies.** Les carnets 01 et 02 (Python) demandent un
  téléchargement à la charge de l'étudiant — le modèle spaCy `fr_core_news_sm` (01) et
  les données `punkt`/`punkt_tab` de NLTK (02). Cinq jumeaux C# (02, 03, 04, 10, 11)
  atteignent les vraies bibliothèques Python — NLTK, `hmmlearn`, `scikit-learn` — par
  Python.NET : CPython et son environnement sont à installer avant l'exécution ; le
  carnet 02 le dit : « Aucun téléchargement n'est effectué. »
- **Deux régimes pour les jumeaux.** Quatre jumeaux C# (06, 07, 08, 09) se passent de
  Python — bibliothèque de base seule pour 06, `MathNet.Numerics` pour 07, 08 et 09 —
  et le jumeau Rust du carnet 06 tient avec la seule bibliothèque standard. Les cinq
  autres jumeaux C# (02, 03, 04, 10, 11) passent par Python.NET.
- **Un compteur d'exercices qui ne voit pas une liste numérotée** : l'organe compte
  zéro exercice dans `NLP-05b`, alors que sa section « Exercices » énonce trois
  consignes en liste numérotée, sans cellule de gabarit. L'autonomie `A3` de ce carnet
  ne se lit pas dans le compteur.
- **Aucune densité sous le plancher** : les vingt-trois carnets sont au-dessus du
  plancher ; le carnet 09 (Python), seul à y être à la première lecture, a été
  enrichi (#24930).

## Les vingt-trois qualifications

### NLP-01-TAL_Du_Mot_Aux_Dependances-Python.ipynb

**D2 · R1** — prérequis 1, outillage 3, autonomie 2

Prérequis : aucun hors Python — le carnet est auto-contenu (P1). Outillage : spaCy + modèle français `fr_core_news_sm` téléchargé par l'étudiant, dont il doit lire les sorties (MORPH, ents, arcs) (O3). Autonomie : les trois exercices sont des analyses sur le corpus (lemme le plus polymorphe, sujets elliptiques, recherche par étiquette), pas des implémentations (A2). Niveau D2 = max(1, 2). Recherche R1 : le §7 « Analyse d'erreurs — mesurer contre un jeu d'or » construit un protocole d'évaluation annoté, réutilisable ; aucune question ouverte n'est posée.

Mesures : [manifest.json](manifest.json) porte les compteurs du carnet (exercices, cellules, prose, densité) · kernel `Python 3 (coursia-ml-training)` · exigences api=False gpu=False cloud=False wsl=False

### NLP-02-NGrammes_Modeles_De_Langue-Python.ipynb

**D2 · R1** — prérequis 2, outillage 3, autonomie 2

Prérequis : notions de probabilité (MLE, perplexité, lissage) — niveau licence (P2). Outillage : NLTK (`punkt`, `punkt_tab` téléchargés par l'étudiant) (O3). Autonomie : les exercices étendent le vocabulaire, comparent add-k et add-1, complètent la courbe de perplexité — adaptation de formule et vérification, pas d'implémentation complète (A2). Niveau D2 = max(2, 2). Recherche R1 : le §7 « Courbe de perplexité vs n » est un instrument de choix reproductible ; le verdict sur le lissage est connu d'avance, ce n'est pas une exploration.

Mesures : [manifest.json](manifest.json) porte les compteurs du carnet (exercices, cellules, prose, densité) · kernel `coursia-ml-training` · exigences api=False gpu=False cloud=False wsl=False

### NLP-02-NGrammes_Modeles_De_Langue-CSharp.ipynb

**D2 · R1** — prérequis 2, outillage 3, autonomie 2

Prérequis : l'en-tête demande « C#, probabilités et NLTK avec `punkt_tab` français installé » — MLE, lissage et perplexité sont des notions de licence (P2). Outillage : les modèles NLTK (MLE, Laplace, Kneser-Ney interpolé) sont les vraies API, appelées par Python.NET ; l'agrégation et les contrôles sont en C# ; CPython et sa ressource française sont à installer, le carnet n'effectue aucun téléchargement (O3). Autonomie : les trois exercices (« Vocabulaire et OOV », « Lissage add-k », « Courbe de perplexité jusqu'à n=4 ») adaptent des formules données et orchestrent les modèles sur un protocole fourni, avec fixtures chiffrées (A2). Niveau D2 = max(2, 2). Recherche R1 : même instrument que le jumeau Python — la courbe de perplexité et les comptes de zéros ; l'énoncé de l'exercice 3 le dit lui-même, les fixtures comparent deux petits corpus « sans choisir d'hyperparamètre sur le test ».

Mesures : [manifest.json](manifest.json) porte les compteurs du carnet (exercices, cellules, prose, densité) · kernel `.NET (C#)` · exigences api=False gpu=False cloud=False wsl=False

### NLP-03-HMM-Viterbi-Python.ipynb

**D3 · R2** — prérequis 2, outillage 2, autonomie 3

Prérequis : le carnet déclare explicitement « avoir parcouru 02 (MLE, lissage, perplexité) » ; le HMM et le décodage de Viterbi y sont enseignés (P2). Outillage : hmmlearn et NLTK exécutés comme deux témoins (O2). Autonomie : forward en log-espace et Viterbi avec backpointers sont à implémenter (A3). Niveau D3 = max(2, 3). Recherche R2 : le §5 « Le cas non dégénéré — là où le contexte renverse la décision » pose une question falsifiable (le contexte change-t-il vraiment la décision ?) et la mesure ; le §6 fixe le plancher à battre, le §9 analyse les six tokens qui résistent. Le §10 « Le carnet devient un service web » héberge le cœur d'un service Kernel Gateway (`POST /nlp/viterbi`) : c'est la seule exigence d'API de la série, et la cellule d'endpoint reste inactive en exécution de cours.

Mesures : [manifest.json](manifest.json) porte les compteurs du carnet (exercices, cellules, prose, densité) · kernel `Python 3 (ipykernel)` · exigences api=True gpu=False cloud=False wsl=False

### NLP-03-HMM-Viterbi-CSharp.ipynb

**D3 · R2** — prérequis 2, outillage 3, autonomie 3

Prérequis : le carnet déclare « C# et probabilités ; CPython avec NumPy, hmmlearn et NLTK pour les témoins » et demande d'avoir parcouru le carnet 02 (MLE, lissage, perplexité) — le HMM et le décodage de Viterbi sont enseignés ici (P2). Outillage : forward et Viterbi sont écrits en C# ; les deux témoins, `hmmlearn` et NLTK, sont les vraies bibliothèques, atteintes par Python.NET — une configuration tierce à installer (O3). Autonomie : l'exercice 1 demande la table forward complète, la récurrence backward et le décodage marginal ; l'exercice 2 fige π et A pour réestimer les seules émissions sur plusieurs valeurs de α ; l'exercice 3 ajoute des exemples au seul train et mesure le test initial — implémentation, puis variation mesurée (A3). Niveau D3 = max(2, 3). Recherche R2 : mêmes sections que le jumeau Python — le §5 « Le cas non dégénéré » demande si le contexte renverse la décision et le mesure ; l'analyse d'erreurs du §9 lit les tokens qui résistent.

Mesures : [manifest.json](manifest.json) porte les compteurs du carnet (exercices, cellules, prose, densité) · kernel `.NET (C#)` · exigences api=False gpu=False cloud=False wsl=False

### NLP-04-PCFG_CYK_Parsing-Python.ipynb

**D3 · R1** — prérequis 3, outillage 2, autonomie 3

Prérequis : grammaires formelles, forme normale de Chomsky, PCFG et treebank — formalisme hors série, non enseigné ailleurs dans le corpus (P3). Outillage : NLTK (`PCFG`, `ChartParser`) comme témoin de concordance (O2). Autonomie : le recognizer CYK en programmation dynamique, puis Viterbi et inside, sont à implémenter (A3). Niveau D3 = max(3, 3). Recherche R1 : le §6 « Ambiguïté mesurée » et le §7 « Témoin NLTK » forment un instrument de vérification, mais la concordance attendue est connue d'avance — ce n'est pas une exploration, c'est un contrôle.

Mesures : [manifest.json](manifest.json) porte les compteurs du carnet (exercices, cellules, prose, densité) · kernel `Python 3 (coursia-ml-training)` · exigences api=False gpu=False cloud=False wsl=False

### NLP-04-PCFG_CYK_Parsing-CSharp.ipynb

**D3 · R1** — prérequis 3, outillage 3, autonomie 3

Prérequis : le carnet déclare « C#, CPython et `nltk` pour les témoins » et recommande les notions du carnet 01 ; CFG, forme normale de Chomsky, PCFG et treebank sont le formalisme grammatical, introduit ici et hors série (P3). Outillage : les trois calculs de parsing restent en C# ; le témoin NLTK est la vraie bibliothèque, atteinte par Python.NET — CPU uniquement, sans téléchargement de corpus (O3). Autonomie : l'exercice 1 applique un lissage add-one aux productions et calcule la probabilité inside ; l'exercice 2 compte les dérivations de chaque phrase ; l'exercice 3 ajoute des copies de l'analyse nominale au treebank, réestime les probabilités et mesure la part de masse verbale sur la phrase ambiguë (A3). Niveau D3 = max(3, 3). Recherche R1 : le §6, qui mesure l'ambiguïté en comptant les dérivations, et le §7 « Témoin NLTK » vérifient la concordance sur un corpus fixé — « exacte sur les trois phrases » ; c'est un contrôle, pas une exploration.

Mesures : [manifest.json](manifest.json) porte les compteurs du carnet (exercices, cellules, prose, densité) · kernel `.NET (C#)` · exigences api=False gpu=False cloud=False wsl=False

### NLP-05-CRF_Etiquetage_Sequentiel-Python.ipynb

**D3 · R2** — prérequis 3, outillage 2, autonomie 3

Prérequis : le carnet déclare « Python 3.10+, NumPy, scikit-learn » et un prérequis hors série (TAL/entités nommées) ; le formalisme CRF, le forward-backward et la descente de gradient sont hors du programme de la série (P3). Outillage : sklearn-crfsuite et seqeval comme témoins, API à maîtriser (O2). Autonomie : le CRF linéaire de zéro (scores, forward/backward, Viterbi, NLL, gradient) est à implémenter et vérifié numériquement (A3). Niveau D3 = max(3, 3). Recherche R2 : le §8 « Ablation mesurée — quelle famille de caractéristiques porte le CRF ? » pose une question falsifiable dont le verdict n'est pas connu d'avance, et le témoin §7 (sklearn-crfsuite) fournit l'étalon externe.

Mesures : [manifest.json](manifest.json) porte les compteurs du carnet (exercices, cellules, prose, densité) · kernel `Python 3 (ipykernel)` · exigences api=False gpu=False cloud=False wsl=False

### NLP-05b-Joint-Discrete-Diffusion-Python.ipynb

**D3 · R1** — prérequis 3, outillage 2, autonomie 3

Prérequis : le socle de la série — le carnet 05 (CRF linéaire), cité par la navigation « Précédent » ; la divergence KL et la diffusion discrète sont supposées, cette dernière hors série (P3). Outillage : `numpy`, `matplotlib`, `torch` et le paquet `joint-diffusion` — la vraie classe `JointHead` est configurée sur deux jetons et interrogée (O2). Autonomie : la section « Exercices » donne trois consignes en liste numérotée, sans gabarit — modifier la corrélation du jouet en gardant des probabilités strictement positives, étendre l'énumération des masques à trois positions binaires et calculer la contribution des huit masques, comparer la multiplication par une matrice dense et par ses deux facteurs (A3). Niveau D3 = max(3, 3). Recherche R1 : la loi jointe binaire et le contre-exemple aux marginales différentes vérifient le poids r² sur une instance calculée ; le bloc « Statut des résultats » et la section « Limites et suite » disent ce qui n'est pas reproduit — les gains de débit et les évaluations humaines que rapporte l'article. Source : Bjerregaard et Winther, *Joint Discrete Diffusion* (arXiv 2612.29437), 2026.

Mesures : [manifest.json](manifest.json) porte les compteurs du carnet (exercices, cellules, prose, densité) · kernel `Python 3` · exigences api=False gpu=False cloud=False wsl=False

### NLP-06-Recherche-Information-TFIDF-BM25-Python.ipynb

**D2 · R1** — prérequis 1, outillage 1, autonomie 2

Prérequis : aucun hors Python/NumPy — le carnet construit TF-IDF et BM25 devant le lecteur sur un corpus auto-contenu de huit documents (P1). Outillage : aucun outil du domaine ; NumPy et matplotlib seuls (O1). Autonomie : les exercices réimplémentent l'idf, la contribution BM25 d'un terme et le Recall@k — adaptation de formules données, avec vérification chiffrée (A2). Niveau D2 = max(1, 2). Recherche R1 : le §4 « Classer, puis mesurer la qualité » construit un jeu de requêtes annotées et une métrique (Recall@3) réutilisables ; le verdict sur BM25 vs TF-IDF est connu d'avance.

Mesures : [manifest.json](manifest.json) porte les compteurs du carnet (exercices, cellules, prose, densité) · kernel `Python 3` · exigences api=False gpu=False cloud=False wsl=False

### NLP-06-Recherche-Information-TFIDF-BM25-CSharp.ipynb

**D2 · R1** — prérequis 1, outillage 1, autonomie 2

Prérequis : aucun hors C# — le jumeau C# du carnet Python construit TF-IDF et BM25 devant le lecteur sur le même corpus auto-contenu de huit documents (P1). Outillage : « sans moteur externe », en bibliothèque de base — aucun paquet NuGet, aucun réseau (O1). Autonomie : les trois exercices (`MonIdf`, `MonBm25Term`, `MonRecallAtK`) reprennent une formule donnée et se contrôlent sur des cas chiffrés (A2). Niveau D2 = max(1, 2). Recherche R1 : le §5 « Classer et mesurer le rappel » et le §8 « Figure : rappel moyen sur ce petit jeu fixe » forment un instrument réutilisable sur ce corpus ; le verdict sur BM25 contre TF-IDF est connu d'avance.

Mesures : [manifest.json](manifest.json) porte les compteurs du carnet (exercices, cellules, prose, densité) · kernel `.NET (C#)` · exigences api=False gpu=False cloud=False wsl=False

### NLP-06-Recherche-Information-TFIDF-BM25-Rust.ipynb

**D2 · R1** — prérequis 1, outillage 1, autonomie 2

Prérequis : aucun prérequis déclaré hors le langage — fréquence documentaire, TF-IDF, BM25 et `Recall@k` sont définis avant d'être employés (P1). Outillage : noyau `rust` (evcxr), « bibliothèque standard seule — aucune crate tierce », l'en-tête le déclare (O1). Autonomie : les trois exercices (`mon_idf`, `bm25_term`, `mon_recall`) reprennent une formule donnée et se contrôlent chacun sur un cas chiffré (A2). Niveau D2 = max(1, 2). Recherche R1 : le §5 balaie toutes les requêtes d'un ou deux termes et compte où les classements divergent — BM25 contre TF-IDF, TF-IDF contre le comptage brut ; c'est un instrument réutilisable, mais les formules annoncent ces divergences et le carnet dit qu'il ne tranche pas lequel gagne.

Mesures : [manifest.json](manifest.json) porte les compteurs du carnet (exercices, cellules, prose, densité) · kernel `Rust` · exigences api=False gpu=False cloud=False wsl=False

### NLP-07-Vecteurs-de-Mots-Coocc-PPMI-SVD-Python.ipynb

**D2 · R1** — prérequis 2, outillage 1, autonomie 2

Prérequis : algèbre linéaire (SVD, cosinus) et probabilités (PPMI) — notions de licence, non enseignées ailleurs dans la série (P2). Outillage : aucun outil du domaine ; NumPy seul (O1). Autonomie : les exercices portent sur la co-occurrence, la valeur de PPMI et les plus proches voisins — adaptation, pas d'algorithme à réécrire (A2). Niveau D2 = max(2, 2). Recherche R1 : le §5 « Mesurer le gain » pose le test décisif (écart entre cosinus congénère et cosinus d'un autre domaine). Le carnet 08 confronte ses vecteurs appris à l'espace SVD du carnet 07, et le carnet 09 confronte à 08 ; aucun des deux ne rejoue ce test congénère contre un autre domaine — l'instrument discriminant reste propre au carnet 07.

Mesures : [manifest.json](manifest.json) porte les compteurs du carnet (exercices, cellules, prose, densité) · kernel `Python 3` · exigences api=False gpu=False cloud=False wsl=False

### NLP-07-Vecteurs-de-Mots-Coocc-PPMI-SVD-CSharp.ipynb

**D2 · R1** — prérequis 2, outillage 2, autonomie 2

Prérequis : l'en-tête demande « boucles et collections C#, logarithme, produit scalaire et notions de matrice » — SVD et cosinus sont des notions de licence (P2). Outillage : `MathNet.Numerics` réalise la vraie décomposition en valeurs singulières, à appeler puis à interpréter ; les autres calculs restent pédagogiques, en C# (O2). Autonomie : les trois exercices (`MonCooc`, `MonPpmi`, `PlusProches`) adaptent des comptages et des formules fournis, avec vérification (A2). Niveau D2 = max(2, 2). Recherche R1 : le §9 « Comparer les séparations entre domaines » reprend le test du jumeau Python — pour chacun de trois domaines, l'écart entre le cosinus « même domaine » et le cosinus « autre domaine » est mesuré brut, puis après PPMI-SVD ; la lecture le dit, ce contraste « illustre le corpus de treize phrases construit pour la leçon » et « ne garantit pas la formation d'amas sémantiques sur des textes généraux ».

Mesures : [manifest.json](manifest.json) porte les compteurs du carnet (exercices, cellules, prose, densité) · kernel `.NET (C#)` · exigences api=False gpu=False cloud=False wsl=False

### NLP-08-Word2Vec-CBOW-SkipGram-Python.ipynb

**D3 · R2** — prérequis 2, outillage 1, autonomie 3

Prérequis : le §7 confronte directement au carnet 07 (statistique) ; descente de gradient, softmax et échantillonnage négatif sont des notions de licence (P2). Outillage : aucun outil du domaine ; NumPy seul (O1). Autonomie : CBOW et skip-gram sont écrits de zéro, y compris la perte, le gradient et l'échantillonnage négatif (A3). Niveau D3 = max(2, 3). Recherche R2 : le §5 « Les vecteurs ont-ils une structure ? » est une question de mesure falsifiable (similarité cosinus), et le §7 la confrontation paire par paire avec l'espace SVD du carnet 07 ; le verdict n'est pas connu d'avance.

Mesures : [manifest.json](manifest.json) porte les compteurs du carnet (exercices, cellules, prose, densité) · kernel `Python 3` · exigences api=False gpu=False cloud=False wsl=False

### NLP-08-Word2Vec-CBOW-SkipGram-CSharp.ipynb

**D3 · R2** — prérequis 2, outillage 2, autonomie 3

Prérequis : suite directe du carnet 07, qui factorisait la matrice de co-occurrence ; la descente de gradient, le softmax et l'échantillonnage négatif sont des notions de licence (P2). Outillage : `MathNet.Numerics` fournit les primitives numériques ; forward, perte et gradient analytique sont calculés à la main en C# (O2). Autonomie : l'exercice 1 écrit la vérification numérique du gradient skip-gram et doit refuser un gradient délibérément perturbé ; l'exercice 2 un échantillonnage pondéré par `freq**0.75`, avec le générateur passé en argument ; l'exercice 3 compte les cibles rares et mesure la distance entre deux entraînements — vérification, construction et mesure (A3). Niveau D3 = max(2, 3). Recherche R2 : le §5 « Les vecteurs ont-ils une structure ? » et le §7 « Confrontation avec le carnet 07 » portent la même question de mesure que le jumeau Python ; l'énoncé de l'exercice 3 met en garde : « Une norme seule ne mesure pas la stabilité », et la distance brute dépend d'une rotation globale des coordonnées.

Mesures : [manifest.json](manifest.json) porte les compteurs du carnet (exercices, cellules, prose, densité) · kernel `.NET (C#)` · exigences api=False gpu=False cloud=False wsl=False

### NLP-09-FastText-Subword-Vectors-Python.ipynb

**D3 · R2** — prérequis 2, outillage 1, autonomie 3

Prérequis : dépend du carnet 08 (word2vec), dont il reprend le modèle et le protocole ; la décomposition en sous-mots est une notion nouvelle (P2). Outillage : aucun outil du domaine ; NumPy seul (O1). Autonomie : le modèle fastText (table de sous-mots, somme, gradient) est écrit de zéro (A3). Niveau D3 = max(2, 3). Recherche R2 : le §4 « La capacité distinctive : généraliser aux mots OOV » et le §5 « Confrontation 08 vs 09 » posent la question falsifiable de la généralisation OOV ; le verdict (word2vec n'a aucun vecteur, fastText replacé) est mesuré, non supposé.

Mesures : [manifest.json](manifest.json) porte les compteurs du carnet (exercices, cellules, prose, densité) · kernel `Python 3` · exigences api=False gpu=False cloud=False wsl=False

### NLP-09-FastText-Subword-Vectors-CSharp.ipynb

**D3 · R2** — prérequis 2, outillage 2, autonomie 3

Prérequis : dépend du carnet 08 (navigation « Précédent — 08 »), des vecteurs et de la descente de gradient ; la décomposition en sous-mots est une notion nouvelle (P2). Outillage : `MathNet.Numerics` pour les primitives numériques ; le modèle de sous-mots et son gradient sont en C# — « cette version n'utilise ni hachage ni vecteur atomique supplémentaire », dit l'en-tête (O2). Autonomie : l'exercice 1 vérifie par différences finies une ligne du gradient de sortie et refuse un gradient perturbé ; l'exercice 2 calcule la couverture des mots hors vocabulaire ; l'exercice 3 le coût du vocabulaire de sous-mots (A3). Niveau D3 = max(2, 3). Recherche R2 : le §4 « Sous-mots et mots OOV » mesure la généralisation aux mots hors vocabulaire ; l'en-tête prévient que le carnet 08 « diffère aussi par la fenêtre, la dimension, les paires, l'objectif et le pas : il ne s'agit pas d'une ablation appariée ».

Mesures : [manifest.json](manifest.json) porte les compteurs du carnet (exercices, cellules, prose, densité) · kernel `.NET (C#)` · exigences api=False gpu=False cloud=False wsl=False

### NLP-10-Classement-Texte-NaiveBayes-FromScratch-Python.ipynb

**D2 · R1** — prérequis 2, outillage 2, autonomie 2

Prérequis : probabilités — Bayes, MLE, espace log, lissage — notions de licence (P2). Outillage : scikit-learn (`CountVectorizer`, `MultinomialNB`) comme témoin, plus `token_pattern` à aligner explicitement (O2). Autonomie : l'implémentation est donnée ; les exercices demandent une variante (Bernoulli présence/absence, avec le dénominateur à changer), une explication de prédiction et un traitement des mots vides — adaptation et vérification (A2). Niveau D2 = max(2, 2). Recherche R1 : le §3 « Cross-check SOTA » et le §4 « l'effet de α, mesuré » sont des instruments de mesure réutilisables ; le carnet signale lui-même que sa résolution de 12,5 points ne permet pas de distinguer un plateau, ce qui en fait un contrôle et non une exploration.

Mesures : [manifest.json](manifest.json) porte les compteurs du carnet (exercices, cellules, prose, densité) · kernel `Python 3` · exigences api=False gpu=False cloud=False wsl=False

### NLP-10-Classement-Texte-NaiveBayes-FromScratch-CSharp.ipynb

**D2 · R1** — prérequis 2, outillage 3, autonomie 2

Prérequis : le carnet prolonge les carnets 02 (estimation par MLE et lissage) et 06 (le sac-de-mots) — Bayes, MLE et logarithmes sont des notions de licence (P2). Outillage : comptages et scores sont calculés en C# ; le témoin `scikit-learn` est la vraie bibliothèque, atteinte par Python.NET — CPython et scikit-learn à configurer (O3). Autonomie : l'exercice 1 construit les probabilités de présence Bernoulli ; l'exercice 2 explique un score en ne conservant que les occurrences connues ; l'exercice 3 mesure la précision après filtrage des mots vides — adaptation de formules données, vérifiée par fixtures (A2). Niveau D2 = max(2, 2). Recherche R1 : le §3 « Cross-check SOTA » et le §4 « l'effet de α, mesuré » sont des instruments de vérification ; le carnet ne pose pas de question ouverte.

Mesures : [manifest.json](manifest.json) porte les compteurs du carnet (exercices, cellules, prose, densité) · kernel `.NET (C#)` · exigences api=False gpu=False cloud=False wsl=False

### NLP-11-Classement-Texte-RegressionLogistique-FromScratch-Python.ipynb

**D4 · R2** — prérequis 3, outillage 2, autonomie 4

Prérequis : le carnet se place explicitement après 10 et suppose optimisations convexe, entropie croisée et régularisation L2 — hors série (P3). Outillage : scikit-learn n'intervient que comme « juge extérieur » (O2). Autonomie : l'étudiant doit construire un banc dont le verdict n'est pas connu d'avance — le §1 montre que le corpus du carnet 10 est « un plafond », le §5 constate que « l'attendu n'est pas reproduit », et les trois exercices, « Chacun se juge sur une mesure, pas sur une impression » (A4). Niveau D4 = max(3, 4). Recherche R2 : la question « que fait la régularisation, et que ne fait-elle pas ? » est posée puis mesurée sur un banc construit pour l'occasion ; le carnet rapporte un résultat qui contredit l'attente théorique. Ce n'est pas du front (R3) : la question est tranchée à l'intérieur du carnet.

Mesures : [manifest.json](manifest.json) porte les compteurs du carnet (exercices, cellules, prose, densité) · kernel `Python3` · exigences api=False gpu=False cloud=False wsl=False

### NLP-11-Classement-Texte-RegressionLogistique-FromScratch-CSharp.ipynb

**D4 · R2** — prérequis 3, outillage 3, autonomie 4

Prérequis : le carnet vient après le carnet 10 (génératif) et construit un classifieur discriminatif — softmax, entropie croisée et descente de gradient avec régularisation L2 mobilisent un formalisme hors série (P3). Outillage : `MathNet.Numerics` fournit les primitives ; le modèle et ses gradients sont en C# ; `scikit-learn` n'intervient que comme « juge extérieur », atteint par Python.NET — MathNet, Python.NET et CPython/scikit-learn sont à installer (O3). Autonomie : l'exercice 1 implémente la descente par mini-lots et la compare à budget de documents vus égal ; l'exercice 2 construit un banc déséquilibré et calcule le rappel par classe ; l'exercice 3 ajoute les bigrammes et rebalaie λ — construire puis mesurer des variantes dont l'effet n'est pas fixé d'avance (A4). Niveau D4 = max(3, 4). Recherche R2 : le §5 « Ce que la régularisation fait — et ce qu'elle ne fait pas » pose une question falsifiable et la mesure par balayage ; l'énoncé de l'exercice 3 demande de comparer la forme obtenue au tableau précédent « sans supposer d'avance l'effet de L2 ».

Mesures : [manifest.json](manifest.json) porte les compteurs du carnet (exercices, cellules, prose, densité) · kernel `.NET (C#)` · exigences api=False gpu=False cloud=False wsl=False

### NLP-12-Sens-Lexicaux-WordNet-Similarite-Python.ipynb

**D2 · R1** — prérequis 2, outillage 2, autonomie 2

Prérequis : « carnet 07 (co-occurrence, PPMI, cosinus) ; bases de Python » — la hiérarchie de WordNet et les mesures à contenu informationnel sont des notions de licence (P2). Outillage : la bibliothèque NLTK et ses ressources WordNet, « téléchargées par la première cellule si elles manquent », plus le module multilingue OMW — bibliothèque invoquée et ressources à télécharger (O2). Autonomie : les trois exercices (`sens_par_categorie`, `classement`, `mots_affectifs_non_nies`) adaptent des fonctions guidées par un indice ; le troisième demande en plus une phrase où la règle de négation se trompe (A2). Niveau D2 = max(2, 2). Recherche R1 : le §4 « Deux traditions face à face : dictionnaire et distribution » confronte similarité de dictionnaire et similarité distributionnelle sur un vocabulaire fixé, « sans désigner de vainqueur » ; la sous-section « Ce que les mesures ne savent pas mesurer » dit où une mesure rend un nombre sans contenu — des écarts mesurés, pas une question ouverte.

Mesures : [manifest.json](manifest.json) porte les compteurs du carnet (exercices, cellules, prose, densité) · kernel `Python 3` · exigences api=False gpu=False cloud=False wsl=False

## Ce qui reste à faire sur cette série

| Geste | Nature |
|---|---|
| Ajouter ici les carnets qui entreront au manifeste | d'autres jumeaux Rust de la série sont en cours d'ajout ; à chaque fusion qui ajoute une entrée `NLP`, compléter la table, les sections et la lecture |
| Étendre la qualification aux autres séries | en cours : la racine de la série `IIT` fait l'objet d'une seconde lecture pilote (#34288) ; le manifeste accepte une série par entrée |

## Voir aussi

- [echelle-difficulte.md](echelle-difficulte.md) — l'échelle et ses critères.
- [dimension-recherche.md](dimension-recherche.md) — l'axe recherche.
- [manifest.json](manifest.json) — la donnée, une justification par carnet.
- [README.md](README.md) — l'organisation du répertoire et l'organe.
