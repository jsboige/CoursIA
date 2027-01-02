# NLP — du mot aux modèles du langage

[↑ Parcours de notebooks](../README.md) · [GenAI/Texte](../GenAI/Texte/README.md)

Comment transformer un texte en objets que l'on peut analyser, comparer ou classer ? Cette série de traitement automatique des langues part des mots, des étiquettes grammaticales et des dépendances. Elle construit ensuite des modèles probabilistes de séquences, des représentations vectorielles et des classifieurs. Les petits corpus permettent de suivre les calculs et d'examiner les erreurs au niveau d'une phrase ou d'une prédiction.

Le parcours s'adresse aux étudiants et enseignants connaissant Python et les probabilités élémentaires. Le calcul matriciel et les gradients deviennent utiles pour les représentations et les modèles appris ; les carnets en explicitent les opérations. Les expériences fonctionnent sur CPU, sans clé d'API. Le [support de cours TAL](../../slides/09-traitement-automatique-langues/slides.md) situe ces fondations dans le passage aux modèles de langage modernes.

**Un parcours principal numéroté.** Les carnets 01 à 12 vivent à la racine et tracent l’arc pédagogique du mot aux modèles de langue. Le service `POST /nlp/viterbi` habite désormais le carnet 03 (section 10) : le dossier [gateway](gateway/README.md) ne garde que le lancement Kernel Gateway et les tests du contrat porté par le carnet, sans étape supplémentaire au parcours étudiant.

## Comment lire ce README — Découverte

Le principe [« Choisir sa vitesse de lecture »](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture) permet de choisir sa profondeur de lecture.

- **Vous découvrez** : suivez les numéros nus. Le premier carnet donne des observations linguistiques concrètes ; les suivants construisent les modèles qui permettent de les interpréter.
- **Vous creusez un palier** : reprenez ses exercices, ses contrôles de calcul et ses comparaisons avec une bibliothèque. Les approfondissements de ce parcours sont dans les carnets eux-mêmes.
- **Vous cherchez des prolongements** : « Pour aller plus loin » précise ce que permettent les expériences et donne les points de passage vers tokenisation, recherche documentaire et LLM.

À l'issue du parcours, vous pourrez analyser les sorties d'un pipeline linguistique, construire un modèle de séquence ou de classification, comparer des représentations de mots et concevoir une évaluation qui distingue calcul correct et généralisation.

## Parcours principal — Découverte et Licence

| # | Notebook | Ce qu'on y apprend | Public | Pour approfondir |
|---|---|---|---|---|
| 01 | [Du mot aux dépendances](NLP-01-TAL_Du_Mot_Aux_Dependances-Python.ipynb) | Observer tokens, lemmes, catégories grammaticales, dépendances et entités avec spaCy ; examiner leurs erreurs sur de courts textes français. | Découverte ; Python. | Comparer mots, lemmes et unités de tokenisation. |
| 02 | [N-grammes et modèles de langue](NLP-02-NGrammes_Modeles_De_Langue-Python.ipynb) | Estimer les probabilités de suites de mots, comprendre les probabilités nulles et comparer les lissages par la perplexité. | Licence ; probabilités conditionnelles. | Distinguer perplexité d'entraînement et de test. |
| 03 | [HMM et Viterbi](NLP-03-HMM-Viterbi-Python.ipynb) · [C#](NLP-03-HMM-Viterbi-CSharp.ipynb) | Modéliser des étiquettes cachées et leurs observations ; voir comment le contexte change une décision locale. | Licence ; probabilités de 02 et décodage de séquences. | Comparer des implémentations à paramètres identiques. |
| 04 | [Grammaires probabilistes et CYK : Python](NLP-04-PCFG_CYK_Parsing-Python.ipynb) · [C#](NLP-04-PCFG_CYK_Parsing-CSharp.ipynb) | Convertir une grammaire en forme normale de Chomsky, reconstruire un arbre syntaxique et quantifier une ambiguïté. | Licence ; grammaires et programmation dynamique. | Témoins NLTK (Python.NET en C#) et effet des règles non observées. |
| 05 | [CRF et étiquetage séquentiel](NLP-05-CRF_Etiquetage_Sequentiel-Python.ipynb) | Apprendre conjointement les étiquettes d'une séquence ; calculer la normalisation et décoder avec Viterbi. | Licence ; étiquettes de 01, probabilités et gradients. | Contrôle numérique du gradient, ablation et comparaison à CRFsuite. |
| 06 | [Recherche d'information : TF-IDF et BM25](NLP-06-Recherche-Information-TFIDF-BM25-Python.ipynb) · [C#](NLP-06-Recherche-Information-TFIDF-BM25-CSharp.ipynb) · [Rust](NLP-06-Recherche-Information-TFIDF-BM25-Rust.ipynb) | Classer des documents pour une requête en pondérant rareté des termes, répétition et longueur. | Licence ; fréquences et logarithmes. | Interpréter la mesure de rappel choisie. |
| 07 | [Cooccurrences, PPMI et SVD](NLP-07-Vecteurs-de-Mots-Coocc-PPMI-SVD-Python.ipynb) · [C#](NLP-07-Vecteurs-de-Mots-Coocc-PPMI-SVD-CSharp.ipynb) · [jumeau Rust](NLP-07-Vecteurs-de-Mots-Coocc-PPMI-SVD-Rust.ipynb) | Construire des vecteurs de mots à partir de leurs contextes, corriger l'effet des fréquences et réduire la dimension. | Licence ; matrices et produit scalaire. | Passage aux vecteurs appris en 08. |
| 08 | [Word2vec : CBOW et skip-gram](NLP-08-Word2Vec-CBOW-SkipGram-Python.ipynb) · [C#](NLP-08-Word2Vec-CBOW-SkipGram-CSharp.ipynb) · [jumeau Rust](NLP-08-Word2Vec-CBOW-SkipGram-Rust.ipynb) | Apprendre des vecteurs par prédiction du contexte ; entraîner CBOW et comprendre le coût de l'échantillonnage négatif. | Licence ; après 07, dérivation et gradient. | Entraînement de skip-gram proposé en exercice. |
| 09 | [FastText et sous-mots](NLP-09-FastText-Subword-Vectors-Python.ipynb) · [C#](NLP-09-FastText-Subword-Vectors-CSharp.ipynb) · [jumeau Rust](NLP-09-FastText-Subword-Vectors-Rust.ipynb) | Composer un vecteur à partir de fragments de caractères pour représenter un mot absent de l'entraînement. | Licence ; après 08. | Distinguer régularité morphologique et proximité de sens. |
| 10 | [Classification Naive Bayes](NLP-10-Classement-Texte-NaiveBayes-FromScratch-Python.ipynb) · [C#](NLP-10-Classement-Texte-NaiveBayes-FromScratch-CSharp.ipynb) | Classer un document à partir des probabilités de ses mots ; mesurer l'effet du lissage et vérifier les prédictions avec scikit-learn. | Licence ; estimation et lissage de 02. | Contrôler la séparation entraînement/test. |
| 11 | [Classification par régression logistique](NLP-11-Classement-Texte-RegressionLogistique-FromScratch-Python.ipynb) · [C#](NLP-11-Classement-Texte-RegressionLogistique-FromScratch-CSharp.ipynb) | Apprendre directement une frontière de décision avec softmax et entropie croisée ; tester la régularisation. | Licence ; après 10, matrices et gradient. | Comparer précision, prédictions et paramètres séparément. |
| 12 | [Sens lexicaux et similarité WordNet](NLP-12-Sens-Lexicaux-WordNet-Similarite-Python.ipynb) | Séparer un mot de ses sens, calculer six similarités sur la hiérarchie de WordNet et repérer les cas où elles ne mesurent rien ; confronter ce lexique au PPMI de 07 et à des étiquettes affectives. | Licence ; après 07. | Lire les sens retenus avant de croire un score. |

### Le fil du parcours — Licence

Le premier changement de perspective est celui du **contexte**. Une étiquette attribuée mot par mot peut être plausible localement et incohérente dans la phrase. Les CRF de 05 et les HMM de 03 ([Python](NLP-03-HMM-Viterbi-Python.ipynb) · [C#](NLP-03-HMM-Viterbi-CSharp.ipynb)) modélisent des relations entre étiquettes ; le jumeau C# utilise Python.NET pour les témoins hmmlearn et NLTK ; CYK, en 04, représente plutôt une structure d'arbre. Le HMM fournit aussi une relecture générative du problème traité par le CRF discriminatif : on peut revenir de 05 à 03 pour comparer les hypothèses.

Le second changement porte sur la **représentation**. Une fréquence brute favorise les mots omniprésents, souvent peu utiles à une recherche. TF-IDF et BM25 corrigent cette pondération en 06. Les cooccurrences de 07 font du contexte un vecteur ; [le notebook Python](NLP-07-Vecteurs-de-Mots-Coocc-PPMI-SVD-Python.ipynb) construit la matrice, le PPMI et la géométrie par NumPy, tandis que [son jumeau C#](NLP-07-Vecteurs-de-Mots-Coocc-PPMI-SVD-CSharp.ipynb) utilise MathNet.Numerics pour la SVD. 08 apprend ces vecteurs par optimisation ; 09 partage des fragments entre mots pour traiter des formes jamais vues. Une proximité calculée peut ainsi venir d'un contexte commun ou d'une ressemblance morphologique : le contrôle choisi doit permettre de les distinguer.

Enfin, 10 et 11 relient représentation et décision. Naive Bayes ([Python](NLP-10-Classement-Texte-NaiveBayes-FromScratch-Python.ipynb) · [C#](NLP-10-Classement-Texte-NaiveBayes-FromScratch-CSharp.ipynb)) estime un modèle des mots dans chaque classe ; la régression logistique apprend directement les probabilités des classes. Le jumeau C# appelle le témoin scikit-learn via Python.NET. Les implémentations explicites et leurs témoins de bibliothèque permettent d'examiner la vraisemblance, le lissage, l'optimisation et les erreurs sans les confondre.

Le carnet 12 ([Python](NLP-12-Sens-Lexicaux-WordNet-Similarite-Python.ipynb)) prend le contrepied des vecteurs appris : un inventaire de sens rédigé par des lexicographes, WordNet, interrogé par NLTK. Il montre que six mesures de similarité peuvent ordonner les mêmes paires différemment, qu'un score entre mots dépend du sens retenu, et que le lexique et le PPMI de 07 ne répondent pas à la même question. La dernière partie sépare la catégorie lexicale d'un mot affectif de l'émotion exprimée par une phrase.

## Approfondissements — Licence

Les exercices prolongent chaque palier : modifier le lissage ou le vocabulaire de 02, comparer les décodages de 03, explorer l'ambiguïté de 04, puis contrôler les gradients et les transitions de 05. Dans l'arc vectoriel, 08 définit la perte et le gradient de skip-gram ; son entraînement et sa vérification sont laissés à l'exercice. Le passage à 09 demande de comprendre cette représentation et la somme des vecteurs de sous-mots. Pour 08, les versions [Python](NLP-08-Word2Vec-CBOW-SkipGram-Python.ipynb) et [C#](NLP-08-Word2Vec-CBOW-SkipGram-CSharp.ipynb) proposent les mêmes calculs pédagogiques avec des générateurs aléatoires propres à chaque langage.

**Autour de 05.** Le carnet [CRF et génération jointe en diffusion discrète](NLP-05b-Joint-Discrete-Diffusion-Python.ipynb) approfondit le palier 05 sans en faire une étape du parcours : il est facultatif et s'ouvre quand la divergence de Kullback-Leibler est familière (niveau Master). Il fait distinguer marginales et loi jointe, mesure ce qu'on perd à ne révéler que certains jetons, et compare le stockage d'une table dense à celui de facteurs de rang faible. L'un de ses exercices demande d'étendre l'énumération des masques à trois positions binaires.

Pour l'évaluation, reprendre les mêmes données et les mêmes paramètres est essentiel. Le témoin `hmmlearn` de 03 utilise les paramètres du modèle étudié ; le témoin NLTK n'utilise pas le même lissage. Leur comparaison ne répond donc pas à la même question. En 11 ([Python](NLP-11-Classement-Texte-RegressionLogistique-FromScratch-Python.ipynb) · [C#](NLP-11-Classement-Texte-RegressionLogistique-FromScratch-CSharp.ipynb)), une même précision finale ne signifie pas que les modèles prédisent la même classe pour chaque document ; le témoin scikit-learn reçoit les mêmes données mais une régularisation et un budget différents, et le C# l’appelle via Python.NET.

## Installation — Découverte et pratique

Créer un environnement Python 3.10 ou ultérieur et le sélectionner comme noyau du notebook, puis installer les paquets depuis la racine du dépôt avec `python -m pip install -r MyIA.AI.Notebooks/NLP/requirements.txt`. Les besoins dépendent du palier :

| Usage | Dépendances |
|---|---|
| Calculs et figures | `numpy`, `pandas`, `matplotlib`, IPython/Jupyter |
| Pipeline français de 01 | `spacy` et modèle `fr_core_news_sm` |
| Probabilités et grammaires | `nltk` pour 02, 03 et 04 ; `hmmlearn` pour le témoin de 03 |
| Sens lexicaux de 12 | `nltk` et ses ressources `wordnet`, `omw-1.4`, `wordnet_ic`, téléchargées par la première cellule |
| Étiquetage de 05 | `scikit-learn`, `sklearn-crfsuite`, `seqeval` |
| Classification de 10–11 | `scikit-learn` |

Installer le modèle français dans l'environnement du noyau avec `python -m spacy download fr_core_news_sm`. Commencer par [01](NLP-01-TAL_Du_Mot_Aux_Dependances-Python.ipynb), lire les annotations d'une phrase, puis comparer aux annotations attendues. Les téléchargements de paquets et du modèle nécessitent un accès réseau ; les expériences linguistiques utilisent ensuite les corpus embarqués.

## Pour aller plus loin — Recherche

### Lire une expérience au bon niveau

Les petits corpus servent à isoler un mécanisme. En 02 ([Python](NLP-02-NGrammes_Modeles_De_Langue-Python.ipynb) · [C#](NLP-02-NGrammes_Modeles_De_Langue-CSharp.ipynb)), Laplace rend les probabilités positives sur le test, tandis que Kneser–Ney conserve des zéros pour des inconnus ; les deux versions invoquent les modèles NLTK. Ces mesures sur un seul petit corpus ne suffisent pas à choisir un modèle général.

En 05, le CRF pédagogique obtient un F1 par entité de 0,947 sur le petit test, contre 1,000 pour CRFsuite. L'accord avec `seqeval` porte sur le **calcul de la métrique appliqué aux mêmes prédictions**, pas sur l'identité des prédictions de ces modèles. C'est un exemple utile de deux validations différentes : contrôler l'évaluation et comparer les systèmes.

De même, le rappel `Recall@3` de 06 mesure les documents pertinents retrouvés parmi les premiers résultats, sans distinguer leur ordre interne. La précision@k à k fixé compte les pertinents du préfixe sans départager leur ordre ; MRR et nDCG binaires ne différencient pas deux documents ayant le même grade positif. Les voisins et analogies de 07–09 sont observés sur des corpus construits ; les bons résultats sur des dérivés morphologiques ne constituent pas une évaluation sémantique générale. Les classifieurs de 10–11 montrent comment bâtir un protocole hors échantillon, avec des conclusions limitées à leurs bancs.

### Passer aux systèmes de recherche et aux LLM

Le carnet 09 ([Python](NLP-09-FastText-Subword-Vectors-Python.ipynb) · [C#](NLP-09-FastText-Subword-Vectors-CSharp.ipynb)) illustre une somme pédagogique de sous-mots sans hachage. La comparaison des unités textuelles de 01 se prolonge dans [RAG-04 — Tokenisation](../GenAI/RAG-et-Memoire-Semantique/RAG-04-Tokenisation-From-Scratch-Python.ipynb). La recherche lexicale de 06 prépare [RAG-02 — Recherche avancée](../GenAI/RAG-et-Memoire-Semantique/RAG-02-Retrieval-Avance-Python.ipynb), tandis que les vecteurs de 07–09 donnent des repères pour [RAG-03 — Embeddings](../GenAI/RAG-et-Memoire-Semantique/RAG-03-Embeddings-From-Scratch-Python.ipynb).

La série [GenAI/Texte](../GenAI/Texte/README.md) étudie ensuite l'usage des LLM : prompts, génération, outils et évaluation. [Texte-22 — Évaluer le texte généré](../GenAI/Texte/Texte-22-Evaluating_Generated_Text-Python.ipynb) prolonge la question commune de ce parcours : quelle observation autorise réellement la conclusion annoncée ?

## Ressources — tous niveaux

- [Support de cours TAL](../../slides/09-traitement-automatique-langues/slides.md) : carte des concepts classiques et modernes, avec les parcours associés.
- [spaCy](https://spacy.io/usage/linguistic-features) : annotations linguistiques utilisées en 01.
- [NLTK](https://www.nltk.org/) : grammaires et modèles probabilistes ; témoins de 03–04.
- [scikit-learn](https://scikit-learn.org/stable/) : représentations et classifieurs de référence, à comparer sur un protocole commun.
- Les références fondatrices et les détails de calcul accompagnent chaque modèle dans son carnet.

[Retour aux notebooks](../README.md) · [Catalogue du dépôt](../../COURSE_CATALOG.generated.md)
