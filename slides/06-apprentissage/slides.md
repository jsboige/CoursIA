---
theme: ../theme-ia101
title: "Intelligence Artificielle - Apprentissage"
info: IA 101 - Apprentissage supervise, probabiliste, par renforcement
paginate: true
drawings:
  persist: false
transition: slide-left
mdc: true
layout: cover
---


# Apprentissage

Intelligence Artificielle -- VI

**Apprentissage supervisé, apprentissage et logique, apprentissage probabiliste, apprentissage par renforcement**

- Apprentissage supervisé
  - Paramétrique
  - Non paramétrique
- Apprentissage et logique
- Apprentissage probabiliste
- Apprentissage par renforcement


---


# Plan du cours

- Introduction
- Résolution de problèmes
- Bases de connaissances et logique
- Incertitude et modèles probabilistes
- Apprentissage
- Traitement du langage naturel
- Présentation projets


---


# Sommaire

- Agents apprenants
- Apprentissage inductif paramétrique
- Arbre de décision
- Réseaux de neurones
- Apprentissage inductif non paramétrique
- Q means
- Machine à vecteur de support (SVM)
- Apprentissage de connaissances
- Apprentissage probabiliste
- Apprentissage par renforcement


---


# Apprentissage

- Essentiel dans les environnements inconnus
- Quand un concepteur n’a pas l’omniscience du problème
- Utile comme une méthode de conception de systèmes
- Exposer l’agent à la réalité plutôt qu’essayer de la lui programmer
- Modifie le mécanisme de prise de décision de l’agent pour améliorer les performances.


---


# Agent Apprenant

- **Modules** : performance, apprentissage, critique, générateur de problemes
- Le module d'apprentissage ameliore le composant de performance a partir du feedback du critique
- Le générateur de problemes suggere de nouvelles expériences pour enrichir l'apprentissage


---
layout: dense
---


# Composant d'apprentissage

- La conception d'un composant d'apprentissage est affecté par:
  - Composants qui doivent être appris
  - Connaissance a priori qu'a l'agent
  - Représentation utilisée pour les données et le composant
  - Feedback dont on dispose pour apprendre
- Type d'apprentissage
  - Inductif: une règle générale à partir de cas particuliers
  - Déductif / Analytique:  on part d'une règle pour en dériver une autre
- Type de représentation
  - Factorisé = caractéristiques
  - Autre structures possibles (relationnelles / séquentielles / GNNs)
  - Cf. Geometric Deep-learning
- Type de feedback:
  - Apprentissage supervisé: les réponses correctes pour chaque exemple
  - Apprentissage non-supervisé: pas de réponses correctes, découverte des structures (e.g. clusters)
  - Apprentissage par renforcement: système de récompense


---


# Apprentissage inductif

- Forme la plus simple: apprendre une fonction à partir d’exemples
  - f est la fonction cible
  - Un exemple est une paire (x, f(x))
- Problème: trouver une hypothèse h:
  - Telle que  h ≈ f
  - À partir d’un ensemble d’apprentissage et d’un ensemble de test distinct (généralisation)
- Ensemble de sortie
  - Discret  Classification
  - Continue  Régression
- Simplification de l’apprentissage réel
  - Connaissances a priori ignorées
  - Suppose que les exemples sont fournis


---


# Principes de l’apprentissage inductif
Six observations suffisent-elles à déterminer la fonction entre deux points ?

<div v-click="1" class="induction-step">
<div><h2>Observer</h2><p>Chaque croix donne une paire entrée–sortie. Entre les croix, la valeur de la fonction reste inconnue.</p></div>
<LearningFigure file="img_001.png" alt="Six observations, sans courbe ajustée" />
</div>
<div v-click="2" class="induction-step">
<div><h2>Choisir une famille</h2><p>Une droite et un polynôme ne font pas les mêmes prédictions. Une hypothèse est <strong>cohérente</strong> si elle retrouve la valeur de chaque observation. Une famille trop rigide peut sous-ajuster les données : c’est une source de biais.</p></div>
<LearningFigure file="img_002.png" alt="Une droite et deux courbes ajustées aux mêmes observations" />
</div>
<div v-click="3" class="induction-step">
<div><h2>Départager les hypothèses</h2><p>La courbe orange passe par les observations, mais oscille entre elles. Un ajustement très flexible peut changer fortement si l’on change d’échantillon : sa variance est élevée.</p><p>À accord égal avec les données, le rasoir d’Occam invite à préférer l’hypothèse simple. On vérifie sa généralisation sur d’autres exemples.</p></div>
<LearningFigure file="img_003.png" alt="Une quatrième hypothèse oscille fortement entre les observations" />
</div>

<style>
.induction-step { display: grid; grid-template-columns: minmax(0, 1fr) minmax(0, 39%); align-items: center; gap: 24px; margin-bottom: 6px; font-size: 17px; line-height: 1.2; }
.induction-step h2, .induction-step p { margin: 3px 0; }
.induction-step img { width: auto; max-width: 100%; max-height: 106px; margin: auto; object-fit: contain; }
</style>
---
layout: dense
---


# Exemple: l'attente au restaurant

- Fonction d'une liste d'attributs vers une décision (e.g. vrai/faux)
- Exemple: décider d'attendre pour une table dans un restaurant, en fonction des attributs suivants:
  - Alternative: Existe-t-il un autre restaurant pas loin?
  - Bar: Est-ce que le bar est confortable pour attendre?
  - Ven/Sam: Est-ce qu'on est vendredi ou samedi?
  - Faim: A-t-on faim?
  - Clients: Combien de clients dans le restaurant ?
    - parmi \{Aucun, QuelquesUns, Complet\}
  - Prix: quelle est la gamme de prix ?
    - \{€, €€, €€€\}
  - Pluie: Pleut-il?
  - Réservation: A-t-on réservé?
  - Type: Quel est le type de restaurant ?
    - \{Français, Italien, Thaïlandais, Rapide\}
  - Estimation de l'attente
    - \{0-10min, 10-30 min, 30-60 min, +60 min\}


---


# Représentation par attributs

- Les exemples sont données par leurs valeurs d’attributs (Booléennes, discrètes, continues)
- Exemple pour le restaurant
- La classification est positive ou négative

<img src="./images/img_004.png" alt="Table des 12 exemples du restaurant : attributs d'entree et but Attendre" style="display:block; margin:10px auto; max-width:100%;" width="656">


---


# Arbres de décision

- Un type de représentation pour les hypothèses
- Logiquement équivalent à une proposition disjonctive:
- But  (Chemin1 ∨ Chemin2 ∨ Chemin3)
- Exemple du restaurant:

<img src="./images/img_005.png" alt="Arbre de decision du restaurant : Clients, AttenteEstimee, Faim, Reservation" style="display:block; margin:10px auto; max-width:100%;" width="422">

<!-- Frontiere de decision : arbre = decoupage orthogonal, foret = ensemble lisse -->

<p class="notebook-reference">Référence : <a href="https://github.com/jsboige/CoursIA/blob/main/MyIA.AI.Notebooks/ML/DataScienceWithAgents/02-ML-Cours/2.4-Arbres-Forets-Ensembles.ipynb">2.4-Arbres-Forets-Ensembles.ipynb</a>.</p>


---


# Expressivité des arbres de décisions

- Ils peuvent exprimer toute fonction des attributs en entrée.
- E.g. pour des fonctions booléennes:
- table de vérité  chemin vers une feuille
- Construction triviale, consistante avec les exemples:
- un chemin pour chaque exemple, mais il ne généralisera pas
- On préfère un arbre plus compact

<img src="./images/img_006.png" alt="Table de verite de A xor B et l'arbre de decision equivalent" style="display:block; margin:10px auto; max-width:100%;" width="628">


---


# Espace d’hypothèses

- Combien d’arbres de décisions avec n attributs Booléens?
  - = Nombre de fonctions Booléennes
  - = Nombre de tables de vérités distinctes à 2n lignes = 22n
  - E.g. avec 6 attributs booléens:
  - il y a 18,446,744,073,709,551,616 arbres
- Combien d’hypothèses purement conjonctives
  - e.g Faim   Pluie
  - Chaque attribut peut être positif, négatif, omis
  - 3n  Hypothèses conjonctives distinctes
- Espace d’hypothèses plus expressif
  - Accroit la chance qu’une fonction cible puisse être exprimée
  - Accroit le nombres d’hypothèses consistantes avec l’ensemble d’apprentissage
  - Avec potentiellement de plus mauvaises prédictions


---


# Apprentissage d’arbres de décision

- But: trouver un petit arbre consistant avec les exemples
- Idée: choisir (récursivement) l’attribut le plus important comme racine de l’arbre (du sous arbre)

<img src="./images/img_007.png" alt="Pseudocode APPRENTISSAGE-ARBRE-DECISION (AIMA)" style="display:block; margin:8px auto 0; max-width:100%;" width="640">

<div style="margin:6px auto 0; max-width:86%; background:#0f172a; color:#e2e8f0; border-left:4px solid #2563EB; border-radius:6px; padding:6px 12px; font-size:0.56em; line-height:1.3;">
<strong style="color:#60a5fa;">Notre implémentation</strong> · <code style="color:#93c5fd;">2.4-Arbres-Forets-Ensembles.ipynb</code> → <code style="color:#93c5fd;">DecisionTreeClassifier.fit</code>
<pre style="margin:3px 0 0; background:transparent; color:#e2e8f0; font-family:monospace; white-space:pre-wrap;">arbre = DecisionTreeClassifier(random_state=42)   # critere de purete : Gini par defaut
arbre.fit(X_train, y_train)                       # deduit recursivement les coupures
# accuracy mesuree dans le carnet : entrainement 1.000, test 0.918 (jeu du sein)</pre>
</div>


---


# Choix d’un attribut

- Idée: un bon attribut  divise les exemples en sous-ensembles discriminants (positifs ou négatifs)
- Clients ? Est un meilleur choix

<img src="./images/img_008.png" alt="Deux splits compares : Clients separe mieux les exemples que Type" style="display:block; margin:10px auto; max-width:100%;" width="900">


---


# Utilité de la théorie de l’information

- Pour implémenter la fonction Importance dans l’algorithme d’apprentissage d’arbres de décisions
- Entropie d’une variable aléatoire
- Mesure du contenu informationnel
- I(E) = I(P(v1), … , P(vn)) = Σi=1 -P(vi) log2 P(vi)
- Pour un ensemble d’apprentissage contenant
- p exemples positifs
- n exemples négatifs:
- Ex: 1 lancé de pièce  = (2/2) log2 2 = 1 bit
- Ex: 1 dé non pipé: (6/6) log2 6 = 2.58 bits
- Distribution uniforme  plus d’information

<img src="./images/img_009.png" alt="img_009.png" class="img-fit">


---


# Code de Huffman

- En 1952 au MIT, dans le cadre d’un travail scolaire:
- Encodage élégant de messages
- **avec Probabilités des symboles**
  - des puissances entières de ½
- Construction du code:

<div v-click="2">

- **Tri des symboles selon**
  - la fréquence
</div>

<div v-click="3">

- **Combinaison de symboles**
  - les moins fréquents
- Tracé d’un chemin
</div>

<div v-click="4">

- ** Arbre de décision**
  - optimal
- encodage robuste
- Msg.	Prob.
- A		.125
- B		.125
- C		.25
- D		.5
</div>
---


# Gain informationnel

- A divise E en sous-ensembles E1, … , Ev selon leur valeurs pour A, avec v valeurs pour A
- Gain d’information (IG) ou réduction en entropie du test sur l’attribut:
- On choisir l’attribut avec le plus gros IG (« importance »)
- Exemple clients / type:
- Ensemble d’apprentissage: p = n = 6, I(6/12, 6/12) = 1 bit d’information (= pièce)
- Clients a le IG le plus fort de tous les attributs donc il est choisi comme racine


---


# Exemple d’arbre appris

- Arbre de décision appris à partir des 12 exemples:
- Substantiellement plus simple que l’arbre « naturel »
- Une hypothèse plus complexe n’est pas requise par les données

<img src="./images/img_010.png" alt="Arbre appris sur les 12 exemples du restaurant" style="display:block; margin:10px auto; max-width:100%;" width="482">


---


# Efficacité des arbres de décision

- Méthode d’apprentissage la plus élémentaire
- Très efficace sur de nombreux problèmes
- Dans beaucoup de cas similaire à l’expertise humaine et fournissant de meilleures performances
- Diagnostic des cancers du sein:
- 65%  homme
- 72%  arbre
- BP: conception d’un arbre de décision pour la séparation gaz/pétrole en remplacement d’un ancien système expert.
- Cessna a conçu un pilote automatique avec 90000 exemples et 20 attributs par exemple


---


# Extensions de l’algorithme d’apprentissage

- Utilisation de ratios de gain
- Domaines de données réelles / continues
- Génération de règles
- Elagage
- Algorithmes C4.5 puis See5
- Combinaison de la plupart des optimisations
- See5 beaucoup plus rapide mais uniquement en GPL


---


# Ratios de gain

- Le critère de gain d’information favorise les attributs qui ont un grand nombre de valeurs
- Si D a une valeur distincte pour chaque exemple, I(D,E) = 0 et donc IG(D,E) est maximal
- Pour compenser, Quinlan remplace IG par le ratio:
- GainRatio(D,E) = IG(D,E) / SplitInfo(D,E)
- SplitInfo(D,E) est l’information due à la partition de E sur les bases de l’attribut catégoriel D
- SplitInfo(D,E)  =  I(|E1|/|E|, |E2|/|E|, .., |Em|/|E|)
- SplitInfo(Clients, E)= - (1/6 log 1/6 + 1/3 log 1/3 + ½  log ½) 				=0.36
- GainRation(Clients, E) = 1.47


---


# Valeurs réelles

- On sélection un ensemble de seuils définissant des intervalle
- Chaque intervalle devient une valeur discrète de l’attribut
- Diviser selon:
- Des heuristiques simples (médianes, quarts etc.)
- Les connaissances du domaine (nourisson 0-1, tout petit 3-5 écolier 5-8 etc.)
- Le résultat d’un nouveau problème d’apprentissage
- On teste et on regarde l’efficacité
- On utilise la dichotomie


---


# Conversion des arbres de décision en règles

- Dériver un ensemble de règle d’un arbre de décision:
- Ecrire une règle pour chaque chemin dans l’arbre de décision depuis la racine à une feuille
- Dans cette règle la partie de gauche est dérivée facilement des nœuds et labels des chemins
- Les règles résultantes peuvent être simplifiées:
- Si en supprimant des conditions, les sous-ensembles sont les mêmes
- Par des métaconditions (« en l’absence d’autre règle spécifique …»)


---


# Elagage des arbres de décision

- L’élagage d’un arbre de décision consiste à remplacer un sous arbre par une feuille.
- Le remplacement a lieu si la règle de décision établit que le taux d’erreur espéré dans le sous arbre est plus grand que celui dans la simple feuille
- Exemple pour un attribut couleur
- Entrainement: 1 rouge vrai et 2 bleu faux
- Test: 3 rouges faux et un bleu vrai
- Remplacement par Faux  2 erreurs au lieu de 4


---


# Résumé arbres de décision

- L’induction d’arbres de decision est l’une des méthodes d’apprentissage les plus utilisees
- Surpasse les humains dans de nombreux problemes, apprentissage par gain informationnel
- **Points forts** : rapide, simple, comprehensible, empiriquement valide, robuste au bruit

<div v-click="2">

- **Points faibles** :
  - Decoupe a un seul attribut : limite les types de problemes supportes
  - Les arbres de grande taille deviennent difficiles a interpreter
  - Necessite des vecteurs de taille fixe, non incremental (batch)

<!-- Frontiere de decision : arbre = decoupage orthogonal, foret = ensemble lisse -->
</div>
---
layout: section
---


# Questions?


---
layout: two-cols
---


# Mesure de performance
<div class="dense-list">


- Comment sait-on que h ≈ f ?
  - Utilisation des théorèmes de la théorie de l’apprentissage
  - Hypothèse de stationnarité de la distribution des exemples
  - On essaie h sur un nouvel ensemble de test d’exemples
  - On utilise la même distribution sur l’espace des exemple
- Courbe d’apprentissage
- **= % de réponses correctes**
  - sur un ensemble de test
  - comme fonction de la taille
  - de l’ensemble d’apprentissage
- Et parfois double-descente

<div v-click="2">

- **Attention au dévoilement**
  - de l’ensemble de test:
</div>

<div v-click="3">

- **Si on change d’hypothèse,**
  - il faut régénérer l’ensemble de test
</div>

<div v-click="4">

- **Sinon l’ensemble de test a « fuité »**
  - dans l’apprentissage.
</div>
</div>
<!-- fermeture dense-list AVANT ::right:: : un div ouvert qui traverse le separateur de colonnes atterrit dans deux conteneurs Slidev et casse le template Vue (Element is missing end tag, build head 22472d3c1828). -->


<p class="notebook-reference">Références : <a href="https://github.com/jsboige/CoursIA/blob/main/MyIA.AI.Notebooks/ML/DataScienceWithAgents/02-ML-Cours/2.13-Analyse-Erreurs.ipynb">2.13-Analyse-Erreurs.ipynb</a>, <a href="https://github.com/jsboige/CoursIA/blob/main/MyIA.AI.Notebooks/ML/DataScienceWithAgents/02-ML-Cours/2.9-Grokking-Generalisation.ipynb">2.9-Grokking-Generalisation.ipynb</a> (double-descente).</p>

::right::


<img src="./images/img_011.png" width="380">
<img src="./images/img_012.png" width="380">
---
layout: two-cols
---


# Généralisation et surapprentissage


<div class="dense-list xl-dense">

- Toute sorte de « bruits » peuvent apparaitre dans les exemples
  - 2 exemples ont les mêmes attributs mais pas la même classe
  - valeurs incorrectes du fait d’erreur d’acquisition ou de traitement
  - Mauvaise classification à cause d’erreur
  - Certains attributs ne sont pas pertinents dans la décision
- Le dernier problème peut conduire à un surapprentissage
  - Si l’espace des hypothèses a de nombreuses dimensions due à ses attributs, on peut trouver des régularités insignifiantes dans les données
  - On corrige en élaguant les nœuds insignifiants de l’arbre
  - Par exemple, si le IG est en dessous d’un seuil, pas de branche
- Etablissement de la Signifiance statistique vis-à-vis de l’hypothèse nulle
  - Par exemple seuil de 5% d’écart sur la déviation total
- Elagage χ2 du nom de la distribution de la déviation
  - = test du  « khi-deux » en statistiques
  - Hypothèse nulle = variable indépendantes
  - Théorème central limite: n → ∞ ⇒ distribution χ2
</div>


<p class="notebook-reference">Référence : <a href="https://github.com/jsboige/CoursIA/blob/main/MyIA.AI.Notebooks/ML/DataScienceWithAgents/02-ML-Cours/2.5-Biais-Variance-CV-ROC.ipynb">2.5-Biais-Variance-CV-ROC.ipynb</a>.</p>

::right::


<img src="./images/img_013.png" width="380">


---
layout: two-cols
---


# Choix de la meilleure hypothèse


<div class="dense-list">

- Ensembles d’apprentissage et de test
  - Taux d’erreur = proportion d’erreurs
- Sélection et optimisation
  - Hyperparamètres
  - Nécessité d’un troisième ensemble: ensemble de validation
  - = Validation croisée « hold out » (cross validation)
  - Mais sous-utilisation non optimale des données
  - → Validation croisée k-uple: batchs successifs (k tests tirés)
- Choix du modèle: complexité vs précision
  - Optimisation ← Taille (degré polynôme, nœuds arbre)
  - Emballage: Enumération des modèles selon taille et résultats
- Taux d’erreur → fonction de perte (Loss)
  - F(x) = y, h(x) = y’ ⇒ L(x,y,y’) = Utilité(y/x) – utilité (y’/x)
  - Ex: L(spam, non spam) >> L(non spam, spam)
  - Ex: Normes: L0/1 = seuil, L1 = abs, L2 = perte quadratique
  - Score F1 = 2* Precision * Recall / (Précision + Recall)

</div>

<p class="notebook-reference">Référence : <a href="https://github.com/jsboige/CoursIA/blob/main/MyIA.AI.Notebooks/ML/DataScienceWithAgents/02-ML-Cours/2.10-Optimisation-Hyperparametres.ipynb">2.10-Optimisation-Hyperparametres.ipynb</a>.</p>


::right::


<div class="img-grid">

<img src="./images/img_014.png">
<img src="./images/img_015.png">

</div>


---


# Du taux d'erreur à la perte

- Perte Générale:
- Importance de la loi de probabilité P(x,y)
- On veut minimiser PerteGen mais P pas disponible
- → Perte empirique   (estimation dans E)
- Causes: irréalisabilité, variabilité, bruit, complexité
- Pénalisation de la complexité = régularisation
- Ex: sommes des (coef)2
- Diminution des dimensions
- → sélection d’attributs  (ex: élagage khi-2)
- Utilisation de la même échelle (Entropie)
- Longueur de description minimale
- MDL = taille totale modèle + corrections données en bits

<img src="./images/img_016.png" alt="img_016.png" style="display:block; margin:10px auto; max-width:100%;">
<img src="./images/img_017.png" alt="img_017.png" style="display:block; margin:10px auto; max-width:100%;">

<p class="notebook-reference">Référence : <a href="https://github.com/jsboige/CoursIA/blob/main/MyIA.AI.Notebooks/ML/DataScienceWithAgents/02-ML-Cours/2.11-Regularisation-Sparse-LASSO.ipynb">2.11-Regularisation-Sparse-LASSO.ipynb</a> (pénalisation de la complexité).</p>


---


# Théorie de l'apprentissage

<img src="./images/img_018.png" alt="img_018.png" style="display:block; margin:10px auto; max-width:100%;">
<img src="./images/img_019.png" alt="img_019.png" style="display:block; margin:10px auto; max-width:100%;">

<p class="notebook-reference">Référence : <a href="https://github.com/jsboige/CoursIA/blob/main/MyIA.AI.Notebooks/ML/DataScienceWithAgents/02-ML-Cours/2.8-Theorie-PAC.ipynb">2.8-Theorie-PAC.ipynb</a>.</p>


---

# PAC learning en Lean : la théorie, prouvée formellement

- Les bornes de généralisation de ce cours ne sont pas des intuitions : elles se **démontrent**
- Le dépôt porte un **lac Lean 4 dédié** à la théorie de l'apprentissage, avec paires FR/EN
- La descente de gradient elle-même s'y formalise comme un **flot de gradient**

<div class="dense-list">

- Bornes PAC, apprentissage agnostique : `PacLearning.lean`
- Convergence du perceptron (théorème de Novikoff) : `Perceptron.lean`
- Flot de gradient et analyse convexe : `GradientFlow.lean`
</div>

<p class="notebook-reference">Références : <a href="https://github.com/jsboige/CoursIA/blob/main/MyIA.AI.Notebooks/ML/DataScienceWithAgents/02-ML-Cours/2.8b-Theorie-PAC-Lean.ipynb">2.8b-Theorie-PAC-Lean.ipynb</a>, <a href="https://github.com/jsboige/CoursIA/blob/main/MyIA.AI.Notebooks/ML/DataScienceWithAgents/02-ML-Cours/2.8c-Borne-Temoin-Concentration.ipynb">2.8c-Borne-Temoin-Concentration.ipynb</a>, <a href="https://github.com/jsboige/CoursIA/blob/main/MyIA.AI.Notebooks/ML/DataScienceWithAgents/02-ML-Cours/2.8d-Lean-Novikoff-Convergence.ipynb">2.8d-Lean-Novikoff-Convergence.ipynb</a>.</p>

---
layout: dense
---


# Méthodes d'ensemble

<div class="dense-list">

- Jusqu’à présent: 1 seule hypothèse
- Apprentissage d’ensemble = ensemble d’hypothèses
- Si indépendantes  probabilité faible de mauvaise prédiction
- En pratique pas indépendantes mais juste pas trop corrélées
- Ex: Random Decision Forests: sélection aléatoire sur ensemble d’apprentissage
- Méthode courante = Boosting
- Apprentissage pondéré = les exemples ont un poids
- Du coup, K-hypothèses
- en commençant à Wj=1
- en augmentant les poids des exemples mal classifés aux hypothèses suivantes
- hypothèses combinées et pondérées par leurs performances
- Ex: ADA Boost
- Converge vers un classificateur parfait si K grand
- Utilisation de souches de décisions (stubs)
- = arbres à 1 nœud racine
- Fonctionne bien (approxime le Bayesian learning)
- Apprentissage en ligne
- Données changent rapidement
-  Ajustement au fur et à mesure des prédictions
- Algorithme aléatoire de majorité pondérée
- Mesure du regret au meilleurs experts
- et ajustement des poids pour pénaliser les mauvais experts
</div>

<img src="./images/img_020.png" alt="img_020.png" style="display:block; margin:10px auto; max-width:100%;">

<!-- Bagging = echantillons paralleles, Boosting = echantillons séquentiels ponderes -->

<style scoped>
/* 22 puces + le pseudo-code ADABOOST en pleine largeur : le bloc d'algorithme
   commencait sous le bas du canvas et se coupait en plein `for k = 1 to K`.
   Mesure `scan_slidev_overflow --threshold 0.0005` : ink 0.0154. */
:deep(ul) { font-size: 0.7em !important; }
:deep(li) { margin: 0 !important; line-height: 1.12 !important; }
img { max-height: 170px !important; }
</style>


---
layout: section
---


# Questions?


---


# Classification lineaire

- Separer les classes par un hyperplan dans l'espace des caractéristiques
- Fonction de decision : f(x) = sign(w . x + b)
- Limite : ne fonctionne que si les données sont lineairement separables

<img src="./images/img_021.png" alt="Nuage a deux classes et frontiere de decision lineaire d'erreur minimale" style="display:block; margin:10px auto; max-width:100%;" width="372">


---


# Regression logistique

- Sortie = probabilité d'appartenance a une classe via la fonction sigmoide
- Frontiere de decision lisse, interpretable, rapide a entrainer
- Base des classificateurs lineaires modernes

<img src="./images/img_022.png" alt="Seuil abrupt, sigmoide, et surface logistique en deux dimensions" style="display:block; margin:10px auto; max-width:100%;" width="900">

<!-- Regression : lineaire = droite, polynomiale = courbe, risque de surapprentissage -->

<p class="notebook-reference">Référence : <a href="https://github.com/jsboige/CoursIA/blob/main/MyIA.AI.Notebooks/ML/DataScienceWithAgents/02-ML-Cours/2.3-Regression-lineaire-logistique.ipynb">2.3-Regression-lineaire-logistique.ipynb</a>.</p>


---
layout: two-cols
---


# Réseau de neurones artificiels


<div class="dense-list">

- Unité de McCulloch-Pitts
- Inspiration biologique
- Simplification élémentaire
- → Multi-Perceptrons
- Structure
- Unités / neurones
- Connexions / poids
- Fonction d’activation
- Couches
- Feed-Forward
- 1 ou plusieurs couches successives
- → unités cachées
- Graphe orienté acyclique
- Pas d’état interne
- Récurrent
- Connexions réentrantes
- → système dynamique, états stables
- → mémoire à court terme mais plus complexe à comprendre / maîtriser
</div>


::right::


<img src="./images/img_023.png" width="380">
<img src="./images/img_024.png" width="380">


---


# Réseaux de neurones à une couche

- Toutes les unités opèrent séparément
- Pas de poids partagés
- Apprentissage par descente de gradient
- Wj   Wj + Err g’(in)xj
- Apprend sur des datasets linéairement séparable
- vs Arbre de décision: bon sur majorité, mauvais sur restaurant

<div class="img-grid">
<img src="./images/img_025.png" alt="img_025.png">
<img src="./images/img_026.png" alt="img_026.png">
</div>

<style scoped>
/* Deux figures empilees en pleine largeur sous six puces : la seconde
   commencait sous le bas du canvas. Mesure : ink 0.0068 (sous le seuil par
   defaut de 0.01, parce que l'amorce visible est etroite — le seuil ne voit
   pas un element dont seule une bande centrale depasse). Elles passent en
   grille deux colonnes, hauteur auto (le theme impose sinon 300 px par
   grille, dont 180 px de vide sous une rangee de 118 px). */
:deep(.img-grid) { height: auto !important; }
</style>


---


# Réseaux feed-forward multi-couches
<div class="dense-list">

- Structure
- couches généralement entièrement connectées
- Nombre d’unités cachées choisi empiriquement
- Expressivité  Régression non linéaire
- **Fonctions continues**
  - avec 2 couches
- 2 seuils  1 crète

<div v-click="2">

- **Toute fonction avec**
  - 3 couche
- 2 crètes  1 bosse
- Niveaux d’abstractions:
- Ajouter des couches
-  ajouter des dimensions
</div>

<div v-click="3">

- **Similaire à une classification**
  - par hyperplan dans l’espace cible

<div class="img-grid cols3">
<img src="./images/img_027.png" alt="img_027.png">
<img src="./images/img_028.png" alt="img_028.png">
<img src="./images/img_029.png" alt="img_029.png">
</div>
<img src="./images/img_030.png" alt="img_030.png" class="img-fit">
</div>
</div>

<style scoped>
/* #24171 (point 3) : cette diapo sortait de 263 px sous le canvas 980x552
   (mesure scan_slidev_composition, 2026-11-11, deck 06). Deux causes : la
   grille garde le budget fixe de 300 px impose par le theme (180 px de vide
   sous une rangee de 96 px), et l'image isolee vient apres elle. Grille en
   hauteur auto, images bornees, liste resserree. La cible est un
   degagement d'une trentaine de pixels, pas l'egalite au canvas : les
   metriques de police dependent de la machine (#24171). */
:deep(.img-grid) { height: auto !important; }
:deep(.img-grid.cols3 img) { max-height: 84px; }
:deep(img.img-fit) { max-height: 72px; }
:deep(.dense-list ul) { font-size: 0.78em; }
</style>
---


# Apprentissage par retropropagation

- **Principe** : propager l'erreur de la sortie vers les couches cachees
- Calcul du gradient de l'erreur par la règle de la chaîne (chain rule)
- Mise a jour des poids : W_j ← W_j - alpha * dE/dW_j
- Permet d'entrainer des réseaux multi-couches (invention cle du deep learning)

<div style="display:flex; gap:14px; align-items:flex-start; margin-top:8px;">
<img src="./images/img_031.png" alt="Pseudocode BACK-PROP-LEARNING (AIMA)" style="width:32%; max-height:230px; object-fit:contain;">
<div style="flex:1; background:#0f172a; color:#e2e8f0; border-left:4px solid #2563EB; border-radius:6px; padding:6px 12px; font-size:0.56em; line-height:1.3;">
<strong style="color:#60a5fa;">Notre implémentation</strong> · <code style="color:#93c5fd;">3.1-Retropropagation.ipynb</code> → <code style="color:#93c5fd;">backward()</code>
<pre style="margin:3px 0 0; background:transparent; color:#e2e8f0; font-family:monospace; white-space:pre-wrap;">dZ2 = (fwd["P"] - Y) / n      # softmax + cross-entropy combines
dW2 = fwd["A1"].T @ dZ2
dA1 = dZ2 @ params["W2"].T
dZ1 = dA1 * (fwd["Z1"] &gt; 0)   # ReLU'(z) : 1 si z &gt; 0, sinon 0
dW1 = X.T @ dZ1</pre>
</div>
</div>

<p class="notebook-reference">Références : <a href="https://github.com/jsboige/CoursIA/blob/main/MyIA.AI.Notebooks/ML/DataScienceWithAgents/03-Deep-Learning/3.1-Retropropagation.ipynb">3.1-Retropropagation.ipynb</a> (gradients ecrits a la main, verifies par differences centrales), <a href="https://github.com/jsboige/CoursIA/blob/main/MyIA.AI.Notebooks/ML/DataScienceWithAgents/02-ML-Cours/2.2-Descente-de-gradient.ipynb">2.2-Descente-de-gradient.ipynb</a> (la mise a jour des poids).</p>


---


# Mise en œuvre de la rétropropagation

- A chaque époque on somme et on applique les mise à jour de gradients
- Courbe d’apprentissage
- Dataset du restaurant
- 100 exemples
- Convergence exacte
- Caractéristiques
- Bons pour les tâches de reconnaissance complexe
- Convergence peut être lente
- Soucis de Minima locaux / surapprentissage
- Eviter trop de paramètres / d’unités
- Validation croisée nécessaire
- Algorithme du dégât de cerveau (similaire à l’élagage d’arbre)
- Couches Dropout
- Inverse = pavage (similaire à l’apprentissage de listes de décision)
- Les hypothèses sont assez opaques

<img src="./images/img_032.png" alt="img_032.png" class="img-fit">

<style scoped>
/* Quinze puces puis une figure `img-fit` : la figure commencait sous le bas
   du canvas (ink 0.0062 a seuil bas). Le plafond de `img-fit` ne suffit pas,
   c'est le bloc de puces qui doit ceder de la place. */
:deep(ul) { font-size: 0.74em !important; }
:deep(li) { margin: 0 !important; line-height: 1.1 !important; }
img { max-height: 120px !important; }
</style>


---


# Apprentissage profond

- Classificateurs multicouches traditionnels:
- Les caractéristiques intermédiaires sont non supervisées
- Réseaux profonds
- Représentation hiérarchiques
- Plusieurs niveaux de transformations de caractéristiques
- Hiérarchisation naturelle
- **Pixel, bord, teston, motif,**
  - partie, objet

<div v-click="2">

- **Caractère, mot, groupe,**
  - clause, phrase, histoire
</div>

<div v-click="3">

- ** fonctionne bien car**
  - le monde est hiérarchique
- Librairies de Deep learning

<div class="img-grid">
<img src="./images/img_033.png" alt="img_033.png">
<img src="./images/img_034.png" alt="img_034.png">
<img src="./images/img_035.jpg" alt="img_035.jpg">
<img src="./images/img_036.png" alt="img_036.png">
</div>
<img src="./images/img_037.png" alt="img_037.png" class="img-fit">

<!-- Architecture NN : entrée → couches cachees (activation ReLU/sigmoid) → sortie -->
</div>

<style scoped>
/* La diapo empilait texte + grille de 4 images + une image `img-fit` jusqu'a
   1323 px de haut dans un canvas de 552 : les deux dernieres images tombaient
   sous le champ. `dense-list` n'est definie nulle part dans le theme (classe
   heritee du port Marp), donc le texte gardait sa taille par defaut. Ici :
   texte condense, grille sur UNE rangee de 4 colonnes, image isolee bornee. */
:deep(ul) { font-size: 0.74em; }
:deep(li) { margin: 0; line-height: 1.14; }
:deep(.img-grid) { height: 130px !important; grid-template-columns: repeat(4, 1fr) !important; }
img { max-height: 130px !important; object-fit: contain; }
img.img-fit { max-height: 60px !important; }
</style>
---


# Réseaux Convolués LeNet

- Fonction d’activation non linéaire:
- Rectified Linear Unit
- Meilleures caractéristiques que Sigmoïde
- Motivation biologique
- Cellules Simple: détection locale
- Complexes: « Pooling »
- Noyaux de convolution
- Appliquées sur  inputs
- Stridingsaut d’un masque à l’autre
- Padding Gestion des bords
- Couches de pooling
- Réduction de définition
- agrégation spatiale
- Architecture globale
- + normalisation
- + mise en série

<div class="img-grid">
<img src="./images/img_038.png" alt="img_038.png">
<img src="./images/img_039.png" alt="img_039.png">
<img src="./images/img_040.png" alt="img_040.png">
<img src="./images/img_041.png" alt="img_041.png">
</div>

<!-- CNN : convolution → feature maps → pooling → couches denses → classification -->

<style scoped>
/* 16 puces puis quatre images empilees en flux vertical (chacune a sa taille
   naturelle, le `max-width` inline ne borne que la largeur) : la diapo montait
   a 1239 px. Les images passent en grille sur une rangee, le texte se condense. */
:deep(ul) { font-size: 0.72em; }
:deep(li) { margin: 0; line-height: 1.12; }
:deep(.img-grid) { height: 100px !important; grid-template-columns: repeat(4, 1fr) !important; }
:deep(.slidev-layout) { padding-top: 24px; padding-bottom: 16px; }
</style>


---


# Auto-Encodeurs

<div class="img-grid">
<img src="./images/img_042.png" alt="img_042.png">
<img src="./images/img_043.png" alt="img_043.png">
</div>
<div class="img-grid">
<img src="./images/img_044.png" alt="img_044.png">
<img src="./images/img_045.png" alt="img_045.png">
<img src="./images/img_046.png" alt="img_046.png">
<img src="./images/img_047.png" alt="img_047.png">
</div>

<style scoped>
/* Deux grilles empilees (2 + 4 images) sans aucun texte : le theme impose
   300 px de haut a chaque `.img-grid:not(.absolute)` alors qu'une rangee
   d'images en occupe 118 — la 5e image demarrait sous le canvas (ink 0.0060).
   Hauteur auto : les deux grilles se tassent, les six images tiennent. */
:deep(.img-grid) { height: auto !important; }
</style>


---


# Réseaux résiduels (ResNets)

Pourquoi ajouter des couches peut-il rendre un réseau plus difficile à entraîner ?

<div v-click="1" class="resnet-frame"><div><h2>Apprendre une correction</h2><p>Une couche supplémentaire pourrait en principe recopier son entrée. Rien ne garantit que l’optimisation trouvera cette identité. Sur le schéma de droite, les classes de fonctions sont emboîtées : ajouter un bloc capable de recopier son entrée permet de conserver les solutions déjà représentables. Cela ne garantit pas que l’entraînement les trouvera.</p></div><LearningFigure file="img_048.png" alt="À gauche, classes de fonctions décalées ; à droite, classes emboîtées face à une cible étoilée" /></div>

<div v-click="2" class="resnet-frame"><div><h2>Suivre les deux chemins</h2><p>À l’addition, on obtient <strong>x + F(x)</strong>. Si la correction F est nulle, l’entrée est transmise intacte. Quand les dimensions changent, une convolution 1 × 1 adapte le raccourci.</p></div><LearningFigure file="img_049.png" alt="Blocs résiduels avec raccourci identité ou projection 1 × 1" /></div>

<style scoped>
.resnet-frame { display:grid; grid-template-columns:minmax(0, 1fr) minmax(0, 46%); align-items:center; gap:24px; margin-bottom:12px; font-size:17px; line-height:1.25; }
.resnet-frame h2, .resnet-frame p { margin:3px 0; }
.resnet-frame img { width:auto; max-width:100%; max-height:135px; margin:auto; object-fit:contain; }
</style>

---
layout: default
---

# Connexions courtes : additionner ou concaténer ?

<div class="architecture-pair">
  <figure><LearningFigure file="img_050.png" alt="Comparaison d’un réseau simple et de ResNet" /><figcaption><strong>ResNet.</strong> Un arc court contourne un bloc ; on additionne les deux chemins.</figcaption></figure>
  <figure><LearningFigure file="img_051.png" alt="Raccourcis imbriqués dans RoR" /><figcaption><strong>RoR.</strong> Des arcs plus longs contournent aussi des groupes de blocs.</figcaption></figure>
</div>

<div v-click="1" class="architecture-pair">
  <figure><LearningFigure file="img_052.png" alt="Connexions entre les couches successives de DenseNet" /><figcaption><strong>DenseNet.</strong> Une couche concatène les caractéristiques des couches précédentes.</figcaption></figure>
  <figure><LearningFigure file="img_053.png" alt="Encodeur et décodeur de U-Net reliés à plusieurs résolutions" /><figcaption><strong>U-Net.</strong> Encodeur-décodeur de type autoencodeur pour la segmentation d’images ; les raccourcis transmettent les détails au décodeur. Variantes : V-Net et U-Net++.</figcaption></figure>
</div>

<style scoped>
.architecture-pair { display:grid; grid-template-columns:repeat(2, minmax(0, 1fr)); gap:28px; margin:12px 0 18px; }
.architecture-pair figure { margin:0; }
.architecture-pair img { display:block; width:100%; height:135px; object-fit:contain; }
.architecture-pair figcaption { margin-top:4px; font-size:17px; line-height:1.25; }
</style>


---


# Réseaux antagonistes génératifs (GANs)

<div class="dense-list xl-dense">

- Principe
- Apprentissage non-supervisé
- Jeu à somme nulle
- Deux NN en compétition
- Générateur
- Produit des faux
- Déconvolution
- Discriminateur
- Détecte les faux des vrais
- Applications
- Génération d’images
- Texte à image
- Image à image
- Transfert de style
- Arithmétique d’images
- Découverte de médicaments
- Génération en 3D
- Nettoyage audio
</div>

<img src="./images/img_054.png" alt="img_054.png" class="img-fit">


---


# Réseaux récurrents - RNNs

<div class="dense-list">

- Réseaux récurrents
- Pensées persistantes  Connexions réentrantes
- Peuvent être vus « dépliés »
- Objectif= mémoire à court terme
- Dans les signaux séquentiels
- Ex: « Il y a des nuages dans le ???? »
- Réseaux LSTM
- MAJ d’un état de cellule
- Des portes (σ) contrôlent les MAJ
- Opérations simples
- Passe ou pas / Ajout du signal / Activation  tanh
- Ex. Sujet de la phrase
</div>

<div class="img-grid">
<img src="./images/img_055.png" alt="img_055.png">
<img src="./images/img_056.png" alt="img_056.png">
<img src="./images/img_057.png" alt="img_057.png">
<img src="./images/img_058.png" alt="img_058.png">
</div>

<style scoped>
/* 24 puces puis SEPT images empilees en flux vertical : la diapo montait a
   1794 px, soit trois canvas. `dense-list` ne condensait rien (classe heritee
   du port Marp, definie depuis dans styles/index.css) ; les images passent en
   grille de 4 colonnes sur deux rangees a budget fixe. */
:deep(ul) { font-size: 0.64em; }
:deep(li) { margin: 0; line-height: 1.08; }
:deep(.img-grid) { height: 80px !important; grid-template-columns: repeat(4, 1fr) !important; }
:deep(.slidev-layout) { padding-top: 22px; padding-bottom: 14px; }
</style>


---


# Réseaux récurrents - portes et variantes

<div class="dense-list">

- Porte 1: On oublie le précédent
- Porte 2: On MAJ le sujet courant
- Porte 3: On le passe en sortie pour le verbe
- Variante : Gated Recurrent Unit
- Simplification des portes
- RNNs profonds
- Interactions Observation / états latents
- + d’expressivité Ajout de couches
- Réseaux bidirectionnels
- J’ai ___ faim, je pourrais manger un bœuf.
- But= tirer profit du futur
</div>

<div class="img-grid">
<img src="./images/img_059.png" alt="img_059.png">
<img src="./images/img_060.png" alt="img_060.png">
<img src="./images/img_061.png" alt="img_061.png">
</div>

<style scoped>
/* Suite de la diapo precedente, scindee : 24 puces et SEPT images ne
   tenaient pas dans un canvas de 552 px (mesure 1794 px avant correction). */
:deep(ul) { font-size: 0.8em; }
:deep(li) { margin: 0; line-height: 1.18; }
:deep(.img-grid) { height: 150px !important; grid-template-columns: repeat(4, 1fr) !important; }
</style>


---
layout: default
---

# Mécanisme d’attention

De quelle information a-t-on besoin pour produire **ce mot-ci** ?

<div v-click="1" class="attn-pair"><section><h2>Décrire une image</h2><LearningFigure file="img_062.png" alt="Zone du frisbee mise en évidence dans la photo" /><p>Pour écrire « frisbee », la région du disque est plus utile que le reste du parc.</p></section><section><h2>Traduire une phrase</h2><LearningFigure file="img_063.jpg" alt="Poids des mots anglais pour chaque mot français" /><p>Pour chaque mot français, le décodeur peut pondérer différemment les mots anglais. L’alignement n’a pas à suivre l’ordre de la phrase.</p></section></div>

<div v-click="2" class="attn-pair"><section><h2>Encoder la source</h2><LearningFigure file="img_066.png" alt="Chaîne récurrente encodeur-décodeur pour la traduction" /><p>Dans le modèle récurrent de base, un état final doit résumer toute la source.</p></section><section><h2>Relire à chaque sortie</h2><LearningFigure file="img_067.png" alt="Le décodeur reçoit un contexte à chaque pas" /><p>Avec attention, le décodeur reçoit aussi un contexte propre au mot en cours. Il n’est plus limité au seul résumé final.</p></section></div>

<style scoped>
.attn-pair { display:grid; grid-template-columns:repeat(2, minmax(0, 1fr)); gap:24px; margin-bottom:10px; }
.attn-pair h2, .attn-pair p { margin:3px 0; font-size:16px; line-height:1.2; }
.attn-pair img { width:auto; max-width:100%; max-height:110px; margin:auto; }
</style>

---
layout: default
---

# Attention : des poids au Transformer

<div class="attn-pair attn-calculation">
  <section><h2>Calculer les poids</h2><LearningFigure file="img_065.png" alt="Produits scalaires requête-clés et poids après softmax" /><p>Le softmax transforme les scores en poids qui totalisent 1. Exemple : les scores <strong>0 et ln(3)</strong> donnent les poids <strong>¼ et ¾</strong>.</p></section>
  <section><h2>Construire le contexte</h2><LearningFigure file="img_068.png" alt="Somme pondérée des états de l’encodeur" /><p>Avec les valeurs <var>v</var><sub>1</sub> et <var>v</var><sub>2</sub>, le contexte de cet exemple est <strong>¼ <var>v</var><sub>1</sub> + ¾ <var>v</var><sub>2</sub></strong>. Changer la requête peut changer ces poids.</p></section>
</div>

<div v-click="1" class="attn-pair"><section><h2>Lire une tête d’attention</h2><LearningFigure file="img_064.jpg" alt="Liens d’attention entre positions d’une phrase" /><p>Un trait relie deux positions. Plusieurs têtes apprennent plusieurs pondérations, pas nécessairement la même relation.</p></section><section><h2>Lire le Transformer</h2><LearningFigure file="img_069.png" alt="Encodeur et décodeur du Transformer" /><p>Repérez l’information de position et les blocs multi-têtes. BERT reprend le côté encodeur ; GPT-2, le principe du décodeur causal. Tous deux se prêtent au transfert après préentraînement.</p></section></div>

<style scoped>
.attn-pair { display:grid; grid-template-columns:repeat(2, minmax(0, 1fr)); gap:24px; margin-bottom:8px; }
.attn-pair section { display:grid; grid-template-columns:minmax(0, 1fr) minmax(0, 43%); column-gap:10px; align-items:center; }
.attn-pair h2 { grid-column:1 / -1; font-size:17px; margin:3px 0; }
.attn-pair img { grid-column:2; grid-row:2; width:auto; max-width:100%; max-height:83px; margin:auto; object-fit:contain; }
.attn-pair p { grid-column:1; grid-row:2; margin:0; font-size:15px; line-height:1.2; }
</style>

<p class="attn-references">Pour approfondir : 3Blue1Brown (Attention, Transformers) et LLM Visualization.</p>

<style scoped>
.attn-references { margin-top:8px; font-size:13px; }
</style>


---


# Modèles multimodaux

- Combinaison de plusieurs modalités
- E.g. Texte + Image, 3D, Audio etc.
- Datasets fournissant les combinaisons
- Encodeurs
- Dans les modalités respectives
- Entrainement
- Rapprochement des embeddings
- Encodeurs réutilisables

<div class="img-grid">
<img src="./images/img_070.png" alt="img_070.png">
<img src="./images/img_071.png" alt="img_071.png">
</div>


---


# Modèles de diffusion

<div class="img-grid">
<img src="./images/img_072.png" alt="img_072.png">
<img src="./images/img_073.png" alt="img_073.png">
<img src="./images/img_074.png" alt="img_074.png">
</div>


---


# Graphs Neural Networks (GNNs)

<div class="dense-list xl-dense">

- Graphes G = (V,E)
- GNN opère sur la structure de G
- Ex: Classification des noeuds: Xv  Tv
- Caractéristiques x de v, Plongement h de v:
-  agrégation =Contraction itérative (Banach)
- GNN opérant sur h et x
- Perte optimisée (GD)
- Variantes
- Point fixe abandonné
-  Couches distinctes plus flexibles (MLPs)
- DeepWalk (plongement appris)
- Random Walk  skip-grams (~Word2Vec)
- Softmax hiérarchique (optimisation)
- GraphSage
-  DeepWalk pas adaptatif
- Solution: Agrégation de voisinage
- Ex: Moyenne, MaxPooling
- Librairies
- PyTorch Geometric
- Deep Graph Library
- tf_geometric
</div>

<div class="img-grid cols3">
<img src="./images/img_075.png" alt="img_075.png">
<img src="./images/img_076.png" alt="img_076.png">
<img src="./images/img_077.png" alt="img_077.png">
<img src="./images/img_078.png" alt="img_078.png">
<img src="./images/img_079.png" alt="img_079.png">
<img src="./images/img_080.png" alt="img_080.png">
<img src="./images/img_081.png" alt="img_081.png">
<img src="./images/img_082.png" alt="img_082.png">
<img src="./images/img_083.png" alt="img_083.png">
</div>

<style scoped>
/* La diapo empilait 21 puces et un `img-grid cols3` de 9 images sans aucun
   budget de hauteur : la 3e rangee tombait sous le canvas et 3 des 9 images
   etaient invisibles (mesure `scan_slidev_overflow` : ink 0.0761 dans les
   6 dernieres rangees de pixels).
   `grid-template-columns` / `grid-auto-rows` du theme sont inertes ici :
   `style.css` du deck redefinit `.img-grid` en `flex-wrap`, ou l'empilement
   est pilote par la largeur des images, pas par une grille. On force donc
   une vraie grille 3x3 bornee a 200 px, et les images remplissent leur
   cellule (`object-fit: contain`) au lieu de flotter a 31 % de largeur.
   Mesure apres : ink 0.0000, 9 images sur 9 visibles, aucun contenu retire. */
:deep(ul) { font-size: 0.56em !important; }
:deep(li) { margin: 0 !important; line-height: 1.06 !important; }
:deep(.img-grid) { display: grid !important; grid-template-columns: repeat(3, 1fr) !important; grid-auto-rows: 1fr !important; height: 200px !important; }
:deep(.img-grid img) { width: 100% !important; height: 100% !important; max-height: 100% !important; object-fit: contain !important; }
</style>


---


# Résumé réseaux de neurones

- Les Perceptrons (1 couche) sont insuffisamment expressifs
- Les réseaux multi-couches sont suffisamment expressifs
- Ils peuvent être entrainés par rétropropagation / Autodiff
- Récents progrès avec Deep learning, convolutions, RNNs, GANs, Tranformers, Diffusion, GNNs etc.
- Applications multiples
- Discours, conduite, écriture, fraude, Image, 3D, Musique etc.
- Ingénierie, modélisation cognitive et neurosciences ont largement divergé


---
layout: section
---


# Questions?


---


# Modèles non paramétriques

- Decision trees and neural nets are a kind of model-based learning
- We take the training instances and use them to build a model of the mapping from inputs to outputs
- This model (e.g., a decision tree) can be used to make predictions on new (test) instances
- Another option is to do instance-based learning
- Save all (or some subset) of the instances
- Given a test instance, use some of the stored instances in some way to make a prediction
- Instance-based methods:
- Nearest neighbor and its variants
- Support vector machines


---


# Plus proche voisin

- Plus proche voisin simple :
- Sauvegarder toutes les instances d’entraînement Xi = (Ci, Fi) in T
- Etant donnée une nouvelle instance de test Y, trouver l’instance Xj qui est la plus proche de Y
- Prédire la classe Cj
- Qu’est-ce que “proche” veut dire?
- En pratique: distance Euclidienne dans l’espace des caractéristiques
- = Distance de Minkowski Lp avec P = 2
- Alternatives:
- distance Manhattan,
- Hamming (Booléen)
-  # de caractéristiques différentes
- Ou tout autre métrique sophistiquée
- La Normalisation peut être importante (moyenne et écard type - l’échelle a un impact)
- You can make anything up, so long as it respects the Triangular Inequality
- Ex: Mahalanobis (covariance entre dimension)


---


# Nearest Neighbor Example:Run Outside (+) or Inside (-)

- Humidity
- Temperature
- 0
- 100
- 0
- 100
- +
- +
- +
- +
- -
- -
- -
- -
- -
- -
- -
- +
- +
- Noisy data
- Not linearly separable
- ?
- ?
- ?
- ?
- -
- -
- ?
- ?
- ?
- +


---
layout: dense
---


# K-Nearest Neighbor
<div class="dense-list">

- What if the data is noisy?
- Generalize to k-nearest neighbor
- Find the k closest training instances to Y
- Use majority voting to predict the class label of Y
- Better yet: use weighted (by distance) voting to predict the class label
- Choosing K:
- Avoid ties: choose k to be odd!
- K too low: overfitting the model
- K too high: underfitting the model
- Limites: malédiction de la dimensionalité
- En grande dimension, les voisins ne sont plus proche du tout.
- Speed considerations:
- Can we use binary trees to speed up search? Arbres k-d
- Mais limites
- Ok dimension 10 avec des 1000ers d’exemple, dimension 20 avec des millions
-  Hachage sensible à l’emplacement (Locally Sensitive Hash)  projections probabilisée
- Regression par les k-plus proches voisins
- 2 voisins = Manières de relier les points
- Mieux: moyenne ou regression sur k-voisins
- Mieux: un noyau pour pondérer les poids des voisins
-  idée reprise par les SVMs

<div class="img-grid">
<img src="./images/img_084.png" alt="img_084.png">
<img src="./images/img_085.png" alt="img_085.png">
</div>

<!-- Clustering : données brutes → k-means/DBSCAN → groupes identifies -->


</div>
---


# Classificateurs Linéaires

- Classer des données en 2 catégories : **positif (+1)** et **négatif (−1)**
- Décision par **hyperplan** : f(x, w, b) = sign(w · x + b)
  - **w** : vecteur normal à l'hyperplan
  - **b** : biais (décalage du seuil de décision)
- De nombreux hyperplans peuvent séparer des données linéairement séparables

<!-- Classificateur linéaire : frontière w·x + b = 0 sépare les deux classes -->


---


# La Marge du Classifieur

- La **marge** = distance entre l'hyperplan et les exemples les plus proches de chaque classe
- Intuition : une grande marge = classifieur plus robuste aux nouvelles données
- Définition formelle :

| Zone | Équation |
|------|----------|
| Plan positif | w · x + b = +1 |
| Frontière | w · x + b = 0 |
| Plan négatif | w · x + b = −1 |
| Marge totale | **M = 2 / ‖w‖** |

<!-- Marge = zone tampon entre les deux classes ; maximiser la marge améliore la généralisation -->


---


# Marge Maximale — Intuition

- L'hyperplan à **marge maximale** est le "meilleur" classifieur linéaire parmi tous les séparateurs
- Intuition géométrique :
  - Une petite perturbation de l'hyperplan ne cause pas d'erreur de classification
  - Le classifieur est **immune au retrait** de tout exemple non-vecteur-de-support
- Fondement théorique : lié à la **dimension VC** (Vapnik-Chervonenkis) et à la généralisation

<!-- SVM : maximiser la marge revient à minimiser ||w|| sous contraintes de classification -->


---


# Vecteurs de Support

- Les **vecteurs de support** sont les exemples d'entraînement exactement sur les plans ±1
- Ce sont eux qui définissent et "supportent" la frontière optimale
- Propriétés remarquables :
  - Le modèle SVM **ne dépend que** de ces quelques exemples (représentation sparse)
  - Retirer un exemple non-vecteur-de-support **ne change pas** le modèle
  - Permet une validation croisée leave-one-out (LOOCV) efficace

<!-- Vecteurs de support : seuls exemples critiques qui définissent la frontière optimale -->


---


# Calcul de la Marge

Soit x⁻ sur le plan négatif, x⁺ le point le plus proche sur le plan positif :

- **x⁺ = x⁻ + λw** (car w est perpendiculaire aux deux plans)
- De w · x⁺ + b = +1 et w · x⁻ + b = −1, on déduit :
- Substitution : −1 + λ‖w‖² = 1 → **λ = 2/‖w‖²**

$$M = |x^+ - x^-| = \lambda\|w\| = \frac{2}{\|w\|}$$

**Maximiser M revient à minimiser ½ ‖w‖²**

<!-- Dérivation : marge = 2/||w||, optimisé via programmation quadratique convexe -->


---


# Optimisation du SVM Linéaire

**Problème primal** : minimiser ½ ‖w‖² sous les contraintes :

$$y_i(w \cdot x_i + b) \geq 1 \quad \forall i$$

- Problème de **programmation quadratique convexe** (QP)
- **Optimum global garanti** (pas de minimum local)
- Via la **formulation duale de Lagrange** :
  - On travaille avec les produits scalaires xᵢ · xⱼ
  - Seuls les vecteurs de support ont un multiplicateur λᵢ > 0
  - Ouvre la voie au **kernel trick**

<!-- Formulation duale : base mathématique pour les SVMs à noyaux non-linéaires -->


---


# Apprentissage des SVM

- **Astuce 1** : Identifier les points les plus proches du plan de separation optimal (les "vecteurs supports") et travailler directement a partir de ces instances.

<div v-click="2">

- **Astuce 2** : Formuler comme un problème d'optimisation quadratique et utiliser les techniques de programmation quadratique.
</div>

<div v-click="3">

- **Astuce 3** (le "kernel trick") :
  - Au lieu d'utiliser directement les caractéristiques, representer les données dans un espace de grande dimension construit a partir de fonctions de base (combinaisons polynomiales et gaussiennes des caractéristiques d'origine).
  - Trouver un hyperplan separateur / SVM dans cet espace de grande dimension.
  - Résultat : un classifieur non lineaire !

<!-- SVM : hyperplan optimal, vecteurs supports sur la marge maximale -->

<img src="./images/img_086.png" alt="Astuce du noyau : donnees non separables projetees en surface de decision" style="display:block; margin:10px auto; max-width:100%;" width="526">
</div>
---


# Noyaux SVM — Fonctions de Base

Pour les données **non linéairement séparables**, le **kernel trick** projette implicitement dans un espace de grande dimension :

| Noyau | Formule K(x, z) | Usage |
|-------|-----------------|-------|
| **Polynomial** | (x · z + c)^d | Frontières polynomiales |
| **RBF (Gaussien)** | exp(−‖x−z‖²/2σ²) | Classification généraliste |
| **Sigmoïde** | tanh(α x·z + c) | Analogue réseau de neurones |

Le calcul dans l'espace projeté se fait **sans projeter explicitement** (astuce du noyau).

<!-- Kernel trick : SVM non-linéaire par transformation implicite dans un espace haute dimension -->


---


# Performance Empirique des SVMs

- **Excellents résultats** jusqu'aux années 2010 (texte, bioinformatique, vision, finance)

<div v-click="2">

- **Avantages** :
  - Optimum global garanti (problème convexe, pas de minimum local)
  - Bonne généralisation en haute dimension
  - Fondements théoriques solides (dimension VC, marges)
</div>

<div v-click="3">

- **Limites et contexte actuel** :
  - Coût O(n²) à O(n³) — difficile sur grands datasets
  - Supplanté par le Deep Learning depuis 2012 (AlexNet, ImageNet)
  - Toujours pertinent : petits datasets, haute dimension, garanties formelles

<!-- SVMs : référence du ML classique, encore utilisés pour petits datasets et haute dimension -->
</div>
---
layout: section
---


# Questions?


---
layout: dense
---


# Apprentissage et logique
<div class="dense-list">

- Jusque là: fonction (input)  outputs
- Exploration dans l’espace d’hypothèses
- Ici: utilisation de la connaissance a priori
- = FOL théories et ontologies
- Hypothèses, exemples, classes = KB
- Ex restaurant: définition extensive: ∀ r WillWait(r) ⇔ Patrons (r, Some) ∨ Patrons (r, Full ) ∧ Hungry(r) ∧ Type(r,French)∨ Patrons (r, Full ) ∧ Hungry(r) ∧ Type(r,Thai )…
- Pb: faux positifs / negatives  inconsistences
- possibilité = Apprentissage par élimination d’hypothèses
- Mais complexe  méthodes plus économiques
- Exploration de la meilleure hypothèses courante
- Idée = maintenir une hypothèse unique ajustée
- Ajouts = généralisation
- relaxer des conditions ou ajout de disjoints
- Suppression = spécialisation
- Ajout de conditions ou suppression de disjoints
- Pb: vérification répétée des exemples, et espace à explorer (backtracking)

<img src="./images/img_087.png" alt="img_087.png" class="img-fit">


</div>
---
layout: dense
---


# Exploration à moindre engagement
<div class="dense-list">

- Principe d’élimination  incrémental
- On part des hypothèses h1 ∨ h2 ∨. . . ∨ hn
- On élimine les mauvais candidats pour maintenir l’espace de version
- Pb = taille de l’espace de version
- partiellement ordonné alors on ne garde que les bornes S et G
- Apprentissage des bornes
- =Version Space learning
- On démarre avec S = \{False\} et G = \{True\}
- On ajoute les exemples en gérant faux positifs et négatifs pour G et S
- 0, 1 ou plusieurs hypothèses résultantes
- Problèmes:
- bruit  collapse (0),
- illimités = disjonctions simples, cardinalité forte
- Pb des disjonctions
-  on met des limites
- + hiérarchie de généralisation
- **WaitEstimate(x, 30-60) ∨ WaitEstimate(x,>60)**
  -  LongWait (x)

<div class="img-grid">
<img src="./images/img_088.png" alt="img_088.png">
<img src="./images/img_089.png" alt="img_089.png">
</div>


</div>
---


# Apprentissage et connaissance

<div class="dense-list">

- Relation en hypothèses et exemples:
- Hypothèses ∧ Descriptions |= Classifications
- Rasoir d’Occam  écarter l’énumération
- Comment tirer parti de l’expérience?
- Parfois 1 exemple suffit (ex: brochette)
- Apprentissage par l’explication (EBL)
- Hypothèse ∧ Descriptions |= Classifications
- Contexte |= Hypothèse
- Connaissance sémantique (ex: La langue du pays est attendue, la densité est constante, pas le poids etc.).
- Apprentissage par la pertinence (RBL)
- Hypothèse ∧ Descriptions |= Classifications
- Contexte ∧ Descriptions ∧ Classifications |= Hypothèse
- Apprentissage d’un diagnostique
-  apprentissage inductif à base de connaissances (KBIL)
- Contexte ∧ Hypothèse ∧ Descriptions |= Classifications
- Programmation logique inductive (taille de l’espace d’hypothèses réduite) + hypothèses en FOL
</div>


---
layout: dense
---


# Apprentissage par explication (EBL)
<div class="dense-list">

- Principes
- Hypothèse ∧ Descriptions |= Classifications, Contexte |= Hypothèse
- Extractions de règles par l’observation va plus loin que la Mémoïsation
- Exemples:
- Inconnue(u)=> Dérivée(u²,u) = 2u; Simplification: 1 × (0 + X)
- Extraction de règles générales à partir d’exemples
- Méthode: inférence des exemples depuis KB existante
- Ex: backward chaining depuis un exemple
- Construction d’un arbre parallèle généralisé = à but variabilisé
- Conception d’un règle causale du but à partir de l’arbre
- Suppression de conditions tautologiques / pas nécessaires
- Amélioration de l’efficacité
- Elagage des branches donne des règles plus générales
- Ex: InconnueArithmétique  PrimitiveSimplifier…
- Critère de choix des règles (sinon trop coûteuses)
- augmentation de b compensée par gains
- Critère = opérationnalité de chaque sous-but
- Primitive opérationnel, pas Simplifier(x+z,w)
- Compromis avec généralité ou maths (difficile) ou empirique (+ simple)
- EBL concerné par efficacité d’une KB = mémoisation
- Hypothèse de stationnarité de la distribution = hypothèse PAC

<div class="img-grid cols3">
<img src="./images/img_090.png" alt="img_090.png">
<img src="./images/img_091.png" alt="img_091.png">
<img src="./images/img_092.png" alt="img_092.png">
</div>


</div>
---


# Apprentissage fondé sur la pertinence (RBL)

<img src="./images/img_093.png" alt="img_093.png" style="display:block; margin:10px auto; max-width:100%;">
<img src="./images/img_094.png" alt="img_094.png" style="display:block; margin:10px auto; max-width:100%;">
<img src="./images/img_095.png" alt="img_095.png" style="display:block; margin:10px auto; max-width:100%;">
<img src="./images/img_096.png" alt="img_096.png" style="display:block; margin:10px auto; max-width:100%;">


---
layout: dense
---


# Programmation logique inductive (ILP)

- Principe
- Contexte ∧ Hypothèse ∧ Descriptions |= Classifications
- Combinaison de l’induction et de la force de FOL
- + Rigueur de l’apprentissage logique inductif
- + relations FOL > apprentissage par attributs
- + FOL facile à comprendre, critiquer > Réseaux de neurones
- Exemple parenté: Père(Phillipe, Charle)… GrandParent?
- Apprentissage à partir d’attributs  impossible de généraliser sans réification
- Contexte utile: Parent(x,y) [Père(x,y) ∨ Mère(x,y)]
- Sinon possibilité de créer ces nouveaux prédicats = induction constructive
- Méthodes d’apprentissage inductif descendantes
- **Règle générale puis spécialisation ≈ DTL,**
  - hypothèse = clauses plutôt qu’arbre
- Algorithme FOIL (1990): clauses de but/horn

<div v-click="2">

- **Ex: Père(x,y)GrandPère(x,y) a des contre-exemples,**
  - Père(x,z) ∧ Père(z,y) GrandPère(x,y) fonctionne
- Couverture de tous les exemples positifs:+ Père(x,z) ∧ Mère(z,y) GrandPère(x,y)
- Choix des nouveaux littéraux:
- Utilisant des prédicats (au moins une variable commune)
- Egalités/inégalités (variables + constantes)
- Comparaisons arithmétiques (cf hiérarchie de généralisation)
</div>

<div v-click="3">

- **b très grand mais restrictions de types + utilisation du gain**
  - informationnel  + heuristique d’Occam (ex: longueur de la clause)

<img src="./images/img_097.png" alt="img_097.png" style="display:block; margin:10px auto; max-width:100%;">
</div>

<style scoped>
/* La derniere puce s'ecrivait PAR-DESSUS le pied de page « Intelligence(s) »,
   et la figure du dernier groupe `v-click` sortait du canvas. L'export rend
   tous les clics (`?clicks=99`), donc c'est bien l'etat complet qui doit
   tenir. Mesure : ink 0.0502 sur la bande de fond. */
:deep(ul) { font-size: 0.8em !important; }
:deep(li) { margin: 0 !important; line-height: 1.1 !important; }
img { max-height: 120px !important; }
</style>
---


# Apprentissage inductif par résolution inverse

<img src="./images/img_098.png" alt="img_098.png" style="display:block; margin:10px auto; max-width:100%;">
<img src="./images/img_099.png" alt="img_099.png" style="display:block; margin:10px auto; max-width:100%;">


---


# Résumé apprentissage et connaissances

<div class="dense-list">

- Utilisation des connaissances
- Modèles plus expressifs qu’attributs simple
- Apprentissage cumulatif: utilisation de la KB
- Eliminations d’hypothèses et explications
- Bornes = espace de version
- Contraintes de dérivations Hypothèses / exemples
-  identifie les différentes formes de techniques
- Apprentissage par l’explication (EBL)
- Généralisation des explications analogue à une forme de mémoisation
- Apprentissage par la pertinence (RBL)
- Apprentissage des déterminations, généralisations déductives
- Apprentissage inductif basé sur des connaissances (KBIL)
- Utilisation des règles d’inférence
- Programmation inductive logique
- KBIL en FOL > représentation par attribut
- Approche top-down /  forward ou bottom-up / backward
- Génération naturelle de prédicats concis / universels
</div>


---
layout: section
---


# Questions?


---


# Apprentissage probabiliste

- Naïve Bayes
- Use Bayesian modeling
- Make the simplest possible independence assumption:
- Each attribute is independent of the values of the other attributes, given the class variable
- In our restaurant domain:  Cuisine is independent of Patrons, given a decision to stay (or not)


---


# Naive Bayes: Analysis

- Naive Bayes is amazingly easy to implement (once you understand the bit of math behind it)
- Remarkably, naive Bayes can outperform many much more complex algorithms—
- It’s a baseline that should pretty much always be used for comparison
- Naive Bayes can’t capture interdependencies between variables (obviously)—for that, we need Bayes nets!


---


# Bayesian Formulation

- Assuming conditional independence
- **p(C | F1, ..., Fn) = p(C) p(F1, ..., Fn | C) / P(F1, ..., Fn)**
  - = α p(C) p(F1, ..., Fn | C)

<div v-click="2">

- **Assume that each feature Fi is conditionally independent of the other features given the class C.  Then:**
  - p(C | F1, ..., Fn)  = α p(C) Πi p(Fi | C)
</div>

<div v-click="3">

- **We can estimate each of these conditional probabilities from the observed counts in the training data:**
  - p(Fi | C)  = N(Fi ∧ C) / N(C)
- Dealing with zeros
- One subtlety of using the algorithm in practice:  When your estimated probabilities are zero, ugly things happen
- The fix: Add one to every count (aka “Laplacian smoothing”)
- Example
</div>

<div v-click="4">

- **p(Wait | Cuisine, Patrons, Rainy?)  =**
  - α p(Wait) p(Cuisine | Wait) p(Patrons | Wait)
  - p(Rainy? | Wait)
</div>
---


# About Multiplying Probabilities

- If we have lots of features, each with small posterior probabilities, what happens when we multiply them together?
- e.g., .0001*.0003*.05*.0000001*.002*.5*.9*.1
- UNDERFLOW!!!!!
- Solution: Log-Likelihood!
- log(X) is a monotonically increasing function
- Maximizing log(p(C | F1, ..., Fn)) is the same as maximizing p(C | F1, ..., Fn)
- Logarithms also sometimes simplify the math


---


# Bayesian learning: Bayes’ rule

- Given some model space (set of hypotheses hi) and evidence (data D):
- P(hi|D) =  P(D|hi) P(hi)
- We assume that observations are independent of each other, given a model (hypothesis), so:
- P(hi|D) =  j P(dj|hi) P(hi)
- **To predict the value of some unknown quantity, X**
  - (e.g., the class label for a future observation):
- P(X|D) = i P(X|D, hi) P(hi|D) = i P(X|hi) P(hi|D)
- These are equal by our
- independence assumption


---


# Bayesian learning

- Sometimes, computing the sum over all hypotheses (or in continuous case, an integral) is inefficient or intractible.
- To simplify, we can pick one (or more) hypotheses as the ‘true’ one, and make predictions using P(X|hi)
- BMA (Bayesian Model Averaging): Don’t just choose one hypothesis; instead, make predictions based on the weighted average of all hypotheses (or some set of best hypotheses)
- MAP (Maximum A Posteriori) hypothesis:  Choose the hypothesis with the highest a posteriori probability, given the data
- MLE (Maximum Likelihood Estimate): Assume that all hypotheses are equally likely a priori; then the best hypothesis is just the one that maximizes the likelihood (i.e., the probability of the data given the hypothesis)
- MDL (Minimum Description Length) principle:  Use some encoding to model the complexity of the hypothesis, and the fit of the data to the hypothesis, then minimize the overall description of hi + D


---


# Learning Bayesian networks

- Given training set
- Find B that best matches D
- model selection
- parameter estimation
- Data D
- Inducer


---


# Parameter estimation

- Assume known structure
- Goal: estimate BN parameters q
- entries in local probability models, P(X | Parents(X))
- A parameterization q  is good if it is likely to generate the observed data:
- **Maximum Likelihood Estimation (MLE) Principle:**
  - Choose q*  so as to maximize L
- i.i.d. samples


---


# Parameter estimation II

- The likelihood decomposes according to the structure of the network
- → we get a separate estimation task for each parameter
- The MLE (maximum likelihood estimate) solution:
- for each value x of a node X
- and each instantiation u of Parents(X)
- Just need to collect the counts for every combination of parents and children observed in the data
- MLE is equivalent to an assumption of a uniform prior over parameter values


---


# Sufficient statistics: Example

- θ*A | E, B = N(A, E, B) / N(E, B)
- D =
- E B A
- E B A
- E B A
- E B A
- E B A
- E B A
- E B A
- E B A
- E B A
- E B A
- E B A
- E B A
- E B A


---


# Model selection

- Goal: Select the best network structure, given the data
- Input:
- Training data
- Scoring function
- Output:
- A network that maximizes the score


---


# Structure selection: Scoring

- Bayesian: prior over parameters and structure
- get balance between model complexity and fit to data as a byproduct
- Score (G:D) = log P(G|D)  log [P(D|G) P(G)]
- Marginal likelihood just comes from our parameter estimates
- Prior on structure can be any measure we want; typically a function of the network complexity
- Marginal likelihood
- Prior


---


# Heuristic search

<div class="dense-list">

- B
- E
- A
- C

- Add EC
- Δscore(C)
- B
- E
- A
- C
- Reverse EA
- Δscore(A,E)
- Delete EA
- Δscore(A)
- B
- E
- A
- C
- B
- E
- A
- C


</div>

---


# Exploiting decomposability

<div class="dense-list">

- Delete EA
- Δscore(A)
- B E A C
- To recompute scores,
- only need to re-score families
- that changed in the last move

- B E A C

- Add EC
- Δscore(C)
- B E A C
- Reverse EA
- Δscore(A)
- Delete EA
- Δscore(A)
- B E A C


</div>

---


# Handling missing data

- **Suppose that in some cases, we observe**
  - earthquake, alarm, light-level, and
  - moon-phase, but not burglary
- Should we throw that data away??

<div v-click="2">

- **Idea: Guess the missing values**
  - based on the other data
- Earthquake
- Burglary
- Alarm
- Moon-phase
- Light-level
</div>
---


# EM (expectation maximization)

- Guess values for observations with missing values (e.g., based on other observations)
- Compute the probability distribution over the attribute, given our guess
- Update the probabilities based on the guessed values
- Repeat until convergence


---


# Convergence Example: Estimating an Average

- Data: [4, 10, ?, ?] Fill in with initial values
- New Data: [4, 10, 0, 0]
- **Step 1: New Mean: 3.5**
  - New Data:[4, 10, 3.5, 3.5]

<div v-click="2">

- **Step 2: New Mean: 5.25**
  - New Data: [4, 10, 5.25, 5.25]
</div>

<div v-click="3">

- **Step 3: New Mean: 6.125**
  - New Data: [4, 10, 6.125, 6.125]
</div>

<div v-click="4">

- **Step 4: New Mean: 6.5625**
  - New Data: [4, 10, 6.5625, 6.5625]
</div>

<div v-click="5">

- **Step 5: New Mean: 6.7825**
  - New Data: [4, 10, 6.7825, 6.7825]
- Result: New Mean: 6.890625
</div>
---


# EM example

- Suppose we have observed Earthquake and Alarm but not Burglary for an observation on November 27
- We estimate the CPTs based on the rest of the data
- We then estimate P(Burglary) for November 27 from those CPTs
- Now we recompute the CPTs as if that estimated value had been observed
- Repeat until convergence!
- Earthquake
- Burglary
- Alarm


---


# Missing Data: Example

- θ*A | E, B = N(A, E, B) / N(E, B)
- D =
- E B A
- E B A
- E B A
- E B A
- E ?? A
- E B A
- E B A
- E ?? A
- E B A
- E B A
- E ?? A
- E B A
- E B A


---


# Variations on a theme

- Known structure, fully observable: only need to do parameter estimation
- Unknown structure, fully observable: do heuristic search through structure space, then parameter estimation
- Known structure, missing values: use expectation maximization (EM) to estimate parameters
- Known structure, hidden variables: apply adaptive probabilistic network (APN) techniques
- Unknown structure, hidden variables: too hard to solve!


---


# Apprentissage non supervisé

- Clustering = trouver les labels
- Partition (k-means)
- Agglomeratif
- Spectral

<p class="notebook-reference">Références : <a href="https://github.com/jsboige/CoursIA/blob/main/MyIA.AI.Notebooks/ML/DataScienceWithAgents/02-ML-Cours/2.6-Clustering-KMeans-PCA.ipynb">2.6-Clustering-KMeans-PCA.ipynb</a>, <a href="https://github.com/jsboige/CoursIA/blob/main/MyIA.AI.Notebooks/ML/ML.Net/ML-8-Clustering-Python.ipynb">ML-8-Clustering-Python.ipynb</a> (C#/ML.NET).</p>


---
layout: section
---


# Questions?


---


# Apprentissage par renforcement

<div class="img-grid">
<img src="./images/img_100.png" alt="img_100.png">
<img src="./images/img_101.png" alt="img_101.png">
</div>

<p class="notebook-reference">Référence : <a href="https://github.com/jsboige/CoursIA/blob/main/MyIA.AI.Notebooks/RL/RL-01-Premiers-Pas-Stable-Baselines3-Python.ipynb">RL-01-Premiers-Pas-Stable-Baselines3-Python.ipynb</a>.</p>


---
layout: dense
---


# Renforcement passif

- Principes
- Politique π(s) fixée, Cf. Itération de politique
- Phase d’évaluation de politique
- Inconnues:
- P(s’, s, a) = transitions, Récompense R(s)
- Série d’essais de π   percepts et récompenses
-  apprendre U π(s)
- Estimation directe d’utilité
- Méthode simple années 50
- Récompenses à suivre, moyenne ≈ apprentissage inductif
- Mais pas indépendants cf. Bellmann
- Programmation dynamique adaptative
- Avantage des contraintes, apprentissage des transitions P(s’, s, a)
- Utilisation de Bellmann et calcul de U (linéaire)
- Ou itération de politique modifiée
- Mais modèle estimé pas correct (fonction de la politique) Choix de la politique:
- Apprentissage par renforcement Bayésien
- P(h|e) m.a.j.
- Théorie du control robuste: ensemble d’hypothèses H  pire des cas

<div class="img-grid">
<img src="./images/img_102.png" alt="img_102.png">
<img src="./images/img_103.png" alt="img_103.png">
<img src="./images/img_104.png" alt="img_104.png">
</div>

<style scoped>
/* #24171 (point 3) : cette diapo sortait de 417 px sous le canvas 980x552
   (mesure scan_slidev_composition, 2026-11-11, deck 06). Les trois figures
   etaient empilees en pleine largeur (la plus haute, img_103, faisait
   336 px de haut) sous une liste de vingt-cinq lignes. Elles passent sur
   une rangee (31 % de largeur) a hauteur bornee, et la liste est resserree.
   Aucune figure n'est retiree. */
:deep(.img-grid) { height: auto !important; }
:deep(.img-grid img) { width: 31%; max-height: 92px; }
:deep(ul) { font-size: 0.76em; line-height: 1.18; }
</style>


---


# Apprentissage des différences temporelles
<div class="dense-list">

- TDL
- Observation des transitions  ajustement des utilités par équation de MAJ
- Différences des utilités des états successifs = différence temporelle
-  ajustement local vs prise en compte globale mais probas respectées
- Moins sophistiqué que ADP
- moins demandeur en CPU (0 transitions)
- ADP ajustement global
- TD = Approx de ADP sans « simulation »
- Variations:
- **TD: Utilisation d’un**
  - modèle d’environnement (simulations)
- ADP: Approximation des itérations de valeur/politique
- Borner le nombre d’ajustements
- Heuristique pour prioriser les ajustements :  « prioritized sweeping » / balayage hierachisé

<div class="img-grid">
<img src="./images/img_105.png" alt="img_105.png">
<img src="./images/img_106.png" alt="img_106.png">
</div>

<p class="notebook-reference">Référence : <a href="https://github.com/jsboige/CoursIA/blob/main/MyIA.AI.Notebooks/RL/RL-05-MDP-Programmation-Dynamique-Q-Learning-Python.ipynb">RL-05-MDP-Programmation-Dynamique-Q-Learning-Python.ipynb</a> (MDP, ADP, TD, Q-learning).</p>


</div>

<style scoped>
/* #24171 (point 3) : cette diapo sortait de 162 px sous le canvas 980x552
   (mesure scan_slidev_composition, 2026-11-11, deck 06). La grille gardait
   le budget fixe de 300 px du theme alors que ses deux figures
   n'occupaient qu'une rangee de 118 px. Hauteur auto + liste resserree. */
:deep(.img-grid) { height: auto !important; }
:deep(.dense-list ul) { font-size: 0.80em; }
</style>
---


# Renforcement actif
<div class="dense-list">

- Agent actif: choix de la politique
- Cf modification ADP: Politique depuis utilités
- Mais pb: pas la bonne U pas le bon modèle
- Exploration (ADP actif)
- Agent glouton:
- se contente d’une politique qui fonctionne (exploitation)
- + Nécessité d’explorer pour apprendre le vrai modèle
- Compromis exploitation/exploration
- Bandits manchots
- difficile, dans certains cas index Gittins
- Simplifié= GLIE
- (glouton à la limite d’une exploration infinie)
- ex: random 1/t
- Mieux: fonction d’exploration f
- U+: estimation optimiste

<div class="img-grid">
<img src="./images/img_107.png" alt="img_107.png">
<img src="./images/img_108.png" alt="img_108.png">
</div>


</div>
---
layout: dense
---


# Q-learning

<div v-click="1" class="q-step"><section><h2>Valeur d’une action</h2><p>Q(s, a) estime le gain futur associé à l’action a dans l’état s. La meilleure valeur d’état prend le maximum sur les actions.</p><p>Avec un modèle des transitions, on peut calculer une espérance sur les états suivants.</p></section><div><LearningFigure file="img_110.png" alt="Valeur d’état et maximum des valeurs d’action" /><LearningFigure file="img_111.png" alt="Équation de valeur d’action avec modèle de transition" /></div></div>

<div v-click="2" class="q-step">

<section>

## Apprendre sans modèle

Observer $(s,a,r,s')$, calculer la cible, puis corriger **la seule entrée** $Q(s,a)$ :

$Q(s,a) \gets Q(s,a) + \alpha\,[r + \gamma\max_b Q(s',b) - Q(s,a)]$.

Si $s'$ est terminal, la cible est $r$. L’exploration guide le choix de la prochaine action, pas le maximum de la cible.

</section>

<div><LearningFigure file="img_112.png" alt="Mise à jour temporelle de Q" /><LearningFigure file="img_109.png" alt="Pseudo-code de référence de l’agent Q-learning" /></div>
</div>

<div v-click="3" class="q-step"><section><h2>Sarsa : une autre cible</h2><p>State–action–reward–state–action : Q-learning prend le maximum (hors politique), tandis que Sarsa évalue l’action choisie (sur politique).</p><p>Le nombre d’échantillons requis dépend du problème et de l’exploration.</p></section><div><LearningFigure file="img_113.png" alt="Mise à jour Sarsa avec l’action suivante choisie" /></div></div>

<style scoped>
.q-step { display:grid; grid-template-columns:minmax(0, 1fr) minmax(0, 38%); align-items:center; gap:18px; margin-bottom:8px; font-size:17px; line-height:1.25; }
.q-step h2, .q-step p { margin:3px 0; }
.q-step section p + p { margin-top:6px; }
.q-step > div { display:grid; grid-auto-flow:column; grid-auto-columns:minmax(0, 1fr); align-items:center; justify-items:center; gap:10px; }
.q-step img { display:block; width:auto; max-width:100%; height:92px; object-fit:contain; }
</style>


---
layout: dense
---


# Généralisation et approximations

- Jusqu’à présent: Q-fonctions = table
-  pas réaliste pour les espaces conséquents, besoin d’un espace d’hypothèses approximatif
- ≈ fonction d’évaluation pour les jeux, somme pondérée etc.
-  compromis sur la taille pour la convergence, généralisation
- Cas le plus simple: estimation directe d’utilité
- =Apprentissage supervisé de paramètres θi
- Fonction d’erreur, apprentissage en ligne
- Règle Widrow-Hoff / delta de maj::
- ≈ gradient avec réseaux de neurones
- Ex pour TD et Q-learning:
- **Convergence garantie**
  - pour cas simples uniquement
- Également utile pour apprendre un modèle
- Si observable  Apprentissage inductif
- Sinon plus difficile (HMM)

<div class="img-grid">
<img src="./images/img_114.png" alt="img_114.png">
<img src="./images/img_115.png" alt="img_115.png">
<img src="./images/img_116.png" alt="img_116.png">
<img src="./images/img_117.png" alt="img_117.png">
</div>

<style scoped>
/* #24171 (point 3) : cette diapo sortait de 70 px sous le canvas 980x552
   (mesure scan_slidev_composition, 2026-11-11, deck 06). Les quatre
   equations etaient empilees en pleine largeur. Elles passent en grille
   deux colonnes a hauteur bornee ; aucune equation n'est retiree. */
:deep(.img-grid) { height: auto !important; }
:deep(.img-grid img) { max-height: 70px; }
:deep(ul) { font-size: 0.80em; line-height: 1.2; }
</style>


---


# Exploration de politique

<img src="./images/img_118.png" alt="img_118.png" style="display:block; margin:10px auto; max-width:100%;">
<img src="./images/img_119.png" alt="img_119.png" style="display:block; margin:10px auto; max-width:100%;">
<img src="./images/img_120.png" alt="img_120.png" style="display:block; margin:10px auto; max-width:100%;">
<img src="./images/img_121.png" alt="img_121.png" style="display:block; margin:10px auto; max-width:100%;">
<img src="./images/img_122.png" alt="img_122.png" style="display:block; margin:10px auto; max-width:100%;">
<img src="./images/img_123.png" alt="img_123.png" style="display:block; margin:10px auto; max-width:100%;">


---


# Applications

<div class="img-grid">
<img src="./images/img_124.png" alt="img_124.png">
<img src="./images/img_125.png" alt="img_125.png">
<img src="./images/img_126.png" alt="img_126.png">
<img src="./images/img_127.png" alt="img_127.png">
</div>


---
layout: dense
---


# Deep Q-learning : apprendre une valeur d’action

Le réseau reçoit l’état $s$ (par exemple, une pile d’images Atari) et prédit une valeur $Q_\theta(s,a)$ pour chaque action. Un encodeur convolutionnel peut traiter les images ; une tête dense produit les valeurs d’action.

<v-click>

**Sur quelle erreur s’entraîner ?** Pour une transition $(s,a,r,s')$, la cible vaut $r+\gamma\max_{a'}Q_{\bar\theta}(s',a')$, ou $r$ à la fin d’un épisode. La perte compare cette cible à $Q_\theta(s,a)$ : les autres sorties ne reçoivent pas de cible de zéro.

</v-click>

<v-click>

**Comment stabiliser les mises à jour ?** Échantillonner dans une mémoire de transitions réduit la corrélation entre exemples consécutifs. Un réseau cible, de paramètres $\bar\theta$ maintenus fixes entre deux synchronisations, évite que la cible suive chaque mise à jour du réseau entraîné.

</v-click>

<v-click>

**Comment explorer ?** Une politique $\varepsilon$-gloutonne choisit parfois une action au hasard ; par exemple, $\varepsilon$ décroît de 1 à 0,1. On peut aussi borner les récompenses et l’erreur d’apprentissage (*reward clipping*, *error clipping*). Ces techniques ne garantissent pas la convergence.

</v-click>

<p class="notebook-reference">Références : <a href="https://github.com/jsboige/CoursIA/blob/main/MyIA.AI.Notebooks/RL/RL-06-DQN-Policy-Gradient-Python.ipynb">RL-06-DQN-Policy-Gradient-Python.ipynb</a>, <a href="https://github.com/jsboige/CoursIA/blob/main/MyIA.AI.Notebooks/RL/RL-03-Experience-Replay-HER-Python.ipynb">RL-03-Experience-Replay-HER-Python.ipynb</a> (replay).</p>

---

# Deep Q learning — exploration et avancées

- Récentes avancées
- Q-learning double
- Pb: surestimation de Q (malédication de l’optimiseur)
- Double estimateur Q1 et Q2 découplés (non biaisés)
- Architecture de réseaux en duels
- Utilisation couplée d’un réseau d’état et d’un réseau pour Q
- Replay d’expériences priorisées
- Identification des transitions les plus intéressantes
- Priorité	             puis probabilités d’échantillon:
- Librairies généralistes:
- Open Spiel
- Acme
- Stable-baseline

<div class="img-grid cols3">
<img src="./images/img_128.png" alt="img_128.png">
<img src="./images/img_129.png" alt="img_129.png">
<img src="./images/img_130.png" alt="img_130.png">
<img src="./images/img_131.png" alt="img_131.png">
<img src="./images/img_132.png" alt="img_132.png">
<img src="./images/img_133.png" alt="img_133.png">
<img src="./images/img_134.png" alt="img_134.png">
<img src="./images/img_135.png" alt="img_135.png">
</div>

<style scoped>
/* #24171 (point 3) : cette diapo sortait de 251 px sous le canvas 980x552
   (mesure scan_slidev_composition, 2026-11-11, deck 06). Les huit
   figures formaient trois rangees sous une liste de douze lignes, et la
   reference de carnet passait sous le canvas. Quatre colonnes a hauteur
   bornee, liste resserree : deux rangees au lieu de trois. */
:deep(.img-grid) { height: auto !important; }
:deep(.img-grid.cols3 img) { width: 23%; max-height: 60px; }
:deep(ul) { font-size: 0.76em; line-height: 1.18; }
</style>

<p class="notebook-reference">Référence : <a href="https://github.com/jsboige/CoursIA/blob/main/MyIA.AI.Notebooks/RL/RL-13-Curiosite-RND-Python.ipynb">RL-13-Curiosite-RND-Python.ipynb</a> (exploration et curiosité).</p>


---


<img src="./images/img_136.png" alt="Fiche recapitulative AlphaGo Zero : self-play, reseau, MCTS" style="display:block; margin:10px auto; max-width:100%;" width="555">


---


# Minimisation de regret hypothétique

<div class="dense-list">

- Jeux à information imparfaite:
- Etats de croyance probabilistes
- Évaluation du regret:
- Machine learning + théorie des jeux
- Quelles actions meilleures -> Mise à jour des mixes
- Ne converge pas en auto-play
- Mais stratégie moyenne  équilibres de Nash
- CFR: On  assume une stratégie pure
- Sandholm, Brown
- Poker: Libratus, Pluribus
- Abstraction  Stratégies « blueprint »
- Nested subgame solving
- Etimated Maxmargin
- Online-learning
-  abstraction incomplète  solving
- Deep CFR
- cf. RL approximé: Deep Q Learning
-  = DL utilisé pour subgame solving
</div>

<div class="img-grid onerow">
<img src="./images/img_137.gif" alt="img_137.gif">
<img src="./images/img_138.png" alt="img_138.png">
<img src="./images/img_139.png" alt="img_139.png">
<img src="./images/img_140.png" alt="img_140.png">
</div>

<p class="notebook-reference">Référence : <a href="https://github.com/jsboige/CoursIA/blob/main/MyIA.AI.Notebooks/RL/RL-04-Bandits-Manchots-Python.ipynb">RL-04-Bandits-Manchots-Python.ipynb</a> (bandits et regret).</p>

<style scoped>
/* #24171 (point 3) : cette diapo sortait de 262 px sous le canvas 980x552
   (mesure scan_slidev_composition, 2026-11-11, deck 06). La grille des
   quatre figures gardait le budget fixe de 300 px du theme alors que ses
   figures tiennent sur une rangee de 90 px. Hauteur auto + liste resserree. */
:deep(.img-grid) { height: auto !important; }
:deep(.img-grid.onerow img) { max-height: 70px; }
:deep(.dense-list ul) { font-size: 0.72em; }
</style>


---


# Résumé apprentissage par renforcement

<div class="dense-list">

- Données: percepts et récompenses occasionnelles
- Le plus difficile
- 3 designs
- Model P et utilité U
- « Model-free »  action-utilité Q
- Réflex: politique π
- Utilité: 3 approches:
- Estimation directe (récompense à suivre)
- Programmation dynamique adaptive (ADP):
- Apprend un modèle et R depuis l’observation puis itération (Bellmann)
- Différences temporelles (TD)
- Estimé l’utilité à partir des états successeurs: approxime ADP sans modèle
- Q fonctions
- Apprise par approche TD, convergence plus difficile
</div>

---

# Résumé RL (2/2) — exploration et applications

<div class="dense-list">

- Compromis exploitation / exploration
- Problème de bandits-manchots: difficile mais de bonnes heuristiques
- Espaces d’état large: fonction approximée
- Choix de l’espace d’hypothèses H, paramètres actualisés par l’approche TD
- Exploration de politique
- Amélioration directe de π à partir des observations. Domaines stochastiques compliqués
- Simulations et « Expérience replay » importants
- Deep Q learning
- Etat de l’art: Deep NN = espace idéal
- Accélération de la convergence: tricks multiples
- CFR
- Q Learning + théorie des jeux
- Equilibres de Nash
- Application du RL au domaine médical

</div>

<!-- RL : agent observe l'etat, choisit une action, recoit une recompense -->


---


# RLHF : Aligner les LLMs avec les Préférences Humaines

- **Problème** : les LLMs entraînés sur du texte brut ne suivent pas forcément les instructions ni les valeurs humaines

<div v-click="2">

- **Comportements problématiques observés** :
  - Réponses toxiques, biaisées ou dangereuses
  - Hallucinations présentées avec confiance
  - Réponses verbeuses mais peu utiles
</div>

<div v-click="3">

- **Solution** : Reinforcement Learning from Human Feedback (RLHF)
  - Apprendre un **modèle de récompense** à partir des préférences humaines
  - Optimiser le LLM via RL pour maximiser cette récompense

<!-- RLHF : connexion directe entre RL classique (reward) et alignement des LLMs -->
</div>

<p class="notebook-reference">Référence : <a href="https://github.com/jsboige/CoursIA/blob/main/MyIA.AI.Notebooks/RL/PostTraining/RLPT-01-PPO-RLHF-Petit-Modele-Python.ipynb">RLPT-01-PPO-RLHF-Petit-Modele-Python.ipynb</a> (RLHF sur LLM, from scratch).</p>
---


# Pipeline RLHF : 3 Étapes

**Étape 1 — Supervised Fine-Tuning (SFT)**
- Fine-tuner le LLM pré-entraîné sur des démonstrations d'experts (~10k–100k exemples annotés)

**Étape 2 — Reward Model (RM)**
- Collecter des comparaisons : pour un prompt, A est préféré à B
- Entraîner un modèle de récompense : RM(prompt, réponse) → score de qualité

**Étape 3 — PPO Fine-tuning**
- Optimiser le LLM via PPO pour maximiser RM(prompt, réponse)
- Contrainte KL pour ne pas trop s'éloigner du modèle SFT

<!-- Pipeline SFT → RM → PPO : fondement d'InstructGPT (2022), ChatGPT, Claude 1 -->

<p class="notebook-reference">Référence : <a href="https://github.com/jsboige/CoursIA/blob/main/MyIA.AI.Notebooks/GenAI/FineTuning/FT-04-RLHF-DPO-Python.ipynb">FT-04-RLHF-DPO-Python.ipynb</a> (pipeline complet SFT → RM).</p>


---


# Reward Modeling : Apprendre les Préférences Humaines

**Modèle Bradley-Terry** : P(A ≻ B) = σ(r(A) − r(B))

- Entraîner le RM à prédire quelle réponse les humains préfèrent
- Données : paires (réponse_A, réponse_B, préférence) pour chaque prompt
- Architecture : LLM backbone + tête de régression scalaire

| Aspect | Valeur typique |
|--------|----------------|
| Données de comparaison | 30k–500k paires |
| Accord inter-annotateurs | 60–75% |
| Corrélation RM ↔ humains | ~0.75–0.85 |

<!-- Bradley-Terry : modèle probabiliste de préférence, base de l'InstructGPT reward model -->

<p class="notebook-reference">Référence : <a href="https://github.com/jsboige/CoursIA/blob/main/MyIA.AI.Notebooks/RL/PostTraining/RLPT-03-Reward-Hacking-Python.ipynb">RLPT-03-Reward-Hacking-Python.ipynb</a> (limites du reward model).</p>


---


# PPO et InstructGPT / ChatGPT

**Proximal Policy Optimization (PPO)** pour fine-tuner le LLM :

- **Récompense combinée** : r(x,y) = RM(x,y) − β · KL(π_RL ‖ π_SFT)
  - RM(x,y) : score du reward model (préférence humaine)
  - β · KL : pénalité pour rester proche du modèle SFT (β ≈ 0.02–0.5)

<div v-click="2">

- **InstructGPT** (Ouyang et al., 2022) : première démonstration à grande échelle
  - GPT-3 fine-tuné par RLHF → suivi d'instructions radicalement amélioré
  - Base de ChatGPT (déployé Nov. 2022) puis GPT-4

<!-- PPO + KL penalty : équilibre entre optimisation des préférences et préservation des capacités du LLM -->
</div>

<p class="notebook-reference">Références : <a href="https://github.com/jsboige/CoursIA/blob/main/MyIA.AI.Notebooks/RL/RL-06c-PPO-Depuis-Zero-Python.ipynb">RL-06c-PPO-Depuis-Zero-Python.ipynb</a>, <a href="https://github.com/jsboige/CoursIA/blob/main/MyIA.AI.Notebooks/RL/PostTraining/RLPT-04-DPO-Offline-contre-GRPO-Online-Python.ipynb">RLPT-04-DPO-Offline-contre-GRPO-Online-Python.ipynb</a>.</p>
---


# Constitutional AI : RLAIF sans Labels Humains

**Anthropic Claude** — Constitution de principes plutôt qu'annotateurs massifs :

1. **SFT initial** : fine-tuning sur des réponses bénignes
2. **AI Feedback (RLAIF)** : un LLM critique génère ses propres préférences selon une **constitution** (principes : utile, inoffensif, honnête)
3. **RM entraîné sur RLAIF** : scalabilité sans annotateurs humains
4. **PPO** sur ce reward model constitutionnel

| Méthode | Labels humains | Scalabilité |
|---------|----------------|-------------|
| RLHF classique | Requis (coûteux) | Limitée |
| Constitutional AI (RLAIF) | Minimaux | Haute |

<!-- Constitutional AI (Bai et al., 2022) : alignement scalable, base de Claude 1 et Claude 2 -->


---

# Post-training : GRPO et récompenses vérifiables

- Les LLM de raisonnement (DeepSeek-R1, Qwen) poursuivent l'alignement au-delà du PPO
- **GRPO** (Group Relative Policy Optimization) : la récompense se compare au **groupe** de réponses générées — plus besoin d'un modèle de valeur séparé
- **RLVR** (verifiable rewards) : récompenses objectives — tests unitaires, résultats mathématiques exacts — au lieu d'un reward model appris
- Le corpus PostTraining déroule le pipeline complet : SFT, DPO, GRPO from scratch, runs multi-seed, comparatifs d'évaluation

<p class="notebook-reference">Références : <a href="https://github.com/jsboige/CoursIA/blob/main/MyIA.AI.Notebooks/GenAI/PostTraining/PT_04_grpo_deepseek_r1.ipynb">PT_04_grpo_deepseek_r1.ipynb</a>, <a href="https://github.com/jsboige/CoursIA/blob/main/MyIA.AI.Notebooks/GenAI/PostTraining/PT_05_rlvr_verifiable_rewards.ipynb">PT_05_rlvr_verifiable_rewards.ipynb</a>, <a href="https://github.com/jsboige/CoursIA/blob/main/MyIA.AI.Notebooks/RL/PostTraining/RLPT-02-GRPO-Minimal-Python.ipynb">RLPT-02-GRPO-Minimal-Python.ipynb</a>.</p>

---
layout: section
---


# Questions?


---


# Projets de groupe

<div class="dense-list">

- Moteur de recherche augmenté par le raisonnement et le langage naturel
- Grammaire et sémantique des contenus et des requêtes. Lucene.Net, OpenNLP, SharpRDF, FOL
- Conception de bots de services sur réseaux sociaux
- Chat Bots, AIML, Reddit et agents de service, NLP, RDF, APIs
- Conception d'un modèle d'inférence pour l’analyse de sentiment
- Conception d’un modèle probabiliste, Infer.Net, démarche expérimentale, Reddit
- Création d'une plateforme sémantique LDP à partir d'un index structuré.
- Structuration et ouverture des données = Linked Data. Lucene.Net, SharpRDF
- Résolution de Captchas par deep learning
- Apprentissage via un Adapteur DNN, Réseaux de dernières génération. TensorFlow, CNTK, Encog
- Entrainement de stratégies de trading algorithmiques sur crypto monnaies.
- Expérience DNN Bitcoin, Encog et machine learning
- Amélioration par l'apprentissage d'un agent joueur de Go simple
- Le Go et l’IA, Récentes avancées. Go Traxx
- Évolution de vaisseaux spatiaux par algorithmes génétiques dans le jeu de la vie.
- Approches évolutionnistes, automates cellulaires, Bac a sable. Golly, Encog
- Pilotage d'un cluster de cache distribué pour le portage d’applications  dans le Cloud
- Caches distribués, scaling, stratégies et clustering. Redis
</div>


---


# Pour aller plus loin : Notebooks

> **Cours ML appliqué** : `ML/DataScienceWithAgents/02-ML-Cours/` - workflow, arbres, biais-variance, régularisation, PAC
> **Théorie formelle (Lean)** : `ML/learning_theory_lean/` - PAC, perceptron, flot de gradient
> **ML.NET** (C#) : `ML/ML.Net/` - Classification, regression, clustering
> **Reinforcement Learning** : `RL/` - CartPole, DQN, Stable Baselines3
> **Algorithmes génétiques** : `Sudoku/Sudoku-02-Genetic.ipynb`, `Search/Portfolio_Optimization_GeneticSharp.ipynb`
> **Deep Learning et GenAI** : `GenAI/` - Transformers, diffusion, LLMs
> **Post-training LLM** : `GenAI/PostTraining/` - SFT, DPO, GRPO, RLVR
> **Probabilités et inference** : `Probas/` - Infer.NET, réseaux bayesiens

<!-- Notebooks disponibles dans MyIA.AI.Notebooks/ -->


---
layout: end
---


# Merci

- Jean-Sylvain Boige
- jsboige@myia.org

