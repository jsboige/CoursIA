---
theme: ../theme-ia101
title: "Intelligence Artificielle - Apprentissage"
info: IA 101 - Apprentissage supervisé, probabiliste, par renforcement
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
layout: two-cols-header
---


# Agent apprenant

::left::

- Quatre composants dans l'agent :
  - le **composant de performance** choisit les actions à partir des percepts ;
  - le **critique** juge le comportement au regard d'un **critère de performance** fixé de l'extérieur, et renvoie une rétroaction ;
  - le **composant d'apprentissage** modifie le composant de performance à partir de cette rétroaction ;
  - le **générateur de problèmes** propose des actions exploratoires, pour vivre des expériences nouvelles et instructives.
- Le critère de performance reste hors de l'agent : l'agent ne doit pas pouvoir le modifier pour se donner raison.

::right::

<svg class="agent-fig" viewBox="0 0 440 392" role="img" aria-label="Agent apprenant : capteurs et effecteurs relient l’agent à l’environnement ; le critique, réglé par un critère de performance extérieur, renvoie une rétroaction au composant d’apprentissage, qui modifie le composant de performance et fixe des buts au générateur de problèmes">
<rect class="agent" x="6" y="58" width="336" height="328" rx="8" />
<text class="name" x="314" y="374">Agent</text>
<rect class="box" x="20" y="6" width="164" height="32" rx="3" /><text x="102" y="26.5">Critère de performance</text>
<rect class="box" x="388" y="58" width="46" height="328" rx="3" />
<text transform="translate(416 222) rotate(-90)">Environnement</text>
<rect class="box" x="20" y="84" width="110" height="36" rx="3" /><text x="75" y="106.5">Critique</text>
<rect class="box" x="220" y="84" width="110" height="36" rx="3" /><text x="275" y="106.5">Capteurs</text>
<rect class="box" x="20" y="186" width="110" height="46" rx="3" /><text x="75" y="206">Composant</text><text x="75" y="221">d’apprentissage</text>
<rect class="box" x="220" y="186" width="110" height="46" rx="3" /><text x="275" y="206">Composant de</text><text x="275" y="221">performance</text>
<rect class="box" x="20" y="300" width="110" height="46" rx="3" /><text x="75" y="320">Générateur de</text><text x="75" y="335">problèmes</text>
<rect class="box" x="220" y="300" width="110" height="46" rx="3" /><text x="275" y="327.5">Effecteurs</text>
<path class="link ext" d="M75 38 V82" /><path class="tip" d="M71 74 L79 74 L75 83 z" />
<path class="link" d="M388 102 H332" /><path class="tip" d="M340 98 L340 106 L331 102 z" />
<path class="link" d="M220 102 H132" /><path class="tip" d="M140 98 L140 106 L131 102 z" />
<path class="link" d="M75 120 V184" /><path class="tip" d="M71 176 L79 176 L75 185 z" />
<path class="link" d="M275 120 V184" /><path class="tip" d="M271 176 L279 176 L275 185 z" />
<path class="link" d="M130 199 H218" /><path class="tip" d="M210 195 L210 203 L219 199 z" />
<path class="link" d="M220 219 H132" /><path class="tip" d="M140 215 L140 223 L131 219 z" />
<path class="link" d="M75 232 V298" /><path class="tip" d="M71 290 L79 290 L75 299 z" />
<path class="link" d="M275 232 V298" /><path class="tip" d="M271 290 L279 290 L275 299 z" />
<path class="link" d="M130 323 H218" /><path class="tip" d="M210 319 L210 327 L219 323 z" />
<path class="link" d="M330 323 H386" /><path class="tip" d="M378 319 L378 327 L387 323 z" />
<text class="lab" x="75" y="156">rétroaction</text>
<text class="lab" x="175" y="192">modifications</text>
<text class="lab" x="175" y="235">connaissances</text>
<text class="lab" x="75" y="269">buts d’apprentissage</text>
</svg>

<style scoped>
:deep(.agent-fig) { display: block; width: 100%; max-height: 392px; margin: 4px auto 0; font-size: 13px; }
:deep(.agent-fig text) { text-anchor: middle; fill: #2c3e50; }
:deep(.agent-fig .lab) { font-size: 11.5px; paint-order: stroke; stroke: #f5f5f5; stroke-width: 5px; }
:deep(.agent-fig .name) { font-weight: 700; fill: #8b1a1a; }
:deep(.agent-fig .box) { fill: #ececff; stroke: #9370db; }
:deep(.agent-fig .agent) { fill: none; stroke: #8b1a1a; stroke-width: 1.5; stroke-dasharray: 6 4; }
:deep(.agent-fig .link) { fill: none; stroke: #333; stroke-width: 1.2; }
:deep(.agent-fig .tip) { fill: #333; }
:deep(.agent-fig .ext) { stroke-dasharray: 3 3; }
</style>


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
  - Discret → Classification
  - Continue → Régression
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
.induction-step img { width: auto; max-width: 100%; max-height: 116px; margin: auto; object-fit: contain; }
    /* la derniere etape est bornee par son texte (159 px), pas par le cadre */
    .induction-step:last-of-type img { max-height: 159px; }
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

<div class="fig-band" style="left:40px; right:40px; top:182px; height:342px; --fig-h: 342px;">

<img src="./images/img_004.png" alt="Table des 12 exemples du restaurant : attributs d'entree et but Attendre">

</div>




---


# Arbres de décision

<div class="fig-col" style="--text-w: 300px;">

- Un type de représentation pour les hypothèses
- Logiquement équivalent à une proposition disjonctive:
- But ⇔ (Chemin1 ∨ Chemin2 ∨ Chemin3)
- Exemple du restaurant:

<!-- Frontiere de decision : arbre = decoupage orthogonal, foret = ensemble lisse -->

<p class="notebook-reference">Référence : <a href="https://github.com/jsboige/CoursIA/blob/main/MyIA.AI.Notebooks/ML/DataScienceWithAgents/02-ML-Cours/MLC-04-Arbres-Forets-Ensembles-Python.ipynb">MLC-04-Arbres-Forets-Ensembles-Python.ipynb</a>.</p>

</div>

<div class="fig-band grid" style="right:40px; top:90px; width:576px; height:382px; --fig-h: 382px; gap: 10px;">

<div class="fig-row" style="height: 382px;">
<img src="./images/img_005.png" alt="Arbre de decision du restaurant : Clients, AttenteEstimee, Faim, Reservation" style="max-width: 576px;">

</div>

</div>
---


# Expressivité des arbres de décisions

- Ils peuvent exprimer toute fonction des attributs en entrée.
- E.g. pour des fonctions booléennes:
- table de vérité → chemin vers une feuille
- Construction triviale, consistante avec les exemples:
- un chemin pour chaque exemple, mais il ne généralisera pas
- On préfère un arbre plus compact

<div class="fig-band" style="left:40px; right:40px; top:261px; height:263px; --fig-h: 263px;">

<img src="./images/img_006.png" alt="Table de verite de A xor B et l'arbre de decision equivalent">

</div>




---


# Espace d’hypothèses

- Combien d’arbres de décision avec $n$ attributs booléens ?
  - autant que de fonctions booléennes,
  - soit de tables de vérité distinctes à $2^n$ lignes : $2^{2^n}$ ;
  - avec 6 attributs booléens : $2^{64}$, soit 18 446 744 073 709 551 616 arbres.
- Combien d’hypothèses purement conjonctives ?
  - par exemple $\mathit{Faim} \land \lnot\mathit{Pluie}$ ;
  - chaque attribut peut être positif, négatif ou omis : $3^n$ hypothèses conjonctives distinctes.
- Un espace d’hypothèses plus expressif :
  - accroît la chance que la fonction cible puisse être exprimée ;
  - accroît aussi le nombre d’hypothèses consistantes avec l’ensemble d’apprentissage,
    - avec potentiellement de plus mauvaises prédictions.


---


# Apprentissage d’arbres de décision

- But: trouver un petit arbre consistant avec les exemples
- Idée: choisir (récursivement) l’attribut le plus important comme racine de l’arbre (du sous arbre)


<div style="margin:6px auto 0; max-width:86%; background:#0f172a; color:#e2e8f0; border-left:4px solid #2563EB; border-radius:6px; padding:6px 12px; font-size:0.56em; line-height:1.3;">
<strong style="color:#60a5fa;">Notre implémentation</strong> · <code style="color:#93c5fd;">MLC-04-Arbres-Forets-Ensembles-Python.ipynb</code> → <code style="color:#93c5fd;">DecisionTreeClassifier.fit</code>
<pre style="margin:3px 0 0; background:transparent; color:#e2e8f0; font-family:monospace; white-space:pre-wrap;">arbre = DecisionTreeClassifier(random_state=42)   # critère de pureté : Gini par défaut
arbre.fit(X_train, y_train)                       # déduit récursivement les coupures
# accuracy mesurée dans le carnet : entraînement 1.000, test 0.918 (jeu du sein)</pre>
</div>

<div class="fig-band" style="left:40px; right:40px; top:243px; height:281px; --fig-h: 281px;">

<img src="./images/img_007.png" alt="Pseudocode APPRENTISSAGE-ARBRE-DECISION (AIMA)">

</div>



---


# Choix d’un attribut

- Idée: un bon attribut  divise les exemples en sous-ensembles discriminants (positifs ou négatifs)
- Clients ? Est un meilleur choix

<div class="fig-band" style="left:40px; right:40px; top:155px; height:369px; --fig-h: 369px;">

<img src="./images/img_008.png" alt="Deux splits compares : Clients separe mieux les exemples que Type">

</div>




---

# Utilité de la théorie de l’information

<div class="fig-col" style="--text-w: 50%;">


- Pour implémenter la fonction `Importance` de l’algorithme d’apprentissage d’arbres de décision.
- **Entropie d’une variable aléatoire** : mesure du contenu informationnel.

$$I(E) = I(P(v_1), \dots, P(v_n)) = \sum_{i=1}^{n} -P(v_i)\log_2 P(v_i)$$

- Pour un ensemble d’apprentissage de $p$ exemples positifs et $n$ négatifs :

$$I\!\left(\tfrac{p}{p+n}, \tfrac{n}{p+n}\right) = -\tfrac{p}{p+n}\log_2\tfrac{p}{p+n} - \tfrac{n}{p+n}\log_2\tfrac{n}{p+n}$$

- Un lancer de pièce : $\frac{2}{2}\log_2 2 = 1$ bit.
- Un dé non pipé : $\frac{6}{6}\log_2 6 \approx 2{,}58$ bits.
- Distribution uniforme → plus d’information.

</div>

<div class="fig-band" style="right:40px; top:90px; width:440px; height:300px; --fig-h: 300px; gap: 16px;">

<img src="./images/img_009.png" alt="Entropie binaire H(X) en fonction de Pr(X = 1), maximale à 0,5" style="--h: 300px;">

</div>
---
layout: two-cols-header
---


# Code de Huffman

::left::

- En 1952 au MIT, dans le cadre d’un travail scolaire : un encodage élégant de messages,
  - avec des probabilités de symboles en puissances entières de ½.
- Construction du code :

<div v-click="2">

- **trier** les symboles selon leur fréquence ;
</div>

<div v-click="3">

- **combiner** les deux symboles les moins fréquents, et recommencer ;
- le code d’un symbole est le **chemin** de la racine jusqu’à lui.
</div>

<div v-click="4">

- **→ Arbre de décision optimal**, encodage robuste.
- Longueur moyenne : 1,75 bit, exactement l’entropie de la distribution, $I(\frac18, \frac18, \frac14, \frac12) = 1{,}75$ bit.
</div>

::right::

<div class="huffman">

```mermaid {scale: 0.9}
%%{init: {'flowchart': {'rankSpacing': 24}}}%%
flowchart TB
  R["1"] -- 0 --> N1["0,5"]
  R -- 1 --> D["D : 0,5"]
  N1 -- 0 --> N2["0,25"]
  N1 -- 1 --> C["C : 0,25"]
  N2 -- 0 --> A["A : 0,125"]
  N2 -- 1 --> B["B : 0,125"]
```

<div v-click="4">

| Msg. | Code | Long. | Prob. | Long. × prob. |
|:-:|:-:|:-:|:-:|:-:|
| A | 000 | 3 | 0,125 | 0,375 |
| B | 001 | 3 | 0,125 | 0,375 |
| C | 01 | 2 | 0,250 | 0,500 |
| D | 1 | 1 | 0,500 | 0,500 |
| | | | moyenne | **1,750** |

</div>
</div>

<style scoped>
/* Arbre et table empilés dans la colonne droite : le SVG mermaid vit
   dans un shadow root, on réduit donc son conteneur. */
:deep(.huffman .mermaid) { zoom: 0.7; margin: 0 auto; }
:deep(.huffman table) { font-size: 0.7em; margin: 8px auto 0; }
</style>


---


# Gain informationnel

- L’attribut $A$ divise $E$ en sous-ensembles $E_1, \dots, E_v$ selon ses $v$ valeurs ; il reste alors à apprendre

$$\operatorname{reste}(A) = \sum_{i=1}^{v} \frac{p_i+n_i}{p+n}\, I\!\left(\frac{p_i}{p_i+n_i}, \frac{n_i}{p_i+n_i}\right)$$

- **Gain d’information** (IG), la réduction d’entropie apportée par le test sur $A$ : $\;IG(A) = I\!\left(\frac{p}{p+n}, \frac{n}{p+n}\right) - \operatorname{reste}(A)$.
- On choisit l’attribut de plus grand IG (« importance »).
- Exemple Clients / Type, avec $p = n = 6$ : $I(\frac{6}{12}, \frac{6}{12}) = 1$ bit, comme une pièce.
  - $IG(\mathit{Clients}) = 1 - \left[\frac{2}{12} I(0,1) + \frac{4}{12} I(1,0) + \frac{6}{12} I(\frac{2}{6}, \frac{4}{6})\right] \approx 0{,}541$ bit ;
  - $IG(\mathit{Type}) = 1 - \left[\frac{2}{12} I(\frac12, \frac12) + \frac{2}{12} I(\frac12, \frac12) + \frac{4}{12} I(\frac24, \frac24) + \frac{4}{12} I(\frac24, \frac24)\right] = 0$ bit ;
  - *Clients* a le plus fort IG de tous les attributs : il est choisi comme racine.


---


# Exemple d’arbre appris

- Arbre de décision appris à partir des 12 exemples:
- Substantiellement plus simple que l’arbre « naturel »
- Une hypothèse plus complexe n’est pas requise par les données

<div class="fig-band" style="left:40px; right:40px; top:182px; height:342px; --fig-h: 342px;">

<img src="./images/img_010.png" alt="Arbre appris sur les 12 exemples du restaurant">

</div>




---


# Efficacité des arbres de décision

- Méthode d’apprentissage la plus élémentaire
- Très efficace sur de nombreux problèmes
- Dans beaucoup de cas similaire à l’expertise humaine et fournissant de meilleures performances
- Diagnostic des cancers du sein:
- 65% ← homme
- 72% ← arbre
- BP: conception d’un arbre de décision pour la séparation gaz/pétrole en remplacement d’un ancien système expert.
- Cessna a conçu un pilote automatique avec 90000 exemples et 20 attributs par exemple


---


# Extensions de l’algorithme d’apprentissage

- Utilisation de ratios de gain
- Domaines de données réelles / continues
- Génération de règles
- Élagage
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


# Élagage des arbres de décision

- L’élagage d’un arbre de décision consiste à remplacer un sous arbre par une feuille.
- Le remplacement a lieu si la règle de décision établit que le taux d’erreur espéré dans le sous arbre est plus grand que celui dans la simple feuille
- Exemple pour un attribut couleur
- Entraînement : 1 rouge vrai et 2 bleu faux
- Test: 3 rouges faux et un bleu vrai
- Remplacement par Faux → 2 erreurs au lieu de 4


---


# Résumé arbres de décision

- L’induction d’arbres de décision est l’une des méthodes d’apprentissage les plus utilisées
- Surpasse les humains dans de nombreux problèmes, apprentissage par gain informationnel
- **Points forts** : rapide, simple, compréhensible, empiriquement validé, robuste au bruit

<div v-click="2">

- **Points faibles** :
  - Découpe à un seul attribut : limite les types de problèmes supportés
  - Les arbres de grande taille deviennent difficiles à interpréter
  - Nécessite des vecteurs de taille fixe, non incrémental (batch)

<!-- Frontiere de decision : arbre = decoupage orthogonal, foret = ensemble lisse -->
</div>
---
layout: section
---


# Questions?


---

# Mesure de performance

<div class="fig-col" style="--text-w: 55%;">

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


<p class="notebook-reference">Références : <a href="https://github.com/jsboige/CoursIA/blob/main/MyIA.AI.Notebooks/ML/DataScienceWithAgents/02-ML-Cours/MLC-13-Analyse-Erreurs-Python.ipynb">MLC-13-Analyse-Erreurs-Python.ipynb</a>, <a href="https://github.com/jsboige/CoursIA/blob/main/MyIA.AI.Notebooks/ML/DataScienceWithAgents/02-ML-Cours/MLC-09-Grokking-Generalisation-Python.ipynb">MLC-09-Grokking-Generalisation-Python.ipynb</a> (double-descente).</p>

<p class="notebook-reference">Notre mesure : <a href="https://github.com/jsboige/CoursIA/blob/main/MyIA.AI.Notebooks/ML/ApprentissageProfond/DL-05-Phenomenes-de-Generalisation-Python.ipynb">DL-05-Phenomenes-de-Generalisation-Python.ipynb</a>.</p>

</div>

<div class="fig-band stack" style="right:40px; top:90px; width:400px; height:430px; --fig-h: 228px; gap: 16px;">

<img src="./images/img_011.png" alt="Courbe d'apprentissage : la proportion correcte sur l'ensemble de test passe de 0,5 à près de 1 quand la taille de l'ensemble d'apprentissage croît de 0 à 100 exemples ; les oscillations de la fin sont du bruit d'échantillonnage" style="--h: 228px;">
<img src="./images/double_descent_ours.png" alt="Double descente : erreur quadratique de test (trait plein : moyenne de 20 graines ; trait fin : leur médiane) et erreur d'entraînement (tirets) en fonction de la largeur M du modèle, échelles log-log (features ReLU en dimension 20) ; une bande claire marque la moitié centrale des 20 graines ; creux en M = 40 (0,5054), pic en M = n = 80 (157,23, moitié centrale de 12,62 à 198,66, erreur d'entraînement 0,000027), redescente en M = 800 (0,0717)" style="--h: 186px;">
<!-- provenance : sortie de la cellule index 12 de MyIA.AI.Notebooks/ML/ApprentissageProfond/DL-05-Phenomenes-de-Generalisation-Python.ipynb (execution_count 8), sha256 85c0079e55b9ec648bad1d2bca7709c62c5e10b738ff93692056c29854e06038 ; remplace img_012.png -->

</div>
---
layout: two-cols-header
---


# Généralisation et surapprentissage

::left::

<div class="dense-list">

- **Du bruit** dans les exemples : deux exemples aux mêmes attributs mais de classes différentes, valeurs erronées (acquisition, traitement), erreurs d’étiquetage, attributs non pertinents.
- Ce dernier cas mène au **surapprentissage** : avec beaucoup d’attributs, l’espace d’hypothèses permet de trouver des régularités insignifiantes dans les données.
- **Élagage** : on supprime les nœuds insignifiants de l’arbre, par exemple pas de branche si l’IG est sous un seuil.
- **Signifiance statistique** face à l’hypothèse nulle (l’attribut est sans rapport avec la classe), par exemple au seuil de 5 % de la déviation totale.
- **Élagage $\chi^2$** : c’est le test du khi-deux ; sous l’hypothèse nulle, la déviation $T$ suit une loi $\chi^2$ quand $n \to \infty$ (théorème central limite).

</div>

::right::

$$T = \sum_{j=1}^{J} \frac{(N\hat{p}_j - N p_j)^2}{N p_j}$$

<div class="dense-list">

- **Mesuré dans MLC-08-Theorie-PAC-Python** (deux demi-lunes, 40 exemples d’entraînement, régression logistique sur caractéristiques polynomiales) : du degré 5 au degré 7, l’accuracy d’entraînement reste à **0,925**, mais celle du test passe de **0,914** à **0,897**.
- **Le raffinement** : une classe d’hypothèses plus riche ne garantit pas une meilleure généralisation. Ici, la complexité ajoutée ne gagne rien à l’entraînement et coûte au test.

</div>

<p class="notebook-reference">Références : <a href="https://github.com/jsboige/CoursIA/blob/main/MyIA.AI.Notebooks/ML/DataScienceWithAgents/02-ML-Cours/MLC-08-Theorie-PAC-Python.ipynb">MLC-08-Theorie-PAC-Python.ipynb</a> (degré polynomial et écart train / test), <a href="https://github.com/jsboige/CoursIA/blob/main/MyIA.AI.Notebooks/ML/DataScienceWithAgents/02-ML-Cours/MLC-05-Biais-Variance-CV-ROC-Python.ipynb">MLC-05-Biais-Variance-CV-ROC-Python.ipynb</a>.</p>


---
layout: default
---


# Choix de la meilleure hypothèse

<div class="fig-col" style="--text-w: 300px;">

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
  - Emballage : énumération des modèles selon taille et résultats
- Taux d’erreur → fonction de perte (Loss)
  - F(x) = y, h(x) = y’ ⇒ L(x,y,y’) = Utilité(y/x) – utilité (y’/x)
  - Ex: L(spam, non spam) >> L(non spam, spam)
  - Ex: Normes: L0/1 = seuil, L1 = abs, L2 = perte quadratique
  - Score F1 = 2 × Précision × Rappel / (Précision + Rappel)

</div>

<p class="notebook-reference">Référence : <a href="https://github.com/jsboige/CoursIA/blob/main/MyIA.AI.Notebooks/ML/DataScienceWithAgents/02-ML-Cours/MLC-10-Optimisation-Hyperparametres-Python.ipynb">MLC-10-Optimisation-Hyperparametres-Python.ipynb</a>.</p>

</div>

<div class="fig-band grid" style="right:40px; top:90px; width:576px; height:429px; --fig-h: 429px; gap: 10px;">

<div class="fig-row" style="height: 429px;">
<img src="./images/img_014.png" alt="Précision et rappel : un plan croise les éléments pertinents et les éléments sélectionnés ; le cercle regroupe les vrais positifs, à gauche les faux négatifs, à droite les faux positifs, ailleurs les vrais négatifs ; la précision est la part des éléments sélectionnés qui sont pertinents, le rappel la part des éléments pertinents qui ont été sélectionnés" style="max-width: 236px;">

<img src="./images/img_015.png" alt="Découpage des données : l'ensemble de données se sépare en ensemble de test et ensemble d'entraînement ; l'ensemble d'entraînement se sépare en estimation des paramètres (évaluation sur le test) et en sélection du modèle (validation, puis entraînement et modèle final)" style="max-width: 330px;">

</div>

</div>
---
layout: two-cols-header
---


# Du taux d'erreur à la perte

::left::

- **Perte générale** : elle dépend de la loi de probabilité $P(x,y)$, que l'on ne connaît pas.
- **Perte empirique** : on l'estime donc sur les exemples $E$ ($N$ exemples). Les écarts viennent de l'irréalisabilité, de la variabilité, du bruit et de la complexité.
- **Pénalisation de la complexité**, ou **régularisation** : par exemple la somme des carrés des coefficients ; ou la réduction des dimensions, par sélection d'attributs (élagage du khi-2).
- **Même échelle pour les deux termes** (entropie) : la **longueur de description minimale** (MDL) mesure, en bits, la taille du modèle plus celle des corrections à apporter aux données.

::right::

<div class="loss-stack">

$$\operatorname{PerteGen}_L(h) = \sum_{(x,y)} L\big(y, h(x)\big)\, P(x,y)$$

$$\operatorname{PerteEmp}_{L,E}(h) = \frac{1}{N} \sum_{(x,y) \in E} L\big(y, h(x)\big)$$

$$\hat{h}^* = \operatorname*{argmin}_{h \in \mathcal{H}} \operatorname{PerteEmp}_{L,E}(h)$$

$$\operatorname{Coût}(h) = \operatorname{PerteEmp}(h) + \lambda\, \operatorname{Complexité}(h)$$

$$\hat{h}^* = \operatorname*{argmin}_{h \in \mathcal{H}} \operatorname{Coût}(h)$$

</div>

<style scoped>
:deep(.loss-stack) { margin-top: 30px; font-size: 0.86em; }
:deep(.loss-stack p) { margin: 6px 0; }
</style>

<p class="notebook-reference">Référence : <a href="https://github.com/jsboige/CoursIA/blob/main/MyIA.AI.Notebooks/ML/DataScienceWithAgents/02-ML-Cours/MLC-11-Regularisation-Sparse-LASSO-Python.ipynb">MLC-11-Regularisation-Sparse-LASSO-Python.ipynb</a> (pénalisation de la complexité).</p>


---

# Théorie de l'apprentissage

<div class="fig-col" style="--text-w: 55%;">


- **Apprentissage PAC** (probablement approximativement correct) : combien d'exemples pour qu'un $h$ soit bon ? Cette **complexité d'échantillonnage** croît avec la taille de l'espace d'hypothèses $\mathcal{H}$.
- **Stationnarité** : apprentissage et test suivent la même loi $P(X, Y)$ ; des travaux récents la relâchent.
- **Taux d'erreur** : $\mathrm{error}(h) = \sum_{x,y} L_{0/1}(y, h(x))\,P(x,y)$, que l'on veut sous $\epsilon$.
- **Borne** : un $h$ mauvais survit à $N$ exemples indépendants avec probabilité $\le (1-\epsilon)^N$, d'où $N \ge \frac{1}{\epsilon}\left(\ln\frac{1}{\delta} + \ln\lvert\mathcal{H}\rvert\right)$. Au-delà : dimension VC.
- **Listes de décision** : un arbre à une seule branche de conjonctions ; avec au plus $k$ littéraux, le langage $k$-DL s'apprend aussi bien que les arbres.

</div>

<div class="fig-band stack" style="right:40px; top:90px; width:400px; --fig-h: 67px; gap: 16px;">

<img src="./images/img_018.png" alt="Définition du taux d'erreur comme perte 0/1 espérée" style="--h: 40px;">
<img src="./images/img_019.png" alt="Liste de décision du restaurant : deux tests en cascade" style="--h: 67px;">

<p class="notebook-reference" style="width: 100%;">Référence : <a href="https://github.com/jsboige/CoursIA/blob/main/MyIA.AI.Notebooks/ML/DataScienceWithAgents/02-ML-Cours/MLC-08-Theorie-PAC-Python.ipynb">MLC-08-Theorie-PAC-Python.ipynb</a>.</p>

</div>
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

<p class="notebook-reference">Références : <a href="https://github.com/jsboige/CoursIA/blob/main/MyIA.AI.Notebooks/ML/DataScienceWithAgents/02-ML-Cours/MLC-08b-Theorie-PAC-Lean.ipynb">MLC-08b-Theorie-PAC-Lean.ipynb</a>, <a href="https://github.com/jsboige/CoursIA/blob/main/MyIA.AI.Notebooks/ML/DataScienceWithAgents/02-ML-Cours/MLC-08c-Borne-Temoin-Concentration-Python.ipynb">MLC-08c-Borne-Temoin-Concentration-Python.ipynb</a>, <a href="https://github.com/jsboige/CoursIA/blob/main/MyIA.AI.Notebooks/ML/DataScienceWithAgents/02-ML-Cours/MLC-08d-Novikoff-Convergence-Lean.ipynb">MLC-08d-Novikoff-Convergence-Lean.ipynb</a>.</p>

---

# Méthodes d'ensemble

<div class="fig-col" style="--text-w: 55%;">


<div class="dense-list">

- Jusqu’ici, une seule hypothèse ; l’**apprentissage d’ensemble** en combine plusieurs, peu corrélées : indépendantes, elles se tromperaient rarement ensemble.
- **Forêts aléatoires** : chaque arbre apprend sur une sélection aléatoire des exemples.
- **Boosting** : les exemples portent un poids, d’abord $w_j = 1$, puis augmenté pour ceux que les hypothèses précédentes classent mal ; les $K$ hypothèses sont combinées, pondérées par leur performance.
- **AdaBoost** converge vers un classifieur parfait sur l’entraînement si $K$ est grand, même avec des **souches de décision** (arbres à un seul nœud) ; il approche bien l’apprentissage bayésien.
- **Apprentissage en ligne**, quand les données changent vite : on ajuste au fil des prédictions. La majorité pondérée aléatoire borne le regret face au meilleur expert en pénalisant les mauvais.
- **Mesuré dans MLC-04-Arbres-Forets-Ensembles-Python** (cancer du sein, 569 exemples, partition 70 / 30) : une forêt de 100 arbres obtient **1,000** à l’entraînement et **0,936** au test, contre **0,918** au test pour l’arbre seul sur la même partition.
- **Le raffinement** : le vote améliore le test, mais un score d’entraînement parfait n’efface pas l’écart de généralisation.

</div>

</div>

<div class="fig-band stack" style="right:40px; top:90px; width:400px; --fig-h: 242px; gap: 16px;">

<img src="./images/img_020.png" alt="Pseudocode ADABOOST (AIMA)" style="--h: 242px;">

<p class="notebook-reference" style="width: 100%;">Référence : <a href="https://github.com/jsboige/CoursIA/blob/main/MyIA.AI.Notebooks/ML/DataScienceWithAgents/02-ML-Cours/MLC-04-Arbres-Forets-Ensembles-Python.ipynb">MLC-04-Arbres-Forets-Ensembles-Python.ipynb</a> (arbre seul, forêt aléatoire, même partition).</p>

</div>

<!-- Bagging = echantillons paralleles, Boosting = echantillons séquentiels ponderes -->
---
layout: section
---


# Questions?


---

# Classification linéaire

<div class="fig-col" style="--text-w: 50%;">


- **Classificateur linéaire** ⇔ une seule frontière de décision linéaire : on cherche à « ajuster » la droite qui sépare les classes.
- **Équation** : $\sum_j w_j x_j = \mathbf{w}^\top \mathbf{x} = 0$, où les $w_j$ sont les **poids**. En dimension $N$, la frontière est un hyperplan de dimension $N-1$.
- **Perceptron** : deux classes $\{-1, 1\}$ et un seuil « dur », $h(\mathbf{x}) = \operatorname{sign}(\mathbf{w}^\top \mathbf{x})$ (le biais est le poids $w_0$ d'une entrée $x_0 = 1$).
- **Règle d'apprentissage**, une descente de gradient stochastique : $w_i \gets w_i + \alpha\,\big(y - h_{\mathbf{w}}(\mathbf{x})\big)\,x_i$.
- Elle ne converge pas si les données ne sont pas séparables : on fait alors décroître $\alpha(t)$ avec le temps.
- **Limites** : le seuil dur n'est pas dérivable et ne nuance rien ; le XOR n'est pas séparable.

</div>

<div class="fig-band" style="right:40px; top:90px; width:440px; height:355px; --fig-h: 355px; gap: 16px;">

<img src="./images/svm_lineaire_ours.png" alt="SVM à noyau linéaire sur les demi-lunes (make_moons, 300 points) : nuage à deux classes et droite de décision apprise, accuracy 0,850" style="--h: 355px;">
<!-- provenance : sortie de la cellule index 5 de MyIA.AI.Notebooks/ML/DataScienceWithAgents/02-ML-Cours/MLC-07-Modeles-Non-Parametriques-Python.ipynb (execution_count 3), sha256 c7c9bc6dfe871594a9cde6ee3edbb655070df0a2a6ef9b0cfd4e200ec666e36d ; remplace img_021.png -->

</div>
---


# Régression logistique

- **Adoucir le seuil** : la fonction logistique, ou sigmoïde, $\mathrm{Logistic}(z) = \dfrac{1}{1 + e^{-z}}$.
- **Modèle** : $h_{\mathbf{w}}(\mathbf{x}) = \mathrm{Logistic}(\mathbf{w}\cdot\mathbf{x})$, lue comme la probabilité d'appartenir à la classe 1. Sa dérivée est simple : $g'(z) = g(z)\,\big(1 - g(z)\big)$.
- **Règle d'apprentissage** : on minimise l'erreur quadratique (perte L2) par descente de gradient, $\mathbf{w}_{t+1} = \mathbf{w}_t - \eta\,\nabla E(\mathbf{w}_t)$, soit $w_i \gets w_i + \alpha\,\big(y - h_{\mathbf{w}}(\mathbf{x})\big)\,h_{\mathbf{w}}(\mathbf{x})\big(1 - h_{\mathbf{w}}(\mathbf{x})\big)\,x_i$.
- **Résultats** bien meilleurs qu'avec le seuil dur : frontière lisse, interprétable et rapide à entraîner. C'est la base des classificateurs linéaires modernes.

<img src="./images/img_022.png" alt="Seuil abrupt, sigmoïde, et surface logistique en deux dimensions" style="display:block; margin:4px auto; max-width:100%;" width="540">

<!-- Regression : lineaire = droite, polynomiale = courbe, risque de surapprentissage -->

<p class="notebook-reference">Référence : <a href="https://github.com/jsboige/CoursIA/blob/main/MyIA.AI.Notebooks/ML/DataScienceWithAgents/02-ML-Cours/MLC-03-Regression-lineaire-logistique-Python.ipynb">MLC-03-Regression-lineaire-logistique-Python.ipynb</a>.</p>


---

# Réseau de neurones artificiels

<div class="fig-col" style="--text-w: 300px;">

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

</div>

<div class="fig-band grid" style="right:40px; top:90px; width:576px; height:433px; --fig-h: 433px; gap: 10px;">

<div class="fig-row" style="height: 177px;">
<img src="./images/img_023.png" alt="Neurone artificiel : les entrées pondérées (biais a₀ = −1 et poids W₀ᵢ, Wⱼᵢ) sont sommées, la somme passe par la fonction d'activation g, la sortie aᵢ alimente les liens de sortie" style="max-width: 576px;">

</div>

<div class="fig-row" style="height: 246px;">
<img src="./images/neurone_biologique_fr.png" alt="Schéma d'un neurone biologique : dendrite, noyau, corps cellulaire ou soma, axone, terminaison neuronale et synapses ; l'axone d'une autre cellule forme une synapse sur le corps cellulaire" style="max-width: 576px;">
<!-- provenance : copie de slides/S3-acculturation/images/img_005.png (media du PPTX du deck S3-acculturation) : meme schema du neurone biologique, libelles en francais et sans le pointeur de la souris, sha256 27e0d4d21a260610052dffda19346bb6f2726420e3f8ab48a236a912a591f98a ; remplace img_024.png -->

</div>

</div>
---


# Réseaux de neurones à une couche

- Toutes les unités opèrent séparément
- Pas de poids partagés
- Apprentissage par descente de gradient
- Wj ← Wj + Err g’(in)xj
- Apprend sur des datasets linéairement séparable
- vs Arbre de décision: bon sur majorité, mauvais sur restaurant



<div class="fig-band cols2" style="left:40px; right:40px; top:261px; height:263px; --fig-h: 263px;">

<img src="./images/img_025.png" alt="img_025.png">

<img src="./images/img_026.png" alt="img_026.png">

</div>

<!-- Les deux figures passent en bande absolue (`.fig-band cols2`) : la grille
   `.img-grid` leur donnait une boite a largeur fixe (46 %, plafond 118 px),
   qui letterboxait les images. La bande garde leur rapport naturel et le
   budget de hauteur declare par la diapo. -->



---


# Réseaux feed-forward multi-couches

<div class="fig-col" style="--text-w: 400px;">

- **Structure** : des couches, en général entièrement connectées. Le nombre d'unités cachées se choisit empiriquement.
- **Expressivité** : le réseau réalise une régression non linéaire.
  - Avec **2 couches**, il approche **toute fonction continue**, avec une précision arbitraire : deux seuils opposés donnent une crête.
  - Avec **3 couches**, **toute fonction**, même discontinue : deux crêtes croisées donnent une bosse.
- **Niveaux d'abstraction** : ajouter des couches revient à ajouter des dimensions. La dernière couche est alors semblable à une classification par hyperplan dans l'espace qu'ont construit les couches précédentes.

</div>

<div class="fig-band grid" style="right:40px; top:90px; width:476px; height:413px; --fig-h: 413px; gap: 10px;">

<div class="fig-row" style="height: 305px;">
<img src="./images/img_027.png" alt="Réseau à couches entièrement connectées" style="max-width: 440px;">

</div>

<div class="fig-row" style="height: 98px;">
<img src="./images/img_028.png" alt="Crête obtenue par deux seuils opposés" style="max-width: 152px;">

<img src="./images/img_029.png" alt="Bosse obtenue par deux crêtes croisées" style="max-width: 152px;">

<img src="./images/img_030.png" alt="Classes non séparables dans l'entrée, séparées par un hyperplan après transformation" style="max-width: 152px;">

</div>

</div>
---
layout: two-cols-header
---

# Apprentissage par rétropropagation

::left::

- **Couche de sortie**, comme un perceptron : $w_{j,k} \gets w_{j,k} + \alpha \times a_j \times \Delta_k$, avec $\Delta_k = \mathit{Err}_k \times g'(\mathit{in}_k)$.
- **Couches cachées** : on rétropropage la « cause » de l’erreur, $\Delta_j = g'(\mathit{in}_j) \sum_k w_{j,k} \Delta_k$, puis même mise à jour. C’est la règle de la chaîne appliquée couche par couche.
- Une procédure ad hoc, sans fondement biologique ; elle entraîne pourtant les réseaux multicouches, clé du deep learning.

<p class="notebook-reference">Références : <a href="https://github.com/jsboige/CoursIA/blob/main/MyIA.AI.Notebooks/ML/ApprentissageProfond/DL-01-Retropropagation-Python.ipynb">DL-01-Retropropagation-Python.ipynb</a> (gradients écrits à la main, vérifiés par différences centrales), <a href="https://github.com/jsboige/CoursIA/blob/main/MyIA.AI.Notebooks/ML/DataScienceWithAgents/02-ML-Cours/MLC-02-Descente-de-gradient-Python.ipynb">MLC-02-Descente-de-gradient-Python.ipynb</a> (la mise à jour des poids).</p>

::right::

<div style="font-size:12px; line-height:1.14;">
<pre style="margin:0; padding:4px 10px; font-size:12px; line-height:1.14; font-family:Consolas, 'Cascadia Mono', monospace; white-space:pre; border-left:3px solid #8B1A1A;"><b>fonction</b> BACK-PROP-LEARNING(exemples, réseau)
  retourne un réseau connexionniste
  entrées : exemples, ensemble de couples
            (vecteur d'entrées <i>x</i>, vecteur de sortie <i>y</i>) ;
            réseau, multicouche à <i>L</i> couches,
            poids <i>w</i><sub><i>i,j</i></sub>, fonction d'activation <i>g</i>
  variables locales : Δ, un vecteur d'erreurs
                      indicé par les nœuds du réseau
<b>répéter</b>
  <b>pour chaque</b> poids <i>w</i><sub><i>i,j</i></sub> de réseau <b>faire</b>
    <i>w</i><sub><i>i,j</i></sub> ← un petit nombre aléatoire
  <b>pour chaque</b> exemple (<i>x</i>, <i>y</i>) <b>dans</b> exemples <b>faire</b>
    /* Propager en avant : calcul des sorties */
    <b>pour chaque</b> nœud <i>i</i> de la couche d'entrée <b>faire</b>
      <i>a</i><sub><i>i</i></sub> ← <i>x</i><sub><i>i</i></sub>
    <b>pour</b> <i>ℓ</i> = 2 <b>jusqu'à</b> <i>L</i> <b>faire</b>
      <b>pour chaque</b> nœud <i>j</i> de la couche <i>ℓ</i> <b>faire</b>
        <i>Dans</i><sub><i>j</i></sub> ← Σ<sub><i>i</i></sub> <i>w</i><sub><i>i,j</i></sub> <i>a</i><sub><i>i</i></sub>
        <i>a</i><sub><i>j</i></sub> ← <i>g</i>(<i>Dans</i><sub><i>j</i></sub>)
    /* Deltas en arrière, de la sortie jusqu'à l'entrée */
    <b>pour chaque</b> nœud <i>j</i> de la couche de sortie <b>faire</b>
      Δ[<i>j</i>] ← <i>g</i>'(<i>Dans</i><sub><i>j</i></sub>) × (<i>y</i><sub><i>j</i></sub> − <i>a</i><sub><i>j</i></sub>)
    <b>pour</b> <i>ℓ</i> = <i>L</i> − 1 <b>jusqu'à</b> 1 <b>faire</b>
      <b>pour chaque</b> nœud <i>i</i> de la couche <i>ℓ</i> <b>faire</b>
        Δ[<i>i</i>] ← <i>g</i>'(<i>Dans</i><sub><i>i</i></sub>) Σ<sub><i>j</i></sub> <i>w</i><sub><i>i,j</i></sub> Δ[<i>j</i>]
    /* Actualiser chaque poids à l'aide des deltas */
    <b>pour chaque</b> poids <i>w</i><sub><i>i,j</i></sub> du réseau <b>faire</b>
      <i>w</i><sub><i>i,j</i></sub> ← <i>w</i><sub><i>i,j</i></sub> + α × <i>a</i><sub><i>i</i></sub> × Δ[<i>j</i>]
<b>jusqu'à</b> la satisfaction d'un critère d'arrêt
<b>retourner</b> réseau</pre>
<p style="margin:6px 0 0; font-size:11px; line-height:1.2; font-style:italic; opacity:0.85;">Source : pseudocode AIMA — Russell et Norvig, 3e éd., figure 18.24, p. 734.</p>
</div>

<style scoped>
.notebook-reference a { white-space: nowrap; }
</style>


---


# Mise en œuvre de la rétropropagation

<div class="dense-list">

- **Une époque** : on somme les mises à jour de gradient sur tous les exemples, puis on les applique.
- **Courbe d’apprentissage** (restaurant, 100 exemples) : l’erreur d’entraînement converge exactement vers zéro. La diapositive suivante montre notre propre courbe, sur un autre jeu de données.
- **Points forts** : bons pour les tâches de reconnaissance complexes. **Limites** : convergence parfois lente, minima locaux, surapprentissage, hypothèses assez opaques.
- **Contre le surapprentissage** : éviter trop de paramètres ou d’unités, validation croisée, *optimal brain damage* (proche de l’élagage d’arbre), couches de dropout. À l’inverse, le pavage fait croître le réseau, comme l’apprentissage de listes de décision.
- **Mesuré dans DL-01-Retropropagation-Python** (deux demi-lunes, 600 exemples, 3 000 itérations) : avec des poids initiaux nuls, les gradients de $W_1$ et $W_2$ sont nuls ; la perte reste à **0,6931** ($\ln 2$) et l’accuracy test à **0,500**. Avec l’initialisation de He, la perte descend à **0,1054**.
- **Le raffinement** : la règle de mise à jour ne suffit pas, il faut aussi briser la symétrie. Avec des poids nuls et des ReLU, aucun gradient ne circule : le réseau ne fait pas mieux que le hasard.

</div>

<div class="retro-impl">
<div class="retro-impl-titre"><strong>Notre implémentation</strong> · <code>DL-01-Retropropagation-Python.ipynb</code> → <code>backward()</code></div>
<pre>dZ2 = (fwd["P"] - Y) / n      # softmax + cross-entropy combines
dW2 = fwd["A1"].T @ dZ2
dA1 = dZ2 @ params["W2"].T
dZ1 = dA1 * (fwd["Z1"] &gt; 0)   # ReLU'(z) : 1 si z &gt; 0, sinon 0
dW1 = X.T @ dZ1</pre>
</div>

<p class="notebook-reference">Référence : <a href="https://github.com/jsboige/CoursIA/blob/main/MyIA.AI.Notebooks/ML/ApprentissageProfond/DL-01-Retropropagation-Python.ipynb">DL-01-Retropropagation-Python.ipynb</a> (initialisation nulle contre initialisation de He).</p>

<style>
.retro-impl { margin-top: 8px; background: #0f172a; color: #e2e8f0; border-left: 4px solid #2563EB; border-radius: 6px; padding: 5px 12px 6px; font-size: 13px; line-height: 1.25; }
.retro-impl strong { color: #60a5fa; }
.retro-impl code { color: #93c5fd; background: transparent; border: none; border-radius: 0; padding: 0; font-size: 12.5px; }
.retro-impl pre { margin: 3px 0 0; padding: 0; background: transparent; color: #e2e8f0; font-family: Consolas, 'Cascadia Mono', monospace; font-size: 13px; line-height: 1.22; white-space: pre; border-radius: 0; }
</style>


---


# Courbe d’apprentissage : notre réseau, mesuré dans le carnet

<figure class="m-0">
<img src="./images/learning_curve_ours.png" style="display:block; margin:4px auto 0; max-width:92%;" alt="Sortie du carnet DL-01-Retropropagation-Python. À gauche, la perte d'entraînement (entropie croisée) en fonction du nombre d'itérations : 0,6165 à l'itération 0, 0,1054 à l'itération 3000. À droite, les deux demi-lunes et la frontière de décision apprise qui les sépare, précision test 0,967">
<figcaption class="fig-caption">Sortie de la cellule d’entraînement de <a href="https://github.com/jsboige/CoursIA/blob/main/MyIA.AI.Notebooks/ML/ApprentissageProfond/DL-01-Retropropagation-Python.ipynb">DL-01-Retropropagation-Python.ipynb</a> — deux demi-lunes, 600 exemples (450 pour l’entraînement, 150 pour le test), 3 000 itérations full-batch, taux d’apprentissage 0,1. La figure est produite par le code du dépôt : le lecteur peut la reproduire.</figcaption>
</figure>

<style>
.fig-caption { margin-top: 4px; font-size: 14.5px; line-height: 1.3; color: #334155; text-align: center; }
.fig-caption a { color: #8B1A1A; }
</style>


---


# Apprentissage profond

<div class="fig-col" style="--text-w: 300px;">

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

- **→ fonctionne bien car**
  - le monde est hiérarchique
- Librairies de Deep learning


</div>

</div>

<!-- Architecture NN : entrée → couches cachees (activation ReLU/sigmoid) → sortie -->

<div v-click="3">

<div class="fig-band grid" style="right:40px; top:90px; width:576px; height:434px; --fig-h: 434px; gap: 10px;">

<div class="fig-row" style="height: 240px;">
<img src="./images/img_033.png" alt="img_033.png" style="max-width: 576px;">

</div>

<div class="fig-row" style="height: 62px;">
<img src="./images/img_034.png" alt="img_034.png" style="max-width: 576px;">

</div>

<div class="fig-row" style="height: 112px;">
<img src="./images/img_035.jpg" alt="img_035.jpg" style="max-width: 185px;">
<img src="./images/img_036.png" alt="img_036.png" style="max-width: 185px;">
<img src="./images/img_037.png" alt="img_037.png" style="max-width: 185px;">

</div>

</div>

</div>

<style scoped>
/* La diapo empilait texte + grille de 4 images + une image `img-fit` jusqu'a
   1323 px de haut dans un canvas de 552 : les deux dernieres images tombaient
   sous le champ. `dense-list` n'est definie nulle part dans le theme (classe
   heritee du port Marp), donc le texte gardait sa taille par defaut : le
   texte reste condense. Les figures, elles, passent en bande absolue
   `.fig-band grid` (contrat figure, lot 3) : la grille leur donnait une
   boite a largeur fixe et laissait deux d'entre elles sous le cadre. */
:deep(ul) { font-size: 0.74em; }
:deep(li) { margin: 0; line-height: 1.14; }
</style>
---


# Réseaux Convolués LeNet

<div class="fig-col" style="--text-w: 300px;">

- Fonction d’activation non linéaire:
- Rectified Linear Unit
- Meilleures caractéristiques que Sigmoïde
- Motivation biologique
- Cellules Simple: détection locale
- Complexes: « Pooling »
- Noyaux de convolution
- Appliquées sur  inputs
- Striding → saut d’un masque à l’autre
- Padding → Gestion des bords
- Couches de pooling
- Réduction de définition
- agrégation spatiale
- Architecture globale
- + normalisation
- + mise en série

</div>

<!-- CNN : convolution → feature maps → pooling → couches denses → classification -->
<div class="fig-band grid" style="right:40px; top:90px; width:576px; height:434px; --fig-h: 434px; gap: 10px;">

<div class="fig-row" style="height: 154px;">
<img src="./images/img_038.png" alt="img_038.png" style="max-width: 576px;">

</div>

<div class="fig-row" style="height: 171px;">
<img src="./images/img_039.png" alt="img_039.png" style="max-width: 283px;">
<img src="./images/img_040.png" alt="img_040.png" style="max-width: 283px;">

</div>

<div class="fig-row" style="height: 89px;">
<img src="./images/img_041.png" alt="img_041.png" style="max-width: 576px;">

</div>

</div>

<style scoped>
/* 16 puces puis quatre images empilees en flux vertical (chacune a sa taille
   naturelle, le `max-width` inline ne borne que la largeur) : la diapo montait
   a 1239 px. Le texte reste condense ; les quatre figures passent en bande
   absolue `.fig-band grid` (contrat figure, lot 3), en trois rangees. */
:deep(ul) { font-size: 0.72em; }
:deep(li) { margin: 0; line-height: 1.12; }
:deep(.slidev-layout) { padding-top: 24px; padding-bottom: 16px; }
</style>
---


# Auto-encodeurs

<div class="fig-col" style="--text-w: 460px;">

- **Auto-encodeur** : reconstruire le signal d'entrée à travers un goulot, $X \to z \to X'$ ; $z$ est une **représentation latente** de dimension réduite.
  - Son espace latent n'est pas régulier : risque de sur-apprentissage, faibles capacités génératives.
- **Auto-encodeur variationnel (VAE)** : viser de bonnes capacités génératives.
  - L'encodeur produit une loi $\mathcal{N}(\mu_x, \sigma_x)$ plutôt qu'un point.
  - Une divergence KL vers $\mathcal{N}(0, I)$ régularise l'espace latent (continuité, complétude) : on peut s'y déplacer par gradient.
  - Perte : $\lVert x - \hat{x} \rVert^2 + \mathrm{KL}\big[\mathcal{N}(\mu_x, \sigma_x), \mathcal{N}(0, I)\big]$.
- **Dérivation** : $p(z \mid x)$ est intraitable ; l'inférence variationnelle l'approche par $q_x(z) = \mathcal{N}(g(x), h(x))$.
  - L'échantillonnage bloque la descente de gradient : on **reparamétrise**, $z = \sigma_x \zeta + \mu_x$ avec $\zeta \sim \mathcal{N}(0, I)$.

</div>

<div class="fig-band grid" style="right:40px; top:90px; width:416px; height:421px; --fig-h: 421px; gap: 10px;">

<div class="fig-row" style="height: 98px;">
<img src="./images/img_042.png" alt="Auto-encodeur : encodeur, code z, décodeur" style="max-width: 132px;">

<img src="./images/img_043.png" alt="VAE : encodeur vers une loi normale, échantillonnage, décodeur" style="max-width: 132px;">

<img src="./images/img_044.png" alt="Espace latent régularisé : groupes continus" style="max-width: 132px;">

</div>

<div class="fig-row" style="height: 41px;">
<img src="./images/img_045.png" alt="Règle de Bayes pour p(z|x)" style="max-width: 203px;">

<img src="./images/img_046.png" alt="Reparamétrisation dans le VAE" style="max-width: 203px;">

</div>

<div class="fig-row" style="height: 262px;">
<img src="./images/img_047.png" alt="Perte du VAE après reparamétrisation" style="max-width: 416px;">

</div>

</div>
---


# Réseaux résiduels (ResNets)

Pourquoi ajouter des couches peut-il rendre un réseau plus difficile à entraîner ?

<div v-click="1" class="resnet-frame"><div><h2>Apprendre une correction</h2><p>Une couche supplémentaire pourrait en principe recopier son entrée. Rien ne garantit que l’optimisation trouvera cette identité. Sur le schéma de droite, les classes de fonctions sont emboîtées : ajouter un bloc capable de recopier son entrée permet de conserver les solutions déjà représentables. Cela ne garantit pas que l’entraînement les trouvera.</p></div><LearningFigure file="img_048.png" alt="À gauche, classes de fonctions décalées ; à droite, classes emboîtées face à une cible étoilée" /></div>

<div v-click="2" class="resnet-frame"><div><h2>Suivre les deux chemins</h2><p>À l’addition, on obtient <strong>x + F(x)</strong>. Si la correction F est nulle, l’entrée est transmise intacte. Quand les dimensions changent, une convolution 1 × 1 adapte le raccourci.</p></div><LearningFigure file="img_049.png" alt="Blocs résiduels avec raccourci identité ou projection 1 × 1" /></div>

<style scoped>
.resnet-frame { display:grid; grid-template-columns:minmax(0, 1fr) minmax(0, 46%); align-items:center; gap:24px; margin-bottom:4px; font-size:17px; line-height:1.25; }
    /* la premiere etape porte un schema large (1584 px) : colonne elargie a 58 % */
    .resnet-frame:nth-of-type(1) { grid-template-columns:minmax(0, 1fr) minmax(0, 58%); }
    .resnet-frame:nth-of-type(2) img { max-height:186px; }
.resnet-frame h2, .resnet-frame p { margin:3px 0; }
.resnet-frame img { width:auto; max-width:100%; max-height:200px; margin:auto; object-fit:contain; }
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
.architecture-pair img { display:block; width:100%; height:145px; object-fit:contain; }
    .architecture-pair:nth-of-type(2) img { height:155px; }
.architecture-pair figcaption { margin-top:4px; font-size:17px; line-height:1.25; }
</style>


---


# Réseaux antagonistes génératifs (GANs)

<div class="fig-col" style="--text-w: 300px;">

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

</div>

<div class="fig-band grid" style="right:40px; top:90px; width:576px; height:300px; --fig-h: 300px; gap: 10px;">

<div class="fig-row" style="height: 300px;">
<img src="./images/img_054.png" alt="img_054.png" style="max-width: 576px;">

</div>

</div>
---


# Réseaux récurrents - RNNs

<div class="fig-col" style="--text-w: 300px;">

<div class="dense-list">

- Réseaux récurrents
- Pensées persistantes → Connexions réentrantes
- Peuvent être vus « dépliés »
- Objectif= mémoire à court terme
- Dans les signaux séquentiels
- Ex: « Il y a des nuages dans le ???? »
- Réseaux LSTM
- MAJ d’un état de cellule
- Des portes (σ) contrôlent les MAJ
- Opérations simples
- Passe ou pas / Ajout du signal / Activation → tanh
- Ex. Sujet de la phrase
</div>

</div>

<div class="fig-band grid" style="right:40px; top:90px; width:576px; height:434px; --fig-h: 434px; gap: 10px;">

<div class="fig-row" style="height: 116px;">
<img src="./images/img_055.png" alt="img_055.png" style="max-width: 576px;">

</div>

<div class="fig-row" style="height: 159px;">
<img src="./images/img_056.png" alt="img_056.png" style="max-width: 576px;">

</div>

<div class="fig-row" style="height: 139px;">
<img src="./images/img_057.png" alt="img_057.png" style="max-width: 283px;">
<img src="./images/img_058.png" alt="img_058.png" style="max-width: 283px;">

</div>

</div>

<style scoped>
/* 24 puces puis SEPT images empilees en flux vertical : la diapo montait a
   1794 px, soit trois canvas. `dense-list` ne condensait rien (classe heritee
   du port Marp, definie depuis dans styles/index.css) : le texte garde sa
   densite propre ; les quatre figures passent en bande absolue
   `.fig-band grid` (contrat figure, lot 3), en trois rangees. */
:deep(ul) { font-size: 0.64em; }
:deep(li) { margin: 0; line-height: 1.08; }
:deep(.slidev-layout) { padding-top: 22px; padding-bottom: 14px; }
</style>
---


# Réseaux récurrents - portes et variantes

<div class="fig-col" style="--text-w: 300px;">

<div class="dense-list">

- Porte 1: On oublie le précédent
- Porte 2: On MAJ le sujet courant
- Porte 3: On le passe en sortie pour le verbe
- Variante : Gated Recurrent Unit
- Simplification des portes
- RNNs profonds
- Interactions Observation / états latents
- + d’expressivité → Ajout de couches
- Réseaux bidirectionnels
- J’ai ___ faim, je pourrais manger un bœuf.
- But= tirer profit du futur
</div>

</div>

<div class="fig-band grid" style="right:40px; top:90px; width:576px; height:434px; --fig-h: 434px; gap: 10px;">

<div class="fig-row" style="height: 134px;">
<img src="./images/img_059.png" alt="img_059.png" style="max-width: 576px;">

</div>

<div class="fig-row" style="height: 290px;">
<img src="./images/img_060.png" alt="img_060.png" style="max-width: 283px;">
<img src="./images/img_061.png" alt="img_061.png" style="max-width: 283px;">

</div>

</div>

<style scoped>
/* Suite de la diapo precedente, scindee : 24 puces et SEPT images ne
   tenaient pas dans un canvas de 552 px (mesure 1794 px avant correction).
   Les trois figures passent en bande absolue `.fig-band grid` (contrat
   figure, lot 3), en deux rangees. */
:deep(ul) { font-size: 0.8em; }
:deep(li) { margin: 0; line-height: 1.18; }
</style>
---
layout: default
---

# Mécanisme d’attention

De quelle information a-t-on besoin pour produire **ce mot-ci** ?

<div v-click="1" class="attn-pair"><section><h2>Décrire une image</h2><LearningFigure file="img_062.png" alt="Zone du frisbee mise en évidence dans la photo" /><p>Pour écrire « frisbee », la région du disque est plus utile que le reste du parc.</p></section><section><h2>Traduire une phrase</h2><LearningFigure file="img_063.jpg" alt="Poids des mots anglais pour chaque mot français" /><p>Pour chaque mot français, le décodeur peut pondérer différemment les mots anglais. L’alignement n’a pas à suivre l’ordre de la phrase.</p></section></div>

<div v-click="2" class="attn-pair"><section><h2>Encoder la source</h2><LearningFigure file="img_066.png" alt="Chaîne récurrente encodeur-décodeur pour la traduction" /><p>Dans le modèle récurrent de base, un état final doit résumer toute la source.</p></section><section><h2>Relire à chaque sortie</h2><LearningFigure file="img_067.png" alt="Le décodeur reçoit un contexte à chaque pas" /><p>Avec attention, le décodeur reçoit aussi un contexte propre au mot en cours. Il n’est plus limité au seul résumé final.</p></section></div>

<style scoped>
.attn-pair { display:grid; grid-template-columns:repeat(2, minmax(0, 1fr)); gap:16px; margin-bottom:0px; }
.attn-pair h2, .attn-pair p { margin:3px 0; font-size:16px; line-height:1.2; }
    .attn-pair p { font-size:15px; line-height:1.15; }
.attn-pair img { width:auto; max-width:100%; max-height:126px; margin:auto; }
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
.attn-pair section { display:grid; grid-template-columns:minmax(0, 1fr) minmax(0, 55%); column-gap:10px; align-items:center; }
.attn-pair h2 { grid-column:1 / -1; font-size:17px; margin:3px 0; }
.attn-pair img { grid-column:2; grid-row:2; width:auto; max-width:100%; max-height:170px; margin:auto; object-fit:contain; }
.attn-pair p { grid-column:1; grid-row:2; margin:0; font-size:15px; line-height:1.2; }
</style>

<p class="attn-references">Pour approfondir : 3Blue1Brown (Attention, Transformers) et LLM Visualization.</p>

<style scoped>
.attn-references { margin-top:8px; font-size:13px; }
</style>


---

# Modèles multimodaux

<div class="fig-col" style="--text-w: 50%;">


- **Combiner plusieurs modalités** : texte et image, mais aussi 3D ou audio. Il faut des jeux de données qui fournissent ces combinaisons, par exemple des images légendées.
- **Un encodeur par modalité** : chacun projette sa modalité dans un espace de plongement commun.
- **Entraînement** : on rapproche les plongements des paires associées (une image et sa légende) et l'on éloigne les autres ; c'est l'apprentissage contrastif de CLIP.
- Les encodeurs obtenus sont **réutilisables**, par exemple pour conditionner par du texte un modèle de diffusion (slide suivante).

<p class="notebook-reference">Référence : <a href="https://github.com/jsboige/CoursIA/blob/main/MyIA.AI.Notebooks/ML/ApprentissageProfond/DL-08-Representations-Contrastives-Python.ipynb">DL-08-Representations-Contrastives-Python.ipynb</a> (apprentissage contrastif).</p>

</div>

<div class="fig-band stack" style="right:40px; top:90px; width:440px; height:362px; --fig-h: 193px; gap: 16px;">

<img src="./images/img_070.png" alt="Images et légendes associées, exemples d'un jeu de données multimodal" style="--h: 153px;">
<img src="./images/img_071.png" alt="CLIP : encodeurs d'image et de texte, comparaison des plongements, mise à jour" style="--h: 193px;">

</div>
---

# Modèles de diffusion

<div class="fig-col" style="--text-w: 50%;">


- **Diffusion simple**, un modèle bayésien :
  - on ajoute pas à pas un bruit gaussien, $q(x_t \mid x_{t-1}) = \mathcal{N}\big(x_t ; \sqrt{1-\beta_t}\, x_{t-1}, \beta_t I\big)$, selon un calendrier $\beta_t$ de variance ;
  - on apprend l'approximation inverse, $p_\theta(x_{t-1} \mid x_t) = \mathcal{N}\big(x_{t-1} ; \mu_\theta(x_t, t), \Sigma_\theta(x_t, t)\big)$, par un prédicteur du bruit conditionné par le niveau de bruit (des travaux récents montrent que ce conditionnement n'est pas toujours nécessaire) ; comme pour le VAE, la perte est une divergence KL ;
  - le réseau est un auto-encodeur U-Net à blocs ResNet, avec des blocs d'attention et un encodage positionnel de $t$.
- **Modèles de diffusion latents** (Stable Diffusion) : un encodeur de texte (CLIP) ; un débruiteur U-Net, avec son ordonnanceur, qui travaille dans un espace latent ; un VAE qui encode vers cet espace et en décode ; le texte conditionne le débruiteur par attention croisée.

<p class="notebook-reference">Références : <a href="https://github.com/jsboige/CoursIA/blob/main/MyIA.AI.Notebooks/ML/ApprentissageProfond/DL-06c-Modeles-Generatifs-Diffusion-from-scratch-Python.ipynb">DL-06c-Modeles-Generatifs-Diffusion-from-scratch-Python.ipynb</a> (DDPM), <a href="https://github.com/jsboige/CoursIA/blob/main/MyIA.AI.Notebooks/ML/ApprentissageProfond/DL-10-Modeles-Generatifs-Diffusion-SOTA-Python.ipynb">DL-10-Modeles-Generatifs-Diffusion-SOTA-Python.ipynb</a>.</p>

</div>

<div class="fig-band stack" style="right:40px; top:90px; width:440px; height:430px; --fig-h: 168px; gap: 10px;">

<img src="./images/img_072.png" alt="Chaîne de diffusion : bruitage q et débruitage appris p" style="--h: 74px;">
<img src="./images/img_073.png" alt="Stable Diffusion : encodeur de texte, créateur d'information d'image, décodeur" style="--h: 168px;">
<img src="./images/img_074.png" alt="Diffusion latente : espace latent, U-Net débruiteur, conditionnement par attention croisée" style="--h: 168px;">

</div>

<style scoped>
:deep(ul) { font-size: 0.86em; }
:deep(ul ul) { font-size: 1em; }
</style>
---


# Réseaux de neurones de graphes

<div class="fig-col" style="--text-w: 540px;">

- **Graphe** $G = (V, E)$ : le GNN opère sur sa structure, par exemple pour classer les nœuds ($\mathbf{x}_v \to t_v$).
- Chaque nœud $v$ porte des caractéristiques $\mathbf{x}_v$ et un **plongement** $\mathbf{h}_v$, calculé en agrégeant ses voisins. L'agrégation itérée est une contraction : elle converge vers un point fixe (théorème de Banach). La sortie $\mathbf{o}_v$ dépend de $\mathbf{h}_v$ et de $\mathbf{x}_v$ ; la perte s'optimise par descente de gradient.
- **Variantes** :
  - abandonner le point fixe pour des couches distinctes, plus flexibles (MLP) ;
  - **DeepWalk** apprend le plongement : des marches aléatoires traitées comme des phrases (skip-grams, comme Word2Vec), avec un softmax hiérarchique ;
  - **GraphSAGE** : DeepWalk ne s'adapte pas aux nœuds nouveaux, d'où l'agrégation du voisinage (moyenne, max-pooling).
- **Bibliothèques** : PyTorch Geometric, Deep Graph Library, tf_geometric.

<div class="gnn-formulas">

$$\mathbf{h}_v = f\big(\mathbf{x}_v, \mathbf{x}_{co[v]}, \mathbf{h}_{ne[v]}, \mathbf{x}_{ne[v]}\big) \qquad \mathbf{o}_v = g(\mathbf{h}_v, \mathbf{x}_v)$$

$$\mathbf{H}^{t+1} = F(\mathbf{H}^t, \mathbf{X}) \qquad \mathit{loss} = \sum_{i=1}^{p} (\mathbf{t}_i - \mathbf{o}_i)$$

</div>

</div>

<div class="fig-band grid" style="right:40px; top:90px; width:336px; height:397px; --fig-h: 397px; gap: 10px;">

<div class="fig-row" style="height: 329px;">
<img src="./images/img_083.png" alt="Passage de messages : chaque nœud agrège les messages de ses voisins" style="max-width: 295px;">

</div>

<div class="fig-row" style="height: 58px;">
<img src="./images/img_081.png" alt="Pseudocode de GraphSAGE : agrégation puis concaténation, couche par couche" style="max-width: 163px;">

<img src="./images/img_080.png" alt="Plongements de nœuds appris, projetés en deux dimensions" style="max-width: 163px;">

</div>

</div>

<style scoped>
:deep(ul) { font-size: 0.86em; }
:deep(ul ul) { font-size: 1em; }
:deep(.gnn-formulas) { font-size: 0.74em; margin-top: 6px; }
:deep(.gnn-formulas p) { margin: 2px 0; }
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

- **Arbres de décision et réseaux de neurones** relèvent de l’apprentissage fondé sur un *modèle*
  - on prend les instances d’entraînement et on s’en sert pour construire un *modèle* de la correspondance entrées → sorties
  - ce modèle (par ex. un arbre de décision) sert à faire des prédictions sur de nouvelles instances (test)
- **Autre option : l’apprentissage fondé sur les *instances***
  - sauvegarder toutes les instances (ou un sous-ensemble)
  - devant une instance de test, utiliser certaines des instances mémorisées pour faire une prédiction
- **Méthodes fondées sur les instances :**
  - plus proche voisin et ses variantes
  - machines à vecteurs de support (SVM)


---


# Plus proche voisin

- **Plus proche voisin simple :**
  - sauvegarder toutes les instances d’entraînement $X_i = (C_i, F_i)$ dans $T$
  - étant donnée une nouvelle instance de test $Y$, trouver l’instance $X_j$ qui est la plus proche de $Y$
  - prédire la classe $C_j$
- **Qu’est-ce que « proche » veut dire ?**
  - en pratique : distance euclidienne dans l’espace des caractéristiques
    - = distance de Minkowski $L_p$ avec $p = 2$
  - alternatives :
    - distance de Manhattan ;
    - Hamming (booléen) → nombre de caractéristiques différentes ;
    - ou toute autre métrique sophistiquée :
      - la normalisation peut être importante (moyenne et écart type — l’échelle a un impact) ;
      - on peut inventer ce que l’on veut, tant que l’inégalité triangulaire est respectée (ex. : Mahalanobis, covariance entre dimensions)


---
layout: two-cols-header
---

# Plus proche voisin, exemple : dehors (+) ou dedans (−) ?

::left::

<div class="knn-plot">
<svg viewBox="0 0 440 352" role="img" aria-label="Nuage de points : humidité en fonction de la température ; exemples + dehors, − dedans, et sept journées ? à classer" style="display:block; width:100%; max-width:438px; height:auto; margin:0 auto;">
  <rect x="50" y="10" width="374" height="302" rx="8" fill="#F1F5F9" />
  <line x1="60" y1="300" x2="414" y2="300" stroke="#334155" stroke-width="2" />
  <line x1="60" y1="300" x2="60" y2="16" stroke="#334155" stroke-width="2" />
  <text x="60" y="324" text-anchor="middle">0</text>
  <text x="394.5" y="324" text-anchor="middle">100</text>
  <text x="52" y="32" text-anchor="end">100</text>
  <text x="52" y="304" text-anchor="end">0</text>
  <text class="knn-axis-title" x="227" y="347" text-anchor="middle">Température</text>
  <text class="knn-axis-title" transform="translate(21 170) rotate(-90)" text-anchor="middle">Humidité</text>
  <defs>
    <g id="knn-plus"><path d="M-7 0 H7 M0 -7 V7" stroke="#F1F5F9" stroke-width="7" stroke-linecap="round" fill="none" /><path d="M-7 0 H7 M0 -7 V7" stroke="#b45309" stroke-width="3.2" stroke-linecap="round" fill="none" /></g>
    <g id="knn-moins"><path d="M-6 0 H6" stroke="#F1F5F9" stroke-width="7" stroke-linecap="round" fill="none" /><path d="M-6 0 H6" stroke="#1e3a8a" stroke-width="3.2" stroke-linecap="round" fill="none" /></g>
  </defs>
  <use href="#knn-plus" x="185.7" y="277.5" />
  <use href="#knn-plus" x="258.3" y="237.9" />
  <use href="#knn-plus" x="238.5" y="178.5" />
  <use href="#knn-plus" x="330.9" y="257.7" />
  <use href="#knn-plus" x="132.9" y="231.3" />
  <use href="#knn-plus" x="113.1" y="290.7" />
  <use href="#knn-plus" x="337.5" y="46.5" />
  <use href="#knn-moins" x="104.1" y="59.7" />
  <use href="#knn-moins" x="242.7" y="46.5" />
  <use href="#knn-moins" x="381.3" y="72.9" />
  <use href="#knn-moins" x="374.7" y="231.3" />
  <use href="#knn-moins" x="407.6" y="297.3" />
  <use href="#knn-moins" x="163.5" y="237.9" />
  <use href="#knn-moins" x="170" y="171.9" />
  <use href="#knn-moins" x="104.1" y="231.3" />
  <use href="#knn-moins" x="97.5" y="198.3" />
  <text class="knn-q" x="309.6" y="230.6" text-anchor="middle">?</text>
  <text class="knn-q" x="335.9" y="92" text-anchor="middle">?</text>
  <text class="knn-q" x="197.3" y="223.9" text-anchor="middle">?</text>
  <text class="knn-q" x="401.9" y="191" text-anchor="middle">?</text>
  <text class="knn-q" x="144.5" y="283.9" text-anchor="middle">?</text>
  <text class="knn-q" x="118.1" y="191" text-anchor="middle">?</text>
  <text class="knn-q" x="210.6" y="52.4" text-anchor="middle">?</text>
</svg>
</div>

::right::

- **+ dehors, − dedans** : chaque point est une journée d'entraînement, décrite par deux attributs, l'humidité (vertical) et la température (horizontal).
- **?** : sept journées sans étiquette, à classer par leur voisin le plus proche.
- **Données bruitées** : des points de classes opposées se côtoient un peu partout dans le plan.
- **Non linéairement séparables** : aucune droite ne sépare les + des −.
- **Règle** : pour une journée « ? », on prend la classe de l'exemple d'entraînement le plus proche dans le plan.

<style>
.knn-plot text { font-size: 16px; fill: #0f172a; }
.knn-plot .knn-axis-title { font-size: 18px; }
.knn-plot .knn-q { font-size: 27px; font-weight: 700; fill: #7b2d8e; }
</style>


---

# K plus proches voisins

<div class="fig-col" style="--text-w: 50%;">


- **Données bruitées** : on généralise aux $k$ plus proches voisins. On cherche les $k$ exemples d'entraînement les plus proches de $Y$, et l'on prédit sa classe par vote majoritaire, ou mieux, par un vote pondéré par la distance.
- **Choisir $k$** : impair, pour éviter les égalités ; trop petit, le modèle surapprend ; trop grand, il sous-apprend.
- **Limite : la malédiction de la dimension.** En grande dimension, les voisins ne sont plus proches du tout.
- **Vitesse** : les arbres k-d accélèrent la recherche, jusqu'à la dimension 10 environ avec des milliers d'exemples, ou 20 avec des millions. Au-delà, le hachage sensible à la localité (LSH) projette les données au hasard.
- **Régression par les $k$ plus proches voisins** : relier deux voisins ne suffit pas ; on fait mieux en moyennant ou en régressant sur $k$ voisins, et mieux encore en pondérant les voisins par un noyau, idée reprise par les SVM.

</div>

<div class="fig-band stack" style="right:40px; top:90px; width:440px; height:430px; --fig-h: 253px; gap: 16px;">

<img src="./images/img_085.png" alt="Quatre régressions non paramétriques : relier les points, moyenne et régression sur k voisins, régression pondérée localement" style="--h: 253px;">
<img src="./images/img_084.png" alt="Noyau quadratique de pondération des voisins" style="--h: 161px;">

</div>

<style scoped>
:deep(ul), :deep(ol) { font-size: 0.84em; }
</style>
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

<div class="svm-steps">

- **Astuce 1** : Identifier les points les plus proches du plan de séparation optimal (les « vecteurs supports ») et travailler directement à partir de ces instances.

<div v-click="2">

- **Astuce 2** : Formuler comme un problème d'optimisation quadratique et utiliser les techniques de programmation quadratique.
</div>

<div v-click="3">

- **Astuce 3** (le « kernel trick ») :
  - Au lieu d'utiliser directement les caractéristiques, représenter les données dans un espace de grande dimension construit à partir de fonctions de base (combinaisons polynomiales et gaussiennes des caractéristiques d'origine).
  - Trouver un hyperplan séparateur / SVM dans cet espace de grande dimension.
  - Résultat : un classifieur non linéaire !

<!-- SVM : hyperplan optimal, vecteurs supports sur la marge maximale -->

<img src="./images/kernel_trick_ours.png" alt="Le kernel trick mesuré sur les demi-lunes : à gauche le SVM à noyau linéaire (frontière droite, accuracy 0,850), à droite le SVM à noyau RBF (frontière courbe, accuracy 0,897, vecteurs supports entourés en vert)" class="svm-fig">

<p class="notebook-reference">Mesuré dans <a href="https://github.com/jsboige/CoursIA/blob/main/MyIA.AI.Notebooks/ML/DataScienceWithAgents/02-ML-Cours/MLC-07-Modeles-Non-Parametriques-Python.ipynb">MLC-07-Modeles-Non-Parametriques-Python.ipynb</a> (noyau linéaire contre RBF).</p>
<!-- provenance : sortie de la cellule index 7 de MyIA.AI.Notebooks/ML/DataScienceWithAgents/02-ML-Cours/MLC-07-Modeles-Non-Parametriques-Python.ipynb (execution_count 4), sha256 1573e27fb08e480c31dd559fd23b0f0f0713d9513646c190863cd91dbb1c1c9a ; remplace img_086.png -->
</div>

</div>

<style scoped>
/* La figure porte deux panneaux : elle garde la largeur que le texte libere. */
:deep(.svm-steps) { font-size: 0.86em; }
:deep(.svm-steps .svm-fig) { display: block; margin: 4px auto 0; width: 515px; max-width: 100%; }
</style>

---


# Noyaux SVM — Fonctions de Base

Pour les données **non linéairement séparables**, le **kernel trick** projette implicitement dans un espace de grande dimension :

| Noyau | Formule $K(x, z)$ | Usage |
|-------|-----------------|-------|
| **Polynomial** | $(x \cdot z + c)^d$ | Frontières polynomiales |
| **RBF (Gaussien)** | $\exp\left(-\lVert x - z \rVert^2 / 2\sigma^2\right)$ | Classification généraliste |
| **Sigmoïde** | $\tanh(\alpha\, x \cdot z + c)$ | Analogue réseau de neurones |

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
layout: two-cols-header
---

# Apprentissage et logique

::left::

<div class="fol73">

- **Jusque-là** : fonction (entrée) → sorties
  - exploration dans l’espace d’hypothèses
- **Ici** : utilisation de la connaissance a priori
  - = théories FOL et ontologies
  - hypothèses, exemples, classes = base de connaissances
    - Ex restaurant, définition extensive : $\forall r\; \mathit{WillWait}(r) \Leftrightarrow \mathit{Patrons}(r,\mathit{Some}) \vee \mathit{Patrons}(r,\mathit{Full}) \wedge \mathit{Hungry}(r) \wedge \mathit{Type}(r,\mathit{French}) \vee \mathit{Patrons}(r,\mathit{Full}) \wedge \mathit{Hungry}(r) \wedge \mathit{Type}(r,\mathit{Thai}) \ldots$
  - Pb : faux positifs / négatifs → incohérences
    - possibilité = apprentissage par élimination d’hypothèses
    - mais complexe → méthodes plus économiques
- **Exploration de la meilleure hypothèse courante**
  - idée = maintenir une hypothèse unique ajustée
  - ajouts = généralisation
    - relâcher des conditions ou ajouter des disjonctions
  - suppression = spécialisation
    - ajouter des conditions ou supprimer des disjonctions
  - Pb : vérification répétée des exemples, et espace à explorer (retour arrière)

</div>

::right::

<div style="font-size:12px; line-height:1.16;">
<pre style="margin:0; padding:4px 10px; font-size:12px; line-height:1.16; font-family:Consolas, 'Cascadia Mono', monospace; white-space:pre; border-left:3px solid #8B1A1A;"><b>fonction</b> CURRENT-BEST-LEARNING(exemples, <i>h</i>)
  retourne une hypothèse ou ÉCHEC
  <b>si</b> exemples est vide <b>alors retourner</b> <i>h</i>
  <i>e</i> ← PREMIER(exemples)
  <b>si</b> <i>e</i> est cohérent avec <i>h</i> <b>alors</b>
    <b>retourner</b> CURRENT-BEST-LEARNING(RESTE(exemples), <i>h</i>)
  <b>sinon si</b> <i>e</i> est un faux positif pour <i>h</i> <b>alors</b>
    <b>∀</b> <i>h'</i> ∈ spécialisations(<i>h</i>) cohérente avec les exemples déjà vus <b>faire</b>
      <i>h''</i> ← CURRENT-BEST-LEARNING(RESTE(exemples), <i>h'</i>)
      <b>si</b> <i>h''</i> ≠ ÉCHEC <b>alors retourner</b> <i>h''</i>
  <b>sinon si</b> <i>e</i> est un faux négatif pour <i>h</i> <b>alors</b>
    <b>∀</b> <i>h'</i> ∈ généralisations(<i>h</i>) cohérente avec les exemples déjà vus <b>faire</b>
      <i>h''</i> ← CURRENT-BEST-LEARNING(RESTE(exemples), <i>h'</i>)
      <b>si</b> <i>h''</i> ≠ ÉCHEC <b>alors retourner</b> <i>h''</i>
  <b>retourner</b> ÉCHEC</pre>
<p style="margin:6px 0 0; font-size:11px; line-height:1.2; font-style:italic; opacity:0.85;">Source : pseudocode AIMA — Russell et Norvig, 3e éd., figure 19.2, p. 771.</p>
</div>

<style>
.fol73 { font-size: 0.88em; }
.fol73 ul > li { line-height: 1.20; margin: 0.05em 0; }
</style>
---

# Exploration à moindre engagement

<div class="fig-col" style="--text-w: 50%;">


- **Principe d'élimination**, incrémental : on part de la disjonction des hypothèses $h_1 \lor h_2 \lor \dots \lor h_n$ et l'on **élimine** les mauvais candidats ; ce qui reste forme l'**espace des versions**.
- **Problème : sa taille.** L'espace étant partiellement ordonné, on n'en garde que les deux bornes : $S$, la plus spécifique, et $G$, la plus générale.
- **Apprentissage des bornes** (*version space learning*) : on démarre avec $S = \lbrace \mathit{False} \rbrace$ et $G = \lbrace \mathit{True} \rbrace$. Chaque exemple, faux positif ou faux négatif, resserre $G$ ou $S$ ; il reste zéro, une ou plusieurs hypothèses.
- **Limites** : le bruit fait s'effondrer l'espace (plus aucune hypothèse) ; avec des disjonctions illimitées, la cardinalité explose. On restreint donc les disjonctions, par exemple par une hiérarchie de généralisation :
  $\mathit{WaitEstimate}(x, 30\text{–}60) \lor \mathit{WaitEstimate}(x, {>}60) \Leftrightarrow \mathit{LongWait}(x)$.

</div>

<div class="fig-band stack" style="right:40px; top:90px; width:440px; height:395px; --fig-h: 201px; gap: 16px;">

<img src="./images/img_089.png" alt="Espace des versions : bornes S et G, exemples positifs et négatifs" style="--h: 201px;">
<img src="./images/img_088.png" alt="Pseudocode VERSION-SPACE-LEARNING et VERSION-SPACE-UPDATE" style="--h: 178px;">

</div>

<style scoped>
:deep(ul), :deep(ol) { font-size: 0.86em; }
:deep(li .katex) { font-size: 1em; }
</style>
---


# Apprentissage et connaissance

- **Relation en hypothèses et exemples :**
  - $\text{Hypothèses} \land \text{Descriptions} \models \text{Classifications}$
  - rasoir d’Occam → écarter l’énumération
- **Comment tirer parti de l’expérience ?**
  - parfois 1 exemple suffit (ex. : brochette)
    - apprentissage par l’explication (EBL) : $\text{Hypothèse} \land \text{Descriptions} \models \text{Classifications}$, $\text{Contexte} \models \text{Hypothèse}$
  - connaissance sémantique (ex. : la langue du pays est attendue, la densité est constante, pas le poids, etc.)
    - apprentissage par la pertinence (RBL) : $\text{Hypothèse} \land \text{Descriptions} \models \text{Classifications}$, $\text{Contexte} \land \text{Descriptions} \land \text{Classifications} \models \text{Hypothèse}$
  - apprentissage d’un diagnostic
    - → apprentissage inductif à base de connaissances (KBIL) : $\text{Contexte} \land \text{Hypothèse} \land \text{Descriptions} \models \text{Classifications}$
    - programmation logique inductive (taille de l’espace d’hypothèses réduite) + hypothèses en FOL


---

# Apprentissage par explication (EBL)

<div class="fig-col" style="--text-w: 50%;">


- **Principe** : $\text{Hypothèse} \land \text{Descriptions} \models \text{Classifications}$, et $\text{Contexte} \models \text{Hypothèse}$. Extraire des règles de l'observation va plus loin que la mémoïsation. Exemples : $\text{Inconnue}(u) \Rightarrow \text{Dérivée}(u^2, u) = 2u$ ; simplifier $1 \times (0 + X)$.
- **Extraire une règle générale d'un exemple** :
  1. expliquer l'exemple par inférence depuis la base de connaissances, par exemple en chaînage arrière ;
  2. construire en parallèle un arbre généralisé, au but variabilisé ;
  3. en tirer une règle allant des feuilles au but ;
  4. supprimer les conditions tautologiques ou inutiles.
- **Efficacité** : élaguer les branches donne des règles plus générales. Mais chaque règle ajoutée augmente le facteur de branchement $b$ : les gains doivent compenser. Le critère est l'**opérationnalité** de chaque sous-but : $\text{Primitive}$ est opérationnel, $\text{Simplifier}(x+z, w)$ ne l'est pas. C'est un compromis avec la généralité, qui s'évalue mathématiquement (difficile) ou empiriquement (plus simple).
- EBL vise l'efficacité d'une base de connaissances, comme la mémoïsation ; il suppose une distribution stationnaire, comme le cadre PAC.

</div>

<div class="fig-band stack" style="right:40px; top:90px; width:440px; height:430px; --fig-h: 226px; gap: 10px;">

<img src="./images/img_090.png" alt="Règles de réécriture pour la simplification arithmétique" style="--h: 155px;">
<img src="./images/img_091.png" alt="Arbre de preuve et arbre généralisé pour Simplify" style="--h: 226px;">
<img src="./images/img_092.png" alt="Règle extraite : ArithmeticUnknown(z) implique Simplify(1 × (0 + z), z)" style="--h: 29px;">

</div>

<style scoped>
:deep(ul), :deep(ol) { font-size: 0.78em; }
:deep(li .katex) { font-size: 1em; }
:deep(li ol) { font-size: 1em; }
</style>
---
layout: two-cols-header
---


# Apprentissage fondé sur la pertinence (RBL)

::left::

- **Principe** : $\text{Hypothèse} \land \text{Descriptions} \models \text{Classifications}$, et $\text{Contexte} \land \text{Descriptions} \land \text{Classifications} \models \text{Hypothèse}$.
- **Exemple de la langue** : la base contient une **détermination**, ou dépendance fonctionnelle : la nationalité détermine la langue. Une seule occurrence suffit alors à conclure (formules ci-contre).
- **Réduction de l'espace des hypothèses** : un exemple et une détermination ne suffisent pas à tout trancher, mais restreignent l'espace. Le gain se quantifie avec la théorie de l'apprentissage : converger demande $\log\lvert\mathcal{H}\rvert$ exemples, soit $O(2^n)$ sur $n$ prédicats, contre $O(2^d)$ si la détermination n'en retient que $d$.
- **Apprendre puis utiliser la pertinence** : on cherche la détermination la plus simple, par exploration (ci-contre). Dans un arbre de décision (RBDTL), on applique *Minimal-Consistent-Det*, puis l'apprentissage d'arbre sur les seuls attributs retenus : il faut moins d'exemples d'entraînement qu'avec l'arbre seul.

::right::

<div class="rbl-formulas">

Détermination : $\text{Nationalité}(x,n) \land \text{Nationalité}(y,n) \land \text{Langue}(x,l) \Rightarrow \text{Langue}(y,l)$

Occurrence : $\text{Nationalité}(\text{Fernando}, \text{Brésil}) \land \text{Langue}(\text{Fernando}, \text{Portugais})$

Conclusion : $\text{Nationalité}(x, \text{Brésil}) \Rightarrow \text{Langue}(x, \text{Portugais})$

</div>

<pre class="aima-code">fonction MINIMAL-CONSISTENT-DET(E, A)
  retourne un ensemble d'attributs
  entrées : E, un ensemble d'exemples
            A, un ensemble d'attributs, de taille n
  pour i = 0 jusqu'à n faire
    pour chaque sous-ensemble A<sub>i</sub> de A de taille i faire
      si CONSISTENT-DET?(A<sub>i</sub>, E) alors retourner A<sub>i</sub>
─────────────────────────────────────────
fonction CONSISTENT-DET?(A, E)
  retourne un booléen
  entrées : A, un ensemble d'attributs
            E, un ensemble d'exemples
  variables locales : H, une table de hachage
  pour chaque exemple e dans E faire
    si un exemple de H a les mêmes valeurs que e
       pour les attributs A mais une classification
       différente alors retourner faux
    mémoriser la classe de e dans H, indexée par
       les valeurs des attributs A de l'exemple e
  retourner vrai</pre>
<p class="aima-source">Source : pseudocode AIMA — Russell et Norvig, 3e éd., chapitre 19.</p>

<style scoped>
:deep(ul), :deep(ol) { font-size: 0.8em; }
:deep(li .katex) { font-size: 1em; }
:deep(.rbl-formulas) { font-size: 0.72em; }
:deep(.rbl-formulas p) { margin: 0 0 4px; line-height: 1.4; }
</style>


---
layout: two-cols-header
---


# Programmation logique inductive (ILP)

::left::

<div class="ilp78">

- **Principe**
  - $\text{Contexte} \land \text{Hypothèse} \land \text{Descriptions} \models \text{Classifications}$
  - combinaison de l’induction et de la force de FOL
  - \+ rigueur de l’apprentissage logique inductif
  - \+ relations FOL > apprentissage par attributs
  - \+ FOL facile à comprendre, critiquer > réseaux de neurones
- **Exemple parenté** : Père(Philippe, Charles)… GrandParent ?
  - apprentissage à partir d’attributs → impossible de généraliser sans réification
  - contexte utile : $\text{Parent}(x,y) \Leftrightarrow [\text{Père}(x,y) \lor \text{Mère}(x,y)]$
    - sinon, possibilité de créer ces nouveaux prédicats = induction constructive
- **Méthodes d’apprentissage inductif descendantes**
  - règle générale puis spécialisation ≈ DTL ; hypothèse = clauses plutôt qu’arbre
  - algorithme FOIL (1990) : clauses de but / Horn
    - Ex : $\text{Père}(x,y) \Rightarrow \text{GrandPère}(x,y)$ a des contre-exemples ; $\text{Père}(x,z) \land \text{Père}(z,y) \Rightarrow \text{GrandPère}(x,y)$ fonctionne
    - couverture de tous les exemples positifs : $+ \text{Père}(x,z) \land \text{Mère}(z,y) \Rightarrow \text{GrandPère}(x,y)$
    - choix des nouveaux littéraux : prédicats (au moins une variable commune), égalités / inégalités (variables + constantes), comparaisons arithmétiques (cf. hiérarchie de généralisation)
    - b très grand, mais restrictions de types + utilisation du gain informationnel + heuristique d’Occam (ex. : longueur de la clause)

</div>

::right::

<pre class="aima-code">fonction FOIL(exemples, cible)
  retourne un ensemble de clauses de Horn
  entrées : exemples, ensemble d'exemples
            cible, le littéral du prédicat de but
  variables locales : clauses, ensemble de clauses, vide
  tant que exemples contient des exemples positifs faire
    clause ← NOUVELLE-CLAUSE(exemples, cible)
    retirer d’exemples les positifs couverts par clause
    ajouter clause à clauses
  retourner clauses
─────────────────────────────────────────
fonction NOUVELLE-CLAUSE(exemples, cible)
  retourne une clause de Horn
  variables locales : clause, de tête cible et de corps vide ;
    l, un littéral à ajouter au corps ;
    ex_et, exemples étendus aux nouvelles variables
  ex_et ← exemples
  tant que ex_et contient des exemples négatifs faire
    l ← CHOISIR-LITTÉRAL(NOUVEAUX-LITTÉRAUX(clause), ex_et)
    ajouter l au corps de clause
    ex_et ← exemples créés en appliquant ÉTENDRE-EXEMPLE à
            chaque exemple de ex_et
  retourner clause
─────────────────────────────────────────
fonction ÉTENDRE-EXEMPLE(exemple, littéral)
  retourne un ensemble d’exemples
  si exemple satisfait littéral
    alors retourner les exemples étendus par chaque constante
                    possible pour chaque nouvelle variable
  sinon retourner l’ensemble vide</pre>
<p class="aima-source">Source : AIMA — Russell et Norvig, 3e éd., fig. 19.12, p. 793 (FOIL, Quinlan 1990).</p>

<style>
.ilp78 { font-size: 0.84em; }
.ilp78 ul > li { line-height: 1.16; margin: 0.05em 0; }
.ilp78 .katex { font-size: 1em; }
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
- → identifie les différentes formes de techniques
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

- Le classifieur de Bayes naïf utilise une modélisation bayésienne.
- Il repose sur une hypothèse simple d’indépendance conditionnelle.
- Chaque attribut est indépendant des autres lorsque la classe est connue.
- Au restaurant, le type de cuisine est indépendant de l’affluence, sachant si l’on décide d’attendre ou non.


---


# Bayes naïf : analyse

- Bayes naïf est facile à implémenter une fois son principe mathématique compris.
- Il peut surpasser des algorithmes bien plus complexes.
- C’est une référence simple à utiliser pour les comparaisons.
- Il ne représente pas les dépendances entre attributs : pour cela, il faut un réseau bayésien.


---


# Formulation bayésienne

- La règle de Bayes donne :
- **$p(C \mid F_1,\ldots,F_n) = \frac{p(C)\,p(F_1,\ldots,F_n \mid C)}{p(F_1,\ldots,F_n)}$**
  - $= \alpha\,p(C)\,p(F_1,\ldots,F_n \mid C)$.

<div v-click="2">

- **Si chaque attribut $F_i$ est indépendant des autres sachant la classe $C$ :**
  - $p(C \mid F_1,\ldots,F_n) = \alpha\,p(C)\prod_i p(F_i \mid C)$.
</div>

<div v-click="3">

- **On estime ces probabilités conditionnelles à partir des effectifs d’apprentissage :**
  - $p(F_i \mid C) = N(F_i \land C) / N(C)$.
- **Attention aux probabilités nulles** : elles annulent le produit.
- Le lissage de Laplace ajoute un à chaque effectif.
- Exemple :
</div>

<div v-click="4">

- **$p(\text{Attente} \mid \text{Cuisine},\text{Affluence},\text{Pluie}) =$**
  - $\alpha\,p(\text{Attente})\,p(\text{Cuisine} \mid \text{Attente})\,p(\text{Affluence} \mid \text{Attente})$
  - $\times p(\text{Pluie} \mid \text{Attente})$.
</div>
---


# Multiplier des probabilités

- Que se passe-t-il si l’on multiplie beaucoup de petites probabilités ?
- Par exemple : $0{,}0001 \times 0{,}0003 \times 0{,}05 \times 0{,}0000001 \times 0{,}002 \times 0{,}5 \times 0{,}9 \times 0{,}1$.
- Le résultat peut subir un **sous-dépassement numérique**.
- Solution : utiliser la **log-vraisemblance**.
- Le logarithme est une fonction strictement croissante.
- Maximiser $\log p(C \mid F_1,\ldots,F_n)$ revient à maximiser $p(C \mid F_1,\ldots,F_n)$.
- Les logarithmes peuvent aussi simplifier les calculs.


---


# Apprentissage bayésien : règle de Bayes

- Soit un espace de modèles, ou hypothèses $h_i$, et des données $D$ :
- $P(h_i \mid D) = \alpha\,P(D \mid h_i)\,P(h_i)$.
- Si les observations sont indépendantes sachant le modèle :
- $P(h_i \mid D) = \alpha\prod_j P(d_j \mid h_i)\,P(h_i)$.
- **Pour prédire une quantité inconnue $X$**, par exemple la classe d’une observation future :
- $P(X \mid D) = \sum_i P(X \mid D,h_i)\,P(h_i \mid D) = \sum_i P(X \mid h_i)\,P(h_i \mid D)$.
- La seconde égalité découle de l’hypothèse d’indépendance conditionnelle.


---


# Apprentissage bayésien

- Sommer sur toutes les hypothèses, ou intégrer dans le cas continu, peut être coûteux ou impossible.
- On peut simplifier en choisissant une ou plusieurs hypothèses et prédire avec $P(X \mid h_i)$.
- **Moyenne bayésienne des modèles (BMA)** : pondérer les prédictions de toutes les hypothèses, ou des meilleures.
- **Maximum a posteriori (MAP)** : choisir l’hypothèse de probabilité a posteriori maximale.
- **Maximum de vraisemblance (MLE)** : avec des hypothèses équiprobables a priori, maximiser la probabilité des données sachant l’hypothèse.
- **Longueur minimale de description (MDL)** : minimiser la longueur totale de l’encodage de l’hypothèse $h_i$ et des données $D$.


---


# Apprentissage des réseaux bayésiens

- On dispose d’un ensemble d’apprentissage $D = \{\mathbf{x}[1],\ldots,\mathbf{x}[M]\}$.
- On cherche le réseau $B$ qui correspond le mieux à $D$.
- Cela comprend la sélection du modèle et l’estimation des paramètres.
- Les données $D$ alimentent un algorithme d’induction.


---


# Estimation des paramètres

- On suppose la structure du réseau connue.
- On cherche les paramètres $\theta$ des modèles locaux $P(X \mid \operatorname{Parents}(X))$.
- Une bonne paramétrisation rend les données observées vraisemblables :
- $L(\theta : D) = P(D \mid \theta) = \prod_m P(\mathbf{x}[m] \mid \theta)$ pour des observations i.i.d.
- **Maximum de vraisemblance (MLE)** : choisir $\theta^*$ qui maximise $L$.


---


# Estimation des paramètres (suite)

- La vraisemblance se décompose selon la structure du réseau.
- Chaque paramètre donne lieu à une estimation séparée.
- Pour chaque valeur $x$ d’un nœud $X$ et chaque configuration $u$ de ses parents :
- $\theta^*_{x \mid u} = N(x,u) / N(u)$.
- Il suffit de compter les combinaisons de parents et d’enfants observées.
- Le MLE coïncide avec le maximum a posteriori sous un a priori uniforme sur les paramètres.


---


# Statistiques suffisantes : exemple

- Pour estimer $\theta^*_{A \mid E,B} = N(A,E,B) / N(E,B)$, il suffit de **compter** : les effectifs sont des statistiques suffisantes. Données $D$ (13 exemples) :

| | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| $E$ | ¬e | e | ¬e | e | ¬e | ¬e | e | e | e | e | ¬e | ¬e | ¬e |
| $B$ | ¬b | b | b | b | ¬b | b | ¬b | ¬b | b | ¬b | b | ¬b | ¬b |
| $A$ | ¬a | a | a | a | ¬a | a | a | a | ¬a | ¬a | ¬a | ¬a | ¬a |

- Séisme et cambriolage ensemble : exemples 2, 4 et 9, dont deux avec l'alarme, donc $\theta^*_{a \mid e,b} = 2/3$.
- Ni l'un ni l'autre : exemples 1, 5, 12 et 13, sans alarme, donc $\theta^*_{a \mid \neg e,\neg b} = 0$. Sans lissage, une fausse alarme devient impossible.


---


# Sélection de modèle

- Objectif : choisir la meilleure structure de réseau au vu des données.
- Entrées : les données d’apprentissage et une fonction de score.
- Sortie : un réseau qui maximise ce score.


---


# Sélection de structure : score

- L’approche bayésienne utilise un a priori sur les paramètres et la structure.
- Elle équilibre ainsi complexité du modèle et adéquation aux données.
- $\operatorname{Score}(G:D) = \log P(G \mid D) = \log [P(D \mid G)\,P(G)] + \text{cste}$, la constante $-\log P(D)$ ne dépendant pas de $G$.
- $P(D \mid G)$ est la vraisemblance marginale ; $P(G)$ est l’a priori sur la structure.
- L’a priori dépend généralement de la complexité du réseau.
- Le score se décompose : $\operatorname{Score}(\text{structure}) = \sum_i \operatorname{Score}(\text{famille de } X_i)$.


---


# Recherche heuristique

- On part du réseau courant et on évalue ses **voisins**, obtenus par un seul mouvement d'arc ; on garde le meilleur, par exemple en montée gloutonne.

```mermaid {scale: 0.9}
%%{init: {"flowchart": {"nodeSpacing": 18, "rankSpacing": 22, "padding": 4}}}%%
flowchart LR
  subgraph S0["Réseau courant"]
    direction TB
    B0[B] --> A0[A]
    E0[E] --> A0
    A0 --> C0[C]
  end
  subgraph S1["Ajouter E → C : Δscore(C)"]
    direction TB
    B1[B] --> A1[A]
    E1[E] --> A1
    A1 --> C1[C]
    E1 --> C1
  end
  subgraph S2["Inverser E → A : Δscore(A, E)"]
    direction TB
    B2[B] --> A2[A]
    A2 --> E2[E]
    A2 --> C2[C]
  end
  subgraph S3["Supprimer E → A : Δscore(A)"]
    direction TB
    B3[B] --> A3[A]
    E3[E]
    A3 --> C3[C]
  end
  S0 ~~~ S1 ~~~ S2 ~~~ S3
```

- Chaque voisin ne modifie qu'une ou deux familles : son $\Delta\operatorname{score}$ se calcule localement, sans réévaluer tout le réseau.

<style scoped>
/* Quatre petits réseaux côte à côte : le SVG mermaid vit dans un
   shadow root (hors de portée du CSS) et déborde sous le pied de page ;
   on réduit donc son conteneur. */
:deep(.mermaid) { zoom: 0.56; margin: 0 auto; }
</style>

---


# Exploiter la décomposabilité

- Le score se décompose par familles : $\operatorname{Score}(G:D) = \sum_i \operatorname{Score}\big(X_i, \operatorname{Pa}(X_i) : D\big)$.
- Un mouvement ne change que les familles dont les parents changent ; seuls leurs termes sont à recalculer.
  - Ajouter $E \to C$ : seule la famille de $C$ change, d'où $\Delta\operatorname{score}(C)$.
  - Inverser $E \to A$ : les familles de $A$ et de $E$ changent, d'où $\Delta\operatorname{score}(A, E)$.
  - Supprimer $E \to A$ : seule la famille de $A$ change, d'où $\Delta\operatorname{score}(A)$.
- Après un pas, seuls les voisins qui touchent une famille modifiée sont à réévaluer : chaque pas de la recherche reste local et peu coûteux.

---


# Traiter les données manquantes

- **Supposons que l’on observe parfois** le séisme, l’alarme, la luminosité et la phase lunaire, mais pas le cambriolage.
- Faut-il jeter ces données ?

<div v-click="2">

- **Idée** : deviner les valeurs manquantes à partir des autres observations.
</div>

```mermaid {scale: 0.75}
flowchart LR
  P([Phase lunaire]) --> L([Luminosité]) --> C([Cambriolage]) --> A([Alarme])
  S([Séisme]) --> A
```

---


# Espérance-maximisation (EM)

- Estimer les valeurs manquantes, par exemple à partir des autres observations.
- Calculer la distribution de probabilité de l’attribut à partir de cette estimation.
- Mettre à jour les probabilités à partir des valeurs estimées.
- Répéter jusqu’à convergence.


---


# Exemple de convergence : estimer une moyenne

- Données : $[4, 10, ?, ?]$. Initialisons les valeurs manquantes.
- Nouvelles données : $[4, 10, 0, 0]$.
- **Étape 1 : moyenne 3,5.**
  - Nouvelles données : $[4, 10, 3{,}5, 3{,}5]$.

<div v-click="2">

- **Étape 2 : moyenne 5,25.**
  - Nouvelles données : $[4, 10, 5{,}25, 5{,}25]$.
</div>

<div v-click="3">

- **Étape 3 : moyenne 6,125.**
  - Nouvelles données : $[4, 10, 6{,}125, 6{,}125]$.
</div>

<div v-click="4">

- **Étape 4 : moyenne 6,5625.**
  - Nouvelles données : $[4, 10, 6{,}5625, 6{,}5625]$.
</div>

<div v-click="5">

- **Étape 5 : moyenne 6,78125**, puis 6,890625 à l'étape 6.
- La suite converge vers **7**, la moyenne des seules valeurs observées : le point fixe vérifie $m = (14 + 2m)/4$. EM ne crée pas d'information, il complète les données de façon cohérente avec le modèle.
</div>
---


# Exemple d’espérance-maximisation

- Le 27 novembre, on observe le séisme et l’alarme, mais pas le cambriolage.
- On estime les tables de probabilités conditionnelles à partir des autres données.
- On en déduit $P(\text{Cambriolage})$ pour le 27 novembre.
- On recalcule les tables comme si cette estimation avait été observée.
- On répète jusqu’à convergence.

```mermaid {scale: 0.75}
flowchart LR
  S([Séisme]) --> A([Alarme])
  C([Cambriolage]) --> A
```


---


# Données manquantes : exemple

- Même estimateur $\theta^*_{A \mid E,B} = N(A,E,B) / N(E,B)$, mais $B$ manque dans trois exemples :

| | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| $E$ | ¬e | e | ¬e | e | ¬e | ¬e | e | e | e | e | ¬e | ¬e | ¬e |
| $B$ | ¬b | b | b | b | **?** | b | ¬b | **?** | b | ¬b | **?** | ¬b | ¬b |
| $A$ | ¬a | a | a | a | ¬a | a | a | a | ¬a | ¬a | ¬a | ¬a | ¬a |

- **Étape E** : chaque « ? » devient une distribution sur $B$, calculée avec les paramètres courants.
- **Étape M** : on recompte avec des effectifs pondérés (un exemple incomplet compte pour une fraction dans chaque cas), puis on recommence.


---


# Variantes selon les données et la structure

- Structure connue, données entièrement observées : estimer les paramètres.
- Structure inconnue, données entièrement observées : rechercher la structure par heuristique, puis estimer les paramètres.
- Structure connue, valeurs manquantes : estimer les paramètres par espérance-maximisation (EM).
- Structure connue, variables cachées : employer les techniques de réseaux probabilistes adaptatifs (APN).
- Structure inconnue, variables cachées : le problème est trop difficile à résoudre.


---


# Apprentissage non supervisé

- Le regroupement consiste à trouver les étiquettes des groupes.
- Méthodes par partitionnement : $k$-moyennes.
- Méthodes agglomératives.
- Méthodes spectrales.

<p class="notebook-reference">Références : <a href="https://github.com/jsboige/CoursIA/blob/main/MyIA.AI.Notebooks/ML/DataScienceWithAgents/02-ML-Cours/MLC-06-Clustering-KMeans-PCA-Python.ipynb">MLC-06-Clustering-KMeans-PCA-Python.ipynb</a>, <a href="https://github.com/jsboige/CoursIA/blob/main/MyIA.AI.Notebooks/ML/ML.Net/ML-08-Clustering-CSharp.ipynb">ML-08-Clustering-CSharp.ipynb</a> (C#/ML.NET).</p>


---
layout: section
---


# Questions?


---

# Apprentissage par renforcement

<div class="fig-col" style="--text-w: 55%;">


<div class="dense-list">

- Jusqu’ici : apprendre des hypothèses à partir d’exemples. Plus difficile : apprendre **sans exemples**.
- Le seul retour dit si c’est bon ou mauvais : la **récompense**, un bit, donc moins d’information. Par exemple, gagner ou perdre en fin de partie d’échecs ; chez l’animal, Pavlov ; souvent l’unique possibilité, comme pour piloter un hélicoptère.
- On cherche des **politiques optimales de MDP**, mais sans connaître a priori le modèle ni $R(s)$.
- Le cadre le plus générique de l’IA : un MDP inconnu, voire partiellement observable.
- **Trois architectures** : fondée sur l’**utilité**, elle demande en plus un modèle des règles et des transitions (coups légaux) ; le **Q-learning** (utilité-action) travaille sur les actions sans se soucier des états résultants, donc sans modèle ni prévision ; l’**agent réflexe** apprend directement une politique.
- **Deux familles** : le renforcement **passif**, où la politique est fixée et l’on apprend l’utilité en observateur ; le renforcement **actif**, où la politique est à construire, avec de l’exploration.

</div>

<p class="notebook-reference">Référence : <a href="https://github.com/jsboige/CoursIA/blob/main/MyIA.AI.Notebooks/ML/ApprentissageParRenforcement/RL-01-Premiers-Pas-Stable-Baselines3-Python.ipynb">RL-01-Premiers-Pas-Stable-Baselines3-Python.ipynb</a>.</p>

</div>

<div class="fig-band stack" style="right:40px; top:90px; width:400px; height:430px; --fig-h: 208px; gap: 16px;">

<img src="./images/img_100.png" alt="Boucle agent-environnement : action, état, récompense" style="--h: 206px;">
<img src="./images/img_101.png" alt="MDP à états et transitions probabilistes" style="--h: 208px;">

</div>
---
layout: two-cols-header
---


# Renforcement passif

::left::

<div class="passif105">

- **Principes**
  - politique π(s) fixée, cf. itération de politique
    - phase d’évaluation de politique
  - inconnues :
    - P(s’, s, a) = transitions, récompense R(s)
  - série d’essais de π → percepts et récompenses
    - → apprendre $U^\pi(s)$
- **Estimation directe d’utilité**
  - méthode simple (années 50)
    - récompenses à suivre, moyenne ≈ apprentissage inductif
    - mais pas indépendants, cf. Bellman
- **Programmation dynamique adaptative**
  - avantage des contraintes : apprentissage des transitions P(s’, s, a)
    - utilisation de Bellman et calcul de U (linéaire)
    - ou itération de politique modifiée
  - mais modèle estimé pas correct (fonction de la politique) → choix de la politique :
    - apprentissage par renforcement bayésien : P(h|e) m.à.j.
    - théorie du contrôle robuste : ensemble d’hypothèses H → pire des cas

</div>

::right::

<div class="passif-formulas">

$$U^\pi(s) = E\left[\sum_{t=0}^{\infty} \gamma^t R(S_t)\right]$$

$$U^\pi(s) = R(s) + \gamma \sum_{s'} P(s' \mid s, \pi(s))\, U^\pi(s')$$

</div>

<div style="font-size:12px; line-height:1.14;">
<pre style="margin:0; padding:4px 10px; font-size:12px; line-height:1.14; font-family:Consolas, 'Cascadia Mono', monospace; white-space:pre; border-left:3px solid #8B1A1A;">fonction AGENT-ADP-PASSIF(percept)
  retourne une action
  entrées : percept, l’état courant s’ et la récompense r’
  persistant : π, une politique fixée
    mdp, un MDP de modèle P, récompenses R, γ
    U, table des utilités, vide au départ
    N_sa, fréquences des couples (état, action), à zéro
    N_s'|sa, fréquences des issues par (état, action), à zéro
    s, a, l’état et l’action précédents, nuls au départ
  si s’ est nouveau alors U[s’] ← r’ ; R[s’] ← r’
  si s n’est pas nul alors
    incrémenter N_sa[s, a] et N_s'|sa[s’, s, a]
    pour chaque t tel que N_s'|sa[t, s, a] ≠ 0 faire
      P(t | s, a) ← N_s'|sa[t, s, a] / N_sa[s, a]
  U ← ÉVALUATION-POLITIQUE(π, U, mdp)
  si s’.TERMINAL ? alors s, a ← nul
  sinon s, a ← s’, π[s’]
  retourner a</pre>
<p style="margin:6px 0 0; font-size:11px; line-height:1.2; font-style:italic; opacity:0.85;">Source : pseudocode AIMA — Russell et Norvig, 3e éd., figure 21.2, p. 834.</p>
</div>

<style>
.passif105 { font-size: 0.88em; }
.passif105 ul > li { line-height: 1.18; margin: 0.05em 0; }
.passif105 .katex { font-size: 1em; }
.passif-formulas { font-size: 0.86em; }
.passif-formulas p { margin: 2px 0; }
</style>


---


# Apprentissage des différences temporelles

<div class="fig-col" style="--text-w: 320px;">

<div class="dense-list">

- TDL
- Observation des transitions → ajustement des utilités par équation de MAJ
- Différences des utilités des états successifs = différence temporelle
- → ajustement local vs prise en compte globale mais probas respectées
- Moins sophistiqué que ADP
- moins demandeur en CPU (0 transitions)
- ADP → ajustement global
- TD = Approx de ADP sans « simulation »
- Variations:
- **TD: Utilisation d’un**
  - modèle d’environnement (simulations)
- ADP: Approximation des itérations de valeur/politique
- Borner le nombre d’ajustements
- Heuristique pour prioriser les ajustements :  « prioritized sweeping » / balayage hierachisé

<p class="notebook-reference">Référence : <a href="https://github.com/jsboige/CoursIA/blob/main/MyIA.AI.Notebooks/ML/ApprentissageParRenforcement/RL-05-MDP-Programmation-Dynamique-Q-Learning-Python.ipynb">RL-05-MDP-Programmation-Dynamique-Q-Learning-Python.ipynb</a> (MDP, ADP, TD, Q-learning).</p>

</div>

</div>

<div class="fig-band grid" style="right:40px; top:90px; width:556px; height:293px; --fig-h: 293px; gap: 10px;">

<div class="fig-row" style="height: 258px;">
<img src="./images/img_105.png" alt="img_105.png" style="max-width: 538px;">

</div>

<div class="fig-row" style="height: 25px;">
<img src="./images/img_106.png" alt="img_106.png" style="max-width: 283px;">

</div>

</div>

<style scoped>
/* #24171 (point 3) : cette diapo sortait de 162 px sous le canvas 980x552
   (mesure scan_slidev_composition, 2026-11-11, deck 06). Les figures sont
   desormais posees en bande absolue (`.fig-band grid`) -- la grille
   `.img-grid` a largeur fixe est retiree -- et la liste dense se resserre
   pour leur laisser la place. */
:deep(.dense-list ul) { font-size: 0.72em; }
</style>
---
layout: two-cols-header
---


# Renforcement actif

::left::

<div class="dense-list">

- **Agent actif** : il choisit sa politique. Comme en ADP, il la déduit des utilités apprises, mais ces utilités viennent d’un modèle encore faux.
- **Agent glouton** : il se contente d’une politique qui fonctionne (exploitation) ; il faut pourtant explorer pour apprendre le vrai modèle.
- **Compromis exploitation / exploration** : c’est le problème des bandits manchots, difficile en général (indices de Gittins dans certains cas).
- **GLIE**, glouton à la limite d’une exploration infinie : par exemple, une action au hasard avec probabilité $1/t$.
- Mieux : une **fonction d’exploration** $f$ et une estimation optimiste $U^+$.

</div>

$$U^+(s) \gets R(s) + \gamma \max_a f\Big(\sum_{s'} P(s' \mid s,a)\, U^+(s'),\; N(s,a)\Big)$$

$$f(u,n) = \begin{cases} R^+ & \text{si } n < N_e \\ u & \text{sinon} \end{cases}$$

::right::

<div class="dense-list">

- **Mesuré dans RL-04-Bandits-Manchots** (bandit de Bernoulli, moyenne sur 20 graines, amorçage compris dans le budget) : après 30 000 tirages, le regret final vaut **248,4** pour le glouton amorcé par 10 tirages par bras, **1 172,5** s’il n’en fait qu’un, **1 088,2** pour $\varepsilon$-glouton ($\varepsilon = 0{,}1$) et **546,9** pour UCB.
- **Le raffinement** : le classement dépend de l’amorçage et de l’horizon. Bien amorcé, le glouton bat ici UCB ; mal amorcé, il reste piégé sur un mauvais bras. Explorer coûte, ne pas assez explorer coûte plus, et ce tableau ne classe pas les algorithmes une fois pour toutes.

</div>

<p class="notebook-reference">Référence : <a href="https://github.com/jsboige/CoursIA/blob/main/MyIA.AI.Notebooks/ML/ApprentissageParRenforcement/RL-04-Bandits-Manchots-Python.ipynb">RL-04-Bandits-Manchots-Python.ipynb</a> (regret selon l’horizon et l’amorçage).</p>


---
layout: dense
---


# Q-learning

<!-- Equations en KaTeX (#36053) : les quatre exports d'equations (img_110,
     img_111, img_112, img_113) sont remplaces par du texte mathematique.
     Le pseudo-code img_109 reste une figure : il passe dans une bande du
     contrat figure, peint a son echelle naturelle (427x181). img_112 repetait
     la mise a jour de Q que l'etape 2 ecrit deja : elle n'est pas reproduite,
     la regle est composee une seule fois, en affichage. Les etapes 1 et 2
     occupent une premiere rangee de deux colonnes, l'etape 3 et le
     pseudo-code une seconde. -->

<div class="q-grid">

<div v-click="1" class="q-step">

<h2>Valeur d’une action</h2>

$Q(s,a)$ estime le gain futur associé à l’action $a$ dans l’état $s$. La meilleure valeur d’état prend le maximum sur les actions :

$$U(s) = \max_a Q(s,a)$$

Avec un modèle des transitions, on peut calculer une espérance sur les états suivants :

$$Q(s,a) = R(s) + \gamma \sum_{s'} P(s' \mid s,a)\, \max_{a'} Q(s',a')$$

</div>

<div v-click="2" class="q-step">

<h2>Apprendre sans modèle</h2>

Observer $(s,a,r,s')$, calculer la cible, puis corriger **la seule entrée** $Q(s,a)$ :

$$Q(s,a) \gets Q(s,a) + \alpha\,\big[r + \gamma\, \max_b Q(s',b) - Q(s,a)\big]$$

Si $s'$ est terminal, la cible est $r$. L’exploration guide le choix de la prochaine action, pas le maximum de la cible.

</div>

</div>

<div v-click="3" class="q-step q-step-last">

<h2>Sarsa : une autre cible</h2>

State–action–reward–state–action : Q-learning prend le maximum (hors politique), tandis que Sarsa évalue l’action choisie (sur politique).

$$Q(s,a) \gets Q(s,a) + \alpha\,\big[R(s) + \gamma\, Q(s',a') - Q(s,a)\big]$$

Le nombre d’échantillons requis dépend du problème et de l’exploration.

</div>

<div class="fig-band" style="right:40px; top:245px; width:440px; height:181px; --fig-h: 181px;">

<img v-click="2" src="./images/img_109.png" alt="Pseudo-code de référence de l’agent Q-learning">

</div>

<style scoped>
/* Contrat figure (style.css, section 7) : le pseudo-code est en bande
   absolue, a son echelle naturelle ; les equations sont du texte KaTeX.
   Les 4 px de marge droite gardent les colonnes a l'interieur du cadre
   (bord droit du contenu `dense` : 944 px, cadre : 940 px). */
.q-grid { display: grid; grid-template-columns: repeat(2, minmax(0, 1fr)); column-gap: 20px; align-items: start; padding-right: 4px; }
.q-step h2 { margin: 0 0 4px; font-size: 1.25em; line-height: 1.2; }
.q-step p { margin: 4px 0; line-height: 1.25; }
.q-step-last { max-width: 440px; margin-top: 16px; }
.q-step :deep(.katex-display) { margin: 6px 0; text-align: left; font-size: 0.95em; }
.q-step :deep(.katex-display > .katex) { text-align: left; }
</style>


---
layout: dense
---


# Généralisation et approximations

<!-- Equations en KaTeX (#36053) : les quatre exports d'equations (img_114 a
     img_117) sont remplaces par du texte mathematique, a droite de la liste,
     chacun sous le terme de la liste qui l'annonce. La diapo ne porte plus
     d'image : le contrat figure ne s'y applique plus. -->

<div class="gen-grid">

<div class="gen-list">

- Jusqu’à présent: Q-fonctions = table
- → pas réaliste pour les espaces conséquents, besoin d’un espace d’hypothèses approximatif
- ≈ fonction d’évaluation pour les jeux, somme pondérée etc.
- → compromis sur la taille pour la convergence, généralisation
- Cas le plus simple: estimation directe d’utilité
- =Apprentissage supervisé de paramètres $\theta_i$
- Fonction d’erreur, apprentissage en ligne
- Règle Widrow-Hoff / delta de maj::
- ≈ gradient avec réseaux de neurones
- Ex pour TD et Q-learning:
- **Convergence garantie**
  - pour cas simples uniquement
- Également utile pour apprendre un modèle
- Si observable → Apprentissage inductif
- Sinon plus difficile (HMM)

</div>

<div class="gen-eqs">

<div class="gen-eq">

**Fonction d’erreur**

$$E_j(s) = \tfrac{1}{2}\,\big(\hat{U}_\theta(s) - u_j(s)\big)^2$$

</div>

<div class="gen-eq">

**Règle Widrow-Hoff**

$$\theta_i \gets \theta_i - \alpha\, \frac{\partial E_j(s)}{\partial \theta_i} = \theta_i + \alpha\,\big(u_j(s) - \hat{U}_\theta(s)\big)\, \frac{\partial \hat{U}_\theta(s)}{\partial \theta_i}$$

</div>

<div class="gen-eq">

**Pour TD**

$$\theta_i \gets \theta_i + \alpha\,\big[R(s) + \gamma\, \hat{U}_\theta(s') - \hat{U}_\theta(s)\big]\, \frac{\partial \hat{U}_\theta(s)}{\partial \theta_i}$$

</div>

<div class="gen-eq">

**Pour Q-learning**

$$\theta_i \gets \theta_i + \alpha\,\big[R(s) + \gamma\, \max_{a'} \hat{Q}_\theta(s',a') - \hat{Q}_\theta(s,a)\big]\, \frac{\partial \hat{Q}_\theta(s,a)}{\partial \theta_i}$$

</div>

</div>

</div>

<style scoped>
/* Contrat figure (style.css, section 7) : plus d'image sur cette diapo.
   Les 4 px de marge droite gardent les colonnes a l'interieur du cadre
   (bord droit du contenu `dense` : 944 px, cadre : 940 px). */
.gen-grid { display: grid; grid-template-columns: 404px minmax(0, 1fr); column-gap: 20px; align-items: start; padding-right: 4px; }
.gen-list { line-height: 1.25; }
.gen-eq { margin-bottom: 18px; }
.gen-eq > p { margin: 0 0 4px; line-height: 1.2; color: #34495E; }
.gen-eq :deep(.katex-display) { margin: 2px 0; text-align: left; font-size: 15px; }
.gen-eq :deep(.katex-display > .katex) { text-align: left; }
</style>


---
layout: two-cols-header
---


# Exploration de politique

::left::

<div class="dense-list">

- **Méthode la plus simple** : modifier la politique tant que la performance s’améliore.
- **Moins de paramètres que d’états** : $\pi$ est représentée par une collection de fonctions Q paramétrées.
- **Ajuster les paramètres** $\theta$, ce qui n’est pas du Q-learning : $\hat{Q}_\theta(s,a) = Q^*(s,a)/10$ donne une politique optimale, avec des valeurs pourtant fausses.
- **Discontinuités** → politique stochastique $\pi_\theta(s,a)$ par softmax, qui généralise la fonction logistique à plusieurs variables ; elle est différentiable, donc bonne pour le gradient.
- **Valeur de politique** $\rho(\theta)$ : la récompense attendue en exécutant $\pi_\theta$. Gradient de politique $\nabla_\theta \rho(\theta)$ si $\rho$ est différentiable, sinon gradient empirique ou *hill climbing*.
- **Environnement ou politique stochastique** : on estime le gradient sur échantillon, c’est REINFORCE (Williams, 1992). Face aux différences stochastiques, PEGASUS (Ng et Jordan, 2000) corrèle l’échantillonnage en rejouant les mêmes simulations.

</div>

::right::

<div class="formula-stack">

$$\pi(s) = \operatorname*{argmax}_a \hat{Q}_\theta(s,a)$$

$$\pi_\theta(s,a) = \frac{e^{\hat{Q}_\theta(s,a)}}{\sum_{a'} e^{\hat{Q}_\theta(s,a')}}$$

Cas non séquentiel :

$$\nabla_\theta \rho(\theta) = \nabla_\theta \sum_a \pi_\theta(s_0,a)\, R(a) = \sum_a \big(\nabla_\theta \pi_\theta(s_0,a)\big)\, R(a)$$

Estimation sur $N$ échantillons :

$$\nabla_\theta \rho(\theta) \approx \frac{1}{N} \sum_{j=1}^{N} \frac{\big(\nabla_\theta \pi_\theta(s,a_j)\big)\, R_j(s)}{\pi_\theta(s,a_j)}$$

</div>

<style scoped>
:deep(.formula-stack) { margin-top: 18px; font-size: 0.9em; }
:deep(.formula-stack p) { margin: 4px 0; }
</style>


---


# Applications

<div class="fig-col" style="--text-w: 400px;">

<div class="dense-list">

- **Jeux** : premières applications aux dames (Samuel, 1959) et au backgammon (TD-Gammon, 1992 : réseau de neurones et auto-jeu). DeepMind, « Playing Atari with Deep Reinforcement Learning » : plusieurs jeux appris à partir des pixels, puis le rachat par Google.
- **Contrôle de robot** : le chariot et le bâton (pendule inversé), avec $x, \theta, \dot{x}, \dot{\theta}$ continus et un contrôle « bang-bang » à actions discrètes ; l’état est discrétisé dès 1968 ; aujourd’hui, on équilibre un pendule triple. Pilotes automatiques : l’hélicoptère, par exploration de politique (PEGASUS, 2001).
- **Trading** : volume, chandeliers, profondeur de marché, ordres au marché, à cours limité, stop.
- En **supervisé**, des périodes de prédiction longues (écart, latence, frais) et une politique à construire à part.
- En **renforcement**, des actions discrètes (acheter, vendre) ou continues ; une récompense nette seulement à la fermeture d’une position, donc rare, ou un gain non réalisé ; un entraînement en simulation, éventuellement compétitif, et du transfert.

</div>

</div>

<div class="fig-band grid" style="right:40px; top:90px; width:476px; height:430px; --fig-h: 430px; gap: 10px;">

<div class="fig-row" style="height: 186px;">
<img src="./images/img_127.png" alt="Atari : deux écrans de jeu appris à partir des pixels" style="max-width: 233px;">

<img src="./images/img_124.png" alt="Chariot et bâton : le pendule inversé" style="max-width: 233px;">

</div>

<div class="fig-row" style="height: 86px;">
<img src="./images/img_125.png" alt="Chaîne de trading supervisée : de l'analyse des données au trading réel" style="max-width: 476px;">

</div>

<div class="fig-row" style="height: 138px;">
<img src="./images/img_126.png" alt="Chaîne de trading par renforcement : entraînement en simulation puis trading réel" style="max-width: 476px;">

</div>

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

<v-click>

- **Mesuré dans RL-06-DQN-Policy-Gradient** (CartPole-v1, 300 épisodes) : la récompense moyenne sur 50 épisodes passe de **183,1** à l’épisode 200 à **173,7** à l’épisode 250, puis à **201,5** à l’épisode 300.
- **Le raffinement** : même quand l’apprentissage progresse globalement, la performance par fenêtre peut régresser. Ces moyennes d’entraînement ne remplacent ni une évaluation séparée ni une preuve de convergence.

</v-click>

<p class="notebook-reference">Références : <a href="https://github.com/jsboige/CoursIA/blob/main/MyIA.AI.Notebooks/ML/ApprentissageParRenforcement/RL-06-DQN-Policy-Gradient-Python.ipynb">RL-06-DQN-Policy-Gradient-Python.ipynb</a>, <a href="https://github.com/jsboige/CoursIA/blob/main/MyIA.AI.Notebooks/ML/ApprentissageParRenforcement/RL-03-Experience-Replay-HER-Python.ipynb">RL-03-Experience-Replay-HER-Python.ipynb</a> (replay).</p>

---
layout: dense
---


# Deep Q learning — exploration et avancées

<!-- Equations en KaTeX (#36053) : les six exports d'equations (img_129,
     img_131 a img_135) sont remplaces par du texte mathematique, sous le
     groupe de la liste qui les annonce. Les deux diagrammes (img_128,
     img_130) restent des figures et passent dans la bande du contrat figure,
     a droite. Aucun n'atteint son echelle naturelle (413x366 et 717x423) :
     a cote du texte, ces deux figures ne tiennent pas dans le cadre a leur
     echelle naturelle ; la bande les peint par remplissage d'eau, la figure
     la plus haute reduite la premiere. La bande part du haut de la colonne
     de texte : le diagramme, borne en hauteur, y gagne 28 px.
     La perte du DQN porte le facteur gamma : l'export d'equation d'origine
     l'omettait, alors que le pseudo-code voisin (img_130) et les deux cibles
     du double Q-learning l'ecrivent — ecart delibere, ce n'est plus une
     transcription fidele (revue ai-01 du 31/12).
     La diapo passe au layout `dense` : en `default` (corps a 18 px, colonne
     qui commence 26 px plus bas), la meme composition sort du cadre (bas du
     texte a 613 px) ; en `dense`, la colonne mesure 447 px, bas du texte a
     509 px pour un cadre a 524 px. -->

<div class="fig-col" style="--text-w: 484px;">

- Récentes avancées
- Q-learning double
- Pb: surestimation de $Q$ (malédiction de l’optimiseur)
- → Double estimateur $Q_1$ et $Q_2$ découplés (non biaisés)

$$Q_1(s,a) \to r + \gamma\, Q_2\big(s',\ \arg\max_a Q_1(s',a)\big)$$

$$Q_2(s,a) \to r + \gamma\, Q_1\big(s',\ \arg\max_a Q_2(s',a)\big)$$

- Architecture de réseaux en duels
- Utilisation couplée d’un réseau d’état et d’un réseau pour Q
- Replay d’expériences priorisées
- Identification des transitions les plus intéressantes
- Priorité	             puis probabilités d’échantillon:

$$\mathit{error} = \big|Q(s,a) - T(S)\big| \qquad p = (\mathit{error} + \varepsilon)^{\alpha} \qquad P_i = \frac{p_i}{\sum_k p_k}$$

<div class="adv-lib">

- Librairies généralistes:
- Open Spiel
- Acme
- Stable-baseline

</div>

<p class="adv-perte">Pseudo-code du DQN (à droite), perte :</p>

$$L = \tfrac{1}{2}\Big[\underbrace{r + \gamma \max_{a'} Q(s',a')}_{\text{cible}} - \underbrace{Q(s,a)}_{\text{prédiction}}\Big]^2$$

<p class="notebook-reference">Référence : <a href="https://github.com/jsboige/CoursIA/blob/main/MyIA.AI.Notebooks/ML/ApprentissageParRenforcement/RL-13-Curiosite-RND-Python.ipynb">RL-13-Curiosite-RND-Python.ipynb</a> (exploration et curiosité).</p>

</div>

<div class="fig-band stack" style="right:40px; top:62px; width:400px; height:458px; --fig-h: 458px; gap: 12px;">

<img src="./images/img_128.png" style="--h: 210px;" alt="Réseau de valeurs Q : l’état en entrée, un réseau, une valeur Q en sortie par action">

<img src="./images/img_130.png" style="--h: 236px;" alt="Pseudo-code du DQN avec rejeu d’expériences : mémoire D, choix ε-glouton, cible tt, perte quadratique">

</div>

<style scoped>
/* Contrat figure (style.css, section 7) : les deux diagrammes sont en bande
   absolue a droite ; les equations sont du texte KaTeX dans la colonne. */
:deep(ul) { margin: 6px 0; font-size: 0.94em; line-height: 1.2; }
:deep(li) { line-height: 1.2; }
:deep(.adv-lib ul) { display: flex; flex-wrap: wrap; column-gap: 26px; }
:deep(.adv-lib li:first-child) { flex-basis: 100%; }
:deep(.katex-display) { margin: 5px 0; text-align: left; font-size: 14.2px; }
:deep(.katex-display > .katex) { text-align: left; }
.adv-perte { margin: 6px 0 0; font-size: 0.9em; line-height: 1.2; color: #34495E; }
.notebook-reference { margin: 6px 0 0; font-size: 0.8em; line-height: 1.2; }
</style>

---





<div class="fig-band" style="left:0px; right:0px; top:0px; height:552px; --fig-h: 552px;">

<!-- Fiche plein cadre : cette diapo n'a ni titre ni texte, la bande couvre
     tout le canvas (980x552) pour que la fiche recapitulative AlphaGo Zero
     reste lisible. Choix declare -- exception au principe "le titre reste en
     pleine largeur" du contrat figure. -->

<img src="./images/img_136.png" alt="Fiche récapitulative AlphaGo Zero : self-play, réseau, MCTS">

</div>

---


# Minimisation de regret hypothétique

<div class="fig-col" style="--text-w: 300px;">

<div class="dense-list">

- Jeux à information imparfaite:
- États de croyance probabilistes
- Évaluation du regret:
- Machine learning + théorie des jeux
- Quelles actions meilleures -> Mise à jour des mixes
- Ne converge pas en auto-play
- Mais stratégie moyenne → équilibres de Nash
- CFR: On  assume une stratégie pure
- Sandholm, Brown
- Poker: Libratus, Pluribus
- Abstraction → Stratégies « blueprint »
- Nested subgame solving
- Estimated Maxmargin
- Online-learning
- → abstraction incomplète → solving
- Deep CFR
- cf. RL approximé: Deep Q Learning
- → = DL utilisé pour subgame solving
</div>


<p class="notebook-reference">Référence : <a href="https://github.com/jsboige/CoursIA/blob/main/MyIA.AI.Notebooks/ML/ApprentissageParRenforcement/RL-04-Bandits-Manchots-Python.ipynb">RL-04-Bandits-Manchots-Python.ipynb</a> (bandits et regret).</p>

</div>

<div class="fig-band grid" style="right:40px; top:90px; width:576px; height:434px; --fig-h: 434px; gap: 10px;">

<div class="fig-row" style="height: 247px;">
<img src="./images/img_137.gif" alt="img_137.gif" style="max-width: 283px;">
<img src="./images/img_138.png" alt="img_138.png" style="max-width: 283px;">

</div>

<div class="fig-row" style="height: 177px;">
<img src="./images/img_139.png" alt="img_139.png" style="max-width: 283px;">
<img src="./images/img_140.png" alt="img_140.png" style="max-width: 283px;">

</div>

</div>

<style scoped>
/* #24171 (point 3) : cette diapo sortait de 262 px sous le canvas 980x552
   (mesure scan_slidev_composition, 2026-11-11, deck 06). La grille des
   quatre figures gardait le budget fixe de 300 px du theme alors que ses
   figures tiennent sur une rangee de 90 px : le texte garde sa liste
   resserree, les quatre figures passent en bande absolue `.fig-band grid`
   (contrat figure, lot 3), en deux rangees. */
:deep(.dense-list ul) { font-size: 0.72em; }
</style>
---


# Résumé apprentissage par renforcement

<div class="dense-list">

- Données: percepts et récompenses occasionnelles
- Le plus difficile
- 3 designs
- Model P et utilité U
- « Model-free » → action-utilité Q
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
- État de l’art : Deep NN = espace idéal
- Accélération de la convergence: tricks multiples
- CFR
- Q Learning + théorie des jeux
- Équilibres de Nash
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

<p class="notebook-reference">Référence : <a href="https://github.com/jsboige/CoursIA/blob/main/MyIA.AI.Notebooks/ML/ApprentissageParRenforcement/PostTraining/RLPT-01-PPO-RLHF-Petit-Modele-Python.ipynb">RLPT-01-PPO-RLHF-Petit-Modele-Python.ipynb</a> (RLHF sur LLM, from scratch).</p>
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

- **Mesuré dans RLPT-03-Reward-Hacking** (même modèle, décodage glouton, 8 exemples par mesure) : l’exactitude vaut **0,00** en mode entraînement et **0,75** en mode évaluation.
- **Le raffinement** : avant d’attribuer un écart de score au modèle de récompense, il faut contrôler le protocole de mesure. Ici, le seul mode du modèle, `train()` ou `eval()`, fait passer l’exactitude de 0 à 0,75 ; cela ne démontre pas à lui seul un *reward hacking*.

<!-- Bradley-Terry : modèle probabiliste de préférence, base de l'InstructGPT reward model -->

<p class="notebook-reference">Référence : <a href="https://github.com/jsboige/CoursIA/blob/main/MyIA.AI.Notebooks/ML/ApprentissageParRenforcement/PostTraining/RLPT-03-Reward-Hacking-Python.ipynb">RLPT-03-Reward-Hacking-Python.ipynb</a> (limites du reward model).</p>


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

<p class="notebook-reference">Références : <a href="https://github.com/jsboige/CoursIA/blob/main/MyIA.AI.Notebooks/ML/ApprentissageParRenforcement/RL-06c-PPO-Depuis-Zero-Python.ipynb">RL-06c-PPO-Depuis-Zero-Python.ipynb</a>, <a href="https://github.com/jsboige/CoursIA/blob/main/MyIA.AI.Notebooks/ML/ApprentissageParRenforcement/PostTraining/RLPT-04-DPO-Offline-contre-GRPO-Online-Python.ipynb">RLPT-04-DPO-Offline-contre-GRPO-Online-Python.ipynb</a>.</p>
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

<p class="notebook-reference">Références : <a href="https://github.com/jsboige/CoursIA/blob/main/MyIA.AI.Notebooks/GenAI/PostTraining/PT-04-grpo-Python.ipynb">PT-04-grpo-Python.ipynb</a>, <a href="https://github.com/jsboige/CoursIA/blob/main/MyIA.AI.Notebooks/GenAI/PostTraining/PT-05-rlvr_verifiable_rewards-Python.ipynb">PT-05-rlvr_verifiable_rewards-Python.ipynb</a>, <a href="https://github.com/jsboige/CoursIA/blob/main/MyIA.AI.Notebooks/ML/ApprentissageParRenforcement/PostTraining/RLPT-02-GRPO-Minimal-Python.ipynb">RLPT-02-GRPO-Minimal-Python.ipynb</a>.</p>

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
- Entraînement de stratégies de trading algorithmiques sur crypto monnaies.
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

- **Cours ML appliqué** : `ML/DataScienceWithAgents/02-ML-Cours/` — workflow, arbres, biais-variance, régularisation, PAC
- **Théorie formelle (Lean)** : `ML/learning_theory_lean/` — PAC, perceptron, flot de gradient
- **ML.NET** (C#) : `ML/ML.Net/` — classification, régression, clustering
- **Reinforcement Learning** : `ML/ApprentissageParRenforcement/` — CartPole, DQN, Stable Baselines3
- **Algorithmes génétiques** : `Sudoku/Sudoku-03-Genetic-Python.ipynb`, `Search/Part1-Foundations/Search-05-GeneticAlgorithms-Python.ipynb`
- **Deep Learning et GenAI** : `GenAI/` — transformers, diffusion, LLMs
- **Post-training LLM** : `GenAI/PostTraining/` — SFT, DPO, GRPO, RLVR
- **Probabilités et inférence** : `Probas/` — Infer.NET, réseaux bayésiens

<!-- Notebooks disponibles dans MyIA.AI.Notebooks/ -->


---
layout: end
---


# Merci

- Jean-Sylvain Boige
- jsboige@myia.org

