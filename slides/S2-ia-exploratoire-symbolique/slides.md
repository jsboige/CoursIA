---
theme: ../theme-ia101
title: "Intelligence Artificielle - IA Exploratoire et Symbolique"
info: IA 101 - Recherche, algorithmes génétiques, logique, SMTs
paginate: true
drawings:
  persist: false
transition: slide-left
mdc: true
layout: cover
---


# C# IA exploratoire et symbolique

- C# et Intelligence Artificielle - I
- Recherches non informée et informée
- Algorithmes génétiques
- Logique propositionnelle
- Logique du premier ordre
- SMTs


---


# Sommaire

- Qu'est-ce que l'intelligence artificielle ?
- Racines, histoire et état de l'art
- Structure des agents rationnel
- Intelligence exploratoire
  - Comment chercher la solution à un problème ?
- Intelligence Symbolique
  - Comment utiliser le raisonnement et les mathématiques ?
- Intelligence probabiliste
  - Comment agir dans l'incertitude ?
- Intelligence Multi-Agents
  - Comment tenir compte des autres?
- Apprentissage
  - Comment utiliser les données et l'expérience ?
- Application: le langage naturel

<img src="./images/img_001.jpg" alt="Panorama des approches de l'IA : probabiliste, multi-agents, apprentissage, langage naturel" style="display:block; margin:10px auto; width:100%; max-height:40px; object-fit:contain; margin:2px auto -34px;">



---


# Sommaire

- Agents rationnels
  - Structure
  - Intelligences
  - Environnement
  - Architecture
- Intelligence exploratoire
  - Résolution de problèmes
  - Exploration non informée
  - Heuristiques et exploration informée
  - Exploration locale
  - TP: algorithmes génétiques
- Intelligence symbolique
  - Logiques et raisonnement
  - Logique propositionnelle
  - Logique du premier ordre
  - TP: Solveur SMT


---


# Qu'est-ce que l'intelligence artificielle?

- Définitions multiples de l'intelligence et de l'IA
- Concevoir != comprendre
- Définition mouvante:
  - Automates → Calculateur → Algorithmes → Bases de connaissances → Systèmes experts → Systèmes probabilistes → Apprentissage profond → ?
- 4 types d'approches:
  - Penser comme l'homme
  - Penser de façon rationnelle
  - Agir comme l'homme
  - Agir de façon rationnelle
  - Notre angle principal: « Agir de façon rationnelle »
  - Conception d'agents



---


# Les fondements de l'IA

- **Philosophie** : Logique, méthodes de raisonnement, esprit physique, apprentissage, langage, raison
- **Maths** : Représentation formelle et preuve, algorithmes, calcul, (in)décidabilité, complexité, probabilités
- **Economie** : Utilité, théorie des jeux, la décision, agents économiques rationnels
- **Biologie** : Intelligence naturelle et animale
- **Neurosciences** : Substrat physique de l'activité mentale
- **Psychologie** : Comportement, Perception cognition, contrôle moteur, techniques expérimentales
- **Informatique** : Origines, ordinateurs puissants et logiciels
- **Théorie du contrôle** : Maximiser une fonction objective dans le temps
- **Linguistique** : Représentation de connaissances, grammaire

<img src="./images/img_002.png" alt="Disciplines fondatrices de l'IA : psychologie, informatique, théorie du contrôle, linguistique" style="display:block; margin:10px auto; width:100%; max-height:165px; object-fit:contain; margin:2px auto -34px;">


---


# Histoire succincte

- **1943** : McCulloch & Pitts: le cerveau comme un circuit logique
- **1950** : Turing "Computing Machinery and Intelligence"
- **1956** : Rencontre de Dartmouth : "Artificial Intelligence"
- **1950-70** : Enthousiasme des débuts
  - **1950s** : Premiers programmes, Samuel (jeu de dames), Newell & Simon (théoricien logique), Gelernter (moteur géométrique), Lisp (Clojure: 2007)
  - **1965** : Robinson: Algorithme complet de raisonnement
  - **1970s** : L'IA découvre la complexité calculatoire. La recherche sur les réseaux de neurones calle
  - **1969-79** : Systèmes à base de connaissance (s. experts)
- **1980s** : L'IA devient une industrie (robotique, vision)
- **1986** : Retour des réseaux de neurones (rétropropagation)
- **1990s** : L'IA devient une science (neats vs scruffies, Maths)
- **1995** : L'émergence d'agents intelligents, diagnostic, GAs
- **2000s** : Data mining, reconnaissances, apprentissage bayésien, web sémantique
- **2010s** : Big data, deep learning, chatbots, smart contracts, cloud, architectures hybrides

<img src="./images/img_003.png" alt="Chronologie de l'IA des années 1990 aux années 2010 : agents, data mining, deep learning" style="display:block; margin:10px auto; max-width:100%;">

<style scoped>
/* Quatorze puces puis une figure pleine largeur : la derniere puce « 2010s »
   s'ecrivait sur le pied de page et la ligne suivante sortait du canvas.
   Mesure `scan_slidev_overflow --threshold 0.0005 --rows 10` : ink 0.0090. */
:deep(ul) { font-size: 0.72em !important; }
:deep(li) { margin: 0 !important; line-height: 1.12 !important; }
img { max-height: 110px !important; }
</style>


---


# 1950 : ce que le texte de Turing propose

Turing ne définit pas la pensée : il **remplace la question**.

<div style="border-left:3px solid rgba(128,128,128,0.45); padding-left:0.6em; margin:0.35em 0; font-style:italic;">
« I propose to consider the question, "Can machines think?" » … « Instead of attempting such a definition I shall replace the question by another. »
</div>

Deux programmes cohabitent dans le même article :

- **simuler l'adulte** — la voie suivie jusqu'aux grands modèles de langue ;
- **simuler l'enfant** (§7, <em>Learning Machines</em>) : « Instead of trying to produce a programme to simulate the adult mind, why not rather try to produce one which simulates the child's? »

Il formule lui-même l'objection décisive — <em>Lady Lovelace's Objection</em> : « The Analytical Engine has no pretensions to originate anything. » Sa réponse n'est pas une preuve : c'est le programme de l'enfant.

<div style="font-size:0.72em; opacity:0.85; margin-top:0.6em; border-top:1px solid rgba(128,128,128,0.4); padding-top:0.35em;">
Regard contemporain — M. Gromov, entretien Jaimungal (<a href="https://www.youtube.com/watch?v=010zB6EpJYQ">010zB6EpJYQ</a>, 00:08:18–00:08:30) : « Mathematic of Turing, it's almost common sense, except that it's brought to fruition mathematically. »<br>
Source : A. M. Turing, <em>Computing machinery and intelligence</em>, <em>Mind</em> 59 (1950), 433–460.
</div>


---


# Etat de l'art

- **1997** : Echecs - Deep Blue bat Garry Kasparov
- Preuve de conjectures mathématiques irresolues (Robbins)
- Vol / Conduite / marche autonome
- Systèmes de gestion logistique et de planification (guerre du Golfe)
- NASA: système embarqué de planification des opérations des vaisseaux
- **2007** : Jeu de dames résolu, Backgammon également
- Trading algorithmique (85% du volume en 2012)
- **2010** : Explosion du deep-learning
  - ImageNet: performances quasi humaines
- **2014** : GANS - Les réseaux de neurones deviennent imaginatifs
- **2016** : Jeu de Go - AlphaGo bat Lee Sedol (Google). TPUs (Google, Nvidia etc.)
- **2018** : Alpha zero - apprentissage par renforcement (Go/Echecs/Shogi)
- **2017** : Poker - Libratus bat les joueurs professionnels, puis Deep CRM
- **2019** : Deepmind: Starcraft 2, Pluribus
- **2022** : Stable-Diffusion, ChatGPT
- **2023** : Llama, Llama 2, Mistral
  - **2025** : Qwen, Deepseek, Wan
- **2010** : Traitement du langage naturel
  - LinkedData: sémantisation du web
  - Raisonneurs et bases de connaissance (IBM Watson, Maths etc.)
  - Proverb: expert en mots croisés, arg techs,
  - Transformers: OpenAI: GPT2, Google: Bert
  - Bots conversationnels: Un nouveau paradigme UX

<div class="image-row">
<img src="./images/img_004.jpg" height="100" alt="DARPA">
<img src="./images/img_005.jpg" height="100" alt="ImageNet">
</div>


---


# Les agents

- Un agent est une entité qui
  - perçoit son environnement par des capteurs
  - et agit sur lui par des effecteurs.
- Abstraction:
  - **Fonction d'agent: de l'historique des perceptions (percepts) vers les actions:**
    - [f: P* A]

<img src="./images/img_006.png" alt="Fonction d'agent : de l'historique des perceptions vers les actions" style="display:block; margin:10px auto; width:100%; max-height:285px; object-fit:contain; margin:2px auto -34px;">



---


# Les agents rationnels

- « La bonne action »: celle qui maximise le succès.
- **Mesure de la performance**
  - Critère objectif de succès.
- **Maximisation de la mesure de performance**
  - A partir de la suite de percepts et de l'état de connaissance.
- Rationnel != omniscient
- Réactivité, Proactivité
- Exploration = modification des percepts
- Interaction, Autonomie
  - Comportement issu de l'expérience
- **Environnement limité:**
  - la rationalité parfaite n'est souvent pas atteignable.
  - Objectif = les meilleures performances (compte tenu des ressources disponibles)



---


# Intelligences

- **Procédurale**
  - Automates
  - Algorithmes
- **Exploratoire** : Recherche de chemin, Escalades, Arbres de jeux, Satisfaction de contraintes
- **Symbolique** : Raisonnement, Bases de connaissances, Solveurs, Planificateurs, Smart-contracts
- **Probabiliste** : Modèles graphiques, Réseaux de décision, Politiques Markoviennes, Théorie des jeux

<div class="image-row">
<img src="./images/img_007.jpg" height="150" alt="Intelligence procedurale">
<img src="./images/img_008.png" height="150" alt="Automates">
<img src="./images/img_009.jpg" height="150" alt="Algorithmes">
</div>

<style scoped>
/* La classe `image-row` n'a aucun style dans ce deck : les trois figures
   s'empilaient, chacune en pleine largeur, et des la deuxieme le bas du canvas
   etait franchi. L'attribut HTML `height="150"` est ecrase par le CSS de l'image
   qui impose la largeur. Mesure : ink 0.1020. */
:deep(.image-row) { display: flex !important; gap: 10px !important; align-items: flex-start !important; justify-content: center !important; }
:deep(.image-row img) { height: 150px !important; width: auto !important; max-width: 32% !important; object-fit: contain !important; }
</style>


---


# Intelligences (suite)

<div class="image-row grid grid-cols-3 gap-6 items-start justify-center max-w-3xl mx-auto">
<img src="./images/img_010.jpg" height="180" alt="Intelligence exploratoire">
<img src="./images/img_011.png" height="180" alt="Intelligence symbolique">
<img src="./images/img_012.jpg" height="180" alt="Intelligence probabiliste">
</div>


---


# Intelligence de la recherche

**Type :** Exploratoire

| Inférence | Modèles | Apprentissage | Agents |
|---|---|---|---|
| Recherche de chemin | Cartes heuristiques | Apprentissage de carte | Fondés sur des buts |
| | | Meta-learning | |
| Exploration locale | Modèles paramétriques | Descente de gradient | Fondés sur un modèle |
| | | Algorithmes génétiques | Agents Evolutifs |
| Satisfaction de contraintes | Modèles de contraintes | Meta-heuristiques | |


---


# Intelligence de la pensée logique

**Type :** Symbolique

| Inférence | Modèles | Apprentissage | Agents |
|---|---|---|---|
| Raisonnement | Bases de connaissances | Apprentissage inductif | Fondés sur des connaissance |
| | | Apprentissage déductif | Fondés sur des hypothèses |
| | | Solveurs SMTs | Agents optimiseurs |
| | Plans | Planificateur | Fondés sur des buts |
| | Smart-contracts | Maintenance de la vérité | Agents certifiants |


---


# Intelligence de l'incertitude

**Type :** Probabiliste

| Inférences | Modèles | Apprentissage | Agents |
|---|---|---|---|
| Inférence Bayésienne | Modèles graphiques | Apprentissage Bayésien | Agents diagnostic |
| | Réseaux de décision | Système expert | Fondés sur l'utilité |
| Recherche de politique | Processus de Markov | Apprentissage par renforcement | Agents politiques |
| Analyse stratégique | Modèles stratégiques | Minimisation de regret | Agents stratégiques |


---


# Environnement de tâche

- **Description PEAS:**
  - **P**erformance
  - **E**nvironnement
  - **A**effecteurs (Actuators)
  - **S**enseurs (Capteurs)
- **Exemple: Taxi**
  - **Performance:**
    - Prudent, rapide, légal, confortable, rentable
  - **Environnement:**
    - Route, trafic, piétons, clients, véhicule
  - **Effecteurs:**
    - Volant, accélérateur, frein, clignotants, klaxon
  - **Capteurs:**
    - caméras, sonar, accéléromètre, GPS, Lidar, clavier etc.



---


# Environnement de tâche (exemples)

<img src="./images/img_013.png" alt="Agents et environnements de tâche : capteurs en entrée, effecteurs en sortie, exemples" style="display:block; margin:10px auto; max-width:100%;">



---


# Types d'environnement

- **Complètement vs partiellement observable**
  - Etats de l'environnement
- **Déterministe vs stochastique**
  - Evolution complètement déterminée par l'état précédent et les actions
  - Déterministe sauf actions des autres = stratégique
- **Episodique vs séquentiel**
  - Episodes atomiques indépendants
- **Statique vs Dynamique**
  - Change pendant la délibération (score = semi-dynamique)
- **Discret vs continu**
  - Atomicité des états, du temps, des percepts, des actions
- **Agent simple vs multiagent**
  - Concurrentiel vs coopératif
  - Communication vs aléatoire
- **Connu vs inconnu**
  - Monde réel → cas complexes



---


# Agent réflexe

- Pas de mémoire
- Percepts courants
- Règles
  - Conditions / Actions

![w:500 center](./images/img_014.png)



---


# Agent réflexe fondé sur un modèle

- Etat du monde
- Historique des percepts
- Mémoire du changement

![w:500 center](./images/img_015.png)



---


# Fonctionnement interne des agents

- Représentation de la connaissance importante
- **Niveau de représentation des Etats**
  - **Atomique** : Indivisible
  - **Factorisé** : Propriétés
  - **Structurée** : Modèle
- **Compromis**
  - Flexibilité vs complexité

<img src="./images/img_016.png" alt="Niveaux de représentation de l'environnement : atomique, factorisée, structurée" style="display:block; margin:10px auto; max-width:100%;">



---
layout: section
---



# Questions?


---
layout: section
---



# Intelligence exploratoire

- Recherches non informée et informée
- Jeux
- Problèmes à satisfaction de contraintes


---


# Agent fondé sur des buts

- Réactif → Délibératif
- Exploration du Futur, séquences d'actions
- Recherche, planification

![w:550 center](./images/img_017.png)



---


# Résolution de problèmes

- Quel est l'objectif à atteindre ?
- Quelles sont les actions possibles ?
- Quel est la représentation de l'état courant?


---


# Exemple: Itinéraire

- En vacances en Roumanie; le vol part demain de Bucharest
- **Etat initial**
  - Actuellement à Arad.
- **Test de but**
  - Etre à Bucharest
  - ou implicite (échecs)
- **Formuler le problème**
  - Etats: plusieurs villes
  - **Actions: conduire** d'une ville à l'autre
- **Cout de chemin**
- **Trouver la solution:**
  - Séquence de villes
  - e.g., Arad, Sibiu, Fagaras, Bucharest
  - Solution optimale = cout minimal

<img src="./images/img_018.png" alt="Formulation d'un problème : actions de conduite entre villes et coût de chemin" style="display:block; margin:10px auto; width:100%; max-height:48px; object-fit:contain; margin:2px auto -34px;">

<!-- Illustration : carte de Roumanie avec chemins explores par A* -->


---


# Exemple Abstraction: Assemblage robotique

![w:500 center](./images/img_019.png)

- **Etats:** Coordonnées réelles des joints du robot et des objets
- **Test de but:** Objet assemblé
- **Etat initial:** Pièces détachées, bras au repos
- **Actions:** Mouvement continu des joints du bras robotique
- **Cout de chemin:** temps d'exécution


---


# Problème jouet: Les 8 reines

![w:350 center](./images/img_020.png)

- **Etats:** Disposition de 0-8 reines
- **Test de but:** 8 reines sont présentes, et aucune n'est menacée
- **Etat initial:** Echiquier vide
- **Actions:** Poser une reine
- **Cout de chemin:** N.A
- **Note:** Meilleure formulation: une reine par colonne, de gauche à droite, légale.
  - 1,8 × 10<sup>14</sup> positions (dur) → 2057 positions (facile)


---


# Arbre d'exploration

- **Idée de base:**
  - Exploration de l'espace des états en générant les successeurs des états déjà explorés
  - Développement des états
- Ensemble des Nœuds feuilles = Frontière d'exploration
- Choix des nœuds à développer = Stratégie d'exploration

<!-- Demo : PathFinding.js pour visualiser BFS et DFS en temps reel -->


---
layout: two-cols
---



# Stratégies d'exploration non informée


- Les stratégies non informées (aveugles) utilisent uniquement la définition du problème
- Stratégies d'exploration en largeur
- Stratégies d'exploration en profondeur
- **Complexité distincte:** Où sont mes clés?
- **Variantes**
  - Bidirectionnelle


::right::


<img src="./images/img_021.png" width="380" alt="Parcours en largeur d'un arbre A-G en quatre étapes : la racine, puis chaque niveau de gauche à droite">
<img src="./images/img_022.png" width="380" alt="Parcours en profondeur d'un arbre A-O en trois étapes : une branche descendue jusqu'au bout, puis retour en arrière">
<img src="./images/img_023.png" width="380" alt="Recherche bidirectionnelle : deux arbres radiaux, issus du départ et du but, qui se rejoignent">



---


# Les missionnaires et cannibales

- Les missionnaires et cannibales doivent traverser la rivière
- Pas plus de 2 personnes en même temps sur la barque
- Si + de cannibales que de missionnaires d'un côté ou l'autre
  - ils se font manger

![Illustration du probleme des missionnaires et des cannibales](./images/img_024.png)

<style scoped>
/* Le theme plafonne toute image de paragraphe a 65vh (702 px sur un canvas de
   1080) : le titre, quatre lignes de puces et cette figure ne tiennent pas
   ensemble, et le
   bas de l'illustration sortait du canvas. Mesure : ink 0.6790.
   L'image n'est atteignable par AUCUN selecteur de ce bloc (ni `img`, ni
   `:deep(img)`, ni une classe porteuse, ni l'attribut `width`, ni un style
   inline : cinq iterations, encre inchangee). Le levier qui reste est donc le
   bloc de puces, qui lui repond : on lui rend la hauteur dont la figure a
   besoin. */
:deep(li) { font-size: 0.8em !important; margin: 0 !important; line-height: 1.2 !important; }
:deep(ul) { margin-bottom: 0 !important; }
</style>


---


# Stratégies d'exploration informée

- Les stratégies informées utilisent des connaissances du problème en plus de sa définition
- **Exploration par le meilleur d'abord**
  - Exploration gloutonne
  - Algorithme A*
- **Stratégies d'exploration locale**
- **Idée:** utiliser une fonction d'évaluation pour chaque nœud
  - Heuristique = estimation du coût depuis n au but
  - Ex: Distance à vol d'oiseau de n à Bucarest
  - Estimation de la « désirabilité »
- On développe les nœuds non explorés les plus désirables
- **Principe**
  - On tri les nœuds en ordre décroissant de désirabilité

<img src="./images/img_025.png" alt="Exploration informée : fonction d'évaluation développant les nœuds les plus désirables" style="display:block; margin:10px auto; width:100%; max-height:100px; object-fit:contain; margin:2px auto -34px;">

<!-- Demo : comparaison visuelle Greedy vs A* sur PathFinding.js -->


---


# Méthodes d'exploration locale

- Souvent, le chemin ne compte pas, le but est la solution
- Espace des états = ensemble de configurations complètes
- Trouver une configuration satisfaisant des contraintes (ex 8 reines)
- On peut utiliser une méthode d'exploration locale
  - On conserve un simple état « courant », qu'on tente d'améliorer
- **Avantages:**
  - Peut fonctionner dans des espaces de grande taille ou infinis
- **Exemple:** 8 reines

![w:600 center](./images/img_026.png)


---


# Paysage de l'espace des états

- **Problèmes d'optimisation :**
  - Objectif = trouver le meilleur état selon une fonction objectif
- Utilité du paysage de l'espace des états

![w:700 center](./images/img_027.png)


---


# Sophistications évolutionnistes

- **Problèmes :**
  - On peut rester bloquer sur un optimum local
- **Solutions:**
  - Escalade stochastique – Recuit simulé
    - Exemple: le carton de babioles
  - Exploration en faisceaux
    - Exemple: Perdus en foret
- **Combinaison = Sélection/intelligence naturelle**
  - Algorithmes génétiques
    - Population
    - Génétique
    - Combinaisons
    - Mutations
    - Phénotype
    - Fonction d'adaptation

<img src="./images/img_028.png" alt="Combinaison d'algorithmes et d'intelligence naturelle — figure 1 de 2" style="display:inline-block; margin:0 6px -34px; max-height:70px; object-fit:contain; max-width:47%; vertical-align:middle;">
<img src="./images/img_029.png" alt="Combinaison d'algorithmes et d'intelligence naturelle — figure 2 de 2" style="display:inline-block; margin:0 6px -34px; max-height:70px; object-fit:contain; max-width:47%; vertical-align:middle;">

<!-- Demo : visualisation convergence dans le notebook GeneticSharp -->


---


# Jeux vs Exploration

- **Environnements:**
  - multi-agents
  - concurrentiels
- **Classe de jeux la plus étudiée (échecs, Go…)**
  - Alternés
  - Déterministes
  - A somme nulle (h1 = -h2)
  - A information parfaite
- Progrès récents: jeux à information imparfaite (Libratus, StarCraft 2)
- **Difficulté**
  - Imprédictibilité → arbre d'exploration complet
  - Souvent impraticable, solution optimale impossible
- **Performance critique:**
  - temps → victoire


---


# Arbre de jeu

- **Ex: Morpion**
  - Etat initial S0
  - Joueurs Max, Min
  - Actions = coups
  - Résultat(s,a)
  - Test-Terminal(s) : Fin de partie
  - Utilité(s,p) = Score final de p
- **Techniques**
  - Minimax, élagage Alpha-Beta
  - Exploration avec arrêt + évaluation heuristique
- **Techniques probabilistes**
  - Expectiminimax, méthodes de Monte-Carlo

<img src="./images/img_030.png" alt="Panorama des techniques de résolution, dont les techniques probabilistes" style="display:block; margin:10px auto; width:100%; max-height:110px; object-fit:contain; margin:2px auto -34px;">


---


# Problèmes à satisfaction de contraintes (CSPs)

- **Problème standard d'exploration**
  - L'état est une « boite noire », toute structure qui implémente:
    - la fonction successeur
    - la fonction heuristique
    - le test de but
- **CSP:**
  - Etat défini par des variables à valeurs dans des domaine
  - Test de but défini par des contraintes spécifiant les valeurs acceptables pour les variables
  - Permet l'utilisation de méthodes générales
    - plus puissantes que les algorithmes standards d'exploration

<img src="./images/img_031.png" alt="Problème de satisfaction de contraintes : formulation standard d'exploration" style="display:block; margin:10px auto; width:100%; max-height:185px; object-fit:contain; margin:2px auto -34px;">


---
layout: two-cols
---



# Exemple: coloration de carte


- **Contexte:**
  - Régions adjacentes → couleurs ≠
  - Théorie des graphes: 4 couleurs (Ici: 3)
- **Définition:**
  - Variables WA, NT… Domaines Di = \{R, V, B\}
  - Contraintes : WA ≠ NT etc.
- **Techniques**
  - Exploration avec heuristiques
    - Minimum de valeurs restantes
    - Variable la + contraignante
    - Valeur la – contraignante
    - Ex: le coffre de voiture
  - Inférence
    - Mise en cohérence des domaines
    - Ex: Sudoku


::right::


<img src="./images/img_032.png" width="380" alt="Carte d'Australie découpée en sept régions à colorier">
<img src="./images/img_033.png" width="380" alt="Coloration pas à pas : Australie-Occidentale en rouge, Territoire du Nord en vert, Australie-Méridionale en bleu">
<img src="./images/img_034.png" width="380" alt="Coloration en commençant par la région la plus contrainte : Australie-Méridionale en bleu, Territoire du Nord en vert, Queensland en rouge">
<img src="./images/img_035.png" width="380" alt="Choix de la valeur du Queensland : le rouge laisse une valeur à l'Australie-Méridionale, le bleu n'en laisse aucune">

<style scoped>
/* Quatre figures empilees a 380 px dans la colonne de droite : la troisieme
   rangee de la sequence sortait sous le canvas. Mesure : ink 0.0070.
   `max-height` par figure, la largeur suit le rapport d'aspect. */
img { max-height: 125px !important; width: auto !important; }
</style>



---


# Structure des problèmes

- **Idée:** décomposition d'un problème en sous-problèmes
- Composantes connexes du graphe: sous-problèmes indépendant
  - Ex: Tasmanie vs Australie continentale
- Rare mais structure d'arbre aussi efficace
  - faire apparaitre l'arbre
- **Choix des bonnes variables:**
  - ensemble coupe-cycle (cutset, ex: SA)
  - Ou bien: décomposition en arbre de sous problèmes connexes
  - Résolution d'arbre sur les variables partagées
- Structure des domaines également intéressante
  - **Ex: coloration: n! permutations équivalentes** symétrie de valeurs
  - Contrainte de rupture de symétrie
    - ex: ordre alphabétique: NT<SA<WA

<img src="./images/img_036.png" alt="Symétries en coloration de graphe : n! permutations équivalentes — figure 1 de 2" style="display:inline-block; margin:0 6px -34px; max-height:90px; object-fit:contain; max-width:47%; vertical-align:middle;">
<img src="./images/img_037.png" alt="Symétries en coloration de graphe : n! permutations équivalentes — figure 2 de 2" style="display:inline-block; margin:0 6px -34px; max-height:90px; object-fit:contain; max-width:47%; vertical-align:middle;">


---
layout: section
---



# Intelligence symbolique

- Logique propositionnelle
- Logique du premier ordre
- Agents fondés sur la connaissance
- Planification


---
layout: two-cols
---



# Représentation et logique


- **Représentation de connaissance**
  - Forme manipulable par la pensée / l'ordinateur
- **Base de connaissance (KB)**
  - = énoncés dans un langage formel
- **Langage de représentation:**
  - **Syntaxe:** séquences possibles de symboles
  - **Sémantique:** faits auxquels les énoncés correspondent
- **Raisonnement:**
  - Conséquence logique ← inférence
- **Propriétés:**
  - **Correction:** préserve la validité sémantique
  - **Cohérence / consistance:** Pas de contradiction
  - **Complétude:** Dériver tout ce qui est valide
- **Problème:**
  - Gödel: théorèmes d'incomplétude


::right::


<img src="./images/img_038.png" width="380" alt="Conséquence logique : α ⊨ β si et seulement si M(α) est inclus dans M(β), deux ensembles de modèles emboîtés">
<img src="./images/img_039.png" width="380" alt="Sémantique : les énoncés ont pour conséquence d'autres énoncés, comme les aspects du monde réel en causent d'autres">
<img src="./images/img_040.png" width="380" alt="Utilisateur, ordinateur et monde : l'utilisateur fournit des énoncés, l'ordinateur rend des conclusions">



---


# Types de logiques

- **Ontologie:** étude de ce qui existe
- **Epistémologie:** étude de ce qui peut être connu
- **Logique propositionnelle**, **logique du premier ordre**, **d'ordre supérieur**
- **Logiques modales** (dont la **logique temporelle**)
- **Logiques polyvalentes**, **logiques probabilistes**, **logique floue**, **théorie des probabilités**
- **Logiques non-monotones**

| Langage | Position ontologique | Position épistémologique |
|---------|----------------------|--------------------------|
| Logique propositionnelle | faits | vrai/faux/inconnu |
| Logique du premier ordre | faits, objets, relations | vrai/faux/inconnu |
| Logique temporelle | faits, objets, relations, temps | vrai/faux/inconnu |
| Théorie des probabilités | faits | degré de croyance ∈ [0,1] |
| Logique floue | faits + degré de vérité ∈ [0,1] | intervalle de valeur connu |


---
layout: two-cols
---



# Logique propositionnelle


- **Syntaxe**
  - Constantes (V,F)
  - Symboles
  - Connecteurs
- **Sémantique**
  - Tables de vérité


::right::


<img src="./images/img_041.png" width="380" alt="Grammaire BNF de la logique propositionnelle et priorité des opérateurs : ¬, ∧, ∨, ⇒, ⇔">
<img src="./images/img_042.png" width="380" alt="Table de vérité des connecteurs logiques pour P et Q">
<img src="./images/img_043.png" width="380" alt="Diagrammes de Venn de P ∨ Q, P ∧ Q, P ⇒ Q et P ⇔ Q">

<style scoped>
/* Trois figures empilees a 380 px : les diagrammes de Venn de la derniere
   rangee sortaient du canvas. Mesure : ink 0.1870. */
img { max-height: 170px !important; width: auto !important; }
</style>



---


# Règles d'inférence

- **Objectif de l'inférence logique:**
  - Vérifier qu'un énoncé est une conséquence de la KB, i.e. un théorème
- Inférence par la preuve: utilisation de règles de dérivation cohérentes pour produire une chaîne de conclusions conduisant au but
- **Exemple de règles cohérentes**
  - **RÈGLE : PRÉMISSES ⊢ CONCLUSION**
  - Modus Ponens : A, A → B ⊢ B
  - Introduction du Et : A, B ⊢ A ∧ B
  - Élimination du Et : A ∧ B ⊢ A
  - Double négation : ¬¬A ⊢ A
  - Résolution d'unité : A ∨ B, ¬B ⊢ A
  - Reductio ad absurdum : A → B ⊢ ¬(A ∧ ¬B)
  - Résolution : A ∨ B, ¬B ∨ C ⊢ A ∨ C


---


# Procédures d'inférence

- **Inférence naturelle**
  - 1 Humide - Prémisse - "Il fait humide"
  - 2 Humide → Chaud - Prémisse - "S'il fait humide, il fait chaud"
  - 3 Chaud - Modus Ponens(1,2) - "Il fait chaud"
- **Chainages avant**
  - Raisonnement par les données
- **Chainage arrière**
  - Raisonnement par les buts
  - Ex: Où ai-je mis mes clés?
- **Autres procédures**
  - Résolution
  - DPLL (la plus populaire)
  - => Solveurs SAT
  - Satisfaction d'énoncés en logique Prop.


---


# Logique du premier ordre

- La logique du premier ordre modélise le monde en termes de:
  - **Objets:** des choses avec des identités individuelles
    - Etudiants, cours, société, voitures
  - **Propriétés** des objets qui les distinguent des autres objets
    - bleu, oval, pair, large
  - **Relations** qui existent entre les ensembles d'objets
    - Frère de, plus grand que, en dehors de, partie de, a la couleur, se passe après, possède, visite, précède
  - **Fonctions:** relations avec une valeur résultat pour des données entrées
    - père de, meilleur ami, deuxième moitié, un de plus que
- **Quantificateurs:**
  - Il existe x : ∃x
  - Pour chaque x : ∀x
- **Règles :** (∃x) étudiant(x) ∧ intelligent(x) = "Il y a un étudiant intelligent"


---


# Exemple: investigation

- **Enoncé**
  - « la loi stipule que c'est un crime pour un américain de vendre des armes à des nations hostiles. La Corée du Nord, un ennemi de l'Amérique, possède des missiles et tous ses missiles lui ont été vendus par le colonel West, qui est américain »
- **Traduction de l'énoncé**
  - Missile(x) ET Possède(Corée, x) => Vend(West, x ,Corée)
  - Missile(x) => Arme(x)
  - Enemy(x,America) => Hostile(x)
  - Américain(x) ET Arme(y) ET Vend(x,y,z) ET Hostile(z) => Criminel(x)
- **Solution par chainage avant**


---
layout: two-cols
---



# Agents fondé sur des connaissances


- **Exemple: le Wumpus**
  - Jeux de rôle simpliste
  - A inspiré le démineur et les JDR
- **Environnement:**
  - Grille 4*4 de salles à explorer
- **But/Performance:**
  - **Trouver l'or et sortir** sans dommages
- **Actions:**
  - **Avancer, tourner, saisir,** tirer, sortir
- **Percepts:**
  - Odeur, brise, lueur, choc, cri


::right::


<img src="./images/img_044.png" width="380" alt="Monde du Wumpus : grille 4 × 4 avec puits, brises, odeurs et or">
<img src="./images/img_045.png" width="380" alt="Connaissances de l'agent arrivé en (2,3) dans le monde du Wumpus">
<img src="./images/img_046.png" width="380" alt="Légende de la grille : A agent, B brise, L lueur, OK case sûre, P puits, O odeur, V visitée, W Wumpus">

<style scoped>
/* Trois figures empilees a 380 px sous douze puces : la seconde table
   (coordonnees de la grille Wumpus) sortait sous le canvas. Mesure : ink 0.0330. */
img { max-height: 170px !important; width: auto !important; }
</style>



---


# Solveurs Modulo Théorie et optimiseurs

- **Issus de SAT, rajoute:**
  - des théories arithmétiques
  - les quantificateurs du premier ordre
  - Certaines techniques de résolution d'équations ou d'optimisation mathématique
- **Très populaires**
  - Représentation + riche que SAT mais décidables = sweet spot
  - Ex: Vérification de circuits électronique et de code/protocoles critiques
- **Théories**
  - Egalité de fonctions, différences, arithmétique linéaire entière, rationnelle, réelle, tableaux, arithmétique non linéaire, vecteur de bits etc.
- **Outils**
  - **Solveurs:** Z3, Yices, Open SMT, MathSAT etc.
  - **Optimiseurs / solveurs:** MSF, OR-Tools
- **Exemple**
  - Linq To Z3 (interface C# pour Z3)

> **Demo** : voir `Sudoku/Sudoku-04-Z3.ipynb` pour une resolution complete en C#


---
layout: two-cols
---



# Argumentation


**Code de conduite**

- **Standards**
  - procédural efficace
  - éthique important
- **Principes de conduite intellectuelle**
  - Faillibilité
  - Recherche de la vérité
  - Clarté
  - Charge de la preuve
  - Charité
- **Arguments bien formés**
  - Structure, Pertinence, Acceptabilité, Suffisance, Réfutation
  - Suspension du jugement
  - Résolution


::right::


**Qu'est-ce qu'un argument?**

- **Une proposition supportée par**
  - d'autres propositions (= les prémisses)
  - le raisonnement
  - C'est la conclusion de l'argument
- **Argument ≠ Opinion**
- **Déduction vs Induction**
  - Déduction → nécessité logique
  - Induction → Corroboration
    - Prémisses particulières
  - Argument Moral → principe
  - Légal → loi, jurisprudence etc.
  - Esthétique → critère



---
layout: two-cols
---



# Analyse rhétorique


**Un bon argument**

- Respecte 5 critères
  - Structure bien formée
  - Prémisse pertinentes pour la vérité de la conclusion
  - Prémisses acceptables par une personne raisonnable
  - Prémisses suffisantes à démontrer la conclusion
  - Réfutable : réfutant les critiques anticipées
- **Renforcer un argument**
  - Balayer ces 5 critères


::right::


**Un argument fallacieux**

- Viole l'un des critères
- Taxonomie

<img src="./images/img_047.jpg" width="300" alt="Taxonomie des fallacies">

- Comment le dénoncer
  - Reconstruction standard
  - Contre-exemple absurde
  - Fair-play



---
layout: two-cols
---



# Application: Planification


**Expression de problème**

- Langage formel
- But à atteindre
- Listes des opérations

<img src="./images/img_048.png" width="350" alt="Langage formel planification">
<img src="./images/img_049.png" width="350" alt="Operations planification">


::right::


**Approches**

- Exploration des états, plans
- Calcul situationnel : Théorèmes en FOL
- Planification par contraintes
- Planification à Ordre partiel
- Décomposition hiérarchique

<img src="./images/img_050.png" width="300" alt="Diagramme planification">
<img src="./images/img_051.png" width="300" alt="Schema hiérarchique">



---
layout: two-cols
---



# Autres Applications


**Ingénierie de connaissances**

- Triplets, Ontologies
- Web sémantique
  - W3C

<img src="./images/img_052.png" width="280" alt="Ontologies web sémantique">

- Linked Data

<img src="./images/img_053.png" width="280" alt="Linked Data">


::right::


**Systèmes à maintenance de vérité (TMS)**

- Révision des croyances
- JTMS, ATMS: justice
- Générateurs d'hypothèses

**Smart-contracts**

- Cryptographie
- Blockchain
- Homomorphique
  - C(A+B) = C(A)+C(B)
  - Non-divulgation

<img src="./images/img_054.png" width="200" alt="Smart contracts">

<style scoped>
/* La colonne de gauche enchaine deux sections de puces et deux figures
   intercalees : la pile de couches « Trust / Proof / Logic / … » sortait sous le
   canvas, sa derniere ligne etant deja sur le pied de page. Mesure : ink 0.2110. */
img { max-height: 150px !important; width: auto !important; }
</style>



---
layout: section
---



# Questions?


---


# Pour aller plus loin : Notebooks

- **Exploration** : `Search/Exploration_non_informee_et_informee_intro.ipynb`
  - BFS, DFS, UCS, A* sur carte de Roumanie
- **Algorithmes génétiques** : `Sudoku/Sudoku-02-Genetic.ipynb`
  - `Search/Portfolio_Optimization_GeneticSharp.ipynb`
- **Z3 / SMT** : `Sudoku/Sudoku-04-Z3.ipynb`
- **Logique formelle** : `SymbolicAI/Lean/`
- **CSP** : `Search/CSPs_Intro.ipynb`, `Sudoku/Sudoku-03-ORTools.ipynb`


---
layout: end
---



# Merci

Jean-Sylvain Boige
jsboige@myia.org

> **Notebooks associes :** `MyIA.AI.Notebooks/Search/`, `MyIA.AI.Notebooks/Sudoku/`, `MyIA.AI.Notebooks/SymbolicAI/`
> Tutoriels exploration, algorithmes génétiques, CSP, Z3, logique formelle
