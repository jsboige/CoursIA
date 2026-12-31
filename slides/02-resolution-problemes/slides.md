---
theme: ../theme-ia101
title: "Intelligence Artificielle - Résolution de problèmes"
info: IA 101 - Résolution de problèmes
paginate: true
drawings:
  persist: false
transition: slide-left
mdc: true
layout: cover
---

# Résolution de problèmes

INTELLIGENCE ARTIFICIELLE -- II

- Explorations non informée et informée
  - Jeux
  - Problèmes à satisfaction de contraintes

---

# Plan du cours

<ol class="roman-list">
<li>Introduction</li>
<li><strong>Résolution de problèmes</strong></li>
<li>Bases de connaissances et logique</li>
<li>Raisonnement probabiliste</li>
<li>Apprentissage</li>
<li>Traitement du langage naturel</li>
<li>TP final projets trimestriels</li>
</ol>

---

# Sommaire

- **Agents de résolution de problèmes**
- **Résolution de problèmes par exploration**
  - Exploration non informée
  - Heuristiques et exploration informée
- **Exploration en situation d'adversité : les jeux**
  - Minimax et Alpha-Beta
  - Décisions imparfaites
- **Problèmes à satisfaction de contraintes**
  - Backtracking
  - Exploration locale
  - Structure des problèmes
- **TP** : Mise en oeuvre de l'exploration et de la satisfaction de contrainte dans un contexte ludique

---
layout: section
---

# Agents de résolution de Problèmes
---

# Agent fondé sur des buts

<img src="./images/img_001.png" style="position:absolute; top:80px; right:30px; height:340px;" alt="Agent fondé sur des buts" />

- **Réactif → Délibératif**
  - Exploration du Futur, séquences d'actions
  - Recherche, planification

- **Composants :**
  - États, Buts, Capteurs, Effecteurs
- **Questions clés :**
  - "Comment le monde evolue-t-il ?"
  - "Quel est l'impact de mes actions ?"
  - "À quoi ressemble le monde maintenant ?"
  - "Quelle action entreprendre maintenant ?"

---

# Résolution de problèmes

- Quel est **l'objectif** à atteindre ?
- Quelles sont les **actions** possibles ?
- Quelle est la **représentation** de l'état courant ?

<div style="display:flex; align-items:center; justify-content:center; gap:0; margin-top:24px;">
  <div style="background:#2563EB; color:white; font-weight:bold; padding:18px 20px; clip-path:polygon(0 20%, 15% 0, 100% 0, 100% 100%, 15% 100%, 0 80%); text-align:center; min-width:110px;">Etat<br>Initial</div>
  <div style="background:#9CA3AF; color:white; padding:18px 16px; clip-path:polygon(0 0, 85% 0, 100% 50%, 85% 100%, 0 100%); text-align:center; min-width:120px;">Actions</div>
  <div style="background:#9CA3AF; color:white; padding:18px 16px; clip-path:polygon(0 0, 85% 0, 100% 50%, 85% 100%, 0 100%); text-align:center; min-width:120px; opacity:0.7;"></div>
  <div style="background:#2563EB; color:white; font-weight:bold; padding:18px 20px; clip-path:polygon(0 0, 85% 0, 100% 20%, 100% 80%, 85% 100%, 0 100%); text-align:center; min-width:110px;">Etat<br>Final</div>
</div>

---

# Agents de résolution de problèmes

## Fonction Agent-Simple-Resolution-Problème

```
fonction Agent-Simple-Resolution-Probleme(percept) retourne une action
  persistante: seq (sequence d'actions, initialement vide)
               etat (description de l'etat courant du monde)
               but (initialement vide)
               probleme (formulation du probleme)
  etat <- Actualiser-Etat(etat, percept)
  si seq est vide alors
    but <- Formuler-But(etat)
    probleme <- Formuler-Probleme(etat, but)
    seq <- Explorer(probleme)
    si seq = echec alors retourner une action vide
  action <- Premier(seq)
  seq <- Reste(seq)
  retourner action
```

<img src="./images/img_002.png" alt="Schema de la boucle de l'agent de resolution de problemes : les percepts alimentent la formulation du but et du probleme, puis l'exploration, dont la sequence produite est consommee action par action" style="display:block; margin:4px auto 0; max-height:110px; width:auto; max-width:100%; object-fit:contain;">

---

# Exemple: Itineraire

<img src="./images/img_003.png" style="position:absolute; top:60px; right:20px; width:420px;" alt="Carte de Roumanie" />

- En vacances en Roumanie; actuellement à Arad.
- Le vol part demain de Bucharest
- **Formuler le but :**
  - Etre à Bucharest
- **Formuler le problème :**
  - **États** : plusieurs villes
  - **Actions** : conduire d'une ville à l'autre
- **Trouver la solution :**
  - Séquence de villes e.g., Arad, Sibiu, Fagaras, Bucharest

---

# Types de problèmes

- **Déterministes, complètement observables** → **problème à état simple**
  - L'agent sait exactement dans quel état il sera ; la solution est une séquence
- **Non-observable** → **problème sans capteur** dit conformant
  - L'agent peut ne pas savoir ou il est, la solution est une séquence
- **Non déterministe et/ou partiellement observable** → **problème de contingence**
  - Les percepts fournissent une **nouvelle** information à propos de l'état courant
  - Entrelacement &#123;calcul, action&#125;
- **Espaces d'états inconnu** → **problèmes d'exploration en ligne**

---

# Formulation de problèmes

Un **problème** est défini par les éléments suivants :

1. **Etat initial** e.g., "à Arad"
2. **Actions** ou **fonction successeur** S(x) = ensemble de paires actions - état
   - e.g., S(Arad) = &#123;(Arad → Zerind, Zerind), ... &#125;
   - AIMA : ActionsFunction et ResultFunction = **modèle de transition**
   - 1+2 = Espace des états → graphe → chemins
3. **Test de but**, qui peut être
   - *explicite*, e.g. x = "à Bucharest"
   - *implicite*, e.g. ÉchecEtMat(x)
4. **Coût de chemin** (optionnel, additif)
   - e.g., Somme des distances, Nombre d'actions executees, etc.
   - c(x,a,y) est le **coût d'étape**, (>= 0)

- Une **solution** est une séquence d'actions (chemin) qui conduit de l'état initial à un état but
  - **Optimale** = coût minimum

---

# Sélection d'un espace des états

- Le monde réel est très complexe
  - L'espace des états doit faire l'objet d'une **abstraction**
- **Etat** (abstrait) = ensemble d'états réels
- **Action** (abstraite) = combinaison complexe d'actions réelles
  - e.g. "Arad → Zerind" représente un ensemble de routes, détours, pauses etc.
  - Pour une réalisation garantie, chaque état réel "à Arad" doit conduire à un état réel "à Zerind"
- **Solution** (abstraite) = ensemble de chemins réels qui sont solutions dans le monde réel
  - Chaque action abstraite doit être plus "facile" que dans le problème réel
- **Problème jouet** : expérimenter avec les méthodes de résolution

---

# Exemple Abstraction: Assemblage robotique

<img src="./images/img_004.png" style="position:absolute; top:225px; right:30px; width:630px;" alt="Bras robotique" />

- **États** : Coordonnées réelles des joints du robot et des objets
- **Test de but** : Objet assemblé
- **Etat initial** : Pièces détachées, bras au repos
- **Actions** : Mouvement continu des joints du bras robotique
- **Coût de chemin** : temps d'exécution

---

<style scoped>
/* Figure absolue a droite (400 px) : le texte s'arrete avant elle. */
h1, ul { max-width: 480px; }
</style>

# Problème jouet: Le taquin

<img src="./images/img_005.png" style="position:absolute; top:60px; right:30px; width:400px;" alt="Le taquin 8-puzzle" />

- **États** : Position des 8 pièces + case vide
- **Test de but** : Etat == &#123; 0, 1, 2, 3, 4, 5, 6, 7, 8 &#125;
- **Etat initial** : La moitié des états possibles
- **Actions** : case vide → gauche, droite, haut, bas
- **Coût de chemin** : 1 par étape
- Note : puzzle à glissement de pièces : problèmes NP-complet (durs)

---

# Problème jouet: Les 8 reines

<img src="./images/img_006.png" style="position:absolute; top:120px; right:30px; width:260px;" alt="Les 8 reines" />

- **États** : Disposition de 0-8 reines
- **Test de but** : 8 reines presentes, aucune n'est menacee
- **Etat initial** : Échiquier vide
- **Actions** : Poser une reine
- **Coût de chemin** : N.A / 1 par étape
- **Meilleure formulation:** une reine par colonne, legale
  - 1,8 * 10^14 positions (dur) → 2057 positions (facile)

---
layout: section
---

# Résolution de Problèmes par Exploration
---

# Arbre d'exploration

## Idee de base

- Exploration simulée (hors ligne) de l'espace des états en générant les successeurs des états déjà explorés (**développement** des états)
- Ensemble des noeuds feuilles = **frontiere** d'exploration
- Choix des noeuds à développer = **stratégie** d'exploration

## Fonction EXPLORER-ARBRE

```
fonction EXPLORER-ARBRE(probleme) retourne une solution, ou echec
  initialiser la frontiere avec l'etat initial de probleme
  faire en boucle
    si la frontiere est vide alors retourner echec
    choisir un noeud feuille et l'enlever de la frontiere
    si le noeud contient un etat but alors retourner la solution correspondante
    developper le noeud choisi, en ajoutant les noeuds obtenus a la frontiere
```

---

# Arbre d'exploration: exemple

<div class="grid grid-cols-2 gap-4">
<div>
Arbre de recherche avec la racine **Arad** : développement des successeurs Sibiu, Timisoara, Zerind, puis de leurs propres successeurs.

- Noeuds en **tirets verts** : successeurs non encore développés (frontière)
- Les états répétés (Arad) apparaissent mais ne doivent pas être réexplorés

</div>
<div>

```
          Arad
       /   |    \
    Sibiu Timisoara Zerind
   / | | \   | \     | \
  A  F O Rv  A  L    A  O
  - frontier (tirets verts)
```

<small>
A=Arad, F=Fagaras, O=Oradea, Rv=Rimnicu Vilcea, L=Lugoj
</small>

</div>
</div>

<img src="./images/img_007.png" alt="Arbre d'exploration depuis Arad : successeurs developpes en trait plein, frontiere en tirets, etats repetes non reexplores" style="display:block; margin:4px auto 0; max-height:150px; width:auto; max-width:100%; object-fit:contain;">

---

# Exploration de graphe

## Idée de base

- États répétés → chemins avec boucle
- **Solution** : mémoire = ensemble exploré
- **Frontière** : sépare espace exploré et espace inconnu

## Fonction EXPLORER-GRAPHE

```
fonction EXPLORER-GRAPHE(probleme) retourne une solution, ou echec
  initialiser la frontiere avec l'etat initial de probleme
  initialiser l'ensemble des noeuds explores a vide
  faire en boucle
    si la frontiere est vide alors retourner echec
    choisir un noeud feuille et l'enlever de la frontiere
    si le noeud contient un etat but alors retourner la solution correspondante
    ajouter le noeud a l'ensemble des noeuds explores
    developper le noeud choisi, en ajoutant les noeuds obtenus a la frontiere
    seulement si ils ne sont ni dans la frontiere, ni dans l'ensemble explores.
```

---

# Infrastructure: États vs Noeuds

<img src="./images/img_010.png" style="position:absolute; top:140px; right:20px; width:340px;" alt="Structure d'un noeud" />

## États != Noeuds

- Un **Etat** : représentation de la configuration réelle
- Un **Noeud** : structure de données de l'exploration
  - état, parent, action, coût g(x), profondeur

## Fonction NOEUD-FILS

```
fonction NOEUD-FILS(probleme, parent, action) retourne un noeud
  retourner un noeud avec
    ETAT = probleme.Resultat(parent.Etat, action),
    PARENT = parent, ACTION = action,
    COUT-CHEMIN = parent.COUT-CHEMIN
                + probleme.COUT-ETAPE(parent.Etat, action)
```

<img src="./images/img_009.png" alt="Anatomie d'un noeud d'exploration : etat, parent, action, cout de chemin g et profondeur" style="display:block; margin:4px auto 0; max-height:80px; width:auto; max-width:100%; object-fit:contain;">

---

# Stratégies d'exploration

Une stratégie d'exploration définit l'ordre de développement des noeuds.

## Critères d'évaluation

- **Completude** : garantie d'obtenir une solution si elle existe
- **Optimalite** : garantie d'obtenir une solution de coût minimal
- **Complexité en temps** : ~ nombre de noeuds développés
- **Complexité en espace** : ~ nombre max de noeuds en mémoire

## Complexités s'évaluént selon

- **b** : facteur maximal de branchement dans l'arbre de recherche
- **d** : (depth) profondeur de la solution de moindre coût
- **m** : profondeur maximale de l'espace d'états (souvent infini)

---
layout: section
---

# Exploration Non Informée
---

# Stratégies d'exploration non informée

Les stratégies non informées (aveugle) utilisent uniquement la définition du problème.

## Stratégies d'exploration en largeur

- **BFS** : En largeur d'abord (Breadth First Search)
- **UCS** : A coût uniforme (Uniform Cost Search)

## Stratégies d'exploration en profondeur

- **DFS** : En profondeur d'abord (Depth First Search)
- **DLS** : En profondeur limitée (Depth Limitéd Search)
- **IDS** : Iterative en profondeur (Iterative Depth Search)

## Variantes

- Bidirectionnelle

<small>**Corpus** — implémentations Python+C# comparées dans [`Search-02-Uninformed-Python.ipynb`](https://github.com/jsboige/CoursIA/blob/main/MyIA.AI.Notebooks/Search/Part1-Foundations/Search-02-Uninformed-Python.ipynb) (BFS, UCS, DFS, DLS, IDS, bidirectionnelle sur taquin et graphe Roumanie). Les notebooks de cette famille (Search-01 à Search-09b) documentent les variantes et leurs complexités mesurées.</small>

---

# Exploration en largeur d'abord (BFS)

- Développé les noeuds les **moins profonds** en premier
- La frontière est une **queue** (File ou FIFO)

<div style="display:flex; gap:16px; align-items:flex-start; margin-top:14px;">
<div style="flex:1; background:#0f172a; color:#e2e8f0; border-left:4px solid #2563EB; border-radius:6px; padding:8px 14px; font-size:0.66em; line-height:1.4;">
<strong style="color:#60a5fa;">Notre implémentation</strong> · <code style="color:#93c5fd;">Search-02-Uninformed-Python.ipynb</code> → <code style="color:#93c5fd;">breadth_first_search()</code>
<pre style="margin:6px 0 0; background:transparent; color:#e2e8f0; font-family:monospace; white-space:pre-wrap;">frontier = deque([node])      # frontiere = file FIFO
explored = set()               # etats deja explores
while frontier:
    node = frontier.popleft()  # FIFO : le moins profond d'abord
    explored.add(node.state)</pre>
</div>
<img src="./images/img_bfs_arbre.png" style="width:46%; max-height:175px; object-fit:contain;" alt="Expansion BFS : noeuds developpes (plein) et frontiere en file FIFO (tirets verts)" />
</div>

<div style="margin:10px auto 0; max-width:78%; padding:8px 14px; background:#f1f5f9; border-left:4px solid #2563EB; font-size:0.62em; line-height:1.35;">
<strong>Pseudocode BFS</strong>
<pre style="margin:4px 0 0; background:transparent; color:#1e293b; font-family:monospace; white-space:pre-wrap;">frontiere ← file FIFO contenant le noeud initial
explore ← ensemble vide
tant que frontiere non vide :
    noeud ← defiler(frontiere)
    si but(noeud) : retourner solution(noeud)
    ajouter les fils non explores a la fin de frontiere</pre>
</div>

---

# Propriétés de l'exploration en largeur

<img src="./images/img_013.png" style="position:absolute; top:245px; right:20px; width:720px;" alt="Tableau complexité BFS" />

- **Complet** ? Oui (si b est fini)
- **Complexité en temps** ? O(b^(d+1))
- **Complexité en espace** ? O(b^(d+1))
  - chaque noeud est gardé en mémoire
- **Optimale** ? Oui si coût d'étape = 1
- L'**espace** est le plus gros problème

---

# Exploration à coût uniforme (UCS)

- Développé les noeuds les moins coûteux en premier
  - La frontiere est une queue triee par coût de chemin
- Equivaut à l'exploration en largeur d'abord si le coût d'étapes est uniforme
- En théorie de graphes = algorithme de Dijkstra

## Caractéristiques

- Complet? Oui, si coût d'étape >= epsilon
- Complexité en temps et en espace: O(b^(1+plafond(C*/epsilon)))
  - avec C* le coût d'une solution optimale
- Optimal ? Oui: les noeuds sont développés dans l'ordre des coût de chemin

---

# Exploration en profondeur d'abord (DFS)

<img src="./images/img_014.png" style="position:absolute; top:200px; right:20px; width:480px;" alt="Expansion DFS" />

- Développé les noeuds les **plus profonds** en premier
  - Frontiere = **Pile** (LIFO)
  - Branches explorees non conservees

## Caractéristiques

- **Complet ?** Non : profondeur infinie ou boucles
- **Temps** : O(b^m), mauvais si m >> d
- **Espace** : O(b^m) -- linéaire !
- **Optimal** : Non

## Variante : backtracking

- 1 seul successeur à la fois -> O(m) en espace
- Modifier l'état plutot que le copier

---

<style scoped>
.slidev-layout { font-size: 0.85em; }
</style>

# Exploration en profondeur limitée (DLS)

= Exploration en profondeur d'abord avec une profondeur limité l

- Les noeuds de profondeur l n'ont pas de successeur
- Complet si l >= d = diamêtre de l'espace des états

## Implementation récursive

```
fonction Exploration-Profondeur-Limitee(probleme, limite) retourne une solution, ou echec/arret
  retourner EPL-Recursive(Creer-Noeud(probleme.Etat-Initial), probleme, limite)

fonction EPL-Recursive(noeud, probleme, limite) retourne une solution, ou echec/arret
  si probleme.Test-But(noeud.Etat) alors retourner Solution(noeud)
  sinon si limite = 0 alors retourner coupure
  sinon
    arret_rencontre? <- faux
    pour chaque action dans probleme.Actions(noeud.Etat) faire
      fils <- Noeud-Fils(probleme, noeud, action)
      resultat <- EPL-Recursive(fils, probleme, limite - 1)
      si resultat = coupure alors arret_rencontre? <- vrai
      sinon si resultat != echec alors retourner resultat
    si arret_rencontre? alors retourner coupure sinon retourner echec
```

---

<style scoped>
.slidev-layout { font-size: 0.85em; }
h2 { font-size: 1.1em !important; margin-top: 0.3em !important; margin-bottom: 0.1em !important; }
</style>

# Exploration iterative en profondeur (IDS)

On augmente graduellement l

```
fonction Exploration-Iterative-Profondeur(probleme) retourne une solution, ou echec
  pour profondeur = 0 jusqu'a l'infini faire
    resultat <- EXPLORATION-LIMITEE-PROFONDEUR(probleme, profondeur)
    si resultat != arret alors retourner resultat
```

## Coût du même ordre que l'exploration en profondeur limitée

- Pour b = 10, d = 5: ~+10% (contre intuition)
  - N_DLS = 1 + 10 + 100 + 1,000 + 10,000 + 100,000 = 111,111
  - N_IDS = 6 + 50 + 400 + 3,000 + 20,000 + 100,000 = 123,456

## Caractéristiques

- Complet: Oui | Temps: O(b^d) | Espace: O(b*d) | Optimale: Oui si coût d'étape = 1

**Analogue :** Exploration iterative par allongement (ILS) pour coût uniforme

<img src="./images/img_016.png" alt="Approfondissement iteratif : l'exploration est relancee avec des limites croissantes, etage par etage" style="display:block; margin:4px auto 0; max-height:90px; width:auto; max-width:100%; object-fit:contain;">

---

# Exploration Bidirectionnelle

<img src="./images/img_017.png" style="position:absolute; top:120px; right:20px; width:380px;" alt="Recherche bidirectionnelle" />

## Quand on connait l'état but

- Double exploration vers l'aval et vers l'amont
- Intérêt : O(b^(d/2)) + O(b^(d/2)) est très inferieur à O(b^d)

## Exemple courant

- Logiciel de navigation GPS

## Difficultes

- Nécessite une fonction Prédécesseurs
- Contrôle de l'intersection
  - maintient de la frontiere, même en profondeur + hachage pour comparaison
  - + Solution non optimale même en largeur -> continuer pour trouver les raccourcis
- États buts complexes
  - Plusieurs états buts -> Etat but fictif en l'aval des états buts
  - Description implicite (ex: 8 reines) -> difficile

---

<style scoped>
/* police du cadre (#29716) */
.slidev-layout { font-size: 0.8em; }
</style>

# Résumé Exploration non informée

## Nécessite d'une abstraction du monde réel

## Varie des stratégies non informées

- En largeur = Queue
- En profondeur = Pile
- Compromis complexité espace vs temps
- Presence de cycles -> exploration de graphe

## Comparaison des explorations non informées

<img src="./images/img_018.png" alt="Tableau de comparaison des strategies d'exploration non informee, extrait de la diapositive de reference : completude, temps, espace et optimalite par strategie (largeur d'abord, cout uniforme, profondeur d'abord, profondeur limitee, profondeur iterative, bidirectionnelle)" style="display:block; margin:4px auto 0; width:850px; height:auto; max-width:100%; object-fit:contain;" />


---

# Les missionnaires et cannibales

<img src="./images/img_019.png" style="position:absolute; top:195px; right:20px; width:560px;" alt="Missionnaires et cannibales" />

- Les missionnaires et cannibales doivent traverser la riviere
- Pas plus de 2 personnes sur la barque
- Si + de cannibales que de missionnaires d'un cote
  - → les missionnaires sont manges

---
layout: section
---

# Exploration Informée
---

# Exploration gloutonne

<img src="./images/img_020.png" style="position:absolute; top:120px; right:20px; width:320px;" alt="Valeurs heuristiques h(n)" />

## Idee

- Utiliser une **heuristique** h(n)
  - = coût estime pour atteindre le but depuis n
  - f(n) = g(n) + h(n)
  - Développé le noeud avec le plus petit f(n)

## Caractéristiques

- Complet? Non, peut être piégé dans un maximum local
- Temps? O(b^m) mais un bon heuristique donne des bons résultats
- Espace? O(b^m)
- Optimal? Non

<img src="./images/img_021.png" alt="Fonction d'evaluation f(n) = g(n) + h(n) illustree sur la carte de Roumanie" style="display:block; margin:4px auto 0; max-height:85px; width:auto; max-width:100%; object-fit:contain;">

---

<style scoped>
/* Figure absolue a droite (330 px) : le texte s'arrete avant elle. */
.slidev-layout { font-size: 0.85em; }
h1, h2, ul { max-width: 560px; }
</style>

# Exploration A*

<img src="./images/img_022.png" style="position:absolute; top:110px; right:30px; width:330px;" alt="Triangle consistance A*" />

## Idee

- Eviter de développer les noeuds déjà coûteux
  - Minimisation du coût total estime de la solution

## Fonction d'évaluation f(n) = g(n) + h(n)

- g(n) = coût pour atteindre n
- h(n) = coût estime de n au but
- f(n) = coût total estime du chemin au but en passant par n

## Identique à UCS avec g+h au lieu de g

## Théorèmes

- Si h(n) est admissible, A* est optimal en exploration d'arbre
  - Demonstration par l'absurde en développant
- Si h(n) est consistante, A* est optimal en exploration de graphe
  - Demonstration: f est monotone puis par l'absurde en développant

---

# Caractéristiques de A*

<img src="./images/img_023.png" style="position:absolute; top:120px; right:20px; width:420px;" alt="Contours A* sur carte Roumanie" />

## Optimalite de A*

- Ajoute graduellement des "f-contours" de noeuds
- Le contour i à tous les noeuds avec f=f_i ou f_i < f_(i+1)

## Propriétés de A*

- Complet: Oui
  - Sauf s'il existe une infinite de noeuds avec f <= f(G)
- Complexité en temps: Exponentielle
- Complexité en espace: Idem
- Optimal? Oui (cf. théorèmes)
  - + optimalement efficace pour toute heuristique consistante donnee

## Limités

- Nombre d'états dans l'espace d'exploration des contours souvent exponentiel.
- Souvent, le principal problème est la mémoire

---

# Variations

## Exploration heuristique à mémoire limitée

- A* avec approfondissement itératif (IDA*)
  - Coupe: coût f le plus faible parmi les noeuds en depassement
- Exploration récursive par le meilleur d'abord (RBFS)
  - Espace en mémoire linéaire: valeur f du meilleur chemin alternatif
  - Recursion avec valeur rapportee: meilleure valeur f des enfants oublies
  - Mais exces inverse: trop peu de mémoire et trop de "redéveloppements"
- Utilisation de toute la mémoire disponible
  - MA* (A* sous contrainte de mémoire)
  - SMA* (simplified MA*)
    - On oublie quand plus de place disponible, le noeud le plus mauvais

## Exploration avec apprentissage

- Espace des états de metaniveau = états de l'algorithme d'exploration (noeuds, arbres etc.)
- Techniques d'apprentissage au metaniveau -> compromis entre coût de calcul et coût de chemin

---

# Effet de l'exactitude de l'heuristique

## Efficacité fonction de l'erreur absolue ou relative de l'heuristique

- Delta = h* - h, epsilon = (h* - h)/h*
- Complexité en O(b^epsilon*d) ou O(b^(epsilon*d)) à coût d'étape constant

## Facteur de branchement effectif b*

- Facteur de branchement équivalent sans heuristique (exploration à coût uniforme)
- Bonne indication de l'utilité globale de l'heuristique

## Dominance

- Si h1 et h2 admissibles et h2(n) >= h1(n) pour tout n, h2 domine h1
- Si h2 domine h1, h2 est meilleure

---

# Production d'heuristiques

## Problèmes relaxes

- Problème avec moins de restrictions = **problème relaxé**
- Coût exact = heuristique admissible
- Exemple du Taquin: h1 (nb pieces mal placees), h2 (distance Manhattan)

## Sous-problèmes

- Exemple: taquin (pieces 1,2,3,4)
- **Bases de données de motifs**: coût exact sous-problèmes = heuristique générale
- **Motifs disjoints** : question de l'additivité des heuristiques admissibles

## Apprentissage d'heuristiques

- Utilisation de l'expérience sur solutions connues
- Apprentissage inductif (ex: h(n) = c1*x1(n) + c2*x2(n))
- Domaine vaste: apprentissage = machine learning

---
layout: section
---

# Algorithmes d'Exploration Locale
---

# Algorithmes d'exploration locale

<img src="./images/img_043_local_search.png" style="position:absolute; top:120px; right:20px; width:320px;" alt="Exemple 8 reines avec échiquiers" />
## Objectif: but = solution (chemin secondaire)

- Espace états = configurations complètes (ex: 8 reines)

## Algorithme d'exploration locale

- Conserve un état "courant" à améliorer

## Avantages

- Peu de mémoire
- Fonctionne dans espaces grands/infinis

## Exemple: 8 reines

<img src="./images/img_024.png" alt="Exploration locale sur le probleme des 8 reines : une solution et ses voisines" style="display:block; margin:4px auto 0; max-height:60px; width:auto; max-width:100%; object-fit:contain;">

---

<style scoped>
/* police du cadre (#29716) */
.slidev-layout { font-size: 0.9em; }
</style>

# Paysage de l'espace des états

<img src="./images/img_025.png" style="display:block; margin:8px auto; max-height:25vh;" alt="Paysage espace des états" />

## Problèmes d'optimisation

- Objectif = meilleur état selon **fonction objectif**

## Utilité du paysage

- Recherche maximum (f = -h)
- **Complet**: trouve toujours un but
- **Optimal**: trouve maximum global

---

<style scoped>
/* police du cadre (#29716) */
.slidev-layout { font-size: 0.92em; }
</style>

# Exploration par escalade (HCS)

<img src="./images/img_028.png" style="position:absolute; top:120px; right:30px; width:200px;" alt="8 reines escalade" />

## Escalade par la plus forte pente

```python
retourne maximum local
  boucle courant <- voisin max valeur
  si voisin <= courant, retourner courant
```

## Exploration locale "gloutonne"

- Maxima locaux, crêtes, plateaux, paliers

## Solution: deplacement latéraux

- Nécessite de limités

## Escalade stochastique: premier choix aléatoire (incomplet)

## Escalade reprise aléatoire (complet)

<img src="./images/img_026.png" alt="Escalade : l'amelioration locale peut se bloquer sur un maximum local du paysage" style="display:block; margin:4px auto 0; max-height:100px; width:auto; max-width:100%; object-fit:contain;">

---

# Exploration par recuit simulé (SA)

<img src="./images/img_027.png" style="position:absolute; top:66px; right:30px; width:120px;" alt="Courbes temperature SA" />

## Idee : echapper aux maxima locaux

- Autoriser mauvais deplacements, diminuer leur frequence progressivement

## Code

```python
boucle t -> infini
  si T=1 retourner courant
  sinon -> voisin aléatoire
  DeltaE = voisin - courant
  suivant si DeltaE > 0
  sinon courant avec proba e^(DeltaE/T)
```

## Frequence <- temperature T

- T diminue doucement -> proba optimum global -> 1
- Utilise dans circuits, ordonnancement (ex: carton de babioles)

---

# Exploration locale en faisceau (LBS)

## Idee: suivre k états (ex: *Perdus en foret*)

- k états aléatoires, generation tous succes, sélection k meilleurs

## Transfere progressif ressources

- Risque: transfert trop rapide vers une petite region

## Variante: exploration en faisceau stochastique

- Analogue escalade stochastique; k choix aléatoire (proba = valeur)
- Analogue sélection naturelle -> GAs

---

# Algorithmes génétiques (GAs)

<style scoped>
.slidev-layout { font-size: 0.85em; }
h2 { font-size: 0.85em !important; margin-top: 0.2em !important; margin-bottom: 0 !important; }
.slidev-layout ul { margin-top: 0 !important; margin-bottom: 0.1em !important; }
.slidev-layout .slidev-code, .slidev-layout pre { font-size: 0.9em !important; line-height: 1.3 !important; }
</style>

## Variante faisceau stochastique

- Successeurs = combinaisons (approx reproduction)

## Population (individus, taille constante)

## Genes (recombinaison, mutations aléatoires)

## Phenotype (fonction d'adaptation: *fitness function*)

## Code

```
fonction ALGORITHME-GENETIQUE(population, FN-ADAPTATION) retourne un individu
  repeter
    nouvelle_population <- ensemble vide
    pour i = 1 jusqu'a TAILLE(population) faire
      x <- SELECTION-ALEATOIRE(population, FN-ADAPTATION)
      y <- SELECTION-ALEATOIRE(population, FN-ADAPTATION)
      enfant <- REPRODUCTION(x, y)
      si (petite probabilite aleatoire) alors enfant <- MUTATION(enfant)
      ajouter enfant a nouvelle_population
    population <- nouvelle_population
  jusqu'a ce qu'un individu soit suffisamment adapte, ou que suffisamment de temps se soit ecoule
  retourner le meilleur individu de population selon FN-ADAPTATION

fonction REPRODUCTION(x, y) retourne un individu
  n <- LONGUEUR(x); c <- nombre aleatoire compris entre 1 et n
  retourner AJOUTER(SOUS-CHAINE(x, 1, c), SOUS-CHAINE(y, c+1, n))
```

---

<style scoped>
.slidev-layout { font-size: 0.85em; }
/* 190px = 380px pour 2 figures ; >210px sort du canvas à 720px (mesuré diapo 46).
   À 190px : img_031 680x210 -> 615px de large, img_032 721x223 -> 614px ;
   +150px de colonne libellé +12px de gap = ~777px de rangée. À 230px, le bloc
   « Phénotype » était éjecté sous le canvas (commit 72c10a3e). Ne pas remonter
   sans re-mesurer l'encre au bas de la diapo (scanner slidev_overflow).
   2026-12-04 : img_031 remplacée par fig_ga_pipeline.svg (960x300, ratio 3,20
   contre 3,24) -> 480px de large à 150px de haut, soit 6px de moins que les
   486px de img_031 : la rangée « Génétique » passe de 648 à 642px, sous les
   777px mesurés. Emprise au DOM (?clicks=99, viewport 1400) : image en
   (210 ; 75,7) 480x150, bord droit a 690px du canvas. */
.slidev-layout img { height: 150px !important; width: auto !important; }
/* « Le but » (img_ga_8queens_solution.png, 706x795) : troisieme figure, ajoutee au
   deck (#23223) et absente du PPTX. Empilee sous les deux autres, elle tenait a
   110px au plus (190px etait mesure pour DEUX figures ; 160+160+110 = 430px
   tenait le canvas a 720px, 190x3 le depassait ; 2026-12-01 : 160 -> 150 px, la
   diapo debordait de 18 px du cadre), et sa legende incrustee etait illisible
   (regard du 2026-12-04 sur #29716 : 0,20x de l'asset, aucune taille ne la sauve
   dans cet empilement).
    2026-12-21 : la figure quitte le flux et prend la colonne de droite, sur la
   place libre a droite des deux rangees (figures jusqu'a 690px du canvas, filet
   du titre jusqu'a 932px). Les deux rangees de 150px ne bougent pas. Bloc en
   (732 ; 74) 200px de large, image 225px de haut (0,28x de l'asset), bord bas
   a 328px du canvas ; la puce « Diagramme » reste en flux sous la rangée
   « Phenotype ». Mesure au DOM (?clicks=99, viewport 1440), l'instrument
   comparant cette figure a l'echiquier de gauche de la figure du phenotype :
   H 40,8 % / W 20,4 % du cadre, ratios 1,20 / 1,20. */
.slidev-layout img.but-solution { height: 225px !important; }
h2 { margin-top: 0.2em !important; margin-bottom: 0.1em !important; }
</style>

# Algorithme génétique pour les 8 reines

<div style="display:grid; grid-template-columns:150px 1fr; gap:12px; align-items:center; margin:2px 0;">
<span style="font-weight:600; font-size:1.15em;">Génétique</span>
<img src="./images/fig_ga_pipeline.svg" alt="Algorithme génétique: population, fitness, sélection, crossover, mutation" />
</div>

<div style="display:grid; grid-template-columns:150px 1fr; gap:12px; align-items:center; margin:2px 0;">
<span style="font-weight:600; font-size:1.15em;">Phénotype</span>
<img src="./images/img_032.png" alt="Croisement 8 reines" />
</div>

- Diagramme: 3 échiquiers (addition de deux, résultat)

<div style="position:absolute; top:74px; right:48px; width:200px;">
<div style="font-weight:600; font-size:1.15em; margin-bottom:6px;">Le but</div>
<img src="./images/img_ga_8queens_solution.png" class="but-solution" alt="Solution du problème des 8 reines : huit reines dont aucune ne se menace" />
</div>

---
layout: section
---

# Exploration Locale - Espaces Continus
---

# Exploration locale d'espaces continus

<img src="./images/img_033.gif" style="position:absolute; top:130px; right:20px; width:280px;" alt="Trajectoires optimiseurs SGD" />

<div class="dense-list dense-list--tight">

## États définis par des variables réelles

## Problèmes de discontinuites

- Une solution = Discretisation des voisinages

## Pente pour l'escalade = gradient du paysage

- Parfois résolution analytique de nabla f = 0 (rare)
- Si valable localement: x <- x + alpha * nabla f
  - alpha = pas de l'étape
- Si pas analytique: gradient empirique
  - Exploration linéaire
    - alpha trop petit ou trop grand -> on double le pas jusqu'a observer une diminution
  - Méthode de Newton-Raphson
    - Formule de Newton pour trouver g(x) = 0 : x <- x - g(x) / g'(x)
    - En prenant pour g le gradient de f: x <- x - H^-1(x) nabla f(x)
      - avec H matrice Hessienne des derivees secondes de f
    - Méthodes modernes (RMSProp, ADAM)

## Optimisation sous contrainte

- Contraintes sur les variables
- Programmation linéaire
  - <- inegalites formant ensemble convexe (pas de trous)
  - Très etudie -> complexité polynomiale

</div>

<small class="corpus-note">**Corpus** — Hill / Recuit simulé / Beam / Algorithmes génétiques dans [`Search-04-LocalSearch-Python.ipynb`](https://github.com/jsboige/CoursIA/blob/main/MyIA.AI.Notebooks/Search/Part1-Foundations/Search-04-LocalSearch-Python.ipynb) (N-Queens, TSP). Métaheuristiques avancées dans [`Search-11-Metaheuristics-Python.ipynb`](https://github.com/jsboige/CoursIA/blob/main/MyIA.AI.Notebooks/Search/Part1-Foundations/Search-11-Metaheuristics-Python.ipynb) et le deep-dive [`Search-11b-Metaheuristiques-Deep-CSharp.ipynb`](https://github.com/jsboige/CoursIA/blob/main/MyIA.AI.Notebooks/Search/Part1-Foundations/Search-11b-Metaheuristiques-Deep-CSharp.ipynb) (parties 2-4). Programmation linéaire et espaces continus : [`Search-09-LinearProgramming-Python.ipynb`](https://github.com/jsboige/CoursIA/blob/main/MyIA.AI.Notebooks/Search/Part1-Foundations/Search-09-LinearProgramming-Python.ipynb).</small>

---
layout: section
---

# Extensions
---

# Exploration avec actions non déterministes

<style scoped>
/* La figure de l'aspirateur (345x286) occupe le coin bas-droit a partir de
   x = 615 px et y = 246 px du canvas 980x552 (mesure au DOM, ?clicks=99).
   Les listes restent a gauche de cette emprise : sans cette largeur max, la
   fin de la puce « Solutions cycliques ... » passait sous l'image. Defaut
   preexistant, vu a la verification visuelle du remplacement de l'image.
   L'arbre ET-OU est un SVG de 690x570 (#30396) : sa boite d'affichage est
   figee a 345x286, celle du media remplace — l'asset est le double de
   l'affichage, et l'emprise ne bouge pas. */
.slidev-layout ul { max-width: 560px; }
</style>

## Cf. cours précédent → utilité des percepts

- Solution != séquence → plan contingent ou stratégie

## Arbres ET-OU : entrelacement de nœuds

- Nœuds OU = Choix d'exploration classique
- Nœuds ET = "Choix" de l'environnement
- Solutions cycliques → possibilité d'étiquettes (tant que...)

## Ex: Aspirateur glissant

- Où l'action de déplacement peut échouer

<img src="./images/fig_andor_aspirateur.svg" style="position:absolute; bottom:20px; right:20px; width:345px; height:286px;" alt="Arbre ET-OU aspirateur glissant" />

---

# Exploration avec observations partielles

<style scoped>
.slidev-layout { font-size: 0.85em; }
</style>

## Cf. cours précédent → État pas situé précisément

- Analogue à non déterministe
- État de croyance : états physiques possibles

## Exploration sans observation : problème conformant

- Parfois parfaitement soluble. Ex : positionnement de pièces
- Idée → contraindre le monde
- N états physiques → 2^N états de croyance
- Modèle de transition → étape de prévision

## Exploration incrémentale

- → Arbres ET-OU complets

## Exploration avec observation

- Étape de prévision d'observations
- Étape de mise à jour

<img src="./images/img_035.png" style="position:absolute; bottom:20px; right:20px; max-height:45vh;" alt="Arbre états de croyance" />

---

# Exploration en ligne

<div class="dense-list">

## Entrelacement calcul et action

- Problèmes de découverte

## Ratio de compétitivité

- En temps, vis-à-vis d'un espace connu

## Il y a parfois des impasses

- Sinon l'espace est explorable sans risque

## Algorithmes

- DFS, Escalade avec reprise aléatoire
- Mémoire → estimation H de l'heuristique h
  - LRTA\* (learning real time A\*)

## Apprentissage

- De la "carte" (États)
- Du coût d'étape
- Des règles (transitions)

</div>

<img src="./images/img_036.png" style="position:absolute; top:60px; right:20px; max-height:40vh;" alt="LRTA* exploration en ligne" />

---

# LRTA\* — agent d'exploration en ligne

## Code

```text
fonction LRTA*-Agent(s') retourne une action
  entrées: s', un percept qui identifie l'état courant
  persistante: résultat, une table indexée par état et action
               H, une table d'estimation des coûts indexée par état
               s, a, l'action et l'état précédents, initialement nuls
  si Test-But(s') alors retourner stop
  si s' est un nouvel état (pas dans H) alors H[s'] ← h(s')
  si s n'est pas nul
    résultat[s, a] ← s'
    H[s] ← min_b Actions(s) COUT-LRTA*(s, b, résultat[s, b], H)
  a ← action b dans Actions(s) minimisant COUT-LRTA*(s', b, résultat[s', b], H)
  s ← s'
  retourner a
```

## Lecture

- `H` converge vers le coût réel : chaque visite met l'estimation à jour
- `résultat[s, a]` mémorise la transition observée — la « carte » se construit en explorant
- Compromis temps de calcul / déplacement : une action par percept

---

# Résumé Exploration Informée

<div class="dense-list">

## Heuristiques

- Admissibles
- Consistantes

## Meilleur d'abord

- Exploration Gloutonne (h)
- A* (g+h) + variantes limitées en mémoire

## Exploration Locale

- Paysage de l'espace d'états
- Escalade, Recuit simulé
- Exploration en Faisceau, stochastique, algorithmes génétiques

## Extensions

- Espaces continus -> gradients, programmation linéaire
- Actions Non déterministe -> Arbres Et-Ou
- Observations partielles -> prévisions, exploration en ligne

</div>

<small>**Corpus** — gloutonne / A* / heuristiques documentées dans [`Search-03-Informed-Python.ipynb`](https://github.com/jsboige/CoursIA/blob/main/MyIA.AI.Notebooks/Search/Part1-Foundations/Search-03-Informed-Python.ipynb) (comparaison BFS / gloutonne / A* sur taquin avec mesure de noeuds développés vs qualité de la solution). Variantes : [`Search-03b-PatternDatabases-Python.ipynb`](https://github.com/jsboige/CoursIA/blob/main/MyIA.AI.Notebooks/Search/Part1-Foundations/InformedSearch/Search-03b-PatternDatabases-Python.ipynb), [`Search-03c-LimitedDiscrepancySearch-Python.ipynb`](https://github.com/jsboige/CoursIA/blob/main/MyIA.AI.Notebooks/Search/Part1-Foundations/InformedSearch/Search-03c-LimitedDiscrepancySearch-Python.ipynb), [`Search-03d-WeightedAstar-Python.ipynb`](https://github.com/jsboige/CoursIA/blob/main/MyIA.AI.Notebooks/Search/Part1-Foundations/InformedSearch/Search-03d-WeightedAstar-Python.ipynb), [`Search-03e-AStar-Optimality-Lean-Python.ipynb`](https://github.com/jsboige/CoursIA/blob/main/MyIA.AI.Notebooks/Search/Part1-Foundations/InformedSearch/Search-03e-AStar-Optimality-Lean-Python.ipynb).</small>

---
layout: section
---

# Jeux vs Exploration
---

# Jeux vs Exploration

## Environnements

- multi-agents
- concurrentiels

## Classe de jeux la plus etudiee (échecs, Go)

- Alternes
- Déterministes
- A somme nulle (h1 = -h2)
- A information parfaite

## Difficulte

- Impr edictibilite -> arbre d'exploration complet
- Impraticable, solution optimale impossible
- Performance critique: temps -> victoire

---

# Arbre de jeu

<img src="./images/img_037.png" style="position:absolute; top:130px; right:10px; width:540px;" alt="Arbre de jeu morpion" />

## Ex : Morpion

- **Etat initial** S0
- **Joueurs** : Max, Min
- **Actions** : Coups
- **Résultat**(s,a) : Modèle de transition
- **Test-Terminal**(s) : Fin de partie
- **Utilité**(s,p) : Score final de p

---

# Minimax

<img src="./images/img_038.png" style="position:absolute; top:120px; right:20px; width:470px;" alt="Arbre Minimax" />

## Décisions optimales

- Espace Non déterministe
  - Stratégie contingente
  - Arbre Et-Ou
- 1 tour = 2 coups (Max, Min)

## Valeur Minimax

- Stratégie théorique optimale
- Les 2 joueurs jouent au mieux

## Formules Minimax

$$
\text{Minimax}(s)=\begin{cases}\text{Utilite}(s) & \text{si Test-Terminal}(s)\\[2pt] \max_{a\in\text{Actions}(s)}\ \text{Minimax}(\text{Resultat}(s,a)) & \text{si Joueur}(s)=\text{Max}\\[2pt] \min_{a\in\text{Actions}(s)}\ \text{Minimax}(\text{Resultat}(s,a)) & \text{si Joueur}(s)=\text{Min}\end{cases}
$$

---

# Algorithme Minimax

<img src="./images/img_minimax_arbre.png" style="position:absolute; top:120px; right:20px; width:420px;" alt="Arbre Minimax illustratif de profondeur deux : MAX choisit le maximum des valeurs MIN" />

<div class="dense-list">

## Faire "remonter" les valeurs Minimax

## Propriétés

- Complet? Oui (si l'arbre est fini)
- Optimal? Oui (avec adversaire optimal)
- Complexité en temps: O(b^m)
- Complexité en espace: O(b^m) (DFS)
- Échecs: b ~ 35, m ~ 100
  -> complètement infaillable

## Mais c'est la base de

- l'analyse mathematique des jeux
- meilleurs algorithmes

## Cadre Multi-joueurs

- Même approche
- Vecteurs Utilité
- Souvent, alliances naturelles

</div>

<div style="background:#0f172a; color:#e2e8f0; border-left:4px solid #7c3aed; border-radius:6px; padding:3px 10px; margin:4px 0 0; font-size:0.44em; line-height:1.05;">
<strong style="color:#c4b5fd;">Notre implémentation</strong> · <code style="color:#d8b4fe;">Search-06-AdversarialSearch-Python.ipynb</code> → <code style="color:#d8b4fe;">minimax()</code>
<pre style="margin:2px 0 0; background:transparent; color:#e2e8f0; font-family:monospace; white-space:pre-wrap;">if jeu.est_terminal(etat): return jeu.utilite(etat, joueur_max), None
# Pour chaque action : valeur = minimax(fils)[0]
# MAX choisit l'action de valeur max ; MIN, celle de valeur min
return meilleure_valeur, meilleure_action</pre>
</div>

---

<style scoped>
/* Figure absolue a droite (420 px) : le texte s'arrete avant elle. */
h1, .dense-list { max-width: 475px; }
</style>

# Élagage Alpha-Bêta

<img src="./images/img_040.png" style="position:absolute; top:190px; right:20px; width:420px;" alt="Élagage Alpha-Bêta" />

<div class="dense-list">

## Idee : Diminuer le nombre d'états à examiner

- Sans perdre l'optimalité
- Les branches mauvaises sont ignorées (élaguées)
  - alpha = meilleur coup pour Max
  - beta = meilleur coup pour Min

## L'ordre d'évaluation des coups est important

- Si l'ordre est "parfait":
  - la complexité devient O(b^(m/2))
  - facteur de branchement effectif sqrt(b)
  - profondeur double

## Approfondissement itératif : Heuristiques des coups de maître

## Permutations

- Certaines séquences distinctes sont équivalentes
- Maintiennent une table de transposition

## Exemple raisonnement au metaniveau

- Ex: raisonnement oriente buts ou autres types d'IA

</div>

---

# Décisions imparfaites

<img src="./images/img_042.png" style="position:absolute; top:130px; right:20px; width:360px;" alt="Formule ExpectiMinimax" />

<div class="dense-list">

## Approche

- Utilité -> Eval(s) heuristique
  - sur des états non terminaux
- Test de terminaison -> Cutoff(s)
  - ex: profondeur limité d_lim

## Fonction d'évaluation

- Cf. Humains <- attributs d'un état
- Classe d'équivalence -> valeur attendue (utilité pondérée)
- Mais trop de classes -> valeur matérielle -> fonction linéaire pondérée
  - Eval(s) = w1*f1(s) + w2*f2(s) + ... + wn*fn(s)
- Mais non indépendance des attributs -> fonction non linéaire
- Si pas d'expérience, possibilité d'apprentissage (1 fou = 3 pions!)

## Exploration avec arret

- Alpha Beta Iteratif pour respecter une limité de temps (+ ordre des coups)
- Problème des situation instables au cutoff (prise au prochain tour)
  - Solution = recherche de stabilite ("quiescence", ex: pas de prise)

</div>

---

# Techniques avancees

## Élagage avant (forward pruning)

- Idee : ignorer certains coups sans les évaluér
- **Dangereux** : pas de consideration des noeuds elagues
- **Beam search** : n meilleurs coups par tour
- **ProbCut** : probabilite que le noeud soit hors [α, β]

## Exploration vs Consultation

- Échecs -- **debuts** et **fins de partie** documentes :
  - **Debut** : consultation de **livres d'ouverture** + statistiques de bases de parties
  - **Fin** : utilisation d'une **politique** (correspondance directe coup optimal), exploration retrograde

## Leçon

- Combiner **exploration** (milieu de partie) et **consultation** (bibliothèques)
- Alpha Beta itératif pour respecter une limité de temps + ordre des coups
- Recherche de **quiescence** aux cutoffs instables

---

# Exploration d'arbre de Monte-Carlo (MCTS)

<div class="dense-list">

## Principe -- simulations statistiques

Pas d'heuristique d'évaluation : **remplacée par des rollouts** (simulations aléatoires jusqu'a fin de partie).

## Algorithme (boucle)

1. **Sélection** : descente guidee par une **politique de sélection** (compromis exploration / exploitation)
2. **Expansion** : creation d'un ou plusieurs noeuds enfants
3. **Simulation (rollout)** : jeu aléatoire jusqu'a résultat
4. **Retropropagation** : les noeuds parents voient leur compteur de victoires / visites incrémenté

## Politique de sélection -- UCB1

$$
UCB1 = \bar{X_i} + C \sqrt{\frac{\ln N}{n_i}}
$$

- `C` : constante empirique ou apprise (cf. **AlphaGo / AlphaZero**)
- Combinaison avec **heuristique** possible
- Critere de terminaison avancee (apprentissage par renforcement)

## Applications

Go, Échecs (AlphaZero), planification en jeux partiellement observables.

</div>

---

# Classes de Jeux complexes

<style scoped>
.slidev-layout { font-size: 0.85em; }
</style>

<div style="display:grid; grid-template-columns:1fr auto; gap:0 10px; align-items:center;">
<div>

## Jeux stochastiques

- Presence d'aléatoire (des, cartes)
- **Valeur Minimax esperee** :
  - Noeud chance intercale entre MAX et MIN
  - `EU(n) = Σ P(résultat) × Minimax(résultat)`
- Ex : Backgammon, Monopoly, jeux de cartes

</div>
<div>

<img src="./images/img_043.png" alt="Arbre de jeu avec noeuds MAX, CHANCE et MIN : les noeuds chance intercalent le hasard dans l'arbre minimax" style="max-height:150px; width:auto; max-width:100%; object-fit:contain;">

</div>
</div>

<div style="display:grid; grid-template-columns:1fr auto; gap:0 10px; align-items:center;">
<div>

## Jeux partiellement observables

- **Information cachee** : cartes adverses, positions non révélées
- **Etat de croyance** (belief state) : distribution sur états compatibles avec l'observation
- Décision optimale : maximiser l'utilité **moyennée sur la croyance**
- Ex : Poker, Bridge, jeux de guerre à brouillard de guerre

</div>
<div>

<img src="./images/img_044.png" alt="Arbre de jeu aux echecs partiellement observable : apres le coup Kc3, issues OK ou Illegal, puis Rc3 et Check" style="max-height:190px; width:auto; max-width:100%; object-fit:contain;">

</div>
</div>

## Defis

- **Explosion combinatoire** des états de croyance
- Approches modernes : **CFR** (Counterfactual Regret Minimization, Libratus/Pluribus au poker)

---

<style scoped>
.slidev-layout { font-size: 0.95em; }
h2 { font-size: 1.05em !important; margin-top: 0.25em !important; margin-bottom: 0.1em !important; }
li { margin: 0.1em 0; }
</style>

# Résumé -- Jeux

## Décisions optimales

- **Arbre de jeu** : états, actions, résultats, test terminal, utilité
- **Minimax** : valeur optimale, algorithme récursif
- **Alpha-Beta** : élagage pour réduire la taille de l'arbre explore

## Décisions imparfaites

- **Fonction d'évaluation heuristique** (linéaire pondérée des attributs)
- **Test d'arret** : complications liees à la stabilite et à l'horizon
- **Élagage avant** (beam search, ProbCut) : efficace mais dangereux
- **Consultation** et **politiques** pour debut et fin de partie

## Classes complexes

- **Jeux stochastiques** : valeur Minimax esperee (noeuds chance)
- **Jeux partiellement observables** : état de croyance
- **MCTS** : méthode générale qui scale à de très grands jeux (Go, Échecs, Poker)

<small>**Corpus** — Minimax / Alpha-Beta / décisions imparfaites documentés dans [`Search-06-AdversarialSearch-Python.ipynb`](https://github.com/jsboige/CoursIA/blob/main/MyIA.AI.Notebooks/Search/Part1-Foundations/Search-06-AdversarialSearch-Python.ipynb) (tic-tac-toe, othello avec élagage mesuré). MCTS : [`Search-07-MCTS-And-Beyond-Python.ipynb`](https://github.com/jsboige/CoursIA/blob/main/MyIA.AI.Notebooks/Search/Part1-Foundations/Search-07-MCTS-And-Beyond-Python.ipynb) (Go 9×9, UCB1, variantes PUCT/AlphaZero). Dancing Links pour contraintes denses : [`Search-08-DancingLinks-Python.ipynb`](https://github.com/jsboige/CoursIA/blob/main/MyIA.AI.Notebooks/Search/Part1-Foundations/Search-08-DancingLinks-Python.ipynb).</small>

---
layout: section
---

# Problèmes à Satisfaction de Contraintes
---

# Problèmes à satisfaction de contraintes (CSPs)

<img src="./images/img_047.png" style="position:absolute; top:140px; right:20px; width:300px;" alt="Carte Australie colorée" />

## Definition

- **Variables** X1, ..., Xn
- **Domaines** D1, ..., Dn
- **Contraintes** C1, ..., Cm

## Exemple : Coloration de carte

- Variables : WA, NT, Q, NSW, V, T, SA
- Domaines : &#123;rouge, vert, bleu&#125;
- Contraintes : WA != NT, NT != Q, SA != NSW, NSW != V, V != SA

<img src="./images/img_046.png" alt="Coloration de carte : une assignation complete ou deux regions voisines ne partagent jamais la meme couleur" style="display:block; margin:4px auto 0; max-height:60px; width:auto; max-width:100%; object-fit:contain;">

## Objectif

- Trouver une assignation complete satisfaisant toutes les contraintes

<img src="./images/img_045.png" alt="Probleme de satisfaction de contraintes : colorier la carte d'Australie sans deux regions voisines de meme couleur" style="display:block; margin:4px auto 0; max-height:50px; width:auto; max-width:100%; object-fit:contain;">

---

# CSP: Exemple cryptarithme

<img src="./images/img_049.png" style="position:absolute; top:120px; right:20px; width:280px;" alt="Graphe contraintes TWO+TWO=FOUR" />

## Variables

- F, T, U, W, R, O, X1, X2, X3

## Domaines

- &#123;0, 1, 2, 3, 4, 5, 6, 7, 8, 9&#125;

## Contraintes

- Alldiff(F,T,U,W,R,O)
  - O + O = R + 10
  - X1 + W + W = U + 10
  - X2 + T + T = O + 10
  - X3 + F + F = W + 10
- X1 != X2 != X3

## Recherche

- Essayer les valeurs pour F,T,U,W,R,O

---

# Résolution de CSPs: Génération et test

## Approche la plus simple

1. Générer une assignation complete aléatoire
2. Tester si elle satisfait toutes les contraintes
3. Recommencer jusqu'a succes

## Problème

- Nombre d'assignations: produit des domaines
  - Ex: coloration 7 pays -> 3^7 = 2187
  - Ex: 8 reines -> 64^8 = 2.8 * 10^14

---

# CSPs: Exploration avec backtracking

<img src="./images/img_050.png" style="position:absolute; top:130px; right:20px; width:420px;" alt="Arbre backtracking CSP Australie" />

## Exploration vs Inférence

- Exploration $\neq$ inférence
  - Sudoku = inférence uniquement

## Commutativité

- Les assignations de variables sont **commutatives**
  - [WA=rouge puis NT=vert] $\leftrightarrow$ [NT=vert puis WA=rouge]
  - $\rightarrow$ assignation d'1 seule variable par noeud
  - $\rightarrow$ $b=d$ et il y a $d^n$ feuilles

## Améliorations

- = DFS avec prise en compte de la commutativité
- **Heuristiques spécifiques:**
  - Prochaine variable à assigner ?
  - Prochaines valeurs du domaine ?
  - Quelles inférences ?
  - Comment éviter les assignations illégales ?

---

# CSPs: Propagation de contraintes

<img src="./images/img_053.png" style="position:absolute; top:130px; right:20px; width:420px;" alt="Forward Checking Australie" />

## Idee

- Réduire les domaines avant développement
- Si domaine vide -> échec immediat

## Techniques

- **Forward Checking**: Après assignation, éliminer les valeurs incompatibles des variables non assignees
- **Arc Consistency (AC)**: Pour chaque contrainte binaire (X,Y), éliminer les valeurs de X qui n'ont pas de support dans Y

## Algorithme AC-3

- Propage la coherence d'arc à travers le reseau de contraintes
- Très efficace mais complexe

---

# CSPs: Heuristiques de variables et valeurs

<img src="./images/img_054.png" style="position:absolute; top:140px; right:20px; width:360px;" alt="Reduction domaines AC" />

## Choix de variable (MRV, LCV)

- **Most Constrained Variable**: Variable avec le<br>plus petit domaine
- **Least Constraining Value**: Valeur qui élimine le<br>moins de choix pour les autres variables

## Choix de valeur (LCV)

- Choisir la valeur qui laisse le plus d'options aux voisins
- Maximise les chances de succes

<div style="display:grid; grid-template-columns:repeat(2,1fr); gap:6px; align-items:center; margin-top:8px;">
  <img src="./images/img_051.png" alt="Heuristique MRV : developper en priorite la variable au domaine le plus petit" style="max-height:110px; width:auto; max-width:100%; margin:0 auto; object-fit:contain;">
  <img src="./images/img_052.png" alt="Heuristique des degres : privilegier la variable qui contraint le plus de voisins" style="max-height:110px; width:auto; max-width:100%; margin:0 auto; object-fit:contain;">
</div>

---

# CSPs: Structure des problèmes

<img src="./images/img_055.png" style="position:absolute; top:120px; right:20px; width:240px;" alt="Décomposition arbre contraintes" />

## Décomposition en sous-problèmes

- **Composantes connexes** du graphe: sous-problèmes indépendants
  - Ex: Tasmanie vs Australie continentale
  - Complexité: si $c$ variables par sous-problème, $O(d^{n/c})$
    - Exponentielle $\rightarrow$ linéaire en $n$

## Structure d'arbre

- Rare mais structure d'arbre $\rightarrow$ résolution linéaire
  - **Cohérence d'arc dirigée (DAC):** tri topologique puis<br>DAC en $O(nd^2)$
  - Assignation sans retour arrière

---

# CSPs: Approximations et symétries

## Approximations de l'arbre

- **Coupe-cycle (cutset):** choix d'un ensemble coupe-cycle
  - Coupe-cycle minimal: NP-complet, mais bonnes heuristiques
- **Décomposition en arbre** de sous-problèmes connexes
  - Largeur d'arbre $w$ $\rightarrow$ $O(nd^{w+1})$

## Symétrie des valeurs

- Ex: coloration $\rightarrow$ $n!$ permutations équivalentes
- $\rightarrow$ Contrainte de rupture de symétrie<br>(ex: ordre alphabétique NT<SA<WA)

<img src="./images/img_056.png" alt="Coupe-cycle : retirer un petit ensemble de sommets rend le graphe de contraintes acyclique" style="display:block; margin:4px auto 0; max-height:110px; width:auto; max-width:100%; object-fit:contain;">

---

# CSPs: Exploration locale

<div class="dense-list">

## Algorithmes très efficaces

- Quand les solutions sont denses
- **Formulation par états complets:** modification d'une variable à la fois

## Heuristique Min-Conflicts

- Choix d'une valeur qui minimise le nombre de conflits
- N-reines: nombre d'étapes quasi constant (solutions denses)
- **Avantage:** changement du problème à la volée
  - Ex: trafic aérien et météo

## Plateaux et améliorations

- De nombreux plateaux $\rightarrow$ déplacements latéraux
- **Exploration taboue**
- **Pondération de contraintes:** poids mis à jour à chaque étape

## Hybridation CP + Métaheuristiques

- **Large Neighborhood Search (LNS):** relâchement partiel + réparation par CP
- Combinaison recherche locale stochastique + propagation de contraintes

</div>

---

# Techniques de résolution des CSPs

## Méthodes traditionnelles

- Backtracking + heuristiques
- Propagation de contraintes, Forward checking
- Exploration locale (min-conflicts)
- Backjumping

## Contraintes modernes et Hybridation

- Integration CP/SAT/SMT: Utilisation de techniques telles que Lazy Clause Generation pour apprendre les conflits
  - Exemple: Le solver CP-SAT de Google OR-Tools

- Hybridation avec métaheuristiques: Combinaison d'exploration locale (min-conflicts) avec des phases de reparation par CP
  - Large Neighborhood Search

---

# Domaines des CSPs

## Variables discrêtes

- Domaines finis: n variables, taille de domaine d -> O(d^n) assignations complètes
- Domaines infinis: Entiers, chaînes de caractères etc.
  - Ex: planification de cours
  - Besoin d'un langage de contraintes (DebutCours1 + 5 <= DebutCours2)

## Variables continues

- Exemple: Planifications des observation du Telescope Hubble
- Contraintes linéaires solubles en temps polynomial par la programmation linéaire

---

# Graphe de contraintes

<img src="./images/img_048.png" style="position:absolute; top:120px; right:20px; width:360px;" alt="Graphe contraintes Australie" />

## CSP Binaire: chaque contrainte relie 2 variables

## Graphe de contraintes

- Les noeuds sont les variables
- Les arcs sont les contraintes

## Exemple coloration

- Graphe avec noeuds (WA, NT, SA, Q, NSW, V, T)
- Arcs entre noeuds adjacents (e.g., WA-NT, NT-SA, SA-Q, etc.)

---

# Types de contraintes

<div class="dense-list">

## Unaires

- Contraintes à 1 variable (Ex: SA != vert)

## Binaires

- Contraintes impliquant 1 paire de variables (Ex: SA != WA)

## Globales ou d'ordre supérieur

- Contraintes avec 3 variables ou plus
- Ex: problèmes cryptarithmetiques
  - Variables: F T U W R O x X1 X2 X3
  - Domaines: &#123;0,1,2,3,4,5,6,7,8,9&#125;
  - Contraintes: Alldiff(F,T,U,W,R,O), O + O = R + 10, etc.

## Représentation

- Hypergraphe des contraintes
  - Xi sont des variables auxiliaires
  - Possible de réduire à des contraintes binaires (ex: Graphe Biparti)
  - Contraintes de préférences
    - CSP -> contraintes absolues
    - -> Problèmes à optimisation de contraintes (COP)

</div>

---

# CSPs courants

## Problèmes d'assignation

- Dits de "mariage"
- Ex: Quelles classes / projets sont attribués ?

## Problèmes de répartition

- Ex: Quelle classe est enseignée quand et où ?

## Autres domaines

- **Logistique:** tournées de véhicules, gestion d'entrepôts
- **Planification d'usines:** allocation de ressources
- Les problèmes en conditions réelles impliquent souvent des **variables continues**

---

# Applications et cas d'usage modernes

## Planification et ordonnancement

- Emploi du temps, scheduling industriel, allocation de ressources

## Logistique et transport

- Problèmes de tournees de vehicules (VRP), gestion d'entrepots

## Optimisation combinatoire

- Puzzles (Sudoku, n-queens, coloriage de graphes, configuration de produits)

## Planification en IA

- Planification de missions robotiques, satellites, et autres systèmes autonomes

---

# Résumé CSPs (1/2)

## Problèmes à satisfaction de contraintes

- Variables et domaines
- Graphes (binaires) ou hypergraphes des contraintes

## Techniques d'inférence

- Coherence de noeuds, d'arcs, K-coherence

## Exploration avec Backtracking

- Parcours en profondeur d'abord
- Couplage inférence + exploration
- Heuristiques de choix de variables et de valeurs
- Forward checking et Backjumping : orientent vers les conflits et accelerent la recherche
- Exploration locale : Min-Conflicts très efficace, même avec de nombreuses variables

---

# Résumé CSPs (2/2)

## Structure des problèmes et complexité

- **Coupe de cycle** : ideal pour réduire à un arbre (complexité linéaire)
- **Décomposition en sous-arbres** : pratique et courante, exploite les sous-ensembles connexes indépendants
- **Symétrie des valeurs** : éliminer les solutions symmetriques réduit l'espace de recherche

<small>**Corpus** — backtracking / forward-checking / propagation dans [`CSP-01-Fundamentals-Python.ipynb`](https://github.com/jsboige/CoursIA/blob/main/MyIA.AI.Notebooks/Search/Part2-CSP/CSP-01-Fundamentals-Python.ipynb) (coloriage Australie, cryptarithmes). Heuristiques MRV / LCV et AC-3 : [`CSP-02-Consistency-Python.ipynb`](https://github.com/jsboige/CoursIA/blob/main/MyIA.AI.Notebooks/Search/Part2-CSP/CSP-02-Consistency-Python.ipynb). Applications N-Queens / Send+More=Money / planification : [`App-01-NQueens-Python`](https://github.com/jsboige/CoursIA/blob/main/MyIA.AI.Notebooks/Search/Part3-Cas-pratiques/App-01-NQueens-Python.ipynb) et les autres cas pratiques dans `Search/Part3-Cas-pratiques/`. Contexte ludique : [`Sudoku-01-Backtracking-Python.ipynb`](https://github.com/jsboige/CoursIA/blob/main/MyIA.AI.Notebooks/Sudoku/Sudoku-01-Backtracking-Python.ipynb).</small>

---
layout: section
---

# TP
---

# TP

## PKP service web CSPs

Le TP de fin de semestre propose de coder un service web de résolution de CSPs — l'étudiant choisit une variante (backtracking, propagation, exploration locale) et la branche sur un problème de son choix. Le corpus fournit **plusieurs points d'entrée documentés** (cf. ancres in-slide dans les sections ci-dessus) : exploration informée, exploration locale, CSPs et Sudoku. Pour un démarrage rapide, [`App-01-NQueens-Python.ipynb`](https://github.com/jsboige/CoursIA/blob/main/MyIA.AI.Notebooks/Search/Part3-Cas-pratiques/App-01-NQueens-Python.ipynb) implémente déjà trois solveurs (backtracking, min-conflicts, CP-SAT via OR-Tools) et compare leur passage à l'échelle N=8, 10, 12.

---

<style scoped>
.slidev-layout { font-size: 0.78em; }
h2 { font-size: 1.05em !important; margin-top: 0.2em !important; margin-bottom: 0.1em !important; }
li { margin: 0.15em 0; }
p { margin: 0.3em 0; }
</style>

# N-Queens : ce que le corpus démontre

## Trois solveurs, trois profils de passage à l'échelle

Mesures relevées dans [`App-01-NQueens-Python.ipynb`](https://github.com/jsboige/CoursIA/blob/main/MyIA.AI.Notebooks/Search/Part3-Cas-pratiques/App-01-NQueens-Python.ipynb) (sorties de cellules exécutées : nœuds c15, Min-Conflicts c22 avec `seed=42`, CP-SAT c33, benchmark consolidé c36) :

| N | Backtracking simple | Backtracking FC+MRV | Min-Conflicts | CP-SAT (OR-Tools) |
|---:|---:|---:|---:|---:|
| 8 | 1,1 ms / 876 nœuds | 1,0 ms / 75 nœuds | 0,9 ms / 15 itérations | 40,6 ms |
| 50 | >30 s (hors table) | 51,5 ms | 264,6 ms / 152 itérations | 767,7 ms |
| 100 | — | — | 923 ms (benchmark c36) | 4,4 s · OPTIMAL (c33) |
| 500 | — | — | < 1 s (mesure cellule 26) | 60,3 s · UNKNOWN (borne 60 s atteinte, c33) |

## Ce qu'on en tire

- **MRV + Forward Checking** divisent par ~12 le nombre de nœuds dès N=8 (876 → 75), puis par ~1000× à N=16 (160 712 → 39) : c'est l'effet *propagation*, pas la *recherche*.
- **Min-Conflicts** reste sub-second jusqu'à N=500 mais perd la garantie de preuve d'optimalité : c'est l'*exploration locale*, brillante pour les grands N quand une solution suffit.
- **CP-SAT** est le seul qui franchit N=100 avec preuve d'optimalité (4,4 s, statut OPTIMAL) et énumère les 92 solutions de N=8 ; à N=500 il atteint sa borne de 60 s et rend UNKNOWN — la complétude n'est plus prouvée à cette taille. C'est l'effet *solveur général* (overhead constant ~30-40 ms sur les petites instances), pas l'algorithme dédié.
- Le **seuil de croisement** BT/Min-Conflicts (cellule 45) se situe autour de **N=12-14** : en deça, le backtracking gagne ; au-delà, l'exploration locale prend le relais.

Les notebooks Search/02 et suivants ne démontrent pas seulement *comment* coder un solveur — ils démontrent *quand* chacun devient le bon choix. C'est ce qu'attend le jury du TP PKP.

---

---
layout: end
---

# Merci

Jean-Sylvain Boige
JSBOIGE@myia.ORG
