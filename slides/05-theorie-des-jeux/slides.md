---
theme: ../theme-ia101
title: "Intelligence Artificielle - Théorie des jeux"
info: IA 101 - Théorie des jeux, analyse stratégique, mécanismes
paginate: true
drawings:
  persist: false
transition: slide-left
mdc: true
layout: cover
---

# Théorie des jeux

INTELLIGENCE ARTIFICIELLE -- V

- Analyse stratégique
- Jeux Bayésiens
- Théorie des mécanismes
- Jeux différentiels

---

# Plan du cours

- Introduction
- Résolution de problèmes
- Bases de connaissances et logique
- Incertitude et modèles probabilistes
- **Théorie des jeux** ← *vous êtes ici*
- Apprentissage
- Traitement du langage naturel
- Présentation projets

---
layout: default
---

# Environnement multi-agent : d'un seul décideur à plusieurs

- **Un seul décideur** : planification, synchronisation.
  - Plusieurs effecteurs, plusieurs corps (découplage).
  - Centralisé (état = pool) ou décentralisé.
- **Plusieurs décideurs** : théorie des jeux.
  - But commun ou buts propres : collaboration et/ou adversité.
  - Information parfaite ou imparfaite.
- **À un tour** : joueurs, actions, récompenses. Exemple : Morra à deux doigts.
  - Sur plusieurs tours, il faut aussi préciser qui observe quoi, et quand.

---
layout: default
---

# Interdépendances stratégiques : un objectif double

Un problème devient **stratégique** quand le résultat de chacun dépend des choix de tous, que leurs objectifs coïncident ou non.

- **Design d'agent** (optimisation de stratégie) : les règles sont données — quelle est la meilleure stratégie ?
- **Design de mécanisme** (*mechanism design*) : on choisit les règles — quelles sont les bonnes règles ?

**Pourquoi une théorie ?**

- Les maths deviennent vite compliquées : la théorie fournit des outils de comptabilité.
- Elle aide à reconnaître les situations analogues et les schémas habituels.

---
layout: default
---

# Optimiser sa stratégie : une solution est un profil rationnel

- Une stratégie est **pure** (un choix) ou **mixte** (randomisée).
- Une **solution** = un profil rationnel = une assignation de stratégies, une par joueur.
- **Von Neumann → maximin** : dans un jeu à somme nulle, chaque joueur maximise le gain qu'il est sûr d'obtenir contre la pire réponse adverse.
- **Changer les règles change la valeur** : rendre le jeu séquentiel l'encadre, $U(E,O) \leq U \leq U(O,E)$ — $E$ et $O$ sont les deux joueurs de Morra, pair et impair, $U$ le gain de $E$. Jouer en premier dévoile son choix ; jouer en second profite de l'information.

---
layout: image-overlay
---

# Morra : que garantit une stratégie ?

Chaque joueur choisit « one » ou « two » doigts. E reçoit 2 si les deux montrent un doigt, 4 si les deux montrent deux doigts, et -3 si les choix diffèrent ; O reçoit le gain opposé.

<img src="./images/img_001.png" alt="Matrice des gains de Morra et gains espérés de E selon la probabilité p de choisir one ; l'intersection marque p = 7/12 et U(E) = -1/12" style="display:block; margin:8px auto; height:290px; width:auto; max-width:100%; object-fit:contain;">

**Le maximin.** En pur, $-3 \leq U \leq 2$. En mixte, les deux bornes se rejoignent. Contre `one`, $E$ attend $2p-3(1-p)$ ; contre `two`, $-3p+4(1-p)$ ; l'égalité donne $p = 7/12$ sur « one », et $U(E) = -1/12$. [Modéliser Morra](https://github.com/jsboige/CoursIA/blob/main/MyIA.AI.Notebooks/GameTheory/GameTheory-01-Setup-Python.ipynb) · [Calculer le minimax](https://github.com/jsboige/CoursIA/blob/main/MyIA.AI.Notebooks/GameTheory/GameTheory-05-ZeroSum-Minimax-Python.ipynb).

---
layout: default
---

# Sommaire

- **Analyse stratégique** : jeux simultanés, stratégies mixtes, jeux séquentiels et répétés, jeux combinatoires, formes avancées, stratégies infinies.
- **Jeux bayésiens** : information incomplète, équilibres bayésiens parfaits, signalisation, regret contrefactuel (CFR).
- **Jeux coopératifs**, puis **conception de mécanismes** : enchères, votes, négociation.
- **Jeux différentiels** : équilibres, méthodes calculatoires.
- **Prolongements** : apprentissage multi-agents, jeux de programmes, jeux composés.
- **Du cours aux notebooks** : la série GameTheory et ses sous-séries — métajeux, dynamiques, coalitions, choix social.

---
layout: section
---

# Analyse stratégique

---
layout: default
class: gt-matrix
---

# Dilemme du prisonnier : stable, mais pour qui ?

Un **jeu simultané** se joue sans connaître le choix de l'autre ; sa **matrice de gains** donne, case par case, les gains **(ligne, colonne)** — un nombre plus grand correspond à une peine plus courte.

| Joueur ligne ↓ / Joueur colonne → | Se taire | Avouer |
| --- | ---: | ---: |
| **Se taire** | (−1, −1) | (−12, 0) |
| **Avouer** | (0, −12) | (−8, −8) |

<v-click>

**Avouer domine strictement se taire** : contre le silence, 0 vaut mieux que −1 ; contre un aveu, −8 vaut mieux que −12. Le même calcul vaut pour l’autre joueur.

</v-click>

<v-click>

**Stable ne veut pas dire efficace.** Aucun joueur ne gagne à se taire seul en (−8, −8), mais les deux préfèrent (−1, −1) : l’issue des aveux est Pareto-dominée — **globale, mais instable**.

</v-click>

*À refaire : [Matrice, dominance et dilemme](https://github.com/jsboige/CoursIA/blob/main/MyIA.AI.Notebooks/GameTheory/GameTheory-02-NormalForm-Python.ipynb).*

---
layout: default
class: gt-matrix
---

# Éliminer une stratégie change le jeu restant

**IESDS** — élimination itérée des stratégies strictement dominées. Pour le joueur colonne, comparer les **seconds** gains : quelle colonne peut-on rayer d’emblée ?

| Ligne ↓ / Colonne → | Gauche | Centre | Droite |
| --- | ---: | ---: | ---: |
| **Haut** | (13, 3) | (1, 4) | (7, 3) |
| **Milieu** | (4, 1) | (3, 3) | (6, 2) |
| **Bas** | (−1, 9) | (2, 8) | (8, −1) |

<v-click>

1. **Centre** élimine Droite : 4 > 3, 3 > 2, 8 > −1.
2. Sans Droite, **Milieu** élimine Bas pour le joueur ligne : 4 > −1 et 3 > 2.
3. Sans Bas, **Centre** élimine Gauche ; **Milieu** élimine alors Haut. Il reste **(Milieu, Centre)**.

</v-click>

*À explorer : [Rationalisation et IESDS](https://github.com/jsboige/CoursIA/blob/main/MyIA.AI.Notebooks/GameTheory/GameTheory-02e-IESDS-Rationalisation-Python.ipynb) · [Définitions en Lean](https://github.com/jsboige/CoursIA/blob/main/MyIA.AI.Notebooks/GameTheory/GameTheory-02b-Lean-Definitions-Lean.ipynb).*

---
layout: default
class: gt-matrix
---

# Chasse au cerf : être prévisible ne suffit pas

Une **meilleure réponse** maximise mon gain *contre un choix adverse donné*. Une stratégie dominante, elle, est meilleure *quel que soit* ce choix. **Un équilibre de Nash est un profil où chacun joue une meilleure réponse** : un optimum local dans l'espace des stratégies — « une loi que personne n'enfreint sans la police », comme le feu rouge.

| Ligne ↓ / Colonne → | Cerf | Lièvre |
| --- | ---: | ---: |
| **Cerf** | (3, 3) | (0, 2) |
| **Lièvre** | (2, 0) | (1, 1) |

<v-click>

Contre Cerf, mieux vaut Cerf ; contre Lièvre, mieux vaut Lièvre. **Aucune action ne domine**. Les deux diagonales sont des équilibres de Nash purs : en chacune, dévier seul ne paie pas.

</v-click>

<v-click>

**Le problème est de se coordonner.** Les deux joueurs préfèrent chasser le cerf ensemble, mais chasser le lièvre rapporte davantage si l’autre ne coopère pas.

</v-click>

*À calculer : [Meilleures réponses et équilibres de Nash](https://github.com/jsboige/CoursIA/blob/main/MyIA.AI.Notebooks/GameTheory/GameTheory-04-NashEquilibrium-Python.ipynb).*

---
layout: image-overlay
---

# Repérer Nash dans une matrice à quatre actions

Dans chaque colonne, marquer tous les maxima du **premier** gain ; dans chaque ligne, tous ceux du **second**. Une case doublement marquée est un Nash pur. Garder les ex æquo.

<img src="./images/img_004.png" alt="Matrice Pass, One, Two, Three : les doubles étoiles sont aux quatre cases où les deux joueurs choisissent Pass ou Three" style="display:block; margin:12px auto; height:265px; width:auto; max-width:100%; object-fit:contain;">

Les quatre combinaisons où chacun choisit **Pass** ou **Three** sont des équilibres purs. L’absence de double marque dans un autre jeu n’exclurait pas un équilibre mixte.

---
layout: dense
---

# Repérer Nash : le pas à pas sur cette matrice

**1. Maxima du premier gain, colonne par colonne.** Pass : 0 ; 0 ; 0 ; 0 — quatre ex æquo, tous marqués. One : 0 ; 0 ; 1 ; 1 — Two et Three. Two : 0 ; −1 ; 0 ; 1 — Three seul. Three : 0 ; −1 ; −1 ; 0 — Pass et Three.

**2. Maxima du second gain, ligne par ligne.** Pass : 0 ; 0 ; 0 ; 0 — quatre ex æquo. One : 0 ; 0 ; 1 ; 1 — Two et Three. Two : 0 ; −1 ; 0 ; 1 — Three seul. Three : 0 ; −1 ; −1 ; 0 — Pass et Three.

**3. Doubles marques.** (Pass, Pass), (Pass, Three), (Three, Pass), (Three, Three).

**Pourquoi les ex æquo comptent.** Dans le bloc « Pass, Three » au carré, les quatre cases valent (0, 0) : changer seul ne rapporte rien, d'où quatre équilibres purs. Ailleurs, les ±1 désignent une seule ligne ou une seule colonne, et aucun ex æquo ne survit.

---
layout: dense
---

# Stratégies mixtes

Penalty et pile ou face sont des **jeux à somme nulle** : comment choisir des probabilités plutôt qu’une direction fixe ?

<div v-click="1" class="gt-projection-step">
  <div><h2>1 · Mélanger</h2><p>Une stratégie mixte est une loi sur les actions pures ; à pile ou face, on connaît la loi, pas le tirage.</p><p>Tout jeu fini possède un équilibre de Nash en stratégies mixtes.</p></div>
  <img src="./images/img_006.png" alt="Pile ou face : les deux joueurs mélangent à parts égales">
</div>
<div v-click="2" class="gt-projection-step">
  <div><h2>2 · Rendre indifférent</h2><p>Si les deux actions sont jouées à l’équilibre, elles doivent rapporter autant. On cherche la probabilité de l’<em>autre</em> joueur qui égalise leurs gains.</p><p>Sur la matrice : u est la probabilité que la colonne joue Left, ℓ celle que la ligne joue Up. Colonne : 1 − 4u = 2u, u = 1/6 ; ligne : 5ℓ − 2 = −ℓ, ℓ = 1/3.</p></div>
  <img src="./images/img_007.png" alt="Matrice utilisée pour égaliser les gains espérés">
</div>
<div v-click="3" class="gt-projection-step">
  <div><h2>3 · Calculer le gain</h2><p>Bataille des sexes — pas à somme nulle : boxe et ballet donnent deux équilibres purs, (1, 2) et (2, 1). Au mélange (1/3, 2/3), le gain espéré vaut 2/3 pour chacun ; chacun renonce donc à son équilibre pur à 2, et le premier joueur obtient même moins.</p></div>
  <img src="./images/img_008.png" alt="Bataille des sexes : gains associés aux choix boxe ou ballet">
</div>

*Notebooks : [GameTheory-05-ZeroSum-Minimax-Python](https://github.com/jsboige/CoursIA/blob/main/MyIA.AI.Notebooks/GameTheory/GameTheory-05-ZeroSum-Minimax-Python.ipynb) (support mixte, somme nulle) · [GameTheory-04c-NashExistence-Python](https://github.com/jsboige/CoursIA/blob/main/MyIA.AI.Notebooks/GameTheory/GameTheory-04c-NashExistence-Python.ipynb) (existence calculee).*

---
layout: dense
---

# Preuves formelles : Nash et minimax en Lean

> **Nash.** Tout jeu fini à ensembles d’actions non vides possède un équilibre en stratégies mixtes.

**Idée de preuve.** Une application continue sur le produit des simplexes corrige les déviations profitables. À un point fixe, aucune ne subsiste.

- [GameTheory-04b-Lean-NashExistence-Lean](https://github.com/jsboige/CoursIA/blob/main/MyIA.AI.Notebooks/GameTheory/GameTheory-04b-Lean-NashExistence-Lean.ipynb)
  - Simplexe standard (compact, convexe) -> point fixe -> equilibre mixte

> **Von Neumann.** Dans un jeu fini à deux joueurs à somme nulle, le maximum du gain garanti égale le minimum que peut imposer l’adversaire.

**Idée de preuve.** Le gain espéré est bilinéaire sur deux simplexes compacts : appliquer le théorème de minimax.

- [GameTheory-05b-Lean-Minimax-Lean](https://github.com/jsboige/CoursIA/blob/main/MyIA.AI.Notebooks/GameTheory/GameTheory-05b-Lean-Minimax-Lean.ipynb)
  - Point de selle via le théorème de Sion.

---
layout: dense
---

# Équilibres mixtes : dominance stricte et dominance faible

<div class="gt-projection-step">
<div>

## Un mélange peut dominer une stratégie pure

Ni Up ni Down ne domine Middle. Mais jouer Up avec 3/5 et Down avec 2/5 rapporte $7/5$ contre Left et $1/5$ contre Right, contre 0 pour Middle : ce mélange domine strictement Middle, qui ne reçoit aucun poids à l’équilibre. Dans le jeu 2×2 restant, la colonne joue Left à 3/7 et Right à 4/7.

</div>
<img src="./images/img_009.png" alt="Matrice Up, Middle, Down contre Left, Right : le mélange 3/5 Up, 2/5 Down domine Middle">
</div>

<div v-click="1" class="gt-projection-step">
<div>

## Dominance faible : au moins aussi bien partout

Pour la colonne, Left fait au moins aussi bien que Right : 1 contre 0 face à Up, 2 contre 2 face à Down. Retirer Right ne laisse que (Up, Left) ; pourtant (Down, Right) était aussi un équilibre — contre Right, le joueur ligne préfère Down (2) à Up (0). On peut itérer : éliminer une stratégie faiblement dominée après l’autre, mais chaque retrait peut faire perdre des équilibres.

</div>
<img src="./images/img_010.png" alt="Matrice Up, Down contre Left, Right : deux équilibres purs, (Up, Left) et (Down, Right)">
</div>

<div class="gt-projection-links">

*Notebooks : [GameTheory-03-Topology2x2-Python](https://github.com/jsboige/CoursIA/blob/main/MyIA.AI.Notebooks/GameTheory/GameTheory-03-Topology2x2-Python.ipynb) (dominance faible, règle impaire) · [Metajeux-04-Chemin-Minimal-Robinson-Goforth-Python](https://github.com/jsboige/CoursIA/blob/main/MyIA.AI.Notebooks/GameTheory/Metajeux/Metajeux-04-Chemin-Minimal-Robinson-Goforth-Python.ipynb) · [Metajeux-05-Temoins-Impossibilite-Python](https://github.com/jsboige/CoursIA/blob/main/MyIA.AI.Notebooks/GameTheory/Metajeux/Metajeux-05-Temoins-Impossibilite-Python.ipynb).*

</div>

---
layout: default
---

# Dominance stricte

> **Énoncé.** Une action strictement dominée ne peut recevoir de poids positif à un équilibre de Nash.

## Stratégie de preuve

À stratégie adverse fixée, transférer sa probabilité à la stratégie dominante améliore strictement le gain.

---
layout: dense
---

# Équilibres mixtes — multiplicité et parité

<div class="gt-projection-step">
<div>

## Une infinité d’équilibres

Contre Left, le joueur ligne gagne 3 avec Up comme avec Down : il est indifférent. Tout mélange $p$ qui laisse Left meilleure réponse pour la colonne est un équilibre, d’où un continuum d’équilibres partiellement mixtes. Face à ce mélange, Left rapporte à la colonne $p-2(1-p)$, soit $3p-2$.

</div>
<img src="./images/img_011.png" alt="Colonne Left : Up (p) rapporte (3, 1), Down (1−p) rapporte (3, −2)">
</div>

<div v-click="1" class="gt-projection-step">
<div>

## Règle impaire

Presque tous les jeux finis ont un nombre **impair** d’équilibres. Un nombre pair ou infini signale en général une dominance faible ou des gains égaux. Dans « l’argent gratuit » — (1, 1) si les deux disent Yes, (0, 0) sinon — (Yes, Yes) et (No, No) sont les deux seuls équilibres : No est faiblement dominé. Sinon, chercher l’équilibre mixte oublié.

</div>
<img src="./images/img_012.png" alt="L’argent gratuit : (1, 1) si les deux disent Yes, (0, 0) sinon">
</div>

<div class="gt-projection-links">

*Notebooks : [GameTheory-03-Topology2x2-Python](https://github.com/jsboige/CoursIA/blob/main/MyIA.AI.Notebooks/GameTheory/GameTheory-03-Topology2x2-Python.ipynb) (dominance faible, règle impaire) · [Metajeux-04-Chemin-Minimal-Robinson-Goforth-Python](https://github.com/jsboige/CoursIA/blob/main/MyIA.AI.Notebooks/GameTheory/Metajeux/Metajeux-04-Chemin-Minimal-Robinson-Goforth-Python.ipynb) · [Metajeux-05-Temoins-Impossibilite-Python](https://github.com/jsboige/CoursIA/blob/main/MyIA.AI.Notebooks/GameTheory/Metajeux/Metajeux-05-Temoins-Impossibilite-Python.ipynb).*

</div>

---
layout: dense
---

# Jeux séquentiels

Une menace de guerre des prix suffit-elle à décourager un concurrent d’entrer sur le marché ?

<div v-click="1" class="gt-projection-step">
<div><h2>1 · Résoudre l’arbre d’entrée</h2><p>Rester dehors rapporte (2, 2) ; entrer laisse la firme choisir : accepter (3, 1) ou guerre (0, 0). Accepter rapporte 1 à la firme, la guerre 0 : la menace n’est pas crédible, l’entrant entre. La matrice compte deux équilibres de Nash ; l’<strong>équilibre parfait de sous-jeu</strong> écarte celui fondé sur la menace.</p></div>
<img src="./images/img_013.png" alt="Arbre de décision de l’entrant et de la firme en place : Out (2, 2) ; In puis Accept (3, 1) ou War (0, 0)">
</div>

<div v-click="2" class="gt-projection-step">
<div><h2>2 · Remonter depuis les feuilles</h2><p>Partez de la dernière décision : comparez les gains du joueur qui décide, retenez sa meilleure réponse, remontez d’un nœud.</p></div>
<img src="./images/img_014.png" alt="Arbre du jeu d’escalade à lire des feuilles vers la racine">
</div>

<div v-click="3" class="gt-projection-step">
<div><h2>3 · Pourquoi plusieurs équilibres ?</h2><p>Le pointillé relie deux nœuds : le joueur 1 ne sait pas si le joueur 2 a choisi <em>Left</em> ou <em>Right</em>, donc ne peut pas adapter son choix.</p><p>Le mélange indiqué rapporte −1/3 au joueur 1 après <em>Go</em>, autant que <em>Stay</em> ; à la racine, toute probabilité <em>p</em> est optimale.</p></div>
<img src="./images/img_015.png" alt="Le pointillé relie les deux nœuds indiscernables du joueur 1">
</div>

<div class="gt-projection-links">

*Notebooks : [GameTheory-07-ExtensiveForm-Python](https://github.com/jsboige/CoursIA/blob/main/MyIA.AI.Notebooks/GameTheory/GameTheory-07-ExtensiveForm-Python.ipynb) (arbres, tours successifs) · [GameTheory-09-BackwardInduction-Python](https://github.com/jsboige/CoursIA/blob/main/MyIA.AI.Notebooks/GameTheory/GameTheory-09-BackwardInduction-Python.ipynb) (mille-pattes) · [GameTheory-10-ForwardInduction-SPE-Python](https://github.com/jsboige/CoursIA/blob/main/MyIA.AI.Notebooks/GameTheory/GameTheory-10-ForwardInduction-SPE-Python.ipynb).*

</div>

---
layout: dense
---

# Jeux séquentiels : tours successifs, menaces crédibles

- **Jeux à tours successifs** : conflits, négociations, etc.
- **Jeu de la guerre des prix (in/out)** : les équilibres sont (In, Accept) et (Out, War), dans l’ordre entrant puis firme. Seul (In, Accept) est parfait en sous-jeux : la menace de guerre n’est pas crédible.
- **Jeu de l’escalade à la guerre, par induction arrière** : au dernier nœud, le joueur 1 préfère War (−1, −1) à Give Up (−2, 1). Le joueur 2 préfère donc Escalate (−1, −1) à Concede (1, −2). Au départ, le joueur 1 choisit Accept (0, 0) plutôt que Threaten.
- **Équilibres parfaits de sous-jeu multiples** (rare) : repérer tous les chemins et tous les nœuds. Sous-jeu du bas = jeu simultané : le mélange donne $EU(1) = -1/3$, autant que rester ; à la racine, tout $p$ est optimal — une infinité d’équilibres.

---
layout: dense
---

# Jeux à étapes

## Plusieurs manches d’un jeu simultané

- À chaque manche, les joueurs jouent simultanément un sous-jeu. Les gains d’une manche ne dépendent que des actions de cette manche, et chacun connaît les manches passées.
- L’arbre complet grossit exponentiellement avec le nombre de manches : on raisonne manche par manche plutôt que de le dessiner.

## Ce que l’on peut affirmer

- **À la dernière manche**, le passé ne peut plus être modifié : on y joue nécessairement un équilibre de Nash du sous-jeu.
- **Jouer un équilibre de Nash à chaque manche**, quel que soit le passé, donne un équilibre parfait en sous-jeux.
- **Ce n’est pas le seul.** Si la dernière manche a plusieurs équilibres, choisir lequel jouer selon le passé permet de récompenser ou de punir, et donc de soutenir la coopération plus tôt.

*Notebook : [GameTheory-10-ForwardInduction-SPE-Python](https://github.com/jsboige/CoursIA/blob/main/MyIA.AI.Notebooks/GameTheory/GameTheory-10-ForwardInduction-SPE-Python.ipynb) (équilibres de sous-jeu, induction sur plusieurs manches).*

---
layout: dense
---

# Menaces crédibles : se lier les mains

<div class="gt-projection-step">
<div>

## Que change la destruction du pont ?

Le pays 1 occupe l’île. Tant que son pont reste intact, il peut se retirer si le pays 2 envahit. Brûler son propre pont ne change pas les préférences du pays 1 : cela retire une action possible.

</div>
<img src="./images/img_016.png" alt="Île entre deux pays, reliée à chaque rive par un pont">
</div>

<div v-click="1" class="gt-projection-step">
<div>

## Se lier les mains

Pont intact : envahi, le pays 1 se retire (0 > −1), donc le pays 2 envahit et le pays 1 obtient 0. Pont brûlé : la retraite est impossible, une invasion mène à (−1, −1), et le pays 2 préfère céder. Renoncer à une option rapporte 1 au lieu de 0.

</div>
<img src="./images/img_017.png" alt="Arbre Burn / Not Burn : brûler le pont rend la défense crédible et conduit le pays 2 à céder">
</div>

<div class="gt-projection-links">

*Notebooks : [GameTheory-09b-Commitment-Stackelberg-Python](https://github.com/jsboige/CoursIA/blob/main/MyIA.AI.Notebooks/GameTheory/GameTheory-09b-Commitment-Stackelberg-Python.ipynb) (se lier les mains, menace crédible) · [Dynamics-01-Jeux-Repetes-Folk-Theorem-Python](https://github.com/jsboige/CoursIA/blob/main/MyIA.AI.Notebooks/GameTheory/Dynamics/Dynamics-01-Jeux-Repetes-Folk-Theorem-Python.ipynb) (stratégies de punition).*

</div>

---
layout: dense
---

# Jeux à étapes : induction arrière et répétition

<div class="gt-projection-step">
<div>

## La fouille : anticiper la réponse

Le garde préfère une fouille complète (3 plutôt que 2). En l’anticipant, le premier joueur préfère attendre le chien (2 plutôt que 1). Promettre une fouille rapide ne suffit pas : rien n’y engage, c’est le **problème d’engagement**. Et l’ordre est important : attendre le chien prive le garde du choix de la fouille.

</div>
<img src="./images/img_018.png" alt="Arbre de la fouille : attendre le chien ou laisser le garde choisir la fouille">
</div>

<div v-click="1" class="gt-projection-step">
<div>

## Récompenser ou punir à la seconde manche

Dilemme du prisonnier, puis argent gratuit. Dans la matrice de droite, récompenser ensemble rapporte (3, 3) : le meilleur équilibre. Punir ensemble rapporte (0, 0) : un équilibre faible, qui sert de menace de punition — aucun joueur ne gagne à changer seul. Ces deux équilibres permettent de conditionner la seconde manche à la coopération dans la première.

</div>
<img src="./images/img_019.png" alt="Deux matrices : dilemme du prisonnier puis choix de récompense ou punition">
</div>

<div class="gt-projection-links">

*Notebooks : [Dynamics-01-Jeux-Repetes-Folk-Theorem-Python](https://github.com/jsboige/CoursIA/blob/main/MyIA.AI.Notebooks/GameTheory/Dynamics/Dynamics-01-Jeux-Repetes-Folk-Theorem-Python.ipynb) (folk theorem) · [GameTheory-06-EvolutionTrust-Python](https://github.com/jsboige/CoursIA/blob/main/MyIA.AI.Notebooks/GameTheory/GameTheory-06-EvolutionTrust-Python.ipynb) (évolution de la confiance).*

</div>

---
layout: dense
---

# Jeux à étapes — du pub au mille-pattes

<div class="gt-projection-step">
<div>

## Induction vers l’avant : pourquoi renoncer au pub ?

Le pub garantit 2,5 à chacun. Le lapin ne rapporte jamais plus de 2 au premier joueur. Si le second joueur interprète le refus du pub comme un choix rationnel, il a une raison de miser sur le cerf plutôt que sur le lapin — d’autant qu’il ne sait pas si le premier a choisi le cerf ou le lapin : ses deux nœuds forment un ensemble d’information. Ce raisonnement supprime un équilibre ; il est parfois controversé, car il suppose que le second lit le refus comme un acte rationnel.

</div>
<img src="./images/img_020.png" alt="Pub Hunt : option certaine à 2,5 ou chasse au cerf et au lapin">
</div>

<div v-click="1" class="gt-projection-step">
<div>

## Le mille-pattes : remonter jusqu’au début

Au dernier nœud, le joueur 2 préfère 101 à 100. Le joueur 1 l’anticipe au nœud précédent et préfère 100 à 99. En remontant ainsi, le modèle prédit un arrêt immédiat, même si continuer profiterait aux deux : un équilibre pessimiste, que la pratique ne confirme pas. Hypothèses, maths, conclusions : le défaut est dans les hypothèses — la rationalité des agents est limitée.

Pour comparer : l’induction arrière lit un futur rationnel, l’induction vers l’avant un passé rationnel.

</div>
<img src="./images/img_021.png" alt="Mille-pattes : alternance des décisions, du premier nœud aux gains finaux">
</div>

<div class="gt-projection-links">

*Notebooks : [Dynamics-01-Jeux-Repetes-Folk-Theorem-Python](https://github.com/jsboige/CoursIA/blob/main/MyIA.AI.Notebooks/GameTheory/Dynamics/Dynamics-01-Jeux-Repetes-Folk-Theorem-Python.ipynb) (folk theorem) · [GameTheory-06-EvolutionTrust-Python](https://github.com/jsboige/CoursIA/blob/main/MyIA.AI.Notebooks/GameTheory/GameTheory-06-EvolutionTrust-Python.ipynb) (évolution de la confiance).*

</div>

---
layout: dense
---

# Jeux répétés : du seuil au théorème folk

## Ce que Lean établit pour le dilemme du prisonnier

- [`grim_trigger_sustains_iff`](https://github.com/jsboige/CoursIA/blob/main/MyIA.AI.Notebooks/GameTheory/Dynamics/dynamics_lean/RepeatedGames/GrimTrigger.lean) compare le flux coopératif au flux après défection.
- [`grim_isSPE_iff`](https://github.com/jsboige/CoursIA/blob/main/MyIA.AI.Notebooks/GameTheory/Dynamics/dynamics_lean/RepeatedGames/Perfect.lean) établit l’équivalence entre le même seuil et l’équilibre parfait en sous-jeux du profil grim trigger.

## Au-delà du dilemme : le résultat général

> **Théorème folk (version à surveillance parfaite).** Dans un jeu fini répété, sous l’hypothèse de pleine dimension des gains réalisables, tout gain réalisable strictement au-dessus des niveaux minimax individuels peut être soutenu en équilibre parfait en sous-jeux pour des joueurs suffisamment patients.

**Exemple.** Avec $(T,R,P,S)=(5,3,1,0)$, la moyenne de $(3,3)$ et $(5,0)$ est $(4,\,1{,}5)$ : même la part la plus faible dépasse le minimax de 1.

**Stratégie.** Réaliser le gain sur le chemin d’équilibre, puis rendre les sanctions crédibles pour ceux qui les appliquent.

<!--
La moyenne illustre la faisabilité, pas la preuve qu’une alternance réalise exactement cette cible pour tout facteur d’actualisation. Dans RepeatedGames/Folk.lean, folk_theorem_discounted a encore un sorry pour la réalisation d’une cible par une trajectoire du dilemme à deux joueurs. Ce n’est pas une formalisation du résultat général, qui exige aussi les incitations après tout historique.
-->

---
layout: dense
---

# Punition permanente : un équilibre dans chaque sous-jeu


> **Énoncé.** Dans le dilemme du prisonnier infiniment répété ($T>R>P>S$, $0\leq\delta<1$), le profil grim trigger — coopérer tant que personne n’a fait défection, puis faire défection pour toujours — est un équilibre parfait en sous-jeux **si et seulement si** $\delta\geq(T-R)/(T-P)$.

## Stratégie de preuve

1. **Avant une défection**, trahir rapporte $T-R$ aujourd’hui, mais coûte $\delta(R-P)/(1-\delta)$ sur les tours futurs.
2. **Après une défection**, la punition est crédible : face à une défection, trahir rapporte $P$ et coopérer seulement $S$.
3. **À tout historique**, le principe de déviation en un coup suffit : avec des gains bornés, le poids de la fin du flux tend vers zéro.

**Au seuil.** Avec $(T,R,P,S)=(5,3,1,0)$ et $\delta=1/2$, la perte future $2(1/2+1/4+\cdots)=2$ compense exactement le gain immédiat de 2.


**Le raffinement : le seuil dépend de la punition.** Avec les mêmes gains, *tit-for-tat* (une punition, puis le pardon) demande $\delta\geq2/3$ au lieu de $1/2$. Dans l’autre sens, `Panel.lean` démontre qu’une punition plus dure ($P$ plus bas) abaisse le seuil.

*Notebook : [Dynamics-02 — Jeux répétés en Lean](https://github.com/jsboige/CoursIA/blob/main/MyIA.AI.Notebooks/GameTheory/Dynamics/Dynamics-02-Jeux-Repetes-Lean-Python.ipynb).*

---
layout: dense
---

# Jeux combinatoires : Grundy et les nimbers

## Sprague-Grundy

- **Jeu impartial fini sans cycle** : mêmes coups pour les deux joueurs ; sans coup disponible, on perd (convention normale).
- **P ou N ?** Une feuille est perdante (P). En remontant, une position est gagnante (N) dès qu’un coup mène à P.
- **Pourquoi un entier ?** Un tas de 1 et un tas de 2 sont tous deux gagnants seuls. En leur ajoutant le même tas de 1, $(1,1)$ perd mais $(2,1)$ gagne. Le verdict P/N ne suffit pas pour composer les jeux : on associe à chaque position un entier, son **nimber** (ou valeur de Grundy).

*Notebooks : [GameTheory-08-CombinatorialGames-Python](https://github.com/jsboige/CoursIA/blob/main/MyIA.AI.Notebooks/GameTheory/GameTheory-08-CombinatorialGames-Python.ipynb) (Nim, Grundy) · [GameTheory-08b-Lean-CombinatorialGames-Lean](https://github.com/jsboige/CoursIA/blob/main/MyIA.AI.Notebooks/GameTheory/GameTheory-08b-Lean-CombinatorialGames-Lean.ipynb) (portage Lean depuis zéro) · [GameTheory-08c-CombinatorialGames-Python](https://github.com/jsboige/CoursIA/blob/main/MyIA.AI.Notebooks/GameTheory/GameTheory-08c-CombinatorialGames-Python.ipynb) · [GameTheory-08d-Lean-CGT-Lean](https://github.com/jsboige/CoursIA/blob/main/MyIA.AI.Notebooks/GameTheory/GameTheory-08d-Lean-CGT-Lean.ipynb) (lake `conway_cgt_lean`).*

---
layout: default
---

# Sprague–Grundy

> **Énoncé.** En convention normale, la valeur d’une somme disjointe de jeux impartiaux finis sans cycle est le XOR de leurs nimbers.

## Stratégie de preuve

**Calcul local.** En retirant 1 ou 2 jetons, les tailles 0 à 4 valent $0,1,2,0,1$. Depuis 4, on atteint les valeurs 2 et 0 : leur plus petit entier absent (*mex*) est 1.

**Somme.** Un coup change un seul nimber : le XOR $X$ ne peut donc pas rester identique. On peut en revanche atteindre tout $k<X$ ; le mex de la somme est donc exactement $X$. Viser $k=0$ donne un coup gagnant si $X\ne 0$.

<!--
Au bit de poids fort qui distingue X et k, X porte un 1 et k un 0. Au moins une composante g porte ce bit. La remplacer par g′ = g XOR X XOR k donne un nimber plus petit, donc accessible par définition du mex. Le XOR de la somme devient k. L’induction s’applique aux sommes accessibles en un coup.
-->

---
layout: dense
---

# Formes stratégiques avancées

<div class="gt-projection-step">
<div>

## Bataille des sexes : faire varier les gains

Pour $A>B>C$, l’indifférence de la colonne détermine la probabilité de jouer Ballet en ligne : $\sigma_u=(b-c)/(a+b-2c)$. Elle est strictement entre 0 et 1 si $a>b>c$.

</div>
<table class="gt-payoff" aria-label="Matrice de la bataille des sexes">
<thead><tr><th scope="col">Ligne / Colonne</th><th scope="col">Ballet</th><th scope="col">Boxe</th></tr></thead>
<tbody><tr><th scope="row">Ballet</th><td>(B, a)</td><td>(C, c)</td></tr><tr><th scope="row">Boxe</th><td>(C, c)</td><td>(A, b)</td></tr></tbody>
</table>
</div>

<div v-click="1" class="gt-projection-step">
<div>

## Équilibre de lame de couteau

Si $X>0$, (Haut, Gauche) est l’unique équilibre ; si $X<0$, c’est (Bas, Droite). À $X=0$, tous les profils sont des équilibres : un écart aussi petit soit-il suffit à changer le résultat. On écarte ces équilibres de $X=0$ : un paramètre continu tombe sur une valeur exacte avec une probabilité nulle, et ils reposent sur une dominance faible, que l’on ignore.

</div>
<table class="gt-payoff" aria-label="Matrice de l’équilibre de lame de couteau">
<thead><tr><th scope="col">Ligne / Colonne</th><th scope="col">Gauche</th><th scope="col">Droite</th></tr></thead>
<tbody><tr><th scope="row">Haut</th><td>(X, X)</td><td>(0, 0)</td></tr><tr><th scope="row">Bas</th><td>(0, 0)</td><td>(−X, −X)</td></tr></tbody>
</table>
</div>

<div class="gt-projection-links">

*Notebook : [GameTheory-03-Topology2x2-Python](https://github.com/jsboige/CoursIA/blob/main/MyIA.AI.Notebooks/GameTheory/GameTheory-03-Topology2x2-Python.ipynb) — topologie des jeux 2×2.*

</div>

---
layout: dense
---

# Formes stratégiques avancées — statique comparée

<div class="gt-projection-step">
<div>

## Changer une entrée du modèle

Le modèle est **causal** : les entrées (joueurs, information, actions, gains) sont les causes des sorties. On les fixe, puis on fait varier un gain : le modèle prédit comment les stratégies d’équilibre et les issues changent. La **statique comparée** est ce calcul : la dérivée de l’équilibre par rapport à un paramètre.

</div>
<img src="./images/img_025.png" alt="Du modèle (joueurs, information, actions, gains) aux stratégies et aux issues">
</div>

<div v-click="1" class="gt-projection-step">
<div>

## Au penalty : compenser un côté faible

Pour $0<X<1$, le côté gauche est le **côté faible** : il rapporte $X$ contre 1 à droite. L’indifférence du gardien donne $\sigma_{KL}(X)=1/(1+X)$ et $\sigma'_{KL}(X)=-1/(1+X)^2$. Quand le tir à gauche devient plus efficace s’il surprend le gardien, le tireur l’utilise moins souvent à l’équilibre ; inversement, plus $X$ est petit, plus $\sigma_{KL}$ est grand : **le tireur compense en utilisant davantage son côté faible**.

</div>
<table class="gt-payoff" aria-label="Gains du tireur et du gardien au penalty">
<thead><tr><th scope="col">Tir / Plongeon</th><th scope="col">Gauche</th><th scope="col">Droite</th></tr></thead>
<tbody><tr><th scope="row">Gauche</th><td>(0, 0)</td><td>(X, −X)</td></tr><tr><th scope="row">Droite</th><td>(1, −1)</td><td>(0, 0)</td></tr></tbody>
</table>
</div>

<div v-click="2" class="gt-projection-step">
<div>

## Un changement peut être discontinu

Dans le schéma, un coût élevé conduit à la paix, un coût faible à la guerre. Contrairement aux probabilités du penalty pour $X>0$, l’issue représentée bascule plutôt qu’elle ne varie graduellement.

</div>
<img src="./images/img_026.png" alt="Coût élevé : paix ; coût faible : guerre">
</div>

---
layout: dense
---

# Pierre, papier, ciseaux — cycles et mélange

<div class="gt-projection-step">
<div>

## Le cycle empêche un équilibre pur

Chaque choix a une meilleure réponse adverse. Le **support** d’une stratégie mixte est l’ensemble des actions pures qu’elle joue avec une probabilité positive. À l’équilibre, les actions du support rapportent toutes autant ; **celles hors du support rapportent au plus autant**.

Dans le jeu usuel, le mélange uniforme rend toutes les actions de l’adversaire indifférentes. Le gain d’équilibre est nul : sinon, l’adversaire copierait la stratégie et obtiendrait le même gain, ce que la somme nulle interdit.

</div>
<img src="./images/img_027.png" alt="Pierre, papier, ciseaux : trois probabilités égales à un tiers">
</div>

<div v-click="1" class="gt-projection-step">
<div>

## Doubler l’enjeu d’un duel déforme le mélange

Si papier contre pierre rapporte 2 au lieu de 1, l’indifférence impose des poids de $1/4$ pour pierre et papier et $1/2$ pour ciseaux. La symétrie du jeu entre les joueurs et la somme nulle sont préservées.

</div>
<img src="./images/img_028.png" alt="Pierre et papier à un quart chacun, ciseaux à une moitié">
</div>

<div class="gt-projection-links">

*Notebooks : [Dynamics-09-Biens-Publics-N-Personnes-Python](https://github.com/jsboige/CoursIA/blob/main/MyIA.AI.Notebooks/GameTheory/Dynamics/Dynamics-09-Biens-Publics-N-Personnes-Python.ipynb) (déformation, pierre-papier-ciseaux) · [GameTheory-05-ZeroSum-Minimax-Python](https://github.com/jsboige/CoursIA/blob/main/MyIA.AI.Notebooks/GameTheory/GameTheory-05-ZeroSum-Minimax-Python.ipynb) (somme nulle).*

</div>

---
layout: dense
---

# Topologie des jeux 2×2 : l’arc des notebooks

## De la matrice au paysage ordinal

- [GameTheory-03b-Chambres-Murs-Chemins-Lean-Python](https://github.com/jsboige/CoursIA/blob/main/MyIA.AI.Notebooks/GameTheory/GameTheory-03b-Chambres-Murs-Chemins-Lean-Python.ipynb) : partitionner l’espace des jeux 2×2 en chambres et en murs, puis mesurer la distance qui sépare deux chambres. Une **chambre** est un ensemble de jeux où les deux joueurs gardent le même classement des issues ; un **mur**, une égalité de gains entre deux issues, qui sépare deux chambres.

## Déformations et quotient

- [Dynamics-09-Biens-Publics-N-Personnes-Python](https://github.com/jsboige/CoursIA/blob/main/MyIA.AI.Notebooks/GameTheory/Dynamics/Dynamics-09-Biens-Publics-N-Personnes-Python.ipynb) : chemins continus entre classes de jeux.
- [GameTheory-03-Topology2x2-Python (§9)](https://github.com/jsboige/CoursIA/blob/main/MyIA.AI.Notebooks/GameTheory/GameTheory-03-Topology2x2-Python.ipynb) : dériver la structure quotient (576, 144 puis 78 classes).

## Parcours et extensions

- [GameTheory-03e-Meta-Actions-Tarifees-Python (§4-8)](https://github.com/jsboige/CoursIA/blob/main/MyIA.AI.Notebooks/GameTheory/GameTheory-03e-Meta-Actions-Tarifees-Python.ipynb) : un joueur paie pour transformer le jeu.
- [GameTheory-03d-Deux-Especes-de-Fleches-Python](https://github.com/jsboige/CoursIA/blob/main/MyIA.AI.Notebooks/GameTheory/GameTheory-03d-Deux-Especes-de-Fleches-Python.ipynb) · [Dynamics-10-Joueur-LLM-Python](https://github.com/jsboige/CoursIA/blob/main/MyIA.AI.Notebooks/GameTheory/Dynamics/Dynamics-10-Joueur-LLM-Python.ipynb) : deux espèces de flèches entre jeux, puis un modèle de langage comme joueur.

---
layout: default
---

# Invariance dans une chambre

> **Énoncé.** Le long d’un chemin continu de matrices sans égalité de gains pour un joueur, son classement des issues ne change pas.

## Stratégie de preuve

Un point représente une **matrice entière**. Pour chaque joueur et chaque paire d’issues, suivre la différence de gains : changer son signe oblige à passer par zéro, sur un mur. On peut aussi toucher le mur et repartir du même côté.

**Exemple.** Avec une prime $b$ à la coopération mutuelle, $R=3+b$ et $T=5$. De $b=0$ à $b=1$, aucun classement ne change, mais le seuil de grim trigger passe de $1/2$ à $1/4$.

**Compter les chambres.** $576$ jeux étiquetés, $144$ à renommage des actions près, $78$ si l’on peut aussi échanger les joueurs. La distance avant quotient compte les inversions de rang des deux joueurs.

<!--
À b = 2, les deux joueurs ont simultanément R = T ; au-delà, coopérer mutuellement est un équilibre strict. Deux comparaisons de rangs voisins s’inversent : distance 2 entre les chambres de part et d’autre, même si les deux murs sont franchis au même instant. La distance minimale est la somme des nombres d’inversions pour les deux classements.

Pour le quotient : (4!)² = 576 couples de classements stricts étiquetés. Les quatre renommages de lignes et colonnes agissent librement, d’où 144 classes. L’échange des joueurs fixe 12 de ces classes ; les 132 autres s’apparient, d’où 78. Voir la dérivation dans le notebook de topologie, §9.
-->

---
layout: default
---

# Espaces de stratégies infinis

<div class="gt-projection-step">
<div>

## Des jeux sans équilibre

Avec un nombre fini de stratégies pures, on écrit une matrice et le théorème de Nash garantit un équilibre. Avec une infinité de stratégies, plus de matrice, et plus de garantie. Exemple : chaque joueur choisit un nombre, $x>0$ ou $y>0$, et tous deux gagnent $xy$. Toute valeur est battue par une plus grande : sans meilleure réponse, pas d’équilibre.

</div>
</div>

<div v-click="1" class="gt-projection-step">
<div>

## Duels : quand tirer ?

Deux duellistes s’approchent sur 100 m, deux balles chacun, et **chacun tire au moment qu’il choisit**. Leur précision passe de 0 % à 100 m à 100 % à 0 m, à des rythmes différents. À l’équilibre, ils tirent **à la même distance** : celui qui prévoirait de tirer le premier gagnerait à attendre un peu, en tirant toujours le premier avec une meilleure précision **(preuve par contradiction)**. Même logique pour la date de sortie de produits concurrents.

</div>
</div>

<div class="gt-projection-links">

*Notebook : [GameTheory-04c-NashExistence-Python](https://github.com/jsboige/CoursIA/blob/main/MyIA.AI.Notebooks/GameTheory/GameTheory-04c-NashExistence-Python.ipynb) (existence d’un équilibre hors matrice finie).*

</div>

---
layout: default
---

# Loi de Hotelling et électeur médian

Deux vendeurs de glaces choisissent où s’installer. À prix égal, chaque client va au plus proche.

<div v-click="1" class="gt-projection-step"><div><h2>1 · Où passe la frontière ?</h2><p>La frontière est à mi-distance des stands. Si le rouge se rapproche du bleu sans le dépasser, la frontière avance vers la droite : le rouge gagne des clients.</p></div><img src="./images/img_029.png" alt="Deux vendeurs sur la plage et frontière à mi-distance"></div>
<div v-click="2" class="gt-projection-step"><div><h2>2 · Pourquoi au milieu ?</h2><p>Les positions distinctes du schéma ne sont pas stables. Avec des clients uniformément répartis, deux stands au centre servent chacun la moitié de la plage. S’écarter seul laisse plus de la moitié des clients à son rival.</p></div><img src="./images/img_031.png" alt="Axe gradué de 0 à 100 : les deux vendeurs occupent ici des positions distinctes"></div>
<div v-click="3" class="gt-projection-step"><div><h2>3 · Du client à l’électeur</h2><p>Avec un nombre impair de votants aux préférences strictes à sommet unique, le sommet médian bat toute autre proposition : les votants de son côté, médiane comprise, forment une majorité. Le sommet médian est donc un vainqueur de Condorcet — voir le choix social.</p></div><img src="./images/img_030.png" alt="Deux positions voisines sur un axe politique, de libéral à conservateur"></div>

*Notebook : [ChoixSocial-03-Voting-Methods-Python](https://github.com/jsboige/CoursIA/blob/main/MyIA.AI.Notebooks/GameTheory/SocialChoice/ChoixSocial-03-Voting-Methods-Python.ipynb) (électeur médian) ; Lean `median_voter_theorem`. Hotelling : pas de notebook.*

---
layout: default
---

# Électeur médian

> **Énoncé.** Pour un nombre impair de votants aux préférences strictes à sommet unique sur un axe commun, le sommet médian bat toute autre option en duel.

## Stratégie de preuve

Face à une option à gauche du sommet médian, tous les sommets situés à droite, médiane comprise, préfèrent la médiane. Raisonner symétriquement à gauche.

---
layout: section
---

# Jeux bayésiens

---
layout: dense
---

# Jeux bayésiens : information incomplète et formalisation

<div class="gt-projection-step">
<div>

## Information incomplète

On ignore une caractéristique des autres joueurs, par exemple leurs gains. On la représente par un **type**, tiré selon une loi de probabilité : l’incertitude sur l’adversaire devient une incertitude sur un tirage, que l’on traite comme de l’information imparfaite. L’analyse devient probabiliste et porte sur les **états de croyance**.

</div>
</div>

<div v-click="1" class="gt-projection-step">
<div>

## Formalisation

- $N$ joueurs, $\Omega$ états de la nature, $A_i$ actions du joueur $i$ ;
- $T_i$ ses types possibles, $u_i$ ses gains, $p_i$ sa loi sur les types ;
- $\tau_i$ le type que donne l’état de la nature, $C_i$ les actions permises à chaque type ;
- $S_i$ : une stratégie pure associe une action à chaque type, permise à ce type : $S_i=\{s_i:T_i\to A_i \mid s_i(t_i)\in C_i(t_i)\}$.

</div>
<img src="./images/img_032.png" alt="G = ⟨N, Ω, (A_i, u_i, T_i, τ_i, p_i, C_i)⟩ : joueurs, états, types et croyances">
</div>

<div class="gt-projection-links">

*Notebook : [GameTheory-11-BayesianGames-Python](https://github.com/jsboige/CoursIA/blob/main/MyIA.AI.Notebooks/GameTheory/GameTheory-11-BayesianGames-Python.ipynb) (types, croyances, formalisation).*

</div>

---
layout: dense
---

# Jeux bayésiens : équilibre et dilemme du shérif

<div class="gt-projection-step">
<div>

## Équilibre de Nash bayésien

Chaque type de chaque joueur maximise son gain **espéré**, compte tenu de sa croyance sur les types des autres et de leurs stratégies. Sans restriction supplémentaire, ces équilibres sont souvent nombreux.

</div>
<img src="./images/img_033.png" alt="Équilibre de Nash bayésien : maximisation du gain espéré">
</div>

<div v-click="1" class="gt-projection-step">
<div>

## Le dilemme du shérif

Le suspect est un criminel avec probabilité $p$, un civil sinon. Tirer est dominant pour le criminel, ne pas tirer pour le civil. Le shérif attend alors $p-1$ s’il tire et $-2p$ s’il s’abstient : il tire dès que $p>1/3$.

</div>
<img src="./images/img_034.png" alt="Dilemme du shérif : tirer au-delà du seuil de probabilité 1/3">
</div>

<div class="gt-projection-links">

*Notebooks : [GameTheory-11-BayesianGames-Python](https://github.com/jsboige/CoursIA/blob/main/MyIA.AI.Notebooks/GameTheory/GameTheory-11-BayesianGames-Python.ipynb) (types, Nash bayésien) · [GameTheory-11b-Lean-BayesianGamesExt-Lean](https://github.com/jsboige/CoursIA/blob/main/MyIA.AI.Notebooks/GameTheory/GameTheory-11b-Lean-BayesianGamesExt-Lean.ipynb) (extension Lean).*

</div>

---
layout: default
---

# Meilleure réponse par type

> **Énoncé.** Dans un jeu bayésien fini, un profil est un équilibre si chaque type de probabilité positive maximise son utilité espérée conditionnelle.

## Stratégie de preuve

Le gain d’une déviation est la moyenne des gains conditionnels, pondérée par la probabilité de chaque type. Sans amélioration locale, cette moyenne ne peut pas être positive.

**Exemple.** Si un type de probabilité $1/5$ peut gagner 3 en changeant seul son action, ne modifier que cette ligne du plan rapporte $3/5$ avant de connaître son type.

---
layout: dense
---

# Équilibres bayésiens parfaits (PBE)

<div class="gt-projection-step">
<div>

## Jeux séquentiels à types cachés

- L’équilibre parfait en sous-jeux écarte les menaces non crédibles — et les promesses non crédibles. Mais un jeu à information cachée a peu de sous-jeux propres : des équilibres peu plausibles subsistent.
- **Système de croyances** : à chaque ensemble d’information, une probabilité sur les nœuds, donc sur les types. Il est **cohérent** s’il découle des stratégies par la règle de Bayes, partout où elle s’applique.
- **Rationalité séquentielle** : à chaque ensemble d’information, l’action choisie maximise le gain espéré compte tenu des croyances.

</div>
<img src="./images/img_035.png" alt="Jeu de réputation : types Sane et Crazy de l’émetteur, réponses Stay et Exit du récepteur">
</div>

<div v-click="1" class="gt-projection-step">
<div>

## Définition

Un PBE est un profil de stratégies accompagné d’un système de croyances cohérent, tel que les stratégies sont séquentiellement rationnelles.

**Exemple — jeu de réputation** (figure) : l’émetteur sain a pour signaux *Prey* ou *Accommodate*, le fou ne joue que *Prey* ; le récepteur choisit *Stay* ou *Exit*. Ordre des gains : $M_1>D_1>P_1$ côté émetteur, $D_2>0>P_2$ côté récepteur.

</div>
</div>

<div class="gt-projection-links">

*Notebook : [GameTheory-17b-Asymmetric-Information-Python](https://github.com/jsboige/CoursIA/blob/main/MyIA.AI.Notebooks/GameTheory/GameTheory-17-MultiAgent-RL/GameTheory-17b-Asymmetric-Information-Python.ipynb) — croyances consistantes et rationalite sequentielle.*

</div>

---
layout: dense
---

# Jeux de signalisation : mélange, séparation, semi-séparation

<div class="gt-projection-step">
<div>

## Trois catégories de PBE

Type de l’émetteur, message $m$, réponse $a$.

- Deux optimisations : $a^*(m)$ pour le récepteur, $m^*(t)$ pour l’émetteur.
- **Mélange** (*pooling*) : même message pour tous, rien appris.
- **Séparation** (*separating*) : un message par type, croyance certaine.
- **Semi-séparation** (*partial pooling*) : certains types mélangent.

</div>
<img src="./images/img_036.png" alt="Arbre en forme extensive d’un jeu de signalisation">
</div>

<div v-click="1" class="gt-projection-step">
<div>

## Exemples

- **Réputation** : sain avec $p$, fou avec $1-p$ ; séparation ou mélange selon les gains.
- **Éducation** : diplôme comme signal ; séparation = PBE privilégié.
- **Bière-quiche** : à $p=0{,}9$, mélange ; à $p=0{,}2$, mixte.

</div>
<img src="./images/img_037.png" alt="Jeu bière ou quiche : le type de l’émetteur est tiré avec probabilités 0,1 et 0,9">
</div>

<div class="gt-projection-links">

*Notebooks : [GameTheory-12-ReputationGames-Python](https://github.com/jsboige/CoursIA/blob/main/MyIA.AI.Notebooks/GameTheory/GameTheory-12-ReputationGames-Python.ipynb) (pooling/separating) · [GameTheory-17d-Lean-Screening-Signaling-Lean](https://github.com/jsboige/CoursIA/blob/main/MyIA.AI.Notebooks/GameTheory/GameTheory-17-MultiAgent-RL/GameTheory-17d-Lean-Screening-Signaling-Lean.ipynb) (screening formalise).*

</div>

---
layout: default
---

# Séparation et incitations

> **Énoncé.** Dans un équilibre séparateur, chaque type préfère son propre signal à celui d’un autre type, compte tenu de la réponse du destinataire.

## Stratégie de preuve

**Exemple.** Le diplôme donne accès à une prime de 4. Son coût vaut 2 pour le premier type et 6 pour le second : le premier gagne $4-2=2$ à se diplômer, le second perdrait $6-4=2$ en l’imitant.

**Vérification.** Ces deux incitations ne suffisent pas : il faut que l’employeur tire les bonnes conclusions du signal et que sa décision soit optimale compte tenu de ses croyances.

<!--
Si les deux types ont une probabilité positive et choisissent chacun un signal différent, Bayes identifie le type après chacun de ces signaux. Le salaire supposé dans le calcul doit alors être justifié par les gains de l’employeur. S’il existe d’autres signaux hors du chemin, il faut aussi préciser les croyances et les réponses correspondantes, puis vérifier les déviations vers ces signaux.
-->

---
layout: dense
---

# Information imparfaite : minimiser le regret contrefactuel (CFR)

## Poker et apprentissage par auto-jeu

- **Théorème de Kuhn** : avec rappel parfait, stratégies comportementales et stratégies mixtes sont équivalentes. On peut donc raisonner localement : chaque ensemble d’information porte la croyance qui guide la meilleure réponse.
- **CFR** (*Counterfactual Regret Minimization*) : à chaque ensemble d’information, minimiser le regret contrefactuel. Dans un jeu à deux joueurs à somme nulle, la stratégie **moyenne** converge vers un équilibre de Nash ; cette famille d’algorithmes a permis de résoudre le poker.
- **Résolution sûre de sous-jeux** (*safe subgame solving*) : recalculer une partie du jeu sans supposer les croyances adverses. Un mauvais recollement produit un contre-exemple exploitable.

*Notebooks : [GameTheory-13-ImperfectInfo-CFR-Python](https://github.com/jsboige/CoursIA/blob/main/MyIA.AI.Notebooks/GameTheory/GameTheory-13-ImperfectInfo-CFR-Python.ipynb) (CFR, Kuhn) · [GameTheory-13b-Safe-Subgame-Solving-Python](https://github.com/jsboige/CoursIA/blob/main/MyIA.AI.Notebooks/GameTheory/GameTheory-13b-Safe-Subgame-Solving-Python.ipynb) · [GameTheory-13b-Safe-Subgame-Solving-CSharp](https://github.com/jsboige/CoursIA/blob/main/MyIA.AI.Notebooks/GameTheory/GameTheory-13b-Safe-Subgame-Solving-CSharp.ipynb) (jumeau C#) · [GameTheory-13d-Optimistic-CFR-Python](https://github.com/jsboige/CoursIA/blob/main/MyIA.AI.Notebooks/GameTheory/GameTheory-13d-Optimistic-CFR-Python.ipynb).*

---
layout: default
---

# Kuhn

> **Énoncé.** Dans un jeu extensif fini à rappel parfait, stratégies mixtes et comportementales sont équivalentes en réalisation, pas nécessairement comme distributions sur les plans.

## Stratégie de preuve

**Du plan aux tirages locaux.** À chaque ensemble d’information, conditionner le plan tiré sur les actions passées du joueur. Le rappel parfait garantit que ce passé est le même partout dans cet ensemble.

**Des tirages locaux au plan.** Tirer à l’avance, indépendamment, une action pour chaque ensemble d’information. Contre toute stratégie adverse, les deux constructions reproduisent les probabilités des issues.

---
layout: section
---

# Questions ?

---
layout: section
---

# Jeux coopératifs

---
layout: default
---

# Jeux d’assistance : coopérer sans connaître le but

## Deux joueurs, une seule récompense

- L’humain connaît la récompense $\theta$ ; l’assistant la partage, mais l’ignore. Les deux joueurs ont le même intérêt : le jeu est coopératif, l’information ne l’est pas.
- **Le jeu du trombone** : l’humain fabrique d’abord des trombones ou des agrafes, puis l’assistant en produit en masse. On trouve l’équilibre de Nash par meilleures réponses successives, en partant d’un humain myope ; à l’équilibre, les choix de l’humain servent aussi à informer l’assistant.
- **Cas général** : pour l’assistant, c’est un POMDP dont l’état caché contient $\theta$. Il doit apprendre ce que veut l’humain en agissant.

---
layout: dense
---

# Jeux coopératifs : imputation, noyau, Shapley

## Utilité transférable

- Un jeu coalitionnel $G=(N,v)$ associe à chaque coalition $C$ la valeur $v(C)\geq0$ qu’elle peut obtenir seule et partager librement. Une partition des joueurs en coalitions est une **structure de coalitions**.
- **Imputation** : un partage $x$ de toute la valeur, $\sum_i x_i=v(N)$, avec $x_i\geq v(\{i\})$ : chacun reçoit au moins ce qu’il obtiendrait seul.
- **Noyau** : les imputations qu’aucune coalition n’a intérêt à quitter, $\sum_{i\in C}x_i\geq v(C)$ pour toute $C$. Le noyau peut être vide : la grande coalition n’a alors aucun partage stable. Quand il en contient plusieurs, il ne dit pas lequel choisir.
- **Valeur de Shapley** : $\phi_i(v)=\frac1{n!}\sum_{\pi}\mathrm{mc}_i(\pi)$, la contribution marginale de $i$ — ce que sa coalition gagne avec lui, moins sans lui — moyennée sur tous les ordres d’arrivée des joueurs. C’est l’unique partage efficace, symétrique, nul pour un joueur nul et additif.

## Calculer

- Représenter les $2^n$ coalitions une par une devient vite impossible.
- **Réseaux de contribution marginale** : une représentation compacte et incomplète, où chaque règle vaut $x_C$ pour une coalition $C$ : la valeur d’une coalition est la somme des règles qu’elle contient. On partage alors chaque règle à parts égales : $\phi_i=\sum_{C\ni i} x_C/\lvert C\rvert$.
- **Version complète** : représenter les coalitions par des propositions logiques ; plus difficile, mais polynomial.
- **Structure de coalitions optimale** : celle qui maximise la somme des valeurs de ses coalitions. Le problème est NP-difficile, mais l’exploration du graphe des structures donne de bons résultats en pratique.

*Notebooks : [GameTheory-15-CooperativeGames-Python](https://github.com/jsboige/CoursIA/blob/main/MyIA.AI.Notebooks/GameTheory/GameTheory-15-CooperativeGames-Python.ipynb) (Shapley, noyau) · [GameTheory-15b-Lean-CooperativeGames-Lean](https://github.com/jsboige/CoursIA/blob/main/MyIA.AI.Notebooks/GameTheory/GameTheory-15b-Lean-CooperativeGames-Lean.ipynb) (axiomes de Shapley prouvés en Lean) · [SocialChoice/ChoixSocial-06b-Mobius-Coalitions-Lean-Python](https://github.com/jsboige/CoursIA/blob/main/MyIA.AI.Notebooks/GameTheory/SocialChoice/ChoixSocial-06b-Mobius-Coalitions-Lean-Python.ipynb).*

---
layout: default
---

# Caractérisation de Shapley

> **Énoncé.** Sur les jeux finis à utilité transférable normalisés, efficacité, symétrie, joueur nul et additivité caractérisent une unique valeur.

**Les quatre axiomes.** *Efficacité* : les parts se partagent toute la valeur de la grande coalition. *Symétrie* : deux joueurs qui apportent la même chose à toute coalition reçoivent autant. *Joueur nul* : qui n’apporte rien à aucune coalition reçoit zéro. *Additivité* : la valeur d’une somme de jeux est la somme des valeurs. Un *jeu d’unanimité* ne donne sa valeur qu’aux coalitions qui contiennent un groupe donné de joueurs.

## Stratégie de preuve

**Exemple.** Une coalition gagne 12 si et seulement si elle réunit trois membres indispensables. Les autres sont des joueurs nuls ; la symétrie et l’efficacité donnent $12/3=4$ à chacun des trois.

**Pourquoi cela suffit.** Les jeux d’unanimité forment une base : décomposer le jeu en tels jeux, puis additionner les partages. La moyenne des contributions marginales satisfait les quatre axiomes ; elle donne donc la valeur cherchée.

---
layout: section
---

# Conception de mécanismes

---
layout: dense
---

# Une théorie des jeux à l’envers

- Au lieu d’analyser un jeu donné, on choisit les règles : si les agents sont rationnels, quelles règles produisent le résultat voulu, par exemple une utilité globale maximale ?
- Le cadre est bayésien : chacun connaît seul son type. Le **principal** veut que les agents révèlent leur vraie utilité.

## Formalisme

- Le principal choisit la règle de résultat et de paiement $y$.
- Chaque agent déclare un type $\hat\theta$, qui peut être faux.
- Le but : réaliser une fonction de choix social $f(\theta)$ grâce à $y(\hat\theta)$, alors que seuls les types déclarés sont connus.

## Principe de révélation

- Un mécanisme est **incitatif** (IC) si dire la vérité, $\hat\theta(\theta)=\theta$, est optimal pour chacun ; le mécanisme est alors dit **non manipulable**.
- Deux niveaux d’exigence : **DSIC**, la vérité est une stratégie dominante ; **BNIC**, elle forme un équilibre de Nash bayésien, ce qui est plus faible.

*Notebooks : [GameTheory-16-MechanismDesign-Python](https://github.com/jsboige/CoursIA/blob/main/MyIA.AI.Notebooks/GameTheory/GameTheory-16-MechanismDesign-Python.ipynb) (révélation, DSIC/BNIC) · [GameTheory-16b-Automated-Mechanism-Design-Python](https://github.com/jsboige/CoursIA/blob/main/MyIA.AI.Notebooks/GameTheory/GameTheory-16b-Automated-Mechanism-Design-Python.ipynb) (conception automatisée de mécanismes, AMD) ; `amd_star_DSIC/IR` : dire la vérité est optimal et chacun gagne à participer, prouvés en Lean.*

---
layout: default
---

# Principe de révélation

> **Énoncé.** Si un résultat est implémenté en équilibre, un mécanisme direct peut le reproduire par des déclarations véraces, pour le même concept d’équilibre.

## Stratégie de preuve

**Construction.** Le mécanisme direct exécute, pour chaque type annoncé, la stratégie prévue par l’équilibre initial. Se déclarer de type $t'$ revient à imiter sa stratégie : c’était déjà une déviation possible dans le jeu initial.

**Portée.** Le principe construit un mécanisme à partir d’un équilibre donné. Le certificat Lean du mécanisme AMD — la preuve formelle produite dans le carnet AMD — établit que dire la vérité est optimal et que chacun gagne à participer, pour ce mécanisme particulier.

---
layout: dense
---

# Allocation de ressources par les enchères

<div class="gt-projection-step">
<div>

## Enchères pour un objet

- Chaque enchérisseur $i$ attribue à l’objet une valeur privée $v_i$.
- **Enchère anglaise** (prix de réserve, puis montée) : efficace, mais exposée à la collusion.
- **Enchère de Vickrey** (au second prix) : déclarer sa vraie valeur est une stratégie dominante (DSIC). Variantes répandues : eBay, AdWords.
- **Équivalence du revenu** : sous des hypothèses standard, ces formats rapportent en moyenne le même revenu.

</div>
</div>

<div v-click="1" class="gt-projection-step">
<div>

## Biens communs

La **tragédie des communs** (pollution) : polluer est dominant pour chacun, mais l’issue n’est pas optimale au sens de Pareto. Il faut rendre l’externalité explicite, par exemple avec une taxe carbone.

</div>
</div>

<div v-click="2" class="gt-projection-step">
<div>

## Mécanisme de Vickrey-Clarke-Groves (VCG)

- Plusieurs ressources, un seul mécanisme DSIC : $N$ enchérisseurs déclarent leur utilité pour $M$ ressources ; on choisit l’allocation $a^*$ qui maximise la somme des utilités.
- Chacun paie le tort qu’il cause aux autres, un prix pondéré par les gains marginaux : $T_i=\max_a\sum_{k\ne i}v_k(a)-\sum_{k\ne i}v_k(a^*)$, soit ce que les autres obtiendraient sans lui, moins ce qu’ils obtiennent avec lui.

</div>
</div>


<div class="gt-projection-links">

*Notebooks : [GameTheory-16-MechanismDesign-Python](https://github.com/jsboige/CoursIA/blob/main/MyIA.AI.Notebooks/GameTheory/GameTheory-16-MechanismDesign-Python.ipynb) (Vickrey, VCG, équivalence du revenu) · [GameTheory-16c-Extraction-de-Revenu-DSIC-IR-Python](https://github.com/jsboige/CoursIA/blob/main/MyIA.AI.Notebooks/GameTheory/GameTheory-16c-Extraction-de-Revenu-DSIC-IR-Python.ipynb) ; `vickrey_truthful_bidder0/1` : la véracité de chacun des deux enchérisseurs. Bien commun : pas de notebook dédié.*

</div>

---
layout: default
---

# Second prix : véracité

> **Énoncé.** Avec valeurs privées et utilité quasi linéaire, enchérir sa valeur est faiblement dominant dans une enchère au second prix.

**Utilité quasi linéaire** : le gain se compte en argent, valeur de l’objet moins prix payé.

## Stratégie de preuve

Fixer la meilleure offre adverse : c’est le prix payé si l’on gagne. Enchérir sa valeur fait gagner quand le gain est positif, et perdre quand il serait négatif. À égalité, les deux issues rapportent zéro.

**Exemple.** Pour un objet qui vaut 70 €, gagner à 60 € rapporte 10 €. Face à une offre de 80 €, gagner ferait perdre 10 € : mieux vaut ne pas emporter l’objet.

**Portée.** Un mécanisme à stratégie dominante est dit non stratégique : personne n’a à anticiper les autres. L’enchère a aussi une infinité d’équilibres de Nash ; la véracité est un équilibre en stratégies dominantes, qui ne suppose rien sur eux.

---
layout: dense
---

# Allocation par les votes

## Théorie du choix social

À partir des préférences individuelles, construire un ordre de préférence collectif. Trois propriétés semblent naturelles :

- **Pareto** (unanimité) : si tous préfèrent A à B, la société aussi.
- **Indépendance des options non pertinentes** : le classement de A et B ne dépend que des avis sur A et B.
- **Absence de dictateur** : les préférences d’un votant ne doivent pas primer sur les autres.

## Résultats négatifs

- **Paradoxe de Condorcet** : la majorité peut préférer A à B, B à C et C à A.
- **Théorème d’Arrow** : avec au moins trois options, aucune règle ne satisfait les trois propriétés à la fois.
- **Théorème de Gibbard-Satterthwaite** : avec plus de deux options, une règle déterministe qui permet à chacune de gagner est manipulable ou dictatoriale.
  - **Manipulable** : déclarer de fausses préférences peut rapporter, comme dans le vote utile.

*Notebooks : [SocialChoice/ChoixSocial-01-Arrow-Impossibility-Theorem-Python](https://github.com/jsboige/CoursIA/blob/main/MyIA.AI.Notebooks/GameTheory/SocialChoice/ChoixSocial-01-Arrow-Impossibility-Theorem-Python.ipynb) (Arrow) · [SocialChoice/ChoixSocial-05-Gibbard-Satterthwaite-Python](https://github.com/jsboige/CoursIA/blob/main/MyIA.AI.Notebooks/GameTheory/SocialChoice/ChoixSocial-05-Gibbard-Satterthwaite-Python.ipynb) · [SocialChoice/ChoixSocial-04-Computational-Aggregation-SAT-Z3-Python](https://github.com/jsboige/CoursIA/blob/main/MyIA.AI.Notebooks/GameTheory/SocialChoice/ChoixSocial-04-Computational-Aggregation-SAT-Z3-Python.ipynb) (verification SAT/Z3) ; `arrow` : la preuve du théorème (social_choice_core_lean/SocialChoice/Arrow.lean, voir la diapositive Arrow), Gibbard-Satterthwaite dans social_choice_lean_peters.*

---
layout: default
---

# Arrow : produire un classement

> **Énoncé.** Sur le domaine de tous les classements stricts d’au moins trois options, une règle donnant un classement social strict et transitif, respectant l’unanimité et l’indépendance des options non pertinentes, est dictatoriale.

**Stratégie.** Partir des électeurs tous ensemble, puis chercher une coalition décisive minimale. Une coalition est **décisive sur une paire d’options** quand le classement de cette paire suit toujours ses membres dès qu’ils sont d’accord. Une troisième option permet, par transitivité, de transférer le pouvoir de trancher d’une paire à l’autre et de réduire la coalition à un seul électeur.

---
layout: default
---

# Gibbard–Satterthwaite : choisir un vainqueur

> **Énoncé.** Sur le même domaine, une règle déterministe qui choisit un vainqueur et permet à chaque option de gagner est manipulable ou dictatoriale.

**Stratégie.** Si mentir ne paie jamais, remonter un vainqueur dans les bulletins ne peut pas le faire perdre. En modifiant les bulletins un par un, isoler un électeur pivot — celui dont le bulletin, quand il change, fait passer un candidat de perdant à gagnant ; utiliser la liberté des classements et une troisième option pour étendre son pouvoir à tous les choix.

---
layout: dense
---

# Critère de Condorcet

<div class="gt-projection-step">
<div>

## Le vainqueur de Condorcet

- C’est l’option qui bat chacune des autres en duel majoritaire. Exemple souvent cité : en 2007, les sondages donnaient François Bayrou gagnant de chaque duel, mais le scrutin à deux tours l’a éliminé dès le premier.
- **Indifférence aux petits candidats** : le vainqueur ne change pas quand on ajoute ou retire une option perdante.
- Le paradoxe de Condorcet montre qu’il n’existe pas toujours.

</div>
<img src="./images/img_039.png" alt="Comparaisons par paires : recherche du vainqueur de Condorcet">
</div>

<div v-click="1" class="gt-projection-step">
<div>

## Théorèmes de l’électeur médian

- **Premier théorème** : si les préférences s’ordonnent sur un axe gauche-droite, un vainqueur de Condorcet existe : la position de l’électeur médian.
- **Second théorème** : le résultat tient encore quand les candidats ont aussi une valeur intrinsèque, en plus de leur position sur l’axe.

</div>
<img src="./images/img_040.png" alt="Théorèmes de l’électeur médian : résultats de vote">
</div>

<div class="gt-projection-links">

*Notebook : [SocialChoice/ChoixSocial-03-Voting-Methods-Python](https://github.com/jsboige/CoursIA/blob/main/MyIA.AI.Notebooks/GameTheory/SocialChoice/ChoixSocial-03-Voting-Methods-Python.ipynb) (Condorcet, électeur médian).*

</div>

---
layout: dense
---

# En l’absence de vainqueur de Condorcet

<div class="gt-projection-step"><div><h2>Un axe peut éviter les cycles</h2><p>La figure place les options sur une ligne : c’est le cas structuré du théorème de l’électeur médian. Sans préférences à sommet unique sur un axe commun, la majorité peut préférer A à B, B à C et C à A.</p></div><img src="./images/img_041.png" alt="Positions des options M, H, B, S et L sur un axe"></div>

<div v-click="1" class="gt-projection-step"><div><h2>Minimax : limiter sa pire défaite</h2><p>Supposons que A batte B de 3 voix, B batte C de 5 voix et C batte A d’une voix. Les pires défaites de A, B et C ont pour marges 1, 3 et 5. Minimax, dans sa version par marges, choisit A. Mais Minimax se prête davantage à la manipulation : un votant peut gagner à déclarer autre chose que ses vraies préférences.</p></div></div>

<div v-click="2" class="gt-projection-step"><div><h2>Schulze : comparer les chemins</h2><p>La force d’un chemin est celle de son duel le plus faible. En prenant les marges positives, A → B → C a pour force 3, contre 1 pour C → A. Le duel direct ne suffit donc pas à classer C devant A. Schulze résiste à la manipulation avec des électeurs raisonnables.</p></div></div>

*Notebooks : [SocialChoice/ChoixSocial-03-Voting-Methods-Python](https://github.com/jsboige/CoursIA/blob/main/MyIA.AI.Notebooks/GameTheory/SocialChoice/ChoixSocial-03-Voting-Methods-Python.ipynb) (Condorcet, Minimax, Schulze) ; `median_voter_theorem` : le théorème de l’électeur médian, prouvé en Lean (SocialChoice/social_choice_core_lean/SocialChoice/Voting.lean) ; tour Peters : plus de quinze règles de vote comparées (Schulze, Split Cycle, Borda, IRV).*

---
layout: dense
---

# Procédures de vote : que mesure le dépouillement ?

<div class="gt-projection-step"><div><h2>Une voix ou un classement ?</h2><p>Avec deux options, un référendum compare directement les voix. Avec plusieurs candidats, le scrutin uninominal ne compte que les premiers choix : c’est une incitation au vote utile.</p><p>Avec deux options, voter pour son option préférée est une stratégie dominante à la majorité ; d’autres règles, comme une dictature, sont aussi non manipulables. Pour plusieurs candidats, un classement permet soit d’éliminer le dernier et de transférer les voix (vote alternatif, ou second tour instantané), soit d’attribuer des points à chaque rang (Borda). Ni l’un ni l’autre ne garantit le choix du vainqueur de Condorcet.</p></div></div>

<div v-click="1" class="gt-projection-step"><div><h2>Compter les approbations</h2><p>Chaque personne peut soutenir plusieurs options. Comptez les traits, pas les rangs : TRUC est en tête avec neuf approbations sur quinze. La règle retient le plus grand total, sans exiger de majorité absolue. Théorème de robustesse au mensonge : le suffrage sincère y est stratégique.</p></div><img src="./images/img_042.png" alt="Dépouillement par assentiment : neuf voix pour TRUC"></div>

*Notebook : [SocialChoice/ChoixSocial-03-Voting-Methods-Python](https://github.com/jsboige/CoursIA/blob/main/MyIA.AI.Notebooks/GameTheory/SocialChoice/ChoixSocial-03-Voting-Methods-Python.ipynb) (Borda, assentiment, jugement majoritaire).*

---
layout: dense
---

# Procédures de vote — notes et duels

<div class="gt-projection-step"><div><h2>Prendre la médiane</h2><p>Chaque personne évalue chaque option sur la même échelle. Ici, les notes sont rangées : c’est la note du milieu qui compte, pas la moyenne. BIDULE arrive en tête avec une médiane de 11. Le jugement majoritaire est la seule procédure qui vérifie la majorité d’une même note validée et la monotonie au changement individuel.</p></div><img src="./images/img_043.png" alt="Notes ordonnées et médiane de chaque option"></div>

<div v-click="1" class="gt-projection-step"><div><h2>Comparer deux options à la fois</h2><p>Chaque colonne correspond à un adversaire. SCHMILBLICK bat chacun des autres en duel : c’est le vainqueur de Condorcet. En l’absence d’un tel vainqueur, une méthode comme celle de Schulze départage les options.</p></div><img src="./images/img_044.png" alt="Table des duels majoritaires remportés par SCHMILBLICK"></div>

*Notebook : [SocialChoice/ChoixSocial-03-Voting-Methods-Python](https://github.com/jsboige/CoursIA/blob/main/MyIA.AI.Notebooks/GameTheory/SocialChoice/ChoixSocial-03-Voting-Methods-Python.ipynb) (Borda, assentiment, jugement majoritaire).*

---
layout: dense
---

# Du bulletin à la loterie

<div class="gt-projection-step"><div><h2>Trois bulletins, trois informations</h2><p>On peut approuver, noter ou classer. Que devient le résultat si, au lieu de compter les voix, on tire un bulletin au hasard ? Le bulletin ne détermine pas à lui seul la règle de dépouillement.</p></div></div>

<div v-click="1" class="gt-projection-step"><div><h2>Approuver ou noter</h2><p>Ce bulletin approuve à la fois BIDULE, CHOSE et TRUC ; les notes les distinguent : 14, 18 et 11. Ne pas confondre le nombre d’approbations et la médiane des notes.</p></div><div class="gt-projection-figures"><img src="./images/img_045.png" alt="Bulletin pour ou contre"><img src="./images/img_046.png" alt="Bulletin noté sur vingt"></div></div>

<div v-click="2" class="gt-projection-step"><div><h2>Tirer un bulletin au hasard</h2><p>Si ce bulletin est tiré, son premier choix, CHOSE, gagne : chaque option a pour probabilité de victoire sa part de premières places. Placer son favori en tête est alors optimal.</p></div><img src="./images/img_047.png" alt="Bulletin classé : CHOSE première, BIDULE deuxième"></div>

<div v-click="3" class="gt-projection-step"><div><h2>Randomiser à partir des duels</h2><p>La loterie maximale utilise les marges de majorité : stratégie mixte d’équilibre du jeu entre options. Un vainqueur strict de Condorcet reçoit toute la probabilité. Comparer des loteries exige de préciser comment chaque électeur les classe : la notion de vote sincère et de manipulation dépend de cette extension des préférences. La loterie maximale satisfait le critère de Condorcet, sans garantir à elle seule l’absence de manipulation.</p></div></div>

*Notebook : [SocialChoice/ChoixSocial-03-Voting-Methods-Python](https://github.com/jsboige/CoursIA/blob/main/MyIA.AI.Notebooks/GameTheory/SocialChoice/ChoixSocial-03-Voting-Methods-Python.ipynb) (Borda, assentiment, jugement majoritaire). Scrutins stochastiques : pas de notebook dedie.*

---
layout: default
---

# La dictature aléatoire

> **Énoncé (Hylland).** Avec au moins trois issues, une règle qui associe une loterie aux utilités déclarées par les votants — chacun déclare une fonction d’utilité de von Neumann-Morgenstern, et les loteries sont comparées par leur espérance d’utilité — qui donne toute la probabilité à l’issue préférée de tous quand il y en a une (unanimité), et où aucun votant ne peut augmenter son espérance d’utilité en déclarant de fausses utilités, est une dictature aléatoire : un votant est tiré selon des poids fixés d’avance, et son issue préférée est retenue.

<div class="gt-projection-step"><div><h2>Deux familles de scrutins aléatoires</h2><p>Le support de référence range les scrutins stochastiques en deux entrées : le scrutin stochastique, où l’option préférée est tirée au sort, et la méthode de Condorcet randomisé, qui pondère le peloton de tête selon un équilibre de Nash — l’exemple du shifumi, qui satisfait le critère de Condorcet. Le théorème d’Hylland borne l’ensemble : tirer un bulletin au hasard est la seule façon d’être unanime et non manipulable ; la loterie maximale gagne le critère de Condorcet et perd cette garantie — sur trois issues et cinq votants, la loterie maximale {⅓, ⅓, ⅓} devient {⅗, ⅕, ⅕} dès qu’un votant ment sur ses préférences.</p></div></div>

*Sources : Dutta, Peters et Sen, « Strategy-proof Cardinal Decision Schemes » (version de travail, janvier 2005) — le théorème est dû à Hylland, resté non publié ; Aziz, Brandl, Brandt et Brill, « On the Tradeoff between Efficiency and Strategyproofness » (2018) pour le contre-exemple. Copies archivées au gisement GDrive *Bibliographie IA* (hors dépôt). Support de référence du cours, page 19 (`slides/05-theorie-des-jeux/pptx-reference/slide-19.png`).*

---
layout: default
---

# Allocation par la négociation

<div class="gt-projection-step">
<div>

## Modèle des offres alternées

- Sans accord, chacun reçoit son gain de conflit : la négociation se joue dans la fenêtre des accords meilleurs pour les deux.
- Le nombre de manches donne le pouvoir à celui qui fait la dernière offre : avec une manche, c’est l’ultimatum et J1 a tout le pouvoir ; avec deux manches, J2 ; avec $N$ manches, celui qui joue en dernier.
- Avec des agents impatients (facteurs d’escompte $\gamma_i<1$), l’horizon infini a un équilibre unique. J1 y obtient la part :

$$A_1=\frac{1-\gamma_2}{1-\gamma_1\gamma_2}$$

</div>
<img src="./images/img_048.png" alt="Négociation à offres alternées : fenêtre d’accord et partage à l’équilibre">
</div>

<div class="gt-projection-links">

*Notebooks : [GameTheory-04d-Marchandage-Asymetrique-Python](https://github.com/jsboige/CoursIA/blob/main/MyIA.AI.Notebooks/GameTheory/GameTheory-04d-Marchandage-Asymetrique-Python.ipynb) (offres alternées, escompte) · [GameTheory-07-ExtensiveForm-Python](https://github.com/jsboige/CoursIA/blob/main/MyIA.AI.Notebooks/GameTheory/GameTheory-07-ExtensiveForm-Python.ipynb) (ultimatum).*

</div>

---
layout: dense
---

# Négociation : protocoles et concession

## Domaines orientés tâches

- Deux agents se répartissent un ensemble de tâches $T$ : une offre est un partage $(T_1, T_2)$.
- Utilité : $U_i=c(T_i^0)-c(T_i)$, l’économie réalisée par rapport au coût de sa dotation initiale.
- **Concession monotone** : à chaque tour, offres simultanées ; chacun maintient son offre ou concède, aucune offre ne peut revenir en arrière. Accord dès que l’un préfère l’offre de l’autre à la sienne ($U_1(D_2)\geq U_1(D_1)$ ou $U_2(D_1)\geq U_2(D_2)$) ; si les deux la préfèrent, tirage au sort. Sinon, conflit si personne ne concède.

## Stratégie de Zeuthen

- À la première manche, chacun demande ce qui maximise son utilité.
- Chaque agent mesure sa **disposition à risquer le conflit** : ce qu’il perdrait en acceptant l’offre adverse, rapporté à ce qu’il perdrait en cas de conflit.
- Celui dont le risque est le plus faible concède ; à égalité, on tire au sort. La concession est la plus petite qui inverse l’ordre des risques au tour suivant.

*Zeuthen et la concession monotone : pas de notebook dédié dans la série ; la mesure du risque de conflit est traitée en cours.*

---
layout: default
---

# Théorie de la négociation

## Démarche

Des hypothèses sur les agents, on tire un modèle de jeu ; de ses équilibres, on lit qui détient le pouvoir de négociation.

## Sources du pouvoir de négociation

<div class="grid grid-cols-2 gap-x-8">
<div>

- Le pouvoir de proposer
- La patience
- De bonnes options de repli
- Connaître l’utilité de l’autre

</div>
<div>

- Une position de monopole
- La réputation
- Un engagement crédible
- Un signal coûteux

</div>
</div>

---
layout: section
---

# Questions ?

---
layout: section
---

# Jeux différentiels

---
layout: dense
---

# Jeux différentiels : définitions et information

## Théorie des jeux et théorie du contrôle

Plusieurs agents interdépendants (entreprises, pollueurs, marchés) agissent sur un système qui évolue dans le temps (habitudes, technologies, stocks accumulés, trafic), avec des buts au moins en partie opposés.

## Définitions

- Joueurs $M=\{1,\dots,m\}$ ; chacun choisit une commande $u_j(t)$, en temps discret ou continu.
- L’état $x(t)$ suit l’équation $\dot x(t)=f(x(t),u(t),t)$, à partir de $x(t^0)=x^0$.
- Le gain du joueur $j$ : $J_j=S_j(x(T))-L$, où $L=\int_{t^0}^T g_j(x,u,t)\,dt$ est le coût accumulé ; le joueur cherche à maximiser $J_j$, donc à rendre $L$ petit.
- Hypothèses usuelles : $f$, $g_j$, $S_j$ dérivables ; une trajectoire unique pour chaque profil de stratégies ; un horizon $T$ fini ou infini, fixé ou endogène (poursuite-évasion).

## Structure de l’information

- **Boucle ouverte** : la commande ne dépend que de l’état initial et du temps, $u_j(t)=\mu_j(x^0,t)$.
- **Markovienne** : elle dépend de l’état courant, $u_j(t)=\sigma_j(t,x(t))$, par exemple linéaire ou à seuil. Une stratégie non markovienne utilise tout l’historique.
- **Hiérarchique** : un leader annonce sa stratégie, les autres y répondent.

---
layout: dense
---

# Équilibres différentiels

<div class="gt-projection-step">
<div>

## Somme nulle : un point de selle

Si $J_1+J_2=0$, le premier joueur maximise ce que le second minimise. Un équilibre existe si et seulement si la valeur admet un point de selle : aucun des deux n’a intérêt à dévier.

</div>
<img src="./images/img_051.png" alt="Surface en forme de selle : maximum dans une direction, minimum dans l’autre">
</div>

<div v-click="1" class="gt-projection-step">
<div>

## Stackelberg : un leader annonce

Le leader choisit sa stratégie en anticipant la réponse des autres. Exemple de croissance : l’État fixe une taxe sur le capital $u_1$, les ménages leur consommation $u_2$ ; l’équation ci-contre décrit l’évolution du capital $x$.


</div>
<img src="./images/img_052.png" alt="Équation du capital : dérivée de x égale à a·x moins u1·x moins u2">
</div>

<div v-click="2" class="gt-projection-step">
<div>

## Coopératif et compétitif

Quand les joueurs peuvent se parler, ils maximisent d’abord ensemble. La **valeur co-co** découpe le jeu en deux : une partie d’équipe, la moyenne des gains, que l’on maximise en commun ; une partie à somme nulle, leur différence, réglée par le minimax.

</div>
</div>

<div class="gt-projection-links">

*Notebook : [GameTheory-14-DifferentialGames-Python](https://github.com/jsboige/CoursIA/blob/main/MyIA.AI.Notebooks/GameTheory/GameTheory-14-DifferentialGames-Python.ipynb) (point de selle, Stackelberg différentiel).*

</div>

---
layout: dense
---

# Équilibres différentiels : boucle ouverte et stratégies markoviennes

<div class="gt-projection-step">
<div>

## Boucle ouverte

Les commandes ne dépendent que de $x^0$ et du temps. $\underline u^*$ est un équilibre de Nash si aucun joueur ne gagne à changer seul sa commande. On le calcule en résolvant un problème de contrôle optimal par joueur, les autres commandes étant fixées : on en tire des conditions nécessaires. L’équilibre de Stackelberg en boucle ouverte se calcule de la même façon.

</div>
<img src="./images/img_049.png" alt="Condition de Nash en boucle ouverte : J_j(u*) au moins égal à J_j(u_j, u*_-j) pour tout u_j">
</div>

<div v-click="1" class="gt-projection-step">
<div>

## Stratégies markoviennes

Les commandes réagissent à l’état courant : $u_j=\sigma_j(t,x(t))$. Même condition de Nash, mais sur les stratégies ; on résout des équations aux dérivées partielles couplées, de type Hamilton-Jacobi-Bellman. Cas général : solutions non hyperboliques ; jeux à somme nulle ou de dimension 1 : système hyperbolique. Dans les jeux **linéaires-quadratiques**, ces équations se ramènent à des équations de Riccati : les stratégies d’équilibre sont linéaires en l’état.

</div>
<img src="./images/img_050.png" alt="Condition de Nash markovienne : J_j(σ*) au moins égal à J_j(σ_j, σ*_-j) pour tout σ_j"></div>

<div class="gt-projection-links">

*Notebook : [GameTheory-14-DifferentialGames-Python](https://github.com/jsboige/CoursIA/blob/main/MyIA.AI.Notebooks/GameTheory/GameTheory-14-DifferentialGames-Python.ipynb) (boucle ouverte, feedback, jeux LQ et Riccati).*

</div>

---
layout: default
---

# Méthodes calculatoires

<p>Comment poursuivre une cible qui se déplace ?</p>

<div v-click="1" class="gt-projection-step"><div><h2>Modéliser les mouvements</h2><p>Chaque équation décrit une vitesse : indice e pour le fuyard, p pour le poursuivant ; chaque joueur agit par sa commande u.</p></div><img src="./images/img_053.png" alt="Équations du mouvement du fuyard et du poursuivant"></div>

<div v-click="2" class="gt-projection-step"><div><h2>Calculer une trajectoire ou une politique</h2><p>Méthode directe : discrétiser et optimiser les commandes sous les contraintes du mouvement. Méthode indirecte : la programmation dynamique résout une équation aux dérivées partielles pour la valeur.</p></div></div>

<div v-click="3" class="gt-projection-step"><div><h2>Explorer par échantillonnage</h2><p>Comparez les quatre cartes : les obstacles sont fixes, l’arbre RRT s’étend au fil des tirages — branches réalisables, pas des particules estimant une position cachée.</p><p>Plus d’échantillons enrichit l’exploration sans prouver l’optimalité. Échantillonnage incrémental en poursuite-évasion : temps terminal T, récompense L(Ue, Up) − T.</p></div><img src="./images/img_054.png" alt="Quatre cartes du même terrain avec un arbre de trajectoires de plus en plus développé"></div>

*Notebooks : [GameTheory-14-DifferentialGames-Python](https://github.com/jsboige/CoursIA/blob/main/MyIA.AI.Notebooks/GameTheory/GameTheory-14-DifferentialGames-Python.ipynb) (équilibres, LQ) · [GameTheory-09c-Stackelberg-SecurityGame-Python](https://github.com/jsboige/CoursIA/blob/main/MyIA.AI.Notebooks/GameTheory/GameTheory-09c-Stackelberg-SecurityGame-Python.ipynb) (Stackelberg). Poursuite-évasion par RRT : pas de notebook dédié.*

---
layout: section
---

# Prolongements : apprendre, prouver, composer

---
layout: dense
---

# Apprentissage multi-agents : auto-jeu, NFSP, PSRO

## Quand l’équilibre s’apprend au lieu de se calculer

- **Auto-jeu** (*self-play*) : l’agent devient son propre adversaire ; la population de ses stratégies passées tient lieu d’opposant.
  - **Fictitious Play** : jouer la meilleure réponse à la fréquence observée des coups adverses.
  - **NFSP** : un réseau apprend la meilleure réponse, un autre la politique moyenne ; l’équilibre émerge de leur mélange.
  - **PSRO** (*Policy-Space Response Oracles*) : une population de meilleures réponses successives, pour les jeux trop grands pour Fictitious Play.
- La série a un jumeau C# pour les TP .NET.

*Notebooks : [GameTheory-17-MultiAgent-RL-Python](https://github.com/jsboige/CoursIA/blob/main/MyIA.AI.Notebooks/GameTheory/GameTheory-17-MultiAgent-RL-Python.ipynb) (self-play, FP, NFSP, PSRO) · [GameTheory-17-MultiAgent-RL-CSharp](https://github.com/jsboige/CoursIA/blob/main/MyIA.AI.Notebooks/GameTheory/GameTheory-17-MultiAgent-RL-CSharp.ipynb) (jumeau C#).*

---
layout: dense
---

# Jeux de programmes : FairBot et DUPOC

## Même dilemme, autre objet de décision

**DUPOC** : faire défection sauf si l’on prouve la coopération adverse. **FairBot** applique cette règle au code de son vis-à-vis. Le choix porte sur un programme, pas sur un chemin entre matrices.

- **Agent-programme** : un code public et un budget de raisonnement fini (Barasz et al. 2014, Critch 2016).
  - L’interprète est total : budget nul, action immédiate ; budget épuisé, arrêt. La terminaison est garantie par construction.
  - Simuler l’adversaire coûte des pas de calcul : chaque borne `MAX_DEPTH` ou `STEP_BUDGET` déplace l’équilibre atteignable.
- **Équilibre par simulation** : deux adversaires au comportement identique sont traités de la même façon ; l’inspection syntaxique du code, elle, se trompe.
- **Compagnon formel** : le module `ProgramGames.Bounded` du projet Lean `dynamics_lean` (code public, budget, interprète `act`).
- **Oracles réflexifs** (Fallenstein, Taylor, Christiano 2015) : décider en raisonnant sur sa propre décision, sans paradoxe.

*Notebooks : [Dynamics-04-Open-Source-Game-Theory-Python](https://github.com/jsboige/CoursIA/blob/main/MyIA.AI.Notebooks/GameTheory/Dynamics/Dynamics-04-Open-Source-Game-Theory-Python.ipynb) · [Dynamics-05-Agents-Bornes-Python](https://github.com/jsboige/CoursIA/blob/main/MyIA.AI.Notebooks/GameTheory/Dynamics/Dynamics-05-Agents-Bornes-Python.ipynb) · [Dynamics-06-Preuves-Bornees-Cout-du-Raisonnement-Python](https://github.com/jsboige/CoursIA/blob/main/MyIA.AI.Notebooks/GameTheory/Dynamics/Dynamics-06-Preuves-Bornees-Cout-du-Raisonnement-Python.ipynb) (preuves bornées) · [Dynamics-05-Agents-Bornes-Lean](https://github.com/jsboige/CoursIA/blob/main/MyIA.AI.Notebooks/GameTheory/Dynamics/Dynamics-05-Agents-Bornes-Lean.ipynb) · [Dynamics-07-Equilibres-par-Simulation-Python](https://github.com/jsboige/CoursIA/blob/main/MyIA.AI.Notebooks/GameTheory/Dynamics/Dynamics-07-Equilibres-par-Simulation-Python.ipynb) · [GameTheory-04e-Reflective-Oracles-Python](https://github.com/jsboige/CoursIA/blob/main/MyIA.AI.Notebooks/GameTheory/GameTheory-04e-Reflective-Oracles-Python.ipynb).*

---
layout: default
---

# Pourquoi deux FairBot peuvent coopérer

> **Énoncé.** Pour la version non bornée dans une théorie de preuve adaptée, FairBot face à sa copie coopère. Ce n’est pas une garantie pour tout budget fini.

## Stratégie de preuve

Notons $C$ la proposition « FairBot coopère face à sa copie » et $\Box C$ « la théorie peut démontrer $C$ ». Par définition du programme idéalisé, la théorie établit $\Box C\Rightarrow C$. Le théorème de Löb — si la théorie établit $\Box C\Rightarrow C$, alors elle établit $C$ — permet alors de démontrer $C$.

**Limite.** Trouver la preuve dans un budget donné est une autre question. Deux agents qui s’arrêtent trop tôt peuvent tous deux faire défection.

---
layout: default
---

# Le raffinement : coopérer sans le théorème de Löb

**Une autre règle.** Le FairBot löbien coopère si la coopération adverse est prouvable : $P\Leftrightarrow\Box Q$. Le FairBot **payorien** coopère si la théorie prouve « si ma coopération est prouvable, l’autre coopère » :

$$P\Leftrightarrow\Box(\Box P\Rightarrow Q)$$

**Une preuve mécanique.** On suppose qu’il fait défection et l’on cherche une contradiction sur un cadre de Kripke. Elle arrive en un pas face à CooperateBot, en deux pas face à un autre FairBot payorien. Face à DefectBot, aucune contradiction : un modèle à deux mondes montre que rien ne l’oblige à coopérer.


**Ce qui est démontré.** Le module Lean `ProgramGames.Payor` démontre ces deux coopérations sur les cadres de Kripke. Il ne démontre pas le lemme arithmétique de Payor lui-même.

*Notebook : [Dynamics-04c — coopération payorienne sur cadres de Kripke](https://github.com/jsboige/CoursIA/blob/main/MyIA.AI.Notebooks/GameTheory/Dynamics/Dynamics-04c-Cooperation-Payorienne-Kripke-Python.ipynb).*


---
layout: dense
---

# Jeux ouverts et lentilles : composer les jeux

## La théorie des jeux compositionnelle

- **Jeu ouvert** (*open game*) : un jeu avec des frontières, c’est-à-dire des entrées, des sorties, des coûts et des stratégies locales.
  - **Lentille** (*get/set*) : elle lit l’état global et le réécrit localement. Composer des jeux revient à composer des lentilles.
  - **Propriété de Hedges** : la meilleure réponse du jeu composé est la composition des meilleures réponses, quand cette propriété tient.
- **Casser la composition** : deux surfaces d’attaque où la meilleure réponse composée cesse d’être un équilibre du jeu composé.
- **Abstraction à dette mesurable** (Kroer et Sandholm) : résoudre un jeu abstrait, puis ramener la stratégie dans le jeu réel, avec une borne sur ce que ce détour coûte au pire.

*Notebooks : [Metajeux-01-Open-Games-Lentilles-Python](https://github.com/jsboige/CoursIA/blob/main/MyIA.AI.Notebooks/GameTheory/Metajeux/Metajeux-01-Open-Games-Lentilles-Python.ipynb) (lentilles, Hedges) · [Metajeux-02-Casser-la-Composition-Python](https://github.com/jsboige/CoursIA/blob/main/MyIA.AI.Notebooks/GameTheory/Metajeux/Metajeux-02-Casser-la-Composition-Python.ipynb) (attaques) · [Metajeux-03-Abstraction-a-Dette-Python](https://github.com/jsboige/CoursIA/blob/main/MyIA.AI.Notebooks/GameTheory/Metajeux/Metajeux-03-Abstraction-a-Dette-Python.ipynb) (bornes d’abstraction).*

---
layout: section
---

# Du cours aux notebooks

---
layout: default
---

# La série GameTheory : quatre façons de changer la question

| Si l’on change… | La question devient… | Porte d’entrée |
| --- | --- | --- |
| **la représentation** | Quelles propriétés survivent à une abstraction ou à la composition de deux jeux ? | [Métajeux · synthèse](https://github.com/jsboige/CoursIA/blob/main/MyIA.AI.Notebooks/GameTheory/GameTheory-03c-Capstone-Metajeux-Python.ipynb) |
| **le temps ou les agents** | La coopération tient-elle si l’on rejoue, si l’on voit le code adverse ou si raisonner coûte ? | [Dynamiques · synthèse](https://github.com/jsboige/CoursIA/blob/main/MyIA.AI.Notebooks/GameTheory/GameTheory-06l-Capstone-Dynamics-Python.ipynb) |
| **l’unité de décision** | Que peut obtenir un groupe en se formant, et comment répartir le surplus ? | [Coalitions · synthèse](https://github.com/jsboige/CoursIA/blob/main/MyIA.AI.Notebooks/GameTheory/GameTheory-15g-Capstone-Coalitions-Python.ipynb) |
| **la règle collective** | Comment voter ou apparier sans effacer les préférences ni créer de mauvaises incitations ? | [Choix social · synthèse](https://github.com/jsboige/CoursIA/blob/main/MyIA.AI.Notebooks/GameTheory/GameTheory-16l-Capstone-Choix-Social-Python.ipynb) |

On commence par les décisions individuelles, puis on change une hypothèse à la fois. Les synthèses font le lien avec les expériences et les preuves ; le [guide de la série](https://github.com/jsboige/CoursIA/blob/main/MyIA.AI.Notebooks/GameTheory/README.md) détaille les parcours et leurs prérequis.

---
layout: section
---

# Changer les règles, le jeu ou les agents

---
layout: default
---

# Métajeux : qui peut changer le jeu ?

**Composer.** Deux décisions s’enchaînent : le choix en amont modifie ce que l’agent en aval peut faire. Vérifier les meilleures réponses séparément ne dispense pas de vérifier les interfaces.

**Abstraire.** Résoudre un jeu réduit est utile si l’on peut mesurer ce que perd la stratégie une fois ramenée dans le jeu initial.

**Transformer.** Dans la topologie $2\times2$, un observateur fait varier les gains. Cela devient une **méta-action** si un joueur peut choisir la transformation : préciser son coût et son moment.

**Le raffinement : concevoir le corps de l’agent.** Un leader choisit une morphologie, un suiveur PPO apprend à s’en servir. Dans un environnement jouet, avec une seule graine, la morphologie fixe $(1,1,1)$ atteint $x=0{,}34$ et la version bi-niveau SPPO $1{,}70$ ; mais l’optimisation mono-niveau fait mieux, $2{,}39$. Le gain annoncé par l’article n’est pas reproduit ici.

[Composer des jeux ouverts](https://github.com/jsboige/CoursIA/blob/main/MyIA.AI.Notebooks/GameTheory/Metajeux/Metajeux-01-Open-Games-Lentilles-Python.ipynb) · [Mesurer la dette d’abstraction](https://github.com/jsboige/CoursIA/blob/main/MyIA.AI.Notebooks/GameTheory/Metajeux/Metajeux-03-Abstraction-a-Dette-Python.ipynb) · [Explorer les chemins entre jeux](https://github.com/jsboige/CoursIA/blob/main/MyIA.AI.Notebooks/GameTheory/Metajeux/Metajeux-04-Chemin-Minimal-Robinson-Goforth-Python.ipynb) · [Co-concevoir en bi-niveau](https://github.com/jsboige/CoursIA/blob/main/MyIA.AI.Notebooks/GameTheory/Metajeux/Metajeux-03b-Bilevel-PPO-Python.ipynb)

---
layout: default
---

# Trois mécanismes distincts de coopération

| Situation | Ce qui peut soutenir la coopération |
| --- | --- |
| **On se revoit.** | Un gain immédiat peut coûter une relation profitable : comparer les gains actualisés de la coopération et d’une déviation. |
| **On peut lire le programme adverse.** | Un agent peut conditionner son action à ce qu’il arrive à établir sur l’autre. Un budget de preuve ou de simulation limite ce qu’il voit. |
| **On contribue à plusieurs.** | Dans un bien public, on peut bénéficier de l’effort des autres sans contribuer. Observer les contributions individuelles et le résultat collectif. |

**Le raffinement : un seuil de départ.** Dans le modèle de biens publics à $N$ joueurs, la coopération ne survit que si assez de joueurs coopèrent au départ. Sur une grille de paramètres, 91 cases sur 192 ont deux issues possibles ; il y faut entre 1 % et 78 % de coopérateurs initiaux, 31 % en moyenne, pour échapper à la défection et atteindre une coexistence.

[Jeux répétés](https://github.com/jsboige/CoursIA/blob/main/MyIA.AI.Notebooks/GameTheory/Dynamics/Dynamics-01-Jeux-Repetes-Folk-Theorem-Python.ipynb) · [Coût du raisonnement](https://github.com/jsboige/CoursIA/blob/main/MyIA.AI.Notebooks/GameTheory/Dynamics/Dynamics-06-Preuves-Bornees-Cout-du-Raisonnement-Python.ipynb) · [Biens publics](https://github.com/jsboige/CoursIA/blob/main/MyIA.AI.Notebooks/GameTheory/Dynamics/Dynamics-09-Biens-Publics-N-Personnes-Python.ipynb) · [Joueur LLM](https://github.com/jsboige/CoursIA/blob/main/MyIA.AI.Notebooks/GameTheory/Dynamics/Dynamics-10-Joueur-LLM-Python.ipynb)

---
layout: default
---

# Coalitions : former un groupe, puis partager

- **Pouvoir.** Dans un vote pondéré, le poids seul ne suffit pas : un membre compte lorsqu’il fait passer une coalition de perdante à gagnante.
- **Surplus.** La valeur de Shapley répartit la valeur créée en moyennant les contributions marginales sur les ordres d’arrivée. Ce n’est pas un test de stabilité : le cœur demande qu’aucun groupe ne préfère partir.
- **Allocation.** Pour un échange de reins, les compatibilités imposent des échanges réalisables ; une affectation de coût minimal et un échange par cycles ne résolvent pas en général le même problème.
- **Le raffinement : des valeurs mesurées.** Le modèle de coalition de gauche aux législatives 2024 part maintenant des résultats officiels des 577 circonscriptions. Entre les deux tours, le transfert net du bloc NFP est estimé à −1,75 point (intervalle de confiance à 95 % : −2,36 à −1,04). Le modèle retrouve 179 des 180 sièges : le dernier revient à une liste régionale alliée, dont les voix ne sont pas identifiables comme NFP. Cette inférence écologique ne dit rien des reports individuels.

[Calculer le pouvoir avec SMT](https://github.com/jsboige/CoursIA/blob/main/MyIA.AI.Notebooks/GameTheory/Coalitions/Coalitions-01-Pouvoir-Coalitionnel-SMT-Python.ipynb) · [Échange de reins et Lean](https://github.com/jsboige/CoursIA/blob/main/MyIA.AI.Notebooks/GameTheory/Coalitions/Coalitions-03-Echange-de-Reins-Lean-Python.ipynb) · [Certifier une affectation](https://github.com/jsboige/CoursIA/blob/main/MyIA.AI.Notebooks/GameTheory/Coalitions/Coalitions-05-Lean-Affectation-Lean.ipynb) · [Coalition de gauche 2024](https://github.com/jsboige/CoursIA/blob/main/MyIA.AI.Notebooks/GameTheory/GameTheory-15f-CoalitionGauche2024-Python.ipynb)

---
layout: default
---

# Choix social : élire, apparier, composer un comité

| Problème | Ce qu’il faut vérifier |
| --- | --- |
| **Classer des options.** | Les préférences individuelles peuvent être transitives alors que les majorités par paires forment un cycle. Le score et la règle par paires ne répondent pas à la même question. |
| **Apparier des personnes.** | Une paire absente de l’appariement peut-elle l’améliorer pour les deux personnes ? Si oui, l’appariement n’est pas stable. |
| **Élire plusieurs représentants.** | Un comité ne se juge pas seulement par la popularité de ses membres : qui représente-t-il, et peut-on modifier le résultat en votant stratégiquement ? |
| **Répartir des sièges.** | *Le raffinement :* la règle de D’Hondt avec seuil de 5 % retrouve exactement les 81 sièges français de 2024. Pour $N$ sièges répartis entre les 100 départements, la règle de Hare fait perdre un siège à un département quand $N$ augmente dans 32 cas entre 380 et 700 sièges (paradoxe d’Alabama), D’Hondt dans aucun. |

[Comparer les scrutins](https://github.com/jsboige/CoursIA/blob/main/MyIA.AI.Notebooks/GameTheory/SocialChoice/ChoixSocial-03-Voting-Methods-Python.ipynb) · [Tester la stabilité](https://github.com/jsboige/CoursIA/blob/main/MyIA.AI.Notebooks/GameTheory/SocialChoice/ChoixSocial-02-Stable-Marriage-Gale-Shapley-Python.ipynb) · [Manipulation en scrutin à plusieurs sièges](https://github.com/jsboige/CoursIA/blob/main/MyIA.AI.Notebooks/GameTheory/SocialChoice/ChoixSocial-10-Manipulation-Strategique-MultiWinner-Python.ipynb) · [Sièges européens 2024](https://github.com/jsboige/CoursIA/blob/main/MyIA.AI.Notebooks/GameTheory/SocialChoice/ChoixSocial-12-Repartition-Des-Sieges-Europeennes-2024-Python.ipynb)

---
layout: default
---

# Information privée : révéler, filtrer ou informer ?

- **Signaler.** Une personne déjà informée choisit un message ou une action observable. Le destinataire doit en déduire ce que l’émetteur sait.
- **Filtrer.** Le côté non informé conçoit un menu. Les choix des participants révèlent de l’information si les incitations les conduisent à se trier.
- **Persuader.** L’émetteur s’engage à l’avance sur une règle de divulgation. La question n’est plus seulement « que dire ? », mais « quelle expérience rendre publique ? ».

[Marché des citrons](https://github.com/jsboige/CoursIA/blob/main/MyIA.AI.Notebooks/GameTheory/GameTheory-17-MultiAgent-RL/GameTheory-17b-Asymmetric-Information-Python.ipynb) · [Filtrer par un menu de loyers](https://github.com/jsboige/CoursIA/blob/main/MyIA.AI.Notebooks/GameTheory/GameTheory-16j-Screening-Loyer-Information-Python.ipynb) · [Persuasion bayésienne](https://github.com/jsboige/CoursIA/blob/main/MyIA.AI.Notebooks/GameTheory/GameTheory-17-MultiAgent-RL/GameTheory-17e-Bayesian-Persuasion-Python.ipynb)

---
layout: default
---

# Deux prolongements : transitions et règles exécutables

**Jeux stochastiques.** Deux joueurs ne choisissent pas seulement un gain immédiat : leurs actions modifient les probabilités du prochain état. À chaque état, le jeu de Shapley combine récompense du tour et valeur de continuation.

[Calculer la valeur par itération de Shapley](https://github.com/jsboige/CoursIA/blob/main/MyIA.AI.Notebooks/GameTheory/GameTheory-22-Jeux-Stochastiques-Shapley-Python.ipynb)

**Failles légales.** Un ensemble de règles autorise des opérations une à une ; leur enchaînement peut pourtant produire une issue que le mécanisme n’avait pas prévue. Le carnet sépare la recherche d’un chemin admissible de la preuve d’optimalité dans son modèle.

[Chercher le témoin avec Python, le vérifier avec Lean](https://github.com/jsboige/CoursIA/blob/main/MyIA.AI.Notebooks/GameTheory/GameTheory-23-Loopholes-Fiscaux-Lean-Python.ipynb)

---
layout: default
---

# Valeur actualisée

> **Énoncé.** Dans un jeu stochastique fini à deux joueurs à somme nulle, avec facteur d’actualisation strictement inférieur à un, l’opérateur de Shapley admet une unique valeur fixe.

## Stratégie de preuve

**Stratégie.** Si deux vecteurs de continuation diffèrent d’au plus $\varepsilon$ dans chaque état, chaque gain de la matrice change d’au plus $\delta\varepsilon$. Prendre le minimax conserve cette borne. Comme $\delta<1$, l’itération converge vers un unique point fixe.

**Exemple.** Avec $\delta=0{,}9$ et une erreur initiale d’au plus 10, l’erreur après $n$ itérations est au plus $10(0{,}9)^n$.

<!--
La borne vaut pour deux vecteurs arbitraires : une moyenne selon les probabilités de transition ne peut pas amplifier l’écart maximal. Dans le carnet sur les failles légales, le certificat Lean porte au contraire sur les étapes d’un chemin donné ; il ne prouve pas une contraction.
-->

---
layout: section
---

# Questions ?

---
layout: default
---

# Plan du cours (suite)

- I. Introduction
- II. Résolution de problèmes
- III. Bases de connaissances et logique
- IV. Incertitude et modèles probabilistes
- V. Théorie des jeux
- **VI. Apprentissage**
- VII. Traitement du langage naturel
- VIII. Présentation projets

---
layout: dense
---

# Projets de groupe

1. Moteur de recherche augmenté par le raisonnement et le langage naturel
2. Conception de bots de services sur réseaux sociaux
3. Conception d'un modèle d'inférence pour l'analyse de sentiment
4. Création d'une plateforme sémantique LDP
5. Résolution de Captchas par deep learning
6. Entraînement de stratégies de trading algorithmiques sur crypto monnaies
7. Amélioration par l'apprentissage d'un agent joueur de Go simple
8. Évolution de vaisseaux spatiaux par algorithmes génétiques dans le jeu de la vie
9. Pilotage d'un cluster de cache distribué pour le portage d'applications dans le Cloud

---
layout: end
---

# Merci

**Jean-Sylvain Boige**

jsboige@myia.org
