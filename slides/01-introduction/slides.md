---
theme: ../theme-ia101
title: "01 Introduction"
info: Cours Intelligence Artificielle
paginate: true
drawings:
  persist: false
transition: slide-left
mdc: true
layout: cover
---

# Intelligence Artificielle

Intelligence Artificielle -- I

**Jean-Sylvain Boige**
MRes CSAI, Sussex University, Brighton UK
Aricie -- DNN -- PKP -- My Intelligence Agency

---

# IA 101 -- Ressources et organisation

- **Ouvrage de reference**
  - *Artificial Intelligence: A Modern Approach* (Russell & Norvig)
  - 3e edition (2006) et 4e edition (2020, avec deep learning et IA moderne)
- **En classe**
  - Cours magistraux, corrections d'exercices, travaux pratiques
- **Projets trimestriels**
  - Équipes de 2-3 étudiants, travail transversal
  - Exposé final en classe devant le groupe

---
layout: image-overlay
image: /images/img_001.jpg
---

# Sommaire

<ul>
  <li>Qu'est-ce que l'intelligence artificielle ?
    <ul>
      <li>Racines, histoire et etat de l'art</li>
      <li>Structure des agents rationnels</li>
    </ul>
  </li>
  <li v-click>Intelligence exploratoire
    <ul><li>Comment chercher la solution a un problème ?</li></ul>
  </li>
  <li v-click>Intelligence Symbolique
    <ul><li>Comment utiliser le raisonnement et les mathematiques ?</li></ul>
  </li>
  <li v-click>Intelligence probabiliste
    <ul><li>Comment agir dans l'incertitude ?</li></ul>
  </li>
  <li v-click>Intelligence Multi-Agents
    <ul><li>Comment tenir compte des autres ?</li></ul>
  </li>
  <li v-click>Apprentissage
    <ul><li>Comment utiliser les données et l'expérience ?</li></ul>
  </li>
  <li v-click>Application : le langage naturel</li>
</ul>

---

# Sommaire

- Presentation du cursus
- Introduction
  - Qu'est-ce que l'intelligence artificielle?
  - Les domaines d'étude
  - Un peu d'histoire
  - L'état de l'art
- Systèmes d'agents
  - Agents rationnels
  - Environnements tâches
  - Types d'Agents
- Presentation des projets de groupe

---

# Objectifs du cours (1/2)

A l'issue de ce cours, vous serez capables de :

- **Comprendre les grands paradigmes de l'IA**
  - Identifier les principaux domaines et leurs applications
  - Disposer des bases pour approfondir chacun d'entre eux
- **Concevoir des programmes intelligents dans des domaines varies :**
  - Recherche de solutions et jeux stratégiques
  - Representation de connaissances et raisonnement logique
  - Modelisation probabiliste et prise de decision sous incertitude
  - Apprentissage automatique (supervise, non supervise, par renforcement)
  - Traitement du langage naturel

---

# Objectifs du cours (2/2)

- **Concevoir des systèmes intelligents en conditions réelles**
  - Integrer les différentes briques pour construire un système complet
  - Gerer les contraintes du monde réel : incertitude, temps de calcul, données imparfaites
- **BONUS : Mieux comprendre l'intelligence elle-même**
  - Comment l'intelligence emerge-t-elle dans la nature ?
  - Comment fonctionne le cerveau humain, et en quoi l'IA s'en inspire ?
  - Comment définir et mesurer la rationalite ?

---

# Plan du cours

<ol class="roman-list">
<li>Introduction</li>
<li>Resolution de problemes</li>
<li>Bases de connaissances et logique</li>
<li>Raisonnement probabiliste</li>
<li>Théorie des jeux</li>
<li>Apprentissage</li>
<li>Traitement du langage naturel</li>
<li>Presentations des projets</li>
</ol>

---
layout: section
---

<h1 style="color: #F5F5F5 !important; border-bottom: 2px solid #F5F5F5 !important;">Questions?</h1>

---


# Introduction a l'intelligence artificielle

- Presentation du cursus
- **Introduction**
  - Qu'est-ce que l'intelligence artificielle?
  - Les domaines d'étude
  - Un peu d'histoire
  - L'état de l'art
- Systèmes d'agents
  - Agents rationnels
  - Environnements tâches
  - Types d'agents
- TP: Mise en place de l'environnement de travail
- Presentation des projets de groupe

---

# Qu'est-ce que l'intelligence artificielle ?

<img src="/images/img_002.png" style="position:absolute; top:80px; right:20px; width:340px;" alt="Quatre definitions de l'IA" />

- **Des definitions multiples et un concept evolutif**
  - L'IA n'a pas de definition unique : elle recouvre des<br>approches très différentes
  - Concevoir un système intelligent n'implique pas de<br>comprendre l'intelligence
- **Une definition qui evolue avec la technologie :**
  - Automates → Calculateurs → Algorithmes →<br>Bases de connaissances → Systèmes experts →<br>Systèmes probabilistes → Apprentissage profond → IA generative

---

# Quatre visions de l'IA

<ColoredTable />

**Notre angle : « Agir de facon rationnelle »**
- Des agents qui prennent les meilleures decisions possibles
- Unifie les autres : raisonner, apprendre, communiquer

---
layout: image-overlay
image: /images/img_003.png
imageClass: mid-right large
---

# Les fondements de l'IA

L'IA est une discipline profondement interdisciplinaire :

- **Philosophie :** logique, méthodes de raisonnement, nature de l'esprit, langage, apprentissage
- **Mathematiques :** representation formelle et preuve, algorithmes, calcul, complexite, (in)decidabilite, probabilités
- **Economie :** utilite, théorie de la decision, théorie des jeux, agents economiques rationnels
- **Biologie :** intelligence naturelle et animale, evolution
- **Neurosciences :** substrat physique de l'activite mentale (cerveau, neurones, plasticite)
- **Psychologie :** perception, cognition, contrôle moteur, comportement, techniques experimentales
- **Informatique :** puissance de calcul, logiciel, architectures, langages
- **Théorie du contrôle :** maximiser une fonction objective dans le temps, retroaction
- **Linguistique :** grammaires, representation du sens, sémantique

---
layout: image-overlay
image: /images/img_004.png
---

# Histoire succincte (1/2)

<img src="/images/img_004.png" style="position:absolute; top:60px; right:20px; width:340px;" alt="Frise chronologique IA" />

**Les debuts (1943-1970)**
- **1943** : McCulloch & Pitts modelisent le cerveau<br>comme un circuit logique
- **1950** : Turing, "Computing Machinery and Intelligence", pose la question "Can machines think?"
- **1956** : Conference de Dartmouth -- le terme<br>"Artificial Intelligence" est ne
- **Annees 50** : premiers programmes capables d'apprendre
  - Samuel (jeu de dames), Newell & Simon (theoricien logique)
  - Gelernter (geometrie), naissance de Lisp
- **1965** : Robinson propose un algorithme complet<br>de raisonnement logique
- **1969-79** : age d'or des systèmes experts<br>(bases de connaissances)

---

# Histoire succincte (2/2)

**Maturite et "hivers de l'IA" (1970-2010)**

- **1970s** : l'IA se heurte a la complexite calculatoire -- premier "hiver"
- **1980s** : l'IA devient une industrie (robotique, vision, systèmes experts)
- **1986** : retour des reseaux de neurones grace a la retropropagation
- **1990s** : l'IA se mathematise (probabilités, optimisation)
- **1995** : l'émergence d'agents intelligents, diagnostic, GAs
- **2000s** : data mining, reconnaissances, apprentissage bayesien, web sémantique

**Renaissance et explosion (2010-aujourd'hui)**

- **2010s** : big data, deep learning, chatbots, smart contracts, cloud, architectures hybrides
- **2012** : deep learning domine ImageNet -- la revolution commence
- **2017** : "Attention Is All You Need" -- naissance des Transformers
- **2020s** : GPT, DALL-E, ChatGPT, Claude, Gemini, DeepSeek, agents autonomes

---
layout: image-overlay
image: /images/img_005.jpg
---

# État de l'art (1/2)

**L'IA bat les champions (1997-2019)**

- **1997** : Deep Blue bat Kasparov aux echecs
- **2007** : jeu de dames résolu, backgammon également
- **2016** : AlphaGo bat Lee Sedol au Go (DeepMind)
- **2017** : Libratus domine les pros du poker, puis Deep CRM
- **2018** : AlphaZero apprend seul Go, echecs et shogi par renforcement
- **2019** : StarCraft II, Pluribus (poker multi-joueurs)

**Applications dans le monde réel**

- Preuve de conjectures mathematiques (Robbins, 1996)
- Vehicules autonomes (vol, conduite, marche robotique)
- Logistique et planification militaire (guerre du Golfe) <img src="/images/img_005.jpg" style="display:inline; height:1.4em; vertical-align:middle;" />
- NASA : planification autonome de missions spatiales
- Trading algorithmique (85% du volume des marches en 2012)

---
layout: image-overlay
image: /images/img_005.jpg
---

# État de l'art (2/2)

<img src="/images/img_006.jpg" style="position:absolute; top:14px; right:30px; width:190px; background:#fff; border:1px solid #ccc;" alt="Logo ImageNet, jeu de donnees de reference dont le deep learning a domine la classification en 2012" />

**Deep Learning et NLP (2010-2019)**

- **2012** : deep learning domine ImageNet (reconnaissance d'images quasi humaine)
- **2014** : GANs -- les reseaux de neurones deviennent creatifs
- **TPUs** (Google, Nvidia etc.)
- **2017** : Transformers (Google) -- revolution du traitement du langage
- **2018-19** : GPT-2, BERT, Watson -- un nouveau paradigme d'interaction
- **Raisonneurs et bases de connaissance** (IBM Watson, Maths etc.)
- **Proverb** : expert en mots croisés, arg techs (techniques d'argumentation)

**L'ere de l'IA generative (2020-2026)**

- **2020** : GPT-3 (175 milliards de paramètres)
- **2021** : DALL-E (images), AlphaFold (proteines)
- **2022** : ChatGPT (1M utilisateurs en 5 jours), Stable Diffusion
- **2023** : GPT-4, Claude, LLaMA, Gemini -- competition ouverte
- **2024** : modèles de reflexion (O1), agents LLM, open source (DeepSeek)
- **2025** : GPT-5, agents autonomes, MCP (interoperabilite)

---

# Qui fait de l'IA ?

**Recherche academique** : CMU, Stanford, Berkeley, MIT, Caltech, U Austin, IDSIA...

<div class="image-grid">
<img src="/images/img_007.png" alt="CMU">
<img src="/images/img_008.png" alt="MIT">
<img src="/images/img_009.png" alt="IDSIA">
<img src="/images/img_010.png" alt="Berkeley">
<img src="/images/img_011.jpg" alt="Stanford">
</div>

**Gouvernements et laboratoires prives** : NASA, NRL, NIST, IBM, AT&T, SRI, ISI, MERL...

**Beaucoup de societes** : Google, Microsoft, Facebook, Amazon, Honeywell, MITRE, Fujitsu...

<div class="image-grid">
<img src="/images/img_012.png" alt="Google">
<img src="/images/img_013.png" alt="Microsoft">
<img src="/images/img_014.png" alt="Honeywell">
<img src="/images/img_015.png" alt="BodyMedia">
<img src="/images/img_016.png" alt="MITRE">
<img src="/images/img_017.png" alt="Fujitsu">
<img src="/images/img_018.png" alt="Facebook">
<img src="/images/img_019.png" alt="Amazon">
</div>

---

# L'IA dans la vie de tous les jours

- **Poste** : reconnaissance des adresses manuscrites, tri automatique du courrier
- **Banque et finance** : scoring de credit, lecture des chèques et vérification des signatures, detection de fraude, trading algorithmique
- **Service client** : chatbots, synthèse et reconnaissance vocale, routage intelligent
- **Internet** : recommandation (Netflix, Spotify), detection de spam, publicite ciblee
- **Securite** : reconnaissance faciale, detection de plaques, videosurveillance
- **Transport** : navigation GPS, vehicules autonomes, optimisation logistique
- **Sante** : aide au diagnostic, analyse d'imagerie medicale, decouverte de medicaments
- **Quotidien** : assistants vocaux (Siri, Alexa), traduction automatique, filtres photo
- **Jeux** : personnages non-joueurs, adversaires intelligents (echecs, Go, jeux video)

---
layout: image-overlay
image: /images/img_020.png
---

# Agir comme l'homme : le Test de Turing

<img src="/images/img_020.png" style="position:absolute; top:60px; right:20px; width:300px;" alt="Test de Turing" />

**Alan Turing (1950)** propose un test operationnel : une machine<br>est "intelligente" si un humain ne peut la distinguer d'un autre<br>humain en conversant avec elle.

**Competences requises pour reussir le test :**
- Traitement du langage naturel
- Representation de connaissances
- Raisonnement automatique
- Apprentissage

**« Total Turing » (+ camera)** ajoute la vision et la robotique.

**Ces competences definissent les grandes disciplines de l'IA**<br>-- dont quatre seront detaillees dans ce cours.

<div style="font-size:0.78em; opacity:0.8; margin-top:6px;">

*En pratique : Dnn + Portal Keeper -- plateforme web d'agents conversationnels*

</div>

---

# Turing 1950 : la question qu'il remplace

**« Can machines think? »** est jugée « trop dénuée de sens pour mériter<br>discussion » : Turing lui substitue un **protocole**, le *jeu d'imitation*.

- **Le jeu** : A (homme), B (femme), C (interrogateur) décide entre A et B<br>par questions transcrites.
- **La question effective** : « que se passe-t-il quand une machine prend le rôle de A ? »
- **Une seule machine suffit** (universalité) : fixer C, puis lui donner stockage,<br>vitesse et programme.
- **Sa prévision** : sous 50 ans, ~10⁹ chiffres binaires (~125 Mo) ; après 5 minutes,<br>l'interrogateur moyen n'identifie plus correctement que dans 70 % des cas.
- **Neuf objections** réfutées : théologique, « têtes dans le sable », mathématique,<br>conscience, incapacités, Lady Lovelace, continuité nerveuse, informalité, perception extrasensorielle.
- **La machine-enfant** : un programme d'enfant + éducation, plutôt qu'un adulte.

<div style="font-size:0.78em; opacity:0.8; margin-top:6px;">

*Repère d'entretien : 00:08:18-00:08:40 -- Gromov oppose les deux esprits mathématiques et nomme Turing pour la machine de Turing comme pour l'équation de Turing sur les motifs animaux (début du repère : https://youtu.be/010zB6EpJYQ?t=498). Source primaire : A. M. Turing, "Computing Machinery and Intelligence", Mind 59(236), 1950 (https://doi.org/10.1093/mind/LIX.236.433).*

</div>

---

# Penser comme l'homme : sciences cognitives

- **La "revolution cognitive" (annees 1960)**
  - La psychologie commence a modeliser la pensee comme un traitement de l'information
- **Deux approches pour etudier le cerveau**
  - *Top-down* : modeliser le comportement humain observable
  - *Bottom-up* : observer directement l'activite neurologique (IRMf, EEG)
- **Pourquoi l'IA s'en distingue aujourd'hui**
  - Les humains sont souvent irrationnels (biais cognitifs)
  - Le reverse-engineering du cerveau reste extremement difficile
  - Le "hardware" biologique differe fondamentalement du silicium

---

# Penser de facon rationnelle : lois de la raison

- **Depuis Aristote : quels sont les arguments corrects ?**
  - La logique formelle fournit des règles de derivation rigoureuses
- **La logique au service de l'IA**
  - Representer les faits du monde sous forme formelle
  - Utiliser l'inference pour deduire de nouvelles connaissances
  - Exemple : prouveurs automatiques de theoremes
- **Limites de l'approche purement logique**
  - Le monde réel est incertain (capteurs imparfaits, information incomplete)
  - Tout comportement intelligent ne relève pas d'une délibération logique
  - En pratique, il faut aussi définir des buts et evaluer des couts

---

# Agir de facon rationnelle : l'agent

- **Un comportement rationnel consiste a faire la bonne chose :**
  - Choisir l'action qui maximise les chances d'atteindre l'objectif, compte tenu de l'information disponible
- **Agir rationnellement n'implique pas forcement de penser**
  - Un réflexe (cligner des yeux) peut être rationnel sans délibération
  - Mais la reflexion reste un outil puissant au service de l'action
- **Lien avec la théorie de la decision**
  - Evaluer les états possibles et les actions disponibles
  - Maximiser l'utilite esperee, même sous incertitude
- **C'est l'approche centrale de ce cours** : concevoir des agents rationnels

---
layout: section
---

<h1 style="color: #F5F5F5 !important; border-bottom: 2px solid #F5F5F5 !important;">Questions?</h1>

---


# Systèmes d'agents

- Presentation du cursus
- Introduction
  - Qu'est-ce que l'intelligence artificielle?
  - Les domaines d'étude
  - Un peu d'histoire
  - L'état de l'art
- **Agents rationnels**
- **Environnements tâches**
- **Types d'agents**
- TP: Mise en place de l'environnement de travail
- Presentation des projets de groupe

---
layout: image-overlay
image: /images/img_021.png
---

# Les agents

<img src="/images/img_021.png" style="position:absolute; top:60px; right:20px; width:320px;" alt="Schema agent" />

**Un agent est une entite autonome qui :**
- **Percoit** son environnement grace a des capteurs<br>(cameras, micros, senseurs...)
- **Agit** sur cet environnement par des effecteurs<br>(moteurs, ecrans, haut-parleurs...)

**Formalisation :**
- Un agent implemente une *fonction d'agent* :<br>$f: \mathcal{P}^* \to \mathcal{A}$
- A partir de l'historique complet de ses percepts,<br>il choisit une action

---

# Les agents rationnels

**Un agent rationnel choisit l'action qui maximise sa mesure de performance.**

- **Mesure de performance** : critere objectif et externe de succes
- **Decision basee sur** : la suite des percepts recus et les connaissances prealables
- **Rationnel ne signifie pas omniscient**
  - L'agent explore pour completer ses connaissances
  - Il s'adapte par l'expérience (apprentissage)
  - Il est reactif *et* proactif
  - **Interaction, Autonomie**

---

# Rationalite limitee

- **La rationalite parfaite est rarement atteignable**
  - Ressources de calcul limitees, temps de decision contraint
  - Information incomplete sur l'environnement
- **Objectif realiste** : obtenir les meilleures performances possibles compte tenu des ressources disponibles
- **Herbert Simon (1955)** : concept de "satisficing" -- choisir une solution satisfaisante plutot qu'optimale

---

# Intelligences

<IntelligencePyramid />

<img src="/pptx-reference/slide-25.png" style="position:absolute; top:0; left:0; width:100%; height:100%; object-fit:contain;" alt="Intelligences - taxonomie en pyramide imbriquee" />

---

<img src="/pptx-reference/slide-27.png" style="position:absolute; top:0; left:0; width:100%; height:100%; object-fit:contain;" alt="Intelligence de la recherche - taxonomie" />
<img src="/images/img_027.jpg" style="position:absolute; bottom:24px; right:30px; width:240px; border:1px solid #ccc;" alt="Recherche de chemin dans un plan : trajectoires et points de passage" />

---

<img src="/pptx-reference/slide-28.png" style="position:absolute; top:0; left:0; width:100%; height:100%; object-fit:contain;" alt="Intelligence de la pensée logique - taxonomie" />

---

<img src="/pptx-reference/slide-29.png" style="position:absolute; top:0; left:0; width:100%; height:100%; object-fit:contain;" alt="Intelligence de l'incertitude - taxonomie" />
<img src="/images/img_023.png" style="position:absolute; top:14px; right:30px; width:200px; border:1px solid #ccc; background:#fff;" alt="Graphe de decision (MDP) : etats, actions et probabilites de transition" />

---

# Environnement de tâche

**Description PEAS:**
- **P**erformance (Mesure de)
- **E**nvironnement
- **A**ctuators (Effecteurs)
- **S**ensors (Capteurs)

**Exemple: Taxi**
- **Performance:**
  - Prudent, rapide, legal, confortable, rentable
- **Environnement:**
  - Route, trafic, pietons, clients, vehicule
- **Effecteurs:**
  - Volant, accelerateur, frein, clignotants, klaxon
- **Capteurs:**
  - Cameras, sonar, accelerometre, GPS, Lidar, clavier etc.

---

# Environnements de tâche: exemples

<div class="center-image">
<img src="/images/img_028.png" style="max-width: 800px; margin: auto; display: block;">
</div>

---

# Types d'environnement (1/2)

Chaque environnement de tâche possede des proprietes qui influencent la conception de l'agent :

- **Completement vs partiellement observable**
  - L'agent a-t-il acces a l'etat complet de l'environnement ?
- **Déterministe vs stochastique**
  - L'etat suivant est-il entierement determine par l'état courant et l'action ?
  - Cas particulier : *stratégique* = déterministe sauf les actions des autres agents
- **Episodique vs séquentiel**
  - Les decisions sont-elles independantes ou liees entre elles ?
- **Statique vs dynamique**
  - L'environnement change-t-il pendant que l'agent delibere ? (score = semi-dynamique)

---

# Types d'environnement (2/2)

<div v-click="1">

- **Discret vs continu**
  - Les etats, le temps, les percepts et les actions sont-ils denombrables ?

</div>
<div v-click="2">

- **Agent simple vs multiagent**
  - L'agent est-il seul ou en interaction (cooperation, competition) ?
  - Communication vs aléatoire

</div>
<div v-click="3">

- **Connu vs inconnu**
  - L'agent connait-il les règles de l'environnement ?

</div>

<div v-click="4">

**En pratique**, le monde réel combine les cas les plus difficiles : partiellement observable, stochastique, séquentiel, dynamique, continu, multiagent.

</div>

---

# Types d'environnement: exemples

<div class="center-image">
<img src="/images/img_029.png" alt="Tableau des types d'environnement" style="max-width: 800px; margin: auto; display: block;">
</div>

---
---

# Types d'agents

<img src="/images/img_030.png" style="position:absolute; top:75px; right:20px; width:380px; background:white; padding:6px; border-radius:4px;" alt="Pseudocode agent pilote par table" />

**f(agent) = Architecture physique + Programme**

**Programme agent pilote par table**

- Taille ? Duree ? Autonomie ?

<div style="margin-top:8px;">

Un agent naif pourrait stocker une table "percepts → action" :<br>la table serait gigantesque et impossible a construire.

**Cinq architectures d'agents, par ordre de generalite :**

1. Agent réflexe simple
2. Agent réflexe fondé sur un modèle
3. Agent fonde sur des buts
4. Agent fonde sur l'utilite
5. Agent capable d'apprentissage

</div>

<div style="margin:6px 0 0 10%; max-width:52%; background:#0f172a; color:#e2e8f0; border-left:4px solid #2563EB; border-radius:6px; padding:4px 10px; font-size:0.56em; line-height:1.3;">
<strong style="color:#60a5fa;">Notre implémentation</strong> · <code style="color:#93c5fd;">AgentSystems-01-Perception-Vers-Action.ipynb</code><br>
→ <code style="color:#93c5fd;">AgentTriage.rejouer</code>
<pre style="margin:3px 0 0; background:transparent; color:#e2e8f0; font-family:monospace; white-space:pre-wrap;">def rejouer(self, segments):     # table apprise, sans re-inferer
    return {seg.id: self.catalogue[signature(structure_interne(seg))]
            for seg in segments}</pre>
</div>

---

# Agent réflexe

<img src="/images/img_031.png" style="position:absolute; top:60px; right:20px; width:380px; background:white; padding:4px; border-radius:4px;" alt="Schema agent reflexe" />

<img src="/images/img_032.png" style="position:absolute; bottom:30px; right:30px; width:340px; background:white; padding:4px; border-radius:4px;" alt="Pseudocode agent reflexe" />

- **Pas de memoire**
- **Percepts courants**
- **Règles Conditions / Actions**

<div v-click="1">

**Intelligence animale**

<div v-click="2">

- Intelligence animale
</div>

- Behaviourism
- Artificial Life
- Cellular Automata

</div>

<div style="margin:6px 0 0 10%; max-width:50%; background:#0f172a; color:#e2e8f0; border-left:4px solid #2563EB; border-radius:6px; padding:4px 10px; font-size:0.56em; line-height:1.3;">
<strong style="color:#60a5fa;">Notre implémentation</strong> · <code style="color:#93c5fd;">AgentSystems-01-Perception-Vers-Action.ipynb</code><br>
→ <code style="color:#93c5fd;">CerveauDeterministe.inferer</code>
<pre style="margin:3px 0 0; background:transparent; color:#e2e8f0; font-family:monospace; white-space:pre-wrap;">def inferer(self, seg):            # regles conditions / actions
    s = structure_interne(seg)     # la forme percue
    forme = signature(s)
    if forme == "json_obj":
        return {"op": "decouper", "mode": "cles_json"}</pre>
</div>

<img src="/images/img_033.png" v-click="1" style="position:absolute; bottom:30px; left:30px; width:90px;" alt="A New Kind of Science - Wolfram" />


---

# Agent réflexe fondé sur un modèle

<img src="/images/img_034.png" style="position:absolute; top:60px; right:20px; width:380px; background:white; padding:4px; border-radius:4px;" alt="Schema agent modèle" />

<img src="/images/img_035.png" style="position:absolute; bottom:30px; right:30px; width:320px; background:white; padding:4px; border-radius:4px;" alt="Pseudocode agent fonde sur un modèle" />

**Caractéristiques :**

- Etat du monde
- Historique des percepts
- Memoire du changement

<div v-click="1">

**Ex : Subsomption (Brooks)**

- Modèle non representatif
- Comportements simples
- Couches d'automates
- Emergence

</div>

<div style="margin:6px 0 0 10%; max-width:50%; background:#0f172a; color:#e2e8f0; border-left:4px solid #2563EB; border-radius:6px; padding:4px 10px; font-size:0.56em; line-height:1.3;">
<strong style="color:#60a5fa;">Notre implémentation</strong> · <code style="color:#93c5fd;">AgentSystems-01-Perception-Vers-Action.ipynb</code><br>
→ <code style="color:#93c5fd;">AgentTriage.decouvrir</code>
<pre style="margin:3px 0 0; background:transparent; color:#e2e8f0; font-family:monospace; white-space:pre-wrap;">while file:                            # l'agent maintient son etat
    seg = file.pop(0)
    dec = self.cerveau.inferer(seg)      # historique des percepts
    self.catalogue[signature(structure_interne(seg))] = dec</pre>
</div>

<img src="/images/img_036.png" v-click="1" style="position:absolute; bottom:30px; left:30px; width:90px;" alt="Robot Brooks" />


---

# Agent fonde sur des buts

<img src="/images/img_037.png" style="position:absolute; top:60px; right:20px; width:400px;" alt="Schema agent buts" />

**Du reactif au deliberatif** : l'agent ne reagit plus seulement<br>a l'instant present, il anticipe le futur.

- Considere les consequences de ses actions
- Planifie des sequences d'actions pour atteindre un objectif
- Utilise la recherche (exploration) et la planification

---

# Agent fonde sur l'utilite

<img src="/images/img_038.png" style="position:absolute; top:60px; right:20px; width:400px;" alt="Schema agent utilite" />

**Quand plusieurs chemins menent au but, lequel choisir ?**

- Une **fonction d'utilite** U : Etat → R attribue<br>un score a chaque etat
- L'agent choisit l'action qui maximise l'utilite esperee

**Permet d'arbitrer entre :**
- Probabilité de succes vs importance de l'objectif
- Risque vs recompense, urgence vs cout

---

# Agent capable d'apprentissage

<img src="/images/img_039.png" style="position:absolute; top:60px; right:20px; width:400px;" alt="Schema agent apprentissage" />

**Quatre composants internes :**

- **Élément de performance** : choisit les actions
- **Élément d'apprentissage** : ameliore la performance<br>a partir de l'expérience
- **Critique** : evalue les résultats par rapport a un standard fixe
- **Générateur de problemes** : suggere des actions exploratoires

**Formes d'apprentissage :** supervise, par renforcement, non supervise

---

# Fonctionnement interne des agents

**La representation de la connaissance est determinante**

Trois niveaux de representation des etats, du plus simple au plus expressif :

<div v-click="1">

- **Atomique** : chaque etat est indivisible (ex: un noeud dans un graphe)

</div>
<div v-click="2">

- **Factorise** : un etat est un ensemble de proprietes (ex: variables booleennes)

</div>
<div v-click="3">

- **Structure** : un etat est un objet complexe avec des relations (ex: base de données)

</div>

**Compromis fondamental :** plus la representation est riche, plus l'agent est flexible -- mais plus le raisonnement est couteux.

<img src="/images/img_040.png" style="display:block; margin:8px auto; max-height:25vh;" alt="Representations: Atomique, Factorisee, Structuree" />

---

# Resume

- **Intelligence artificielle**
  - Quatre approches : penser/agir comme l'homme ou de facon rationnelle
  - Fondements interdisciplinaires : logique, decision, neurosciences, linguistique...
  - Une histoire ponctuee de "hivers" et de renaissances spectaculaires
- **Agents rationnels**
  - Un agent percoit son environnement et agit pour maximiser sa performance
  - La rationalite parfaite est un ideal ; en pratique, on vise le meilleur compromis
- **Architectures d'agents**
  - Reflexes (simples ou avec modèle), fondes sur des buts ou l'utilite, apprenants
  - Les proprietes de l'environnement dictent le choix de l'architecture
  - La representation des etats (atomique, factorisee, structuree) conditionne les capacités

---
layout: dense
---

# Plan du cours

<ol class="roman-list">
<li>Introduction</li>
<li>Resolution de problemes</li>
<li>Bases de connaissances et logique</li>
<li>Raisonnement probabiliste</li>
<li>Théorie des jeux</li>
<li>Apprentissage</li>
<li>Traitement du langage naturel</li>
<li>Presentations des projets</li>
</ol>

Le plan du cours est ancré sur le corpus `MyIA.AI.Notebooks/` : chaque chapitre de la 2ᵉ partie ouvre sur une famille de notebooks de travaux pratiques. Le chapitre 2 (Résolution de problèmes) s'appuie sur la famille **Search** (exploration informée, CSP, Sudoku) ; le chapitre 3 (Logique) sur **SymbolicAI** (Z3 pour SMT, Tweety pour l'argumentation, Lean 4 pour la preuve, smart-contracts) ; le chapitre 4 (Probabilités) sur **Probas/Infer** (Infer.NET pour les modèles graphiques) ; le chapitre 5 (Jeux) sur **GameTheory** (OpenSpiel pour les équilibres et l'apprentissage par renforcement multi-agents) ; le chapitre 6 (Apprentissage) sur **ML** (ML.NET pour les pipelines C# et Python) ; le chapitre 7 (NLP) sur **GenAI/Texte** (intégrations OpenAI, Anthropic, Semantic Kernel). Les TP de chaque chapitre pointent vers les notebooks d'« Entrée » listés dans la slide suivante — c'est par eux que l'étudiant prend le corpus en main.

---
layout: dense
---

# Pour aller plus loin : Notebooks

Le corpus de travaux pratiques (`MyIA.AI.Notebooks/`) couvre les familles listees ci-dessous (exclusion : `_output.ipynb` et `_archive/`). Chaque famille est introduite par un notebook d'entrée, les autres notebooks de la famille déclinant les variantes et exercices :

- **Exploration** (chapitre 2) : `Search/Part1-Foundations/` (exploration informée), `Search/Part2-CSP/` (satisfaction de contraintes), `Search/Part3-Cas-pratiques/` (cas d'usage), `Sudoku/` (contexte ludique). Entrée : [Search-01-StateSpace-Python](https://github.com/jsboige/CoursIA/blob/main/MyIA.AI.Notebooks/Search/Part1-Foundations/Search-01-StateSpace-Python.ipynb)
- **Logique** (chapitre 3) : `SymbolicAI/` (Z3 + Tweety + Lean 4 + Argumentum + smart-contracts). Entrée : [Z3-Python-01-Introduction](https://github.com/jsboige/CoursIA/blob/main/MyIA.AI.Notebooks/SymbolicAI/SolveursSMT/Z3/Z3-01-Introduction-Python.ipynb)
- **Probabilités** (chapitre 4) : `Probas/Infer/` (inférence bayésienne, réseaux de décision, Infer.NET). Entrée : [Infer-01b-Premiers-Modeles-CSharp](https://github.com/jsboige/CoursIA/blob/main/MyIA.AI.Notebooks/Probas/Infer/Infer-01b-Premiers-Modeles-CSharp.ipynb)
- **Jeux** (chapitre 5) : `GameTheory/` (équilibres de Nash, jeux bayésiens, MARL, OpenSpiel). Entrée : [GameTheory-02-NormalForm-Python](https://github.com/jsboige/CoursIA/blob/main/MyIA.AI.Notebooks/GameTheory/GameTheory-02-NormalForm-Python.ipynb)
- **Apprentissage** (chapitre 6) : `ML/` (classification, régression, renforcement, ML.NET). Entrée : [ML-Cours-2.1-Workflow](https://github.com/jsboige/CoursIA/blob/main/MyIA.AI.Notebooks/ML/DataScienceWithAgents/02-ML-Cours/MLC-01-Workflow-ML-Python.ipynb)
- **IA Générative** (chapitre 7) : `GenAI/` (sous-séries Image, Audio, Video et Texte ; intégrations OpenAI/Anthropic/Semantic Kernel/Qwen). Entrée : [Texte-01_OpenAI_Intro](https://github.com/jsboige/CoursIA/blob/main/MyIA.AI.Notebooks/GenAI/Texte/Texte-01-OpenAI_Intro-Python.ipynb)
- **Trading** : `QuantConnect/` (cours partenaire `partner-course-quant-trading/` + pipelines de recherche `ML-Training-Pipeline/`, stratégies backtestées via QC Cloud). Entrée : [research-ML-RandomForest](https://github.com/jsboige/CoursIA/blob/main/MyIA.AI.Notebooks/QuantConnect/partner-course-quant-trading/kit-transitoire/01-ML-RandomForest/QCPartner-01-Research-ML-RandomForest-Python.ipynb)

---

# Familles du corpus et notebooks d'entrée

Le catalogue généré du dépôt (`COURSE_CATALOG.generated.*`) fait foi pour les comptes actualisés ; le tableau ci-dessous donne, pour chaque famille, son notebook d'entrée et ses domaines principaux :

| Famille | Notebook d'entrée | Domaines principaux |
|---|---|---|
| Search/Part1-Foundations | Search-01-StateSpace-Python | exploration informée/non informée |
| Search/Part2-CSP | CSP-01-Fundamentals-Python | satisfaction de contraintes |
| Search/Part3-Cas-pratiques | App-01-NQueens-Python | cas d'usage (N-Queens, Send+More=Money, planification) |
| Sudoku | Sudoku-01-Backtracking-Python | backtracking, propagation, OR-Tools |
| SymbolicAI | Z3-Python-01-Introduction | SMT, argumentation, Lean 4, smart-contracts |
| Probas/Infer | Infer-01b-Premiers-Modeles-CSharp | inférence bayésienne, réseaux de décision |
| GameTheory | GameTheory-02-NormalForm-Python | équilibres, MARL, OpenSpiel |
| ML | ML-Cours-2.1-Workflow | classification, régression, RL, ML.NET |
| GenAI/Image | GenAI-Image-01-Foundation | diffusion, ComfyUI, Qwen |
| GenAI/Audio | GenAI-Audio-01-Foundation | TTS, narration, VoiceDesign |
| GenAI/Video | GenAI-Video-01-Foundation | génération vidéo, animation |
| GenAI/Texte | Texte-01_OpenAI_Intro | OpenAI, Anthropic, Semantic Kernel |
| QuantConnect | research-ML-RandomForest | backtests QC Cloud, ML trading |

Le corpus n'est pas une collection passive : il porte des **mesures vérifiées** (sorties de cellules), des **académiques cités** (papiers SOTA, manuels de référence) et des **exercices étudiants** structurés autour de la règle `C.1` (pas d'erreur volontaire, stubs `pass`/`print`/`return None`). Chaque notebook est commité avec ses `outputs` (règle `C.2`) — la sortie n'est jamais inventée.

---
layout: cover
---

# Merci

Jean-Sylvain Boige
jsboige@myia.org
