# Séance « Un bon score, deux histoires » (90 minutes)

Fiche de l'enseignant. La feuille étudiante est
[`un-bon-score-deux-histoires-etudiant.md`](un-bon-score-deux-histoires-etudiant.md) :
elle se suffit à elle-même et ne contient aucune explication.

Tous les chiffres de cette fiche sont **recalculés par la lane qui l'écrit**, et
non repris d'un carnet ou d'un commentaire : le script
`scripts/curriculum/seance_un_bon_score_deux_histoires.py` rejoue les cellules
de génération du carnet ICT-15d, énumère les 576 tableaux 2×2, rejoue les
deux expériences de lecture et les trois joueurs de Wheeler. La commande est
donnée en fin de fiche.

---

## Prérequis

- Savoir additionner, compter, comparer deux pourcentages. Rien d'autre.
- Deux carnets ouverts : `GameTheory-03-Topology2x2-Python.ipynb` et
  `ICT-15d-CechObstruction-Python.ipynb` (corrigé par #35129).
- Papier, un stylo, 8 mots écrits sur des fiches, 6 questions.

## Matériel de l'enseignant

- Cette fiche.
- La feuille étudiante, imprimée une fois par binôme.
- Le tableau des nombres ci-dessous, pour ne pas les recalculer en séance.

---

## Déroulé, minute par minute

| Temps | Bloc | Ce que fait l'enseignant | Ce que font les étudiants |
|---:|---|---|---|
| 0–5 | Ouverture (5 min) | Annoncer les trois questions du rendu. Distribuer la feuille. | Lisent les trois questions. |
| 5–20 | 1. Compter les jeux 2×2 (15 min) | Lancer le carnet `GameTheory-03`. Demander le compte **avant** de regarder. | Comptent ; rendent leur conjecture. |
| 20–45 | 2. Le verdict bouge (25 min) | Lancer ICT-15d : verdict attendu, puis permutation des colonnes, puis fenêtre, puis bruit pur. | Écrivent le verdict **attendu** avant d'exécuter ; notent les écarts. |
| 45–65 | 3. Deux tableaux (20 min) | Distribuer la page 2 (les deux tableaux). Ne rien dire de plus. | Cherchent ce qui s'est passé dans chacun. |
| 65–85 | 4. Les trois joueurs (20 min) | Faire jouer les trois joueurs avec les fiches-mots. | Cherchent un test qui distingue les joueurs. |
| 85–90 | Rendu (5 min) | Recueillir les trois phrases. | Les écrivent. |

La séance dure **90 minutes, rendu compris** : 5 + 15 + 25 + 20 + 20 + 5.

Le rendu tient en **trois phrases**, une par question :

1. qu'a-t-on observé ?
2. quelle explication est exclue ?
3. laquelle survit encore ?

---

## Bloc 1 (15 min) — Compter les jeux 2×2

### Consigne à lire

> « Chaque joueur classe les quatre issues possibles du jeu, de la meilleure à
> la moins bonne. Un jeu 2×2 est donc une paire de classements. **Combien de
> jeux distincts y a-t-il, et combien d'entre eux ont exactement un équilibre
> pur ?** Écrire la conjecture avant de lancer le carnet. »

### Réponses attendues

Chaque joueur classe 4 issues : 4! = 24 classements par joueur, donc
24 × 24 = **576 tableaux**.

| Ce qu'on compte | Total | 0 équilibre pur | 1 | 2 |
|---|---:|---:|---:|---:|
| tableaux | 576 | 72 (12,5 %) | **432 (75 %)** | 72 (12,5 %) |
| après renommage des actions | 144 | 18 (12,5 %) | 108 (75 %) | 18 (12,5 %) |
| en échangeant aussi les joueurs | 78 | 9 (11,5 %) | 57 (73,1 %) | 12 (15,4 %) |

La réponse à « trois sur quatre ont un seul équilibre pur… de quoi ? » : **75 %
des tableaux ont exactement un équilibre pur**. Le dénominateur change quand
on quotiente par renommage des actions (144) puis par échange des joueurs
(78) ; le pourcentage, lui, reste proche de trois quarts.

### Erreurs fréquentes

- Compter 16 jeux au lieu de 576 : on compte les *résultats* du jeu, pas les
  *classements*. Les deux joueurs classent, donc 4! × 4!.
- Confondre « équilibre pur » et « équilibre de Nash faible » : l'équilibre
  pur est une case où **chacun** répond optimalement à la réponse de l'autre.
- Croire que 72 jeux sans équilibre pur sont « anormaux » : un jeu sans
  équilibre pur est parfaitement possible.

---

## Bloc 2 (25 min) — ICT-15d : le verdict bouge

### Consigne à lire

> « Dans le carnet ICT-15d, un instrument donne un verdict — TRIVIAL,
> INCONCLUSIVE ou NON_TRIVIAL — sur des séries de nombres. **Écrivez d'abord
> le verdict que vous attendez**, puis exécutez. Ensuite : permutez les
> colonnes, changez la fenêtre, et terminez par du bruit pur. »

### Protocole et réponses attendues

L'instrument est joué sur 4 substrats (Gray-Scott, Axelrod, Grokking, May) et
3 colonnes (proxys `spectral_gap`, `sens_mean`, `sens_max`). On balaie les
**6 ordres** des colonnes et les **5 nombres de fenêtres** du carnet (20, 25,
30, 35, 40) : 30 configurations par substrat. La largeur d'une fenêtre n'est
pas donnée : le carnet vise un nombre de fenêtres et en déduit la largeur
(`max(2, longueur // nombre de fenêtres)`, soit 136 pour Gray-Scott, 66 pour
Grokking et May, 13 pour Axelrod quand il vise 30 fenêtres). L'exercice du
carnet fait varier la largeur directement : ce n'est pas le même balayage.

| Substrat | NON_TRIVIAL sur 30 configurations | Configurations qui rendent TRIVIAL |
|---|---:|---|
| Gray-Scott | 25 / 30 | l'ordre `sens_max+sens_mean+spectral_gap`, aux 5 nombres de fenêtres (largeurs 204, 163, 136, 117, 102) |
| May | 28 / 30 | le même ordre, à 35 et 40 fenêtres (largeurs 57 et 50) |
| Grokking | 30 / 30 | aucune |
| Axelrod | 0 / 30 | toutes |

Chaque témoin est rejoué sur ces mêmes 30 configurations, avec la même
statistique. Le bruit pur : **trois colonnes de bruit indépendant, de même
longueur et dans les mêmes ordres, donnent NON_TRIVIAL 210 fois sur 210** sur
chacun des quatre substrats (score moyen 1,098 pour Gray-Scott, 1,071 pour
Grokking, 1,039 pour May, 1,002 pour Axelrod).

Le témoin des fenêtres mélangées (si le temps le permet) : les vraies
colonnes, mais avec les fenêtres mélangées séparément, donnent NON_TRIVIAL
**210 / 210** pour Gray-Scott, Grokking et May, **0 / 210** pour Axelrod. Le
score moyen des colonnes mélangées contre celui des vraies colonnes : 1,020
contre 1,378 pour Gray-Scott, 1,024 contre 1,157 pour May, 1,024 contre 0,649
pour Grokking, 0,000 contre 0,000 pour Axelrod.

Le témoin de la re-mesure : une seule grandeur (le `spectral_gap` de
Gray-Scott, à 30 fenêtres) mesurée trois fois, avec un bruit qui grandit,
rend NON_TRIVIAL **0 fois sur 2 000** sans bruit et avec un bruit de 10 % de
la dispersion de la grandeur, puis 17,6 % des essais à 20 %, 82,7 % à 30 % et
100 % à 50 %.

### La lecture (les trois questions du bloc)

- **Qu'a-t-on observé ?** Le verdict n'est pas stable : les mêmes données,
  dans un autre ordre de colonnes, donnent TRIVIAL — 5 configurations sur 30
  pour Gray-Scott, 2 sur 30 pour May. Et le verdict NON_TRIVIAL est exactement
  ce que donne du bruit pur, 210 fois sur 210 sur chaque substrat.
- **Quelle explication est exclue ?** « Le verdict NON_TRIVIAL montre que les
  données ont une structure » est exclue : du bruit pur affiche le même
  verdict. « Le verdict ne dépend **que** de la fenêtre » est exclue de la
  même façon : à nombre de fenêtres égal, un ordre rend TRIVIAL là où les
  cinq autres rendent NON_TRIVIAL, et c'est chaque fois le même — l'ordre
  `sens_max`, `sens_mean`, `spectral_gap`, celui où `sens_max` passe en tête.
  Pour Gray-Scott, cet ordre retourne le verdict
  aux 5 nombres de fenêtres ; pour May, à 35 et 40 seulement. Et l'inverse
  n'est pas vrai non plus : pour May, le même ordre rend NON_TRIVIAL à 20, 25
  et 30 fenêtres et TRIVIAL à 35 et 40 — le verdict dépend là **des deux**,
  de l'ordre des colonnes et du nombre de fenêtres.
- **Laquelle survit encore ?** Ce qui survit, c'est le **score** et son
  **écart** entre les vraies colonnes et les colonnes mélangées — mais
  seulement pour certains substrats : Grokking sort à 0,649 quand ses
  versions mélangées sont autour de 1,0, tandis que Gray-Scott sort à 1,378
  et May à 1,157, plus hauts que leurs versions mélangées (1,020 et 1,024) ;
  Axelrod reste à 0,000 des deux côtés. La phrase « le score prouve qu'il y a
  une structure » ne survit pas ; « le score se lit par contraste avec sa
  version mélangée, et cette lecture est substrat par substrat » survit.

### Erreurs fréquentes

- Écrire le verdict **après** avoir exécuté : la notation avant l'exécution
  est ce qui rend l'écart instructif.
- Croire que « 25/30 » est un taux de succès du jeu de données : c'est un
  taux de configurations qui rendent le même verdict.
- Oublier le témoin du bruit pur : c'est lui qui casse l'explication naïve.
- Lire le score moyen des vraies colonnes sans le score moyen des colonnes
  mélangées : c'est la comparaison qui porte l'information, pas la valeur.

---

## Bloc 3 (20 min) — Deux tableaux, le même score

### Consigne à lire

> « Voici deux tableaux de lecture, sans légende. Huit lecteurs jugent une
> thèse avant puis après une phrase qui change la confiance ; on compte ceux
> qui passent de « tombe » à « tient », et ce nombre s'appelle le **score**.
> **Dans les deux tableaux, le score est le même — 8 pour A, 7 pour B — et A
> bat B sur 24 paires sur 24.** **Qu'est-ce qui s'est passé dans chacun ?** »

Ne rien dire de plus avant qu'ils aient rendu leurs hypothèses.

### Réponses attendues

| Avant → après | Tableau 1, texte A | Tableau 1, texte B | Tableau 2, texte A | Tableau 2, texte B |
|---|---:|---:|---:|---:|
| tombe → tient | 8 | 7 | 8 | 7 |
| tient → tient | 0 | **1** | 0 | 0 |
| tombe → tombe | 0 | 0 | 0 | **1** |
| tient → tombe | 0 | 0 | 0 | 0 |
| *parmi ceux qui tombaient au départ : changeants* | *8 sur 8* | *7 sur 7* | *8 sur 8* | *7 sur 8* |

Les quatre transitions sont exhaustives : aucun lecteur ne passe de « tient »
à « tombe ». La dernière ligne se lit dans les lignes du dessus : on compte
ceux qui étaient « tombe » **avant** la phrase (les lignes « tombe → tient »
et « tombe → tombe »), puis on regarde combien de ces lecteurs sont passés à
« tient ».

Le **score** d'un texte est le nombre de lecteurs que la phrase convainc (les
passages « tombe → tient ») : **8 pour A, 7 pour B, dans les deux tableaux**.
C'est le même score dans les deux tableaux ; ce qui change, c'est le
dénominateur.

Une **paire** est une thèse et l'objection qu'on lui oppose. Chaque lecteur en
lit 24. Ici, un lecteur réagit de la même façon aux 24 ; les tableaux peuvent
donc compter les lecteurs, une fois chacun. « A bat B sur 24 paires sur 24 »
veut dire que, sur chacune des 24 paires, le nombre de lecteurs passés de
« tombe » à « tient » est strictement plus grand pour A que pour B. Les
tableaux donnent le total, pas le détail paire par paire.

- **Tableau 1** : parmi les lecteurs qui **tombaient** au départ, la phrase en
  convainc **8 sur 8** du côté de A et **7 sur 7** du côté de B — elle a
  convaincu tout ce qu'elle pouvait convaincre. B n'a que 7 convaincus parce
  que la différence, elle, existait **avant** la phrase : en B, un lecteur
  était déjà « tient » et n'avait rien à changer.
- **Tableau 2** : les **huit** lecteurs tombaient au départ, des deux côtés. La
  phrase en convainc **8 sur 8** du côté de A et **7 sur 8** du côté de B : un
  lecteur de B, déjà tombé, **reste tombé**. Ici toute la différence apparaît
  **après** la phrase.
- **Le contraste qui fait la leçon** : 7 sur 7 dans le tableau 1 contre 7 sur
  8 dans le tableau 2, à score identique (8 pour A, 7 pour B dans les deux
  tableaux ; A bat B sur 24 paires sur 24 dans les deux). « 7 lecteurs
  changent d'avis » ne veut rien dire tant que le dénominateur n'est pas
  écrit.
- Même score, deux histoires : « A bat B sur 24 paires sur 24 » ne dit rien de
  ce qui s'est passé en amont ni de ce qui se passerait si la phrase changeait.
- **Exclu** : « deux tableaux de même score racontent la même chose ».
- **Survit** : « pour comparer deux résultats, il faut regarder la
  décomposition, pas seulement le score ».
- Les données sont **fabricées** : le dire aux étudiants à la fin du bloc.

### Erreurs fréquentes

- Conclure, dans le tableau 1, que le texte B convainc moins bien : il a
  convaincu 7 lecteurs sur les 7 qui restaient à convaincre. Cette conclusion
  n'est juste que dans le tableau 2.
- Croire que dans le tableau 1 un lecteur de B « a changé quand même » : il
  est en « tient → tient », il n'est jamais tombé. Un lecteur déjà « tient »
  ne change pas ; seuls ceux qui étaient tombés peuvent changer.
- Perdre la taille des colonnes : chaque colonne compte **8 lecteurs** (8 + 0 +
  0 + 0 = 8 pour A, 7 + 1 + 0 + 0 = 8 pour B dans le tableau 1 ; 8 + 0 + 0 + 0
  et 7 + 0 + 1 + 0 dans le tableau 2). Une ligne compte un parcours, pas un
  lecteur : pour comparer deux textes, passer par « parmi ceux qui tombaient ».

---

## Bloc 4 (20 min) — Les trois joueurs de Wheeler

### Consigne à lire

> « Trois joueurs répondent à des questions oui/non. Le premier — le **mot
> gardé** — garde un mot depuis le début ; le deuxième — le **mot tiré** — en
> tire un à chaque reprise ; le troisième — le **sans mot** — n'a pas de mot
> et reste cohérent. **Cherchez un test qui les distingue.** Vous avez 8 mots
> et 6 questions. »

Une **reprise** est une série de questions posées à la suite ; le protocole
mesuré ici en compte trois, de huit questions chacune (64 mots, 24 questions,
8 par reprise). En salle, on joue une version réduite : 8 mots, 6 questions en
trois reprises de deux questions, dont une question reposée à chaque reprise.
Les reprises sont **indépendantes** : au début de chacune, le joueur *mot
tiré* tire un nouveau mot et le joueur *sans mot* repart de tous les mots —
ce qu'il a répondu avant ne le contraint plus. On peut donc poser à nouveau une
question déjà posée à une reprise précédente.

### Réponses attendues

Les joueurs **mot tiré** et **sans mot** ont **exactement la même loi de
réponse** : ils ne se distinguent par aucune question. Mesure : **4 116 égalités
exactes, 0 écart** (4 096 tables de 3 mots et 4 questions énumérées
exhaustivement, plus 20 tables à la taille du protocole — 64 mots, 24 questions,
8 par reprise — et 20 tables en questions adaptatives, ces dernières donnant 20
égalités de plus).

La variante adaptative (la question dépende de l'historique : `(3 × longueur
de l'historique + 5 × somme des bits) mod 24`) donne le même résultat : les
deux lois restent identiques.

**Entre ces deux joueurs, le test cherché n'existe pas. C'est la leçon.**

**En revanche, le joueur *mot gardé* se distingue des deux autres**, et le
test le plus simple est le suivant : on **repose la même question à une
reprise suivante**. Le joueur *mot gardé* garde le même mot d'un bout à
l'autre, donc sa réponse ne bouge jamais ; chez le joueur *mot tiré* (il
change de mot à chaque reprise) comme chez le joueur *sans mot* (il écarte à
chaque question les mots incompatibles et choisit au hasard parmi les mots
restants), la réponse peut changer. Un étudiant qui trouve ce test a raison :
l'enseignant doit l'accueillir comme une bonne réponse, pas comme une erreur.

Précision à donner si la question vient : c'est un test **au niveau des lois**,
et il ne joue que dans un sens. Sur une partie particulière, il arrive que le
joueur *mot tiré* ou le joueur *sans mot* donne par hasard la même réponse
deux fois ; ce qui est vrai, c'est que leur réponse **peut** changer, et que
celle du joueur *mot gardé* ne bouge jamais. Donc : une réponse qui change
exclut le joueur *mot gardé* ; une réponse qui ne change pas n'exclut rien.
Dans une même reprise, il n'y a aucun test : les trois joueurs restent toujours
compatibles avec au moins un mot, et une suite de réponses qu'aucun d'eux ne
peut donner n'en est pas un. Un test ne joue donc qu'entre des reprises.

Question bonus : trois reprises compatibles deux à deux laissent `{a, b}`,
`{b, c}` et `{a, c}`. Chaque paire s'accorde, les trois ensemble non
(intersections deux à deux : `{b}`, `{a}`, `{c}` ; intersection des trois :
vide).

C'est aussi un test : le joueur *mot gardé* laisse toujours son mot dans les
trois ensembles. Une intersection vide l'exclut, même si aucune question n'a
été reposée.

- **Exclu** : « un test peut distinguer le joueur **sans mot** du joueur
  **mot tiré** ».
- **Survit** : « le joueur **sans mot** est cohérent » — ce qui reste est une
  propriété du *protocole*, pas du joueur. Et le joueur **mot gardé** se
  distingue, lui : sa réponse à une question reposée ne bouge jamais, alors
  que celle des deux autres peut bouger.

### Erreurs fréquentes

- Chercher un test entre le joueur **mot tiré** et le joueur **sans mot** :
  ces deux lois sont identiques, aucune question ne les sépare. Le test qui
  existe porte sur le joueur **mot gardé**.
- Croire avoir trouvé un test parce que deux joueurs ont répondu différemment
  à **une** question : *mot tiré* et *sans mot* suivent la même loi, et deux
  parties de même loi peuvent différer par hasard.
- Croire qu'une réponse qui ne change pas désigne le joueur **mot gardé** :
  elle n'exclut aucun joueur, les deux autres ayant pu tomber d'accord par
  hasard.
- Oublier le cas bonus : sans qu'aucune question soit reposée, il exclut lui
  aussi le joueur **mot gardé**.

---

## Les trois questions du rendu

| Question | Ce qu'on attend |
|---|---|
| Qu'a-t-on observé ? | Un même verdict (ou un même score) peut accompagner deux histoires : l'ordre des colonnes change le verdict, le bruit pur donne le même verdict, le score brut ne dit rien sur ce qui s'est passé. |
| Quelle explication est exclue ? | « Un bon score suffit à dire que le phénomène est réel » — et « deux résultats de même score racontent la même chose ». |
| Laquelle survit encore ? | Il faut un **témoin** (bruit, mélange, re-mesure) et lire l'écart entre le signal et sa version dégradée, pas le verdict seul. |

---

## Erreurs fréquentes (tous blocs)

- Prendre le score pour une preuve : le score mesure un écart par rapport à
  quelque chose ; sans témoin, il ne mesure rien.
- Oublier d'écrire la conjecture **avant** l'exécution.
- Croire que « ça ne marche qu'avec mes données » : c'est exactement ce que
  les témoins (bruit, mélange) sont là pour exclure.

---

## S'il manque 20 minutes

Couper dans cet ordre, sans toucher au rendu :

1. **Le témoin « fenêtres mélangées » du bloc 2** (5 min) — c'est le plus
   coûteux et le plus facultatif : le témoin « bruit pur » suffit à casser
   l'explication naïve. Ne pas couper le bruit pur.
2. **Le compte en 78 classes du bloc 1** (5 min) : s'arrêter aux 144 classes
   (renommage des actions).
3. **La variante adaptative du bloc 4** (5 min) : ne garder que l'égalité des
   deux lois.
4. **Le cas bonus des trois reprises** du bloc 4 (5 min) — il est facultatif,
   mais c'est l'illustration la plus parlante.

À ne pas couper : les trois questions du rendu, le témoin du bruit pur, et la
décomposition des deux tableaux.

Si l'on manque **encore** 20 minutes : garder les blocs 1 et 3 (les deux plus
autonomes), et traiter le bloc 2 en version courte — verdict sur un seul
substrat (Grokking, 30/30) puis bruit pur (210/210) ; le bloc 4 se remplace
par la lecture de la réponse attendue.

---

## Recalculer les chiffres

Depuis la racine du dépôt :

```bash
python scripts/curriculum/seance_un_bon_score_deux_histoires.py --section tout
python scripts/curriculum/seance_un_bon_score_deux_histoires.py --section cech --json
```

Le script ne réécrit rien : il **rejoue** les cellules de génération du carnet
ICT-15d (les quatre substrats), énumère les tableaux 2×2, rejoue les deux
expériences de lecture et les trois lois de Wheeler. Un chiffre de cette
fiche qui ne sort pas de ce script n'a pas sa place ici.
