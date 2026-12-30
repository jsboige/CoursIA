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
  `ICT-15d-CechObstruction-Python.ipynb` (corrigé par la suite).
- Papier, un stylo, 8 mots écrits sur des fiches, 6 questions.

## Matériel de l'enseignant

- Cette fiche.
- La feuille étudiante, imprimée deux fois (une par binôme).
- Le tableau des nombres ci-dessous, pour ne pas les recalculer en séance.

---

## Déroulé, minute par minute

| Temps | Bloc | Ce que fait l'enseignant | Ce que font les étudiants |
|---:|---|---|---|
| 0–3 | Ouverture | Annoncer les trois questions du rendu. Distribuer la feuille. | Lisent les trois questions. |
| 3–18 | 1. Compter les jeux 2×2 | Lancer le carnet `GameTheory-03`. Demander le compte **avant** de regarder. | Comptent ; rendent leur conjecture. |
| 18–43 | 2. Le verdict bouge | Lancer ICT-15d : verdict attendu, puis permutation des colonnes, puis fenêtre, puis bruit pur. | Écrivent le verdict **attendu** avant d'exécuter ; notent les écarts. |
| 43–68 | 3. Deux tableaux | Distribuer la page 2 (les deux tableaux). Ne rien dire de plus. | Cherchent ce qui s'est passé dans chacun. |
| 68–90 | 4. Les trois joueurs | Faire jouer les trois joueurs avec les fiches-mots. | Cherchent un test qui distingue les joueurs. |
| 90–95 | Rendu | Recueillir les trois phrases. | Les écrivent. |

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
> pur ? Écrire la conjecture avant de lancer le carnet. »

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
  verdict. « Le verdict dépend de la fenêtre » est aussi exclue : à nombre de
  fenêtres égal, un ordre rend TRIVIAL là où les cinq autres rendent
  NON_TRIVIAL, et c'est chaque fois le même — celui où `sens_max` passe en
  tête. Pour Gray-Scott, cet ordre retourne le verdict aux 5 nombres de
  fenêtres ; pour May, à 35 et 40 seulement.
- **Laquelle survit encore ?** Ce qui survit, c'est le **score** et son
  **écart** entre les vraies colonnes et les colonnes mélangées — mais
  seulement pour certains substrats : Grokking sort à 0,649 quand ses
  versions mélangées sont autour de 1,0, tandis que Gray-Scott sort à 1,378
  et May à 1,157, plus hauts que leurs versions mélangées (1,020 et 1,024) ;
  Axelrod reste à 0,000 des deux côtés. La phrase « le score prouve qu'il y a
  une structure » ne survit pas ; « le score se lit par contraste avec sa
  version mélangée, et cette lecture est substrat par substrat » survit.

### Erreurs fréquentes

- Écrire le verdict **après** avoir exécuté : le notation avant l'exécution
  est ce qui rend l'écart instructif.
- Croire que « 25/30 » est un taux de succès du jeu de données : c'est un
  taux de configurations qui rendent le même verdict.
- Oublier le témoin du bruit pur : c'est lui qui casse l'explication naïve.
- Lire le score moyen des vraies colonnes sans le score moyen des colonnes
  mélangées : c'est la comparaison qui porte l'information, pas la valeur.

---

## Bloc 3 (25 min) — Deux tableaux, le même score

### Consigne à lire

> « Voici deux tableaux de lecture, sans légende. Huit lecteurs jugent une
> thèse avant puis après une phrase qui change la confiance ; on compte ceux
> qui passent de « tombe » à « tient ». **Dans les deux tableaux, A bat B sur
> 24 paires sur 24.** Les deux tableaux ont donc le même score. **Qu'est-ce
> qui s'est passé dans chacun ? »

Ne rien dire de plus avant qu'ils aient rendu leurs hypothèses.

### Réponses attendues

| Avant → après | Tableau 1, texte A | Tableau 1, texte B | Tableau 2, texte A | Tableau 2, texte B |
|---|---:|---:|---:|---:|
| tombe → tient | 8 | 7 | 8 | 7 |
| tient → tient | 0 | **1** | 0 | 0 |
| tombe → tombe | 0 | 0 | 0 | **1** |

- **Tableau 1** : la phrase agit **pareil sur les deux textes** (7 lecteurs
  changent d'avis de chaque côté) ; B tombait simplement un peu moins au
  départ, un lecteur était déjà ferme.
- **Tableau 2** : la phrase agit **moins sur B** : 7 lecteurs changent d'avis
  sur B comme sur A, mais un lecteur de B, déjà tombé, **reste tombé**. La
  phrase n'a rien réussi sur lui.
- Même score, deux histoires : « A bat B sur 24 paires sur 24 » ne dit rien de
  ce qui s'est passé en amont ni de ce qui se passerait si la phrase changeait.
- **Exclu** : « deux tableaux de même score racontent la même chose ».
- **Survit** : « pour comparer deux résultats, il faut regarder la
  décomposition, pas seulement le score ».
- Les données sont **fabricées** : le dire aux étudiants à la fin du bloc.

### Erreurs fréquentes

- Lire le tableau en colonnes : A et B n'ont pas les mêmes lignes. Lire en
  lignes (avant → après), puis comparer les colonnes deux à deux.
- Conclure que B « est moins changeable » dans le tableau 2 : dans le tableau
  2, B change **moins** seulement parce qu'un lecteur était déjà tombé ; dans
  le tableau 1, un lecteur de B était ferme et a changé quand même.
- Oublier que 8 + 0 + 0 = 8 et 7 + 1 + 0 = 8 : la seconde colonne ne compte
  pas 8 lecteurs mais 8 réponses possibles.

---

## Bloc 4 (25 min) — Les trois joueurs de Wheeler

### Consigne à lire

> « Trois joueurs répondent à des questions oui/non. Le premier garde un mot
> depuis le début ; le deuxième en tire un à chaque reprise ; le troisième
> n'a pas de mot et reste cohérent. **Cherchez un test qui les distingue.**
> Vous avez 8 mots et 6 questions. »

### Réponses attendues

Les deux derniers joueurs ont **exactement la même loi de réponse** : le
joueur sans mot et le joueur à branche fixée ne se distinguent par aucune
question. Mesure : **4 116 égalités exactes, 0 écart** (4 096 tables de 3 mots
et 4 questions énumérées exhaustivement, plus 20 tables à la taille du
protocole — 64 mots, 24 questions, 8 par reprise — et 20 tables en questions
adaptatives, ces dernières donnant 20 égalités de plus).

La variante adaptative (la question dépende de l'historique : `(3 × longueur
de l'historique + 5 × somme des bits) mod 24`) donne le même résultat : les
deux lois restent identiques.

**Le test cherché n'existe pas. C'est la leçon.**

Question bonus : trois reprises compatibles deux à deux laissent `{a, b}`,
`{b, c}` et `{a, c}`. Chaque paire s'accorde, les trois ensemble non
(intersections deux à deux : `{b}`, `{a}`, `{c}` ; intersection des trois :
vide).

- **Exclu** : « un test peut distinguer le joueur sans mot du joueur à
  branche fixée ».
- **Survit** : « le joueur sans mot est cohérent » — ce qui reste est une
  propriété du *protocole*, pas du joueur.

### Erreurs fréquentes

- Croire avoir trouvé un test parce que deux joueurs ont répondu différemment
  sur **une** question : c'est le protocole qui a changé la question, pas le
  joueur qui a changé d'avis.
- Oublier le cas bonus : c'est lui qui montre que l'incohérence globale peut
  venir de la **question**, pas du joueur.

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
