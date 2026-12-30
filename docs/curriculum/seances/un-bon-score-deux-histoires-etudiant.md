# Un bon score, deux histoires — feuille étudiante

90 minutes. Prévoyez un stylo : vous écrirez vos réponses au fur et à mesure,
et les trois phrases du rendu à la fin.

À rendre, en trois phrases :

1. **Qu'a-t-on observé ?**
2. **Quelle explication est exclue ?**
3. **Laquelle survit encore ?**

---

# Page 1

## 1. Compter les jeux 2×2 (15 min)

Un jeu 2×2 : deux joueurs, deux actions chacun, quatre issues possibles.
Chaque joueur **classe les quatre issues**, de la meilleure à la moins bonne.

Ouvrez `GameTheory-03-Topology2x2-Python.ipynb`.

**Écrivez d'abord votre conjecture, avant de lancer quoi que ce soit :**

- Combien y a-t-il de jeux distincts ?
- Combien de ces jeux ont exactement **un** équilibre pur ? (un équilibre pur
  est une issue où chacun des deux joueurs joue optimally face à ce que fait
  l'autre)

| | Ma conjecture | Ce que je trouve |
|---|---|---|
| Nombre de jeux distincts | | |
| Nombre de jeux avec exactement un équilibre pur | | |

> ---------------------------------------------------------------

## 2. Le verdict qui bouge (25 min)

Ouvrez `ICT-15d-CechObstruction-Python.ipynb`. L'instrument joue sur quatre
séries de nombres (Gray-Scott, Axelrod, Grokking, May) et donne un verdict :
`TRIVIAL`, `INCONCLUSIVE` ou `NON_TRIVIAL`.

**Écrivez le verdict que vous attendez, puis exécutez.**

| Série | Verdict que j'attends | Verdict obtenu |
|---|---|---|
| Gray-Scott | | |
| Axelrod | | |
| Grokking | | |
| May | | |

Puis, dans cet ordre :

1. **Permutez les colonnes.** Le verdict change-t-il ? Sur quelles séries ?
2. **Changez la fenêtre** (la taille des blocs de nombres lus). Le verdict
   change-t-il ?
3. **Terminez par du bruit pur** : trois colonnes de nombres aléatoires,
   indépendantes. Le verdict est-il `NON_TRIVIAL` ?

Ce que j'observe :

> ----------------------------------------------------------------
> ----------------------------------------------------------------

> ----------------------------------------------------------------
> ----------------------------------------------------------------

> ----------------------------------------------------------------
> ----------------------------------------------------------------

## 3. Deux tableaux, le même score (25 min)

Huit lecteurs jugent une thèse, **avant** puis **après** une phrase qui
change la confiance. On compte ceux qui passent de « tombe » à « tient ».
Les 24 paires de chaque expérience sont identiques.

**Tableau 1**

| Avant → après | Texte A | Texte B |
|---|---:|---:|
| tombe → tient | 8 | 7 |
| tient → tient | 0 | 1 |
| tombe → tombe | 0 | 0 |

**Tableau 2**

| Avant → après | Texte A | Texte B |
|---|---:|---:|
| tombe → tient | 8 | 7 |
| tient → tient | 0 | 0 |
| tombe → tombe | 0 | 1 |

Dans les deux tableaux, **A bat B sur 24 paires sur 24** : même score.

**Questions :**

1. Qu'est-ce qui s'est passé dans le tableau 1 ?
2. Qu'est-ce qui s'est passé dans le tableau 2 ?
3. Le score « A bat B sur 24 paires sur 24 » permet-il de dire que les deux
   tableaux racontent la même chose ? Que faut-il regarder en plus ?

> ----------------------------------------------------------------
> ----------------------------------------------------------------

> ----------------------------------------------------------------
> ----------------------------------------------------------------

> ----------------------------------------------------------------
> ----------------------------------------------------------------

## 4. Les trois joueurs (25 min)

Trois joueurs répondent à des questions **oui / non**.

- **Joueur 1 — le mot gardé** : il garde un mot depuis le début et ne le
  change pas.
- **Joueur 2 — le mot tiré** : il tire un mot à chaque reprise.
- **Joueur 3 — le joueur sans mot** : il n'a pas de mot et reste cohérent
  d'une question à l'autre.

Matériel : 8 mots écrits sur des fiches, 6 questions.

**Votre travail : trouver un test qui distingue ces joueurs.** Une question
est un test si sa réponse dépend du joueur.

Testez, notez, et dites quel test vous retenez (ou pourquoi il n'existe pas) :

> ----------------------------------------------------------------
> ----------------------------------------------------------------

> ----------------------------------------------------------------
> ----------------------------------------------------------------

**Question bonus.** Trois reprises laissent chacune un ensemble de mots
possibles. Regardez les ensembles deux par deux, puis les trois ensemble :
qu'est-ce qui s'accorde, et qu'est-ce qui ne s'accorde pas ?

> ----------------------------------------------------------------
> ----------------------------------------------------------------

---

# Rendu

Écrivez ici vos trois phrases, une par question.

1. **Qu'a-t-on observé ?**

   > ----------------------------------------------------------------

2. **Quelle explication est exclue ?**

   > ----------------------------------------------------------------

3. **Laquelle survit encore ?**

   > ----------------------------------------------------------------
