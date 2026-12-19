# Chantier 1 — tranche A16 : loi V — le second témoin (substrat argumentation) est un témoin de contrôle : la loi y est **bornée**, pas confirmée

**EPIC** : [#12204](https://github.com/jsboige/CoursIA/issues/12204) · **lane** `myia-ai-01:CoursIA-2` · **date de mesure** 2026-12-12
**Base** : `a4d2845a98c59` (`origin/main`)
**Tranche précédente** : [A15](12204-ict-chantier-1-a15.md) (statuation de `institutionnaliser`)
**Tranches sœurs** : [A7](12204-ict-chantier-1-a7.md) (LOI IV adoptée) · [A11](12204-ict-chantier-1-a11.md) (ops 3 et 5 promues) · [A12](12204-ict-chantier-1-a12.md) (`réviser une croyance` promue) · [audit froid](12204-ict-chantier-1-audit-froid.md)

## Ce que cette tranche fait

Elle mesure le **second témoin** de la loi V que la proposition du 2026-12-06 (fil de l'EPIC) demandait, sur le substrat que cette proposition nommait : `ict/argumentation.py`.

Elle ne statue pas. Elle rend un **verdict de mesure** et une **condition de rétrogradation proposée**, et elle nomme le candidat du témoin qui manque.

## 1. La question, et d'où elle vient

La loi V, énoncée par la proposition du 2026-12-06 :

> *« Quand deux transformations ouvrent la même action, la structure du jeu commute mais les gains ne commutent pas : le premier poseur capture la coordonnée (paiement 1.0), le second devient tiers (0.5). Toute opération de la table doit donc dire si elle commute sur les gains ou si elle les redistribue selon un ordre de pose. »*

**Premier témoin** : `MyIA.AI.Notebooks/IIT/ICT-Series/ICT-46-Strate7-FreeCoordinates-Python.ipynb`, cellule `1df2880c` (vingt-cinquième) — ouvertures disjointes : structure et gains commutent ; ouvertures chevauchantes : la structure commute, les gains non, le premier poseur prend la part entière et le second la moitié ; la **somme des dettes** reste, elle, indépendante de l'ordre. L'organe qui produit cette mesure est `MyIA.AI.Notebooks/IIT/ICT-Series/ict/free_coordinates.py:275` (`composition_report`), dont le cas négatif est écrit dans le source : *« une non-commutativite mesuree sur ce cas serait un defaut de l'organe, pas un resultat »*.

**Ce qui manquait** : un second témoin, sur un autre substrat. La proposition nommait le candidat — *« `ict/argumentation.py` expose `preferred_extensions` ; reste à vérifier si deux extensions préférées qui se recouvrent se disputent de la même façon les gains »* — et le laissait explicitement non mesuré : *« Sans second témoin, l'entrée reste en file d'attente. »*

## 2. Le protocole, rejoué sur un autre substrat

Le protocole est celui de `composition_report` : deux coups qui se recouvrent sur une même ressource, dans les deux ordres de pose ; les quatre axes ; un témoin négatif (deux coups disjoints). Seule la **correspondance des termes** change, et c'est là que tout se joue.

| Loi V (coordonnées libres) | Argumentation (Dung) | Statut de la correspondance |
|---|---|---|
| le jeu `G0` (agents, actions, gains) | le cadre de Dung (arguments, attaques) | correspondance |
| une transformation qui **ouvre** une action | une **arrivée** d'argument qui attaque la ressource | correspondance |
| la ressource partagée (l'action `signer`) | la **ressource disputée** (un argument que les deux coups attaquent) | correspondance |
| le premier poseur **capture** (part entière) | le premier arrivé est **accepté** à son pas | correspondance **imparfaite** — voir §4 |
| le second devient **tiers** (moitié de part) | le second arrivé est **rejeté** | correspondance **imparfaite** |
| les **gains** (le paiement, divisible) | — | **pas de correspondance** |

La dernière ligne est le cœur du verdict : la sémantique de Dung **n'a pas de gains**. Un argument est accepté ou ne l'est pas ; il n'est jamais partagé. La « part » du perdant n'a donc pas d'équivalent, et c'est exactement ce que la mesure devait montrer.

## 3. Les mesures

Cellule exécutée : `MyIA.AI.Notebooks/IIT/ICT-Series/ICT-Argumentation-BeliefTrajectories-Python.ipynb`, cellule `b0ab82c3` (§8bis), sur le noyau `python3` ; quatre assertions exécutables vertes.

**Chevauchement** — deux coups qui attaquent la même ressource et s'attaquent mutuellement :

| Mesure | Ordre A-puis-B | Ordre B-puis-A | Commute ? |
|---|---|---|---|
| labeling final | `{0: undec, 1: undec, 2: undec}` | `{0: undec, 1: undec, 2: undec}` | **oui** |
| états de la trajectoire | `(-1, 2, -1)`, `(-1, 1, 1)`, `(1, 1, 1)` | `(-1, -1, 2)`, `(-1, 1, 1)`, `(1, 1, 1)` | non (au premier pas seulement) |
| trace (temporairement acceptés) | `{1}` | `{2}` | **non** |

Le labeling `grounded` du cadre complet est `{0: undec, 1: undec, 2: undec}` et les extensions préférées sont `{1}` et `{2}` : **deux captures candidates, aucune règle pour en choisir une**, et l'ensemble ne dépend pas de l'ordre.

**Témoin négatif** — deux coups disjoints (l'un touche la ressource `0`, l'autre la ressource `2`) : labeling final `{0: out, 1: in, 2: out, 3: in}` dans les deux ordres, trace `{1, 3}` dans les deux ordres. Ni l'état final ni la trace ne bougent quand l'ordre est inversé.

## 4. Le verdict

**Ce substrat ne peut pas être le second témoin de la loi V : il en est le témoin de contrôle.**

Trois raisons, toutes mesurées :

1. **L'état final commute, toujours.** Le labeling `grounded` est le plus petit point fixe de la fonction caractéristique de Dung (`MyIA.AI.Notebooks/IIT/ICT-Series/ict/argumentation.py:112`) : il est une fonction du **graphe seul**. Aucun ordre d'arrivée ne peut le changer — ce n'est pas un hasard de l'exemple, c'est la propriété de l'opérateur.
2. **La capture est effacée au point fixe.** Le premier arrivé est bien accepté à son pas — il n'a pas encore d'attaquant présent — mais dès que l'autre arrive, les deux deviennent `undec`. Le premier poseur **ne garde** rien. Ce qui subsiste de l'ordre de pose est une **trace** (un état transitoire de la trajectoire), pas un **gain** : rien n'est divisé, rien n'est conservé.
3. **Il n'y a pas de gains, donc pas de « second devient tiers ».** Le perdant est `undec`, sans part. La demi-part du second poseur des coordonnées libres n'a pas d'équivalent ici.

Ce que la mesure établit, en revanche, c'est une **condition d'application** de la loi, que la proposition du 2026-12-06 n'avait pas encore isolée :

> **Condition de rétrogradation proposée (loi V).** La non-commutativité des gains suppose une **ressource divisible** — une part, un paiement — et un **ordre de pose qui laisse sa trace dans l'état final**. Là où le résultat est le point fixe d'un opérateur monotone (sémantique de Dung), l'état final est indépendant de l'ordre et l'effet de l'ordre se réduit à une trace transitoire : la loi **ne s'y applique pas**, et son application à un tel substrat serait une **erreur de transferring**, pas un résultat.

C'est une condition *falsifiable* : elle se teste sur n'importe quel substrat en une question — *l'état final dépend-il de l'ordre de pose ?* — et elle rend le second témoin **plus exigeant**, non plus facile : il faudra un substrat où la réponse est « oui ».

## 5. Ce que cette tranche ne fait pas

- Elle **ne statue pas** la loi V : l'entrée reste **en file d'attente**, comme le prescrit la proposition du 2026-12-06 — un second témoin reste absent.
- Elle **ne promeut pas** d'opération : la table des opérations n'est pas touchée.
- Elle ne touche **aucun** autre carnet de la série, ni le premier témoin (ICT-46), ni les dix carnets de l'escalier « lentille » (36c/36d/36e/36f/36g/36h).
- Elle n'affirme rien sur le **contenu** d'un débat réel : les cadres de Dung sont définis par leur topologie.

## 6. Le candidat du second témoin, nommé et non mesuré

La condition de rétrogradation impose le cahier des charges du témoin qui manque : un substrat qui a **des gains** (une part, un paiement) et un **recouvrement** (deux transformations qui se disputent la même ressource).

Le candidat naturel est le **jeu coopératif à gains** — la décomposition de Möbius et les valeurs de Shapley (série `ChoixSocial`, carnets `06b` et voisins) : là, un joueur peut être capturé *pour une part*, et l'ordre de pose est un fait mesurable (la coalition qui se forme d'abord, la part qu'elle prend). Ce n'est **pas** mesuré ici : cette tranche énonce où le chercher.

## 7. Traçabilité

| Témoin | Emplacement | État |
|---|---|---|
| Premier témoin de la loi (coordonnées libres) | `MyIA.AI.Notebooks/IIT/ICT-Series/ICT-46-Strate7-FreeCoordinates-Python.ipynb`, cellule `1df2880c` | mesuré, antérieur à cette tranche |
| Organe du premier témoin | `MyIA.AI.Notebooks/IIT/ICT-Series/ict/free_coordinates.py:275` (`composition_report`) | antérieur |
| Second témoin (argumentation) | `MyIA.AI.Notebooks/IIT/ICT-Series/ICT-Argumentation-BeliefTrajectories-Python.ipynb`, cellule `b0ab82c3` (§8bis) | mesuré par cette tranche |
| Pré-enregistrement de la mesure | même carnet, cellule `88035f1b` | écrit avant l'exécution |
| Lecture de la mesure | même carnet, cellule `ea57657b` | postérieure à l'exécution |
| Sémantique invoquée | `MyIA.AI.Notebooks/IIT/ICT-Series/ict/argumentation.py:112`, `:185`, `:226` | antérieure |
