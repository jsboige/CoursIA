# Metajeux — modifier l'espace des jeux plutôt qu'y jouer

Sous-dossier de la série [GameTheory](../README.md). Les carnets qui y vivent ne résolvent pas un
jeu donné : chacun isole un **geste sur la représentation** — composer des jeux ouverts, abstraire
un jeu trop grand, témoigner qu'un chemin existe ou ne peut pas exister. Le voisin d'amont dans la
navigation est [GameTheory-17 — RL multi-agents](../GameTheory-17-MultiAgent-RL-Python.ipynb) :
la marche 01 s'y chaîne, et l'escalier se lit **après** le parcours principal, jamais à sa place.
[03b — Co-design bilevel](Metajeux-03b-Bilevel-PPO-Python.ipynb) descend ici (ex-`19b`, décision
c.6901721968) : il étend la marche 03 d'une marche d'un cran, sans prendre rang dans le chemin
linéaire.

Note de conception : [commentaire `6712250655` sur #20316](https://github.com/jsboige/CoursIA/issues/20316#issuecomment-6712250655) —
table de mapping (règle notebook-accretion-numbering §5.5) et hypothèses consignées ; cette page
en est la mise en étalage.

## Comment lire ce README — découverte

Ce README décrit un **escalier de marches**, pas un menu : chaque marche hérite de la précédente
(02 casse ce que 01 pose, 06 casse ce que 04-05 attestent), et la colonne « Ce qu'on y apprend »
nomme le geste que chaque carnet isole sur la représentation des jeux. Le parcours principal se
lit en numéros nus `01 → 06` ; les paliers lettrés (comme `03b`) vivent en
[Approfondissements](#approfondissements--le-palier-lettré) et se lisent après la marche qu'ils
étendent. La colonne « Ex-racine » rappelle l'ancien numéro dans la série GameTheory d'origine,
pour les renvois antérieurs à la réorganisation. Le compagnon formel Lean et les départs vers
d'autres séries suivent le parcours.

### Quand deux descriptions conduisent-elles à la même décision ?

Commencez par [composer deux interactions](Metajeux-01-Open-Games-Lentilles-Python.ipynb). Nommez le résultat transmis de la première vers la seconde et l’évaluation qui remonte en sens inverse. Si le premier joueur doit anticiper la suite, conserver uniquement le résultat transmis peut lui faire perdre la raison de son choix. Les [contre-exemples de composition](Metajeux-02-Casser-la-Composition-Python.ipynb) proposent une méthode de lecture. Revenez au niveau où l’on a oublié une dépendance et cherchez quelle meilleure réponse a changé.

[Réduire un jeu](Metajeux-03-Abstraction-a-Dette-Python.ipynb) pose la même question à plus grande échelle. Jouez la stratégie réduite dans le jeu initial. Cherchez une déviation que l’abstraction a rendue invisible, puis mesurez le gain qu’elle procure. Le [prolongement sur l’apprentissage à deux niveaux](Metajeux-03b-Bilevel-PPO-Python.ipynb) introduit une difficulté supplémentaire. Le joueur qui s’engage doit anticiper une réponse que son partenaire apprend progressivement.

## Parcours principal — composer, casser, abstraire, témoigner

| # | Carnet | Ce qu'on y apprend | Ex-racine |
|---|--------|----------|-----------|
| 01 | [Open games et lentilles](Metajeux-01-Open-Games-Lentilles-Python.ipynb) · [jumeau C#](Metajeux-01-Open-Games-Lentilles-CSharp.ipynb) · [jumeau Rust](Metajeux-01-Open-Games-Lentilles-Rust.ipynb) | **Composer** : une représentation locale (lentille) qui modifie le global dont elle est issue — les open games de Hedges et la propriété de composition des équilibres | 18 |
| 02 | [Casser la composition](Metajeux-02-Casser-la-Composition-Python.ipynb) · [jumeau C#](Metajeux-02-Casser-la-Composition-CSharp.ipynb) · [jumeau Rust](Metajeux-02-Casser-la-Composition-Rust.ipynb) | **Casser** : contre-exemples mesurés à la compositionnalité (sélection multivoque, paiements couplés) et frontière de contraction coïncidant avec la borne de Banach | 18b |
| 03 | [Abstraction à dette](Metajeux-03-Abstraction-a-Dette-Python.ipynb) · [jumeau C#](Metajeux-03-Abstraction-a-Dette-CSharp.ipynb) · [jumeau Rust](Metajeux-03-Abstraction-a-Dette-Rust.ipynb) | **Abstraire** : résoudre un jeu abstrait plus petit, relever la stratégie, chiffrer l'exploitabilité dans le jeu d'origine — la courbe de dette est le livrable | 19 |
| 04 | [Chemin minimal](Metajeux-04-Chemin-Minimal-Robinson-Goforth-Python.ipynb) · [jumeau C#](Metajeux-04-Chemin-Minimal-Robinson-Goforth-CSharp.ipynb) · [jumeau Rust](Metajeux-04-Chemin-Minimal-Robinson-Goforth-Rust.ipynb) | **Témoigner** : un constructeur produit le chemin minimal (Robinson-Goforth 2×2), un vérificateur séparé re-dérive validité et minimalité | 20 |
| 05 | [Témoins d'impossibilité](Metajeux-05-Temoins-Impossibilite-Python.ipynb) · [jumeau C#](Metajeux-05-Temoins-Impossibilite-CSharp.ipynb) · [jumeau Rust](Metajeux-05-Temoins-Impossibilite-Rust.ipynb) | **Réfuter** : prouver qu'aucun chemin plus court n'existe, par la structure produit des chambres | 20b |
| 06 | [Chemin minimal 3×2](Metajeux-06-Chemin-Minimal-3x2-Ordinal-Python.ipynb) · [jumeau C#](Metajeux-06-Chemin-Minimal-3x2-Ordinal-CSharp.ipynb) · [jumeau Rust](Metajeux-06-Chemin-Minimal-3x2-Ordinal-Rust.ipynb) | **Transposer** : sur un second substrat, le verdict 2×2 tombe — 15,0 % des paires raccourcissent en traversant les murs, le diamètre se contracte de 15 à 10 | 20c |

Ordre de lecture interne : `01 → 02 → 03 → 04 → 05 → 06` — la marche 02 casse ce que 01 pose,
la marche 06 casse ce que 04-05 avaient attesté sur le premier substrat. `03b` se lit après la
marche 03 qu'il étend, sans s'insérer dans ce chemin : c'est une bifurcation, pas une étape.

## Approfondissements — le palier lettré

| Palier | Carnet | Ce qu'on y apprend | Ex-racine |
|--------|--------|--------------------|-----------|
| 03b | [Co-design bilevel](Metajeux-03b-Bilevel-PPO-Python.ipynb) | **Co-concevoir** : la morphologie du jeu et la politique du joueur s'optimisent l'une l'autre par Stackelberg PPO — extension de la marche 03, hors du chemin linéaire | 19b |

### Prouver qu’une transformation est possible

Pour passer d’un jeu ordinal à un autre, précisez quelles modifications élémentaires sont permises. Un [chemin explicite](Metajeux-04-Chemin-Minimal-Robinson-Goforth-Python.ipynb) permet de vérifier la possibilité en rejouant chaque étape. Pour le dire minimal, il faut encore exclure les chemins plus courts. Pour déclarer la destination inaccessible, cherchez un [invariant ou un témoin d’impossibilité](Metajeux-05-Temoins-Impossibilite-Python.ipynb). Le [passage aux jeux à trois lignes et deux colonnes](Metajeux-06-Chemin-Minimal-3x2-Ordinal-Python.ipynb) met à l’épreuve les raisonnements qui dépendaient silencieusement de la petite taille de la matrice initiale.

## Compagnon formel (lake)

| Module du lake [`game_theory_lean`](../game_theory_lean/README.md) | Rôle dans l'escalier |
|---|---|
| [`Abstraction`](../game_theory_lean/Abstraction/Basic.lean) | **Marche 03** : le carnet importe le module et fait élaborer ses théorèmes — la courbe de dette mesurée recoupe une preuve (le 03e de la racine le présente aussi) |

## Départs vers d'autres séries

Deux carnets nés dans la strate 18-20 de la racine ont rejoint d'autres séries et ne comptent pas
comme marches : [GOL-08](../../SymbolicAI/Lean/JeuDeLaVie/GOL-08-Loi-II-Translateur-Life.ipynb) (ex-20d)
et GOL-09 (ex-20e), tous deux dans la [sous-série GOL](../../SymbolicAI/Lean/JeuDeLaVie/README.md) de la
série Lean (réorg #20204) — la marche « traduire » de la carte y vit désormais.
