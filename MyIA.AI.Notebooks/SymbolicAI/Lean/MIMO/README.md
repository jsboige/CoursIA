# MIMO — détection MIMO par flips, du budget de descente au converse

Sous-série de la série [Lean](../README.md) (décision de gradation #17545, 24/09) : la détection MIMO par flips de coordonnées (Papailiopoulos 2026) descend ici avec son lac [`mimo_lean`](../mimo_lean/README.md). L'arc interne va du geste algorithmique nu — la descente et son budget — vers le problème réel et son seuil `2·log N`, puis vers le compagnon formel qui interroge le lac énoncé par énoncé, et se referme sur la digestion : ce que les énoncés valent une fois exécutés à la main.

Les numéros de la table ci-dessous renvoient à l'ancien identifiant de série (`Lean-21c` → `MIMO-01`, `Lean-21` → `MIMO-02`, `Lean-21b` → `MIMO-03` — table de correspondance dans `docs/reference/rename-ledger.tsv`).

**Escalier depuis la série principale** : le carnet d'entrée est [Lean-20 — Capstone](../Lean-20-Capstone-Digestions-Tao-Python.ipynb) ; la sous-série se referme sur MIMO-04, puis le parcours principal reprend à [Lean-22 — Galois](../../../SciencesCalcul/Mathematiques/Galois/GALOIS-03-Probleme-Inverse-M23-Python.ipynb).

## Parcours principal

| Carnet | Ce qu'on y apprend | Durée |
|---|---|---|
| [MIMO-01-Descente-Budget-Lean-Python](MIMO-01-Descente-Budget-Lean-Python.ipynb) · [jumeau C#](MIMO-01-Descente-Budget-Lean-CSharp.ipynb) | Que la décroissance du coût **borne** le nombre de flips — l'analyse qui fonde le seuil `2·log N`. Le théorème `descent_target_before_ceiling` de `Descent.lean`, la case « décroissance réfutée » (trois variantes qui violent `hstrict`, avec leurs symptômes mesurés), la lecture des sources du lac et la propagation du substrat. Expose `Descent` seul. | 35 min |
| [MIMO-02-Detection-Flips-Lean-Python](MIMO-02-Detection-Flips-Lean-Python.ipynb) | Le problème réel et son seuil : détecter MIMO par flips de coordonnées, simuler la descente et compter les flips, mesurer la probabilité d'échappement du bruit (Monte-Carlo confronté à `e^{−np}`), puis `#check` réels des quatre phases du lac et du converse complet `ml_error_prob_ge_threshold`. Expose `Objective`, `Lmmse`, la glue `Converse`, `Bridge` (partiel) et `NormTails`. | 45 min |
| [MIMO-03-Converse-Native-Lean](MIMO-03-Converse-Native-Lean.ipynb) | Le lac **importé et exécuté** dans un kernel Lean 4 réel : la frontière SLT exhibée par `#check` (ce qui est prouvé ici vs emprunté à `YuanheZ/lean-stat-learning-theory`), puis chaque module visité énoncé par énoncé et sondé par `#print axioms`. C'est le seul carnet qui montre le lac en entier. | 40 min |
| [MIMO-04-Capstone-Digestion-Python](MIMO-04-Capstone-Digestion-Python.ipynb) · [jumeau C#](MIMO-04-Capstone-Digestion-CSharp.ipynb) | Ce que valent les énoncés une fois exécutés à la main sur une instance réelle : les cinq faits de `Descent.lean` vérifiés un par un (le coût **entier** est ce qui rend `run_length_le_cost` vraie), le témoin d'échec `DescentFailure` exhibé sur un canal identité sans bruit (la règle stricte n'accepte aucun flip, la règle relâchée cycle de période 2), la borne de queue de `NormTails` vérifiée par Monte-Carlo, le seuil `√(2·log(2N/ε))` dérivé du union bound, et la **surface du lac recomptée depuis les sources** — où l'organe canonique rend `56` pour `57` déclarations, son motif de nom s'arrêtant au premier caractère grec. | 35 min |

## Comment lire ce README

Le parcours canonique est **MIMO-01 → MIMO-02 → MIMO-04** : 01 est autonome (`Descent.lean` n'a aucune dépendance Mathlib, le build est court, et la descente s'y lit sans prérequis formel), 02 apporte le problème et son seuil, 04 digère les énoncés — [en Python](MIMO-04-Capstone-Digestion-Python.ipynb) comme dans son [jumeau C#](MIMO-04-Capstone-Digestion-CSharp.ipynb), qui fait le même geste sur le noyau .NET. Pour qui veut le lac complet, 03 s'intercale après 02 : c'est la lecture de référence, celle où chaque module est interrogé, plutôt qu'un jalon.

MIMO-02 et MIMO-03 supposent les tactiques et Mathlib du tutoriel de la série principale (numéros 1 à 6) et une disposition à lire des énoncés Lean. MIMO-04 ne demande, dans sa version Python, que Python et NumPy, et son jumeau C# le noyau `.net-csharp` (.NET 9) à la place : ce sont les deux carnets de sortie, lisibles après n'importe lequel des trois.

**Statut du lac** : `mimo_lean` est **sorry-free** (baseline 0), sûr par les deux gates CI — build et intégrité de preuve (matrice `lean-ci-matrix.yml`, entrée `mimo` de `scripts/lean/ci_lakes.json`
depuis #13751 — cibles dérivées au runtime, siblings i18n inclus). Il compose avec un lake externe vérifié (`YuanheZ/lean-stat-learning-theory`, épinglé via le fork `jsboige/lean-stat-learning-theory`) : la concentration de Lipschitz et Hanson–Wright sont empruntées, tout le reste — l'instanciation MIMO, le converse chi-carré, le pont vers l'erreur ML — est prouvé ici. Détail des phases et des énoncés : [`mimo_lean/README.md`](../mimo_lean/README.md).
