# Théorie de la décision en Lean — Que prouve un calcul de valeur ?

[↑ Théorie de la décision](../README.md) · [Comparer des décisions avec et sans information](../voi/README.md) · [English](README.en.md)

Une machine rapporte deux unités à chaque tour. Si chaque tour à venir compte moitié moins que le précédent, les trois premiers gains valent ensemble 3,5 et la suite entière vaut 4. Vous savez maintenant évaluer cette machine. Que faudrait-il encore démontrer pour affirmer que vous avez intérêt à la choisir à chaque tour ?

Le passage d’un calcul à une règle de décision est le fil conducteur de ce projet Lean. On le retrouve en classant des loteries, en fixant le prix de paris ou en choisissant entre les bras d’un bandit. Dans chaque cas, commencez par repérer ce que la définition accorde au décideur. Lisez ensuite le théorème en cherchant ce qu’il ajoute.

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture).

- **Pour partir d’un calcul**, retrouvez la somme géométrique dans le module `Gittins`.
- **Pour étudier les choix sous risque**, comparez deux loteries avec `Utility` puis cherchez des prix incompatibles dans `Coherence`.
- **Pour vérifier une preuve**, ouvrez le fichier Lean, lisez ses hypothèses et examinez les dépendances de l’énoncé avec `#print axioms`.

## Parcours principal — Découverte

| Question | Carnet compagnon | Ce qu'on y apprend | Source à ouvrir |
|---|---|---|---|
| Combien vaut une suite de gains ? | [DecInfer 07b, bandits](../DecInfer/DecInfer-07b-Gittins-Lean.ipynb) | Passer d’une somme finie à une valeur actualisée. | [Actualisation](Gittins/Discount.lean) et [exemples](Gittins/Panel.lean) |
| Que conserve un changement d’échelle ? | [DecInfer 01b, utilité espérée](../DecInfer/DecInfer-01b-ExpectedUtility-Lean.ipynb) | Déduire des propriétés de préférence à partir d’une représentation. | [Loteries](Utility/Basic.lean), [axiomes](Utility/Axioms.lean) et [représentation](Utility/Representation.lean) |
| Quand un tarif impose-t-il une perte certaine ? | [DecInfer 01c, cohérence](../DecInfer/DecInfer-01c-Coherence-Lean.ipynb) | Construire un portefeuille de paris dont le gain net est indépendant de l’issue. | [Événements](Coherence/Basic.lean), [paris](Coherence/DutchBook.lean) et [primes](Coherence/Premium.lean) |

### Commencer le décompte au bon endroit

Dans `geometricPartialSum γ n`, les puissances vont de 0 à `n − 1`. Le premier gain est immédiat. Pour une récompense constante de 2 et un facteur γ de 1/2, on obtient après trois tours `2 × (1 + 1/2 + 1/4) = 3,5`. Le quatrième tour ajoute 0,25. Quelle part de la valeur totale reste-t-il alors à recevoir ?

Le résultat `geometricPartialSum_closed` donne la somme des puissances sous la forme `(1 − γⁿ) / (1 − γ)` pour γ différent de 1. Dans [Panel.lean](Gittins/Panel.lean), `panel_partial_sums_tendsto` établit la convergence des sommes multipliées par la récompense pour `0 < γ < 1`. Retrouvez aussi l’exemple `panel_quarter_partial_sum`. Avec γ égal à 1/4, trois termes de la somme des puissances donnent 21/16.

### Du calcul à la politique de choix

Ouvrez [la définition d’un bras](Gittins/Basic.lean), puis [celle de l’indice](Gittins/GittinsTheorem.lean). La moyenne `trueMean` est connue. La fonction `gittinsIndex` renvoie cette moyenne quels que soient l’historique et le facteur d’actualisation. Dans ce modèle, attendre une observation de plus ne change donc pas l’indice.

Le théorème `gittinsPolicy_eq_greedyPolicy` établit que la politique d’indice choisit comme la politique qui prend la meilleure moyenne. L’énoncé `gittins_optimality` demande davantage. Pour `0 < γ < 1` et des moyennes positives ou nulles, il compare la valeur actualisée obtenue à celle de toute autre politique. Sa preuve est écrite ici, dans la [version française](Gittins/GittinsTheorem.lean) comme dans la [version anglaise](Gittins/GittinsTheorem_en.lean) : la politique d’indice atteint à chaque pas la moyenne maximale, chaque terme de la série de toute autre politique est borné par le terme correspondant, et la comparaison des sommes conclut. Pour étudier un bras dont on apprend progressivement le rendement, il faudrait aussi enrichir le modèle d’incertitude.

## Installation — Reproduire une vérification

Utilisez Lake depuis ce répertoire avec la [version de Lean fixée par le projet](lean-toolchain), 4.33.0. Le [fichier de configuration](lakefile.lean) fixe également la révision de Mathlib et inclut les modules anglais. Prévoyez le téléchargement des dépendances lors du premier lancement. Sous Windows, lancez ces commandes dans WSL.

```bash
lake build Gittins Utility Coherence
```

Dans un fichier Lean d’essai à la racine du projet, comparez les dépendances de deux énoncés.

```lean
import Gittins

#print axioms Gittins.panel_partial_sums_tendsto
#print axioms Gittins.gittins_optimality
```

Avec `lake env lean Essai.lean`, les deux résultats se limitent aux axiomes usuels (`propext`, `Classical.choice`, `Quot.sound`) et ne mentionnent pas `sorryAx`. Le carnet 07b explore aussi des formulations avec des nombres flottants. Pour savoir exactement ce qui est établi sur les réels avec Mathlib, revenez aux fichiers de la bibliothèque.

## Approfondissements — Deux sens du mot cohérence

### Classer des loteries

Une première loterie donne une utilité de 0 ou 4 avec la même probabilité. Une seconde donne 2 avec certitude. Leur espérance vaut 2. Appliquez à chaque utilité la transformation `u ↦ 3u + 1`. Les deux espérances valent désormais 7 et l’indifférence est conservée.

Dans [Representation.lean](Utility/Representation.lean), `affine_rep_is_rep` généralise cette stabilité à toute transformation affine de pente strictement positive. Les résultats sur la préférence stricte et l’indifférence précisent comment lire les comparaisons d’espérances. Le théorème `expected_utility_rep_is_rational` part d’une utilité qui représente déjà la préférence et en déduit complétude, transitivité, indépendance et continuité. Construire une telle utilité à partir des seuls axiomes reste une direction ouverte dans ce projet.

### Donner un prix à des événements

Un ticket paie une unité si son événement se réalise. Prenez deux événements disjoints A et B. Leurs tickets valent 0,40 et 0,35. Un ticket couvrant leur union vaut 0,80. Acheter les deux premiers et vendre le dernier procure immédiatement 0,05. À l’échéance, les paiements se compensent dans tous les cas. Pour la contrepartie, la perte est certaine.

Pour des événements qui se recouvrent, [DutchBook.lean](Coherence/DutchBook.lean) ajoute le ticket d’intersection. L’identité des indicatrices permet de choisir le sens des mises selon le signe de l’écart de prix. [Probability.lean](Coherence/Probability.lean) distingue alors plusieurs garanties.

- Sur un seul ticket, les prix doivent rester entre 0 et 1, avec un prix nul pour l’événement impossible et un prix de 1 pour l’événement certain.
- Pour les quatre tickets d’inclusion-exclusion, `priceFromWeights_coherent_on` établit la cohérence des prix issus de poids positifs ou nuls de somme 1.
- L’équivalence générale pour des portefeuilles de taille arbitraire reste à établir ici. [Premium.lean](Coherence/Premium.lean) applique le cas des quatre tickets à un tarif d’assurance.

## Pour aller plus loin — Recherche

Reprenez la machine du début et supposez que sa moyenne soit inconnue. Après une récompense faible, une politique pourrait changer de bras. Quelle information devrait figurer dans l’état pour que la valeur d’une observation future puisse infléchir le choix ? Comparez votre proposition à [l’exemple où un signal modifie la décision de forer](../voi/README.md).

### Ce qui est formalisé

Le problème général du bandit actualisé consiste à choisir des bras incertains en tenant compte des observations et de leur valeur future. Le théorème de Gittins porte sur ce problème : l'indice d'un bras s'y définit par un problème d'arrêt optimal sur sa loi a posteriori, et la politique qui joue le bras d'indice le plus élevé y est optimale pour l'actualisation géométrique. Le projet en formalise ici un **modèle à moyennes connues** : `BanditArm` porte `trueMean`, l'indice est défini comme cette moyenne et la valeur actualisée somme les moyennes choisies. Ce n'est ni une définition de l'indice général par arrêt optimal, ni une espérance probabiliste formalisée. Dans ce modèle, l'indice ne dépend ni de `γ` ni de l'historique, et la politique d'indice coïncide avec la politique gloutonne (`gittinsPolicy_eq_greedyPolicy`). Les identités géométriques sont prouvées ; l'optimalité de la politique dans ce modèle est prouvée.

La représentation de von Neumann–Morgenstern relie les préférences entre loteries à l'espérance d'une fonction d'utilité. Ici, l'existence d'une représentation entraîne les axiomes de rationalité ; la construction inverse reste ouverte. La complétude et la transitivité découlent de l'ordre des réels, l'indépendance de l'affinité de l'espérance et la continuité d'une interpolation. Une transformation affine positive préserve une représentation existante : ce résultat ne démontre pas à lui seul l'unicité de toutes les représentations. Les primitives comprennent les loteries finies, leur espérance et leur mélange convexe.

La cohérence de de Finetti relie les prix de paris à l'absence de perte certaine. Le projet construit un Dutch Book lorsque l'inclusion–exclusion est violée et en déduit une condition d'additivité. Il traite aussi les prix d'un ticket unique et certains portefeuilles issus de poids normalisés. L'équivalence générale pour des portefeuilles arbitraires reste ouverte.

#### Mécanisme du Dutch Book — pourquoi la cohérence force l'additivité

```mermaid
flowchart TD
    P[Prix des tickets sur A, B, leur intersection et leur union]
    P --> D{Inclusion-exclusion violée ?}
    D -->|Oui| B[Mises opposées sur les quatre tickets]
    B --> C[Les paiements dépendant de l'état se compensent]
    C --> L[Le signe des mises donne une perte certaine]
    L --> A[Par contraposée : cohérence implique inclusion-exclusion]
```

#### Pourquoi des probabilités ?

L'argument relie les prix de paris cohérents à des contraintes que satisfont les probabilités. Il fournit ainsi une motivation épistémique pour les distributions utilisées dans les parcours Infer.NET et PyMC, distincte des préférences sous risque étudiées par `Utility`. Les résultats effectivement prouvés sont ceux indiqués ci-dessus, pas une équivalence générale déjà établie.

### Modules

| Fichier | Contenu |
|---|---|
| [Gittins/Basic.lean](Gittins/Basic.lean) | Bras, instances, politiques et historiques. |
| [Gittins/Discount.lean](Gittins/Discount.lean) | Sommes géométriques et actualisation. |
| [Gittins/Panel.lean](Gittins/Panel.lean) | Exemples et convergence des sommes partielles actualisées. |
| [Gittins/GittinsTheorem.lean](Gittins/GittinsTheorem.lean) | Indice à moyenne connue, politique et optimalité prouvée dans ce modèle. |
| [Gittins.lean](Gittins.lean) | Imports du module. |
| [Utility/Basic.lean](Utility/Basic.lean) | Loteries, espérance et mélange convexe. |
| [Utility/Axioms.lean](Utility/Axioms.lean) | Axiomes de préférence. |
| [Utility/Representation.lean](Utility/Representation.lean) | Représentation, rationalité et stabilité affine. |
| [Utility.lean](Utility.lean) | Imports du module. |
| [Coherence/Basic.lean](Coherence/Basic.lean) | Événements, prix et indicatrices. |
| [Coherence/DutchBook.lean](Coherence/DutchBook.lean) | Livrets de paris et inclusion-exclusion. |
| [Coherence/Probability.lean](Coherence/Probability.lean) | Prix cohérents et probabilités dans les cas formalisés. |
| [Coherence/Premium.lean](Coherence/Premium.lean) | Application des prix cohérents aux primes d'assurance. |
| [Coherence.lean](Coherence.lean) | Imports du module. |

### État des résultats Gittins

| Élément | État dans le modèle | Limite |
|---|---|---|
| `gittinsIndex` et `gittins_index_known_arm` | Définition par `trueMean` et égalité définitionnelle | Aucun apprentissage ni arrêt optimal général. |
| `discountedValue` | Somme actualisée des moyennes des bras choisis | Pas d'espérance sur une loi de récompense. |
| `gittins_optimality` | Prouvé pour le modèle à moyennes connues (axiomes usuels, aucun `sorry`) | Le régime à bras incertains reste hors du lac. |

L'ancien obstacle d'ordre sur `Float` a été évité par le passage à `ℝ` (#5272) : la réflexivité s'applique aux réels, tandis que `NaN ≤ NaN` ne vaut pas pour les flottants. Dans le modèle actuel, `gittins_index_monotone_discount` ne fait que redire que l'indice ne dépend pas de `γ` : sa preuve se réduit à `le_refl`. Cette monotonie ne démontre donc aucune propriété non triviale de l'indice sous croyance incertaine ; dans le cas général, c'est le terme d'exploration qui porte la dépendance en `γ`, et ce terme est absent quand les moyennes sont connues. `gittins_beats_greedy` n'est plus déclaré dans le lake : le carnet [DecInfer-07b-Gittins-Lean](../DecInfer/DecInfer-07b-Gittins-Lean.ipynb) le porte encore dans son propre modèle sur `Float`, comme un témoin `True := trivial` sans portée comparative. La définition de `discountedValue` a remplacé un ancien site admis (#24705) ; elle donne un sens à l'énoncé avant que sa preuve ne soit écrite. Celle-ci est désormais établie sans `sorry` : la politique d'indice atteint le maximum des moyennes `bestMean` à chaque pas (`policyMeanAt_gittins`), puis `tsum_mono` compare les sommes actualisées terme à terme.

#### Pourquoi la question générale reste ouverte

Pour le problème général, une formalisation devrait représenter l'incertitude, l'évolution des connaissances et l'arrêt optimal, puis justifier le choix d'une politique. La note historique mentionne notamment programmation dynamique, décomposabilité des indices et récurrence sur l'horizon. L'énoncé simplifié du modèle à moyennes connues n'a eu besoin d'aucune de ces constructions : il est prouvé par comparaison terme à terme des sommes actualisées. Voir [l'issue #34879](https://github.com/jsboige/CoursIA/issues/34879).

Dans `Discount.lean`, `geometric_series_converges`, `present_value_constant` et `discount_monotone` établissent les identités d'actualisation ; les sommes partielles et leur forme close sont également présentes (#4252). Dans `Representation.lean`, `rep_complete`, `rep_transitive`, `rep_independent` et `rep_continuous` contribuent à la direction de représentation vers rationalité ; `rep_strict_iff` et `rep_indifference_iff` caractérisent préférence stricte et indifférence (#4250).

Dans `DutchBook.lean`, `non_additive_implies_dutch_book` utilise des mises explicites sur les tickets de A, B, leur intersection et leur union ; `coherent_on_implies_additive` en est la contraposée. `single_coherent_iff_prob_bounds` traite les bornes pour un ticket (#4193), et `priceFromWeights_single_coherent` construit des prix mono-cohérents à partir de poids appropriés (#4244). Pour un parcours connexe, [Infer](../../Infer/README.md) et [PyMC](../../PyMC/README.md) appliquent le calcul d'espérances à des distributions postérieures.

## Ressources — Tous niveaux

- [Imports du module sur les bandits](Gittins.lean) · [Utilité espérée](Utility.lean) · [Cohérence des prix](Coherence.lean)
- [Modules anglais sur les bandits](Gittins_en.lean) · [Loteries](Utility_en.lean) · [Paris](Coherence_en.lean)
- [Références sur les indices et l’arrêt optimal](Gittins/GittinsTheorem.lean) · [Fondements de la représentation des préférences](Utility/Representation.lean) · [Prix de paris et probabilités](Coherence/Probability.lean)
