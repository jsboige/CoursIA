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

Le théorème `gittinsPolicy_eq_greedyPolicy` établit que la politique d’indice choisit comme la politique qui prend la meilleure moyenne. L’énoncé `gittins_optimality` demande davantage. Pour `0 < γ < 1` et des moyennes positives ou nulles, il compare la valeur actualisée obtenue à celle de toute autre politique. Sa preuve contient encore `sorry`, y compris dans la [version anglaise](Gittins/GittinsTheorem_en.lean). Pour étudier un bras dont on apprend progressivement le rendement, il faudrait aussi enrichir le modèle d’incertitude.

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

Avec `lake env lean Essai.lean`, cherchez `sorryAx` dans le second résultat. Une compilation peut aboutir en présence d’une preuve admise. Le carnet 07b explore aussi des formulations avec des nombres flottants. Pour savoir exactement ce qui est établi sur les réels avec Mathlib, revenez aux fichiers de la bibliothèque.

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

## Ressources — Tous niveaux

- [Imports du module sur les bandits](Gittins.lean) · [Utilité espérée](Utility.lean) · [Cohérence des prix](Coherence.lean)
- [Modules anglais sur les bandits](Gittins_en.lean) · [Loteries](Utility_en.lean) · [Paris](Coherence_en.lean)
- [Références sur les indices et l’arrêt optimal](Gittins/GittinsTheorem.lean) · [Fondements de la représentation des préférences](Utility/Representation.lean) · [Prix de paris et probabilités](Coherence/Probability.lean)
