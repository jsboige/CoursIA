# Mémoire du prouveur Lean — reprendre une preuve de Gale–Shapley

[↑ Série Lean](../../../README.md) · [Conduire une session](../RUNBOOK.md) · [Bilan des essais](session_summary.md)

Deux fichiers du dépôt donnent le même lemme, `gsChooseMax_maximal`. Dans l’un, la démonstration s’arrête sur `sorry`. Dans l’autre, elle va jusqu’au bout. Les deux méritent d’être conservés. Le premier montre jusqu’où les agents ont su **reconstruire une preuve qu’on leur avait délibérément retirée**. Le second permet de repérer le choix mathématique qui leur a manqué.

Ce dossier garde d’une session à l’autre des références, des essais sélectionnés et les leçons qu’on en a tirées. Une question traverse toute la lecture. Parmi ces documents, lesquels arrivent effectivement sous les yeux de l’agent qui doit décider de la suite ?

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture).

- **Pour entrer par l’expérience**, lisez [les essais de mai](#les-essais-de-mai) et comparez la dernière ligne des deux démonstrations.
- **Pour suivre la preuve**, retrouvez [le sens de l’ordre](#le-sens-de-lordre) utilisé pour classer les partenaires.
- **Pour préparer une session**, examinez [ce que lit le prouveur](#ce-que-lit-le-prouveur) avant de choisir les références à actualiser.

## Parcours principal — De la découverte à l’expérimentation

| Étape | Document | Ce qu'on y apprend | Question à garder |
|---|---|---|---|
| 01 | [Bilan du 15 mai 2026](session_summary.md) | Reconstituer la cible et les conditions de chaque essai. | Pourquoi arrêter une recherche avant la première tactique ? |
| 02 | [Essai partiel C34-03](reference_docs/stable_marriage/c34-03-gsChooseMax_maximal-partial.lean) | Distinguer le cas résolu par égalité du cas qui exige de comparer les rangs. | Que donne exactement la maximalité ? |
| 03 | [Leçons conservées](lessons_learned.json) | Relier la forme d’un but aux tactiques tentées et à la difficulté résiduelle. | Quelle hypothèse rend la prochaine étape possible ? |
| 04 | [Source actuelle de GSState](../../../../../GameTheory/game_theory_lean/StableMarriage/GSState.lean) | Lire la preuve complète et la définition de l’ordre qu’elle utilise. | Sur quels objets porte la comparaison ? |
| 05 | [Guide des sources de mmaaz-git](reference_docs/stable_marriage/upstream/README.md) | Comparer les énoncés d’origine et leur adaptation à des préférences complètes. | Quelles hypothèses ont changé ? |

### Les essais de mai

Lors des essais C34-01 et C34-02, le prouveur devait établir l’existence d’un mariage stable puis l’optimalité pour le côté qui propose. Le bilan consigne un arrêt sans tentative de tactique dans les deux cas. À ce stade du portage, l’équipe avait identifié un préalable commun aux deux résultats, la formalisation de l’algorithme d’acceptation différée.

Pour mesurer cette fois la recherche de tactiques, C34-03 part d’un lemme déjà démontré. On masque le corps de la preuve, on laisse travailler le prouveur et on restaure l’original après l’essai. Le compteur de `sorry` reste à un. À lui seul, il perd toute l’information qui rend cet essai intéressant. Les agents ont retrouvé le choix d’un élément maximal, extrait sa propriété et traité le cas d’égalité. On peut donc reprendre l’enquête au dernier embranchement.

## Approfondissements — Licence et master

### Le sens de l’ordre

Dans le portage, chaque personne attribue aux partenaires des rangs distincts. Un rang plus petit indique une préférence plus forte. Pour choisir un **maximum**, on introduit donc une relation dont la définition inverse l’ordre des rangs. Pour un proposant `m`, écrire `gsMenPrefLE prof m w c` signifie que `w` et `c` coïncident ou que `m` préfère strictement `c` à `w`.

La tentative conservée établit que deux partenaires distinctes ont des rangs différents. Il lui manque le sens de l’inégalité. Dans [GSState.lean](../../../../../GameTheory/game_theory_lean/StableMarriage/GSState.lean), cherchez `Nat.lt_trichotomy`. La preuve complète compare **les rangs numériques** de `w` et de la candidate choisie `c`.

- Si `w` a le meilleur rang des deux, cette comparaison donne `c ≤ w` dans l’ordre local. La maximalité de `c` fournit alors `w ≤ c`, précisément le but.
- Si les rangs coïncident, l’injectivité du classement identifie les deux candidates.
- Si `c` a le meilleur rang, la définition de l’ordre donne directement la conclusion.

Poursuivez dans [GaleShapley.lean](../../../../../GameTheory/game_theory_lean/StableMarriage/GaleShapley.lean). La preuve actuelle de `gale_shapley_stable` fait intervenir la terminaison, la cohérence des couples et l’absence de paire bloquante. Puis `gale_shapley_man_optimal` utilise ce résultat d’existence. Les diagnostics de mai prennent tout leur sens quand on lit ce qui relie désormais les deux énoncés.

## Installation et prérequis

### Ce que lit le prouveur

Pour reproduire la sélection des références, ouvrez un terminal dans `session_state/` et utilisez Python 3. Le chargement ci-dessous lit les fichiers locaux sans lancer de modèle ni compiler Lean.

```bash
cd ..
python -c "from instructions import load_reference_docs as lire; print(lire('stable_marriage'))"
```

Dans [instructions.py](../instructions.py), `load_reference_docs` traite d’abord les fichiers Markdown du dossier du projet par ordre alphabétique, puis relève les lignes de déclaration des fichiers Lean au même niveau. Le texte peut être coupé au milieu d’un fichier. Avec le budget par défaut de 6 000 caractères, suivi d’une mention de troncature si nécessaire, on atteint les déclarations de l’essai partiel avant celles des autres copies. Pour observer l’effet du budget, relancez l’appel avec `max_chars=30000` et comparez les titres `REFERENCE`.

Les sources imbriquées dans `upstream/` restent à consulter séparément. Le bilan et les leçons se trouvent, eux, au-dessus du répertoire que cette fonction parcourt. Leur conservation permet de les relire sans présumer de leur injection automatique.

L’option `include_references` de `augment_instructions` est désactivée par défaut. Les constructeurs du coordinateur et du directeur l’activent dans [agents.py](../agents.py). Les lemmes extraits d’un éventuel fichier cible et le contexte produit par [la base de connaissances](../knowledge.py) arrivent par des voies distinctes.

## Pour aller plus loin — Recherche

### Transposer une stratégie

La [copie amont](reference_docs/stable_marriage/upstream/README.md) provient de [mmaaz-git/stable-marriage-lean à la révision 111e42c5](https://github.com/mmaaz-git/stable-marriage-lean/tree/111e42c5ea8192247c70470a2e65cdf2c1ef2cba), sous Lean 4.25.0. Son guide signale l’absence de fichier de licence. Conservez l’attribution et réservez cette copie à la consultation.

Comparez [Properties.lean](reference_docs/stable_marriage/upstream/StableMarriageLean/Properties.lean) aux [définitions du portage](../../../../../GameTheory/game_theory_lean/StableMarriage/Definitions.lean). La formalisation d’origine admet des listes incomplètes avec des partenaires jugés acceptables. Le portage travaille avec des classements bijectifs. La preuve amont de stabilité suggère des invariants à rechercher. Les résultats d’optimalité pour les proposants et de pessimalité pour l’autre côté demandent un argument supplémentaire. Les [notes de stratégie](reference_docs/stable_marriage/mmaaz-git-gs-strategies.md) et les [indications tactiques](reference_docs/stable_marriage/project_hints.md) servent à passer de l’un à l’autre.

### Entretenir la mémoire

Pour une nouvelle session, consignez dans le bilan la cible, la révision, le protocole et le dernier but atteint. Dans les leçons, associez à ce but une tactique et les hypothèses qui la justifient. Gardez les tentatives brutes et les traces d’exécution dans leurs emplacements de travail. Réservez ici une place aux essais partiels dont la comparaison avec une solution précise éclaire une difficulté réutilisable.

Les copies de référence restent hors de la compilation du projet actif. Pour les rafraîchir, partez des sources de [Théorie des jeux](../../../../../GameTheory/README.md), vérifiez la révision puis actualisez les en-têtes de provenance. Certains en-têtes historiques désignent encore l’ancien emplacement sous Lean.

## Ressources — Tous niveaux

- [Copie des définitions et de l’état](reference_docs/stable_marriage/gs-definitions.lean), à rapprocher de [Definitions.lean](../../../../../GameTheory/game_theory_lean/StableMarriage/Definitions.lean) et [GSState.lean](../../../../../GameTheory/game_theory_lean/StableMarriage/GSState.lean) dans cet ordre.
- [Copie des invariants](reference_docs/stable_marriage/existing_proofs.lean) et [Lemmas.lean actuel](../../../../../GameTheory/game_theory_lean/StableMarriage/Lemmas.lean).
- [Origine de la mémoire partagée](https://github.com/jsboige/CoursIA/issues/1081) et [intégration des références](https://github.com/jsboige/CoursIA/issues/1129).
