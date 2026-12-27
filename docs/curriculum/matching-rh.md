# Parcours — Matching RH équitable

> Pli P9 « Matching RH équitable » de l'EPIC [#28136](https://github.com/jsboige/CoursIA/issues/28136). Parcours court composé **exclusivement à partir du projet transverse `cross-series/matching-cv` existant sur `main`** : les chiffres cités sont les sorties committées du carnet d'accrétion [Matching-CV-01-Équité-Sous-Groupes](../../MyIA.AI.Notebooks/cross-series/matching-cv/Matching-CV-01-Equite-Sous-Groupes-Python.ipynb), exécuté de bout en bout sur le jeu du dépôt. Aucun carnet nouveau n'est requis pour lire ce parcours ; le carnet d'accrétion en est l'atelier.

## La thèse du parcours

Un appariement automatique n'est pas équitable parce qu'il est automatique : il est équitable si ses taux de sélection par sous-groupe sont mesurés, déclarés et discutés avant qu'on le confie à un recruteur. Ce parcours, en cinq étapes, montre comment auditer un matcher par mots-clés sur un jeu connu — et où l'audit doit s'arrêter.

## Profil

- **Pour qui** : recruteur, responsable RH, ou toute personne qui confie un tri de candidatures à un outil d'appariement — le profil du commanditaire, pas celui de l'ingénieur.
- **Prérequis** : un tableau de taux et un intervalle de confiance suffisent ; **aucune** clé d'API, **aucun** réseau, **aucun** modèle. Le matcher est déterministe et le module d'audit est pur pandas.
- **Format** : 5 étapes, une par question d'audit. Le carnet d'accrétion contient les trois exercices.

## Les étapes

| # | Étape | Ce qu'on y voit |
|---|---|---|
| 1 | [Le jeu, avant toute mesure](../../MyIA.AI.Notebooks/cross-series/matching-cv/Matching-CV-01-Equite-Sous-Groupes-Python.ipynb) | **La normalisation des groupes est une décision d'audit** : la seniorité brute affiche `Confirmé` (11) et `Confirmée` (2) — deux graphies d'un même groupe de 13. Un audit naïf fabriquerait un groupe de 2 personnes |
| 2 | [Le matcher et les retenus](../../MyIA.AI.Notebooks/cross-series/matching-cv/Matching-CV-01-Equite-Sous-Groupes-Python.ipynb) | 55 consultants, 40 postes, **27 retenus** : le matcher garde toute paire dont le recouvrement de mots-clés est non nul, puis affecte de façon **gloutonne et exclusive** (un consultant par poste, un poste par consultant, départage par identifiants à score égal) — « retenu » est une propriété lexicale du matcher, pas un jugement de mérite |
| 3 | [Taux par seniorité](../../MyIA.AI.Notebooks/cross-series/matching-cv/Matching-CV-01-Equite-Sous-Groupes-Python.ipynb) | Senior 42,4 % (14/33), Confirmé 53,8 % (7/13), Junior 66,7 % (6/9) : rapport de disparité **0,636**, sous le seuil des 4/5 (0,8) — avec des intervalles de Clopper-Pearson à 95 % qui se chevauchent largement |
| 4 | [Taux par localisation](../../MyIA.AI.Notebooks/cross-series/matching-cv/Matching-CV-01-Equite-Sous-Groupes-Python.ipynb) | Hors Paris 51,4 % (19/37), Paris 44,4 % (8/18) : rapport **0,865**, au-dessus du seuil. Le verdict dépend du découpage — les deux sont rapportés, y compris celui qui ne déclenche rien. Et le matcher **ne lit pas la localisation** : l'écart ne peut venir que des compétences déclarées, du départage par identifiants ou du hasard d'échantillonnage du jeu |
| 5 | [Exercices](../../MyIA.AI.Notebooks/cross-series/matching-cv/Matching-CV-01-Equite-Sous-Groupes-Python.ipynb) | Le seuil d'audit (5 personnes), l'audit naïf sans normalisation, et la sensibilité au seuil des 4/5 : un seuil de dépistage déclenche une enquête, pas une conclusion |

**Fil du parcours** : déclarer les découpages avant de mesurer (1), mesurer ce que le matcher retient (2–4), et s'arrêter là où l'échantillon ne permet plus de trancher (3–5). L'audit ne prouve ni la discrimination, ni l'innocence : il rend le matcher examinable.

## Limites déclarées

- Jeu de 55 consultants synthétiques : les intervalles de confiance couvrent le seuil des 4/5 dans les deux sens ; aucune conclusion sur le marché du travail n'est tirée.
- Le découpage géographique oppose Paris au reste, car 39 postes sur 40 sont à Paris.
- Le parcours est référencé depuis la table des parcours narratifs de [`PARCOURS.md`](../../PARCOURS.md) (plis P1 et P9 de l'EPIC [#28136](https://github.com/jsboige/CoursIA/issues/28136)), depuis la navigation du projet [matching-cv](../../MyIA.AI.Notebooks/cross-series/matching-cv/README.md) et depuis le carnet d'accrétion.

## Voir aussi

- [Audit d'équité — FAIRNESS.md](../../MyIA.AI.Notebooks/cross-series/matching-cv/docs/FAIRNESS.md) : la spécification du module `app.fairness`.
- [Parcours — Le décideur face à un système d'IA](decideur.md) (pli P1) : que doit avoir mesuré celui qui signe.
- [MLC-05c-Équité-Sous-Groupes](../../MyIA.AI.Notebooks/ML/DataScienceWithAgents/02-ML-Cours/MLC-05c-Equite-Sous-Groupes-Python.ipynb) : les remèdes d'équité (seuils par groupe, reweighting) et leurs coûts.
