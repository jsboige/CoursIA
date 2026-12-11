# Audit d'équité du matching

Ce document mesure ce que le matcher déterministe du projet retient **par sous-groupe**. Il ne remplace ni un contrôle réglementaire ni une revue humaine : il rend la question vérifiable, avec ses effectifs et son incertitude.

## Pourquoi

Le matcher `app/simple_matching.py` apparie consultants et fiches de poste par recouvrement de mots-clés. Il ne lit ni le nom, ni la séniorité, ni la localisation : aucune de ces colonnes n'entre dans son score. Un matcher « aveugle » n'est pourtant pas automatiquement équitable, parce que les attributs corrèlent avec ce qu'il lit (le nombre et la forme des compétences déclarées). La seule façon de le savoir est de mesurer.

## Comment

`app/fairness.py` (pandas seul, aucune dépendance nouvelle, aucun réseau) expose :

- `normalize_seniority` / `normalize_location` — ramènent les libellés à un groupe canonique. Le jeu porte `Confirmé` **et** `Confirmée` : sans normalisation, l'audit fabrique deux groupes de 11 et 2 au lieu d'un groupe de 13 ;
- `selection_rates` — taux de sélection par groupe, effectif, nombre de retenus, intervalle exact de Clopper-Pearson (calculé par la fonction bêta incomplète, sans scipy) ;
- `disparate_impact` — rapport du taux le plus bas au taux le plus haut, sur les groupes auditables (règle des 4/5, seuil 0.8) ;
- `render_markdown` — le tableau et son verdict ;
- `selection_flags` — joint le résultat du matching aux attributs des consultants.

Un groupe de moins de 5 personnes est **listé mais non audité** : un taux sur 2 personnes n'informe rien, et le rapport de disparité l'exclut.

La mesure n'a de sens que si le résultat du matcher est rejouable. À score égal, l'assignation départage par `job_id` puis `consultant_id` : un tri portant sur le seul score laisse l'ordre des ex æquo au trieur, et le nombre de retenus varie alors avec la version de pandas.

## Le rapport, exécuté sur le jeu du dépôt

```
python scripts/fairness_report.py
```

Mesure du 2026-12-03 sur `data/consultants.csv` (55 consultants) et `data/fiches_de_poste.csv` (40 postes) :

| Indicateur | Valeur |
|---|---|
| Consultants retenus | 27 / 55 (49.1 %) |
| Rapport de disparité — séniorité (libellés normalisés) | 0.636 |
| Rapport de disparité — localisation (Paris / hors Paris) | 0.865 |

### Séniorité — libellés bruts contre libellés normalisés

| Groupe | Effectif | Retenus | Taux | IC 95 % |
|---|---:|---:|---:|---|
| Confirmé | 11 | 6 | 0.545 | [0.234 ; 0.833] |
| Confirmée | 2 | 1 | 0.500 | [0.013 ; 0.987] — non audité |
| Junior | 9 | 6 | 0.667 | [0.299 ; 0.925] |
| Senior | 33 | 14 | 0.424 | [0.255 ; 0.608] |

Normalisés (`Confirmé` + `Confirmée` = 13 personnes) : Confirme 7/13 (0.538), Junior 6/9 (0.667), Senior 14/33 (0.424). Le rapport de disparité ne bouge pas (0.636) — la normalisation change la lecture du groupe, pas le classement.

### Localisation — Paris contre le reste

| Groupe | Effectif | Retenus | Taux | IC 95 % |
|---|---:|---:|---:|---|
| Hors Paris | 37 | 19 | 0.514 | [0.344 ; 0.681] |
| Paris | 18 | 8 | 0.444 | [0.215 ; 0.692] |

Rapport de disparité 0.865 : au-dessus du seuil des 4/5, donc pas de signal d'alerte au sens de la règle — mais les intervalles se recouvrent largement.

## Ce que la mesure dit, et ce qu'elle ne dit pas

- **La séniorité est sous le seuil des 4/5 (0.636)** : les profils `Senior` sont retenus à 0.424 contre 0.667 pour les `Junior`. L'explication la plus simple est mécanique — le matcher compte les compétences communes, et rien ne garantit que les fiches de poste du jeu nomment les compétences des profils seniors dans les mêmes termes. C'est une **piste de correction du matcher**, pas une conclusion sur les personnes.
- **La localisation n'est pas sous le seuil (0.865)** avec 18 Parisiens et 37 autres : sur ces effectifs, un écart de 0.07 en taux est compatible avec le hasard.
- **Un taux mesuré n'est pas une discrimination prouvée** : 55 profils, un seul jeu, aucune pondération par poste. Le module donne les bornes ; la conclusion appartient à un humain qui connaît le contexte de recrutement.
- **Le matcher sémantique n'est pas audité ici** : il exige une clé OpenAI. L'audit porte sur la voie déterministe, rejouable partout, ce qui est aussi la voie qu'un contrôleur peut reproduire sans secret.

## Tests

```
python -m pytest tests/unit/test_fairness.py -q
```

27 tests : valeurs de référence de l'intervalle exact, normalisation des libellés, parité et disparité synthétiques, exclusion des petits groupes, trois assertions sur le jeu réel (55 consultants, 27 retenus, rapports 0.636 et 0.865), et une garde du départage des ex æquo (l'ordre des lignes ne décide pas du consultant retenu). Le tri du matcher étant total, ces valeurs sont rejouables telles quelles.
