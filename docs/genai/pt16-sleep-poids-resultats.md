# PT-16 volet A — Sleep à l'échelle jouet : passe de calibrage et verdict

**Référence — vivante** · Dernière révision : 2026-12-08 · Issue #27376 · Protocole : [pt16-sleep-poids-protocole.md](pt16-sleep-poids-protocole.md) (v1.2)

Ce document publie la **passe de calibrage** du volet A, son résultat et son diagnostic. Le résultat est **nul** et il est publié tel quel : la porte de pré-entraînement de la section 6.3 du protocole a échoué sur la graine pilote, donc, par la règle écrite avant toute exécution, **le pilote est non interprétable et aucune graine d'étude n'a été jouée**.

## 1. Ce qui a été exécuté

| Élément | Valeur |
|---|---|
| Graine de calibrage | 1000 (la seule admise ; les graines d'étude 0, 1, 7, 42, 99 n'ont jamais été tirées) |
| Machine | `myia-po-2026`, CPU seulement — RTX 3080 Ti occupée par une charge d'un autre workspace, `torch.cuda.is_available()` faux |
| Exécuteur | `python scripts/research/sleep_weights_pilot.py calibrate --out scripts/results/pt16-sleep-poids-2026-12-08 --threads 4` |
| Empreinte du protocole | `fb56bd15eed27e9798941fb6c226755b15cfe2eda545619e1c5ff4981d7f467d` (v1.2, vérifiée ; scellements `37a6d65b33`, `39590dcad2`, `3f63555754`) |
| Bibliothèque | `torch 2.13.0+cpu`, 4 fils |
| Artefact | [`scripts/results/pt16-sleep-poids-2026-12-08/calibration.json`](../../scripts/results/pt16-sleep-poids-2026-12-08/calibration.json), 953 octets — sans bloc `config` (voir plus bas) |
| Code de retour | `1` — « calibrage non interpretable : porte « pre_entrainement » echouee » |

Le protocole a été scellé en trois versions, **toutes écrites avant toute exécution** : v1 (branchement de rang faible, onze bras, portes), v1.1 (portes G1 et G2 réécrites), v1.2 (point `St` des bras sans consolidation ; branchement placé à l'entrée de chaque bloc, avant son attention). La v1.2 est une correction de conception motivée par analyse et **non par mesure**, son motif est écrit dans le document, et son témoin est la porte de veille du calibrage.

## 2. Le résultat du calibrage

Grille de pré-entraînement de la section 6.3 — `P ∈ {400, 800, 1600}` pas, Adam `lr = 3e-3`, lot de 64 —, porte : validation **et** test de la tâche 0 `≥ 0,90`.

| Pas | Validation | Test |
|---|---|---|
| 400 | 0,236 | 0,243 |
| 800 | 0,253 | 0,264 |
| 1600 | 0,236 | 0,299 |

La chance vaut **0,25** (quatre options). Les trois paliers sont au niveau du hasard : le pré-entraînement n'apprend pas la tâche 0. La grille de veille et la grille de sommeil n'ont donc pas été parcourues, et l'exécuteur a refusé de poursuivre, comme la section 6.3 le prescrit.

**Aucune configuration n'est publiée, et c'est dit dans l'artefact.** Comme aucun palier n'a passé sa porte, aucune configuration n'a été retenue : `calibration.json` ne porte donc pas de bloc `config`, et une clé `config_absente` en donne le motif. Écrire la configuration par défaut aurait placé `steps_pre: 0` juste sous des mesures prises à 400, 800 et 1 600 pas, ce qu'un lecteur — ou un outil lisant `config` sans refuser — lirait comme « entraîné 0 pas ». Les pas réellement joués sont dans `paliers`, et nulle part ailleurs.

**Conséquence écrite d'avance** : « Si 1600 échoue, le pilote est non interprétable et le dit. » Aucune hypothèse H1 à H8 n'est testée, aucune porte G0, G1 ou G2 n'est évaluée : elles se mesurent sur les graines d'étude, qui n'ont pas été jouées.

## 3. Le diagnostic, mesuré

Une porte qui échoue ne dit pas *pourquoi*. Quatre sondes de diagnostic ont donc été jouées **hors protocole** (elles ne sont pas des artefacts, ne portent aucune mesure publiée, et ne changent rien au document scellé). Leur objet est de distinguer trois causes possibles : la tâche, la perte, ou le budget.

**Traçabilité des sondes.** Aucune des quatre sondes n'a de commande ni de script conservé : elles ont été jouées hors protocole pendant la session de diagnostic. Leurs valeurs ne sont donc pas rejouables telles quelles et ne se citent pas comme des mesures publiées ; seule la conclusion qualitative ci-dessous est reprise, et les deux documents le disent.

**Sonde 1 — le modèle sait-il mémoriser ?** Un seul lot de 64 exemples (huit entités, un gabarit), 300 pas, `lr = 3e-3` : la perte passe de 10,79 à 0,003 et la précision du lot atteint 1,000 en 250 pas. Le modèle apprend parfaitement un petit ensemble ; l'obstacle n'est donc pas l'optimisation en soi.

**Sonde 2 — la difficulté est-elle la table d'entités ?** Tâche 0 entière (2 304 exemples, 48 entités, six gabarits), lot de 64, 6 000 pas : la précision d'apprentissage sur 512 exemples passe de 0,361 à 0,619, la validation de 0,229 à 0,292, le test de 0,257 à 0,281. Six mille pas — presque quatre fois le plus grand palier scellé — ne suffisent pas à sortir du voisinage du hasard.

**Sonde 3 — le gabarit unique et le lot.** Un seul gabarit (384 exemples, 48 entités) : au lot de 64, 2 000 pas donnent une précision d'apprentissage de 0,781 et une validation de 0,312 ; au lot de **128**, 500 pas suffisent à mémoriser l'ensemble (apprentissage 0,938 puis 1,000) mais la validation plafonne à **0,500** en 1 500 pas. Un `lr = 1e-2` au même lot est **pire** (apprentissage 0,503, validation instable) : le budget ne se récupère pas par le pas d'apprentissage.

**Sonde 4 — la perte de fin de séquence prend-elle le budget ?** La section 6.1 entraîne sur la lettre **et** le jeton de fin. Même réglage (tâche 0, lot 128), 1 500 pas, avec la seule perte de lettre : validation 0,247 / 0,236 / 0,285, contre 0,278 / 0,378 / 0,375 avec les deux termes. Retirer le terme de fin **n'aide pas** ; le budget n'est pas mangé par lui.

**Ce que ces quatre mesures disent ensemble.** Le sujet apprend par mémorisation locale (sonde 1), il mémorise les 384 exemples d'un gabarit (sonde 3) sans en généraliser la table (validation 0,50), et il reste au hasard sur la tâche entière même avec quatre fois le budget scellé (sonde 2). Le terme de fin de séquence n'est pas en cause (sonde 4). L'obstacle est donc **la capacité et le budget du sujet à apprendre une correspondance arbitraire de 48 entités**, c'est-à-dire le dimensionnement du sujet jouet lui-même, et non l'instrument, qui applique le protocole à la lettre.

**Une conséquence pour la suite, non mesurée et déclarée comme telle.** La porte G1 exige `≥ 0,90` de validation après **chaque** veille, sur des tâches de 24 entités apprises en `W ≤ 400` pas. Si la table de 48 entités ne s'apprend pas en 1 600 pas, il est peu probable qu'une table de 24 s'apprenne en 400 pas à partir d'une base au hasard. Ce n'est pas une mesure : c'est la raison pour laquelle étendre la seule grille de pré-entraînement ne suffirait pas.

## 4. Ce qui n'a pas été fait, et pourquoi

- **Aucune graine d'étude n'a été jouée.** L'exécuteur refuse `study` sans configuration retenue, et la section 6.3 interdit d'ajouter une graine ou de recalibrer après lecture des résultats.
- **Aucun seuil, aucune porte, aucune hypothèse n'a été modifié après la mesure.** Les huit hypothèses, les trois portes et la règle tri-état restent ceux du document scellé.
- **Le protocole n'a pas été amendé dans ce cycle.** Une correction de dimensionnement décidée après avoir lu la graine pilote doit être calibrée avant d'être scellée : l'écrire et la sceller sans pouvoir la calibrer reproduirait l'échec sous un autre numéro de version.

## 5. Proposition pour une v1.3, à calibrer avant tout scellement

Les sondes donnent trois leviers, par ordre de coût croissant. Aucun n'est appliqué ; chacun devrait passer par une v1.3 datée, une empreinte neuve, puis un **nouveau** calibrage sur la graine 1000 avant toute graine d'étude.

| Levier | Mesure qui le motive | Coût estimé |
|---|---|---|
| Lot de pré-entraînement porté de 64 à 128, grille de pas étendue (ordre de 8 000 à 16 000) | sonde 3 : à 384 exemples, le lot 128 mémorise en 500 pas quand le lot 64 n'y arrive pas en 2 000 ; sonde 2 : 6 000 pas au lot 64 restent au hasard | ≈ 0,19 s par pas mesuré, soit 25 à 50 min par base, à multiplier par le nombre de graines |
| Capacité du sujet augmentée (profondeur ou largeur ; à mesurer, pas à supposer) | sonde 3 : mémorisation parfaite d'un gabarit, généralisation plafonnée à 0,50 | non mesuré |
| Sujet rendu apprenable en quelques centaines de pas (moins d'entités à associer par tâche, ou correspondance structurée plutôt qu'arbitraire) | sondes 2 et 3 : c'est la table arbitraire qui coûte, pas la tâche elle-même | non mesuré ; change la portée du jouet et doit être écrit dans le protocole |

Le levier le moins coûteux est le premier ; il ne touche ni les hypothèses, ni les portes, ni les seuils, ni les onze bras. Si le lot 128 et un budget décuplé ne suffisent pas à faire passer la porte de pré-entraînement, le troisième levier devient le seul honnête, et il faudra alors écrire que le jouet mesure la consolidation d'une correspondance **structurée**, pas d'une table arbitraire.

## 6. Détails d'instrument publiés

Trois choix d'instrument, faits avant la mesure et publiés ici :

- **Précision** = argument maximum parmi les quatre lettres, à la position du dernier jeton d'énoncé (la réponse est un jeton unique).
- **Tirage initial commun** : tous les bras d'une graine partagent le tirage initial de leurs adaptateurs (`graine/commun`), pour que la première veille soit identique d'un bras à l'autre ; seul l'entraînement de veille diffère ensuite.
- **Témoin `controle_permute`** : ses exemples sont **retirés sous la clé permutée**, et non relabellisés. Une ligne d'options tirée contre la vraie correspondance n'offre pas toujours la valeur apprise, donc relabelliser ne suffit pas à « apprendre sous la permutation » comme la section 5 le demande. La porte G2 (ii) se notant avec la vraie correspondance, l'instrument relève en plus `test_id_vraie` et `val_vraie` pour ce seul bras.
- **Lecture tri-état** du rapport (`sleep_weights_report.py`), écrite avant toute graine d'étude : CONFIRMÉ si la moyenne atteint le seuil dans le sens prédit **et** si les cinq graines suivent ; INFIRMÉ si les portes passent et que le critère n'est pas rempli ; NON-INTERPRÉTABLE sur porte échouée. Les critères de **tolérance** (H2 a, H8) se lisent par graine — « les cinq graines satisfont le critère » —, une direction de signe n'y ayant pas de sens.

## 7. Non-claims

- Ce document ne dit **rien** des mécanismes de Sleep, de dreaming ou de Knowledge Seeding du papier. Il publie qu'un jouet de 99 584 paramètres (83 200 de base, 4 096 d'adaptateur rapide, 12 288 d'experts) n'apprend pas sa propre tâche d'acquisition dans le budget scellé.
- Aucun modèle pré-entraîné n'a été utilisé : la base est entraînée par le pilote, sur des tâches synthétiques.
- Les sondes du § 3 ne sont pas des artefacts : elles n'ont pas de fichier de résultat dans le dépôt, et aucune de leurs valeurs ne porte un verdict.

## 8. Reprise

La reprise utile est un calibrage, pas une étude : v1.3 datée avec le levier choisi, empreinte neuve, `calibrate` sur la graine 1000, puis seulement les cinq graines d'étude. Le rapport (`sleep_weights_report.py`) et ses tests sont écrits et verts indépendamment de ce choix : ils ne dépendent que de la forme de `runs.json`.
