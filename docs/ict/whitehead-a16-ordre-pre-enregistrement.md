# Case 28c — sensibilité d'A16 à l'ordre des régions

## Question et périmètre

La case 28b signale que l'instrument de la case 28 examine au plus quatre dissections par région pour A16 ; un statut vrai ne garantit donc pas qu'aucune autre dissection ne constitue un contre-exemple. Cette étude mesure cette limite **dans le code de l'instrument**, sans nouvelle attribution à Whitehead ni conclusion sur la conscience. Les protocoles et résultats antérieurs restent inchangés.

## Protocole fixé avant mesure

Pour chaque relation symétrique irréflexive à cinq puis six régions (respectivement 1 024 et 32 768 graphes étiquetés), construire le graphe selon l'ordre canonique de `whitehead_calibrated_null.relation_from_mask`. Comparer :

1. le statut A16 retourné par `assess` dans cet ordre ;
2. le statut A16 pour le même graphe après inversion de l'ordre des régions, avec adjacency réindexée ;
3. un oracle borné : énumérer toutes les dissections via `dissection_masks` avec `want = 2**n`, puis rechercher si une dissection valide pour une région l'est pour une autre. Le plafond de 50 000 visites doit rester non atteint ; sinon l'observation est indécise, et aucune proportion conditionnelle correspondante n'est déclarée exacte.

Les deux ordres sont déterministes, non un échantillon de toutes les permutations. Les graphes étiquetés ont le même poids ; les comptes ne sont pas des nombres de classes d'isomorphisme. Pour chaque taille : table des couples de statuts, nombre et premier témoin de désaccord d'ordre, nombre et premier témoin de faux négatif de chaque ordre par rapport à l'oracle, nombre de faux positifs, et nombre d'indécis. Une sortie `false` doit être vérifiée par un témoin valide ; une sortie `true` est comparée à l'oracle, pas assimilée à une preuve.

## Contrôles et interprétation

Vérifier sur de petites relations l'invariance de l'oracle sous l'inversion et l'équivalence de la relation après deux inversions ; vérifier les tailles et les partitions de comptes. Un faux positif ou une différence entre oracles réindexés invalide la mesure jusqu'au diagnostic. L'absence de désaccord entre ces **deux** ordres ne prouve pas l'invariance sous toute permutation ou à d'autres tailles. Les résultats décrivent les lectures et plafonds du code, pas la validité d'une théorie.

Les résultats déterministes et les tests accompagnent le banc ; ce document est commité avant leur première exécution.
