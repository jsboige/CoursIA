# PT-16 volet A — Sleep à l'échelle jouet : l'étude v1.3 et ses verdicts

**Référence — vivante** · Dernière révision : 2026-12-26 · Issue #27376 · Protocole : [pt16-sleep-poids-protocole.md](pt16-sleep-poids-protocole.md) (v1.3)

**L'étude ne répond pas à la question posée.** Cinq graines et onze bras ont tourné jusqu'au bout, mais deux des trois portes d'interprétabilité échouent : sur les graines d'étude, le modèle n'apprend pas assez bien ses tables pendant la veille. On ne peut pas mesurer l'oubli de ce qui n'a pas été appris. La règle écrite avant l'étude s'applique donc : **les huit hypothèses H1 à H8 sont NON-INTERPRÉTABLES**, ni confirmées ni infirmées. Aucun seuil n'a été changé après lecture, aucune graine n'a été ajoutée.

La page publie les portes, les écarts par graine sans verdict, puis un diagnostic : le calibrage reposait sur une seule graine, et sa porte ne contrôlait pas ce qui manque aux graines d'étude. La [section 11](#11-après-létude--deux-sondes-sur-graines-pilotes-2026-12-25-et-26) ajoute deux sondes menées ensuite sur des graines pilotes : elles montrent d'où vient l'oubli du bras `sommeil` et ce qui le réduit, sans changer aucun verdict.

Le calibrage de la v1.2, nul et publié comme tel, reste en [annexe A](#annexe-a--le-calibrage-nul-de-la-v12-2026-12-08), sans retouche des mesures ni du diagnostic.

## 1. La question, sans vocabulaire de papier

Un petit modèle apprend trois tables de correspondances, l'une après l'autre : « telle entité porte telle valeur », 24 entités par table, réponse à choisir parmi quatre options. Il les apprend dans une mémoire **rapide** (des adaptateurs de rang 16), la seule partie qui bouge pendant la veille. Quand il apprend la deuxième table, il écrase la première : c'est l'oubli catastrophique.

Le « sommeil » du papier propose un remède. Après chaque table, on ajoute un module **lent** tout neuf (un expert de rang 16), on lui fait imiter les réponses que le modèle donne avec sa mémoire rapide, puis on gèle l'expert et on vide la mémoire rapide. Aucune étiquette n'est relue pendant cette phase. La question de l'étude est : **à nombre de pas de gradient égal, le modèle qui dort oublie-t-il moins que celui qui continue simplement à s'exercer ?**

## 2. Ce qui a été exécuté

| Élément | Valeur |
|---|---|
| Graines | calibrage : 1000 ; étude : 0, 1, 7, 42, 99, aucune ajoutée ni retirée |
| Machine | `myia-po-2024`, 16 processeurs logiques, CPU seulement : la carte graphique est masquée à `torch` (`CUDA_VISIBLE_DEVICES=-1`) |
| Bibliothèque | `torch 2.14.0+cu126`, 2 fils par graine, cinq graines en parallèle |
| Protocole | v1.3, commit `f4e33e4f95`, `sha256` `6518baa6a944f0b73ae73de4c9e105d026925a1eb2a9446a3b0ecb67f3fac2d0`, vérifié par l'instrument à chaque lancement |
| Ordre des gestes | scellement, puis instrument, puis calibrage, puis commit et poussée de `calibration.json` (`53654650b3`), puis étude |
| Taille du sujet | 83 200 paramètres de base, 4 096 d'adaptateur rapide, 12 288 d'experts lents |
| Artefacts | [`calibration.json`](../../scripts/results/pt16-sleep-poids-2026-12-22/calibration.json), [`runs.json`](../../scripts/results/pt16-sleep-poids-2026-12-22/runs.json), [`report.json`](../../scripts/results/pt16-sleep-poids-2026-12-22/report.json), [`portes-simulees.json`](../../scripts/results/pt16-sleep-poids-2026-12-22/portes-simulees.json) ; après l'étude, [`pilotes.json`](../../scripts/results/pt16-sleep-poids-2026-12-22/pilotes.json) |

```bash
D=scripts/results/pt16-sleep-poids-2026-12-22
python scripts/research/sleep_weights_pilot.py calibrate --out $D --threads 2
for g in 0 1 7 42 99; do
  python scripts/research/sleep_weights_pilot.py study --calibration $D/calibration.json --seeds $g --out $D --threads 2 &
done; wait
python scripts/research/sleep_weights_pilot.py merge --dir $D --seeds 0,1,7,42,99
python scripts/research/sleep_weights_report.py --dir $D
```

## 3. Le calibrage passe ses trois portes

| Porte | Palier | Mesure | Issue |
|---|---|---|---|
| Pré-entraînement : validation et test ≥ 0,90 | 24 000 pas | 1,000 et 1,000 | passe |
| Veille : validation ≥ 0,90 après chacune des trois | 800 pas | 0,708 / 0,958 / 0,979 | échoue |
| | 1 600 pas | 0,844 / 0,958 / 0,958 | échoue |
| | **2 400 pas** | 0,948 / 0,979 / 1,000 | passe |
| Sommeil : validation ≥ acquisition − 0,10 | `lr` 1e-3, 2 400 pas | 1,000 → 0,760 | échoue |
| | **`lr` 3e-3, 2 400 pas** | 1,000 → 0,958 | passe |

Ce calibrage est un **rejeu dont l'issue était connue** : les réglages venaient d'une exploration sur cette même graine 1000, et le protocole le dit (§6.3). Il prouve que l'instrument du dépôt retrouve ce que l'exploration avait montré, rien de plus. Pendant cette exploration, les trajectoires complètes de deux bras sur la graine 1000 avaient été affichées ; les hypothèses et leurs seuils datent, eux, du 8 décembre et n'ont pas bougé.

**Ce qui a débloqué le sujet.** Trois changements par rapport à la v1.2, dont un seul est un simple réglage :

1. un pas d'apprentissage plus petit (1e-3 au lieu de 3e-3) et un budget plus long pour le pré-entraînement ;
2. **plus d'énoncés différents** pour les mêmes couples : 64 par couple au lieu de 8 pour la tâche 0, 96 au lieu de 2 pour les tâches 1 à 3. Avec trop peu d'énoncés, le modèle apprend les phrases par cœur sans apprendre la table ;
3. un **exercice d'identité** au pré-entraînement : le modèle voit tous les jetons des tâches à venir, sans jamais voir une seule de leurs correspondances. Sans lui, les jetons jamais vus finissent presque confondus et aucun adaptateur ne peut les séparer. C'est un changement de portée, et le protocole l'écrit comme tel.

## 4. Les portes de l'étude

| Porte | Ce qu'elle vérifie | Seuil | Mesure | Issue |
|---|---|---|---|---|
| G0 | avant tout apprentissage, la base répond au hasard aux tâches 1 à 3 | moyenne de chaque graine entre 0,15 et 0,35 | 0,174 à 0,295 selon la graine | passe |
| G1 | la veille apprend : validation du bras `seq` après chaque veille | moyenne ≥ 0,90 et aucune graine sous 0,80 | moyennes 0,660 / 0,742 / 0,717 | **échoue** |
| G2 (i) | le témoin `controle_permute` apprend, lui aussi, sa table permutée | ≥ 0,80 après chaque veille, chaque graine | moyennes 0,660 / 0,708 / 0,696 | **échoue** |
| G2 (ii) | noté avec la vraie clé, ce témoin a tort | moyenne ≤ 0,20 et aucune graine au-dessus de 0,25 | moyenne 0,178, maximum 0,219 | passe |

Validation par graine, dans l'ordre des trois veilles :

| Graine | `seq` (G1) | `controle_permute`, clé permutée (G2 i) |
|---|---|---|
| 0 | 0,792 / 0,698 / 0,740 | 0,771 / 0,812 / 0,750 |
| 1 | 0,833 / 0,948 / 0,958 | 0,750 / 0,792 / 0,833 |
| 7 | 0,365 / 0,750 / 0,656 | 0,510 / 0,760 / 0,781 |
| 42 | 0,656 / 0,625 / 0,604 | 0,740 / 0,646 / 0,708 |
| 99 | 0,656 / 0,688 / 0,625 | 0,531 / 0,531 / 0,406 |

Pour G1, seule la graine 1 reste au-dessus du plancher de 0,80 aux trois veilles ; pour G2 (i), aucune. Un échec de G2 suffit à rendre tous les verdicts non interprétables.

Deux portes ont été récrites dans la v1.3, **avant** toute graine d'étude et sur mesure : G0 se lit sur la moyenne des trois tâches, parce qu'une base qui répond au hasard aurait échoué deux fois sur trois à la version tâche par tâche ; G2 (ii) se lit à l'issue de la veille, parce qu'une tâche oubliée revient à 0,25 quelle que soit la clé qui la note. Les simulations qui appuient ces deux choix sont dans `portes-simulees.json` et se refont par `sleep_weights_probe.py gates`.

## 5. Les verdicts

Les huit verdicts sont **NON-INTERPRÉTABLE**. Les écarts mesurés sont publiés par graine, parce que le protocole demande de publier un résultat nul tel quel ; **ils ne portent aucun verdict et ne se lisent pas comme une tendance**.

| # | Énoncé | Écart lu et seuil | Graine 0 | 1 | 7 | 42 | 99 |
|---|---|---|---|---|---|---|---|
| H1 | sans sommeil, l'ordre des tâches fait oublier | `seq`, tâche 1, S3 − W1 : ≤ −0,20 | −0,531 | −0,615 | −0,052 | −0,438 | −0,531 |
| | | même lecture, tâche 2 : ≤ −0,20 | +0,073 | +0,042 | +0,083 | +0,115 | +0,021 |
| H2 | le sommeil porte la connaissance à travers la remise à zéro | validation tâche 1, S1 − W1 : ≥ −0,10 | +0,021 | −0,052 | −0,229 | −0,146 | +0,031 |
| | | S1 contre `reinitialisation` : ≥ +0,20 | +0,375 | +0,479 | +0,240 | +0,312 | +0,396 |
| H3 | à budget égal, le sommeil limite l'oubli (question principale) | `sommeil` − `seq_calibre` : ≥ +0,10 | −0,160 | −0,049 | −0,146 | −0,184 | −0,194 |
| H4 | l'expansion est nécessaire | contre `sommeil_sans_expansion` : ≥ +0,05 | +0,181 | +0,205 | +0,149 | +0,083 | +0,160 |
| H5 | le terme d'imitation compte | contre `sommeil_sans_lti` : ≥ +0,05 | 0,000 | +0,076 | −0,076 | −0,080 | −0,031 |
| H6 | le sur-politique compte | contre `sommeil_hors_politique` : ≥ +0,05 | +0,059 | +0,031 | +0,066 | −0,045 | −0,073 |
| H7 | le rêve améliore la généralisation | `sommeil_reve` − `sommeil`, hors distribution : ≥ +0,03 | +0,017 | +0,031 | +0,035 | −0,031 | −0,014 |
| H8 | le sommeil ne détruit pas la capacité initiale | tâche 0, S3 − T0 : ≥ −0,05 | −0,649 | −0,729 | −0,774 | −0,774 | −0,733 |

Deux lignes appellent une précision.

- **H3, la question principale.** Sur les cinq graines, `sommeil` finit **sous** `seq_calibre`. Le protocole interdit d'en tirer un verdict, dans un sens comme dans l'autre ; la section 6 montre d'où vient cet écart.
- **H1, tâche 2.** Le protocole compare S3 à W1. À W1, la tâche 2 n'a pas encore été apprise : l'écart ne peut pas montrer un oubli, même quand il y en a un. La bonne référence est W2, et c'est un défaut du protocole, pas de la mesure. Il est inscrit en section 9.

## 6. Ce que montrent les trajectoires

Tout ce qui suit est **descriptif**. Test en distribution, moyenne des cinq graines ; le hasard vaut 0,25.

| Bras | Moyenne finale | Étendue des graines | Hors distribution | Tâche 0 | Minutes |
|---|---|---|---|---|---|
| `initial` | 0,243 | 0,174 à 0,295 | 0,230 | 0,990 | 0 |
| `seq` | 0,434 | 0,389 à 0,517 | 0,307 | 0,271 | 5,2 |
| `seq_calibre` | 0,540 | 0,503 à 0,580 | 0,361 | 0,242 | 8,8 |
| `reinitialisation` | 0,243 | 0,174 à 0,295 | 0,230 | 0,990 | 4,2 |
| `sommeil` | 0,394 | 0,340 à 0,472 | 0,284 | 0,258 | 9,8 |
| `sommeil_sans_expansion` | 0,238 | 0,208 à 0,267 | 0,259 | 0,270 | 11,8 |
| `sommeil_sans_lti` | 0,416 | 0,396 à 0,434 | 0,303 | 0,276 | 11,7 |
| `sommeil_hors_politique` | 0,386 | 0,292 à 0,451 | 0,276 | 0,256 | 9,9 |
| `sommeil_reve` | 0,391 | 0,302 à 0,458 | 0,292 | 0,270 | 11,8 |
| `replay` | 0,760 | 0,594 à 0,854 | 0,431 | 0,265 | 8,8 |
| `controle_permute` (noté avec la clé permutée) | 0,409 | 0,375 à 0,483 | 0,269 | 0,227 | 10,5 |

Chaque bras qui apprend fait 7 200 pas de veille. `seq_calibre`, `replay` et les bras de sommeil en ajoutent 7 200 ; `sommeil_reve` en ajoute encore 220 pour le rêve.

Trois trajectoires suffisent à lire le tableau. Les tâches 1 à 3 sont apprises à W1, W2 et W3.

| Bras | Tâche | W1 | S1 | W2 | S2 | W3 | S3 |
|---|---|---|---|---|---|---|---|
| `seq_calibre` | 1 | 0,644 | 0,829 | 0,335 | 0,312 | 0,271 | 0,290 |
| | 2 | 0,279 | 0,256 | 0,871 | 0,946 | 0,352 | 0,344 |
| | 3 | 0,265 | 0,246 | 0,260 | 0,242 | 0,950 | 0,988 |
| `sommeil` | 1 | 0,621 | 0,510 | 0,258 | 0,302 | 0,250 | 0,275 |
| | 2 | 0,263 | 0,244 | 0,629 | 0,600 | 0,306 | 0,302 |
| | 3 | 0,242 | 0,246 | 0,244 | 0,263 | 0,648 | 0,604 |
| `replay` | 1 | 0,675 | 0,810 | 0,283 | 0,742 | 0,333 | 0,748 |
| | 2 | 0,233 | 0,248 | 0,675 | 0,715 | 0,248 | 0,750 |
| | 3 | 0,256 | 0,267 | 0,227 | 0,242 | 0,831 | 0,781 |

- **La moyenne finale lit surtout la dernière tâche.** À S3, les tâches 1 et 2 sont près du hasard dans tous les bras sauf `replay` (en moyenne 0,276 pour `seq`, 0,317 pour `seq_calibre`, 0,289 pour `sommeil`, 0,749 pour `replay`). L'écart entre `sommeil` et `seq_calibre` vient de la tâche 3 : 0,604 contre 0,988. `seq_calibre` consacre ses pas supplémentaires à cette tâche ; `sommeil` les consacre à imiter un modèle qui la sait mal.
- **Le gel d'un expert ne protège pas la table qu'il porte.** Dans `sommeil`, la tâche 1 perd 0,252 en moyenne entre S1 et W2, alors que l'expert qui la porte est gelé. L'explication la plus simple, non testée ici : la veille suivante change ce qui entre dans l'expert et ce qui en sort, donc la table est toujours là mais n'est plus lue. (La section 11.2 teste cette explication sur les graines pilotes : la table est bien là, et c'est le module suivant qui la masque, l'expert neuf autant que la mémoire rapide.)
- **Seul `replay` garde les anciennes tables.** Il relit les étiquettes des tâches passées, ce que le sommeil s'interdit : c'est une référence, pas un concurrent.
- **La tâche 0 tombe au hasard dès la première veille**, en moyenne, dans tous les bras qui apprennent. Seul `reinitialisation` la retrouve, parce qu'il rend la base intacte.

## 7. Diagnostic, écrit après lecture

Cette section a été écrite **après** lecture des résultats. Elle propose une piste, elle ne prouve rien, et elle ne change aucun verdict.

La porte de pré-entraînement ne regarde que la tâche 0. Sur ce point, les cinq bases d'étude sont excellentes. L'exercice d'identité, lui, est moins bien appris que sur la graine de calibrage ; or c'est lui qui rend séparables les jetons des tâches 1 à 3.

| Graine | Tâche 0, validation | Identité, entités | Identité, valeurs | Première veille : validation moyenne des dix bras |
|---|---|---|---|---|
| 1000 (calibrage) | 1,000 | 0,990 | 1,000 | deux bras joués : 0,948 et 1,000 |
| 0 | 0,986 | 0,853 | 0,865 | 0,650 |
| 1 | 0,997 | 0,908 | 0,896 | 0,776 |
| 7 | 0,997 | 0,854 | 0,833 | 0,568 |
| 42 | 0,997 | 0,899 | 0,891 | 0,703 |
| 99 | 0,976 | 0,808 | 0,859 | 0,647 |

Sur les cinquante premières veilles de l'étude (dix bras qui apprennent, cinq graines), une seule atteint 0,90 et cinq atteignent 0,80. La corrélation entre l'identité des entités et la première veille vaut 0,67, mais sur cinq points : c'est une piste, pas une preuve.

**Quatre graines pilotes neuves disent la même chose.** Après l'étude, les réglages retenus ont été rejoués sur les graines 1001 à 1004, avec la sonde : la base, puis les trois veilles enchaînées, sans aucun autre bras.

| Graine pilote | Tâche 0, validation | Identité, entités | Identité, valeurs | Veille 1 | Veille 2 | Veille 3 |
|---|---|---|---|---|---|---|
| 1000 (calibrage) | 1,000 | 0,990 | 1,000 | 0,948 | 0,979 | 1,000 |
| 1001 | 0,997 | 0,847 | 0,870 | 0,521 | 0,781 | 0,708 |
| 1002 | 0,983 | 0,850 | 0,823 | 0,844 | 0,625 | 0,729 |
| 1003 | 0,944 | 0,817 | 0,885 | 0,417 | 0,500 | 0,521 |
| 1004 | 1,000 | 0,935 | 0,964 | 0,771 | 0,854 | 0,927 |

Les quatre bases passent la porte de pré-entraînement, aucune ne retrouve l'identité de la graine 1000, et une seule veille sur douze atteint 0,90. Les moyennes par veille (0,638 / 0,690 / 0,721) sont proches de celles de l'étude (0,660 / 0,742 / 0,717). **La graine de calibrage était donc un cas favorable**, et les graines d'étude n'ont pas été malchanceuses. La base qui a la meilleure identité des quatre, 1004, a aussi les meilleures veilles en moyenne : cela va dans le sens de la piste, sans la prouver. Les courbes sont dans `pilotes.json`, et les deux commandes à rejouer sont dans l'en-tête de `sleep_weights_probe.py`, avec `--seed 1001` à `--seed 1004`.

Un budget plus long aide sans suffire : après ses 2 400 pas supplémentaires, `seq_calibre` atteint à S1 une validation de 0,896 / 0,958 / 0,698 / 0,938 / 0,708 pour les graines 0 / 1 / 7 / 42 / 99.

**Réparer la veille ne suffirait sans doute pas.** Pendant l'exploration, sur la graine 1000 où la veille réussit, le bras `sommeil` perd lui aussi la tâche 1 à la veille suivante : 0,979 au test à S1, puis 0,323 à W2. C'est une observation sur une graine, sans fichier dans le dépôt, et non une mesure de l'étude ; mais une v1.4 qui ne corrigerait que l'apprentissage aurait peu de chances de montrer une protection.

## 8. Ce que l'étude n'établit pas

- **Rien pour ou contre le mécanisme Sleep du papier.** L'étude porte sur un jouet de 99 584 paramètres, entraîné ici sur des tables synthétiques, et ses portes échouent.
- **Rien sur la question principale, dans aucun sens.** Que `sommeil` finisse sous `seq_calibre` sur les cinq graines ne montre pas que le sommeil nuit : le modèle imité savait mal sa table.
- **Rien sur l'expansion** : l'écart avec `sommeil_sans_expansion` est positif sur les cinq graines et dépasse le seuil, et il n'est pas confirmé pour autant. La règle vaut aussi quand les nombres vont dans le sens attendu.
- **Aucune cause prouvée.** Le lien entre l'exercice d'identité et la veille est une piste lue après coup.
- Aucun modèle pré-entraîné, aucune sonde de représentations, aucun GPU.

## 9. Reprise : ce qu'une v1.4 devrait changer

Rien de ce qui suit n'est appliqué. Une v1.4 serait un nouveau protocole, scellé avant ses mesures, avec **de nouvelles graines d'étude** : 0, 1, 7, 42 et 99 ont été lues et ne peuvent plus servir de test.

1. **Calibrer sur plusieurs graines pilotes**, et faire passer la porte à chacune. Une seule graine a laissé croire que le sujet apprenait.
2. **Ajouter une porte sur l'exercice d'identité** et une sur le témoin `controle_permute` dès le calibrage. L'étude les découvre trop tard.
3. **Lire l'oubli de la tâche 2 à partir de W2** dans H1, et non de W1.
4. **Fixer un nombre minimal de graines retenues.** Le rapport actuel pourrait rendre CONFIRMÉ sur les seules graines qui passent les portes, alors que le test de signe du protocole suppose les cinq.
5. **Revoir la mesure principale.** La moyenne finale des trois tâches récompense surtout l'apprentissage de la dernière. Lire l'oubli tâche par tâche, de S*t* à S3, répondrait mieux à la question.
6. **Traiter l'interférence des veilles suivantes.** Un expert gelé n'est pas protégé tant que la mémoire rapide peut modifier ce qu'il reçoit. (Précisé en section 11.2 : vider la mémoire rapide ne suffit pas, l'expert suivant fait le même dégât.)

Les points 5 et 6 passent avant les autres : ils changent ce que l'étude mesure, pas seulement sa capacité à aboutir.

## 10. Corrections d'instrument

Aucune de ces corrections ne touche une mesure : les fichiers de graine ont été produits par l'instrument commité **avant** l'étude (`53654650b3`), et la logique des verdicts n'a pas bougé.

- `merge` tombait avant d'écrire, parce qu'il cherchait une option de fils qu'il n'a pas.
- Le rapport tombait à l'affichage quand les portes écartent toutes les graines, et donnait alors un motif faux (« mesures absentes »). Il affiche désormais les écarts par graine et le bon motif.
- L'autocontrôle peut lire `runs.json`, seul fichier du dépôt qui porte les mesures de l'étude.
- La sonde accepte cinq graines pilotes déclarées, 1000 à 1004, pour les commandes `pre` et `wake`. Elle refuse toujours les graines d'étude.
- L'annexe A.6 annonce que la première veille est identique d'un bras à l'autre. **C'est inexact** : la base et le tirage initial des adaptateurs sont communs, mais l'ordre des exemples dépend du nom du bras. À W1, les moyennes de validation vont de 0,633 à 0,708 selon le bras. C'est ce que prévoit la section 10 du protocole ; la phrase de l'annexe reste en place et se lit avec cette correction.

Une fois ces corrections faites, l'autocontrôle a rejoué le bras `sommeil` de la graine 0 avec deux fils, comme pendant l'étude : ses 84 mesures sont identiques à celles qui sont publiées.

## 11. Après l'étude : deux sondes sur graines pilotes (2026-12-25 et 26)

Cette section est une **exploration**, menée après l'étude et sur les seules graines pilotes 1000 à 1004. Elle ne rend aucun verdict sur H1 à H8 et ne retouche aucune mesure des sections 3 à 6. Elle reprend deux questions que le diagnostic laissait ouvertes : d'où vient l'oubli du bras `sommeil`, et qu'est-ce qui le réduit.

### 11.1 Ce qui a été exécuté

| Élément | Valeur |
|---|---|
| Graines | pilotes 1000 à 1004 ; les deux sondes refusent les graines d'étude |
| Réglages | ceux de `calibration.json`, inchangés |
| Bases | refaites pour chaque graine par `sleep_weights_probe.py pre`, aux réglages de la v1.3 ; elles ne sont pas dans le dépôt, la commande ci-dessous les refait |
| Machine | `myia-po-2024`, CPU seulement, `torch 2.14.0+cu126`, 2 fils par graine, cinq graines en parallèle |
| Instruments | [`sleep_weights_masks.py`](../../scripts/research/sleep_weights_masks.py), [`sleep_weights_protection.py`](../../scripts/research/sleep_weights_protection.py) ; tableaux par [`sleep_weights_probes_tables.py`](../../scripts/research/sleep_weights_probes_tables.py) |
| Artefacts | un fichier par graine et par sonde, dans [`scripts/results/pt16-sleep-poids-sondes-2026-12-25/`](../../scripts/results/pt16-sleep-poids-sondes-2026-12-25/) |

**Les bases refaites rendent les mesures de la section 7.** Pour chacune des cinq graines, la tâche 0, l'identité des entités et l'identité des valeurs sont égales, au troisième chiffre, à la ligne déjà publiée. Les sondes partent donc des mêmes bases. Leurs veilles, elles, ne redonnent pas les colonnes « Veille » de ce tableau : l'ordre des exemples dépend du nom du bras (section 10), et les sondes jouent le bras `sommeil`.

```bash
D=scripts/results/pt16-sleep-poids-sondes-2026-12-25
B=<dossier hors dépôt pour les bases>
for g in 1000 1001 1002 1003 1004; do
  ( python scripts/research/sleep_weights_probe.py pre --steps 24000 --every 2000 --per-pair 64 --identity 8 --lr 1e-3 \
      --threads 2 --seed $g --out $B/pre-$g.json --save-base $B/base-$g.pt \
    && python scripts/research/sleep_weights_masks.py --base $B/base-$g.pt --seed $g --threads 2 --out $D/masques-$g.json \
    && python scripts/research/sleep_weights_protection.py --base $B/base-$g.pt --seed $g --threads 2 \
      --reference $D/masques-$g.json --out $D/protection-$g.json ) &
done; wait
python scripts/research/sleep_weights_probes_tables.py masques $D
python scripts/research/sleep_weights_probes_tables.py protection $D
```

Une base demande environ 54 minutes par graine, la première sonde moins de 25 minutes, la seconde de 2 h 05 à 2 h 37 de veille et de sommeil pour ses cinq variantes, évaluations non comprises. Les deux sondes avaient été lancées ensemble, soit dix processus de deux fils, sur une machine qui portait d'autres travaux ; le bloc ci-dessus les enchaîne. Ces durées aident à prévoir un rejeu, elles ne comparent pas des méthodes : la graine 1000, rejouée ensuite avec le code du dépôt, a demandé à la seconde sonde 1 h 26 comptées de la même façon, contre 2 h 05, et a redonné les mêmes valeurs.

### 11.2 Première sonde : d'où vient l'oubli du bras `sommeil`

La sonde rejoue le bras `sommeil` tel que l'instrument le joue, et relève après chaque veille et chaque sommeil quatre choses de plus : l'état quand on éteint le dernier module appris (l'adaptateur rapide après une veille, l'expert neuf après un sommeil) ; l'état quand ce module n'agit que sur une partie des positions de l'énoncé ; la force de ce qu'il écrit ; et, à la fin, la précision de chaque tâche sous chacun des huit sous-ensembles d'experts. Dans les fichiers, les experts portent les numéros 0, 1 et 2 : l'expert 0 est ajouté au premier sommeil, après la tâche 1.

Cinq contrôles d'identité passent sur les cinq graines : le passage avant réécrit par la sonde rend les mêmes logits que celui du sujet sur la validation de la tâche 1, et ses précisions de validation sont celles de l'instrument sur les quatre tâches.

**Ce qui est vrai par construction.** La base et les experts sont gelés, et la mémoire rapide est vidée à chaque sommeil. Éteindre les modules ajoutés après un sommeil rend donc exactement l'état de ce sommeil : aucun paramètre ancien n'a bougé. La sonde le vérifie comme un contrôle d'instrument, ce n'est pas un résultat. Dans le tableau, les lignes « aucun », « 0 », « 0,1 » et « 0,1,2 » sont ainsi les états T0, S1, S2 et S3 du bras.

Précision au test à la fin du bras, selon les experts laissés actifs ; moyenne des cinq graines [minimum-maximum] ; le hasard est à 0,25.

| Experts actifs | Tâche 0 | Tâche 1 | Tâche 2 | Tâche 3 |
|---|---|---|---|---|
| aucun | 0,988 [0,97-1,00] | 0,204 [0,15-0,25] | 0,219 [0,21-0,23] | 0,254 [0,22-0,30] |
| 0 | 0,273 [0,24-0,32] | 0,565 [0,22-0,98] | 0,260 [0,23-0,30] | 0,273 [0,24-0,29] |
| 1 | 0,284 [0,24-0,32] | 0,256 [0,20-0,29] | 0,292 [0,27-0,31] | 0,273 [0,25-0,32] |
| 2 | 0,250 [0,22-0,27] | 0,256 [0,22-0,31] | 0,273 [0,24-0,31] | 0,265 [0,23-0,31] |
| 0,1 | 0,255 [0,20-0,31] | 0,300 [0,18-0,42] | 0,619 [0,43-0,82] | 0,265 [0,19-0,34] |
| 0,2 | 0,245 [0,22-0,27] | 0,221 [0,09-0,31] | 0,287 [0,21-0,36] | 0,333 [0,20-0,41] |
| 1,2 | 0,240 [0,22-0,27] | 0,246 [0,19-0,29] | 0,256 [0,21-0,30] | 0,262 [0,21-0,33] |
| 0,1,2 | 0,256 [0,20-0,30] | 0,240 [0,21-0,26] | 0,292 [0,23-0,35] | 0,681 [0,55-0,92] |

**Ce que la sonde mesure.**

1. **Chaque module neuf détruit ce qui le précède, dès qu'il est actif.** À la première veille, la tâche 0 passe de 0,988 à 0,258 alors que la base n'a pas bougé. L'expert 1 fait passer la tâche 1 de 0,565 à 0,300 : aucune graine ne dépasse alors 0,42, quand la meilleure était à 0,98. L'expert 2 fait passer la tâche 2 de 0,619 à 0,292.
2. **Vider la mémoire rapide ne rend rien.** À W2, l'adaptateur rapide met la tâche 1 à 0,290. Après le deuxième sommeil il est vide, et la tâche 1 est à 0,300 (de 0,18 à 0,42 selon la graine). Le sommeil a transmis la table neuve à l'expert, et l'expert détruit l'ancienne table autant que l'adaptateur le faisait. Le code le laisse attendre : pendant le sommeil, l'élève n'imite l'enseignant que sur les énoncés de la tâche courante (`sommeil_ks`), et rien ne lui demande de laisser les anciens énoncés tranquilles.
3. **Le module neuf écrit partout, avec la même force.** Sur le jeton d'entité, en moyenne des cinq graines, ce que l'adaptateur rapide ajoute à la première couche pèse à W1 2,4 à 2,5 fois la norme de ce que le bloc reçoit, sur les énoncés des quatre tâches (2,445 / 2,456 / 2,536 / 2,405). À ce niveau ce n'est pas une retouche : l'ajout domine ce qu'il complète, et il est aussi fort sur les énoncés que l'adaptateur n'a jamais vus. Le rapport monte à chaque veille : de 3,6 à 3,8 à W2, de 4,6 à 5,0 à W3. À la seconde couche il reste entre 0,7 et 1,0.
4. **Le dégât est facile, le gain demande tout l'énoncé.** À W1, l'adaptateur appris sur tout l'énoncé, puis limité à une seule catégorie de positions, ne rend presque plus rien de la tâche 1 : 0,260 sur le jeton d'entité seul, 0,219 sur les jetons de valeur, 0,233 sur le reste, contre 0,652 sur tout l'énoncé. Mais chacune de ces versions réduites suffit à abîmer la tâche 0 : 0,359, 0,340 et 0,588, contre 0,988 sans l'adaptateur.
5. **Les experts ne sont pas des modules séparables.** L'expert 1 seul laisse la tâche 2 à 0,292 ; il lui faut aussi l'expert 0 pour atteindre 0,619. L'expert 2 seul laisse la tâche 3 à 0,265 ; avec l'expert 0 seulement, 0,333 ; avec l'expert 1 seulement, 0,262 ; avec les deux, 0,681. Dans une couche, les experts sont des branches parallèles dont les sorties s'ajoutent. Chacun a été appris en présence des précédents : il les corrige, et ne porte pas sa table à lui seul.
6. **L'oubli de ce bras est un défaut d'aiguillage, et la sonde le chiffre.** Puisque rien n'est effacé, un oracle qui arrêterait la pile, pour chaque tâche, à l'étage où elle a été apprise, rendrait les quatre tâches à 0,988 / 0,565 / 0,619 / 0,681. Cette borne tient à la construction ; ce qui est mesuré, c'est l'écart avec l'état du bras, qui les laisse à 0,256 / 0,240 / 0,292 / 0,681. En moyenne des quatre tâches, 0,713 contre 0,367. Ce qui manque encore à la borne pour atteindre 1 relève de l'acquisition, que la section 7 a déjà décrite : la veille apprend mal sa table, et le sommeil l'imite avec perte (0,652 puis 0,565 pour la tâche 1, 0,704 puis 0,619 pour la tâche 2, 0,715 puis 0,681 pour la tâche 3).

| Tâche | Pile arrêtée à l'étage de la tâche | État du bras à S3 |
|---|---|---|
| 0 | 0,988 [0,97-1,00] | 0,256 [0,20-0,30] |
| 1 | 0,565 [0,22-0,98] | 0,240 [0,21-0,26] |
| 2 | 0,619 [0,43-0,82] | 0,292 [0,23-0,35] |
| 3 | 0,681 [0,55-0,92] | 0,681 [0,55-0,92] |
| Moyenne | 0,713 [0,54-0,93] | 0,367 [0,33-0,45] |

**Lecture : le gel protège des paramètres, pas des fonctions.** Un expert gelé garde ses poids, mais la réponse du modèle à un ancien énoncé dépend de tout ce qui s'ajoute ensuite sur le même chemin. Dans ce pilote, tous les experts agissent sur tous les énoncés. Le papier, lui, suppose que les blocs MLP de sa chaîne « are sparse mixture of experts (MoEs) with a router » (p. 7), et la légende de sa figure 8 dit ce que ce routeur fait : « a router selects and updates a small set of experts (solid), leaving others inactive (hatched), expanding capacity while limiting interference » (p. 22). Il écrit aussi que geler l'élève et n'entraîner que les paramètres ajoutés « ensures that the transferred knowledge does not interfere with the old knowledge, causing catastrophic forgetting » (p. 8). Sur ce jouet sans routeur, le gel seul ne donne pas cette garantie. Le protocole avait nommé l'écart (« pas de routeur MoE », ses sections 2 et 11) ; la sonde montre que cet écart n'est pas un détail. Elle ne dit rien du mécanisme du papier avec son routeur. Citations relues dans la copie archivée : `G:\Mon Drive\MyIA\IA\Bibliographie IA\MachineLearning\Transformers and Large Language Models\2026 - Behrouz et al - Language Models Need Sleep - 2606.03979.pdf`.

**Deux phrases de cette page sont précisées en conséquence**, par un renvoi ajouté à la suite de chacune. La section 6 expliquait la chute de la tâche 1 par la veille suivante, et le point 6 de la section 9 par la mémoire rapide. La sonde précise : la veille suivante suffit à faire tomber la tâche, mais vider la mémoire rapide ne la relève pas, parce que l'expert consolidé reprend le même effet. La cause est le module suivant, quel qu'il soit, tant qu'il reste actif sur les anciens énoncés.

### 11.3 Seconde sonde : ce qui réduit l'oubli

La seconde sonde rejoue le bras `sommeil` sous cinq variantes, avec les mêmes tirages et les mêmes nombres de pas. Deux choses changent : ce que l'expert peut faire, et ce que le sommeil lui demande.

| Variante | Expert | Ce que le sommeil demande en plus |
|---|---|---|
| `lineaire` | celui du pilote, linéaire, de rang 16 | rien : c'est le bras `sommeil` |
| `lineaire_garde` | le même | le terme de garde |
| `relu` | rang 16, avec un seuil par direction (ReLU et biais) | rien |
| `relu_garde` | le même que `relu` | le terme de garde |
| `routeur` | celui du pilote, derrière une porte entre 0 et 1 calculée sur les jetons de l'énoncé | ouvrir la porte sur les énoncés de la tâche courante, la fermer sur des énoncés tirés au hasard |

**Le terme de garde** demande à l'élève de répondre comme le modèle d'avant la veille, sur des énoncés tirés au hasard dans le vocabulaire, hors entités de la tâche courante. Aucune étiquette n'est relue et aucun énoncé passé n'est conservé. Les mêmes énoncés servent à fermer la porte du routeur.

Trois contrôles passent sur les cinq graines : `lineaire` redonne, point par point, les états relevés par la première sonde ; sans l'expert neuf, chaque variante retrouve l'état du sommeil précédent ; la première veille est identique dans les cinq variantes.

Précision au test à la fin du bras (S3) ; moyenne des cinq graines [minimum-maximum] ; hasard à 0,25.

| Variante | Tâche 0 | Tâche 1 | Tâche 2 | Tâche 3 | Moyenne des quatre |
|---|---|---|---|---|---|
| `lineaire` | 0,256 [0,20-0,30] | 0,240 [0,21-0,26] | 0,292 [0,23-0,35] | 0,681 [0,55-0,92] | 0,367 [0,33-0,45] |
| `lineaire_garde` | 0,611 [0,42-0,85] | 0,365 [0,23-0,53] | 0,669 [0,59-0,84] | 0,777 [0,66-0,95] | 0,605 [0,48-0,79] |
| `relu` | 0,266 [0,26-0,28] | 0,258 [0,24-0,28] | 0,315 [0,29-0,34] | 0,708 [0,42-0,97] | 0,387 [0,31-0,45] |
| `relu_garde` | 0,813 [0,74-0,86] | 0,469 [0,22-0,74] | 0,752 [0,52-0,92] | 0,765 [0,59-0,99] | 0,700 [0,55-0,88] |
| `routeur` | 0,901 [0,86-1,00] | 0,617 [0,26-1,00] | 0,727 [0,50-1,00] | 0,748 [0,64-0,96] | 0,748 [0,63-0,99] |

**Cinq prédictions avaient été écrites avant la lecture ; deux tiennent.**

| Prédiction | Mesure | Lecture |
|---|---|---|
| P1 : `relu` seul ne protège pas (moyenne des tâches 0 à 2 à moins de 0,10 de `lineaire`) | 0,280 contre 0,263 | tient |
| P2 : la garde suffit, même sur l'expert linéaire (tâche 0 à 0,80 au moins) | 0,611 ; une graine sur cinq atteint 0,80 | ne tient pas : elle protège en partie |
| P3 : le routeur protège (tâche 0 à 0,95 au moins ; tâches 1 et 2 à moins de 0,10 de leur valeur au sommeil qui les consolide) | tâche 0 à 0,901 ; tâche 1 de 0,619 à 0,617, tâche 2 inchangée à 0,727 | ne tient pas, à cause de la seule tâche 0 |
| P4 : ordre `routeur`, `relu_garde`, `lineaire_garde`, puis `relu` et `lineaire`, proches l'un de l'autre | 0,748 / 0,700 / 0,605 / 0,387 / 0,367 | tient en moyenne ; la graine 1002 inverse les deux premiers (0,626 contre 0,671) |
| P5 : la garde coûte à la tâche courante, davantage en linéaire | la tâche courante est plus haute avec la garde après les sommeils 2 et 3, plus basse après le premier | ne tient pas |

L'aveugle n'est pas parfait. Les prédictions ont été écrites pendant le calcul, le 25/12 à 22 h 13 UTC, avant l'ouverture du moindre fichier de cette seconde sonde ; elles s'appuient sur les constats de la première, faits sur les mêmes graines, et n'étaient pas scellées dans le dépôt. Une heure plus tard, une partie des journaux des graines 1000 et 1003 a été vue par erreur. Les prédictions n'ont pas été retouchées.

**Lecture : il faut une demande et un moyen.** La sonde relève, à la première couche, la force de ce que chaque expert écrit sur le jeton d'entité, rapportée à ce que le bloc reçoit. Les valeurs citées sont des moyennes des cinq graines.

- `relu` a le moyen de n'avoir aucun effet sur les anciens énoncés, mais rien ne le lui demande : ses experts écrivent partout avec la même force (de 2,1 à 3,3), et la variante oublie comme `lineaire`.
- `lineaire_garde` reçoit la demande sans avoir le moyen. Un expert linéaire de rang 16 peut difficilement n'avoir aucun effet sur les autres entités et en garder un sur les siennes : il écrit moins fort partout (0,718 / 0,891 / 0,715 / 0,719 pour l'expert 0 sur les quatre tâches). La protection est partielle.
- `relu_garde` a les deux. Chaque expert écrit nettement plus fort sur sa tâche que sur les trois autres : 0,784 contre 0,286 au plus pour l'expert 0, 0,867 contre 0,336 pour l'expert 1, 0,845 contre 0,342 pour l'expert 2. L'ordre est le même sur chacune des cinq graines.
- `routeur` est le plus sélectif : 3,315 sur sa tâche pour l'expert 0, et 0,165 au plus ailleurs. Là aussi, chaque expert suit cet ordre sur les cinq graines.

Le gel seul ne suffit donc pas, un expert plus souple non plus. Ce qui protège ici, c'est de demander quelque chose sur les entités des autres tâches, à un module capable de les distinguer. Sur la graine 1000, où les veilles réussissent, le routeur finit à 0,990 en moyenne des quatre tâches, contre 0,455 pour `lineaire`.

**Trois observations relevées après coup, sans prédiction.**

1. **La veille efface toujours ; c'est le sommeil qui rend, ou non.** À la fin de chaque veille, la précision moyenne des tâches déjà vues tombe entre 0,258 et 0,331 selon la veille et la variante, routeur compris, parce que l'adaptateur rapide agit partout. Après le troisième sommeil elles remontent à 0,748 avec le routeur, 0,678 avec `relu_garde`, 0,548 avec `lineaire_garde`, et restent à 0,263 dans `lineaire` et à 0,280 dans `relu`.
2. **La garde coûte à la transmission et rend service aux veilles suivantes.** Pendant le sommeil, la tâche courante perd davantage avec la garde (0,181 / 0,131 / 0,140 aux trois sommeils de `lineaire_garde`) que sans (0,087 / 0,085 / 0,033). Mais la veille 2 apprend mieux qu'avec `lineaire` sur les cinq graines (0,233 de plus en moyenne), et la veille 3 aussi (0,202 de plus) ; `relu_garde` gagne autant sur `lineaire` (0,223 et 0,200, cinq graines sur cinq), un peu moins sur `relu` (0,173 et 0,177, quatre graines sur cinq). C'est pourquoi P5 ne tient pas. Le routeur gagne moins sur `lineaire` (0,133 et 0,094, quatre graines sur cinq). La cause n'est pas mesurée.
3. **Le routeur perd la tâche 0 là où une porte fuit.** Sur quatre graines, la tâche 0 perd de 0,10 à 0,12 en un seul sommeil : 1003 et 1004 au premier, 1001 au deuxième, 1002 au troisième. C'est chaque fois le sommeil qui ajoute l'expert dont la porte reste la plus ouverte sur la tâche 0 (porte moyenne de 0,083 / 0,165 / 0,167 / 0,165 sur ces quatre graines, contre 0,030 au plus pour les deux autres experts sur cette même tâche). Sur la graine 1000, aucune porte ne dépasse 0,011 sur la tâche 0, qui reste à 1,000. La sonde ne relève que la porte moyenne : elle ne dit pas si la porte est entrouverte partout ou grande ouverte sur quelques entités.

### 11.4 Ce que ces sondes n'établissent pas

- **Aucun verdict.** Cinq graines pilotes, lues à plusieurs reprises, sans test statistique. Une prédiction qui tient ici est une piste pour un protocole, pas une hypothèse confirmée.
- **Rien sur la procédure du papier.** Il nomme un routeur (p. 7, 10, 22 et 25) sans en donner la formule. Le terme de garde, la porte par énoncé, leurs poids égaux à 1 et les 8 192 énoncés tirés sont des choix de la sonde. La forme de la porte a été changée une fois pendant les essais à blanc : avec un maximum dur, elle n'apprenait pas.
- **Un privilège du jouet.** Le vocabulaire est fermé et petit. Tirer des énoncés au hasard revient à revoir, sans étiquette, les entités des tâches passées, et même celles des tâches futures. Un modèle de langue n'a pas cette liste.
- **Un aiguillage facile.** Chaque tâche a ses propres entités : reconnaître un jeton suffit pour router. Avec des entités partagées entre tâches, la porte devrait lire l'énoncé, et rien ne dit qu'elle y arriverait.
- **Nombre de pas égal, calcul inégal.** Sur la graine 1000, la garde fait passer le sommeil de 779,1 à 1 318,1 secondes en linéaire, et de 698,0 à 1 467,9 avec ReLU.
- **Hors gabarit, tout reste faible.** Sur les formulations jamais vues, la meilleure moyenne sur une tâche à S3 est de 0,535 (`relu_garde`, tâche 3).
- **La première veille n'est pas réparée.** Elle reste à 0,652 en moyenne dans les cinq variantes, avec un minimum à 0,26 : aucune de ces variantes ne touche au défaut d'acquisition de la section 7.

### 11.5 Ce que cela change pour une v1.4

1. **Sans garde ni porte, rien dans le bras `sommeil` ne protège une ancienne tâche.** Le point 6 de la section 9 se précise : la perte du sommeil doit aussi porter sur les entités des autres tâches, ou une porte doit en écarter l'expert neuf.
2. **Un témoin devient indispensable : la porte sans le sommeil.** Un expert appris directement avec les étiquettes, puis gelé derrière sa porte, sans veille ni imitation. S'il garde les tables aussi bien, la protection vient de la porte, et le sommeil n'y est pour rien.
3. **Lire l'oubli à W*t* et à S*t*.** Pendant une veille, une tâche protégée s'effondre puis revient. Une lecture faite au mauvais moment conclurait l'inverse.
4. **Prévoir des tâches qui partagent leurs entités**, sinon l'aiguillage est donné d'avance.
5. **L'acquisition reste la première porte.** Tant que la première veille reste à 0,652 en moyenne, et à 0,26 sur une graine, la moyenne finale mesure surtout ce qui n'a pas été appris.

Une v1.4 resterait un nouveau protocole, scellé avant ses mesures, sur de nouvelles graines d'étude.

---

## Annexe A — Le calibrage nul de la v1.2 (2026-12-08)

Cette annexe publie la **passe de calibrage** du volet A, son résultat et son diagnostic. Le résultat est **nul** et il est publié tel quel : la porte de pré-entraînement de la section 6.3 du protocole a échoué sur la graine pilote, donc, par la règle écrite avant toute exécution, **le pilote est non interprétable et aucune graine d'étude n'a été jouée**.

### A.1 Ce qui a été exécuté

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

### A.2 Le résultat du calibrage

Grille de pré-entraînement de la section 6.3 — `P ∈ {400, 800, 1600}` pas, Adam `lr = 3e-3`, lot de 64 —, porte : validation **et** test de la tâche 0 `≥ 0,90`.

| Pas | Validation | Test |
|---|---|---|
| 400 | 0,236 | 0,243 |
| 800 | 0,253 | 0,264 |
| 1600 | 0,236 | 0,299 |

La chance vaut **0,25** (quatre options). Les trois paliers sont au niveau du hasard : le pré-entraînement n'apprend pas la tâche 0. La grille de veille et la grille de sommeil n'ont donc pas été parcourues, et l'exécuteur a refusé de poursuivre, comme la section 6.3 le prescrit.

**Aucune configuration n'est publiée, et c'est dit dans l'artefact.** Comme aucun palier n'a passé sa porte, aucune configuration n'a été retenue : `calibration.json` ne porte donc pas de bloc `config`, et une clé `config_absente` en donne le motif. Écrire la configuration par défaut aurait placé `steps_pre: 0` juste sous des mesures prises à 400, 800 et 1 600 pas, ce qu'un lecteur — ou un outil lisant `config` sans refuser — lirait comme « entraîné 0 pas ». Les pas réellement joués sont dans `paliers`, et nulle part ailleurs.

**Conséquence écrite d'avance** : « Si 1600 échoue, le pilote est non interprétable et le dit. » Aucune hypothèse H1 à H8 n'est testée, aucune porte G0, G1 ou G2 n'est évaluée : elles se mesurent sur les graines d'étude, qui n'ont pas été jouées.

### A.3 Le diagnostic, mesuré

Une porte qui échoue ne dit pas *pourquoi*. Quatre sondes de diagnostic ont donc été jouées **hors protocole** (elles ne sont pas des artefacts, ne portent aucune mesure publiée, et ne changent rien au document scellé). Leur objet est de distinguer trois causes possibles : la tâche, la perte, ou le budget.

**Traçabilité des sondes.** Aucune des quatre sondes n'a de commande ni de script conservé : elles ont été jouées hors protocole pendant la session de diagnostic. Leurs valeurs ne sont donc pas rejouables telles quelles et ne se citent pas comme des mesures publiées ; seule la conclusion qualitative ci-dessous est reprise, et les deux documents le disent.

**Sonde 1 — le modèle sait-il mémoriser ?** Un seul lot de 64 exemples (huit entités, un gabarit), 300 pas, `lr = 3e-3` : la perte passe de 10,79 à 0,003 et la précision du lot atteint 1,000 en 250 pas. Le modèle apprend parfaitement un petit ensemble ; l'obstacle n'est donc pas l'optimisation en soi.

**Sonde 2 — la difficulté est-elle la table d'entités ?** Tâche 0 entière (2 304 exemples, 48 entités, six gabarits), lot de 64, 6 000 pas : la précision d'apprentissage sur 512 exemples passe de 0,361 à 0,619, la validation de 0,229 à 0,292, le test de 0,257 à 0,281. Six mille pas — presque quatre fois le plus grand palier scellé — ne suffisent pas à sortir du voisinage du hasard.

**Sonde 3 — le gabarit unique et le lot.** Un seul gabarit (384 exemples, 48 entités) : au lot de 64, 2 000 pas donnent une précision d'apprentissage de 0,781 et une validation de 0,312 ; au lot de **128**, 500 pas suffisent à mémoriser l'ensemble (apprentissage 0,938 puis 1,000) mais la validation plafonne à **0,500** en 1 500 pas. Un `lr = 1e-2` au même lot est **pire** (apprentissage 0,503, validation instable) : le budget ne se récupère pas par le pas d'apprentissage.

**Sonde 4 — la perte de fin de séquence prend-elle le budget ?** La section 6.1 entraîne sur la lettre **et** le jeton de fin. Même réglage (tâche 0, lot 128), 1 500 pas, avec la seule perte de lettre : validation 0,247 / 0,236 / 0,285, contre 0,278 / 0,378 / 0,375 avec les deux termes. Retirer le terme de fin **n'aide pas** ; le budget n'est pas mangé par lui.

**Ce que ces quatre mesures disent ensemble.** Le sujet apprend par mémorisation locale (sonde 1), il mémorise les 384 exemples d'un gabarit (sonde 3) sans en généraliser la table (validation 0,50), et il reste au hasard sur la tâche entière même avec quatre fois le budget scellé (sonde 2). Le terme de fin de séquence n'est pas en cause (sonde 4). L'obstacle est donc **la capacité et le budget du sujet à apprendre une correspondance arbitraire de 48 entités**, c'est-à-dire le dimensionnement du sujet jouet lui-même, et non l'instrument, qui applique le protocole à la lettre.

**Une conséquence pour la suite, non mesurée et déclarée comme telle.** La porte G1 exige `≥ 0,90` de validation après **chaque** veille, sur des tâches de 24 entités apprises en `W ≤ 400` pas. Si la table de 48 entités ne s'apprend pas en 1 600 pas, il est peu probable qu'une table de 24 s'apprenne en 400 pas à partir d'une base au hasard. Ce n'est pas une mesure : c'est la raison pour laquelle étendre la seule grille de pré-entraînement ne suffirait pas.

### A.4 Ce qui n'a pas été fait, et pourquoi

- **Aucune graine d'étude n'a été jouée.** L'exécuteur refuse `study` sans configuration retenue, et la section 6.3 interdit d'ajouter une graine ou de recalibrer après lecture des résultats.
- **Aucun seuil, aucune porte, aucune hypothèse n'a été modifié après la mesure.** Les huit hypothèses, les trois portes et la règle tri-état restent ceux du document scellé.
- **Le protocole n'a pas été amendé dans ce cycle.** Une correction de dimensionnement décidée après avoir lu la graine pilote doit être calibrée avant d'être scellée : l'écrire et la sceller sans pouvoir la calibrer reproduirait l'échec sous un autre numéro de version.

### A.5 Proposition pour une v1.3, à calibrer avant tout scellement

Les sondes donnent trois leviers, par ordre de coût croissant. Aucun n'est appliqué ; chacun devrait passer par une v1.3 datée, une empreinte neuve, puis un **nouveau** calibrage sur la graine 1000 avant toute graine d'étude.

| Levier | Mesure qui le motive | Coût estimé |
|---|---|---|
| Lot de pré-entraînement porté de 64 à 128, grille de pas étendue (ordre de 8 000 à 16 000) | sonde 3 : à 384 exemples, le lot 128 mémorise en 500 pas quand le lot 64 n'y arrive pas en 2 000 ; sonde 2 : 6 000 pas au lot 64 restent au hasard | ≈ 0,19 s par pas mesuré, soit 25 à 50 min par base, à multiplier par le nombre de graines |
| Capacité du sujet augmentée (profondeur ou largeur ; à mesurer, pas à supposer) | sonde 3 : mémorisation parfaite d'un gabarit, généralisation plafonnée à 0,50 | non mesuré |
| Sujet rendu apprenable en quelques centaines de pas (moins d'entités à associer par tâche, ou correspondance structurée plutôt qu'arbitraire) | sondes 2 et 3 : c'est la table arbitraire qui coûte, pas la tâche elle-même | non mesuré ; change la portée du jouet et doit être écrit dans le protocole |

Le levier le moins coûteux est le premier ; il ne touche ni les hypothèses, ni les portes, ni les seuils, ni les onze bras. Si le lot 128 et un budget décuplé ne suffisent pas à faire passer la porte de pré-entraînement, le troisième levier devient le seul honnête, et il faudra alors écrire que le jouet mesure la consolidation d'une correspondance **structurée**, pas d'une table arbitraire.

### A.6 Détails d'instrument publiés

Trois choix d'instrument, faits avant la mesure et publiés ici :

- **Précision** = argument maximum parmi les quatre lettres, à la position du dernier jeton d'énoncé (la réponse est un jeton unique).
- **Tirage initial commun** : tous les bras d'une graine partagent le tirage initial de leurs adaptateurs (`graine/commun`), pour que la première veille soit identique d'un bras à l'autre ; seul l'entraînement de veille diffère ensuite.
- **Témoin `controle_permute`** : ses exemples sont **retirés sous la clé permutée**, et non relabellisés. Une ligne d'options tirée contre la vraie correspondance n'offre pas toujours la valeur apprise, donc relabelliser ne suffit pas à « apprendre sous la permutation » comme la section 5 le demande. La porte G2 (ii) se notant avec la vraie correspondance, l'instrument relève en plus `test_id_vraie` et `val_vraie` pour ce seul bras.
- **Lecture tri-état** du rapport (`sleep_weights_report.py`), écrite avant toute graine d'étude : CONFIRMÉ si la moyenne atteint le seuil dans le sens prédit **et** si les cinq graines suivent ; INFIRMÉ si les portes passent et que le critère n'est pas rempli ; NON-INTERPRÉTABLE sur porte échouée. Les critères de **tolérance** (H2 a, H8) se lisent par graine — « les cinq graines satisfont le critère » —, une direction de signe n'y ayant pas de sens.

### A.7 Non-claims

- Cette annexe ne dit **rien** des mécanismes de Sleep, de dreaming ou de Knowledge Seeding du papier. Elle publie qu'un jouet de 99 584 paramètres (83 200 de base, 4 096 d'adaptateur rapide, 12 288 d'experts) n'apprend pas sa propre tâche d'acquisition dans le budget scellé.
- Aucun modèle pré-entraîné n'a été utilisé : la base est entraînée par le pilote, sur des tâches synthétiques.
- Les sondes du § A.3 ne sont pas des artefacts : elles n'ont pas de fichier de résultat dans le dépôt, et aucune de leurs valeurs ne porte un verdict.

### A.8 Reprise

La reprise utile est un calibrage, pas une étude : v1.3 datée avec le levier choisi, empreinte neuve, `calibrate` sur la graine 1000, puis seulement les cinq graines d'étude. Le rapport (`sleep_weights_report.py`) et ses tests sont écrits et verts indépendamment de ce choix : ils ne dépendent que de la forme de `runs.json`.
