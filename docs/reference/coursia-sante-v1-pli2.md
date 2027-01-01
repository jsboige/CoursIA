# Origami Santé — pli 2 : coût de gouvernance (protocole v1)

Issue : [#32605](https://github.com/jsboige/CoursIA/issues/32605) (EPIC Origami Santé).
Pli 1 (« trajectoires de 50 issues ») livré le 18/12/2026 par la lane
`mcode-cloud-192:CoursIA`, sans fichier du dépôt. Ce document est le pli 2.
Organe : [`scripts/ci/sante_v1_capture.py`](../../scripts/ci/sante_v1_capture.py),
tests : [`scripts/tests/test_sante_v1_capture.py`](../../scripts/tests/test_sante_v1_capture.py)
(13 tests, `--self-test` vert). Capture du 30/12/2026, bornes UTC incluses.

## 1. Protocole v1 (figé avant lecture des résultats)

- **Fenêtres de création** : 1–7 septembre, 19–25 octobre, 1–7 décembre 2026.
- **Listes** : issues fermées et issues ouvertes de chaque fenêtre.
- **Classification du titre** : minuscules, accents supprimés, premier motif
  correspondant, dans cet ordre : Portages (`rust|jumeau|portage|parite|twin`),
  Gouvernance (`\bci\b|harnais|guard|workflow|ratchet|coordination|lane|picker|preflight|garde|outillage|script`),
  Consolidation (`consolid|renomm|deplac|migration|restruct|doublon|redress|reorganis|reclasse|navigation|scission|decoup`),
  Recherche (`lean|preuve|theoreme|prover|ict|experience|recherche|backtest|ablation|benchmark`),
  Création pédagogique (`creat|nouveau|nouvelle|ajout|accretion|capstone|extension|enrich|conception`).
  Hors motif compté séparément, jamais tiré.
- **Échantillon** : 3 / 3 / 4 par famille et par période, par SHA-256 croissant
  de `coursia-sante-v1:N` ; complément depuis la même famille, toutes périodes,
  si un quota est court.
- **Vérification aveugle** : catégorie réelle depuis le besoin initial,
  titres masqués.
- **Cas historiques hors échantillon** : #17066, #11044, #32290, #32232.

## 2. Dérive des listes entre le pli 1 et le pli 2

| Fenêtre | Fermées pli 1 (18/12) | Fermées pli 2 (30/12) | Ouvertes pli 1 | Ouvertes pli 2 |
|---|---|---|---|---|
| 1–7 sept. | 370 | 373 | 15 | 12 |
| 19–25 oct. | 337 | 341 | 10 | 6 |
| 1–7 déc. | 354 | 434 | 123 | 43 |
| **Total** | **1 061** | **1 148** | **148** | **61** |

La fenêtre de décembre est la plus mobile : +80 fermées, −80 ouvertes en douze
jours. Les comptes par famille (capture du 30/12) :

| Fenêtre | Portages | Gouvernance | Consolidation | Recherche | Création pédagogique | Hors motif |
|---|---|---|---|---|---|---|
| 1–7 sept. (fermées) | 9 | 78 | 10 | 46 | 9 | 221 |
| 19–25 oct. (fermées) | 10 | 83 | 18 | 54 | 3 | 173 |
| 1–7 déc. (fermées) | 158 | 69 | 19 | 29 | 12 | 147 |
| 1–7 sept. (ouvertes) | 0 | 2 | 1 | 1 | 1 | 7 |
| 19–25 oct. (ouvertes) | 1 | 2 | 0 | 0 | 1 | 2 |
| 1–7 déc. (ouvertes) | 12 | 6 | 4 | 3 | 2 | 16 |

Portages passe de 9–10 à 158 en décembre (migration des séries) ; la catégorie
Gouvernance est la plus dense en septembre/octobre. Les deux fenêtres anciennes
ont presque tout fermé ; la fenêtre de décembre porte encore 43 ouvertes.

## 3. Échantillon

50 issues, 10 par famille, 0 complément (chaque quota de fenêtre était
remplissable). Répartition : 15 en septembre, 15 en octobre, 20 en décembre
(quotas 3/3/4). L'organe exclut les numéros déjà tirés avant de remplir un
quota, puis remplit depuis toutes les fenêtres en excluant l'ensemble déjà
pris ; un premier jet qui tirait le complément avant d'enregistrer le quota
produisait des doublons (9 uniques sur 10 mesurés, corrigé et testé).

## 4. Mesures par famille (issues fermées de l'échantillon)

Médianes sur 10 issues par famille. Proxies : `delai_total` = création →
fermeture ; `derive_fermeture` = dernier geste avant fermeture → fermeture ;
`inactivite` = somme des écarts > 24 h entre gestes consécutifs (gestes bornés
à la fermeture : les commentaires postérieurs à la fermeture sont comptés à
part — 6 issues en ont, dont #14167 et #14032, dont les premières mesures
donnaient une dérive négative et une inactivité supérieure au délai) ;
`reprises` = tranches d'activité − 1 ; couverture = issue avec commentaire,
PR référencée ou marqueur DELIVERED. Les PRs référencées ne comptent que les
renvois venus d'une PR : GitHub range sous le même événement les renvois venus
d'une autre issue, soit ici 187 des 495 renvois de l'échantillon.

| Famille | Délai médian (h) | Étendue (h) | Dérive médiane (h) | Inactivité médiane (h) | Reprises médianes | Commentaires médians | PRs référencées médianes | Couverture | Fermées *completed* |
|---|---|---|---|---|---|---|---|---|---|
| Portages | 84,6 | 1 022,4 | 2,6 | 70,6 | 1,5 | 3,0 | 3,5 | 10/10 | 10/10 |
| Gouvernance | 167,9 | 839,1 | 0,0 | 104,3 | 1,0 | 3,5 | 2,5 | 10/10 | 10/10 |
| Consolidation | 256,6 | 863,1 | 0,0 | 237,7 | 3,5 | 10,0 | 3,5 | 10/10 | 10/10 |
| Recherche | 269,1 | 411,2 | 0,0 | 243,7 | 2,0 | 5,5 | 3,0 | 10/10 | 10/10 |
| Création pédagogique | 121,6 | 342,6 | 0,0 | 74,5 | 1,0 | 2,0 | 2,0 | 10/10 | 10/10 |

Médiane des commentaires de bot (login contenant `[bot]`, `github-actions`,
`clusterManager-Myia`, `Hermes`) : **0,0 dans les cinq familles**. La trace
est générée par les agents, pas par les bots.

## 5. Décomposition fond / reprise / maintenance / attente

Décomposition par proxies, non additive aux médianes :

- **Attente** (inactivité > 24 h) : le poste dominant partout. Médiane de
  70,6 h (Portages) à 243,7 h (Recherche). Le délai total est donc largement
  du temps où rien ne se passe, pas du temps de travail.
- **Dérive de fermeture** : médiane 0,0 h dans quatre familles sur cinq
  (2,6 h pour Portages). La fermeture suit le dernier geste ; ce n'est pas un
  poste de coût mesurable.
- **Reprises** (tranches d'activité − 1) : Consolidation 3,5 et Recherche 2,0
  contre 1,0 pour Gouvernance et Création pédagogique. La Consolidation est
  le chantier qui repart le plus souvent.
- **Fond et maintenance** : non séparables par ces proxies. Le délai moins
  l'inactivité et la dérive borne le temps d'activité, sans dire ce qui relève
  du fond et ce qui relève de la maintenance ; le nombre de PRs référencées
  (médiane 3,5 pour Consolidation et Portages, 2,0 pour Création pédagogique)
  est un indicateur de surface, pas une preuve de maintenance.

**Temps humain contre délai GitHub** : le temps humain n'est pas observé par
GitHub (aucun horodatage de travail humain dans les métadonnées). Ce qui est
mesuré, c'est du délai de paroi dominé par l'inactivité. Aucune affirmation
causale entre règles de gouvernance et délais n'est soutenue par ces données ;
elles décrivent où le temps passe, pas ce qui le cause.

**Dispersion** : l'étendue est maximale pour Portages (1 022,4 h) alors que
leur médiane est la plus faible (84,6 h) — quelques portages longs dominent la
queue. Recherche et Création pédagogique ont les étendues les plus resserrées
(411,2 h et 342,6 h).

## 6. Vérification aveugle

50 issues lues sans titre (bodies tronqués à 1 800 caractères, trois passes
indépendantes) : **35/50 accord** (70 %) avec la classification par titre, soit
15 divergences. Le pli 1 mesurait 19/50 divergences ; la baisse est réelle
mais le taux reste d'un cas sur trois.

Les 15 divergences (titre → aveugle) :

| # | Titre | Aveugle | Motif du titre |
|---|---|---|---|
| 14167 | Consolidation | Gouvernance | `renommage` |
| 14436 | Création pédagogique | Gouvernance | `enrichissement` |
| 14004 | Portages | Création pédagogique | `Rust` (dans « SANS Rust ») |
| 14191 | Recherche | Création pédagogique | `lean` |
| 14503 | Recherche | Gouvernance | `ict` |
| 22377 | Consolidation | Recherche | `consolidation` |
| 21759 | Création pédagogique | Recherche | `creation` |
| 21433 | Création pédagogique | Gouvernance | `ajoutée` |
| 21925 | Recherche | Création pédagogique | `ict` |
| 30213 | Création pédagogique | Gouvernance | `ajouté` |
| 30515 | Création pédagogique | Recherche | `nouveau` |
| 30376 | Création pédagogique | Consolidation | `capstone` |
| 29843 | Recherche | Création pédagogique | `Lean` |
| 29826 | Recherche | Création pédagogique | `Lean` |
| 30854 | Recherche | Gouvernance | `ICT-38` |

Dans tous les cas, le motif du titre est présent mais le besoin initial est
autre : le classifieur mesure l'ambiguïté titre/besoin, pas un défaut de
l'appariement. **Démonstration de préservation** : une variante v2 qui ancre
les motifs sur les frontières de mots (`\b`) donne 32/50 au lieu de 35/50 —
cinq appariements utiles deviennent Hors motif (#14300, #14503, #21972,
#21417, #21925). Simplifier le classifieur dégrade donc la mesure ; le
protocole v1 est conservé tel quel.

## 7. Cas historiques hors échantillon

| # | État | Délai (h) | Dérive (h) | Inactivité (h) | Reprises | Commentaires | PRs (mergées) | DELIVERED |
|---|---|---|---|---|---|---|---|---|
| 17066 | fermée *completed* | 33,9 | 17,5 | 0,0 | 0 | 42 | 84 (80) | — |
| 11044 | ouverte, réouverte | — | — | 2 938,6 | 16 | 152 | 90 (87) | 8 |
| 32290 | fermée *completed* | 174,7 | 0,0 | 131,6 | 2 | 7 | 3 (3) | — |
| 32232 | fermée *completed* | 115,8 | 0,0 | 83,9 | 1 | 5 | 1 (1) | — |

#17066 est un contre-exemple à « plus de commentaires = plus de lenteur » :
42 commentaires, 84 PRs référencées, délai total de 33,9 h, aucune inactivité
> 24 h. #11044 est l'inverse : réouverte, 16 reprises, 2 938,6 h d'inactivité
cumulée. #32290 et #32232 sont des cas ordinaires, proches des médianes.

## 8. Comparaison (a) — les ouvertes

Douze cas, un par cellule famille × fenêtre, premier cas par clé de tirage,
sans imputation des cellules vides (septembre/Portages, octobre/Consolidation,
octobre/Recherche). Âges au 30/12/2026 16:30 UTC :

| # | Fenêtre | Famille | Âge (h) | Commentaires |
|---|---|---|---|---|
| 14407 | 1–7 sept. | Consolidation | 2 847 | 71 |
| 14525 | 1–7 sept. | Création pédagogique | 2 826 | 31 |
| 14623 | 1–7 sept. | Gouvernance | 2 810 | 90 |
| 13962 | 1–7 sept. | Recherche | 2 892 | 100 |
| 21490 | 19–25 oct. | Création pédagogique | 1 723 | 58 |
| 22209 | 19–25 oct. | Gouvernance | 1 633 | 51 |
| 22267 | 19–25 oct. | Portages | 1 625 | 46 |
| 31021 | 1–7 déc. | Consolidation | 557 | 11 |
| 30148 | 1–7 déc. | Création pédagogique | 650 | 18 |
| 30384 | 1–7 déc. | Gouvernance | 629 | 19 |
| 30244 | 1–7 déc. | Portages | 642 | 27 |
| 30657 | 1–7 déc. | Recherche | 600 | 31 |

Les ouvertes de septembre portent 31 à 100 commentaires : ce sont des EPICs
vifs, pas des oublis. La médiane de délai des fermées ne s'applique pas aux
ouvertes (biais de survie : les fermées sont par construction terminées).

## 9. Comparaison (b) et simplification proposée

La comparaison des règles de gouvernance sur les mêmes entrées, sans désactiver
la protection, n'a pas été exécutée : elle exige de rejouer les gardes sur un
corpus figé, ce que ni l'organe ni ce pli ne font. Elle est reportée, pas
démontrée.

Ce que les mesures autorisent de dire :

- **Aucune simplification du classifieur** : la variante v2 à frontières de
  mots perd 3 accords nets sur 50 (32 contre 35), dont cinq appariements utiles
  passent en Hors motif. La conservation est la proposition.
- **Aucune protection n'est mesurée comme coûteuse** : la médiane de dérive de
  fermeture est 0,0 h dans quatre familles, et la médiane de commentaires de
  bot est 0,0 partout. Les postes de coût observables sont l'inactivité et les
  reprises, pas les mécanismes de fermeture ni le bruit de bots.
- Une simplification future viserait donc l'attente (reprises de Consolidation,
  3,5 en médiane) plutôt que les gardes ; elle reste à démontrer sur entrées
  figées avant d'être proposée.

## 10. Limites

- Proxies par écarts > 24 h : un écart de 23 h et un écart de 30 h ne sont pas
  distingués en nature ; l'inactivité est un seuil, pas une mesure fine.
- Temps humain non observé ; aucun résultat causal.
- Trajectoires calculées sur les fermées de l'échantillon uniquement.
- Classification par titre : 30 % de divergences avec la lecture aveugle ;
  les familles sont donc des familles de titres, pas des familles de besoins.
- Capture instantanée (30/12/2026) ; la fenêtre de décembre continue de
  bouger (cf. §2).
