# HumorDetection — détection et typologie de l'humour par annotation multi-annotateurs (#20301)

Série sœur de [FallacyDetection](../FallacyDetection/README.md) : là où FallacyDetection construit un corpus de sophismes, HumorDetection construit un **corpus d'humour annoté** — et le typant, pas seulement en binaire. La série construit l'organe ; la strate ICT (famille ICT-35) le consomme ensuite, même schéma que FallacyDetection → `scripts/fallacy_detection/` → phases 3-5.

- **Issue parent** : [#20301](https://github.com/jsboige/CoursIA/issues/20301)
- **Étape 1 (livrée)** : comparatif des datasets publics d'humour, licences vérifiées à la source, recommandation ColBERT Humor — [commentaire du 11/10](https://github.com/jsboige/CoursIA/issues/20301#issuecomment-6103567187)
- **Note de conception acceptée** ([c.6109425309](https://github.com/jsboige/CoursIA/issues/20301#issuecomment-6109425309)) et **décisions du coordinateur** : nom `HumorDetection` ; kappa plancher 0,6 en *signal* (passe de désambiguïsation documentée, jamais de rejet) ; annotateur B d'une autre famille que Qwen, via claudish, nommé et versionné au rapport ; échantillon borné + manifeste.

## Comment lire ce README — un texte est-il drôle, et par quel procédé ?

Un classement binaire suffit pour comparer deux détecteurs sur la question « le texte est-il annoté comme humoristique ? ». Pour distinguer un jeu de mots d’une ironie ou d’un décalage de situation, il faut une seconde annotation. Deux lecteurs peuvent s’accorder sur la présence d’humour tout en donnant des descriptions différentes du procédé.

Dans [l’introduction](Humor-01-humor-intro-Python.ipynb), une heuristique de ponctuation retrouve six des dix étiquettes des exemples construits. L’exercice qui reprend les étiquettes de référence atteint dix sur dix. Ce second calcul permet de vérifier le décompte. Pour évaluer un détecteur, il faut lui soumettre des textes dont la réponse n’est pas donnée à la fonction.

## Porte de succès déclarée

Le protocole d'annotation multi-annotateurs produit un corpus dont **l'accord inter-annotateurs** (kappa de Cohen et accord brut, global et par forme) et le **taux de reclassage aller-retour** sont **mesurés et committés**, par forme (pun / sociale / topical) et global.

## Notebooks de la série

| # | Notebook | Rôle | Statut |
|---|---|---|---|
| 01 | [Humor-01-humor-intro-Python.ipynb](Humor-01-humor-intro-Python.ipynb) | Terrain : détection binaire contre typologie mécanique ; le problème ColBERT posé sur exemples étiquetés ; exercices (binaire vs forme, compter les formes, choisir le pilote) | livré |
| 02 | `02_humor_datasets_landscape.ipynb` | Paysage en accès réel : ColBERT Humor retenu, HAHA 2021 en évaluation externe, Jester en source d'intensité ; re-vérification des licences au geste ; écart EN/FR chiffré | à venir |
| 03 | `03_typology_articulation.ipynb` | Les deux couches typologiques : table de correspondance feuille Argumentum → forme dominante, axe polarité croisé | à venir |
| 04 | `04_controlled_corpus_pairs.ipynb` | Corpus contrôlé et paires minimales du banc 18c — lecture de l'API `humor_pairs` actuelle, bascule vers `humour_banc.organ` à la livraison T7' ([#20316](https://github.com/jsboige/CoursIA/issues/20316)) | à venir |
| 05 | `05_multiannotator_protocol.ipynb` | Le protocole : deux annotateurs LLM de familles distinctes, accord mesuré, reclassage aller-retour à majorité | carnet à venir ; pilotes de 10 et 500 items disponibles |
| 06 | `06_teacher_dataset_builder.ipynb` | Tranche A cartésienne (Scénarii × taxonomie humour, équilibrage α, splits étanches, manifeste SHA) puis tranche B enseignant | à venir |

## Approfondissements — lire les essais d’annotation déjà disponibles

Les carnets annoncés dans le tableau et les rapports d’expérience ont des statuts différents. On peut déjà examiner l’accord des deux familles de modèles sur les textes échantillonnés dans le corpus ColBERT. Ce dernier renseigne la classe binaire. Les catégories de forme que proposent les modèles n’y disposent pas d’une référence humaine équivalente.

| Relevé | Ce qu’on y apprend |
|---|---|
| [Premier lot de dix](../../../scripts/results/humor-20301-pilot-10.json) | Le coefficient κ de 0,667 résume l’accord corrigé du hasard. Ce relevé ne donne pas les votes par texte. |
| [Lot de cinq cents](../../../scripts/results/humor-20301-pilot-500.json) | Recalculez κ à partir du tableau croisé. Sur 456 paires de forme exploitables, κ vaut 0,337. Il dépasse le 95ᵉ percentile du témoin aléatoire, 0,060, tout en restant sous le seuil retenu de 0,6. |

Pour interpréter l’écart, relevez d’abord les réponses non exploitables. Comparez ensuite les confusions entre catégories, puis l’intensité attribuée par chaque modèle. Deux modèles peuvent donner la même étiquette pour la même mauvaise raison. L’accord mesure leur cohérence mutuelle et laisse ouverte la validation par des lecteurs.

## Chaîne des phases

| Phase | Livrable | Statut |
|---|---|---|
| Étape 1 — Comparatif datasets | commentaire #20301 (7 candidats, licences vérifiées à la source) | livrée |
| Étape 2 — Note de conception | c.6109425309 + 4 décisions coordinateur | livrée |
| Étape 2 — Série : README + carnet 01 | ce dépôt | livrée |
| Étape 2 — Carnets 02-03 | paysage + articulation typologique | à venir |
| Étape 2 — Carnets 04-06 + `scripts/humor_detection/` | corpus contrôlé, protocole, builder | carnets à venir ; pilote d’annotation livré ([10 items](../../../scripts/results/humor-20301-pilot-10.json), [500 items](../../../scripts/results/humor-20301-pilot-500.json)) |
| Étape 3 — Consommation ICT-35 | la strate ICT consomme l'organe | gate sur l'étape 2 |

## Données

- **ColBERT Humor** (200 000 textes courts EN, granularité binaire, **contrôles non-humoristiques intégrés**) : licence MIT vérifiée à la source à l'étape 1 — **re-vérifiée au geste de téléchargement**, et la publication (Moradnejad et al.) est **archivée au gisement bibliographique avant tout téléchargement**, chemin cité au manifeste ([bibliography-hygiene](../../../.claude/rules/bibliography-hygiene.md)).
- **Aucun corpus au dépôt** avant ces préconditions. Ensuite : échantillon borné + manifeste (SHA, provenance, licence, date, compteurs) ; corpus complet hors dépôt (règle 512 Ko).
- Le volet **FR** vient du protocole enseignant (scénarii Argumentum FR), pas d'un dataset externe ; le carnet 02 à venir prévoit de chiffrer l’écart EN/FR.
