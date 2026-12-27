# Détection de sophismes hors invite : exemples de la taxonomie

Le modèle choisit entre les sept familles de la taxonomie et « Aucun sophisme ».
Les exemples ne figurent pas dans l'invite (« hors invite »). Ce sont des illustrations
de concepts connus : aucune hypothèse de distribution n'est testée ici.

- modèle demandé : `qwen3.6-35b-a3b` (défaut des scripts voisins)
- poids déclarés pour ce nom : `GuilhermeCBR/Muse-Glimmer-1.5-30B-INT4-vLLM@27363bc1cb8edc7c5d9714588c00487a20b4c7c3` (champ `root` de `/v1/models`)
- alias déclarés sur cette racine : muse-glimmer-15-30b, qwen3.6-35b-a3b, qwen4-35b-a3b, swift-1.5-27b ; alias renvoyés : qwen4-35b-a3b
- température 0, désactivation de réflexion demandée mais non garantie, graine 42 ; mesure du 2026-12-25
- appels : 2910/2910 répondus, 0 manquants, 0 réponses illisibles

## Rappel et signalement, à lire ensemble

Les exemples de la taxonomie sont étiquetés comme sophismes : leur rappel seul ne prouve rien.
La colonne de droite mesure les signalements sur le bras étiqueté négatif.
Le bras négatif rejette le sophisme cible selon un vote du modèle ; l'absence de tout sophisme et son attribution ne sont pas vérifiées. Fausse alarme et accuracy équilibrée sont conditionnelles à cette étiquette.

| Langue | Rappel, exemples de la taxonomie | Signalement, bras négatif apparié |
|---|---|---|
| FR | 0.609 [0.584 ; 0.635] (n = 1400) | 0.164 [0.073 ; 0.273] (n = 55) |
| EN | 0.591 [0.565 ; 0.619] (n = 1400) | aucun bras négatif apparié en anglais |

Intervalles : bootstrap percentile à 95 %, 2000 tirages. Références de détection :
répondre toujours « sophisme » donne 1,000 / 1,000 ; tirer au hasard parmi les huit
options donne 0,875 / 0,875.

## Lot apparié FR (55/55 paires)

Même scénario et même locuteur, bras étiquetés positif et négatif.

| Mesure | Valeur |
|---|---|
| Rappel, bras étiqueté positif | 0.818 [0.709 ; 0.909] |
| Signalement, bras étiqueté négatif | 0.164 [0.073 ; 0.273] |
| Famille exacte, bras étiqueté positif | 0.273 [0.164 ; 0.382] |
| Rappel moins signalement négatif (bootstrap apparié) | 0.655 [0.491 ; 0.800] |
| Accuracy équilibrée conditionnelle (hasard 0,500) | 0.827 |
| Paires discordantes (positif seul / négatif seul) | 39 / 3 |
| McNemar exact, p | 5.6e-09 |

## Famille exacte sur les exemples de la taxonomie

| Langue | Famille exacte | Macro-F1 (bootstrap stratifié) | Majoritaire : accuracy / macro-F1 | Hasard : accuracy / macro-F1 |
|---|---|---|---|---|
| FR | 0.199 [0.178 ; 0.219] | 0.232 [0.205 ; 0.259] | 0.299 / 0.066 | 0.125 / 0.121 |
| EN | 0.153 [0.134 ; 0.172] | 0.178 [0.153 ; 0.203] | 0.299 / 0.066 | 0.125 / 0.121 |

## Par famille, FR

| Famille | n mesuré / attendu | Rappel de détection | Famille exacte |
|---|---:|---|---|
| Tricherie | 393 / 393 | 0.471 [0.420 ; 0.522] | 0.018 [0.008 ; 0.033] |
| Erreur de raisonnement | 101 / 101 | 0.842 [0.762 ; 0.911] | 0.604 [0.515 ; 0.693] |
| Influence | 419 / 419 | 0.465 [0.418 ; 0.513] | 0.284 [0.243 ; 0.325] |
| Insuffisance | 173 / 173 | 0.908 [0.861 ; 0.948] | 0.191 [0.133 ; 0.254] |
| Erreur mathématique | 101 / 101 | 0.812 [0.733 ; 0.881] | 0.079 [0.030 ; 0.139] |
| Abus de langage | 88 / 88 | 0.523 [0.420 ; 0.625] | 0.170 [0.091 ; 0.250] |
| Obstruction | 125 / 125 | 0.824 [0.760 ; 0.888] | 0.280 [0.200 ; 0.360] |

## Par famille, EN

| Famille | n mesuré / attendu | Rappel de détection | Famille exacte |
|---|---:|---|---|
| Tricherie | 393 / 393 | 0.494 [0.443 ; 0.542] | 0.015 [0.005 ; 0.028] |
| Erreur de raisonnement | 101 / 101 | 0.851 [0.782 ; 0.911] | 0.683 [0.594 ; 0.772] |
| Influence | 419 / 419 | 0.413 [0.365 ; 0.463] | 0.198 [0.162 ; 0.236] |
| Insuffisance | 173 / 173 | 0.902 [0.855 ; 0.948] | 0.116 [0.069 ; 0.162] |
| Erreur mathématique | 101 / 101 | 0.832 [0.752 ; 0.901] | 0.089 [0.040 ; 0.149] |
| Abus de langage | 88 / 88 | 0.489 [0.386 ; 0.591] | 0.148 [0.080 ; 0.227] |
| Obstruction | 125 / 125 | 0.736 [0.656 ; 0.816] | 0.112 [0.056 ; 0.168] |

## Recouvrement avec le corpus maître

`example_overlap` : 0 exemple(s) sur 2800 retrouvé(s) dans les 280 textes du corpus maître (FR 0, EN 0). Langues du corpus : fr.
Méthode : exemple entier en sous-chaîne d'un texte du corpus (NFKC, casse, espaces). Elle ne détecte pas une paraphrase.

## Limites

- L'identité repose sur les métadonnées déclarées par le serveur : elle ne vérifie pas
  indépendamment les poids chargés, ni un changement temporaire entre les contrôles.
- Aucun verdict BEATS : le rappel seul ne discrimine pas, et la mesure n'a ni référence
  apprise sur le même corpus ni réplication.
- Le rappel des exemples et le signalement du bras négatif viennent de deux genres de
  textes différents ; la comparaison à genre constant est celle du lot apparié.
- Le lot apparié a été généré et filtré par le modèle enseignant du dépôt (bras positif
  reconnu à l'aller-retour, bras négatif retenu si la cible n'est pas reclassée) :
  aucun contrôle indépendant n'établit l'absence d'autres sophismes ou leur auteur.
- Les textes négatifs suivent une consigne unique (défense loyale, limites reconnues) : un
  indice de style peut suffire à les reconnaître.
- FR : 42 texte(s) portés par plusieurs familles (87 exemples) ; un classifieur qui ne voit que le texte plafonne à 0.968.
- EN : 21 texte(s) portés par plusieurs familles (44 exemples) ; un classifieur qui ne voit que le texte plafonne à 0.984.

## Rejeu

Le rapport JSON voisin porte une prédiction par item (`predictions`, un caractère, dans
l'ordre des fichiers sources) et les empreintes SHA-256 des trois entrées (fins de ligne
LF). Les réponses brutes restent dans un checkpoint hors dépôt.
