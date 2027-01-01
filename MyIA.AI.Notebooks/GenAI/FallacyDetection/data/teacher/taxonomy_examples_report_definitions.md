# Détection de sophismes hors invite : exemples de la taxonomie

Le modèle choisit entre les sept familles de la taxonomie et « Aucun sophisme ».
Les exemples ne figurent pas dans l'invite (« hors invite »). Ce sont des illustrations
de concepts connus : aucune hypothèse de distribution n'est testée ici.

- modèle demandé : `qwen3.6-35b-a3b` (défaut des scripts voisins)
- poids déclarés pour ce nom : `GuilhermeCBR/Muse-Glimmer-1.5-30B-INT4-vLLM@27363bc1cb8edc7c5d9714588c00487a20b4c7c3` (champ `root` de `/v1/models`)
- alias déclarés sur cette racine : muse-glimmer-15-30b, qwen3.6-35b-a3b, qwen4-35b-a3b, swift-1.5-27b ; alias renvoyés : qwen4-35b-a3b
- variante d'invite : `definitions`
- température 0, désactivation de réflexion demandée mais non garantie, graine 42 ; mesure du 2026-12-28, 2026-12-29
- appels : 2910/2910 répondus, 0 manquants, 0 réponses illisibles

## Rappel et signalement, à lire ensemble

Le signalement est la part des exemples où le modèle nomme une famille ; ce n'est pas
le rappel du modèle seul. Les tableaux par profondeur vont du plus général au plus spécifique ;
ils publient côte à côte famille exacte stricte et famille exacte acceptant toute famille
portée par le même texte. La colonne de droite mesure les signalements sur le bras étiqueté négatif.
Le bras négatif rejette le sophisme cible selon un vote du modèle ; l'absence de tout sophisme et son attribution ne sont pas vérifiées. Fausse alarme et accuracy équilibrée sont conditionnelles à cette étiquette.

| Langue | Rappel, exemples de la taxonomie | Signalement, bras négatif apparié |
|---|---|---|
| FR | 0.603 [0.576 ; 0.629] (n = 1400) | 0.164 [0.073 ; 0.273] (n = 55) |
| EN | 0.583 [0.557 ; 0.609] (n = 1400) | aucun bras négatif apparié en anglais |

Intervalles : bootstrap percentile à 95 %, 2000 tirages. Références de détection :
répondre toujours « sophisme » donne 1,000 / 1,000 ; tirer au hasard parmi les huit
options donne 0,875 / 0,875.

## Lot apparié FR (55/55 paires)

Même scénario et même locuteur, bras étiquetés positif et négatif.

| Mesure | Valeur |
|---|---|
| Rappel, bras étiqueté positif | 0.782 [0.673 ; 0.891] |
| Signalement, bras étiqueté négatif | 0.164 [0.073 ; 0.273] |
| Famille exacte, bras étiqueté positif | 0.291 [0.182 ; 0.418] |
| Rappel moins signalement négatif (bootstrap apparié) | 0.618 [0.455 ; 0.764] |
| Accuracy équilibrée conditionnelle (hasard 0,500) | 0.809 |
| Paires discordantes (positif seul / négatif seul) | 37 / 3 |
| McNemar exact, p | 1.9e-08 |

## Famille exacte sur les exemples de la taxonomie

| Langue | Famille exacte | Macro-F1 (bootstrap stratifié) | Majoritaire : accuracy / macro-F1 | Hasard : accuracy / macro-F1 |
|---|---|---|---|---|

### Par profondeur, FR

| Profondeur | n | Signalement | Famille exacte (stricte) | Famille exacte (texte partagé) |
|---:|---:|---|---|---|
| 2 | 21 | 0.810 [0.667 ; 0.952] | 0.333 [0.143 ; 0.524] | 0.333 [0.143 ; 0.524] |
| 3 | 63 | 0.857 [0.762 ; 0.937] | 0.333 [0.222 ; 0.444] | 0.333 [0.222 ; 0.444] |
| 4 | 249 | 0.739 [0.683 ; 0.791] | 0.309 [0.249 ; 0.365] | 0.313 [0.253 ; 0.369] |
| 5 | 464 | 0.677 [0.636 ; 0.720] | 0.244 [0.207 ; 0.282] | 0.267 [0.228 ; 0.308] |
| 6 | 294 | 0.575 [0.520 ; 0.629] | 0.214 [0.167 ; 0.262] | 0.218 [0.170 ; 0.269] |
| 7 | 218 | 0.367 [0.307 ; 0.431] | 0.133 [0.092 ; 0.179] | 0.133 [0.092 ; 0.179] |
| 8 | 79 | 0.329 [0.228 ; 0.430] | 0.038 [0.000 ; 0.089] | 0.038 [0.000 ; 0.089] |
| 9 | 11 | 0.000 [0.000 ; 0.000] (Wilson [0.000 ; 0.259]) | 0.000 [0.000 ; 0.000] (Wilson [0.000 ; 0.259]) | 0.000 [0.000 ; 0.000] (Wilson [0.000 ; 0.259]) |
| 10 | 1 | 0.000 [0.000 ; 0.000] (Wilson [0.000 ; 0.793]) | 0.000 [0.000 ; 0.000] (Wilson [0.000 ; 0.793]) | 0.000 [0.000 ; 0.000] (Wilson [0.000 ; 0.793]) |
| FR | 0.224 [0.202 ; 0.246] | 0.262 [0.233 ; 0.289] | 0.299 / 0.066 | 0.125 / 0.121 |

### Par profondeur, EN

| Profondeur | n | Signalement | Famille exacte (stricte) | Famille exacte (texte partagé) |
|---:|---:|---|---|---|
| 2 | 21 | 0.762 [0.571 ; 0.905] | 0.381 [0.190 ; 0.619] | 0.381 [0.190 ; 0.619] |
| 3 | 63 | 0.683 [0.571 ; 0.794] | 0.254 [0.159 ; 0.365] | 0.254 [0.159 ; 0.365] |
| 4 | 249 | 0.687 [0.627 ; 0.743] | 0.225 [0.173 ; 0.277] | 0.229 [0.173 ; 0.281] |
| 5 | 464 | 0.668 [0.625 ; 0.713] | 0.188 [0.153 ; 0.222] | 0.198 [0.164 ; 0.235] |
| 6 | 294 | 0.565 [0.507 ; 0.622] | 0.180 [0.139 ; 0.228] | 0.184 [0.143 ; 0.231] |
| 7 | 218 | 0.344 [0.284 ; 0.408] | 0.101 [0.064 ; 0.142] | 0.101 [0.064 ; 0.142] |
| 8 | 79 | 0.418 [0.316 ; 0.532] | 0.051 [0.013 ; 0.101] | 0.051 [0.013 ; 0.101] |
| 9 | 11 | 0.182 [0.000 ; 0.455] | 0.000 [0.000 ; 0.000] (Wilson [0.000 ; 0.259]) | 0.000 [0.000 ; 0.000] (Wilson [0.000 ; 0.259]) |
| 10 | 1 | 0.000 [0.000 ; 0.000] (Wilson [0.000 ; 0.793]) | 0.000 [0.000 ; 0.000] (Wilson [0.000 ; 0.793]) | 0.000 [0.000 ; 0.000] (Wilson [0.000 ; 0.793]) |
| EN | 0.176 [0.156 ; 0.196] | 0.205 [0.179 ; 0.231] | 0.299 / 0.066 | 0.125 / 0.121 |

## Par famille, FR

| Famille | n mesuré / attendu | Rappel de détection | Famille exacte |
|---|---:|---|---|
| Tricherie | 393 / 393 | 0.435 [0.387 ; 0.483] | 0.033 [0.018 ; 0.051] |
| Erreur de raisonnement | 101 / 101 | 0.842 [0.772 ; 0.911] | 0.505 [0.406 ; 0.604] |
| Influence | 419 / 419 | 0.475 [0.427 ; 0.525] | 0.263 [0.222 ; 0.303] |
| Insuffisance | 173 / 173 | 0.896 [0.850 ; 0.942] | 0.509 [0.434 ; 0.578] |
| Erreur mathématique | 101 / 101 | 0.861 [0.792 ; 0.931] | 0.119 [0.059 ; 0.188] |
| Abus de langage | 88 / 88 | 0.511 [0.409 ; 0.614] | 0.170 [0.091 ; 0.250] |
| Obstruction | 125 / 125 | 0.816 [0.752 ; 0.880] | 0.192 [0.128 ; 0.264] |

## Par famille, EN

| Famille | n mesuré / attendu | Rappel de détection | Famille exacte |
|---|---:|---|---|
| Tricherie | 393 / 393 | 0.453 [0.402 ; 0.501] | 0.023 [0.010 ; 0.041] |
| Erreur de raisonnement | 101 / 101 | 0.832 [0.752 ; 0.901] | 0.634 [0.535 ; 0.723] |
| Influence | 419 / 419 | 0.449 [0.399 ; 0.496] | 0.229 [0.191 ; 0.270] |
| Insuffisance | 173 / 173 | 0.838 [0.780 ; 0.890] | 0.202 [0.145 ; 0.260] |
| Erreur mathématique | 101 / 101 | 0.802 [0.723 ; 0.871] | 0.089 [0.040 ; 0.149] |
| Abus de langage | 88 / 88 | 0.489 [0.386 ; 0.591] | 0.102 [0.045 ; 0.170] |
| Obstruction | 125 / 125 | 0.776 [0.704 ; 0.848] | 0.192 [0.128 ; 0.264] |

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
