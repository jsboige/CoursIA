# Détection de sophismes hors invite : exemples de la taxonomie

Le modèle choisit entre les sept familles de la taxonomie et « Aucun sophisme ».
Les exemples ne figurent pas dans l'invite (« hors invite »). Ce sont des illustrations
de concepts connus : aucune hypothèse de distribution n'est testée ici.

- modèle demandé : `qwen3.6-35b-a3b` (défaut des scripts voisins)
- poids déclarés pour ce nom : `GuilhermeCBR/Muse-Glimmer-1.5-30B-INT4-vLLM@27363bc1cb8edc7c5d9714588c00487a20b4c7c3` (champ `root` de `/v1/models`)
- alias déclarés sur cette racine : muse-glimmer-15-30b, qwen3.6-35b-a3b, qwen4-35b-a3b, swift-1.5-27b ; alias renvoyés : qwen4-35b-a3b
- variante d'invite : `titles`
- température 0, désactivation de réflexion demandée mais non garantie, graine 42 ; mesure du 2026-12-29
- appels : 2910/2910 répondus, 0 manquants, 0 réponses illisibles

## Rappel et signalement, à lire ensemble

Le signalement est la part des exemples où le modèle nomme une famille ; ce n'est pas
le rappel du modèle seul. Les tableaux par profondeur vont du plus général au plus spécifique ;
ils publient côte à côte famille exacte stricte et famille exacte acceptant toute famille
portée par le même texte. La colonne de droite mesure les signalements sur le bras étiqueté négatif.
Le bras négatif rejette le sophisme cible selon un vote du modèle ; l'absence de tout sophisme et son attribution ne sont pas vérifiées. Fausse alarme et accuracy équilibrée sont conditionnelles à cette étiquette.

| Langue | Rappel, exemples de la taxonomie | Signalement, bras négatif apparié |
|---|---|---|
| FR | 0.611 [0.586 ; 0.636] (n = 1400) | 0.182 [0.091 ; 0.291] (n = 55) |
| EN | 0.599 [0.573 ; 0.625] (n = 1400) | aucun bras négatif apparié en anglais |

Intervalles : bootstrap percentile à 95 %, 2000 tirages. Références de détection :
répondre toujours « sophisme » donne 1,000 / 1,000 ; tirer au hasard parmi les huit
options donne 0,875 / 0,875.

## Lot apparié FR (55/55 paires)

Même scénario et même locuteur, bras étiquetés positif et négatif.

| Mesure | Valeur |
|---|---|
| Rappel, bras étiqueté positif | 0.836 [0.745 ; 0.927] |
| Signalement, bras étiqueté négatif | 0.182 [0.091 ; 0.291] |
| Famille exacte, bras étiqueté positif | 0.309 [0.200 ; 0.436] |
| Rappel moins signalement négatif (bootstrap apparié) | 0.655 [0.491 ; 0.800] |
| Accuracy équilibrée conditionnelle (hasard 0,500) | 0.827 |
| Paires discordantes (positif seul / négatif seul) | 40 / 4 |
| McNemar exact, p | 1.7e-08 |

## Famille exacte sur les exemples de la taxonomie

| Langue | Famille exacte | Macro-F1 (bootstrap stratifié) | Majoritaire : accuracy / macro-F1 | Hasard : accuracy / macro-F1 |
|---|---|---|---|---|

### Par profondeur, FR

| Profondeur | n | Signalement | Famille exacte (stricte) | Famille exacte (texte partagé) |
|---:|---:|---|---|---|
| 2 | 21 | 0.714 [0.524 ; 0.905] | 0.190 [0.048 ; 0.381] | 0.190 [0.048 ; 0.381] |
| 3 | 63 | 0.825 [0.730 ; 0.921] | 0.254 [0.159 ; 0.365] | 0.254 [0.159 ; 0.365] |
| 4 | 249 | 0.719 [0.663 ; 0.775] | 0.229 [0.177 ; 0.285] | 0.245 [0.193 ; 0.301] |
| 5 | 464 | 0.711 [0.670 ; 0.754] | 0.216 [0.179 ; 0.252] | 0.237 [0.198 ; 0.274] |
| 6 | 294 | 0.548 [0.490 ; 0.605] | 0.201 [0.153 ; 0.248] | 0.204 [0.156 ; 0.252] |
| 7 | 218 | 0.385 [0.326 ; 0.445] | 0.142 [0.101 ; 0.188] | 0.142 [0.101 ; 0.188] |
| 8 | 79 | 0.418 [0.316 ; 0.532] | 0.076 [0.025 ; 0.139] | 0.076 [0.025 ; 0.139] |
| 9 | 11 | 0.182 [0.000 ; 0.455] | 0.000 [0.000 ; 0.000] (Wilson [0.000 ; 0.259]) | 0.000 [0.000 ; 0.000] (Wilson [0.000 ; 0.259]) |
| 10 | 1 | 0.000 [0.000 ; 0.000] (Wilson [0.000 ; 0.793]) | 0.000 [0.000 ; 0.000] (Wilson [0.000 ; 0.793]) | 0.000 [0.000 ; 0.000] (Wilson [0.000 ; 0.793]) |
| FR | 0.195 [0.175 ; 0.216] | 0.227 [0.200 ; 0.253] | 0.299 / 0.066 | 0.125 / 0.121 |

### Par profondeur, EN

| Profondeur | n | Signalement | Famille exacte (stricte) | Famille exacte (texte partagé) |
|---:|---:|---|---|---|
| 2 | 21 | 0.762 [0.571 ; 0.905] | 0.190 [0.048 ; 0.381] | 0.190 [0.048 ; 0.381] |
| 3 | 63 | 0.810 [0.714 ; 0.905] | 0.286 [0.175 ; 0.397] | 0.286 [0.175 ; 0.397] |
| 4 | 249 | 0.743 [0.687 ; 0.795] | 0.229 [0.181 ; 0.277] | 0.237 [0.185 ; 0.285] |
| 5 | 464 | 0.666 [0.623 ; 0.709] | 0.162 [0.127 ; 0.196] | 0.168 [0.134 ; 0.205] |
| 6 | 294 | 0.561 [0.503 ; 0.619] | 0.160 [0.119 ; 0.204] | 0.160 [0.119 ; 0.204] |
| 7 | 218 | 0.353 [0.294 ; 0.417] | 0.073 [0.041 ; 0.110] | 0.073 [0.041 ; 0.110] |
| 8 | 79 | 0.430 [0.329 ; 0.532] | 0.025 [0.000 ; 0.063] | 0.038 [0.000 ; 0.089] |
| 9 | 11 | 0.182 [0.000 ; 0.455] | 0.000 [0.000 ; 0.000] (Wilson [0.000 ; 0.259]) | 0.000 [0.000 ; 0.000] (Wilson [0.000 ; 0.259]) |
| 10 | 1 | 0.000 [0.000 ; 0.000] (Wilson [0.000 ; 0.793]) | 0.000 [0.000 ; 0.000] (Wilson [0.000 ; 0.793]) | 0.000 [0.000 ; 0.000] (Wilson [0.000 ; 0.793]) |
| EN | 0.156 [0.137 ; 0.176] | 0.175 [0.150 ; 0.200] | 0.299 / 0.066 | 0.125 / 0.121 |

## Par famille, FR

| Famille | n mesuré / attendu | Rappel de détection | Famille exacte |
|---|---:|---|---|
| Tricherie | 393 / 393 | 0.476 [0.425 ; 0.527] | 0.028 [0.013 ; 0.046] |
| Erreur de raisonnement | 101 / 101 | 0.842 [0.762 ; 0.911] | 0.604 [0.505 ; 0.693] |
| Influence | 419 / 419 | 0.458 [0.408 ; 0.506] | 0.270 [0.229 ; 0.313] |
| Insuffisance | 173 / 173 | 0.913 [0.867 ; 0.954] | 0.185 [0.127 ; 0.243] |
| Erreur mathématique | 101 / 101 | 0.851 [0.782 ; 0.921] | 0.069 [0.030 ; 0.119] |
| Abus de langage | 88 / 88 | 0.534 [0.432 ; 0.636] | 0.170 [0.091 ; 0.250] |
| Obstruction | 125 / 125 | 0.808 [0.744 ; 0.872] | 0.272 [0.200 ; 0.352] |

## Par famille, EN

| Famille | n mesuré / attendu | Rappel de détection | Famille exacte |
|---|---:|---|---|
| Tricherie | 393 / 393 | 0.483 [0.433 ; 0.534] | 0.013 [0.003 ; 0.025] |
| Erreur de raisonnement | 101 / 101 | 0.891 [0.832 ; 0.950] | 0.683 [0.594 ; 0.772] |
| Influence | 419 / 419 | 0.432 [0.384 ; 0.482] | 0.220 [0.184 ; 0.260] |
| Insuffisance | 173 / 173 | 0.896 [0.844 ; 0.942] | 0.110 [0.064 ; 0.156] |
| Erreur mathématique | 101 / 101 | 0.822 [0.743 ; 0.891] | 0.079 [0.030 ; 0.139] |
| Abus de langage | 88 / 88 | 0.489 [0.386 ; 0.591] | 0.114 [0.045 ; 0.182] |
| Obstruction | 125 / 125 | 0.776 [0.704 ; 0.848] | 0.128 [0.072 ; 0.192] |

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
