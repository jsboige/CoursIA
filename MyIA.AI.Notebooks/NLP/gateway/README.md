# Kernel Gateway — Décodage de Viterbi et algorithme de l’avant pour un modèle de Markov caché

[↑ Traitement du langage](../README.md) · [Modèles de Markov cachés en Python](../03-HMM-Viterbi.ipynb) · [Version C#](../03-HMM-Viterbi-CSharp.ipynb)

Le carnet de service reprend le [décodage de Viterbi et l’algorithme de l’avant](../03-HMM-Viterbi.ipynb) pour un modèle de Markov caché (HMM). À partir d’observations, vous calculez le chemin d’états le plus plausible et le poids total des observations, puis vous apprenez à interpréter ces deux scores. Le calcul Python fonctionne sans serveur. La [route REST](#démarrage) déclarée dans le carnet a renvoyé un message de mode lors de l’essai sous Kernel Gateway 3.0.1.

Une promenade, un passage au magasin, du ménage. Vous connaissez les activités de trois journées, mais vous n'avez pas vu le ciel. Dans le carnet, la suite de temps qui explique le mieux ces observations est **soleil, soleil, pluie**. Seriez-vous prêt à parier qu'elle est plus probable que toutes les autres réunies ?

Le même problème se pose lorsqu'il faut retrouver une suite de catégories grammaticales à partir des mots d'une phrase. Une étiquette plausible aujourd'hui change les chances de celle qui suit. Pour juger de la solidité de votre lecture, il vous faut à la fois un chemin et une mesure du poids de ses concurrents.

## Comment lire ce README — Découverte

Le carnet pédagogique n’est pas modifié. Il enseigne le raisonnement probabiliste dans le temps. Le carnet de service permet de réutiliser ses algorithmes sur un modèle et des observations de votre choix.

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture). Commencez par les deux scores du carnet. Si vous connaissez les probabilités conditionnelles, [refaites le calcul avec deux nouvelles distributions d'émission](#poids-du-chemin-gagnant). Pour utiliser le code, l'[exemple Python](#installation--pratique) fonctionne sans serveur.

## Parcours principal — Licence

| # | Notebook | Ce qu'on y apprend | Public | Pour approfondir |
|---|---|---|---|---|
| 01 | [Décoder trois journées d'observations](hmm-viterbi-service.ipynb) | Reconstruire les états cachés, comparer deux façons de compter les chemins et reconnaître un modèle mal formé. | Licence, probabilités et Python | [Interpréter les scores](#des-poids-aux-probabilités) |

Au premier jour, on dispose d'un poids pour chaque état possible du ciel. Pour avancer d'un jour, il faut tenir compte de la transition depuis la veille et de la compatibilité de l'activité observée avec le temps du jour.

Pour chaque état d'arrivée, **Viterbi** garde la meilleure provenance et en mémorise la trace. Au dernier jour, il peut remonter jusqu'au premier. L'**algorithme de l'avant** additionne au contraire les contributions de toutes les provenances. Dans le [module Python](hmm_viterbi_core.py), les deux calculs travaillent en logarithmes naturels pour éviter que les produits de nombreux petits nombres ne deviennent indiscernables de zéro.

## Approfondissements — Licence avancée

### Des poids aux probabilités

Dans la sortie enregistrée, `best_path` vaut `["EnSoleil", "EnSoleil", "Pluie"]`. Le logarithme du poids de ce chemin (`best_path_log_prob`) vaut environ −3,8553. Celui du poids total des observations (`observation_log_prob`) vaut −2,9004. La somme inclut le chemin gagnant, ce qui explique pourquoi le second score est supérieur ou égal au premier.

Avant de parler de probabilités, additionnez les poids d'émission de chaque état dans le carnet. Pour `EnSoleil`, on obtient 0,7 + 0,4 + 0,1 = **1,2**. Pour `Pluie`, la somme vaut **1,1**. Le calcul accepte ces poids. Les noms des deux champs en `log_prob` ne suffisent donc pas à leur donner une interprétation probabiliste.

### Poids du chemin gagnant

L'expérience ci-dessous conserve les observations, la distribution initiale et les transitions du carnet. Elle remplace les émissions par deux distributions de somme 1. Le chemin gagnant reste le même. Les scores passent à −4,2971 et −3,3259.

Le premier est maintenant le logarithme de la probabilité **conjointe** du chemin et des observations. Le second correspond aux observations seules. Soustraire le second au premier puis prendre l'exponentielle revient à diviser les deux probabilités. **Sachant les trois activités, le meilleur chemin ne rassemble qu'environ 37,9 % de la probabilité.** Les sept autres chemins se partagent le reste.

## Contrat

La route `POST /nlp/viterbi` attend un objet JSON. L’exemple ci-dessous reprend exactement les poids du carnet. Pour un modèle dont les émissions sont normalisées, utilisez [le second exemple](#calculer-sans-serveur).

```json
{
  "states":       ["EnSoleil", "Pluie"],
  "observations": ["promenade", "magasin", "nettoyage"],
  "pi":           [0.6, 0.4],
  "A":            [[0.7, 0.3], [0.4, 0.6]],
  "B":            {"EnSoleil": {"promenade": 0.7, "magasin": 0.4, "nettoyage": 0.1},
                   "Pluie":    {"promenade": 0.1, "magasin": 0.4, "nettoyage": 0.6}}
}
```

### Vérifier le modèle

| Champ | Convention |
|---|---|
| `states` et `observations` | Deux listes non vides. Les états ont des noms distincts. L'ordre des observations est chronologique. |
| `pi` | Un poids non négatif par état, dans l'ordre de `states`. Le module vérifie la somme à 10⁻⁶ près. |
| `A` | Matrice carrée de poids non négatifs. La ligne désigne l'état de départ, la colonne celui d'arrivée. |
| `B` | Pour chaque état, `B[etat][symbole]` donne le poids d’émission du symbole observé. Il doit être non négatif. Dans un modèle normalisé, il représente la probabilité de ce symbole sachant l’état. |

Le module laisse à l’appelant le contrôle de la somme des lignes de `A` et de `B`. Avant de prendre les logarithmes, il ramène tout poids inférieur à 10⁻⁹ à ce seuil, y compris les zéros et les émissions inconnues. Ce lissage peut donc redonner du poids à un chemin que le modèle excluait. Vérifiez aussi `n_states` et `n_observations` dans la réponse pour retrouver les dimensions de l'expérience.

### Résultat du décodage

Le contrat prévoit HTTP 200 avec un objet JSON. La sortie ci-dessous est celle du module Python sur les poids du carnet.

```json
{
  "status": "ok",
  "best_path": ["EnSoleil", "EnSoleil", "Pluie"],
  "best_path_log_prob": -3.855264671609537,
  "observation_log_prob": -2.900422093749666,
  "n_states": 2,
  "n_observations": 3
}
```

- `best_path` donne la suite d’états qui maximise le poids conjoint du chemin et des observations.
- `best_path_log_prob` est le logarithme naturel de ce poids maximal.
- `observation_log_prob` est le logarithme naturel de la somme des poids de tous les chemins. Pour un modèle probabiliste normalisé dont le lissage ne modifie aucun poids, c’est le logarithme de la vraisemblance des observations, `log P(observations | modèle)`.

Pour les erreurs de validation traitées, comme une clé manquante, des longueurs incompatibles ou un poids négatif, le calcul renvoie sans exception un objet de la forme `{"status": "invalid", "error": "motif du refus"}`. Un symbole absent de `B[état]` reçoit le poids plancher `EPS = 1e-9`.

La garantie vaut pour les erreurs que `run()` intercepte. Dans le modèle à deux états, remplacez `pi` par `[0.6, 0.4, 0.0]` en Python. Vous obtenez `status: invalid`. Avec `[10**400, 0]`, le contrôle de la somme tente de convertir un entier trop grand en nombre flottant et laisse remonter une `OverflowError`.

## Fichiers

| Fichier | Rôle |
|---|---|
| [`hmm_viterbi_core.py`](hmm_viterbi_core.py) | Cœur du service : Viterbi et algorithme de l’avant en logarithmes, validation du modèle, `run()`. Testable hors noyau. |
| [`hmm-viterbi-service.ipynb`](hmm-viterbi-service.ipynb) | Carnet de service : cellule d’entrée `# POST /nlp/viterbi`, chargement dans le noyau du serveur. |
| [`test_hmm_viterbi_core.py`](test_hmm_viterbi_core.py) | 18 tests du cœur (contrat ok / invalid, déterminisme, plancher de lissage, majoration avant ≥ Viterbi). |
| [`requirements.txt`](requirements.txt) | `jupyter_kernel_gateway`. |

## Installation — Pratique

### Calculer sans serveur

Depuis `MyIA.AI.Notebooks/NLP/gateway`, enregistrez le modèle suivant dans `meteo.json`. Le module de calcul utilise la bibliothèque standard de Python.

```json
{
  "states": ["EnSoleil", "Pluie"],
  "observations": ["promenade", "magasin", "nettoyage"],
  "pi": [0.6, 0.4],
  "A": [[0.7, 0.3], [0.4, 0.6]],
  "B": {
    "EnSoleil": {"promenade": 0.6, "magasin": 0.3, "nettoyage": 0.1},
    "Pluie": {"promenade": 0.1, "magasin": 0.3, "nettoyage": 0.6}
  }
}
```

```python
import json
import math
from pathlib import Path
from hmm_viterbi_core import run

modele = json.loads(Path("meteo.json").read_text(encoding="utf-8"))
resultat = run(modele)
if resultat["status"] == "ok":
    ecart = resultat["best_path_log_prob"] - resultat["observation_log_prob"]
    print(resultat["best_path"], f"{math.exp(ecart):.1%}")
else:
    print(resultat["error"])
print(run({**modele, "pi": [0.6, 0.4, 0.0]}))
```

Le dernier appel demande une troisième probabilité initiale pour deux états. Il reproduit le refus du carnet, `{"status":"invalid","error":"pi: liste de 2 probabilites attendue"}`.

### Préparer les tests et le serveur

Les [tests du calcul](test_hmm_viterbi_core.py) s'exécutent en dehors du noyau. Pour essayer également la route, installez les [dépendances du serveur](requirements.txt) et un noyau `python3` dans le même environnement.

```bash
python -m pip install pytest ipykernel -r requirements.txt
python -m pytest -q test_hmm_viterbi_core.py
```

### Démarrage

Ouvrez un terminal dans le dossier du carnet. La cellule de préparation charge `hmm_viterbi_core.py` par chemin relatif. Pour examiner les démonstrations hors serveur, le carnet s’exécute aussi avec Papermill ou `jupyter nbconvert --execute`. Quand le paquet manque, la cellule intercepte l’échec du chargement de `HTTPRequest`. Le module `kernel_gateway` n’est alors pas importé et le carnet passe en mode démonstration.

```bash
python -m kernel_gateway \
  --KernelGatewayApp.api=kernel_gateway.notebook_http \
  --KernelGatewayApp.seed_uri=hmm-viterbi-service.ipynb \
  --KernelGatewayApp.ip=127.0.0.1 --KernelGatewayApp.port=8991 \
  --JupyterWebsocketPersonality.list_kernels=True
```

Dans un second terminal ouvert sur ce dossier, envoyez le même fichier.

```bash
curl -i -H 'Content-Type: application/json' --data-binary @meteo.json \
  http://127.0.0.1:8991/nlp/viterbi
```

**Limite de la route sous Kernel Gateway 3.0.1.** La cellule `# POST /nlp/viterbi` définit `http_server` puis imprime son mode d'exécution. Lors de l'essai, HTTP 200 s'accompagne du texte `Mode gateway : non (demo hors gateway)`. La cellule n'a pas transmis le modèle à `run()`. Utilisez l'appel Python ci-dessus pour obtenir les scores.

## Exemples mesurés

Les sorties du 24 novembre 2026 proviennent de l’appel direct à `run()` dans les cellules de démonstration exécutées par Papermill avec le noyau `python3`. Elles ne constituent pas une preuve d’exécution HTTP. Pour comparer ce calcul et le transport HTTP, envoyez à la route les poids du carnet. Ils diffèrent des distributions normalisées du fichier `meteo.json` utilisé plus haut.

```bash
curl -s -X POST http://localhost:8991/nlp/viterbi \
  -H "Content-Type: application/json" \
  -d '{
    "states": ["EnSoleil", "Pluie"],
    "observations": ["promenade", "magasin", "nettoyage"],
    "pi": [0.6, 0.4],
    "A": [[0.7, 0.3], [0.4, 0.6]],
    "B": {"EnSoleil": {"promenade": 0.7, "magasin": 0.4, "nettoyage": 0.1},
          "Pluie": {"promenade": 0.1, "magasin": 0.4, "nettoyage": 0.6}}
  }'
```

Résultat du module Python pour les poids du carnet

```json
{
  "status": "ok",
  "best_path": ["EnSoleil", "EnSoleil", "Pluie"],
  "best_path_log_prob": -3.855264671609537,
  "observation_log_prob": -2.900422093749666,
  "n_states": 2,
  "n_observations": 3
}
```

Refus du module pour une liste `pi` de trois valeurs avec deux états

```json
{"status": "invalid", "error": "pi: liste de 2 probabilites attendue"}
```

## Tests

Les 18 tests du module Python passent. Ils portent notamment sur les modèles acceptés et refusés, le déterminisme, le plancher des poids et la comparaison des scores de Viterbi et de l’avant. Ils s’exécutent indépendamment de la route HTTP.

Les tests chargent le code par chemin avec `importlib` et `Path(__file__)`. Dans la suite partagée `scripts-tests.yml`, pytest utilise le mode `--import-mode importlib` indiqué par `pytest.ini`. Le dossier du test n’est alors pas ajouté à `sys.path`, d’où l’intérêt de ce chargement explicite.

Depuis la racine du dépôt, les fichiers de test se lancent aussi avec la commande suivante.

```bash
pytest MyIA.AI.Notebooks/NLP/gateway/test_hmm_viterbi_core.py -v
```

## Verdict SOTA

Le verdict d’origine concerne les deux algorithmes du module Python.

> **SOTA-OK.** Le service expose le decodage Viterbi / avant du carnet phare —
> l'**organe natif** de la serie NLP pour cet algorithme (construit a la main dans le
> carnet, ch. 14 AIMA). La reprise est **auto-contenue et fidele** au carnet : meme
> algorithme, en **espace des logarithmes** pour la stabilite numerique (un symbole
> inconnu est plafonne a `EPS`, jamais `log(0) = -inf`).
>
> Copie pedagogique declaree : le carnet **enseigne precisement** l'algorithme que le
> service expose, il n'y a pas d'outil externe que le service pretendrait utiliser sans
> le faire. `hmmlearn` existe comme alternative externe, mais le point d'un service de
> cette serie pedagogique est d'exposer l'**implementation de reference du carnet**,
> pas de la deleger a une bibliotheque.

Dans le code, `EPS` est précisément un **plancher**. Le calcul de `log(max(p, EPS))` préserve les poids supérieurs au seuil et remonte les poids plus petits à ce seuil. La comparaison des scores reste valable pour les poids non normalisés du carnet. Leur interprétation probabiliste demande les vérifications du contrat.

## Notes

- **Échelle des scores.** Les deux logarithmes sont naturels. Avec des distributions valides, le logarithme d’une probabilité ne dépasse pas zéro. Avec des poids libres, il faut vérifier leur normalisation avant toute interprétation probabiliste.
- **Majoration.** Le test dédié vérifie `observation_log_prob >= best_path_log_prob`, puisque la somme prend en compte le chemin choisi par Viterbi.
- **Mono-kernel.** Une feuille = un kernel. Le serveur de l’exemple utilise un seul noyau pour `POST /nlp/viterbi` sur le port 8991. Le verdict sur les algorithmes porte sur les calculs locaux.

## Pour aller plus loin — Introduire une activité inconnue

Ajoutez une activité inconnue au milieu de la séquence. Le plancher lui donne le même poids dans chaque état. Le chemin retrouvé pour les journées voisines reste-t-il identique ? Comparez avec la suppression pure et simple de cette journée, qui change aussi le nombre de transitions.

## Ressources

- [La construction du modèle caché](../03-HMM-Viterbi.ipynb) détaille les récurrences reprises dans le module de service.
- [Mode HTTP de Kernel Gateway](https://jupyter-kernel-gateway.readthedocs.io/en/latest/http-mode.html) pour le traitement des cellules annotées.

La feuille fait partie du chantier [AIMA-Gateway #19571](https://github.com/jsboige/CoursIA/issues/19571). Ce premier volet consacré au raisonnement probabiliste dans le temps (AIMA, chapitre 14) ajoute un carnet de service indépendant du carnet de cours, sur le modèle des pilotes [GameTheory](../../GameTheory/gateway/README.md), [Probas/Infer](../../Probas/Infer/gateway/README.md) et [Z3-API](../../SymbolicAI/SMT/Z3-API/gateway/README.md).
