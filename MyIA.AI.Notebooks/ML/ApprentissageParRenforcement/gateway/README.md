# Kernel Gateway — Itération de la valeur et de la politique sur un processus de décision markovien

[↑ Apprentissage par renforcement](../README.md) · [Programmation dynamique en Python](../RL-05-MDP-Programmation-Dynamique-Q-Learning-Python.ipynb) · [Version C#](../RL-05-MDP-Programmation-Dynamique-Q-Learning-CSharp.ipynb)

Les deux carnets de service reprennent les algorithmes de programmation dynamique de [RL-05 — MDP, programmation dynamique et Q-learning](../RL-05-MDP-Programmation-Dynamique-Q-Learning-Python.ipynb). Ils calculent une politique à partir des états, des actions, des transitions et des récompenses d’un processus de décision markovien (MDP) connu. Vous pouvez comparer les résultats en Python sur une grille et examiner les deux routes REST déclarées dans les carnets. [L’essai HTTP](#démarrage) sous Kernel Gateway 3.0.1 a renvoyé un message de mode au lieu de la politique attendue.

| Service | Algorithme | Route POST déclarée | Mesure sur la grille 4 × 3 |
|---|---|---|---|
| Itération de la valeur | Balayages de Bellman | `/rl/mdp-value-iteration` | **19** balayages |
| Itération de la politique | Évaluation et amélioration gloutonne | `/rl/mdp-policy-iteration` | **4** cycles d’amélioration |

Sur ce MDP, les deux méthodes donnent la même politique et des valeurs proches à la tolérance numérique près. Un cycle d’amélioration peut demander plusieurs balayages d’évaluation. Les compteurs ne permettent donc pas de comparer directement le coût des méthodes.

Dans la case en haut à gauche, il faut partir vers l'est. En bas à droite, mieux vaut repartir vers l'ouest. Ces deux décisions se lisent dans la sortie du premier carnet. Quelle est la probabilité d’atteindre la case voisine quand on demande d’aller vers l’est ? On peut la lire directement dans la table des transitions.

Les deux carnets disposent du plan de la grille, des probabilités de déplacement et du coût de chaque pas. Le premier estime ce que vaut chaque position avant de choisir une direction. Le second commence par choisir une direction partout, puis cherche où il gagnerait à changer d'avis. **Ils finissent par donner les mêmes consignes**. Le premier compteur affiche 19, le second 4. Que vient-on de compter ?

## Comment lire ce README — Découverte

Pour apprendre la programmation dynamique, commencez par le cours RL-05. Ce dossier de service expose les deux algorithmes du cours dans des modules Python testables hors noyau, chacun associé à un point d’entrée `POST`.

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture). Suivez un déplacement sur la grille, puis comparez les compteurs. Si vous connaissez l'espérance et les boucles Python, [un exemple à deux états](#deux-états-pour-vérifier-le-calcul-à-la-main) permet de retrouver les valeurs sur papier. La dernière expérience sépare le calcul local du transport HTTP.

- **Pour préparer une requête**, consultez le [contrat](#contrat), le [démarrage](#démarrage) et les [exemples mesurés](#exemples-mesurés).
- **Pour lire les algorithmes**, ouvrez les deux modules Python et leurs tests dans [Fichiers](#fichiers). Ils s’exécutent indépendamment de Jupyter.
- **Pour comparer les méthodes**, ouvrez le second carnet. Il charge les deux modules sur la même grille, imprime les compteurs et vérifie que les politiques coïncident.

## Parcours principal — Licence

| # | Notebook | Ce qu'on y apprend | Public | Pour approfondir |
|---|---|---|---|---|
| 01 | [Itération de la valeur](mdp-value-iteration-service.ipynb) | Évaluer les conséquences de chaque direction, puis lire la politique gloutonne, la valeur approchée, le nombre de balayages et le témoin de convergence. Examiner le refus d’une transition invalide avec `status: invalid`, sans exception levée. | Licence, probabilités | [Lire la grille](#valeur-dun-pas-vers-lest) |
| 02 | [Itération de la politique](mdp-policy-iteration-service.ipynb) | Évaluer une politique fixée, l'améliorer et comparer les décisions aux résultats du premier calcul. Lire le nombre de cycles, le témoin de convergence et le message d’erreur du deuxième essai, renvoyé avec `status: invalid` sans exception levée. | Licence, programmation dynamique | [Interpréter les compteurs](#deux-critères-darrêt) |

### Valeur d'un pas vers l'est

Sur les douze cases de la grille, deux sont des obstacles. Après la cellule de préparation de l’un des deux carnets, regardez la transition depuis la case supérieure gauche.

```python
print(mdp["T"]["0,0"]["E"])  # {'0,1': 0.9, '0,0': 0.1}
```

Pourquoi **0,9** alors que le code attribue d’abord 0,8 au mouvement demandé ? Dans `build_gridworld()`, les deux déplacements de poids 0,1 se font sur le même axe que la commande. L’un va aussi vers l’est. L’autre va vers l’ouest et rencontre le bord. La case voisine reçoit donc 0,8 + 0,1 et l’agent reste sur place avec une probabilité de 0,1.

Le nom `perps` suggère deux déviations perpendiculaires. Avec cette autre règle, on obtiendrait 0,8 vers l’est, 0,1 vers le sud et 0,1 sur place à cause du mur au nord. Les deux carnets de service et les tests construisent la première variante. C’est elle qui donne les valeurs publiées ici.

Pour évaluer ce choix, on ajoute à la récompense immédiate moyenne la valeur attendue des destinations, multipliée par 0,9 pour tenir compte du délai. Répétez ce raisonnement pour les autres directions et gardez le meilleur résultat. C'est l'opération de Bellman que le premier carnet applique à tous les états à chaque balayage.

Dans la grille du carnet, un déplacement ordinaire coûte 0,04. Entrer dans une case terminale rapporte +1 ou −1. Une fois arrivé, on y reste sans nouvelle récompense. C'est pourquoi la valeur affichée **dans** la case gagnante `0,3` est nulle. L'action `N` qui y figure est le premier choix parmi des actions équivalentes. À la position de départ `0,0`, la valeur atteint environ 0,6726. En `2,3`, elle vaut environ 0,5547.

## Approfondissements — Licence avancée

### Deux critères d'arrêt

L'[itération de la valeur](mdp_value_iteration_core.py) mesure après chaque balayage la plus grande variation absolue d'une valeur. Elle s'arrête lorsque cette variation passe sous `theta`. La sortie de la grille indique `iterations = 19`.

L'[itération de la politique](mdp_policy_iteration_core.py) commence avec la première action de la liste dans chaque état. Pendant l'évaluation, elle garde ces choix fixes et peut balayer la grille plusieurs fois. Pendant l'amélioration, elle retient partout une action qui maximise le gain attendu. Le second carnet affiche `improvement_steps = 4`. Un cycle contient donc un travail variable. Pour comparer les coûts, il faudrait compter aussi les balayages internes.

Lisez toujours `converged`. Pour la politique, il faut que les actions soient stables **et** que l'évaluation ait atteint sa tolérance. Une réponse `"status":"ok"` peut contenir des valeurs encore provisoires.

## Contrat

Les deux routes attendent le même corps JSON. Le schéma ci-dessous indique l’imbrication des champs. Les points de suspension signalent les entrées à compléter. Le [modèle à deux états](#deux-états-pour-vérifier-le-calcul-à-la-main) est utilisable tel quel.

```json
{
  "states":  ["0,0", "0,3", "2,0", "2,3", "..."],
  "actions": ["N", "S", "E", "W"],
  "T":  {"0,0": {"N": {"0,0": 0.9, "1,0": 0.1}, "E": {"0,1": 0.9, "0,0": 0.1}, "...": {}}, "...": {}},
  "R":  {"0,0": {"N": -0.04, "E": -0.04, "...": 0.0}, "0,3": {"N": 0.0, "...": 0.0}},
  "gamma": 0.9,
  "theta": 1e-6,
  "max_iterations": 1000
}
```

### Fournir un processus de décision markovien complet

| Champ | Convention commune aux deux calculs |
|---|---|
| `states`, `actions` | Listes non vides de noms distincts. En cas d'égalité, l'ordre des actions départage les choix. |
| `T[s][a]` | Pour chaque paire `(s, a)`, `T[s][a][s']` donne la probabilité d’arriver dans l’état `s'` après avoir choisi l’action `a` dans l’état `s`. Les probabilités sont non négatives et leur somme sur les destinations connues doit valoir 1 à 10⁻⁶ près. |
| `R[s][a]` | Récompense immédiate moyenne pour la paire `(s, a)`. Elle doit être finie. Si la récompense dépend de l’arrivée, pondérez-la par les probabilités de transition avant l’appel. |
| `gamma`, `theta` | Facteur d’actualisation `0 <= gamma < 1`, par défaut 0,9. Seuil strictement positif, par défaut 10⁻⁶. |
| `max_iterations` | Donner un entier positif. Le plafond par défaut est de 1 000 balayages pour la valeur. Pour la politique, il est de 100 cycles et s'applique aussi aux balayages de chaque évaluation. |

Le résultat contient `n_states`, les choix dans `policy`, les estimations dans `value`, le compteur propre à la méthode et `converged`. Dans les deux carnets, la modification d'une ligne de transition dont la somme tombe à 0,6 produit `status: invalid` et un champ `error` qui désigne l'état `0,0` et l'action `N`.

Écrivez les noms d’états et d’actions comme des chaînes. Chaque paire doit fournir une distribution de transition complète sur ses destinations et une récompense. L’actualisation strictement inférieure à 1 garantit la convergence théorique de l’itération de la valeur. Le plafond de calcul peut toutefois interrompre l’algorithme avant le seuil. Fournissez un entier positif pour ce plafond. Les deux modules convertissent actuellement une valeur comme `1.5` en `1`.

### Résultat de l’itération de la valeur

Pour `POST /rl/mdp-value-iteration`, le contrat prévoit HTTP 200 et le résultat JSON du module. Voici la forme attendue, avec un extrait de la grille.

```json
{
  "status": "ok",
  "policy":  {"0,0": "E", "0,3": "N", "2,0": "N", "2,3": "W", "...": "..."},
  "value":   {"0,0": 0.6726, "0,3": 0.0, "2,0": 0.0, "2,3": 0.5547, "...": 0.0},
  "iterations": 19,
  "converged": true,
  "n_states": 10
}
```

- `policy` : action gloutonne par état pour la valeur calculée.
- `value` : approximation de la fonction de valeur optimale `V*(s)`.
- `iterations` : nombre d'itérations de Bellman effectuées.
- `converged` : `true` si le seuil `theta` est atteint, y compris à la dernière itération autorisée. Si `false`, le plafond a été atteint sans satisfaire ce critère.

### Résultat de l’itération de la politique

Pour `POST /rl/mdp-policy-iteration`, le contrat prévoit également HTTP 200. Le compteur change.

```json
{
  "status": "ok",
  "policy":  {"0,0": "E", "0,3": "N", "2,0": "N", "2,3": "W", "...": "..."},
  "value":   {"0,0": 0.6726, "0,3": 0.0, "2,0": 0.0, "2,3": 0.5547, "...": 0.0},
  "improvement_steps": 4,
  "converged": true,
  "n_states": 10
}
```

- `improvement_steps` : nombre de cycles effectués (évaluation de politique et amélioration gloutonne).
- `converged` : `true` lorsque la politique est stable et que son évaluation a atteint le seuil `theta`. Si le plafond est atteint, les valeurs et la politique retournées ne sont pas garanties optimales. Si la dernière amélioration change la politique, une évaluation supplémentaire bornée produit une approximation pour la politique retournée. Elle peut elle aussi rester non convergée.
- Sur ce MDP, la `policy` est identique et la `value` est proche de celle obtenue par
  itération de la valeur (tolérance absolue de `1e-3` dans le test dédié).

En cas d’erreur de validation, les deux modules renvoient un objet de la forme `{"status": "invalid", "error": "motif du refus"}`. C’est le cas d’une clé de transition manquante, d’une somme incorrecte, d’une probabilité négative ou d’un facteur `gamma` hors domaine.

## Fichiers

| Fichier | Rôle |
|---|---|
| [`mdp_value_iteration_core.py`](mdp_value_iteration_core.py) | Cœur du service **itération de la valeur** : balayages de Bellman et politique gloutonne, validation du MDP, `run()`. Testable hors noyau. |
| [`mdp-value-iteration-service.ipynb`](mdp-value-iteration-service.ipynb) | Carnet de service : cellule d’entrée `# POST /rl/mdp-value-iteration`, chargement dans le noyau du serveur. |
| [`test_mdp_value_iteration_core.py`](test_mdp_value_iteration_core.py) | **26** tests du cœur (contrat ok / invalid, déterminisme, politique gloutonne = argmax, gridworld 4x3). |
| [`mdp_policy_iteration_core.py`](mdp_policy_iteration_core.py) | Cœur du service **itération de la politique** : évaluation initialisée avec les valeurs du cycle précédent et amélioration gloutonne, validation du MDP, `run()`. Testable hors noyau. |
| [`mdp-policy-iteration-service.ipynb`](mdp-policy-iteration-service.ipynb) | Carnet de service : cellule d'entrée `# POST /rl/mdp-policy-iteration` et comparaison des politiques obtenues. |
| [`test_mdp_policy_iteration_core.py`](test_mdp_policy_iteration_core.py) | **26** tests du cœur, dont les croisements avec l'itération de la valeur sur les exemples testés. |
| [`requirements.txt`](requirements.txt) | `jupyter_kernel_gateway`. |

## Installation — Pratique

### Deux états pour vérifier le calcul à la main

Depuis `MyIA.AI.Notebooks/ML/ApprentissageParRenforcement/gateway`, enregistrez ce modèle dans `mdp.json`. Les deux modules utilisent la bibliothèque standard de Python.

```json
{
  "states": ["A", "B"],
  "actions": ["goA", "goB"],
  "T": {
    "A": {"goA": {"A": 1.0}, "goB": {"B": 1.0}},
    "B": {"goA": {"A": 1.0}, "goB": {"B": 1.0}}
  },
  "R": {
    "A": {"goA": 0.0, "goB": 0.0},
    "B": {"goA": 0.0, "goB": 10.0}
  },
  "gamma": 0.9,
  "max_iterations": 1000
}
```

Rester en B rapporte 10 à chaque pas. La valeur de B vérifie donc `V(B) = 10 + 0,9 × V(B)`, soit 100. Depuis A, rejoindre B prend un pas sans récompense. On s'attend à obtenir 90.

```python
import json
from pathlib import Path
from mdp_value_iteration_core import run as par_valeur
from mdp_policy_iteration_core import run as par_politique

mdp = json.loads(Path("mdp.json").read_text(encoding="utf-8"))
for calcul in (par_valeur, par_politique):
    print(calcul(mdp))
    print(calcul({**mdp, "max_iterations": 1}))
```

Avec le premier budget, les deux appels renvoient `goB` dans les deux états, des valeurs proches de 90 et 100 et `converged: true`. Avec un seul passage autorisé, l'itération de la valeur recommande déjà `goB` partout, alors que ses valeurs ne sont encore que 0 et 10. Le témoin `converged: false` prend ici tout son sens.

### Préparer les tests et le serveur

Les [tests de la valeur](test_mdp_value_iteration_core.py) et les [tests de la politique](test_mdp_policy_iteration_core.py) exercent les modules directement. Pour tester aussi le serveur, installez les [dépendances](requirements.txt) et un noyau `python3`.

```bash
python -m pip install pytest ipykernel -r requirements.txt
python -m pytest -q test_mdp_value_iteration_core.py test_mdp_policy_iteration_core.py
```

### Démarrage

Depuis le répertoire des carnets, ouvrez un terminal par service. Chacun lance son propre noyau `python3` et sert une seule route. La cellule de préparation charge le module voisin par chemin relatif. Les deux carnets s’exécutent aussi avec Papermill ou `jupyter nbconvert --execute` en mode démonstration, sans serveur.

Dans un noyau sans le paquet `kernel_gateway`, la tentative de charger `HTTPRequest` déclenche une `ImportError` que la cellule intercepte. Le module `kernel_gateway` n’est alors pas importé et la démonstration appelle directement le calcul. Le même mode s’active si le paquet est installé mais ne fournit pas `HTTPRequest`.

```bash
python -m kernel_gateway --KernelGatewayApp.api=kernel_gateway.notebook_http \
  --KernelGatewayApp.seed_uri=mdp-value-iteration-service.ipynb \
  --KernelGatewayApp.ip=127.0.0.1 --KernelGatewayApp.port=8993 \
  --JupyterWebsocketPersonality.list_kernels=True
```

```bash
python -m kernel_gateway --KernelGatewayApp.api=kernel_gateway.notebook_http \
  --KernelGatewayApp.seed_uri=mdp-policy-iteration-service.ipynb \
  --KernelGatewayApp.ip=127.0.0.1 --KernelGatewayApp.port=8994 \
  --JupyterWebsocketPersonality.list_kernels=True
```

Dans un troisième terminal, envoyez le même fichier aux deux routes.

```bash
curl -i -H 'Content-Type: application/json' --data-binary @mdp.json \
  http://127.0.0.1:8993/rl/mdp-value-iteration
curl -i -H 'Content-Type: application/json' --data-binary @mdp.json \
  http://127.0.0.1:8994/rl/mdp-policy-iteration
```

**Limite observée sous Kernel Gateway 3.0.1.** Lors de l’essai, les deux routes ont répondu HTTP 200 avec le texte `Mode gateway : non (demo hors gateway)`. Chaque cellule annotée définit `http_server` puis imprime le mode, sans appeler le calcul sur le corps reçu. Pour comparer les politiques, utilisez les appels Python ci-dessus.

## Exemples mesurés

Exécutés le 2026-11-27 via Papermill (kernel `python3`), hors gateway : les exemples ci-dessous présentent des extraits arrondis des résultats des démonstrations, et non une preuve d'exécution HTTP. Pour vérifier le transport, comparez le corps de la réponse de chaque route avec les sorties ci-dessous, même si le serveur indique HTTP 200.

Les démonstrations appellent directement les modules Python. Le MDP est une **variante du gridworld 4 × 3 d’AIMA** (ch. 17, § 17.1). Les obstacles `1,1` et `1,3` laissent dix états accessibles. Un pas ordinaire rapporte −0,04. Les trois contributions de 0,8, 0,1 et 0,1 se regroupent sur le même axe, comme dans [le calcul du pas vers l’est](#valeur-dun-pas-vers-lest). Les récompenses +1 en `0,3` et −1 en `2,0` sont versées à l’entrée. Les deux états deviennent alors absorbants, avec une récompense nulle quelle que soit l’action affichée.

Pour soumettre la grille, remplacez les points de suspension du schéma par les données complètes du carnet. La commande avec `@mdp.json` de la section précédente permet de tester la route directement.

```bash
curl -s -X POST http://localhost:8993/rl/mdp-value-iteration \
  -H "Content-Type: application/json" \
  -d '{ "states": [...], "actions": ["N","S","E","W"], "T": {...}, "R": {...}, "gamma": 0.9 }'
```

L’itération de la valeur donne les résultats suivants, arrondis pour quatre des dix états.

```json
{
  "status": "ok",
  "policy":  {"0,0": "E", "0,3": "N", "2,0": "N", "2,3": "W"},
  "value":   {"0,0": 0.6726, "0,3": 0.0, "2,0": 0.0, "2,3": 0.5547},
  "iterations": 19,
  "converged": true,
  "n_states": 10
}
```

L’itération de la politique retrouve les mêmes décisions et les mêmes valeurs à la tolérance numérique près en **quatre cycles d’amélioration**.

```json
{
  "status": "ok",
  "policy":  {"0,0": "E", "0,3": "N", "2,0": "N", "2,3": "W"},
  "value":   {"0,0": 0.6726, "0,3": 0.0, "2,0": 0.0, "2,3": 0.5547},
  "improvement_steps": 4,
  "converged": true,
  "n_states": 10
}
```

Le calcul refuse une distribution de transition non normalisée.

```json
{"status": "invalid", "error": "T['0,0']['N']: somme = 0.600000, distribution normalisee (somme ~ 1) attendue"}
```

## Tests

Les 52 tests des modules Python passent, 26 par méthode. Ils couvrent les entrées invalides, le déterminisme, le choix glouton et la grille. Les essais croisés vérifient l’égalité des politiques sur les exemples étudiés et comparent les valeurs à une tolérance absolue de `1e-3`. Ils s’exécutent sans serveur.

Les tests chargent le code par chemin avec `importlib` et `Path(__file__)`. Dans la suite partagée `scripts-tests.yml`, pytest utilise le mode `--import-mode importlib` indiqué par `pytest.ini`. Le dossier du test n’est alors pas ajouté à `sys.path`, d’où l’intérêt de ce chargement explicite.

Depuis la racine du dépôt, les fichiers de test se lancent aussi avec la commande suivante.

```bash
pytest MyIA.AI.Notebooks/ML/ApprentissageParRenforcement/gateway/test_mdp_value_iteration_core.py \
       MyIA.AI.Notebooks/ML/ApprentissageParRenforcement/gateway/test_mdp_policy_iteration_core.py -v
```

## Verdict SOTA

Le verdict d’origine concerne les deux modules de calcul de RL-05. Le carnet pédagogique n’est pas modifié. Le Q-learning relève de la suite du cours.

> **SOTA-OK.** Les deux services exposent l'iteration de la valeur et de la politique du
> carnet phare RL-05 — l'**organe natif** de la serie RL pour ces algorithmes
> (programmation dynamique sur MDP). Les reprises sont **auto-contenues et
> fideles** aux algorithmes du carnet ; la démonstration utilise une variante du gridworld, sans import du carnet.
>
> Copie pedagogique declaree : le carnet **enseigne precisement** les algorithmes que les
> services exposent, il n'y a pas d'outil externe que le service pretendrait utiliser sans
> le faire. Des solveurs RL externes existent, mais le point d'un service de cette serie
> pedagogique est d'exposer l'**implementation de reference du carnet**, pas de la deleger
> a une bibliotheque.
>
> Le probleme de demonstration est **non degenere** : cette variante du gridworld 4x3, avec
> obstacles, terminals competiteurs (`+1` / `-1`) et bruit 0.8/0.2 — la capacite annoncee
> (calcul d'une politique sur un MDP stochastique) est visible dans les sorties.
> Les compteurs affichés ne constituent toutefois pas une comparaison de performance.

Le « bruit 0.8/0.2 » du verdict désigne un poids de 0,8 pour la commande et deux contributions de 0,1. Dans la grille exécutée, l’une de ces contributions renforce la direction demandée. Les décisions différentes en `0,0` et `2,3` se vérifient dans les deux sorties. Le verdict ne valide ni le transport HTTP ni la supériorité d’une méthode.

## Notes

- **Compteurs.** Pour comparer la quantité de calcul, comptez aussi les balayages internes de chaque évaluation. Les deux compteurs publiés ont des unités différentes.
- **MDP complet.** Une action contre un mur ou un obstacle laisse l’agent sur place. Cette transition doit figurer dans le modèle.
- **Noyaux.** La configuration est mono-kernel (une feuille = un kernel). Chaque serveur `kernel_gateway` sert une seule route. Le port 8993 correspond à la valeur et le port 8994 à la politique. Le verdict sur les calculs et l’essai des routes HTTP portent sur deux étapes distinctes.

## Pour aller plus loin — Étudier le coût d’un pas

Dans le code qui construit la grille, augmentez le coût d'un déplacement ordinaire puis recalculez les récompenses moyennes. Quelle est la première case où la direction change ? Examinez les destinations possibles de l'ancienne et de la nouvelle action pour expliquer le compromis entre durée du trajet et risque d'atteindre la mauvaise sortie.

## Ressources

- [Le carnet RL-05](../RL-05-MDP-Programmation-Dynamique-Q-Learning-Python.ipynb) prolonge la programmation dynamique par le Q-learning, qui permet d’apprendre des valeurs d’action à partir de transitions observées.
- [Mode HTTP de Kernel Gateway](https://jupyter-kernel-gateway.readthedocs.io/en/latest/http-mode.html) pour le traitement des cellules annotées.

La feuille fait partie du chantier [AIMA-Gateway #19571](https://github.com/jsboige/CoursIA/issues/19571). Deux carnets de service indépendants du carnet pédagogique suivent le même principe que les pilotes [GameTheory](../../../GameTheory/gateway/README.md), [Probas/Infer](../../../Probas/Infer/gateway/README.md), [Z3-API](../../../SymbolicAI/SMT/Z3-API/gateway/README.md) et [NLP](../../../NLP/gateway/README.md).
