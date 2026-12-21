# Décider dans une grille incertaine — deux chemins vers la même politique

[↑ Apprentissage par renforcement](../README.md) · [Programmation dynamique en Python](../RL-05-MDP-Programmation-Dynamique-Q-Learning-Python.ipynb) · [Version C#](../RL-05-MDP-Programmation-Dynamique-Q-Learning-CSharp.ipynb)

Dans la case en haut à gauche, il faut partir vers l'est. En bas à droite, mieux vaut repartir vers l'ouest. Ces deux décisions se lisent dans la sortie du premier carnet. Mais que signifie « partir vers l'est » si le déplacement demandé n'a que huit chances sur dix de réussir ?

Les deux carnets disposent du plan de la grille, des probabilités de déplacement et du coût de chaque pas. Le premier estime ce que vaut chaque position avant de choisir une direction. Le second commence par choisir une direction partout, puis cherche où il gagnerait à changer d'avis. **Ils finissent par donner les mêmes consignes**. Le premier compteur affiche 19, le second 4. Que vient-on de compter ?

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture). Suivez un déplacement sur la grille, puis comparez les compteurs. Si vous connaissez l'espérance et les boucles Python, [un exemple à deux états](#deux-états-pour-vérifier-le-calcul-à-la-main) permet de retrouver les valeurs sur papier. La dernière expérience sépare le calcul local du transport HTTP.

## Parcours principal — Licence

| # | Notebook | Ce qu'on y apprend | Public | Pour approfondir |
|---|---|---|---|---|
| 01 | [Itération de la valeur](mdp-value-iteration-service.ipynb) | Évaluer les conséquences de chaque direction, puis déterminer une action pour chaque case. | Licence, probabilités | [Lire la grille](#valeur-dun-pas-vers-lest) |
| 02 | [Itération de la politique](mdp-policy-iteration-service.ipynb) | Évaluer une politique fixée, l'améliorer et comparer les décisions aux résultats du premier calcul. | Licence, programmation dynamique | [Interpréter les compteurs](#deux-critères-darrêt) |

### Valeur d'un pas vers l'est

Sur les douze cases de la grille, deux sont des obstacles. Depuis `0,0`, une commande vers l'est conduit à la case voisine avec une probabilité de 0,8. Une déviation vers le sud fait descendre d'une ligne avec une probabilité de 0,1. La déviation vers le nord rencontre un mur et laisse l'agent sur place avec la même probabilité.

Pour évaluer ce choix, on ajoute à la récompense immédiate moyenne la valeur attendue des destinations, multipliée par 0,9 pour tenir compte du délai. Répétez ce raisonnement pour les autres directions et gardez le meilleur résultat. C'est l'opération de Bellman que le premier carnet applique à tous les états à chaque balayage.

Dans la grille du carnet, un déplacement ordinaire coûte 0,04. Entrer dans une case terminale rapporte +1 ou −1. Une fois arrivé, on y reste sans nouvelle récompense. C'est pourquoi la valeur affichée **dans** la case gagnante `0,3` est nulle. L'action `N` qui y figure est le premier choix parmi des actions équivalentes. À la position de départ `0,0`, la valeur atteint environ 0,6726. En `2,3`, elle vaut environ 0,5547.

## Approfondissements — Licence avancée

### Deux critères d'arrêt

L'[itération de la valeur](mdp_value_iteration_core.py) mesure après chaque balayage la plus grande variation absolue d'une valeur. Elle s'arrête lorsque cette variation passe sous `theta`. La sortie de la grille indique `iterations = 19`.

L'[itération de la politique](mdp_policy_iteration_core.py) commence avec la première action de la liste dans chaque état. Pendant l'évaluation, elle garde ces choix fixes et peut balayer la grille plusieurs fois. Pendant l'amélioration, elle retient partout une action qui maximise le gain attendu. Le second carnet affiche `improvement_steps = 4`. Un cycle contient donc un travail variable. Pour comparer les coûts, il faudrait compter aussi les balayages internes.

Lisez toujours `converged`. Pour la politique, il faut que les actions soient stables **et** que l'évaluation ait atteint sa tolérance. Une réponse `"status":"ok"` peut contenir des valeurs encore provisoires.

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

### Fournir un processus de décision markovien complet

| Champ | Convention commune aux deux calculs |
|---|---|
| `states`, `actions` | Listes non vides de noms distincts. En cas d'égalité, l'ordre des actions départage les choix. |
| `T[s][a]` | Pour chaque état et chaque action, probabilités non négatives sur les destinations connues. Leur somme doit valoir 1 à 10⁻⁶ près. |
| `R[s][a]` | Récompense immédiate moyenne finie, déjà pondérée si elle dépend de la destination. |
| `gamma`, `theta` | Facteur d'actualisation entre 0 inclus et 1 exclu, par défaut 0,9. Seuil strictement positif, par défaut 10⁻⁶. |
| `max_iterations` | Donner un entier positif. Le plafond par défaut est de 1 000 balayages pour la valeur. Pour la politique, il est de 100 cycles et s'applique aussi aux balayages de chaque évaluation. |

Le résultat contient `n_states`, les choix dans `policy`, les estimations dans `value`, le compteur propre à la méthode et `converged`. Dans les deux carnets, la modification d'une ligne de transition dont la somme tombe à 0,6 produit `status: invalid` et un champ `error` qui désigne l'état `0,0` et l'action `N`.

### Vérifier les calculs et les deux routes

Les [tests de la valeur](test_mdp_value_iteration_core.py) et les [tests de la politique](test_mdp_policy_iteration_core.py) exercent les modules directement. Pour tester aussi le serveur, installez les [dépendances](requirements.txt) et un noyau `python3`.

```bash
python -m pip install pytest ipykernel -r requirements.txt
python -m pytest -q test_mdp_value_iteration_core.py test_mdp_policy_iteration_core.py
```

Lancez chaque commande dans son propre terminal, depuis le dossier contenant les deux carnets.

```bash
python -m kernel_gateway --KernelGatewayApp.api=kernel_gateway.notebook_http \
  --KernelGatewayApp.seed_uri=mdp-value-iteration-service.ipynb \
  --KernelGatewayApp.ip=127.0.0.1 --KernelGatewayApp.port=8993
```

```bash
python -m kernel_gateway --KernelGatewayApp.api=kernel_gateway.notebook_http \
  --KernelGatewayApp.seed_uri=mdp-policy-iteration-service.ipynb \
  --KernelGatewayApp.ip=127.0.0.1 --KernelGatewayApp.port=8994
```

Dans un troisième terminal, envoyez le même fichier aux deux routes.

```bash
curl -i -H 'Content-Type: application/json' --data-binary @mdp.json \
  http://127.0.0.1:8993/rl/mdp-value-iteration
curl -i -H 'Content-Type: application/json' --data-binary @mdp.json \
  http://127.0.0.1:8994/rl/mdp-policy-iteration
```

**Limite observée sous Kernel Gateway 3.0.1.** Les deux routes répondent HTTP 200 avec le texte `Mode gateway : non (demo hors gateway)`. Chaque cellule annotée définit `http_server` puis imprime le mode, sans appeler le calcul sur le corps reçu. Pour comparer les politiques, utilisez les appels Python ci-dessus.

## Pour aller plus loin — Recherche

Dans le code qui construit la grille, augmentez le coût d'un déplacement ordinaire puis recalculez les récompenses moyennes. Quelle est la première case où la direction change ? Examinez les destinations possibles de l'ancienne et de la nouvelle action pour expliquer le compromis entre durée du trajet et risque d'atteindre la mauvaise sortie.

## Ressources

- [Le carnet RL-05](../RL-05-MDP-Programmation-Dynamique-Q-Learning-Python.ipynb) prolonge la programmation dynamique par le Q-learning, qui permet d’apprendre des valeurs d’action à partir de transitions observées.
- [Mode HTTP de Kernel Gateway](https://jupyter-kernel-gateway.readthedocs.io/en/latest/http-mode.html) pour le traitement des cellules annotées.
