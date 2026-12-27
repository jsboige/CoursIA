# TrueSkill — Retrouver dans une réponse HTTP le calcul du carnet

[↑ Inférence probabiliste](../README.md) · [Le modèle](../Infer-07-TrueSkill-CSharp.ipynb) · [Les formules en C#](../Infer-07b-TrueSkill-Formules-Fermees-CSharp.ipynb) · [Le service en Python](../Infer-07b-TrueSkill-Formules-Fermees-Python.ipynb)

Deux joueurs commencent à égalité. A bat B. Après cette unique partie, la moyenne de A passe de 25 à 29,2052 et celle de B descend à 20,7948. Pourquoi l’incertitude diminue-t-elle autant pour le perdant que pour le gagnant ?

Le carnet Python calcule d’abord cette mise à jour pas à pas. Sa dernière cellule sait aussi recevoir un historique de parties au format JSON. Vous allez suivre le même résultat de la formule au service, puis ajouter un match nul pour voir quelles hypothèses influencent la réponse.

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture).

- **Pour comprendre les nombres**, commencez par le duel entre deux joueurs de même niveau initial.
- **Pour essayer le service**, lancez la passerelle dans un terminal et envoyez une requête depuis un second terminal.
- **Pour examiner les limites**, rejouez la même rencontre en équipes, puis comparez deux traitements du match nul.

## Parcours principal — Découverte

| Étape | Support | Ce qu'on y apprend | Résultat à observer |
|---|---|---|---|
| Modéliser une victoire | [Infer 07](../Infer-07-TrueSkill-CSharp.ipynb) | Distinguer le niveau latent d’un joueur de sa performance du jour. | Une distribution après observation du résultat. |
| Refaire le calcul | [Infer 07b en C#](../Infer-07b-TrueSkill-Formules-Fermees-CSharp.ipynb) | Relier la différence des performances à la correction de chaque moyenne. | Deux déplacements opposés. |
| Vérifier le résultat local | [Infer 07b en Python](../Infer-07b-TrueSkill-Formules-Fermees-Python.ipynb) | Comparer les formules du cours à la réponse de la cellule de service. | Pour chacun, un écart-type de 7,1945. |
| Appeler le service | [Lanceur](run_gateway.py) et [calcul Python](trueskill_core.py) | Envoyer les équipes et leurs rangs par HTTP. | Une entrée par joueur dans `data.players`. |

### La victoire renseigne sur les deux joueurs

La moyenne μ représente le niveau estimé et l’écart-type σ l’incertitude sur ce niveau. Le paramètre β représente la variabilité de la performance autour du niveau. Au départ, chaque joueur a une moyenne de 25 et un écart-type de 25/3. Par défaut, β vaut 25/6.

Pour deux joueurs identiques, la différence de performance attendue est nulle. La victoire de A nous apprend de quel côté de zéro se trouve cette différence. Les deux incertitudes initiales sont égales. La correction des moyennes se répartit donc symétriquement et les deux distributions se resserrent. Dans `match_update`, retrouvez les fonctions `V` et `W` qui interviennent respectivement dans les corrections de moyenne et de variance.

## Installation — Du carnet au premier appel

Depuis ce dossier, utilisez un environnement Python avec un noyau `python3`. Installez les [dépendances](requirements.txt) et vérifiez que le lanceur retrouve le carnet, le module `kernel_gateway` et la fonction `solve_request`.

```bash
python -m pip install -r requirements.txt ipykernel pytest
python run_gateway.py --check-only
python run_gateway.py -- --KernelGatewayApp.ip=127.0.0.1
```

Le contrôle seul se termine avec le code 0 si les prérequis sont disponibles et 2 en cas de problème. La dernière commande lance le service local sur le port 8897. Si ce port est occupé, ajoutez `--port 8901` avant le séparateur `--` et adaptez les adresses ci-dessous.

Dans un second terminal, envoyez la victoire de A sur B. Les tableaux `teams` et `ranks` se lisent dans le même ordre.

```bash
curl -sS -X POST -H "Content-Type: application/json" \
  -d '{"games":[{"teams":[["A"],["B"]],"ranks":[1,2]}]}' \
  http://127.0.0.1:8897/probas/trueskill
```

```json
{"status":"ok","data":{"players":{"A":{"mu":29.2052,"sigma":7.1945},"B":{"mu":20.7948,"sigma":7.1945}}}}
```

Le descripteur du service se trouve à `http://127.0.0.1:8897/_api/spec/swagger.json`. Vérifiez également la réponse au duel. Lorsque vous ouvrez le carnet seul, en l’absence de `REQUEST`, la cellule rejoue la démonstration localement. Un appel depuis le second terminal vérifie en plus que la requête atteint le noyau.

## Approfondissements — Une victoire, puis un nul

Chaque requête repart des paramètres initiaux. Pour conserver le résultat de la première partie dans le calcul de la seconde, envoyez les deux dans `games`. Remplacez le corps de la requête précédente par cet objet.

```json
{
  "games": [
    {"teams": [["A"], ["B"]], "ranks": [1, 2]},
    {"teams": [["A"], ["B"]], "ranks": [1, 1]}
  ],
  "draw_probability": 0.1
}
```

Les rangs égaux indiquent le nul. Avec cette probabilité de nul, les moyennes se rapprochent de 25 et atteignent 26,0604 et 23,9396. L’écart-type commun descend à 5,6926. Supprimez le champ `draw_probability`. Sa valeur par défaut est zéro et la marge de nul est alors nulle. Dans l’implémentation corrigée par #34906, le même historique donne 26,0562 et 23,9438, avec un écart-type de 5,6904.

### Lire les entrées et les erreurs

- `games` doit contenir au moins une partie. Chaque partie décrit au moins deux équipes non vides et un rang entier à partir de 1 par équipe. Identifiez chaque joueur par une chaîne de caractères non vide. Vérifiez vous-même que chaque joueur apparaît une seule fois dans la partie.
- `initial` règle les valeurs communes de `mu` et `sigma`. Utilisez un écart-type et un `beta` strictement positifs. La probabilité de nul doit être comprise entre 0 inclus et 1 exclu.
- Pour `{"games":[]}`, la réponse porte le statut `invalid` et un motif dans `error`. Le statut `error` signale une difficulté interne. Si la cellule ne trouve pas le module de calcul, consultez aussi `detail`.

### Passer aux équipes

Avec A et B contre C et D, tous au niveau initial, une victoire de la première équipe donne 27,9735 pour chaque gagnant et 22,0265 pour chaque perdant. Le calcul répartit la correction d’équipe selon la part de variance de niveau de chaque joueur.

Avec davantage d’équipes, le programme trie les rangs et met à jour les équipes voisines en une seule passe. Un calcul qui échange des messages sur tout le graphe jusqu’à convergence peut donc donner d’autres incertitudes. Explorez cette différence dans le carnet C#.

## Pour aller plus loin — Recherche

Reprenez les parties de l’exemple en inversant leur ordre. La différence finale de niveau change-t-elle ? Comparez ensuite le résultat à celui d’une requête qui contient uniquement la dernière partie. Vous pourrez ainsi séparer l’effet de l’ordre des observations de celui d’un historique incomplet.

## Ressources — Tous niveaux

Lancez `python -m pytest -q` depuis ce dossier pour exécuter les suites. La bibliothèque `trueskill` sert de référence indépendante dans les tests.

- [Mises à jour et cas limites](test_trueskill_core.py)
- [Contrôles préalables et lancement](test_run_gateway.py)
- [Cellule HTTP et formes de la requête](test_flagship_endpoint.py)
- [Références du cours, dont *TrueSkill: A Bayesian Skill Rating System*](../Infer-07b-TrueSkill-Formules-Fermees-Python.ipynb)
