# Poker de Kuhn — pourquoi miser avec la carte la plus faible ?

[↑ Théorie des jeux](../README.md) · [Jeux à information imparfaite et CFR en Python](../GameTheory-13-ImperfectInfo-CFR-Python.ipynb) · [Version C#](../GameTheory-13-ImperfectInfo-CFR-CSharp.ipynb)

Votre adversaire vient de passer la parole. Vous tenez la carte la plus faible des trois. Si personne ne mise, vous perdrez à l'abattage. Reste une raison de miser. L'autre joueur ignore votre carte et peut encore se coucher. Dans la stratégie calculée par le carnet, le joueur qui se trouve dans cette situation mise environ **une fois sur trois**.

Comment savoir si cette fréquence est raisonnable ? Une donne gagnée ne tranche rien. Il faut donner à l'adversaire la possibilité de répondre au mieux à **toute la stratégie**, y compris aux mises faites avec une carte forte. C'est cette expérience que vous allez demander à OpenSpiel.

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture). Pour suivre le bluff, ouvrez la sortie du carnet et cherchez la clé `0p`. Pour évaluer la stratégie, comparez les deux mesures qui précèdent le tableau des actions. Pour interroger le solveur depuis un autre programme, passez à [l'appel HTTP](#interroger-le-solveur).

## Parcours principal — Licence

| # | Notebook | Ce qu'on y apprend | Public | Pour approfondir |
|---|---|---|---|---|
| 01 | [Une stratégie moyenne pour le poker de Kuhn](openspiel-cfr-service.ipynb) | Décoder un état d'information, lire une distribution d'actions et mesurer ce qu'un adversaire pourrait gagner en s'adaptant. | Licence, probabilités élémentaires et Python | [Changer de jeu](#changer-de-jeu) |

La clé `0p` résume ce que sait le joueur au moment de décider. Le `0` désigne sa carte, le `p` le premier coup public. Plusieurs donnes sont compatibles avec ces indices. Comme le joueur ignore la carte adverse, il doit appliquer la même règle dans chacune de ces donnes. Après 300 itérations, la réponse donne pour cet état d'information le mélange suivant.

```json
{"0p": {"Pass": 0.665731, "Bet": 0.334269}}
```

Comparez cette ligne à `2p`. L'historique est le même, la carte est désormais la plus forte et la fréquence de mise atteint 0,996667. Du point de vue du premier joueur, une mise reste donc compatible avec deux mains très différentes.

## Approfondissements — Licence avancée

### Combien coûte une stratégie imparfaite ?

La minimisation du regret contrefactuel (*CFR*) examine ce qu'aurait rapporté une autre action à chaque point de décision. Le [cœur de calcul](openspiel_cfr_core.py) charge un jeu neuf à chaque appel, exécute `pyspiel.CFRSolver` et retient la **stratégie moyenne**. Pour construire `policy`, il traverse aussi les tirages de cartes et regroupe les décisions par état d'information. Les fins de partie ne demandent plus de décision.

Si l'un des joueurs pouvait changer seul de stratégie, quel gain moyen supplémentaire obtiendrait-il sur l'ensemble des donnes en choisissant la meilleure réponse ? `nash_conv` additionne ces gains pour les deux joueurs. Dans les jeux à deux joueurs et à somme nulle proposés ici, `exploitability` en donne la moitié. Les valeurs sont arrondies séparément à six décimales.

### Changer de jeu

Le carnet enregistre la première expérience en mode local. Les trois appels HTTP avec OpenSpiel 2.0.2 et Kernel Gateway 3.0.1 donnent les résultats suivants.

| `game` | Itérations | États d'information dans `policy` | `exploitability` | `nash_conv` |
|---|---:|---:|---:|---:|
| `kuhn_poker` | 300 | 12 | 0,003034 | 0,006068 |
| `leduc_poker` | 100 | 936 | 0,095716 | 0,191433 |
| `matrix_rps` | 300 | 2 | 0 | 0 |

Au poker de Leduc, il faut déjà distinguer des centaines de situations. Dans un relevé sous Windows 11 avec Python 3.13.14, l'appel a pris environ quatre secondes. Un même noyau traite les requêtes à tour de rôle. Tenez compte de la taille du jeu avant d'augmenter le nombre d'itérations.

Au jeu de pierre-papier-ciseaux, chacun choisit simultanément. Pour construire l'arbre dont CFR a besoin, `turn_based_simultaneous_game` ordonne les décisions tout en cachant le premier choix au second joueur. Les deux lignes de la politique attribuent alors un tiers à chaque action, à l'arrondi près.

## Installation — Pratique

Dans un environnement Python avec un noyau `python3`, installez les [dépendances](requirements.txt) depuis la racine du dépôt. Les [tests du solveur](test_openspiel_cfr_core.py) utilisent aussi `pytest`.

```bash
cd MyIA.AI.Notebooks/GameTheory/gateway
python -m pip install -r requirements.txt ipykernel pytest
python -m pytest -q test_openspiel_cfr_core.py
```

Ouvrir et exécuter le carnet directement lance la démonstration sur Kuhn. Pour servir les requêtes, gardez le même répertoire de travail afin que le noyau puisse importer le module voisin.

```bash
python -m kernel_gateway \
  --KernelGatewayApp.api=kernel_gateway.notebook_http \
  --KernelGatewayApp.seed_uri=openspiel-cfr-service.ipynb \
  --KernelGatewayApp.ip=127.0.0.1 --KernelGatewayApp.port=8901
```

### Interroger le solveur

Dans un second terminal, consultez la description des routes puis demandez la stratégie complète.

```bash
curl -sS http://127.0.0.1:8901/_api/spec/swagger.json
curl -sS -H 'Content-Type: application/json' \
  -d '{"game":"kuhn_poker","iterations":300}' \
  http://127.0.0.1:8901/gametheory/cfr
```

Le champ `game` doit reprendre exactement un nom du tableau. Pour `iterations`, donnez un entier de 1 à 5 000 inclus. Un champ omis ou égal à `null` sélectionne 300. Les booléens sont refusés. Une réponse de calcul réussie porte `"status":"ok"`, rappelle `game` et `iterations` et contient les deux mesures et `policy`.

Essayez maintenant `{"game":"kuhn_poker","iterations":0}`. La requête aboutit avec HTTP 200. C'est en lisant le corps que le client apprend pourquoi il ne recevra aucune stratégie.

```json
{"status":"invalid","error":"iterations invalides: 0 (entier entre 1 et 5000)"}
```

## Pour aller plus loin — Recherche

Refaites le calcul sur Kuhn avec 20 puis 500 itérations. Relevez l'exploitabilité et les fréquences de mise en `0p` et `2p`. Une baisse du gain accessible à l'adversaire implique-t-elle que la fréquence de chaque action ait varié dans le même sens ? Relisez les [tests de convergence](test_openspiel_cfr_core.py) pour identifier la grandeur effectivement comparée.

## Ressources

- [Le calcul des regrets dans le carnet de théorie des jeux](../GameTheory-13-ImperfectInfo-CFR-Python.ipynb) donne le raisonnement qui motive la politique moyenne.
- [Documentation d'OpenSpiel](https://openspiel.readthedocs.io/en/latest/) pour les jeux et les algorithmes.
- [API HTTP de Kernel Gateway](https://jupyter-kernel-gateway.readthedocs.io/en/latest/http-mode.html) pour le passage d'une requête à une cellule.
