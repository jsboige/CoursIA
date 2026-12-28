# Passerelle Z3 — du Sudoku dans un carnet à une réponse HTTP

[↑ API Z3](../README.md) · [Ouvrir le carnet Sudoku](../Z3-02-Sudoku-Python.ipynb) · [Comparer les modes de résolution](../Z3-18-Sudoku-Modes-Python.ipynb)

Remplacez le 3 du début de la grille d’exemple par un 5. Deux cases de la première ligne portent désormais le même chiffre. La grille est lisible, pourtant aucune solution ne peut satisfaire ces indices. Envoyez ensuite les trois premiers caractères seulement. Cette fois, la recherche n’a même pas besoin de commencer.

Les deux requêtes peuvent recevoir le même code HTTP `200`. Pour savoir si le service a reconnu une contradiction, rejeté la saisie ou trouvé une grille, il faut ouvrir la réponse et lire **`status`**.

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture). Pour suivre le raisonnement sans installer de serveur, ouvrez le carnet et cherchez la vérification locale de la section 4. Pour essayer les trois entrées, passez au [démarrage](#démarrage) puis à [la requête](#une-grille-et-deux-variantes). Pour diagnostiquer un service qui reste muet, suivez [le trajet d’un appel](#du-lanceur-au-noyau).

## Parcours principal — Licence

| Étape | Support | Ce qu'on y apprend |
|---|---|---|
| Modéliser | [Z3-02, sections 1 à 3](../Z3-02-Sudoku-Python.ipynb) | Donner à chaque case un entier entre 1 et 9, fixer les indices et imposer des valeurs distinctes par ligne, colonne et bloc. |
| Exposer | [Section 4 du carnet](../Z3-02-Sudoku-Python.ipynb) : cœur et endpoint | Passer du texte à la grille puis du modèle de Z3 à un objet JSON. |
| Interroger | [Lanceur](run_gateway.py) et [tests de la cellule HTTP](test_z3_02_notebook_endpoint.py) | Vérifier séparément que le noyau démarre, que la requête est décodée et que les indices sont respectés. |

Hors serveur, la cellule annotée `# POST /sudoku/solve` reprend le puzzle de démonstration. La sortie enregistrée donne `sat` et confirme que les 81 chiffres obtenus coïncident avec ceux de `resoudre_sudoku`, la fonction pédagogique du début du carnet. C’est une comparaison locale entre deux chemins de calcul. Pour tester aussi le transport HTTP, il faut envoyer une requête à la passerelle.

## Démarrage

Depuis la racine du dépôt, placez-vous dans le dossier du service :

```bash
cd MyIA.AI.Notebooks/SymbolicAI/SMT/Z3-API/gateway
```

Dans un environnement Python dédié, installez [les dépendances du service](requirements.txt) et de quoi exécuter le carnet. Le début du cours importe aussi Matplotlib pour dessiner les grilles.

```bash
python -m pip install -r requirements.txt ipykernel matplotlib
python run_gateway.py --check-only
python run_gateway.py -- --KernelGatewayApp.ip=127.0.0.1
```

Le premier contrôle renvoie 0 si le carnet est présent, si Python importe `kernel_gateway` et `z3`, si la cellule annotée `# POST /sudoku/solve` est présente et si, avant elle, une cellule de cœur définit `solve_request`, compile et s’exécute dans un namespace neuf. Un refus renvoie 2 et indique la cause. Laissez le processus suivant ouvert. Pour utiliser un autre port, lancez par exemple `python run_gateway.py --port 8900 -- --KernelGatewayApp.ip=127.0.0.1` et adaptez l’URL du client. Vérifiez que le noyau `python3` choisi par Jupyter dispose lui aussi des bibliothèques nécessaires.

### Une grille et deux variantes

Depuis un second terminal Bash, envoyez les 30 indices de l’exemple en lisant la grille de gauche à droite et de haut en bas.

```bash
curl --max-time 60 -sS -H 'Content-Type: application/json' \
  -d '{"puzzle":"530070000600195000098000060800060003400803001700020006060000280000419005000080079"}' \
  http://127.0.0.1:8899/sudoku/solve
```

Le service accepte `0` ou `.` pour une case vide. Il retire les espaces ordinaires, les tabulations, les retours chariot et les sauts de ligne. Il doit rester exactement 81 caractères de grille. Le champ `puzzle` est une chaîne, ce qui permet aussi de garder les éventuels zéros initiaux.

La réponse contient `"status": "sat"` et la chaîne suivante dans `solution`.

```text
534678912672195348198342567859761423426853791713924856961537284287419635345286179
```

Découpez-la en lignes de neuf chiffres. Dans la première ligne découpée, les deux premiers indices, 5 et 3, sont restés en place. Vérifiez de même tous les indices, puis cherchez les chiffres de 1 à 9 dans chacun des 27 groupes. Remplacez maintenant le début `530` par `550` sans modifier la suite, puis essayez le corps `{"puzzle":"530"}`.

## Contrat

| `status` | Interprétation | Données à lire |
|---|---|---|
| `sat` | Le solveur a construit une grille compatible. | `solution` contient 81 chiffres. |
| `unsat` | Le cœur n’a rendu aucune grille. Dans l’exemple à deux 5, les indices se contredisent. | `solution` vaut `null`. |
| `invalid` | La valeur reçue ne décrit pas 81 cases autorisées. | `solution` vaut `null`. |
| `error` | Le noyau répond mais n’a pas pu charger le cœur. | `error` et `detail` indiquent la panne. |

Dans les trois premiers cas, `time_ms` mesure le traitement dans `solve_request`. Le client attend aussi que le noyau soit prêt et que la requête et la réponse circulent. L’écart se remarque surtout au premier appel, pendant l’initialisation du carnet.

### Réponses observées et diagnostic

Les trois réponses suivantes ont été enregistrées le 13 novembre 2026 avec le carnet servi ; les durées dépendent de la machine et ne sont pas garanties. Ce sont des traces historiques, non un rejeu effectué pour cette modification.

```json
{"status": "sat", "solution": "534678912672195348198342567859761423426853791713924856961537284287419635345286179", "time_ms": 58.65}
```

```json
{"status": "unsat", "solution": null, "time_ms": 26.426}
```

```json
{"status": "invalid", "solution": null, "time_ms": 0.01}
```

La première correspond au puzzle facile ci-dessus, la seconde à deux 5 sur sa première ligne et la troisième à une entrée trop courte. En cas de cœur introuvable, une réponse historique du noyau encore actif était :

```json
{"status": "error", "error": "kernel core unavailable", "detail": "module z3_sudoku_core.py introuvable ; dossiers essayes : ..."}
```

Le journal suivant montre un démarrage historique du 13 novembre 2026, sur le port 8901 ; il ne constitue pas un nouveau test :

```text
[gateway] dossier servi : <dossier gateway>
[gateway] endpoint      : http://127.0.0.1:8901/sudoku/solve
[I 2026-11-13 10:10:30.878 KernelGatewayApp] Registering resource: /sudoku/solve, methods: (['POST'])
[I 2026-11-13 10:10:30.878 KernelGatewayApp] Registering resource: /_api/spec/swagger.json, methods: (GET)
[I 2026-11-13 10:10:30.891 KernelGatewayApp] Jupyter Kernel Gateway 3.0.1 is available at http://127.0.0.1:8901
[I 2026-11-13 10:10:31.086 KernelGatewayApp] Kernel started: ccfc535e-6688-4067-b131-374a369706e5
```

Le pré-contrôle refuse quant à lui le démarrage avant de servir la route. Trace historique du 25 octobre 2026, où le cœur était absent :

```text
$ python run_gateway.py --check-only          # depuis le bon dossier
[gateway] preflight OK : <dossier gateway>

$ python run_gateway.py --check-only          # cœur absent
[gateway] coeur absent : <dossier>/z3_sudoku_core.py
[gateway] demarrage refuse : dans cet etat le service repondrait 200
sur /_api/spec/swagger.json sans jamais repondre sur /sudoku/solve (voir #22439).
$ echo $?
2
```

Le descripteur OpenAPI historique servi par Kernel Gateway 3.x était :

```json
{"swagger": "2.0", "paths": {"/sudoku/solve": {"post": {"responses": {"200": {"description": "Success"}}}}}, "info": {"version": "0.0.0", "title": "Z3-02-Sudoku-Python"}}
```

Depuis la tranche 2 de #35056, le cœur vit dans la section 4 du carnet : le pré-contrôle vérifie la cellule annotée et la cellule de cœur du carnet, pas un module `z3_sudoku_core.py` — les traces ci-dessus sont donc historiques. Cas de panne à rejouer : un pré-contrôle refusé sort `2` avant le démarrage ; si le noyau démarre sans cœur, la route répond `{"status": "error", "error": "kernel core unavailable", ...}` (trace historique du 13 novembre 2026).

Il décrit la route et son code HTTP, mais pas les quatre formes applicatives ci-dessus ; interrogez aussi la route pour vérifier le noyau.

## Approfondissements — Licence et Master

### Une solution ou une seule solution

Une réponse `sat` fournit un témoin. Pour établir l’unicité, ajoutez au modèle une contrainte demandant qu’au moins une case diffère de la première solution, puis cherchez à nouveau. C’est le prolongement proposé par l’exercice de comptage. Le zéro affiché dans la cellule de cet exercice non complété ne constitue pas un dénombrement du puzzle résolu plus haut ni une sortie de la passerelle.

Lisez aussi la fin de `solve_grid`. Le code extrait une grille uniquement pour `sat` et renvoie `None` dans tous les autres cas. Le service traduirait donc un éventuel `unknown` de Z3 en `unsat`. Pour interpréter une absence de solution comme une preuve d’impossibilité, il faudrait conserver le verdict exact du solveur. Dans l’exemple contradictoire, la répétition du 5 apporte indépendamment cette preuve.

### Du lanceur au noyau

#### Échec de démarrage — ce que voit l'opérateur

Le lanceur prend pour point de départ son propre dossier, le communique au noyau par `Z3_GATEWAY_CORE_DIR` et démarre Jupyter Kernel Gateway en mode `notebook-http`. Il peut être appelé depuis un autre répertoire en indiquant le chemin de `run_gateway.py` ; les instructions de démarrage ci-dessus se placent dans son dossier pour simplifier les commandes. Le paquet installé s’appelle `jupyter_kernel_gateway` et le module Python `kernel_gateway`.

Pour vérifier aussi l'appel depuis la racine du dépôt, sans démarrer le service :

```bash
python MyIA.AI.Notebooks/SymbolicAI/SMT/Z3-API/gateway/run_gateway.py --check-only
```

Le code de sortie attendu est `0` si le pré-contrôle réussit, `2` s'il refuse le démarrage. Après lancement du service, le puzzle ci-dessus doit recevoir `sat` ; la réponse `error` présentée plus haut illustre séparément le cas historique où le noyau survit sans son cœur. Ces indications ne sont pas un nouveau rejeu.

La cellule de préparation cherche d’abord le cœur dans le dossier indiqué par la variable, puis dans le répertoire courant et à partir des répertoires parents, sur huit niveaux. Si la variable désigne un emplacement inutilisable, la recherche se poursuit ; lorsqu’un autre cœur est retenu, un avertissement le signale. Pour un lancement manuel depuis un dossier sans rapport avec le dépôt, placez-vous dans le dossier de la passerelle ou définissez explicitement `Z3_GATEWAY_CORE_DIR` ; le chemin du carnet fourni à `seed_uri` doit lui aussi être résolu depuis le dossier courant. En cas d’échec de chargement, la cellule peut encore transmettre un diagnostic au client si le noyau fonctionne.

Le descripteur Swagger est disponible sur `/_api/spec/swagger.json`. Il indique que la route est enregistrée. Un noyau qui échoue pendant l’exécution initiale peut laisser ce document accessible sans traiter les grilles. Envoyez le puzzle d’exemple avec un délai maximal, puis consultez le journal du serveur si le client expire.

Pour reproduire le lancement à la main depuis ce dossier, sur le même environnement, utilisez la commande ci-dessous après avoir arrêté le lanceur. Elle laisse de côté ses contrôles préalables. Contrairement à l'ancienne commande manuelle, elle fixe explicitement l'écoute à `127.0.0.1` : elle ne rend pas le service accessible depuis une autre machine.

```bash
python -m kernel_gateway \
  --KernelGatewayApp.api=kernel_gateway.notebook_http \
  --KernelGatewayApp.seed_uri=../Z3-02-Sudoku-Python.ipynb \
  --KernelGatewayApp.ip=127.0.0.1 \
  --KernelGatewayApp.port=8899 \
  --JupyterWebsocketPersonality.list_kernels=True
```

L’option `list_kernels=True` est requise par le mode `notebook-http`. La commande `jupyter kernelgateway` est équivalente si le répertoire des scripts de cet environnement Python est dans le `PATH`. Un échec de `import jupyter_kernel_gateway` ne prouve pas que le paquet manque : le nom du module à importer est `kernel_gateway`.

À titre historique, le 25 octobre 2026, le diagnostic d’un cœur absent a été reçu en 1,61 s ; avant la correction, le client expirait après 90 s tandis que Swagger restait accessible. La cause apparaissait dans la trace Tornado du journal. Le 13 novembre 2026, le démarrage initial du carnet prenait environ trois secondes ; la première requête mesurée prenait 647 ms, les suivantes 21 à 50 ms. Ces mesures décrivent ces exécutions, pas une garantie de performance actuelle. Dans la version alors observée, `/api` répondait 404 : le descripteur est à chercher au chemin indiqué plus haut.

La passerelle accepte plusieurs formes de `REQUEST` et de son champ `body`, dictionnaire ou chaîne JSON ; le décodage du corps évite de transmettre silencieusement une chaîne non décodée comme puzzle invalide. L’ancien carnet de service dédié `z3-sudoku-service.ipynb` a été fusionné dans la section 4 du carnet phare ; les tests de l’endpoint couvrent ce comportement.

### Contrôles hors réseau

```bash
python -m pytest test_z3_02_notebook_endpoint.py test_run_gateway.py -q
```

Les [tests de la cellule](test_z3_02_notebook_endpoint.py) exécutent le cœur et l’endpoint extraits du carnet, avec plusieurs formes de `REQUEST`, notamment un dictionnaire, du JSON sérialisé ou un corps enveloppé une fois de trop. Les [tests du lanceur](test_run_gateway.py) contrôlent le pré-contrôle, y compris le refus d’un carnet sans annotation ou sans cœur exécutable. Les deux fichiers sont exécutés sans réseau ni service, et dans [le workflow de tests des scripts](../../../../../.github/workflows/scripts-tests.yml).
