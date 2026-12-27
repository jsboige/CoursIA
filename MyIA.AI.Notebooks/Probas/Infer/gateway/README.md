# Passerelle TrueSkill — lancement du service

[↑ Inférence probabiliste](../README.md) · [Le modèle](../Infer-07-TrueSkill-CSharp.ipynb) · [Les formules en C#](../Infer-07b-TrueSkill-Formules-Fermees-CSharp.ipynb) · [Le cours et le service en Python](../Infer-07b-TrueSkill-Formules-Fermees-Python.ipynb)

Le service vit dans le carnet [`Infer-07b-TrueSkill-Formules-Fermees-Python.ipynb`](../Infer-07b-TrueSkill-Formules-Fermees-Python.ipynb) : les formules fermées (`V`, `W`, `match_update`), le contrat REST et l'endpoint `POST /probas/trueskill` y sont expliqués et définis. Le contrat complet et les cas d'erreur sont dans sa section 5.

## Démarrage

Depuis ce dossier, avec un environnement Python qui porte un noyau `python3` :

```bash
python -m pip install -r requirements.txt ipykernel pytest
python run_gateway.py --check-only                          # preflight seul : 0 = pret, 2 = probleme
python run_gateway.py -- --KernelGatewayApp.ip=127.0.0.1    # port 8897
```

Ajoutez `--port 8901` avant le séparateur `--` si le port 8897 est occupé. `run_gateway.py` se place dans son propre dossier et vérifie le carnet et la dépendance `kernel_gateway` avant de démarrer : il peut être lancé depuis n'importe quel répertoire. Le paquet PyPI s'appelle `jupyter_kernel_gateway`, son module `kernel_gateway`.

Un premier appel, depuis un second terminal (`teams` et `ranks` se lisent dans le même ordre) :

```bash
curl -sS -X POST -H "Content-Type: application/json" \
  -d '{"games":[{"teams":[["A"],["B"]],"ranks":[1,2]}]}' \
  http://127.0.0.1:8897/probas/trueskill
```

```json
{"status": "ok", "data": {"players": {"A": {"mu": 29.2052, "sigma": 7.1945}, "B": {"mu": 20.7948, "sigma": 7.1945}}}}
```

Le descripteur du service est à `http://127.0.0.1:8897/_api/spec/swagger.json`.

## Tests

```bash
python -m pytest test_trueskill_notebook_endpoint.py test_run_gateway.py -q
```

Le premier fichier exécute les cellules du carnet et les confronte à une référence `mpmath` et à la bibliothèque `trueskill` ; le second couvre le lanceur. Aucun service à démarrer.
