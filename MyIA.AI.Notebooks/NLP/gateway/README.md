# Kernel Gateway — Décodage de Viterbi et algorithme de l'avant

[↑ Traitement du langage](../README.md) · [Modèles de Markov cachés en Python](../NLP-03-HMM-Viterbi-Python.ipynb) · [Version C#](../NLP-03-HMM-Viterbi-CSharp.ipynb)

Le service `POST /nlp/viterbi` vit dans le carnet d'origine
[**NLP-03-HMM-Viterbi-Python.ipynb**](../NLP-03-HMM-Viterbi-Python.ipynb), section 10 (tranche 5 de
#35056) : le cœur de calcul et la cellule d'endpoint y sont, là où l'algorithme
est enseigné. Ce dossier ne garde que le lancement et les dépendances du
serveur, ainsi que les tests du contrat porté par le carnet.

## Démarrage

Depuis le dossier `MyIA.AI.Notebooks/NLP` :

```bash
python -m pip install ipykernel -r gateway/requirements.txt
python -m kernel_gateway --api kernel_gateway.notebook_http \
  --ip 127.0.0.1 --port 8991 --seed_uri="NLP-03-HMM-Viterbi-Python.ipynb"
```

Dans un second terminal, envoyez un modèle HMM :

```bash
curl -s -X POST http://127.0.0.1:8991/nlp/viterbi \
  -H "Content-Type: application/json" \
  -d '{"states": ["EnSoleil", "Pluie"],
       "observations": ["promenade", "magasin", "nettoyage"],
       "pi": [0.6, 0.4],
       "A": [[0.7, 0.3], [0.4, 0.6]],
       "B": {"EnSoleil": {"promenade": 0.7, "magasin": 0.4, "nettoyage": 0.1},
             "Pluie":    {"promenade": 0.1, "magasin": 0.4, "nettoyage": 0.6}}}'
```

Le contrat complet (champs, normalisation, plancher `HMM_EPS`, réponses
`ok` / `invalid`) est documenté dans la section 10 du carnet. Les tests du
contrat, extraits du carnet et exécutés tels quels :

```bash
python -m pytest -q gateway/test_hmm_viterbi_notebook_endpoint.py
```
