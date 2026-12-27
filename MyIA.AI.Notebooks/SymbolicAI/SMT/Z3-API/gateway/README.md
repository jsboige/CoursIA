# Gateway Z3 Sudoku — lancement du service

Le service vit dans le carnet de cours
[`Z3-02-Sudoku-Python.ipynb`](../Z3-02-Sudoku-Python.ipynb) (section 4) :
le coeur (`parse_puzzle`, `solve_grid`, `solve_request`) et l'endpoint
`POST /sudoku/solve` y sont definis, sans module dedie. Le contrat complet
et les cas d'erreur sont dans la section 4 du carnet.

## Demarrage

```bash
pip install -r requirements.txt
python run_gateway.py                 # port 8899
python run_gateway.py --port 8900     # autre port
python run_gateway.py --check-only    # preflight seul : 0 = pret, 2 = probleme
```

`run_gateway.py` se place dans son propre dossier avant de demarrer le
gateway et verifie le carnet et les dependances `kernel_gateway` et `z3`
avant de demarrer (issue #22439) : il peut etre lance depuis n'importe quel
repertoire. Le lancement manuel equivalent :

```bash
cd MyIA.AI.Notebooks/SymbolicAI/SMT/Z3-API/gateway
python -m kernel_gateway \
  --KernelGatewayApp.api=kernel_gateway.notebook_http \
  --KernelGatewayApp.seed_uri=../Z3-02-Sudoku-Python.ipynb \
  --KernelGatewayApp.port=8899 \
  --JupyterWebsocketPersonality.list_kernels=True
```

Le paquet PyPI s'appelle `jupyter_kernel_gateway`, mais son module
s'importe `kernel_gateway`.

## Tests

```bash
python -m pytest test_z3_02_notebook_endpoint.py test_run_gateway.py -q
```

Les deux fichiers executent le coeur et l'endpoint extraits du carnet,
sans reseau ni service.
