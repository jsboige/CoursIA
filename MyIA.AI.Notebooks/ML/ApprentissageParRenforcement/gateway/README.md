# Gateway MDP — lancement du service

Le service vit dans le carnet de cours
[`RL-05-MDP-Programmation-Dynamique-Q-Learning-Python.ipynb`](../RL-05-MDP-Programmation-Dynamique-Q-Learning-Python.ipynb)
(section 9) : les coeurs (`value_iteration`, `policy_iteration`) et les
endpoints `POST /rl/mdp-value-iteration` et `POST /rl/mdp-policy-iteration`
y sont definis, sans module dedie. Le contrat complet et les cas d'erreur
sont dans la section 9 du carnet.

## Demarrage

```bash
pip install -r requirements.txt
python -m kernel_gateway \
  --KernelGatewayApp.api=kernel_gateway.notebook_http \
  --KernelGatewayApp.seed_uri=../RL-05-MDP-Programmation-Dynamique-Q-Learning-Python.ipynb \
  --KernelGatewayApp.port=8899 \
  --JupyterWebsocketPersonality.list_kernels=True
```

`kernel_gateway` doit etre demarre depuis ce dossier `gateway/` (le
`seed_uri` est relatif) ou avec un chemin absolu vers le carnet. Le paquet
PyPI s'appelle `jupyter_kernel_gateway`, mais son module s'importe
`kernel_gateway`.

## Tests

```bash
python -m pytest test_mdp_notebook_endpoint.py -q
```

Le fichier execute le coeur et les endpoints extraits du carnet, sans reseau
ni service.
