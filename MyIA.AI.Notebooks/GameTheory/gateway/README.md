# Gateway CFR OpenSpiel — lancement du service

Le service vit dans le carnet de cours
[`GameTheory-13-ImperfectInfo-CFR-Python.ipynb`](../GameTheory-13-ImperfectInfo-CFR-Python.ipynb)
(section 11) : le coeur (`solve_cfr`) et l'endpoint `POST /gametheory/cfr`
y sont definis, sans module dedie. Le contrat complet et les cas d'erreur
sont dans la section 11 du carnet.

## Demarrage

```bash
pip install -r requirements.txt
python -m kernel_gateway \
  --KernelGatewayApp.api=kernel_gateway.notebook_http \
  --KernelGatewayApp.seed_uri=../GameTheory-13-ImperfectInfo-CFR-Python.ipynb \
  --KernelGatewayApp.port=8899 \
  --JupyterWebsocketPersonality.list_kernels=True
```

`kernel_gateway` doit etre demarre depuis ce dossier `gateway/` (le
`seed_uri` est relatif) ou avec un chemin absolu vers le carnet. Le paquet
PyPI s'appelle `jupyter_kernel_gateway`, mais son module s'importe
`kernel_gateway`.

## Tests

```bash
python -m pytest test_gt13_cfr_notebook_endpoint.py -q
```

Le fichier execute le coeur et l'endpoint extraits du carnet, sans reseau
ni service.
