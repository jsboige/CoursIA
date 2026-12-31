# Gateway CFR OpenSpiel — lancement du service

Le service vit dans le carnet de cours
[`GameTheory-13-ImperfectInfo-CFR-Python.ipynb`](../GameTheory-13-ImperfectInfo-CFR-Python.ipynb)
(section 11) : le coeur (`solve_cfr`) et l'endpoint `POST /gametheory/cfr`
y sont definis, sans module dedie. Le contrat complet et les cas d'erreur
sont dans la section 11 du carnet.

## Ce que le solveur rend

Dans cet état d'information, c'est l'adversaire (le premier joueur) qui a
passé ; le joueur qui tient la carte la plus faible (la `0`) parle en second
et perdrait à l'abattage si personne ne mise. Une mise reste pourtant
possible : l'adversaire ignore sa carte et peut se coucher. Dans la stratégie
moyenne calculée à 300 itérations, le joueur dans cette situation mise
environ une fois sur trois :

```json
{"0p": {"Pass": 0.665731, "Bet": 0.334269}}
```

Comparez à `2p` : même historique public, carte la plus forte, fréquence de
mise de 0,996667. Du point de vue du premier joueur, une mise reste donc
compatible avec deux mains très différentes.

Les deux mesures qui précèdent la politique dans la réponse HTTP racontent
la convergence : `exploitability` 0,003034 et `nash_conv` 0,006068 à 300
itérations sur Kuhn (12 états d'information dans `policy`). L'exploitabilité
est la moitié de la somme, sur les deux joueurs, des gains moyens qu'un
joueur obtiendrait en passant seul à la meilleure réponse contre la
stratégie rendue ; `nash_conv` en est la somme.

Le solveur accepte aussi `leduc_poker` et `matrix_rps`. Au poker de Leduc, il
faut distinguer 936 états d'information selon les cartes et les enjeux
(section 7 du carnet) ; au jeu de pierre-papier-ciseaux, chacun choisit
simultanément, et pour construire l'arbre dont CFR a besoin,
`turn_based_simultaneous_game` ordonne les décisions tout en cachant le
premier choix au second joueur. Les valeurs numériques de Kuhn ci-dessus
sont celles de la section 11 du même carnet, dont les sorties sont commises
dans le dépôt.

## Pour aller plus loin

Refaites le calcul sur Kuhn avec 20 puis 500 itérations. Relevez
l'exploitabilité et les fréquences de mise en `0p` et `2p`. Une baisse du
gain accessible à l'adversaire implique-t-elle que la fréquence de chaque
action ait varié dans le même sens ?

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
