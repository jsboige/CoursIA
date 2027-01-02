# Plantes des séries

Chaque série de carnets peut se dessiner comme une plante. Deux usages, indépendants l'un de l'autre :

| Dossier | Ce que c'est | État |
|---|---|---|
| [`marge/`](marge/) | une plante sobre dans une seule marge des pages de série, qui montre ce que la page contient | approuvée par le mainteneur le 01/01/2027, à brancher sur le site |
| [`bouquet/`](bouquet/) | un bouquet animé sur toute la largeur, qui pousse au rythme de l'historique git | étude : la bonne composition reste à trouver |

## Comment se lit une plante

- **Une tige, une espèce.** Dans le bouquet, une tige par sous-série ; dans la marge, une tige par chapitre de la page (ses titres de deuxième niveau), à la hauteur de son titre.
- **La couleur dit l'espèce.** Jamais le langage. Le jardin compte sept espèces : dans la marge, une page de plus de sept chapitres reprend la première.
- **La forme de la fleur dit le langage** du carnet : simple pour Python, double pour C#, étoilée pour Rust, en lis pour Lean.
- **Une touffe est un numéro du parcours.** Une accrétion (`08b`, `08c`) est une pousse latérale aux fleurs plus petites.
- **Deux espèces ne poussent jamais sur le même tronc** : plusieurs sous-séries font un bouquet, plusieurs chapitres font plusieurs tiges le long de la page.
- **Les feuilles et les fougères** montrent le reste : un rameau feuillu pour les fichiers de soutien, une fronde par projet Lean.

Le numéro et la lettre suivent [la convention d'accrétion](../../.claude/rules/notebook-accretion-numbering.md).

## Essayer

Le moteur de dessin est une dépendance npm, installée dans ce dossier et jamais versionnée :

```bash
npm install --ignore-scripts --prefix scripts/plantes
```

**La marge**, sur une page déjà publiée du site, sans rien changer au site :

```bash
python scripts/plantes/marge/essayer.py MyIA.AI.Notebooks/GameTheory/
python scripts/plantes/service.py     # puis ouvrir http://127.0.0.1:8899/essai/marge.html
```

**Le bouquet**, en images fixes ou en film (demande `playwright`, `numpy`, `Pillow`, et `ffmpeg` pour le film) :

```bash
python scripts/plantes/bouquet/filmer.py search --image 8,30
python scripts/plantes/bouquet/filmer.py search --film
```

Les sorties vont dans `scripts/plantes/essai/`, ignoré par git. La date de naissance des carnets vient de l'historique git, renommages suivis ([`histoire.py`](bouquet/histoire.py)) ; la composition d'une série se décrit dans [`bouquet/series/`](bouquet/series/).

## Ajouter une série au bouquet

Copier `bouquet/series/search.json`, puis y déclarer les sous-séries, leur espèce et leur place. Les espèces disponibles sont dans [`especes.js`](especes.js). Le test `scripts/tests/test_plantes_bouquet.py` refuse deux tiges de la même espèce et une tige qui mélange les traits de deux espèces ; le dessin s'arrête sur une tige sans carnet ou une sous-série sans tige.

## Crédits

- [web-flora](https://github.com/wn-mitch/flora) (MIT, paquet npm `@alpaca-software/web-flora`), du même auteur que [tikz-flora](https://github.com/wn-mitch/tikz-flora) : c'est lui qui dessine tiges, feuilles et fleurs.
- [florilegium](https://github.com/kevinraymond/florilegium), pour la retenue et l'air laissé entre les tiges.
- [Gource](https://gource.io/), dont les films du dépôt ont donné l'idée : un projet qui pousse.
