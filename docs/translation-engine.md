# Moteur de traduction de CoursIA

Ce document présente publiquement le moteur de traduction qui sert le corpus
`translations/` : ce qu'il fait, ses trois couches, les langues cibles et ce qui
le verrouille. Il ne produit aucune traduction et ne modifie ni les CSV ni le
moteur ; l'état mesuré du corpus vit dans [`translations/README.md`](../translations/README.md).

## Ce que fait le moteur

Le moteur traduit les cellules de notebooks pédagogiques depuis la source
française vers les langues cibles, en passant par des fichiers CSV de
synchronisation. Il est livré par [`scripts/translation/translate_csv.py`](../scripts/translation/translate_csv.py),
une copie adaptée de l'outil de traduction du jeu Argumentum
(`tools/dnn_i18n/translate_game_rules.py` du sous-module Argumentum). Le
détail du fork — mapping des schémas, choix retenus, leçons tirées — est
documenté dans
[`docs/translation/argumentum-fork-mapping.md`](translation/argumentum-fork-mapping.md).

Le moteur lit un CSV `translations/<famille>/<série>.csv`, traduit les cellules
dont la colonne cible `text_<lang>` est vide, puis réécrit le CSV avec la
colonne traduite et son empreinte `hash_<lang>` cohérente avec les couches
d'extraction et de synchronisation. Le modèle par défaut et les points de
terminaison se règlent par variable d'environnement ; les clés d'API ne
proviennent que de l'environnement.

## Les trois couches

| Couche | Script | Rôle |
|---|---|---|
| T1 — Extraction | `scripts/translation/extract_cells_to_csv.py` | Découpe chaque notebook en cellules et produit le CSV pivot `text_fr`, avec `cell_id` stable et empreinte par cellule. |
| T2 — Synchronisation | `scripts/translation/check_translation_sync.py` | Vérifie que les CSV suivent les notebooks sources et que les colonnes cibles portent des empreintes cohérentes. |
| T3 — Traduction | `scripts/translation/translate_csv.py` | Traduit les cellules des colonnes cibles vides et réécrit le CSV. C'est la couche verrouillée. |

La liste des familles et de séries couvertes se lit dans
[`translations/README.md`](../translations/README.md).

## Les sept langues cibles

L'univers des langues cibles est une source unique de vérité dans le code ;
chaque nombre ci-dessous se relit par la commande indiquée, sans valeur
recopiée ici.

```bash
# Univers des langues cibles (en plus du pivot fr)
grep -n 'TARGET_LANGS =' scripts/translation/check_perimeter.py

# Noms affichés par le moteur
sed -n '/^LANG_NAMES = {/,/^}/p' scripts/translation/translate_prompts.py
```

## Ce qui est verrouillé

- **Activation par variable d'environnement** : le moteur refuse d'appeler une
  API tant que `TRANSLATE_ENABLED` n'est pas activé (`1`/`true`/`yes`/`on`).
  C'est un triple verrou avec l'option `--apply` et la présence d'une clé
  d'API dans l'environnement.
- **Exécution à blanc par défaut** : sans `--apply`, le moteur imprime le plan
  de traduction (cellules à traduire par langue) sans appeler d'API et sans
  modifier aucun fichier.
- **Cap dur par passe** : `--max-cells` borne le nombre de traductions
  d'une exécution.

La levée du verrou relève d'une décision du mainteneur sur l'EPIC #1650 ;
aucune traduction n'est lancée par cette page.

## Fournisseur Anthropic et traitement par lot

Depuis #35372, la couche T3 sait aussi appeler l'API Anthropic
(`--provider anthropic`) : la clé est lue dans l'environnement seul
(`ANTHROPIC_API_KEY`), l'adresse de l'API est écrite en dur
(`https://api.anthropic.com`) et le modèle par défaut est `claude-haiku-5-5`.
Le triple verrou ci-dessus s'applique sans changement.

- **Traitement par lot** (`--batch submit`, puis `--batch status` et
  `--batch collect`) : l'API Batch facture la moitié du prix d'un appel
  unitaire. Le moteur dépose un lot, s'arrête, puis relève les résultats plus
  tard sans rien repayer. Une réponse n'est posée que si elle est entière et
  si sa ligne porte l'empreinte de source notée au dépôt.
- **Compteur de dépense** (`--max-cost-usd`) : chaque passe écrit les jetons
  facturés (entrée, sortie) et leur coût dans un fichier JSON ; la passe
  s'arrête, et aucun nouveau lot n'est déposé, une fois le plafond atteint.
- **Barème** : le prix par million de jetons porté par le code (1 USD en
  entrée, 5 USD en sortie) est une valeur **supposée**, à confirmer ; il se
  corrige par `--price-in` et `--price-out`. L'état de lot porte
  `price_basis: assumed`.
- **Coupures** : l'état d'intention du dépôt (`status: submitting`, sans
  `batch_id`) précède l'appel payant ; le lot entre dans `billed_batches` du
  compteur avant le compteur lui-même. Un arrêt entre deux écritures ne paie
  ni ne refacture deux fois.

L'état d'un lot (`<csv>.batch-state.json`) et le compteur
(`<csv>.spend.json`) s'écrivent à côté du CSV et sont ignorés par Git. Les
tests de cette voie tournent sans réseau.

## Cellules de code

Avec `--include-code`, les cellules de code reçoivent une consigne dédiée
(`code_messages`) : seuls les commentaires et les chaînes affichées sont
traduits ; logique, identifiants, clés de données, chaînes non affichées,
directives et trous d'interpolation restent intacts. Avant toute écriture
dans le CSV, le contrôle mécanique de `check_code_translation.py` vérifie la
traduction (arbre `ast` normalisé en Python, lexeur commentaires/chaînes en
C#, Rust et Lean) ; un écart rejette la cellule, dans la passe unitaire
comme à la relève d'un lot. Le contrôle se lance aussi en CLI sur deux
notebooks ou sur le CSV pivot.

## Renvois

- État mesuré du corpus : [`translations/README.md`](../translations/README.md)
- Mapping du fork Argumentum → CoursIA : [`docs/translation/argumentum-fork-mapping.md`](translation/argumentum-fork-mapping.md)
- Schéma détaillé des CSV : [`scripts/translation/README.md`](../scripts/translation/README.md)
- EPIC de traduction : [#1650](https://github.com/jsboige/CoursIA/issues/1650)
