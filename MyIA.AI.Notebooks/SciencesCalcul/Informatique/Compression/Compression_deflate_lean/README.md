# compression_deflate_lean — DEFLATE, zlib et gzip sous Lean 4 (toolchain v4.37.0)

Lake Lean 4 dédié de la série **Compression**, compagnon du carnet
[03c — DEFLATE, zlib et gzip sous Lean 4 : le compagnon formel](../Compression-03c-Deflate-zlib-Lean.ipynb)
(pli 03c de l'EPIC [Origami #18706](https://github.com/jsboige/CoursIA/issues/18706),
issue [#32465](https://github.com/jsboige/CoursIA/issues/32465)).

Le lake est **nu** : il ne contient aucune preuve ni aucun algorithme de
compression. Il donne un environnement Lake au carnet, qui consomme le **vrai
codec** [`kim-em/lean-zip`](https://github.com/kim-em/lean-zip) — un encodeur
et un décodeur DEFLATE écrits en Lean 4 pur, dont l'aller-retour est prouvé et
vérifié par le noyau de Lean. Aucun code de `lean-zip` n'est recopié dans le
dépôt : Lake le tire à la révision épinglée par le `lakefile.lean`.

[↑ Série Compression](../README.md) · [Hub Information et calcul](../../README.md)

## Comment lire ce README — Licence et Recherche

- **Vous venez du carnet 03c** : la section « Ce que le lake contient » décrit
  les deux modules et les commandes du programme compilé que le carnet appelle.
- **Vous voulez compiler** : la section « Build » donne la commande et la
  toolchain ; la section « Attribution » nomme le code externe et sa licence.
- **Vous vous demandez pourquoi un lake séparé** : la section « Exception
  nommée à la doctrine des lakes » écrit l'écart plutôt que de le laisser
  tacite.

## Ce que le lake contient

Deux modules, tous deux rangés à la racine du lake :

| Module | Rôle |
| --- | --- |
| [`CompressionDeflate.lean`](CompressionDeflate.lean) | Module racine (`lean_lib`) : il importe `Zip` et ne déclare rien. Construire le lake construit donc la bibliothèque de `lean-zip` à la révision épinglée. |
| [`DeflateCLI.lean`](DeflateCLI.lean) | Programme compilé (`lean_exe` `deflate_cli`) : il prépare des échantillons, appelle les fonctions publiques de `Zip.Native` et met en forme leurs résultats — aucune durée. |

Le programme `deflate_cli`, construit par `lake build`, s'appelle depuis la
racine du lac par `./.lake/build/bin/deflate_cli <commande>` :

| Commande | Ce qu'elle imprime |
| --- | --- |
| `corpus` | les sept échantillons du banc et leur CRC-32 |
| `checksums <mot>` | CRC-32 et Adler-32 d'un mot, par le code compilé |
| `roundtrip` | brut, zlib, gzip : tailles, aller-retour par le décodeur de l'énoncé et par le décodeur de production, niveaux 1 et 6 |
| `sizes <échantillon> [niveaux]` | tailles compressées par niveau (défaut : 0 1 6) |
| `stocke <octets>` | tailles du flux de niveau 0 de n octets pseudo-aléatoires (exercice 2 du carnet) |
| `header <zlib\|gzip\|brut> <niveau> <échantillon>` | en-tête, queue et champs du cadrage |
| `errors <échantillon> <niveau>` | flux tronqués, altérés, plafond trop petit |
| `bound <échantillon> <niveau>` | le plafond de sortie autour de la taille exacte, mesuré par le décodeur de l'énoncé |
| `interop-write <répertoire>` | échantillons et flux compressés par `lean-zip` |
| `interop-verify <répertoire>` | décodage des flux compressés par Python |

**Pourquoi un exécutable.** Les primitives rapides de `lean-zip` sont marquées
`@[extern]` : leur corps Lean est la spécification, et le programme compilé
appelle du C. L'interpréteur du noyau Jupyter n'évalue jamais `@[extern]`.
Le carnet garde donc dans ses cellules ce que le noyau fait seul — `#check`,
`#print axioms`, `theorem` — et lit les mesures dans les sorties du programme.
Même motif que `torchlean_lean` (carnet `Lean-11-TorchLean`).

## Attribution et licence

- `lean-zip` — dépôt `kim-em/lean-zip`, licence Apache-2.0, révision épinglée
  `7fed821e5befcde90be9d9e7f83cd44bf3ef12b3` ;
- `lean-zip-common` — dépôt `kim-em/lean-zip-common`, licence Apache-2.0,
  révision épinglée `d52d880df5933416bc495a775d38ad17d8fcea86` ; c'est la
  dépendance que `lean-zip` déclare lui-même, et `lake-manifest.json` la porte.

Les deux dépôts sont du code externe sous Apache-2.0 : leur texte reste chez
eux, et la notice d'attribution vit ici, à côté du code qui les consomme
(doctrine des lakes, R4).

## Exception nommée à la doctrine des lakes

La doctrine (`docs/reference/lean-lakes-doctrine.md`) veut qu'un lake nouveau
suive le groupe canonique (toolchain, révision de Mathlib). Celui-ci ne le peut
pas, et l'écart est écrit :

- la **toolchain est dictée par la dépendance** : `lean-zip` épingle
  `leanprover/lean4:v4.37.0`, alors que
  [Compression_lean](../Compression_lean/README.md) (plis 01b et 06b) épingle
  `v4.33.0` ;
- il n'y a **pas de Mathlib** : le lake est hors du groupe canonique et ne
  reçoit aucune jonction Mathlib partagée ;
- il reste un **lake distinct** plutôt qu'une montée de `Compression_lean` :
  la doctrine ne fusionne que par les imports (R3), `Compression_lean`
  n'importe pas `Zip`, et lui imposer v4.37.0 obligerait à rebâtir les plis
  01b et 06b sous une autre toolchain pour un pli qui ne les touche pas.

## Le carnet compagnon

`Compression-03c-Deflate-zlib-Lean.ipynb` vit dans le dossier de la série
(`../`), à côté du lake. Le noyau `lean4-wsl` démarre à la **racine du lac**
(`--cwd` de `scripts/notebook_tools/wsl_papermill.py`) : l'exécutable y est
`./.lake/build/bin/deflate_cli`, et le corpus est retrouvé en remontant depuis
le répertoire courant.

Le carnet lit le théorème d'aller-retour de `lean-zip`, l'instancie dans le
noyau, dénombre sa base de confiance (`#print axioms`), puis mesure par le
programme ce que le théorème ne dit pas : tailles par niveau, en-têtes et
queues zlib et gzip, plafond de sortie, refus des flux altérés,
interopérabilité avec le module `zlib` de Python.

## Base de confiance (axiomes)

- Les théorèmes d'aller-retour de `lean-zip` instanciés dans le carnet
  dépendent de 100 axiomes (zlib, gzip) ou 99 (flux brut) : les trois axiomes
  de base (`propext`, `Classical.choice`, `Quot.sound`) et 97 (ou 96)
  certificats `bv_decide`, émis par les preuves de `lean-zip` et de sa
  dépendance `lean-zip-common` (49 déclarations à l'origine de ces
  certificats pour `zlib_decompressSingle_compress`) — aucun `sorryAx`.
- Le module `DeflateCLI` est passé à la porte d'axiomes de la CI
  (`axiom-target-modules: "*"`) : 24 déclarations inspectées, aucun `sorryAx`,
  et deux axiomes `bv_decide` **hérités** — `ByteArray.uint32_le_roundtrip`
  (`Zip/Native/TokenArray.lean` de `lean-zip`) et
  `Zip.Native.Deflate.codeIdx_packCode` (`Zip/Native/Deflate.lean`), tous deux
  émis par une preuve `bv_decide` de la dépendance. Aucun des deux n'est
  introduit par le source de ce lake, qui n'emploie ni `bv_decide` ni
  `native_decide`. Ils sont déclarés, sans joker, dans
  `scripts/lean/allow_axioms_compression_deflate.txt`.
- Le module `CompressionDeflate` ne déclare rien : la porte le classe
  `declaration_free_module` (non fatal, la non-vacuité est gardée au niveau du
  lake par `DeflateCLI`).

## Build

```bash
lake build              # construit Zip (lean-zip) puis deflate_cli : 324 jobs dans le graphe de build
lake build deflate_cli  # la cible du seul programme, après une modification de DeflateCLI.lean
```

La toolchain `leanprover/lean4:v4.37.0` est déclarée par `lean-toolchain` ;
`elan` l'installe au premier `lake build` si elle manque. Construire le lake
depuis son dossier : `cd Compression_deflate_lean && lake build`.

## CI

Le lake est déclaré dans `scripts/lean/ci_lakes.json` (entrée
`compression-deflate`) et ses chemins dans `.github/workflows/lean-ci-matrix.yml` :
build, comptage réel des `sorry` (plancher 0) et porte d'axiomes
(`axiom-target-modules: "*"`, `axiom-allow-axioms` vers le fichier d'autorisation
ci-dessus). La toolchain v4.37.0 est nouvelle dans la matrice CI à l'ajout du
lake.

## i18n

Les deux modules sont **FR-only** : docstrings en français, aucun jumeau `_en`
(`axiom-include-i18n-siblings: false`).
