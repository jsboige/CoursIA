import Lake
open System Lake DSL

/-!
# Lake dédié `Compression_deflate_lean` — compagnon formel du pli 03c (DEFLATE, zlib, gzip)

Ce lake est **nu** : il ne contient aucune preuve ni aucun algorithme de
compression. Il donne un environnement Lake au carnet compagnon
`Compression-03c-Deflate-zlib-Lean.ipynb` (kernel `lean4-wsl`), qui consomme le
**vrai codec** `kim-em/lean-zip` : un encodeur et un décodeur DEFLATE écrits en
Lean 4 pur, dont l'aller-retour est prouvé et vérifié par le noyau de Lean
(pli 03c de l'EPIC Origami #18706, issue #32465). Aucun code de `lean-zip` n'est
recopié dans le dépôt : Lake le tire à la révision épinglée ci-dessous. Le lake
porte deux modules : `CompressionDeflate`, qui importe le codec, et
`DeflateCLI`, un programme compilé qui appelle ses fonctions publiques et
imprime tailles, en-têtes, sommes de contrôle et messages d'erreur (voir
l'en-tête du fichier). Il n'imprime aucune durée : un temps mesuré dépend de la
machine, et les sorties commitées du carnet doivent être reproductibles.

## Attribution et licence

- `lean-zip` — dépôt `kim-em/lean-zip`, licence Apache-2.0, révision épinglée
  `7fed821e5befcde90be9d9e7f83cd44bf3ef12b3`.
- `lean-zip-common` — dépôt `kim-em/lean-zip-common`, licence Apache-2.0,
  révision épinglée `d52d880df5933416bc495a775d38ad17d8fcea86` ; c'est la
  dépendance que `lean-zip` déclare lui-même, et `lake-manifest.json` la porte.

Les deux dépôts sont du code externe sous Apache-2.0 : leur texte reste chez
eux, et la notice d'attribution vit ici, à côté du code qui les consomme
(doctrine des lakes, R4).

## Exception nommée à la doctrine des lakes

La doctrine (`docs/reference/lean-lakes-doctrine.md`) veut qu'un lake nouveau
suive le groupe canonique (toolchain, révision de Mathlib). Celui-ci ne le peut
pas, et l'écart est écrit ici plutôt que tacite :

- la **toolchain est dictée par la dépendance** : `lean-zip` épingle
  `leanprover/lean4:v4.37.0`, alors que `Compression_lean/` (plis 01b et 06b)
  épingle `v4.33.0` ;
- il n'y a **pas de Mathlib** : le lake est hors du groupe canonique et ne
  reçoit aucune jonction Mathlib partagée (`scripts/lean/setup_shared_mathlib.ps1`) ;
- il reste un **lake distinct** plutôt qu'une montée de `Compression_lean/` :
  la doctrine ne fusionne que par les imports (R3), `Compression_lean`
  n'importe pas `Zip`, et lui imposer v4.37.0 obligerait à rebâtir les plis
  01b et 06b sous une autre toolchain pour un pli qui ne les touche pas.
-/

require «lean-zip» from git
  "https://github.com/kim-em/lean-zip" @ "7fed821e5befcde90be9d9e7f83cd44bf3ef12b3"

package «compression_deflate_lean» where
  leanOptions := #[⟨`autoImplicit, false⟩]

/-- Module racine du lake : il importe le codec et ne déclare rien. Construire
le lake construit donc `Zip`, la bibliothèque de `lean-zip`, à la révision
épinglée. -/
@[default_target]
lean_lib «CompressionDeflate»

/-- Moteur compilé du carnet. Les primitives rapides de `lean-zip` sont
`@[extern]` : leur corps Lean est la spécification, et l'interpréteur du noyau
Jupyter ne les évalue pas. Le carnet appelle donc ce programme par
`IO.Process` (`./.lake/build/bin/deflate_cli <commande>`) et garde dans ses
cellules ce que le noyau fait seul — `#check`, `#print axioms`, `theorem`.
Même motif que `torchlean_lean` (carnet `Lean-11-TorchLean`). Le programme
n'ajoute aucun algorithme : il prépare les échantillons, appelle les fonctions
publiques de `Zip.Native`, et met en forme leurs résultats. -/
@[default_target]
lean_exe «deflate_cli» where root := `DeflateCLI
