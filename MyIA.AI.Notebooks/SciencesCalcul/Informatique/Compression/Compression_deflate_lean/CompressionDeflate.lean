import Zip

/-!
# `CompressionDeflate` — module racine du lake `Compression_deflate_lean`

Ce module importe le codec `Zip` de [`kim-em/lean-zip`](https://github.com/kim-em/lean-zip)
(Apache-2.0, révision épinglée dans le `lakefile.lean`) et ne déclare rien
d'autre : pas de définition, pas de preuve. Le carnet compagnon
`Compression-03c-Deflate-zlib-Lean.ipynb` travaille directement sur les
fonctions importées (`ZlibEncode.compress`, `ZlibDecode.decompressSingle`,
`GzipEncode.compress`, `GzipDecode.decompress`, `deflateRaw`,
`InflateBuf.inflate`) et sur le théorème d'aller-retour
`zlib_decompressSingle_compress` ; le rôle de ce module est que `lake build`
construise la bibliothèque à la révision épinglée, pour le carnet comme pour
la CI. La frontière entre ce qui est prouvé (l'aller-retour des fonctions de
`lean-zip`) et ce qui est mesuré (la conformité au format d'un codec externe)
est écrite dans le carnet, pas ici.
-/
