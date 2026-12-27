import Zip

/-!
# `CompressionDeflate` — module racine du lake `Compression_deflate_lean`

Ce module importe le codec `Zip` de [`kim-em/lean-zip`](https://github.com/kim-em/lean-zip)
(Apache-2.0, révision épinglée dans le `lakefile.lean`) et ne déclare rien
d'autre : pas de définition, pas de preuve. Le carnet compagnon
`Compression-03c-Deflate-zlib-Lean.ipynb` travaille directement sur les
fonctions importées. Le décodeur de l'énoncé — celui que mesurent les
commandes `roundtrip` et `bound` — appelle les fonctions que portent les
théorèmes : `ZlibDecode.decompressSingle`, `GzipDecode.decompressSingle` et
`Inflate.inflate`. Le décodeur de production (`decodeWith`) appelle
`ZlibDecode.decompress` et `GzipDecode.decompress` (membres concaténés,
drapeaux) ; les deux sont comparés à chaque aller-retour. L'encodeur
s'appuie sur `ZlibEncode.compress`, `GzipEncode.compress` et `deflateRaw`,
et le carnet instancie les théorèmes d'aller-retour
`zlib_decompressSingle_compress`, `gzip_decompressSingle_compress` et
`Deflate.inflate_deflateRaw`. Le rôle de ce module est que `lake build`
construise la bibliothèque à la révision épinglée, pour le carnet comme pour
la CI. La frontière entre ce qui est prouvé (l'aller-retour des fonctions de
`lean-zip`) et ce qui est mesuré (la conformité au format d'un codec externe)
est écrite dans le carnet, pas ici.
-/
