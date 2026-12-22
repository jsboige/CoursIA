import CompressionDeflate

/-!
# `deflate_cli` — moteur compilé du pli 03c

Toutes les opérations DEFLATE, zlib et gzip montrées par le carnet
`Compression-03c-Deflate-zlib-Lean.ipynb` (rangé dans le dossier de la série,
à côté de ce lac) passent par cet exécutable, appelé depuis les cellules du
noyau `lean4-wsl` par `IO.Process`. Le noyau démarre à la racine de ce lac
(`--cwd` de `wsl_papermill.py`) : le programme y est `./.lake/build/bin/deflate_cli`.

**Pourquoi un exécutable.** Les primitives rapides de `lean-zip` sont marquées
`@[extern]` : leur corps Lean est la spécification, et le programme compilé
appelle du C. L'interpréteur du noyau Jupyter n'évalue jamais `@[extern]`, donc
une cellule `#eval` qui comprimerait un tableau d'octets n'appellerait pas le
code réel. Même motif, même correctif que `torchlean_lean` (carnet
`Lean-11-TorchLean`) : le lac compile un petit programme, le carnet lit ses
sorties, et garde dans ses cellules ce que le noyau sait faire seul — `#check`,
`#print axioms`, `theorem`.

Le programme n'ajoute aucun algorithme : il prépare des échantillons, appelle
les fonctions publiques de `Zip.Native` et met en forme leurs résultats :
tailles, en-têtes, sommes de contrôle, messages d'erreur — aucune durée, car un
temps mesuré dépend de la machine et les sorties commitées du carnet doivent
être les mêmes d'une exécution à l'autre.
-/

namespace CompressionDeflateCLI

open Zip.Native

/-! ## Échantillons -/

/-- Un échantillon nommé du corpus. -/
structure Sample where
  name : String
  kind : String
  data : ByteArray

private def kib (n : Nat) : Nat := n * 1024

/-- Graine du générateur pseudo-aléatoire : fixée, pour que le carnet soit
reproductible d'une exécution à l'autre. -/
private def seed : UInt64 := 0x9E3779B97F4A7C15

/-- Un pas de xorshift64 (Marsaglia) : l'état suivant et un octet (poids fort). -/
private def randStep (state : UInt64) : UInt64 × UInt8 :=
  let s1 := state ^^^ (state <<< 13)
  let s2 := s1 ^^^ (s1 >>> 7)
  let s3 := s2 ^^^ (s2 <<< 17)
  (s3, (s3 >>> 56).toUInt8)

/-- `n` octets pseudo-aléatoires. -/
private def randomBytes (n : Nat) : ByteArray :=
  go 0 seed .empty
where
  go (i : Nat) (state : UInt64) (acc : ByteArray) : ByteArray :=
    if i ≥ n then acc
    else
      let r := randStep state
      go (i + 1) r.1 (acc.push r.2)
  termination_by n - i

/-- Chemin du corpus, relatif à la racine du dépôt. -/
private def corpusRel : String :=
  "MyIA.AI.Notebooks/GenAI/Audio/04-Applications/datasets/le_horla_1887.txt"

/-- Cherche le corpus en remontant depuis le répertoire courant (sept essais au
plus, cinq depuis la racine du lac), sans dépendre d'un chemin absolu. -/
private def locateCorpus : IO (Option String) := do
  let mut dir := "."
  for _ in [:7] do
    let cand := dir ++ "/" ++ corpusRel
    if (← ({ toString := cand } : System.FilePath).pathExists) then
      return some cand
    dir := dir ++ "/.."
  return none

/-- L'extrait du roman : fins de ligne normalisées en LF, tronqué à 128 Kio.
C'est la lecture du pli 03 en Python (`Compression-03-LZ77-Python`). -/
private def readExtrait : IO (Option String × ByteArray) := do
  match ← locateCorpus with
  | none => return (none, ByteArray.empty)
  | some path =>
    let raw ← IO.FS.readBinFile { toString := path }
    let mut out := ByteArray.emptyWithCapacity raw.size
    let mut i := 0
    while i < raw.size do
      if raw[i]! == 0x0D && i + 1 < raw.size && raw[i + 1]! == 0x0A then
        i := i + 1
      else
        out := out.push raw[i]!
        i := i + 1
    return (some path, out.extract 0 (min (kib 128) out.size))

/-- Les sept échantillons du carnet. -/
private def buildSamples : IO (Option String × Array Sample) := do
  let (path, extrait) ← readExtrait
  let alea := randomBytes (kib 64)
  -- Mélange : blocs de 2 Kio, trois de texte puis un d'aléatoire.
  let mut melange := ByteArray.emptyWithCapacity (kib 16)
  for j in [:kib 16] do
    let b := if (j / 2048) % 4 == 3 then alea[j]!
      else if j < extrait.size then extrait[j]! else 0x20
    melange := melange.push b
  let samples := #[
    ⟨"vide", "rien", ByteArray.empty⟩,
    ⟨"un-octet", "1 octet (0x41)", ByteArray.mk #[0x41]⟩,
    ⟨"horla-16k", "16 Kio de texte", extrait.extract 0 (min (kib 16) extrait.size)⟩,
    ⟨"horla-128k", "128 Kio de texte", extrait⟩,
    ⟨"alea-16k", "16 Kio pseudo-aléatoires", alea.extract 0 (kib 16)⟩,
    ⟨"alea-64k", "64 Kio pseudo-aléatoires", alea⟩,
    ⟨"melange-16k", "16 Kio, 3 blocs de texte pour 1 bloc aléatoire", melange⟩]
  return (path, samples)

private def findSample (samples : Array Sample) (name : String) : IO Sample := do
  match samples.find? (·.name == name) with
  | some s => return s
  | none =>
    throw (IO.userError (s!"échantillon inconnu : {name} (choisir parmi "
      ++ String.intercalate ", " (samples.toList.map (·.name)) ++ ")"))

/-! ## Codec -/

inductive Fmt where
  | zlib
  | gzip
  | raw

def Fmt.label : Fmt → String
  | .zlib => "zlib"
  | .gzip => "gzip"
  | .raw => "brut"

private def allFmts : List Fmt := [Fmt.raw, Fmt.zlib, Fmt.gzip]

private def parseFmt (s : String) : IO Fmt :=
  match s with
  | "zlib" => return .zlib
  | "gzip" => return .gzip
  | "brut" => return .raw
  | "raw" => return .raw
  | _ => throw (IO.userError s!"format inconnu : {s} (zlib, gzip ou brut)")

private def parseLevel (s : String) : IO UInt8 :=
  match s.toNat? with
  | some n => if n ≤ 10 then return n.toUInt8
    else throw (IO.userError "le niveau est compris entre 0 et 10")
  | none => throw (IO.userError s!"niveau illisible : {s}")

/-- Plafond par défaut de la bibliothèque : 1 Gio de sortie décompressée. -/
def capDefault : Nat := 1024 * 1024 * 1024

/-- Encodage par `lean-zip`. Niveau 0 : blocs stockés (non compressés) ;
niveaux 1 à 10 : compression — 1 le plus rapide, 10 un parcours optimal par
programmation dynamique (README de `lean-zip`) ; `lean-zip` se comporte comme
10 au-delà de 10, et ce programme n'accepte que 0 à 10. -/
def encodeWith (fmt : Fmt) (data : ByteArray) (level : UInt8) : ByteArray :=
  match fmt with
  | .zlib => ZlibEncode.compress data level
  | .gzip => GzipEncode.compress data level
  | .raw => Deflate.deflateRaw data level

/-- Décodage **de production** : le décodeur général que la bibliothèque livre
— `ZlibDecode.decompress` lit tout en-tête zlib, `GzipDecode.decompress` gère
les membres concaténés et les drapeaux `FLG`. Ce n'est pas le décodeur des
théorèmes d'aller-retour : c'est celui des contre-témoins (section 8) et de
l'interopérabilité (section 9). Pour un flux brut, les deux points d'entrée
publics doivent rendre les mêmes octets : `Inflate.inflate` (sans arbres) et
`InflateBuf.inflate` (tampon large). -/
def decodeWith (fmt : Fmt) (data : ByteArray) (cap : Nat) : Except String ByteArray :=
  match fmt with
  | .zlib => ZlibDecode.decompress data cap
  | .gzip => GzipDecode.decompress data cap
  | .raw =>
    match Inflate.inflate data cap, InflateBuf.inflate data cap with
    | .ok a, .ok b => if a == b then .ok a
      else .error "Inflate: inflate et InflateBuf.inflate divergent"
    | .error e, _ => .error e
    | _, .error e => .error e

/-- Décodage **de l'énoncé** : la fonction du membre de gauche des trois
théorèmes d'aller-retour. Pour zlib et gzip, `ZlibDecode.decompressSingle` et
`GzipDecode.decompressSingle` (décodeur de référence : un seul flux, sans
dictionnaire prédéfini ni drapeau) ; pour un flux brut, `Inflate.inflate`,
celle de `Deflate.inflate_deflateRaw`. C'est ce décodeur que mesurent la table
d'aller-retour (section 4) et la table du plafond (section 7). -/
def decodeProved (fmt : Fmt) (data : ByteArray) (cap : Nat) : Except String ByteArray :=
  match fmt with
  | .zlib => ZlibDecode.decompressSingle data cap
  | .gzip => GzipDecode.decompressSingle data cap
  | .raw => Inflate.inflate data cap

/-- Un aller-retour : le flux compressé, son décodage par le décodeur de
l'énoncé (`back`) et son décodage de production (`prod`). -/
structure Round where
  out : ByteArray
  back : Except String ByteArray
  prod : Except String ByteArray

def roundTrip (fmt : Fmt) (data : ByteArray) (level : UInt8) (cap : Nat := capDefault) :
    Round :=
  let out := encodeWith fmt data level
  ⟨out, decodeProved fmt out cap, decodeWith fmt out cap⟩

/-- Le décodeur de l'énoncé rend-il `data` ? -/
def Round.identical (r : Round) (data : ByteArray) : Bool :=
  match r.back with
  | .ok d => d == data
  | .error _ => false

/-- Le décodeur de production rend-il `data` ? -/
def Round.prodIdentical (r : Round) (data : ByteArray) : Bool :=
  match r.prod with
  | .ok d => d == data
  | .error _ => false

/-- Le verdict en une ligne : `ok (n octets)` ou `erreur : <message>`. -/
def verdict (r : Except String ByteArray) : String :=
  match r with
  | .ok d => s!"ok ({d.size} octets)"
  | .error e => s!"erreur : {e}"

/-! ## Mise en forme -/

private def pad (s : String) (n : Nat) : String := s.pushn ' ' (n - s.length)

private def digit (d : Nat) : Char := if d < 10 then Char.ofNat (48 + d) else Char.ofNat (55 + d)

private def hex8 (b : UInt8) : String :=
  String.ofList [digit (b.toNat / 16), digit (b.toNat % 16)]

private def hex32 (x : UInt32) : String :=
  let d (k : Nat) : Char := digit ((x.toNat / 16 ^ k) % 16)
  "0x" ++ String.ofList [d 7, d 6, d 5, d 4, d 3, d 2, d 1, d 0]

/-- Les `n` premiers octets, en hexadécimal. -/
private def hexHead (b : ByteArray) (n : Nat) : String :=
  String.intercalate " " ((List.range (min n b.size)).map (fun i => hex8 b[i]!))

/-- Retourner un bit d'un octet, en laissant le tableau d'origine intact. -/
private def flipBit (b : ByteArray) (i : Nat) (bit : UInt8) : ByteArray :=
  b.set! i (b[i]! ^^^ bit)

private def oui (b : Bool) : String := if b then "oui" else "NON"

private def ratio (n : Nat) (m : Nat) : String :=
  if n == 0 then "-" else
    let t := (m * 1000 + n / 2) / n
    toString (t / 10) ++ "." ++ toString (t % 10) ++ " %"

/-! ## Commandes -/

def cmdCorpus : IO Unit := do
  let (path, samples) ← buildSamples
  match path with
  | none => IO.println "corpus introuvable : les échantillons de texte sont vides"
  | some p =>
    let n := (samples.find? (·.name == "horla-128k")).map (·.data.size) |>.getD 0
    IO.println s!"corpus : {p} — {n} octets retenus (fins de ligne normalisées en LF)"
  IO.println (pad "échantillon" 13 ++ pad "nature" 50 ++ pad "octets" 8 ++ "crc32")
  for s in samples do
    IO.println (pad s.name 13 ++ pad s.kind 50 ++ pad (toString s.data.size) 8
      ++ hex32 (Crc32.Native.crc32 0 s.data))

/-- Les deux sommes de contrôle d'un mot, calculées par le code **compilé**. Ce
sont des fonctions Lean pures : `Crc32.Native.crc32` et
`Adler32.Native.adler32` ne portent aucune marque `@[extern]`, donc
l'exécutable évalue le même corps Lean que l'interpréteur du noyau. Le carnet
compare les deux exécutions sur le même mot (section 3). -/
def cmdChecksums (word : String) : IO Unit := do
  let b := word.toUTF8
  IO.println s!"mot : {word} ({b.size} octets)"
  IO.println s!"CRC-32   (compilé) : {hex32 (Crc32.Native.crc32 0 b)}"
  IO.println s!"Adler-32 (compilé) : {hex32 (Adler32.Native.adler32 1 b)}"

def cmdRoundtrip : IO Unit := do
  let (_, samples) ← buildSamples
  IO.println (pad "échantillon" 13 ++ pad "niv" 5 ++ pad "entrée" 8
    ++ pad "brut" 10 ++ pad "zlib" 10 ++ pad "gzip" 10
    ++ pad "énoncé brut/zlib/gzip" 25 ++ "production brut/zlib/gzip")
  for s in samples do
    for level in [1, 6] do
      let rs := allFmts.map (fun f => roundTrip f s.data level)
      let cells := rs.map (fun r => toString r.out.size)
      let oks := String.intercalate "/" (rs.map (fun r => oui (r.identical s.data)))
      let prods := String.intercalate "/" (rs.map (fun r => oui (r.prodIdentical s.data)))
      IO.println (pad s.name 13 ++ pad (toString level) 5 ++ pad (toString s.data.size) 8
        ++ cells.foldl (fun acc c => acc ++ pad c 10) "" ++ pad oks 25 ++ prods)

/-- Table des tailles compressées d'un mot, une ligne par niveau. -/
private def printSizes (name : String) (data : ByteArray) (levels : List UInt8) : IO Unit := do
  IO.println s!"{name} : {data.size} octets — taille compressée (octets), ratio en %"
  IO.println (pad "niveau" 7 ++ pad "brut" 18 ++ pad "zlib" 18 ++ "gzip")
  for level in levels do
    let rs := allFmts.map (fun f => roundTrip f data level)
    let cells := rs.map (fun r =>
      toString r.out.size ++ " (" ++ ratio data.size r.out.size ++ ")")
    IO.println (pad (toString level) 7
      ++ cells.foldl (fun acc c => acc ++ pad c 18) "")

def cmdSizes (name : String) (levels : List UInt8) : IO Unit := do
  let (_, samples) ← buildSamples
  let s ← findSample samples name
  printSizes s.name s.data levels

/-- Exercice 2 du carnet : tailles d'un flux de niveau 0 pour `n` octets
pseudo-aléatoires — une taille absente du banc de la section 4, pour que la
réponse ne se lise pas dans une table déjà affichée. -/
def cmdStocke (n : Nat) : IO Unit :=
  printSizes s!"alea-{n}" (randomBytes n) [0]

/-- En-tête et queue d'un flux : de quoi lire le cadrage RFC 1950 / 1952 à la main. -/
def cmdHeader (fmt : Fmt) (level : UInt8) (s : Sample) : IO Unit := do
  let c := encodeWith fmt s.data level
  IO.println s!"{s.name}, {fmt.label}, niveau {level} : {s.data.size} -> {c.size} octets"
  IO.println s!"16 premiers octets  : {hexHead c 16}"
  IO.println s!"8 derniers octets    : {hexHead (c.extract (c.size - 8) c.size) 8}"
  IO.println s!"detectFormat         : {Fmt.label (match detectFormat c with
    | .gzip => Fmt.gzip | .zlib => Fmt.zlib | .rawDeflate => Fmt.raw)}"
  match fmt with
  | .raw => return
  | .zlib =>
    let cmf := c[0]!
    let flg := c[1]!
    IO.println s!"CMF = {hex8 cmf} : CM = {cmf &&& 0x0F}, CINFO = {cmf >>> 4}"
    IO.println s!"FLG = {hex8 flg} : FLEVEL = {flg >>> 6}, FDICT = {(flg &&& 0x20) >>> 5}, FCHECK = {flg &&& 0x1F}"
    IO.println s!"(CMF * 256 + FLG) mod 31 = {(cmf.toNat * 256 + flg.toNat) % 31}"
    IO.println s!"Adler-32 des données  : {hex32 (Adler32.Native.adler32 1 s.data)}"
    IO.println s!"4 octets de queue     : {hexHead (c.extract (c.size - 4) c.size) 4} (gros boutiste)"
  | .gzip =>
    IO.println s!"ID1 = {hex8 c[0]!}, ID2 = {hex8 c[1]!}, CM = {c[2]!}, FLG = {c[3]!}"
    IO.println s!"MTIME = {hex32 (Binary.readUInt32LE c 4)}, XFL = {c[8]!}, OS = {c[9]!}"
    IO.println s!"CRC-32 des données    : {hex32 (Crc32.Native.crc32 0 s.data)}"
    IO.println s!"taille modulo 2^32    : {hex32 s.data.size.toUInt32}"
    IO.println s!"8 octets de queue     : {hexHead (c.extract (c.size - 8) c.size) 8} (petit boutiste)"

/-- Un en-tête zlib de deux octets dont le contrôle `(CMF * 256 + FLG) mod 31`
est valable, pour un CMF choisi : le FLG est calculé, pas deviné. -/
private def zlibHeader (z : ByteArray) (cmf : UInt8) : ByteArray :=
  let flg := ((31 - ((cmf.toNat * 256) % 31)) % 31).toUInt8
  (z.set! 0 cmf).set! 1 flg

/-- Les contre-exemples : un flux produit par l'encodeur, puis altéré. -/
def cmdErrors (s : Sample) (level : UInt8) : IO Unit := do
  let z := ZlibEncode.compress s.data level
  let g := GzipEncode.compress s.data level
  let zMid := 2 + (z.size - 6) / 2
  let gMid := 10 + (g.size - 18) / 2
  let cap := s.data.size
  let cases : Array (String × Fmt × ByteArray × Nat) := #[
    ("zlib : un seul octet gardé", Fmt.zlib, z.extract 0 1, capDefault),
    ("zlib : bit de FCHECK retourné", Fmt.zlib, flipBit z 1 0x01, capDefault),
    ("zlib : CM = 9, contrôle d'en-tête valable", Fmt.zlib, zlibHeader z 0x79, capDefault),
    ("zlib : CINFO = 8, contrôle d'en-tête valable", Fmt.zlib, zlibHeader z 0x88, capDefault),
    ("zlib : FDICT armé, contrôle d'en-tête valable", Fmt.zlib, (zlibHeader z 0x78).set! 1 0x20, capDefault),
    ("zlib : 100 octets de charge coupés", Fmt.zlib, z.extract 0 (z.size - 104), capDefault),
    ("zlib : queue tronquée de 2 octets", Fmt.zlib, z.extract 0 (z.size - 2), capDefault),
    ("zlib : dernier octet de l'Adler-32 retourné", Fmt.zlib,
      flipBit z (z.size - 1) 0x01, capDefault),
    ("zlib : un octet de charge retourné", Fmt.zlib, flipBit z zMid 0x01, capDefault),
    ("zlib : plafond = taille - 1", Fmt.zlib, z, cap - 1),
    ("zlib : plafond = taille", Fmt.zlib, z, cap),
    ("gzip : en-tête réduit à 5 octets", Fmt.gzip, g.extract 0 5, capDefault),
    ("gzip : ID2 abîmé", Fmt.gzip, flipBit g 1 0x01, capDefault),
    ("gzip : CM = 9", Fmt.gzip, g.set! 2 9, capDefault),
    ("gzip : 100 octets de charge coupés", Fmt.gzip, g.extract 0 (g.size - 108), capDefault),
    ("gzip : queue tronquée de 3 octets", Fmt.gzip, g.extract 0 (g.size - 3), capDefault),
    ("gzip : CRC-32 abîmé", Fmt.gzip, flipBit g (g.size - 8) 0x01, capDefault),
    ("gzip : ISIZE abîmé", Fmt.gzip, flipBit g (g.size - 4) 0x01, capDefault),
    ("gzip : un octet de charge retourné", Fmt.gzip, flipBit g gMid 0x01, capDefault),
    ("gzip : plafond = taille - 1", Fmt.gzip, g, cap - 1),
    ("gzip : plafond = taille", Fmt.gzip, g, cap)]
  IO.println s!"{s.name}, niveau {level} : flux zlib {z.size} octets, flux gzip {g.size} octets"
  for (label, fmt, stream, lim) in cases do
    IO.println (pad label 52 ++ " -> " ++ verdict (decodeWith fmt stream lim))

def cmdBound (s : Sample) (level : UInt8) : IO Unit := do
  IO.println s!"{s.name} : {s.data.size} octets, niveau {level}"
  let caps := [0, s.data.size / 2, s.data.size - 1, s.data.size, s.data.size + 1]
  for fmt in [Fmt.zlib, Fmt.gzip] do
    let c := encodeWith fmt s.data level
    IO.println (pad fmt.label 6 ++ pad "plafond" 10 ++ pad "taille <= plafond" 20 ++ "décodeur de l'énoncé")
    for lim in caps do
      IO.println (pad "" 6 ++ pad (toString lim) 10 ++ pad (toString (decide (s.data.size ≤ lim))) 20
        ++ verdict (decodeProved fmt c lim))

private def interopNames : List String := ["horla-16k", "alea-16k"]
private def interopLevels : List UInt8 := [1, 6]
private def interopFmts : List Fmt := [Fmt.zlib, Fmt.gzip]

private def leanFile (dir : String) (name : String) (fmt : Fmt) (level : UInt8) : String :=
  s!"{dir}/lean-{name}.{fmt.label}-L{level}"

private def pythonFile (dir : String) (name : String) (fmt : Fmt) (level : UInt8) : String :=
  s!"{dir}/py-{name}.{fmt.label}-L{level}"

/-- Côté Lean : écrit les échantillons et les flux que `lean-zip` compresse. -/
def cmdInteropWrite (dir : String) : IO Unit := do
  let (_, samples) ← buildSamples
  IO.FS.createDirAll dir
  for name in interopNames do
    let s ← findSample samples name
    IO.FS.writeBinFile { toString := s!"{dir}/{name}.bin" } s.data
    for level in interopLevels do
      for fmt in interopFmts do
        let out := encodeWith fmt s.data level
        IO.FS.writeBinFile { toString := leanFile dir name fmt level } out
        IO.println s!"écrit {leanFile dir name fmt level} : {s.data.size} -> {out.size} octets"

/-- Côté Lean : relit les flux que Python a compressés, et les décode. -/
def cmdInteropVerify (dir : String) : IO UInt32 := do
  let (_, samples) ← buildSamples
  let mut bad := 0
  IO.println (pad "échantillon" 13 ++ pad "format" 7 ++ pad "niv" 5 ++ pad "compressé" 12
    ++ pad "décodé" 10 ++ "identique à l'original")
  for name in interopNames do
    let s ← findSample samples name
    for level in interopLevels do
      for fmt in interopFmts do
        let f := pythonFile dir name fmt level
        let stream ← IO.FS.readBinFile { toString := f }
        let back := decodeWith fmt stream capDefault
        let same := match back with
          | .ok d => d == s.data
          | .error _ => false
        if !same then bad := bad + 1
        let decoded := match back with
          | .ok d => toString d.size
          | .error e => "erreur : " ++ e
        IO.println (pad s.name 13 ++ pad fmt.label 7 ++ pad (toString level) 5 ++ pad (toString stream.size) 12
          ++ pad decoded 10 ++ oui same)
  return if bad == 0 then 0 else 1

private def usage : IO Unit := do
  IO.println "deflate_cli <commande>"
  IO.println "  corpus                          les échantillons et leur CRC-32"
  IO.println "  checksums <mot>                 CRC-32 et Adler-32 d'un mot, par le code compilé"
  IO.println "  roundtrip                       brut, zlib, gzip : tailles et aller-retour, niveaux 1 et 6"
  IO.println "  sizes <échantillon> [niveaux]   tailles compressées par niveau (défaut : 0 1 6)"
  IO.println "  stocke <octets>                 tailles du flux de niveau 0 de n octets pseudo-aléatoires (exercice 2)"
  IO.println "  header <zlib|gzip|brut> <niveau> <échantillon>"
  IO.println "                                  en-tête, queue et champs du cadrage"
  IO.println "  errors <échantillon> <niveau>   flux tronqués, altérés, plafond trop petit"
  IO.println "  bound <échantillon> <niveau>    le plafond de sortie autour de la taille exacte"
  IO.println "  interop-write <répertoire>      échantillons et flux compressés par lean-zip"
  IO.println "  interop-verify <répertoire>     décodage des flux compressés par Python"

def run (args : List String) : IO UInt32 := do
  match args with
  | ["corpus"] => cmdCorpus; return 0
  | ["checksums", word] => cmdChecksums word; return 0
  | ["roundtrip"] => cmdRoundtrip; return 0
  | ["sizes", name] => cmdSizes name [0, 1, 6]; return 0
  | "sizes" :: name :: levels => cmdSizes name (← levels.mapM parseLevel); return 0
  | ["stocke", n] =>
    match n.toNat? with
    | some 0 => throw (IO.userError "le nombre d'octets est supérieur à 0")
    | some m =>
      cmdStocke m
      return 0
    | none => throw (IO.userError s!"nombre d'octets illisible : {n}")
  | ["header", fmt, level, name] =>
    let (_, samples) ← buildSamples
    cmdHeader (← parseFmt fmt) (← parseLevel level) (← findSample samples name)
    return 0
  | ["errors", name, level] =>
    let (_, samples) ← buildSamples
    cmdErrors (← findSample samples name) (← parseLevel level)
    return 0
  | ["bound", name, level] =>
    let (_, samples) ← buildSamples
    cmdBound (← findSample samples name) (← parseLevel level)
    return 0
  | ["interop-write", dir] => cmdInteropWrite dir; return 0
  | ["interop-verify", dir] => cmdInteropVerify dir
  | _ => usage; return 1

end CompressionDeflateCLI

/-- Point d'entrée de l'exécutable : Lake attend `main` à la racine du module. -/
def main (args : List String) : IO UInt32 := CompressionDeflateCLI.run args