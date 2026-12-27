# compression_lean — Codes préfixes et inégalité de Kraft, Lean 4

Lake Lean 4 (Mathlib) dédié de la série **Compression** — jumeau formel des
carnets Python `Compression-01-ShannonFano-Prefixe-Python.ipynb` (pli 1,
Shannon–Fano) et `Compression-02-HuffmanCanonique` (pli 2, Huffman canonique),
puis, par le module `Kolmogorov`, du cœur combinatoire de
`Compression-06-MDL-Kolmogorov`.
Décision **D4** de l'EPIC [#18706](https://github.com/jsboige/CoursIA/issues/18706) :
lake dédié `Compression_lean/`, mathlib seule.

[↑ Série Compression](../README.md) · [Hub Information et calcul](../../README.md)

Le pli 03c (DEFLATE, zlib et gzip) a son propre lake,
[Compression_deflate_lean](../Compression_deflate_lean/README.md) : toolchain
v4.37.0 dictée par sa dépendance `kim-em/lean-zip`, sans Mathlib. Ce lake-ci
n'en est pas le parent et ne l'importe pas.

## Comment lire ce README — Licence et Recherche

- **Vous venez des carnets Python** : commencez par les carnets compagnons
  ci-dessous. Ils importent les modules réels du lake et les font travailler par
  des `#eval` ; aucune définition n'y est recopiée.
- **Vous voulez les énoncés** : les sections « Module » décrivent chaque fichier
  du lake, du code préfixe (`PrefixCodes`) à la complexité de Kolmogorov
  (`Kolmogorov`), avec les théorèmes qu'il établit.
- **Vous voulez compiler** : la section « Build » donne la commande, la section
  « i18n » la convention des jumeaux FR et EN.

| Carnet | Ce qu'on y apprend | Public | Pour approfondir |
| --- | --- | --- | --- |
| [01b — Kraft et McMillan en Lean 4](Compression-01b-Kraft-McMillan-Lean.ipynb) | La somme de Kraft d'un arbre de code, saturée par le code `(1, 2, 3, 3)` du carnet 02 ; le décodage préfixe et son aller-retour exact ; la réciproque de McMillan, construite par le code canonique à partir de la seule bande de longueurs ; en annexe, l'arc Huffman du lake jusqu'à `huffman_optimal`. Les axiomes de chaque pilier sont imprimés, et un encart dit ce que Mathlib fournit déjà (l'inégalité) et ce que le lake ajoute (la direction constructive). | Licence ; après les carnets Python 01 et 02, kernel `lean4-wsl`. | Les exercices du carnet : prédire la somme de Kraft d'un arbre complet, décoder un flux tronqué, réaliser une bande de longueurs libre. |
| [06b — MDL et Kolmogorov en Lean 4](Compression-06b-MDLKolmogorov-Lean.ipynb) | Le cœur combinatoire du carnet Python 06, sans machine de Turing : l'inégalité de Kraft force une borne de comptage des mots courts, donc des données nommables, donc l'incompressibilité ; à modèle fixé, la part du modèle dans la facture MDL tend vers zéro. | Recherche ; après 01b et le carnet Python 06. | Les exercices du carnet : compter les données nommées en peu de bits, appliquer la borne d'incompressibilité, voir décroître la part du modèle quand les données grossissent. |

## Module `PrefixCodes` (pli 1/2)

1. **Arbres de codes** (`CodeTree`, `leafWords`) — un code binaire est vu
   comme un arbre fini : chaque feuille est un mot du code, chaque arête un
   bit. C'est la même structure que la coupe récursive de Shannon–Fano du
   carnet Python.
2. **`leafWords_prefixFree`** — les mots des feuilles d'un arbre forment
   toujours un **code préfixe** : le décodage glouton n'est jamais ambigu.
   Preuve structurelle par induction, les feuilles de sous-arbres différents
   divergeant au premier bit.
3. **`kraft_le_one`** — **inégalité de Kraft** sur les rationnels exacts :
   `kraftSum t ≤ 1`. Un nœud divise chaque poids par `2`
   (`kraftSum_node`), donc chaque étage de l'arbre partage le même budget
   unitaire — le partage binaire du budget que le carnet 01 pose en § 3
   (inégalité de Kraft).
4. **`kraft_full`** — l'arbre complet de profondeur `k` porte `2 ^ k`
   feuilles (`length_leafWords_full`) et **sature exactement** la borne :
   `kraftSum (full k) = 1`. Ancres exécutables `#eval` : le code fixe 2 bits
   et le code `(1, 2, 3, 3)` (`a=0, b=10, c=110, d=111`) valent tous deux
   exactement `1`.

Roadmap (plis suivants de #18706) : ~~théorème de McMillan (réciproque)~~
(livré, module `McMillan`), ~~trie canonique de Huffman~~ (livré, modules
`Huffman` et `Optimalite`), ~~optimalité de Huffman~~ (livrée, modules
`Appariement`, `Echange`, `Expansion`, `Feuilles`, `Soeurs`, `Descente`,
`DeuxMinima` puis `HuffmanOptimal`, refermée par la passerelle `SymbolCodec`
avec le carnet 02). L'arc complet est exécuté par l'annexe du carnet
compagnon.

## Module `Decode` (pli 2)

La **machine dynamique** complémentaire de `PrefixCodes` — ce que le carnet
Python du pli 2 (« tables de décodage ») fait à la main :

1. **`decode1`** — un pas de décodage : suivre les bits depuis la racine
   (`true` = gauche) jusqu'à la première feuille, rendre le mot consommé et
   le reste du flux ; `none` si le flux s'épuise en chemin.
2. **`decode1_sound` / `decode1_complete`** — le pas est exact : il rend
   `some (w, rest)` si et seulement si le flux commence par le mot de
   feuille `w` suivi de `rest`.
3. **`decode`** — décodage complet du flux (termine par `decode1_shorter` :
   un pas consomme au moins un bit hors racine-feuille ; le flux vide
   décode en message vide).
4. **`decode_encode`** — **round-trip** : décoder la concaténation d'une
   liste de mots de feuilles redonne exactement cette liste, dans l'ordre.
   Ancres `#eval` : message `a b c` du code `(1, 2, 3, 3)`, flux tronqué
   (`none`), round-trip intégral de `sf4` et `fixed2`.

## Module `McMillan` (pli 3)

La **réciproque de Kraft** — le sens « réalisation » du théorème de
Kraft–McMillan, la garantie qu'utilise le carnet Python `Compression-02`
quand il reconstruit un code depuis une table de longueurs :

1. **`bits`** — écriture binaire exacte d'un compteur sur `l` bits (MSB en
   tête) : longueur exacte, lecture des `k` bits de tête comme quotient,
   injectivité sous `2 ^ l`.
2. **`mass` / `Inv`** — la contrainte de Kraft remontée en entiers à
   l'échelle `2 ^ L` (`Σ 2 ^ (L - ℓᵢ) ≤ 2 ^ L`), et l'invariant de masse de
   la construction : compteur + masse restante ≤ `2 ^ L` (`inv_fits` : le
   compteur tient dans sa bande ; `inv_step` : le saut de compteur préserve
   l'invariant).
3. **`canon`** — le **code canonique** (Schwartz-Kallick) : longueurs triées
   croissantes, compteur initial `0`, et à chaque passage de `ℓᵢ` à `ℓᵢ₊₁`
   le saut `(c + 1) * 2 ^ (ℓᵢ₊₁ - ℓᵢ)` — on passe au-delà de tous les
   prolongements du mot précédent.
4. **`canon_spec`** — la sortie est **préfixe-libre** (le cœur :
   `not_prefix_of_jumps` — un compteur qui saute au-delà de la bande
   `[c * 2 ^ (ℓ - l), (c + 1) * 2 ^ (ℓ - l))` ne peut pas prolonger le mot
   court) et de **longueurs exactes**.
5. **`mcmillan_converse`** — toute bande de longueurs triée croissante et
   admissible est réalisée par un code préfixe. Ancres `#eval` : le code
   `(1, 2, 3, 3)` redonne `a=0, b=10, c=110, d=111` (Kraft saturé), le code
   fixe 2 bits remplit tout l'espace.

## Module `Kolmogorov` (pli 10)

Le **cœur combinatoire** de la complexité de Kolmogorov et du principe MDL,
tel que le carnet Python `Compression-06-MDL-Kolmogorov` le présente — **sans**
la couche de calculabilité (pas de machine de Turing, pas de décidabilité). On
modélise la « machine de nommage » par un **code préfixe** (réutilisant
`PrefixCodes`), et l'on montre que l'inégalité de Kraft force une borne de
comptage, qui à son tour force l'incompressibilité :

1. **`kraft_short_count`** — dans un code préfixe, au plus `2 ^ k` mots de
   longueur ≤ `k` : chaque mot court consomme `2 ^ (- |w|) ≥ 2 ^ (- k)` du
   budget unitaire de Kraft. **Importe** `PrefixCodes.kraft_le_one` (maison
   canonique, doctrine des lakes R4) au lieu de la redéfinir.
2. **`atMostK`** — au plus `2 ^ k` **données** nommables en ≤ `k` bits.
3. **`incompressible`** — sur `2 ^ n` données, au moins `2 ^ (n - 1)` exigent
   ≥ `n` bits : on ne peut pas tout compresser.
4. **`mdlModelShareTendsToZero`** — la facture MDL (modèle + données) : à
   modèle fixé, quand les données grossissent, la part du modèle tend vers `0`.

Zéro `sorry`, aucun axiome ad hoc — seule la fondation classique standard de
Mathlib (cf. l'annexe du carnet compagnon). Énoncés et tactiques en anglais
(compat Mathlib), docstrings en français (convention i18n #4980).

## Carnets compagnons

`Compression-01b-Kraft-McMillan-Lean.ipynb` (kernel `lean4-wsl`) importe les
modules **réels** du lake et les fait travailler : ancres `#eval` de Kraft
(`sf4`, `full k`), round-trip de décodage, construction `canon` / `mass`,
`#print axioms` des quatre théorèmes piliers (`mcmillan_converse`,
`canon_spec` et `kraft_le_one` dépendent de `propext`, `Classical.choice` et
`Quot.sound` ; `decode_encode` de `propext` et `Quot.sound` seulement), puis
en annexe l'arc Huffman complet : la construction et son coût (`huffman`,
`costW`, `cost_dot`), la loi de la fusion (`subst`, `huffman_expand`), les
mouvements locaux (`sisterPath`, `exchange_le`, `both_mins_to_bottom`), la
passerelle symboles (`SymbolCodec`) et le verdict `huffman_optimal` avec ses
axiomes — aucun `sorryAx`, aucun `native_decide`.

`Compression-06b-MDLKolmogorov-Lean.ipynb` (même kernel `lean4-wsl`) exécute
le module `Kolmogorov` : ancres `#eval` de la borne de comptage de Kraft
(`kraft_short_count`), du compte de données nommables (`atMostK`), de
l'incompressibilité (`incompressible`) et de la facture MDL
(`mdlModelShareTendsToZero`), avec en annexe le `#print axioms` du module
(0 `sorry`, aucun axiome ad hoc — la seule fondation classique standard de
Mathlib).

Placés dans `Compression_lean/` car le kernel détecte le `lakefile.lean`
ancêtre : leur répertoire est leur environnement. Exécution depuis la racine
du lake (`papermill -k lean4-wsl`).

## Approfondissements — Licence et Recherche

Les deux paliers lettres de la série sont les carnets compagnons ci-dessus :
[01b](Compression-01b-Kraft-McMillan-Lean.ipynb) pour les codes préfixes et la
réciproque de McMillan, [06b](Compression-06b-MDLKolmogorov-Lean.ipynb) pour le
cœur combinatoire de MDL. Au-delà d'eux, les directions suivantes sont déjà
amorcées dans ce README — les portes d'entrée existent, il suffit de les suivre.

- **La frontière avec Mathlib, déclarée** : au pin `db584cd6` (Mathlib 4.33), le
  module `Mathlib.InformationTheory.Coding.KraftMcMillan` porte déjà l'inégalité
  (`InformationTheory.kraft_mcmillan_inequality`, sur `ℝ`, pour un code
  uniquement décodable). Le lac ne la réimplante pas : il ajoute la direction
  constructive (`mcmillan_converse`, `canon_spec`) et une formalisation sur
  `CodeTree` aux rationnels exacts. Au même pin, l'arbre de Mathlib ne contient
  aucune occurrence de `PrefixFree` ni de `Huffman` : l'écart est donc un
  complément déclaré, l'organe natif étant invoqué là où il existe et le lac
  couvrant ce qu'il ne couvre pas.
- **La couche laissée dehors** : le module `Kolmogorov` s'arrête au cœur
  combinatoire — pas de machine de Turing, pas de décidabilité. Le prolongement
  passe par le carnet Python
  [06 — MDL et Kolmogorov](../Compression-06-MDL-Kolmogorov-Python.ipynb), puis
  par
  [Complexity-07 — séquences à complexité bornée](../../Complexity/Complexity-07-KolmogorovBornee-Sequences-Python.ipynb),
  qui retourne la question sur les séquences qu'une mémoire bornée peut écrire
  court.
- **Le jumeau anglais de l'arc Huffman** : la convention i18n (#4980, pattern A)
  ne couvre aujourd'hui que `PrefixCodes` et `SymbolCodec` ; les modules de l'arc
  Huffman (`Huffman`, `Optimalite`, `Appariement`, `Soeurs`, `Descente`,
  `DeuxMinima`, `Echange`, `Expansion`, `HuffmanOptimal`) restent FR-only. Le
  palier ouvert est là : un miroir `_en` auto-contenu par module, mêmes énoncés,
  mêmes preuves, seule la prose change — vérifié par
  `python scripts/lean/check_i18n_siblings.py --all`.
- **L'annexe exécutable** : l'annexe Huffman du carnet 01b exécute l'arc entier
  sur la bande de fréquences `(4, 2, 1, 1)` et imprime les axiomes du verdict
  `huffman_optimal` — aucun `sorryAx`, aucun `native_decide`. C'est le point
  d'entrée pour qui veut suivre la preuve d'optimalité pas à pas plutôt que la
  lire comme un résultat.

## Build

```bash
lake build   # tous les modules du lake : PrefixCodes FR + EN, Decode, McMillan, l'arc Huffman (Huffman ... HuffmanOptimal), SymbolCodec FR + EN et Kolmogorov, 0 sorry
```

## i18n (convention #4980, pattern A)

`PrefixCodes.lean` (namespace `CompressionLean`, docstrings FR) et
`PrefixCodes_en.lean` (namespace `CompressionLean_en`, docstrings EN) sont
des miroirs auto-contenus : mêmes énoncés et preuves, seule la prose diffère.
La passerelle suit le même pattern de jumeaux : `SymbolCodec.lean` (FR) et
`SymbolCodec_en.lean` (EN, miroir auto-contenu). Les autres modules de l'arc
Huffman restent FR-only à ce jour.
Vérification : `python scripts/lean/check_i18n_siblings.py --all`.
