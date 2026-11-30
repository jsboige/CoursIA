# P4 identification de la trace : (37) exhibée, phrase de prose réfutée

**Issue** : #19452 (brique P4, branchement nommé par la P3) · **Pin amont** : `37a9b72`
**Suite directe** : P1+ ground truth (#22034) → P2 arbitrage (#21834) → P3 oracle (#25665) → **ce document**.
**Script** : `scripts/cartier_miller/verify_trace_identification.py` ·
**Sortie** : `scripts/cartier_miller/example_results/p4_trace_identification.json`.

## Ce qui manquait

La P3 a couvert la **suite binomiale** du manuscrit ((32)–(36)) : récurrences, certificat de
téléscopage, point de quart. Mais le versant **elliptique** de la même section n'avait jamais été
confronté à une exécution. Le fichier Lean de la campagne le dit lui-même — la suite prévue est
nommée, non établie :

> *« Non établi ici, et à ne pas lire dans ces énoncés : l'identification de `U_p` à la somme de
> coefficients de l'évaluation de Cartier–Miller, **l'égalité de `a_n` avec la trace de Frobenius
> de la courbe d'invariant `j = 1728`**, et tout énoncé sur les courbes elliptiques. »*
> — `CartierMillerCoefficients.lean`, en-tête de portée

Ce document comble ce trou : la trace de Frobenius est calculée **indépendamment** de toute
préparation de Cornacchia, confrontée à la congruence (37) du manuscrit, et la phrase de prose
qui en déduit la trace à partir de `a_n` est **réfutée** sur 35 des 43 premiers du ground truth.

## Méthode

Deux méthodes de trace **indépendantes**, dont aucune ne passe par Cornacchia :

| Méthode | Formule | Coût |
|---|---|---|
| Comptage de points | `#E(F_p) = 1 + Σ_x #{y : y² = x³ + x}`, puis `τ_p = p + 1 − #E(F_p)` | O(p) |
| Somme de caractères | `τ_p = −Σ_x χ(x³ + x)` | O(p log p) |

La coordonnée de Gauss `u` est recalculée par sommation de deux carrés (`p = u² + q²`, `q` pair,
`u` impair), avec la normalisation du manuscrit `u ≡ 1 (mod 4)` — le signe de `u` porte la
convention. `C(2n,n)` et `a_n = C(2n,n)·8⁻ⁿ` sont recalculés par `math.comb`, indépendamment de la
récurrence vendoriée de la P3 — et **recoupés** avec elle (43/43), pour que les deux briques ne
puissent pas diverger silencieusement.

Le périmètre est celui du §7 : les **43 premiers `p ≡ 1 (mod 4)`** du ground truth P1+ (92
premiers, `range(7,500) ∩ is_prime`), pour lesquels le point de quart `n = (p−1)/4` existe.

## Résultats

| Énoncé | Vérifications | Désaccords |
|---|---|---|
| Les deux méthodes de trace coïncident | 43 | **0** |
| `τ` paire et `|τ| ≤ 2√p` (Hasse) | 43 | **0** |
| `τ = 2u` (trace CM, `u ≡ 1 (mod 4)`) | 43 | **0** |
| (37) `C(2n,n) ≡ 2u (mod p)` | 43 | **0** |
| (37) `a_n ≡ 2u·8⁻ⁿ (mod p)` | 43 | **0** |
| `a_n` cohérent avec la récurrence P3 | 43 | **0** |
| **Énoncé corrigé** — `τ` = unique entier **pair** de l'intervalle de Hasse de résidu `C(2n,n)` | 43 | **0** |
| **Phrase du manuscrit** — `τ` = unique entier pair de l'intervalle de Hasse de résidu `a_n` | **8** | **35** |
| L'objet **désigné** par la phrase existe (entier pair de l'intervalle de Hasse de résidu `a_n`) | 43 | **0** |

`status: passed`. La borne de Hasse est respectée partout (max `|τ|/√p` = 1,9863 < 2).

## La phrase de prose, et sa réfutation

Le manuscrit (§7, PDF archivé) écrit, verbatim :

> *« The trace is the unique even integer in the Hasse interval with residue `a_n`. If `ā_n ∈
> {0,…,p−1}` is its least nonnegative residue, it is `ā_n` when that residue is even, and `ā_n − p`
> otherwise. »*

**Cette phrase est fausse en général.** Elle n'est pas une approximation : elle est fausse sur 35
des 43 premiers testés, y compris **au premier même du manuscrit** (`p = 97`).

### Pourquoi — la forme exacte du défaut

La trace est `τ = 2u` (donnée CM), et (37) donne `a_n ≡ 2u·8⁻ⁿ (mod p)`. Donc

```
τ ≡ 2u ≡ a_n·8ⁿ   (mod p)
```

et, `a_n` étant inversible modulo `p` :

```
τ ≡ a_n (mod p)   ⟺   8ⁿ ≡ 1 (mod p)
```

La phrase du manuscrit affirme `τ ≡ a_n (mod p)`. **Elle est donc vraie exactement sur les
premiers où `8ⁿ ≡ 1 (mod p)`, et fausse partout ailleurs.** Ce n'est pas une postulation : le
script vérifie l'équivalence **premier par premier** (43/43 coïncidences), et les deux populations
sont **identiques** — 8 et 8 :

| | Population |
|---|---|
| Premiers où la recette du manuscrit rend la trace | 8 — `73, 89, 113, 233, 257, 281, 337, 353` |
| Premiers où `8ⁿ ≡ 1 (mod p)` | 8 — **les mêmes** |

### Contre-exemples

| `p` | `n` | `a_n` | recette du manuscrit | trace mesurée | `C(2n,n)` | `8ⁿ mod p` |
|---|---|---|---|---|---|---|
| 13 | 3 | 4 | 4 | **−6** | 7 | 5 |
| 17 | 4 | 15 | −2 | **2** | 2 | 16 |
| 29 | 7 | 4 | 4 | **10** | 10 | 17 |
| 97 *(cas du papier)* | 24 | 79 | **−18** | **+18** | 18 | 38 |

### L'objet de la phrase existe : c'est l'identification qui échoue

L'intervalle de Hasse est `[−2√p, 2√p]`, c'est-à-dire exactement les entiers
`[−isqrt(4p), +isqrt(4p)]` — un calcul entier, sans flottant. Il ne contient **pas** un
représentant de chaque classe de résidu : mesuré sur le corpus, la classe de `C(2n,n)` a **un**
représentant dans l'intervalle sur 42 premiers sur 43, et **deux** sur `p = 13` (`−6` et `7`, de
parités opposées — donc un seul d'entre eux est pair) ; la classe de `a_n` en a **un** sur 43/43,
et il est pair. **L'objet que la phrase désigne existe donc partout (43/43).**

Ce qui échoue n'est pas l'existence de l'objet, c'est son **identification** : l'objet désigné
n'est la trace que sur **8 des 43** premiers — exactement l'ensemble où `8ⁿ ≡ 1 (mod p)`.

Et l'intervalle ne rencontre même pas toutes les classes : pour `p = 29` il ne contient que 21
entiers pour 29 classes (8 classes absentes), pour `p = 41` que 25 pour 41 (16 absentes).

> **Note de correction.** Une version antérieure de l'instrument balayait **au-delà** de
> l'intervalle (`2·isqrt(p)+3`) et rendait `−9` pour `p = 13` — hors de `[−7, 7]`. De là venait le
> « 42/43 en présence de l'objet » que portait la version précédente de ce document. Le défaut était
> dans l'instrument, pas dans la phrase : l'assertion est **republiée** ci-dessus, et le test
> correspondant couvre désormais la **propriété** (`|k| ≤ 2√p`), pas la valeur `−9`.

## L'énoncé corrigé

Ce qui tient partout, et qui se lit directement dans la **première moitié** de (37) :

> **La trace est l'unique entier pair de l'intervalle de Hasse de résidu `C(2n,n)`**, comme l'annonce
> le manuscrit pour toute courbe de `j = 1728` à 2-torsion rationnelle non nulle.

« Unique » y est bien défini : la classe de `C(2n,n)` porte **au plus deux** représentants dans
l'intervalle (deux seulement pour `p = 13` : `−6` et `7`), et deux représentants d'une même classe
ont toujours des parités opposées (`p` impair) — donc **exactement un** est pair. Mesuré : 43/43,
le cas `p = 13` compris.

Autrement dit : `a_n` **ne suffit pas** à déterminer la trace ; il faut `a_n·8ⁿ ≡ C(2n,n)`, ou
la coordonnée de Gauss. La phrase du manuscrit **efface le facteur `8ⁿ`**.

## Contrôles — l'instrument peut dire non

- **Positif** : le cas chiffré du manuscrit (`p = 97`, `n = 24`, `a_n = 79`, `B_n = 33`,
  `U_p(n) = 43`) est reproduit ; la trace mesurée vaut `+18`, la recette du manuscrit rend `−18`.
- **Négatif 1** — traiter `y² = x³ − x` comme le modèle canonique : la trace jumelle coïncide
  avec `2u` sur **20/43** seulement (les 23 autres sont son opposé) → la convention de signe
  discrimine le modèle.
- **Négatif 2** — inverser le signe de l'exposant (`a_n = τ·8⁺ⁿ`) : ne tient que sur **20/43**.
- **Négatif 3** — évaluer l'énoncé corrigé contre la trace de la **mauvaise courbe** : ne tient
  que sur **20/43**.
- **Négatif 4** — évaluer l'énoncé corrigé avec le représentant **minimal non négatif** au lieu
  du représentant de l'intervalle de Hasse : ne tient que sur **25/43**.

Un contrôle qui ne diverge pas ferait sortir le script en code 2 : l'instrument ne mesurerait rien.

## Portée honnête — ce que ceci n'établit pas

- Ceci **ne prouve rien**. La brique formelle reste due : l'identification
  `a_n = trace de Frobenius` doit être un livrable **Lean** (comme les briques P2/P3 de la
  campagne). Ce fichier n'est que l'**oracle numérique indépendant** que cette brique pourra
  citer — jamais sa preuve. La garde permanente du P2 §3 (*validation numérique ≠ preuve*) tient
  ici sans exception.
- La réfutation porte sur **une phrase de prose**, pas sur (37) : les deux moitiés de (37) sont
  **exhibées** sur 43/43 et ne sont pas en cause. La congruence de Gauss elle-même n'est pas
  contestée.
- Le statut du manuscrit reste **ce qu'il est** : preprint non référé, assisté IA
  (auto-déclaré dans le PDF). Cette brique mesure une phrase ; elle ne change pas la nature du
  texte, et ne préjuge pas de la valeur de la méthode.
- La courbe `y² = x³ + x` est celle qui porte la convention `u ≡ 1 (mod 4)` du manuscrit
  (43/43) ; la courbe jumelle `y² = x³ − x` a la trace opposée dans 23 cas sur 43. La
  convention de signe **sélectionne** le modèle : c'est un résultat, pas une hypothèse.

## Suite

1. **Brique Lean** : l'identification formelle `a_n ↔ trace de Frobenius` sur la courbe de
   `j = 1728`, en s'appuyant sur `CartierMillerCoefficients.lean` (récurrences déjà formelles)
   et sur la théorie CM de Mathlib ; cet oracle en est le vérificateur indépendant.
2. **Tracer la phrase dans le fil de #19452** : l'énoncé operational exact (trace = représentant
   de Hasse de `C(2n,n)`) pour que la suite de la campagne parte de la bonne base.
3. Les deux autres branchements nommés par la P3 restent ouverts : l'identification de `U_p` à
   la somme de coefficients, et le contenu cohomologique au-delà de la trace (que le manuscrit
   lui-même declines à trancher — « beyond the trace »).
