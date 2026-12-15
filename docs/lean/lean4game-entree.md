# Lean 4 — Entrer par le jeu : la table « monde du jeu → chapitre de nos carnets »

> REFERENCE — vivante — dernière révision 2026-12-15

**Date :** 2026-11-29 · **Lane :** `myia-po-2026:CoursIA-3` · **EPIC :** [#24838](https://github.com/jsboige/CoursIA/issues/24838) (pli 1), fille [#29282](https://github.com/jsboige/CoursIA/issues/29282)
**Statut :** document **vivant** — l'inventaire et la table sont re-mesurés à chaque révision du jeu.

---

## 1. Ce que cette note fait, et ce qu'elle ne fait pas

L'EPIC [#24838](https://github.com/jsboige/CoursIA/issues/24838) ouvre son pli 1 sur le constat du mainteneur :

> « Notre curriculum Lean est dense, mais la progression pédagogique reste assez discutable. On passe d'une présentation assez sommaire du fonctionnement de base et des tactiques à l'usage en agentique, pas forcément très facile d'accès […] »`

Sa fille 1.1 demande **d'installer et de lancer le jeu officiel en local**, puis de **cartographier le monde du jeu vers les chapitres de nos carnets**.

Cette note livre la cartographie, **mesurée des deux côtés** :

- côté jeu : les 9 mondes et les **79 niveaux publiés** du Natural Number Game version 4 (NNG4), extraits du clone local (fichiers de niveaux et énoncés de `Statement`) — **mesure datée, recalculée par la commande du §9** et jamais recopiée d'une note à l'autre ;
- côté carnets : les sections de `Lean-01` → `Lean-06` (+ `Lean-03b`), extraites des carnets sur `origin/main`.

Elle livre aussi l'**outillage** qui rend l'entrée possible : [`scripts/lean/install_lean4game.py`](../../scripts/lean/install_lean4game.py) installe et lance le jeu en une commande.

**Ce qu'elle ne fait pas** : elle n'écrit pas le carnet `Lean-00`. Le **veto carnets du 2026-11-03** est actif (548 issues ouvertes > 400 au 29/11) ; l'EPIC y est soumise explicitement. Le § 8 tient donc le cahier des charges du carnet, écrit maintenant, pour l'ouvrir quand le veto tombe.

---

## 2. Le jeu retenu, et pourquoi celui-là

Le serveur [`leanprover-community/lean4game`](https://github.com/leanprover-community/lean4game) (**GPL-3.0**) héberge **onze jeux** — sa table « Contact », dans le **README du dépôt serveur** (et non dans `server/config.json`), les liste tous avec leur dépôt et leur mainteneur. Deux jeux se détachent pour un débutant qui n'a jamais manipulé Lean :

| Jeu | Dépôt | Ce que c'est |
|---|---|---|
| **Natural Number Game 4** | [`leanprover-community/nng4`](https://github.com/leanprover-community/nng4) | « The classical introduction game for Lean » (texte du serveur lui-même). Reconstruit la théorie des naturels **depuis les axiomes de Peano**, par Levels. |
| Reintroduction to Proofs | [`emilyriehl/ReintroductionToProofs`](https://github.com/emilyriehl/ReintroductionToProofs) | séminaire de 1ʳᵉ année (Johns Hopkins), **MIT** |

NNG4 est retenu ici pour trois raisons mesurées :

1. c'est le **premier jeu « featured »** de la configuration du serveur (`server/config.json`, dont `featuredGames` ne liste que **huit** entrées — les onze jeux du paragraphe précédent sont ceux de la table « Contact » du README), donc le premier que le serveur officiel met en avant ;
2. son monde d'entrée a pour **boss `2 + 2 = 4`** : le seuil est minimal, et le joueur n'a rien à installer « pour de vrai » — le jeu porte son environnement ;
3. il construit **son propre type `MyNat`** (`Game/MyNat/Definition.lean`, axiomes de Peano dans `Game/MyNat/PeanoAxioms.lean`) : le joueur manipule un type inductif dès le premier monde, sans le savoir nommer.

`ReintroductionToProofs` reste la bonne échelle pour la **fille 1.2** (la sortie du jeu vers un lac personnel), qui s'appuie explicitement sur elle. Les deux ne se recouvrent pas : NNG4 fait *manipuler*, Riehl fait *lire*.

**Licence.** Le serveur est GPL-3.0 : il est **lié** (URL officielles), jamais vendorisé, jamais revendu — la contrainte du pli 1 est respectée par construction, et l'outillage ne fait qu'`git clone`. Le dépôt NNG4 est sous licence **Apache-2.0** (`LICENSE` du dépôt ; API GitHub : `spdx_id: Apache-2.0`) ; le dépôt `lean4game` est GPL-3.0. Apache-2.0 est une licence **à copyleft faible** : elle impose la mention de licence et la conservation des notices de copyright en cas de redistribution, mais elle est compatible avec l'usage lié — ce que le pli 1 autorise. Rien de ce qui suit ne recopie leur code : on en distille la **structure** (l'ordre des mondes, ce que le jeu cache), ce que le pli 1 autorise explicitement ; aucune redistribution n'est effectuée, donc aucune obligation de notice n'est déclenchée.

---

## 3. Installer et lancer : la recette, et les deux faits qu'elle ne dit pas

La documentation du jeu (`doc/game/running_locally.md` du serveur) décrit l'installation ; ce qu'elle ne dit pas, c'est **ce qu'il faut pour que ça marche**. Deux faits mesurés sur le code du serveur :

1. **Le dossier du jeu doit être un frère du dossier du serveur.** `server/src/gameData.ts` calcule `REPO_PARENT_DIR = resolve(import.meta.dirname, '..', '..', '..')` et, **en mode développement**, liste comme jeux « local » les sous-dossiers de ce répertoire parent. Un jeu cloné ailleurs n'est pas vu.
2. **Le mode développement est obligatoire pour un jeu local** : `requireGame` ne sert le `owner: 'local'` que si `isDevMode()` (c'est-à-dire `NODE_ENV=development`), et c'est ce mode qui désactive le bac à sable bubblewrap (`server/src/lean/sandbox.ts`) — sans quoi `lake serve` ne se lance pas sous Windows.

Le script [`scripts/lean/install_lean4game.py`](../../scripts/lean/install_lean4game.py) encode ces deux faits :

```bash
python scripts/lean/install_lean4game.py            # installe, lance, vérifie
python scripts/lean/install_lean4game.py --no-launch  # installation seule
python scripts/lean/install_lean4game.py --verify-only  # vérifie une pile déjà lancée
```

Le script : clone les deux dépôts officiels sous une racine commune (`~/.cache/lean4game` par défaut, le jeu **à côté** du serveur), fait le `lake update -R`, récupère le cache Mathlib, compile le jeu (`lake build`), installe les dépendances node du serveur, lance la pile en mode développement, puis **mesure** que le jeu répond : `/api/games` doit lister `local/<dossier-du-jeu>`, et la lecture de `/api/data/local/<jeu>/level/Tutorial/1` doit renvoyer un niveau non vide.

> **L'identifiant de niveau est son numéro, pas son nom de fichier.** Les données de jeu produites par le build sont nommées `level__<Monde>__<numéro>.json` : l'API attend donc `/level/Tutorial/1`, et non `/level/Tutorial/L01rfl` (`L01rfl` est le nom du fichier **source** `Game/Levels/Tutorial/L01rfl.lean`, pas la clé servie). Se tromper donne un `{"error":"Not found"}` trompeur.

Vérification : le script est *fourni*, mais la recette qu'il encode a été **exécutée à la main** sur cette machine avant d'être écrite — et son chemin de vérification a ensuite été rejoué **contre la pile en marche**.

### 3.1 La recette, exécutée et mesurée (2026-11-29)

| Étape | Mesure |
|---|---|
| `lake update -R` (dépendances du jeu) | 11 paquets récupérés, dont `mathlib`, `GameServer` (hhu-adam), `aesop`, `batteries` |
| `lake exe cache get` | neuf mille cent dix-sept fichiers de cache Mathlib téléchargés |
| `lake build` | **Build completed successfully** ; `.lake/gamedata/` produit, dont les données `level__<Monde>__<n>.json` des mondes publiés |
| `npm install` (client + serveur) | 443 paquets installés |
| `npm start` (mode développement) | client sur `http://localhost:3000` (**HTTP 200**), API sur `http://localhost:8000` |
| `/api/games` | le jeu local est listé : `owner: local`, `repo: nng4-probe` — **le nom du dossier est l'identifiant** ; la tuile annonce elle-même `worlds: 9`, `levels: 79`, et neuf langues (`fr` comprise) |
| `/api/data/local/nng4-probe/game` | **9 mondes, 79 niveaux** servis — exactement l'inventaire mesuré sur les sources (§ 4) : les deux mesures concordent |
| `POST /api/lean/start/local/nng4-probe` | instance Lean démarrée (`lake serve` dans le dossier du jeu), statut `running` |
| `POST /api/lean/instances/<id>/check` | **preuve du premier niveau acceptée** : `{"completed": true}` pour la tactique `rfl` sur `37 * x + q = 37 * x + q` |

Le jeu est donc **jouable en local**, pas seulement compilable : une preuve est réelle, écrite dans l'interface du joueur, et vérifiée par Lean dans le dossier du jeu.

Deux réserves honnêtes, à ne pas confondre avec un succès complet :

- la **pile a été testée sur Windows** (`elan` natif, Node 22, sans bubblewrap — le mode développement le désactive) ; la recette Docker du serveur (`.devcontainer`, image `ubuntu:22.04`) n'a pas été rejouée ;
- le nom du dossier du jeu est l'identifiant servi (`/local/<dossier>`) : un dossier `nng4-probe` est servi sous ce nom, un dossier `nng4` sous `nng4`. C'est le script qui choisit le nom, et donc l'URL.


---

## 4. L'inventaire, mesuré

Sur le clone local de NNG4 (`lean-toolchain` : `leanprover/lean4:v4.36.0`, identique à la toolchain `elan` de la machine). **Ces chiffres sont une mesure datée, pas une constante** : la commande du §9 les recalcule depuis les sources du jeu, sans liste de mondes codée en dur ; si elle diverge de cette table, c'est la table qui se met à jour.

| Repère | Mesure |
|---|---|
| Mondes jouables (importés par `Game.lean`) | **9** |
| Fichiers de niveaux présents (`.lean` sous `Game/Levels/` des 9 mondes jouables) | **96** |
| Niveaux **publiés** (importés par le fichier de monde) | **79** |
| Niveaux présents mais non publiés (`LessOrEqual/Level_*.lean`) | **17** |
| Monde d'entrée | `Tutorial`, boss `2 + 2 = 4` |
| Build | `lake build` → `.lake/gamedata/` (données de jeu produites par la commande `MakeGame`) |

Le compte **96** se lit monde par monde : `Tutorial` 8, `Addition` 5, `Multiplication` 9, `Power` 10, `Implication` 11, `AdvAddition` 6, `LessOrEqual` **28**, `AdvMultiplication` 10, `Algorithm` 9. Le compte **79** est le nombre de ces fichiers qu'un monde importe effectivement ; l'écart de **17** est le bloc `LessOrEqual/Level_*.lean`, importé par aucun monde.

> **Les dix-sept non publiés ne sont pas dix-sept placeholders vides.** `Level_1`, `Level_2` et `Level_3` portent un **énoncé réel** (`x ≤ 1 + x` avec la tactique `use` ; `x ≤ x` ; `a ≤ b → a ≤ succ b` démontré par `rcases` sur `⟨c, hc⟩`), ce sont des **niveaux en préparation**. La précision vaut sur la preuve aussi : `Level_2` est complet (`use 0` ; `rw [add_zero]` ; `rfl`), `Level_1` s'appuie sur un axiome local `TMP.add_comm`, `Level_3` se termine sur un `sorry`. Les quatorze autres (`Level_4` → `Level_17`) sont des stubs : `Statement : true := by trivial`.

> **Deux noms pour le même monde — `LessOrEqual` et `Inequality`.** Le monde s'appelle `LessOrEqual` **dans les sources** : `Game/Levels/LessOrEqual.lean` déclare `World "LessOrEqual"`, et les onze fichiers publiés `L01…L11` portent le même `World "LessOrEqual"`. Mais les dix-sept fichiers `Level_*.lean` de ce même dossier déclarent `World "Inequality"` — c'est le nom sous lequel le jeu expose ce monde dans l'API. Les deux noms coexistent donc dans le dépôt, pour le même monde. Toute reproduction doit le dire : la table de correspondance ci-dessous nomme le monde `LessOrEqual` (nom du fichier source), l'API répond sous `Inequality` pour les niveaux concernés. Le script d'installation, lui, interroge `/api/data/local/<id>/level/Tutorial/1` — le monde `Tutorial`, où la dualité ne se pose pas.

| Monde | Niveaux publiés | Ce que le monde ajoute |
|---|---:|---|
| `Tutorial` | 8 | `rfl`, `rw`, réécriture en arrière, précision de réécriture ; boss `2 + 2 = 4` |
| `Addition` | 5 | l'**induction** : `zero_add`, `succ_add`, `add_comm` (boss), `add_assoc`, `add_right_comm` |
| `Multiplication` | 9 | induction à nouveau, `mul_comm` (boss), `mul_assoc` ; réécriture en boucle (`repeat rw`) |
| `Power` | 10 | `pow` par induction ; identité remarquable ; boss **Fermat's Last Theorem** (niveau sans solution : `xyzzy`) |
| `Implication` | 11 | `exact`, `apply`, `intro`, injectivité de `succ`, `≠`, `False` |
| `AdvAddition` | 6 | annulation (`add_right_cancel`, `add_left_cancel`), lemmes d'égalité |
| `LessOrEqual` | 11 | la relation `≤` **définie par un `∃`** : `use` (témoin), `cases` sur une hypothèse, `Or` |
| `AdvMultiplication` | 10 | `∃ n, a = succ n`, annulation multiplicative, disjonctions |
| `Algorithm` | 9 | `pred`, `is_zero`, `decide` ; une tactique **du jeu** (`simp_add`) |

---

## 5. La table de correspondance, complète

Lecture des colonnes : **ce que le joueur manipule** (le jeu, sans explication) → **ce que le carnet explicite** (le nom, la syntaxe, la règle).

### 5.1 `Tutorial` — la main sur deux tactiques

| Niveau | Titre du jeu | Ce que le joueur manipule | Ce que nos carnets explicitent |
|---|---|---|---|
| `L01rfl` | The rfl tactic | `37 * x + q = 37 * x + q` — la première preuve de sa vie | `Lean-05` §2.5 — `rfl`, réflexivité de `Eq` |
| `L02rw` | the rw tactic | réécrire `y` en `x + 7` grâce à une égalité de l'hypothèse | `Lean-05` §5 — `rw` et ses lemmes |
| `L03two_eq_ss0` | Numbers | `2 = succ (succ 0)` : le « 2 » n'est pas `succ (succ 0)` | `Lean-02` §1.1 — `Nat.succ`, le `2` comme notation ; `Lean-05` §6 — `simp` unfolds |
| `L04rw_backwards` | rewriting backwards | réécrire dans l'autre sens (`←`) | `Lean-05` §5 — `rw [← h]` |
| `L05add_zero` | Adding zero | `a + (b + 0) + (c + 0) = a + b + c` | `Lean-05` §5–§6 — réécriture et simplification |
| `L06add_zero2` | Precision rewriting | réécrire **une seule** occurrence (`nth_rewrite`) | `Lean-05` §5.3 — `rw … at` (notre série ne couvre pas `nth_rewrite` : § 7) |
| `L07add_succ` | add_succ | `succ n = n + 1` | `Lean-05` §5 |
| `L08` | 2+2=4 | composer `nth_rewrite`, `rw`, `rfl` | `Lean-05` §7 — structuration des preuves |

### 5.2 `Addition` — le passage à l'induction

| Niveau | Titre du jeu | Ce que le joueur manipule | Ce que nos carnets explicitent |
|---|---|---|---|
| `L01zero_add` | zero_add | `0 + n = n`, premier cas de récursion | `Lean-05` §8.1 — `induction` ; le type inductif lui-même : `Lean-02` |
| `L02succ_add` | succ_add | cas `succ` de la récursion | `Lean-05` §8.1 |
| `L03add_comm` | add_comm (level boss) | commutativité de `+` par induction + réécriture | `Lean-05` §8.1 ; en Mathlib c'est un lemme : `Lean-06` §3.1 (`ring`) |
| `L04add_assoc` | add_assoc | associativité, induction à trois variables | `Lean-05` §8.1 |
| `L05add_right_comm` | add_right_comm | réécriture chaînée (`rw [add_comm b, add_assoc]`) | `Lean-05` §5.2 |

### 5.3 `Multiplication` — l'induction qui devient une méthode

| Niveau | Titre du jeu | Ce que le joueur manipule | Ce que nos carnets explicitent |
|---|---|---|---|
| `L01mul_one` | mul_one | `m * 1 = m` | `Lean-05` §5 |
| `L02zero_mul` | zero_mul | `0 * m = 0` | `Lean-05` §5 |
| `L03succ_mul` | succ_mul | `succ a * b = a * b + b` | `Lean-05` §8.1 |
| `L04mul_comm` | mul_comm | commutativité de `*` (boss) | `Lean-05` §8.1 ; `Lean-06` §3.1 |
| `L05one_mul` | one_mul | déduire d'un lemme par réécriture multiple | `Lean-05` §5.2 |
| `L06two_mul` | two_mul | idem, en changeant la notation numérique | `Lean-05` §5.2 |
| `L07mul_add` | mul_add | distributivité, `induction` à cas imbriqués (`Branch`) | `Lean-05` §8.1 ; `Lean-06` §3.1 |
| `L08add_mul` | add_mul | réécriture en boucle (`repeat rw [mul_comm c]`) | `Lean-05` §5.2 (notre série ne couvre pas `repeat rw` : § 7) |
| `L09mul_assoc` | mul_assoc | associativité de `*` | `Lean-05` §8.1 |

### 5.4 `Power` — l'exponentiation, et la limite du jeu

| Niveau | Titre du jeu | Ce que le joueur manipule | Ce que nos carnets explicitent |
|---|---|---|---|
| `L01zero_pow_zero` | zero_pow_zero | `0 ^ 0 = 1` | `Lean-05` §5 |
| `L02zero_pow_succ` | zero_pow_succ | `0 ^ (succ m) = 0` | `Lean-05` §5 |
| `L03pow_one` | pow_one | `a ^ 1 = a` | `Lean-05` §5 |
| `L04one_pow` | one_pow | `1 ^ m = 1`, par induction | `Lean-05` §8.1 |
| `L05pow_two` | pow_two | `a ^ 2 = a * a` | `Lean-05` §5 |
| `L06pow_add` | pow_add | `a ^ (m + n) = a ^ m * a ^ n` | `Lean-05` §8.1 |
| `L07mul_pow` | mul_pow | `(a * b) ^ n = a ^ n * b ^ n` | `Lean-05` §8.1 |
| `L08pow_pow` | pow_pow | `(a ^ m) ^ n = a ^ (m * n)` | `Lean-05` §8.1 |
| `L09add_sq` | add_sq | identité remarquable | `Lean-06` §3.1 (`ring`) — en Mathlib, une ligne |
| `L10FLT` | Fermat's Last Theorem | **niveau sans solution** (`xyzzy`) : le jeu avoue sa limite | hors périmètre : c'est l'annonce des niveaux « hommage » de notre série (`Lean-12` → `Lean-41`) |

### 5.5 `Implication` — la logique entre dans le jeu

| Niveau | Titre du jeu | Ce que le joueur manipule | Ce que nos carnets explicitent |
|---|---|---|---|
| `L01exact` | The `exact` tactic | fournir une hypothèse qui est déjà la conclusion | `Lean-05` §2.1 — `exact` |
| `L02exact2` | `exact` practice | idem, avec `0 + x = 0 + y + 2` à simplifier | `Lean-05` §2.1 |
| `L03apply` | The `apply` tactic | `h2 : x = 37 → y = 42` déduit `y = 42` | `Lean-05` §2.3 — `apply` |
| `L04succ_inj` | succ_inj | injectivité du successeur | `Lean-05` §2.3 (`apply … at`) ; l'implication : `Lean-03` §2 |
| `L05succ_inj2` | Arguing backwards | raisonner à rebours, en réécrivant l'hypothèse | `Lean-05` §5 |
| `L06intro` | intro | `x = 37 → x = 37` : introduire l'hypothèse | `Lean-05` §2.2 et `Lean-04` §1.2 — `intro` |
| `L07intro2` | intro practice | `x + 1 = y + 1 → x = y` | `Lean-05` §2.2 |
| `L08ne` | ≠ | `h1 : x = y` et `h2 : x ≠ y` donnent `False` | `Lean-03` §5 — la négation est une implication vers `False` |
| `L09zero_ne_succ` | zero_ne_succ | `0 ≠ 1` | `Lean-03` §5 |
| `L10one_ne_zero` | 1 ≠ 0 | `symm` : renverser une égalité | `Lean-04` §6 — `symm` (notre série le présente dans le carnet des quantificateurs) |
| `L11` | 2 + 2 ≠ 5 | combinaison : `intro`, `rw … at h`, `apply … at h` | `Lean-05` §2–§5 |

### 5.6 `AdvAddition` — l'annulation

| Niveau | Titre du jeu | Ce que le joueur manipule | Ce que nos carnets explicitent |
|---|---|---|---|
| `L01add_right_cancel` | add_right_cancel | `a + n = b + n → a = b` | `Lean-05` §2.3 ; l'implication : `Lean-03` §2 |
| `L02add_left_cancel` | add_left_cancel | annulation à gauche, par `rw` + `intro` + `apply` | `Lean-05` §2–§5 |
| `L03add_left_eq_self` | add_left_eq_self | `x + y = y → x = 0` | `Lean-05` §2.3 |
| `L04add_right_eq_self` | add_right_eq_self | `x + y = x → y = 0` | `Lean-05` §2.3 |
| `L05add_right_eq_zero` | add_right_eq_zero | `a + b = 0 → a = 0` | `Lean-05` §2.3 |
| `L06add_left_eq_zero` | add_left_eq_zero | `a + b = 0 → b = 0` | `Lean-05` §2.3 |

### 5.7 `LessOrEqual` — la relation définie par un témoin

C'est le monde le plus pédagogique du jeu : `≤` n'y est **pas** un axiome, c'est une relation **définie par un `∃`**. Le joueur « Exhibe un témoin » sans que le mot *existe* ne soit prononcé.

| Niveau | Titre du jeu | Ce que le joueur manipule | Ce que nos carnets explicitent |
|---|---|---|---|
| `L01le_refl` | The `use` tactic | `x ≤ x` : exhiber le témoin `x` | `Lean-04` §2 — `use`, exhiber un témoin d'un `∃` |
| `L02zero_le` | 0 ≤ x | `use x` puis réécrire | `Lean-04` §2.1 |
| `L03le_succ_self` | x ≤ succ x | `use 1` : un témoin numérique | `Lean-04` §2.1 |
| `L04le_trans` | x ≤ y and y ≤ z implies x ≤ z | transitivité | `Lean-04` §2.3 — élimination d'un `∃` |
| `L05le_zero` | x ≤ 0 → x = 0 | **`cases` sur l'hypothèse** : on décompose le `∃` | `Lean-04` §2.3 + `Lean-05` §4.2 — `cases` sur un `Exists` |
| `L06le_antisymm` | x ≤ y and y ≤ x implies x = y | antisymétrie, deux décompositions | `Lean-04` §2.3 |
| `L07or_symm` | Dealing with `or` | `x = 37 ∨ y = 42` → `y = 42 ∨ x = 37` | `Lean-03` §4 — `Or`, `Or.inl` / `Or.inr` |
| `L08le_total` | x ≤ y or y ≤ x | totality | `Lean-03` §4 |
| `L09le_of_succ_le_succ` | succ x ≤ succ y → x ≤ y | injectivité, appliquée à une relation | `Lean-05` §2.3 |
| `L10le_one` | x ≤ 1 | `cases x` puis une disjonction | `Lean-05` §4.2 + `Lean-03` §4 |
| `L11le_two` | le_two | cas imbriqués sur l'inductif, disjonction à trois | `Lean-05` §4.2 |

### 5.8 `AdvMultiplication` — l'existence d'un prédécesseur

| Niveau | Titre du jeu | Ce que le joueur manipule | Ce que nos carnets explicitent |
|---|---|---|---|
| `L01mul_le_mul_right` | mul_le_mul_right | monotonie de `*`, en exhibant `d * t` | `Lean-04` §2 — `use` |
| `L02mul_left_ne_zero` | mul_left_ne_zero | `a * b ≠ 0 → b ≠ 0` | `Lean-03` §5 |
| `L03eq_succ_of_ne_zero` | eq_succ_of_ne_zero | **`∃ n, a = succ n`** : tout non-nul a un prédécesseur | `Lean-04` §2 — `Exists`, exhiber un témoin |
| `L04one_le_of_ne_zero` | one_le_of_ne_zero | `1 ≤ a` | `Lean-04` §2 |
| `L05le_mul_right` | le_mul_right | combiner | `Lean-04` §2 |
| `L06mul_right_eq_one` | mul_right_eq_one | `x * y = 1 → x = 1` | `Lean-05` §2.3 |
| `L07mul_ne_zero` | mul_ne_zero | produit non nul | `Lean-03` §5 |
| `L08mul_eq_zero` | mul_eq_zero | `a * b = 0 → a = 0 ∨ b = 0` | `Lean-03` §4 — `Or` |
| `L09mul_left_cancel` | mul_left_cancel | annulation, sous condition de non-nulité | `Lean-05` §2.3 |
| `L10mul_right_eq_self` | mul_right_eq_self | `a * b = a → b = 1` | `Lean-05` §2.3 |

### 5.9 `Algorithm` — décider plutôt que calculer

| Niveau | Titre du jeu | Ce que le joueur manipule | Ce que nos carnets explicitent |
|---|---|---|---|
| `L01add_left_comm` | add_left_comm | réécriture en cascade | `Lean-05` §5 |
| `L02add_algo1` | making life easier | huit variables, une seule bonne réécriture | `Lean-05` §5–§6 |
| `L03add_algo2` | making life simple | idem, en pire | `Lean-05` §5–§6 |
| `L04add_algo3` | the simplest approach | la tactique **du jeu** `simp_add` fait le travail | `Lean-06` §3.1 — `ring` fait la même chose en Mathlib (notre série ne connaît pas `simp_add` : § 7) |
| `L05pred` | pred | définir un prédécesseur, par cas sur l'inductif | `Lean-02` — types inductifs et cas |
| `L06is_zero` | is_zero | `succ a ≠ 0` : la forme « est-ce un zéro » | `Lean-02` — types inductifs |
| `L07succ_ne_succ` | An algorithm for equality | égalité décidable sur `MyNat` | `Lean-02` — `Decidable` |
| `L08decide` | decide | `20 + 20 = 40` par `decide` | `Lean-05` §8.2 — `decide` |
| `L09decide2` | decide again | `2 + 2 ≠ 5` par `decide` | `Lean-05` §8.2 |

---

## 6. L'itinéraire de lecture, monde par monde

La table § 5 va du jeu vers les carnets ; l'itinéraire va dans l'autre sens — c'est celui que suivra le lecteur du carnet `Lean-00`.

| Après le monde | Le lecteur sait faire | Le carnet qui **explicite** | Ce que le carnet ajoute que le jeu ne dit pas |
|---|---|---|---|
| `Tutorial` | `rfl`, `rw` | `Lean-05` §2.5, §5 | le **noyau** : une tactique est un terme de `Prop → Prop` ; le jeu donne un `rfl` volontairement **plus faible** que celui du noyau (« notre `rfl` est plus faible que celui du cœur et de Mathlib, pour des raisons pédagogiques » — `Game/Levels/Tutorial/L01rfl.lean`) |
| `Addition` | l'**induction** | `Lean-05` §8.1, `Lean-02` | le type inductif comme concept ; l'origine des axiomes de Peano (`Game/MyNat/PeanoAxioms.lean` les donne pour rien) |
| `Multiplication` | l'induction comme méthode | `Lean-05` §8.1 | `ring`, `omega` : en Mathlib, `add_comm` tient en une ligne (`Lean-06` §3.1–§3.3) |
| `Power` | `pow` par récurrence | `Lean-05` §8.1 | l'identité remarquable par `ring` (`Lean-06` §3.1) ; et la **limite** du jeu (Fermat sans solution) |
| `Implication` | `exact`, `apply`, `intro`, `≠` | `Lean-05` §2, `Lean-03` §2 et §5 | `Prop` comme type, Curry-Howard, `False`, `Iff` (`Lean-03`) |
| `AdvAddition` | l'annulation, l'injectivité | `Lean-05` §2.3 | la même idée en `Prop` : `↔` (`Lean-03` §6) |
| `LessOrEqual` | **exhiber un témoin**, décomposer un `∃` | `Lean-04` §2 | le quantificateur **nommé**, `forall`/`exists`, `have`, `omega` (`Lean-04` §3.2) |
| `AdvMultiplication` | l'existence d'un prédécesseur | `Lean-04` §2 | idem |
| `Algorithm` | `decide`, le cas par cas sur un inductif | `Lean-05` §8.2, `Lean-02` | `Decidable`, la structure de données qui rend la décision possible |

---

## 7. Les deux tables se contredisent-elles ? Ce que le jeu cache, et ce qu'il enseigne seul

Une table de correspondance honnête se mesure dans les deux sens.

**Ce que le jeu cache et que nos carnets disent :**

| Le jeu le fait sans le dire | Le carnet qui l'explicite |
|---|---|
| le `rfl` du jeu est une version **pédagogique affaiblie** | `Lean-05` §2.5 — le `rfl` du noyau |
| `MyNat` est **opaque**, et ses axiomes (`add_zero`, `add_succ`) sont des `axiom`, pas des théorèmes | `Lean-02` — un type inductif, et ce qu'est un axiome |
| la relation `≤` est un `∃` déguisé | `Lean-04` §2 — le quantificateur existential |
| `succ` est le constructeur d'un type inductif | `Lean-02` |
| chaque niveau a une **preuve de référence** dans le fichier du niveau | `Lean-05` §7 — structurer une preuve, la relire |

**Ce que le jeu enseigne et que nos carnets ne couvrent pas** (mesuré : aucune occurrence dans `Lean-01` → `Lean-06`) :

| Ce que le jeu fait | Où | Statut chez nous |
|---|---|---|
| `nth_rewrite n [h]` (réécrire la n-ième occurrence) | `Tutorial/L06add_zero2`, `AdvAddition/L03` | **absent** de la série — `Lean-05` §5.3 ne montre que `rw … at` |
| `repeat rw [h]` (réécriture en boucle) | `Multiplication/L08add_mul` | **absent** |
| une tactique **du jeu** (`simp_add`), qui simplifie une égalité d'additions en une passe | `Algorithm/L04add_algo3` | **absent** — l'équivalent Mathlib est `ring` (`Lean-06` §3.1) |
| `Branch` (nommer un cas de récursion) | `Multiplication/L07`, `AdvAddition/L04` | le cas nommé existe (`Lean-05` §7.2, `case`) ; `Branch` est un mot-clé du jeu |
| le mode « raw code » (voir l'état du but à chaque ligne pendant qu'on écrit) | conclusion du `Tutorial/L08` | **absent** — mais l'équivalent existe dans nos carnets : le kernel `lean4-wsl` (voir `Lean-01`) |

Ces cinq lignes sont la **matière de la fille 1.2** : ce que le jeu fait encore mieux que nous, et qu'il faut récupérer quand on écrira la « sortie du jeu » vers un lac personnel.

---

## 8. Cahier des charges du carnet `Lean-00` (à ouvrir quand le veto tombe)

Le veto carnets du 2026-11-03 bloque aujourd'hui la création du carnet. Sa structure est arrêtée ici, pour qu'il s'ouvre sans nouvelle décision.

**Titre :** `Lean-00-Entrer-Par-Le-Jeu-Python.ipynb` (kernel `python3`, comme `Lean-01` et `Lean-03b` — le carnet pilote des commandes, il n'est pas un carnet Lean).

**Cells, dans l'ordre :**

1. **Pourquoi un jeu avant un tutoriel** — le constat du mainteneur cité dans l'EPIC, et la promesse : ici on *joue*, `Lean-01` expliquera pourquoi ça marche.
2. **Installation du jeu** — exécution de `scripts/lean/install_lean4game.py`, avec la sortie réelle (liste des 9 mondes).
3. **Lancer le jeu** — l'URL, la première partie (`Tutorial/L01rfl`), et ce que le joueur voit.
4. **La table de correspondance** (§ 5 de cette note), avec, pour chaque monde, le chapitre de nos carnets qui l'explicite.
5. **Ce que le jeu cache** (§ 7) — la table inverse, et la promesse que les carnets suivants le diront.
6. **Deux exercices** — (a) refaire en Lean `zero_add` (le monde `Addition/L01`) ; (b) écrire la définition de `≤` comme `∃` (le monde `LessOrEqual/L01`), pour vérifier qu'on a compris ce que le jeu faisait dire sans le dire.
7. **Où aller ensuite** — `Lean-01` (installation), `Lean-02` (types inductifs), `Lean-05` (tactiques), dans cet ordre.

**Contraintes :** C.1 (aucune erreur volontaire), C.2 (sorties réelles, ré-exécution des cellules modifiées), pas de code du jeu recopié (licence), la table de correspondance est **une** section et non une redite par cellule.

---

## 9. Reproduction

```bash
# L'inventaire (mondes, niveaux publies, fichiers presents) — depuis un clone de NNG4.
# Aucune liste de mondes n'est codee en dur : elle se derive des imports de Game.lean.
# Le dossier Game/Levels/<Monde>/ contient aussi des niveaux non importes : les
# fichiers Level_*.lean y declarent `World "Inequality"` (le meme monde, sous son
# nom API). Game/Levels/ contient en outre des mondes NON jouables (Old*, WIP*) :
# aucun fichier de monde ne les importe, donc le jeu ne les sert pas.
python - <<'PY'
import pathlib
import re

levels = pathlib.Path("Game/Levels")
game = pathlib.Path("Game.lean").read_text(encoding="utf-8")

# 1. Les mondes jouables sont ceux que Game.lean importe. Repli explicite si la
#    forme change : lister les fichiers de monde et le dire, plutot que rendre 0.
worlds = re.findall(r"^import Game\.Levels\.(\w+)\s*$", game, re.M)
if not worlds:
    worlds = sorted(
        path.stem
        for path in levels.glob("*.lean")
        if 'World "' in path.read_text(encoding="utf-8")
    )
    print("REPLI : Game.lean n'importe aucun Game.Levels.* ; liste lue dans les fichiers de monde")

# 2. Pour chaque monde : niveaux publies (les imports du fichier de monde) et
#    fichiers presents (le dossier du monde, publies ou non).
total_published = total_present = 0
for world in worlds:
    world_file = (levels / f"{world}.lean").read_text(encoding="utf-8")
    published = re.findall(
        r"^import Game\.Levels\." + re.escape(world) + r"\.(\w+)\s*$", world_file, re.M
    )
    present = sorted(path.name for path in (levels / world).glob("*.lean"))
    total_published += len(published)
    total_present += len(present)
    print(f"{world:16s} publies: {len(published):3d} | fichiers presents: {len(present):3d}")

print(f"{'TOTAL':16s} publies: {total_published:3d} | fichiers presents: {total_present:3d} "
      f"| non publies: {total_present - total_published:3d}")
PY

# L'installation et le lancement. A l'execution, le script affiche les memes
# comptes, mais lus sur l'API du jeu servi — pas sur ce depot : les deux mesures
# doivent concorder (§ 3.1).
python scripts/lean/install_lean4game.py
```

## Voir aussi

- [#24838](https://github.com/jsboige/CoursIA/issues/24838) — l'EPIC « l'escalier avant l'hommage », pli 1
- [#29282](https://github.com/jsboige/CoursIA/issues/29282) — cette fille (1.1)
- [`scripts/lean/install_lean4game.py`](../../scripts/lean/install_lean4game.py) — l'outillage
- [`leanprover-community/lean4game`](https://github.com/leanprover-community/lean4game) — le serveur (GPL-3.0), lié, jamais vendorisé
- [`leanprover-community/nng4`](https://github.com/leanprover-community/nng4) — le jeu (Apache-2.0)
