# lean_game_defs_ext — Jeux bayésiens en Lean 4 (core uniquement)

Formalisation des jeux bayésiens finis à deux joueurs (espaces de types
de Harsanyi) en Lean 4 **sans Mathlib** (toolchain `v4.35.0`, core
uniquement — évite la mutualisation des checkouts Mathlib, cf #2611).
Compagnon formel de `GameTheory-11-BayesianGames-Python.ipynb`. Phases 1-7 de
l'Epic #2610 livrées (cf [Lien avec `lean_game_defs/`](#lien-avec-lean_game_defs)).

## Comment lire ce README — ce qu’une stratégie peut observer

Un enchérisseur connaît la valeur qu’il attribue à l’objet et ignore celle de son concurrent. Dans une matrice ordinaire, il choisit une action. Ici, sa stratégie précise quelle enchère annoncer **pour chacune de ses valeurs possibles**. Écrivez cette petite table de décisions avant de calculer les gains dans [le carnet bayésien](../GameTheory-11-BayesianGames-Python.ipynb).

Dans la représentation discrète du projet, les poids naturels peuvent rester non normalisés. Pour comparer deux sommes pondérées portant sur la même information, un dénominateur commun strictement positif s’élimine. Si vous changez le type sur lequel vous conditionnez, vérifiez de nouveau le dénominateur.

## Contenu

| Module | Contenu |
|--------|---------|
| `Bayesian/Sum.lean` | Sommes finies sur `Fin n` (`sumFin`) + lemmes : monotonie, congruence, factorisation scalaire |
| `Bayesian/Types.lean` | `BayesGame2` (types, actions, prior non normalisé en poids `Nat`, paiements `Int`), stratégies type-contingentes, utilités interim (`interimU1/U2`) et ex-ante (`exAnteU1/U2`) |
| `Bayesian/BNE.lean` | `isBNE` (équilibre de Nash bayésien interim, **décidable**), principe de déviation unique (interim ⇒ ex-ante), invariance par rescaling du prior (`isBNE_scaleW`) |
| `Bayesian/Examples.lean` | Bataille des sexes à information incomplète (Harsanyi) : BNE du manuel certifié par `decide` |
| `Bayesian/Auction.lean` | Enchère au premier prix sous pli scellé (discrète, 2 enchérisseurs, prior uniforme) : enchérir sa valeur rapporte exactement 0 (théorème général en `n`), le *bid shading* `b(v) = v/2` est un BNE certifié par `decide` (n = 2, 3), enchérir sa valeur n'est PAS un BNE (phase 2) |
| `Bayesian/Vickrey.lean` | Enchère au second prix (Vickrey) : enchérir sa valeur **domine faiblement** toute autre enchère (argument pointwise classique), donc BNE sincère **pour tout `n`** (théorème général, sans `decide`) ; rente d'information strictement positive du type haut, en contraste avec le premier prix (phase 3) |
| `Bayesian/Max.lean` | Maxima finis sur `Fin (n + 1)` (`maxFin`) : bornes `le_maxFin`/`maxFin_le`, et le lemme maître `maxFin_sumFin_le` (max d'une somme ≤ somme des maxima par groupe) (phase 4) |
| `Bayesian/Information.lean` | Valeur de l'information pour un décideur seul : signaux déterministes = partitions des états, `valueNoInfo ≤ valueSignal ≤ valuePerfect`, **monotonie de Blackwell** (`valueSignal_mono` : un signal plus fin vaut toujours au moins autant, via factorisation σ = h ∘ τ), exemple parapluie chiffré par `decide` (phase 4) |
| `Bayesian/InformationNoisy.lean` | Valeur de l'information pour un signal **bruité** : table jointe de poids naturels état × réalisation et paiements entiers, donc des valeurs exactes sans division conditionnelle ; `valueNoisyNoInfo ≤ valueNoisySignal ≤ valueNoisyPerfect`, réalisation de masse nulle de contribution exactement nulle, **critère d'Evans** (`valueNoisySignal_eq_valueNoisyNoInfo_of_factored` : table factorisée ⇒ EVSI brute exactement nulle), valeur brute `evsiRaw` non négative opposée à une valeur nette `evsiNet` qui peut être négative, et **pont** `ofSignal` vers les signaux déterministes de `Information.lean` (les trois valeurs y coïncident) |
| `Bayesian/VoiBench.lean` | **Les deux instances du banc `voi`, transcrites exactement** : le JSON du banc cross-engine est converti par `voi/lean_voi_adapter.py` en une `NoisyProblem` à poids entiers, et ses valeurs sont certifiées — EVSI brute du forage informatif **253 000 EUR**, exactement la valeur qu'Infer.NET rend et dont PyMC s'écarte de 204 EUR (bruit d'échantillonnage mesurable *parce que* la valeur exacte existe), et contrôle négatif factorisé dont le zéro vient du théorème d'Evans puis est retrouvé par `decide` (phase 4, #22374) |
| `Bayesian/InfoGames.lean` | **L'information peut nuire dans un jeu** : contre-exemple 2 états / 2×2 où le BNE est unique dans chaque scénario (certifié `decide` + eta-expansion des stratégies) et le joueur informé gagne strictement moins (3 < 5) que s'il ne voyait rien — contraste kernel-checked avec la monotonie à un joueur (phase 4) |
| `Bayesian/Reputation.lean` | **Réputation et dissuasion d'entrée** (chain-store à 2 périodes, forme stratégique réduite) : incumbent à 2 types (rationnel / *tough*), raffinement décidable de crédibilité (rationalité séquentielle en dernière période), BNE crédible **unique** dans chaque scénario — avec incertitude le type rationnel *poole* (il combat alors que combattre est myopiquement dominé) et dissuade l'entrée (paiement 5) ; en information complète l'entrée a lieu (paiement 4) : `reputation_pays` 5 > 4 (phase 5) |
| `Bayesian/Regret.lean` | **Regret externe pour une suite finie de jeu** (phase 6 — cible GT-13 `minimisation de regret`) : `realizedTotal` (somme des paiements perçus), primitives de regret (`regretExternal`, somme des écarts à la meilleure action *a posteriori* par profil) ; briques arithmétiques certifiées par `decide` sur les exemples concrets |
| `Bayesian/FictitiousPlay.lean` | **Fictitious Play pour un jeu normal-fin 2×2** (phase 7 — cible GT-17, après GT-13) : type état `FictitiousPlayState`, distribution empirique (`empiricalDist`), meilleure réponse à l'empirique (`bestResponseToEmpirical`), étape de mise à jour (`stepFictitiousPlay`) — **born-correctness** (le code simule bien la dynamique, pas la convergence) |

## Choix de conception

- **Prior non normalisé** (poids `Nat`) : évite la théorie de la mesure
  et les rationnels ; `isBNE_scaleW` prouve que seuls les ratios de
  poids comptent, ce qui justifie l'encodage.
- **Utilités `Int`**, quantificateurs sur `Fin` uniquement : toutes les
  propriétés d'équilibre sont décidables, les exemples concrets se
  vérifient par `decide` (vérification noyau).
- **2 joueurs** : évite l'énumération d'espaces de fonctions dépendants
  qui exigerait `Fintype` (Mathlib).

## Build

```bash
cd MyIA.AI.Notebooks/GameTheory/lean_game_defs_ext
lake build   # Build completed successfully — 0 sorry
```

CI : `.github/workflows/lean-game-defs-ext.yml`, caller du workflow
réutilisable `lean-build.yml` (lake build et sorry baseline 0, mode
standalone-tactic).

## Approfondissements — pourquoi une dominance peut être faible

Fixez l’offre rivale dans une enchère au second prix. Plusieurs annonces strictement supérieures à cette offre gagnent au même prix. Plusieurs annonces inférieures perdent sans paiement. Comparez alors deux annonces de part et d’autre du seuil, selon que ce prix dépasse ou non votre valeur. Le [compagnon Lean](../GameTheory-11b-Lean-BayesianGamesExt-Lean.ipynb) permet de vérifier la règle de départage à égalité et le quantificateur qui porte sur les offres adverses.

## Lien avec `lean_game_defs/`

`lean_game_defs/` (jeux sous forme normale, Nash, social choice,
Kuhn poker — cf #2748 / PR #2752) reste le socle « phase 0 ». Ce
projet-ci accueille les extensions de l'Epic #2610 (phases livrées :
1 — Harsanyi types + BNE décidable + rescaling,
2 — enchère au premier prix discret, 3 — enchère de Vickrey et
dominance faible, 4 — valeur de l'information : monotonie de Blackwell
à un joueur + contre-exemple « l'information nuit » en jeu,
5 — réputation et dissuasion d'entrée, BNE crédible unique et
`reputation_pays`, 6 — regret externe (cible GT-13),
7 — Fictitious Play *born-correct* (cible GT-17, après GT-13)).

Les deux lakes sont **voisins, sans dépendance** : ni ce lakefile ni celui de
`lean_game_defs/` ne porte de `require` vers l'autre, et aucun module n'importe
l'autre. Deux noms sont communs — et ce sont des **homonymes**, pas des
reprises : `externalRegret` ici ([`Bayesian/Regret.lean:43`](Bayesian/Regret.lean#L43),
`Int`, espace d'actions `Fin (nA+1)`) n'est pas celui de
[`lean_game_defs/Regret.lean:85`](../lean_game_defs/Regret.lean#L85) (`Float`,
espace `Fin n`) ; `FictitiousPlayState` ici
([`Bayesian/FictitiousPlay.lean:31`](Bayesian/FictitiousPlay.lean#L31),
`nAct` / `nOpp` / `opponentCounts`) n'est pas celui de
[`lean_game_defs/Regret.lean:167`](../lean_game_defs/Regret.lean#L167), indexé
par `n`. Ils ne sont **pas interchangeables**. La collision reste **latente**
tant qu'aucun lake n'importe l'autre, mais les deux paires sont déclarées en
racine (aucun `namespace` dans les modules FR) : le jour où un lake importerait
l'autre, ou où les deux seraient réunis dans un même lake, il faudrait renommer
une des deux paires.

## Conclusion

`lean_game_defs_ext` formalise en Lean 4 (**0 `sorry`**, sans Mathlib, core
uniquement) la théorie des **jeux bayésiens** à information incomplète — du
cadre des types de Harsanyi jusqu'aux applications d'enchères et de réputation.
Compagnon formel de `GameTheory-11-BayesianGames-Python.ipynb`, il couvre l'Epic #2610
(phases 1-7 livrées).

### Ce qui est prouvé

- **Briques arithmétiques** (`Sum.lean`, `Max.lean`) : sommes finies
  `sumFin` + maxima finis `maxFin` sur `Fin` avec lemmes maîtres
  `monotonie`, `factorisation scalaire`, `max d'une somme ≤ somme des
  maxima par groupe` (`maxFin_sumFin_le`) et identité de
  double-comptage `sumFin_partition` — l'arithmétique sous-jacente sur
  laquelle reposent toutes les preuves bayésiennes et info-théoriques.
- **Cadre BNE** (`Types.lean`, `BNE.lean`) : `isBNE` (équilibre de Nash bayésien
  *interim*) est **décidable** sur le fragment `Fin`/`Int`. Le **principe de
  déviation unique** (`bne_exAnte`) — un profil interim-optimal est aussi
  ex-ante optimal — et l'**invariance par rescaling du prior** (`isBNE_scaleW`)
  sont prouvés : seuls les ratios de poids comptent.
- **BNE concrets** (`Examples.lean`) : la bataille des sexes à information
  incomplète (Harsanyi) est certifiée par `decide`.
- **Enchère au premier prix** (`Auction.lean`) : enchérir sa valeur rapporte
  exactement 0 (`fpa_u1_truthful`, en `n` général) ; le *bid shading*
  `b(v) = v/2` est un BNE certifié par `decide` (n = 2, 3) ; à l'inverse,
  enchérir sa valeur n'est **pas** un BNE (`truthful_not_bne_two/three`).
- **Enchère de Vickrey** (`Vickrey.lean`) : enchérir sa valeur **domine
  faiblement** toute autre enchère (`spa_truthful_dominant1/2`, argument pointwise
  classique) — donc BNE sincère **pour tout `n`** sans `decide` ; le type haut
  capture une rente d'information strictement positive.
- **Valeur de l'information** (`Information.lean`) : `valueNoInfo ≤ valueSignal ≤
  valuePerfect` et la **monotonie de Blackwell** (`valueSignal_mono` : un signal
  plus fin vaut toujours au moins autant, via factorisation σ = h ∘ τ) ;
  exemple « parapluie » chiffré par `decide`.
- **Information bruitée et pont déterministe** (`InformationNoisy.lean`) : le
  signal bruité est une table jointe de poids naturels, ce qui garde les
  valeurs exactes (aucune division conditionnelle) ; le **critère d'Evans** y
  est un théorème (`valueNoisySignal_eq_valueNoisyNoInfo_of_factored`) et non
  un constat numérique, la valeur brute non négative ne dit rien du signe de
  la valeur nette (`evsiNet`), et le pont `ofSignal` établit que les deux
  sémantiques coïncident sur les signaux déterministes au lieu de diverger en
  silence.
- **Banc `voi` transcrit exactement** (`VoiBench.lean`) : les deux contrats JSON
  du banc cross-engine passent par un adaptateur à fractions exactes, qui refuse
  un poids invalide, une normalisation rompue ou une clé manquante plutôt que de
  les blanchir. Le forage informatif y vaut **253 000 EUR** d'EVSI brute — la
  valeur qu'Infer.NET rend exactement et dont PyMC s'écarte de 204 EUR — et le
  contrôle négatif factorisé y est certifié nul par le théorème d'Evans, puis
  retrouvé par `decide`.
- **L'information peut nuire en jeu** (`InfoGames.lean`) : contre-exemple 2
  états / 2×2 où le BNE est unique dans chaque scénario et le joueur informé
  gagne strictement **moins** (3 < 5) que sans information — contraste
  kernel-checké avec la monotonie à un joueur.
- **Réputation et dissuasion** (`Reputation.lean`) : dans un chain-store à 2
  périodes, le BNE crédible **unique** fait *pooler* le type rationnel (il combat
  bien que ce soit myopiquement dominé) et dissuade l'entrée (`reputation_pays` :
  5 > 4 en information incomplète vs 4 en information complète).
- **Regret externe** (`Regret.lean`, phase 6) : primitives `realizedTotal` et
  `regretExternal` pour une suite finie de jeu — base du critère
  *no-regret learning* (cible GT-13 ; les bornes de Hannan / Blackwell
  approchable restent en extension).
- **Fictitious Play** (`FictitiousPlay.lean`, phase 7) : état `FictitiousPlayState`,
  distribution empirique, meilleure réponse à l'empirique et étape
  `stepFictitiousPlay` — **born-correctness** (le code simule bien la dynamique,
  pas la convergence ; cible GT-17 post GT-13).

### Pourquoi ça marche

Le projet évite délibérément Mathlib en se restreignant à un fragment
**totalement décidable** : prior en poids `Nat` (pas de théorie de la mesure),
utilités `Int`, quantificateurs sur `Fin` uniquement, **2 joueurs**. Chaque
propriété d'équilibre se ramène alors à une somme finie décidable, et tous les
exemples concrets se vérifient par `decide` (vérification noyau, sans axiome
au-delà du core de Lean). Les lemmes de comptage (`Sum.lean`, `Max.lean`)
fournissent l'arithmétique sous-jacente (monotonie, partition, max d'une somme).

### Prochaines étapes

Le cadre étant décidable, les extensions naturelles sont d'autres familles de
jeux bayésiens (enchères au troisième prix, signaux corrélés, mécanismes VCG à
allocation multi-objet) tant qu'elles tiennent dans le fragment `Fin`/`Int`, ou
l'ajout de la dépendance Mathlib pour des résultats structurels non décidables
(typage polymorphe sur `V`, `A`, `Fintype`).

**i18n FR/EN** : les modules de ce dossier qui ont un sibling anglais
`Bayesian/Foo_en.lean` (namespace `Bayesian` ↔ `Bayesian_en`, imports
`_en`-suffixés, byte-identical hors docstrings/commentaires) sont livrés sous
l'Epic **#4980** (Option A, pattern sibling-pair ratifié 2026-07-04) — pilote :
`Sum_en.lean`, `Max_en.lean`, `Information_en.lean`, `FictitiousPlay_en.lean`,
`Regret_en.lean`, etc. L'inventaire faisant foi est celui du checker :
`python scripts/lean/check_i18n_siblings.py <ce dossier>` (14 paires vertes au
2026-10-24), pas une liste tenue à la main.

Un module **neuf** arrive en français d'abord ; son sibling `_en` est dû dans
une tranche ultérieure. Le checker ne signale pas un sibling **manquant** : il
compare les paires qui existent, et une absence ne lui est pas visible. Une
fois doublé, le module évolue en symétrie : les deux fichiers ensemble, ou
aucun des deux.
