<!-- CATALOG-STATUS
series: QuantConnect-kelly_lean
pedagogical_count: 11
breakdown: kelly_lean=11
maturity: BETA=11
-->

# kelly_lean — optimalité du critère de Kelly (log-croissance)

Mini-projet Lean 4 (avec Mathlib, toolchain `v4.33.0`) prouvant l'**optimalité du
critère de Kelly** pour le *position sizing*. Pour un pari de Bernoulli (probabilité
`p` de gain, cote nette `b`, `q = 1 − p`), la fraction optimale du capital à risquer
est

> **f\* = (b·p − q) / b**

qui **maximise de façon unique** le taux de croissance espéré du capital composé

> g(f) = p·log(1 + b·f) + q·log(1 − f).

Pour `0 < p < 1` et `b > 0`, tout sur-pari (`f > f*`) ou sous-pari (`f < f*`) dans le domaine admissible `−1/b < f < 1` est **strictement sous-optimal**.

Ce résultat fonde le **position sizing** au cœur de la série trading QuantConnect, et
relie cette série à un théorème propre et entièrement démontré. Référence : J. L.
Kelly Jr., *A New Interpretation of Information Rate*, BSTJ (1956). Voir l'issue
[#4052](https://github.com/jsboige/CoursIA/issues/4052) (roadmap Lean
[#4038](https://github.com/jsboige/CoursIA/issues/4038), Tier 2).

*Le théorème, du pari brut jusqu'à l'unicité du maximiseur — la chaîne causale des
symboles Lean formant le résultat :*

```mermaid
flowchart TD
    BET["Pari de Bernoulli Bet β<br/><i>p gain, b cote, q = 1 − p</i>"]
    W["Multiplicateurs de richesse<br/>W_win(f) = 1 + b·f ; W_lose(f) = 1 − f"]
    G["Croissance espérée composée<br/>g(f) = p·log W_win(f) + q·log W_lose(f)"]
    STAR["Fraction de Kelly<br/>f* = (b·p − q) / b"]
    OPT["kelly_optimal : g(f) ≤ g(f*)<br/><i>f* maximise la log-croissance</i>"]
    UNIQ["kelly_unique : f ≠ f* ⟹ g(f) < g(f*)<br/><i>sur-pari et sous-pari strictement sous-optimaux</i>"]

    BET --> W --> G
    G -->|"condition du 1er ordre g'(f*) = 0"| STAR
    STAR --> OPT -.-> UNIQ
```

### Quel capital reste-t-il pour le pari suivant ?

Sur un capital initial de 100, gagner 50 % puis perdre 50 % laisse 75. La moyenne arithmétique des deux taux est pourtant nulle. C’est la multiplication des facteurs de richesse qui impose de changer de critère quand on réinvestit une fraction du capital à chaque tour. Le logarithme transforme ce produit en somme.

Le [compagnon Lean](Kelly-00-Companion-Python.ipynb) donne un point de départ pour ouvrir successivement [le pari](Kelly/Bet.lean), [la croissance](Kelly/Growth.lean) et [l’optimum](Kelly/Kelly.lean). Pour une cote nette positive `b` et une fraction `f`, écrivez les deux multiplicateurs, `1 + bf` et `1 − f`. Exiger qu’ils soient strictement positifs donne l’intervalle ouvert du modèle. Il faut connaître ce domaine avant de chercher où la dérivée s’annule.

## Comment lire ce README

- **Vous voulez le résultat** : la section des théorèmes prouvés donne les deux énoncés phares —
  `kelly_optimal` (majoration) et `kelly_unique` (unicité du maximiseur) — et leurs lemmes supports.
- **Vous voulez la preuve** : [Stratégie de preuve](#stratégie-de-preuve) montre comment `log t ≤ t − 1`
  remplace toute concavité abstraite ; [Modules](#modules) donne le fichier et le rôle de chaque brique.
- **Vous voulez le reconstruire** : [Build](#build) porte la commande `lake build` et ce qui l'accompagne
  en CI.
- **Vous voulez l'enseigner** : [Notebooks compagnons](#notebooks-compagnons) ordonne les carnets — le
  volet Python, puis le jumeau à kernel Lean, puis les quatre extensions numérotées.
- **Vous cherchez ce qui n'est pas fait** : [Jalon ouvert](#jalon-ouvert-non-sorry-backed) et
  [Approfondissements](#approfondissements) nomment les pistes écartées et les généralisations hors
  périmètre.
- Les comptes (`sorry`, jobs de build) se lisent dans le [Build](#build) et la CI, pas dans la prose
  de cette page.

## Stratégie de preuve

On évite la concavité abstraite (`StrictConcaveOn`) et l'on prouve `g(f) ≤ g(f*)`
**directement** via la tangente du logarithme en 1 :

> log t ≤ t − 1, avec égalité ssi t = 1 (version stricte : log t < t − 1 pour t ≠ 1).

En écrivant la différence de croissance comme

> g(f) − g(f*) = p·log(W_win(f) / W_win(f*)) + q·log(W_lose(f) / W_lose(f*))

où `W_win(f) = 1 + b·f` et `W_lose(f) = 1 − f` sont les multiplicateurs de richesse,
et en appliquant `log t ≤ t − 1` à chaque rapport, on obtient la **majoration clé**

> g(f) − g(f*) ≤ (f − f*)·g'(f*)

où `g'(f) = p·b/(1+bf) − q/(1−f)` est la pente du log-croissance. Or la condition du
premier ordre donne `g'(f*) = 0` (vérifiée par calcul), donc `g(f) ≤ g(f*)`.

L'**unicité** suit de la version stricte `log t < t − 1` : si `f ≠ f*`, les
multiplicateurs de richesse diffèrent (injectivité de `f ↦ 1 + b·f` et
`f ↦ 1 − f`), donc au moins un rapport diffère de 1, l'inégalité est stricte, et
`g(f) < g(f*)`.

*La mécanique de preuve, réduite à son squelette — la tangente du log, la majoration
clé et la condition du premier ordre qui la neutralise :*

```mermaid
flowchart TD
    TAN["Tangente du log en 1<br/>log t ≤ t − 1 ; <i>strict si t ≠ 1</i>"]
    RAP["Rapports de multiplicateurs<br/>W_win(f) / W_win(f*) ; W_lose(f) / W_lose(f*)"]
    KEY["Majoration clé : g(f) − g(f*) ≤ (f − f*)·g'(f*)<br/><i>growth_diff_le</i>"]
    FOC["Condition du 1er ordre g'(f*) = 0<br/><i>growthGrad_kelly_zero</i>"]
    OPT["g(f) ≤ g(f*) — kelly_optimal"]
    STRICT["Cas strict t ≠ 1<br/>au moins un rapport ≠ 1"]
    UNIQ["g(f) < g(f*) — kelly_unique"]

    TAN -->|"appliquée à chaque rapport"| RAP --> KEY
    FOC -.-> KEY --> OPT
    TAN -.-> STRICT --> UNIQ
```

## Modules

| Module | Contenu |
|--------|---------|
| [`Kelly/Bet.lean`](Kelly/Bet.lean) | Pari de Bernoulli `Bet` (p, b), fraction `f`, multiplicateurs de richesse `winWealth`/`loseWealth`, zone admissible `Feasible` = `(−1/b, 1)`. |
| [`Kelly/Growth.lean`](Kelly/Growth.lean) | Taux de croissance espéré `growth` et sa pente `growthGrad`. |
| [`Kelly/Kelly.lean`](Kelly/Kelly.lean) | Fraction de Kelly `kellyFrac`, condition du premier ordre `growthGrad_kelly_zero`, majoration clé `growth_diff_le`, théorèmes phares `kelly_optimal` + `kelly_unique`. |

## Théorèmes prouvés (0 sorry)

- `kelly_optimal : Feasible β f → growth β f ≤ growth β (kellyFrac β)` — `f*` maximise
  le taux de croissance espéré.
- `kelly_unique : Feasible β f → f ≠ kellyFrac β → growth β f < growth β (kellyFrac β)`
  — sur-pari et sous-pari strictement sous-optimaux (unicité du maximiseur).
- Lemmes supports : `kellyFrac_feasible` (f* ∈ (−1/b, 1)), `winWealth_kelly` /
  `loseWealth_kelly` (multiplicateurs en f*), `growthGrad_kelly_zero` (condition du
  premier ordre), `growth_diff_le` (majoration clé).

## Build

```bash
lake build Kelly          # 8496 jobs, 0 sorry, exit 0
```

Vérifié localement : `lake build Kelly` SUCCESS, `grep -rn '\bsorry\b' Kelly/` = 0,
CI `lean-kelly.yml` (`sorry-baseline: "0"`, `sorry-filter-mode: standalone-tactic`).

## Jalon ouvert (non sorry-backed)

La **concavité stricte abstraite** de `g` via `StrictConcaveOn` (vue calcul
`g''(f) < 0`) puis application du théorème du maximiseur unique de Mathlib est un
jalon alternatif **non livré ici** : la preuve directe via la tangente `log t ≤ t − 1`
atteint le même résultat de façon plus élémentaire et 0 sorry. Généralisation aux
**distributions non-Bernoulli** (gain/perte continus, multi-issues) : ouvert, hors
périmètre du cadre canonique de Kelly (pari de Bernoulli). Le [cas de deux paris indépendants](Kelly/MultiIssue.lean) est traité séparément. La dépendance entre paris demanderait une autre analyse.

## Notebooks compagnons

Le lake est le livrable formel (`lake build` = preuve d'exécution, convention des
lakes frères) ; les notebooks compagnons le rendent pédagogique :

| Notebook | Ce qu'on y apprend |
|---|---|
| [`Kelly-00-Companion-Python.ipynb`](Kelly-00-Companion-Python.ipynb) · [jumeau C#](Kelly-00-Companion-CSharp.ipynb) | **Volet numérique (Python)** : montre, côte à côte avec les théorèmes prouvés, pourquoi `f*` maximise le taux de croissance espéré `g(f)` et pourquoi tout sur-pari (`f > f*`) ou sous-pari (`f < f*`) est strictement sous-optimal — narration économique, figures et lien trading. |
| [`Kelly-00-Companion-Lean.ipynb`](Kelly-00-Companion-Lean.ipynb) | **Jumeau à kernel Lean 4** : chaque énoncé du lake est importé et vérifié par le noyau Lean lui-même (`#check`, `#print axioms`, exemples re-prouvés en cellule) — les énoncés qui compilent, pas la prose recopiée. |
| [`Kelly-01-Companion-Fractional-Python.ipynb`](Kelly-01-Companion-Fractional-Python.ipynb) | **Carnet 1 — fraction de Kelly** : mesure le compromis que le module [`Kelly/Fractional.lean`](Kelly/Fractional.lean) prouve (`growth(c*f*) ≤ growth(f*)`, egalite seulement pour `c = 1`) — la fraction `c*f*` perd de la log-croissance esperee par rapport a `f*`, mais elle reduit fortement la variance du log-capital realise. C'est la reponse chiffree au « pourquoi demi-Kelly ». |
| [`Kelly-01-Companion-Fractional-CSharp.ipynb`](Kelly-01-Companion-Fractional-CSharp.ipynb) | **Jumeau C# du carnet 1** : le meme compromis croissance/variance rejoue en .NET (BCL seule, aucun NuGet, aucun reseau) — memes entrees (`p = 0.55`, `b = 1`, `T = 2000`), memes seuils, memes tolerances ; les colonnes deterministes (`g·T`, `std`) sont identiques a la source Python, les quantites stochastiques sont les resultats reels du jumeau (generateur xorshift64* a la place du PCG64 de NumPy). |
| [`Kelly-02-Companion-Optimist-Bias-Python.ipynb`](Kelly-02-Companion-Optimist-Bias-Python.ipynb) · [jumeau C#](Kelly-02-Companion-Optimist-Bias-CSharp.ipynb) | **Carnet 2 — biais de l'optimiste** : quand `p` est estime, le praticien applique `kellyFrac(p_hat)` a un `p_hat ~ N(p, sigma)` au lieu du `p` reel ; le carnet mesure la surexposition moyenne produite par cette erreur d'estimation. |
| [`Kelly-03-Companion-Multi-Issue-Python.ipynb`](Kelly-03-Companion-Multi-Issue-Python.ipynb) · [jumeau C#](Kelly-03-Companion-Multi-Issue-CSharp.ipynb) | **Carnet 3 — multi-issue** : etend le critere a deux paris independants et verifie que l'allocation optimale `(f_1, f_2)` maximise la somme des log-croissances individuelles, en regard du module [`Kelly/MultiIssue.lean`](Kelly/MultiIssue.lean). |
| [`Kelly-04-Companion-Cotes-Dynamiques-Python.ipynb`](Kelly-04-Companion-Cotes-Dynamiques-Python.ipynb) · [jumeau C#](Kelly-04-Companion-Cotes-Dynamiques-CSharp.ipynb) | **Carnet 4 — cotes dynamiques** : quand la cote nette `b_t` varie dans le temps, compare le re-equilibrage a chaque pas au re-equilibrage paresseux. Volet hors lake, sans module Lean en regard. |

Les quatre carnets numerotes sont **livres et executes** : ils correspondent aux
quatre etapes du plan de croissance trace dans l'issue
[#19516](https://github.com/jsboige/CoursIA/issues/19516) (table postee sur
[#16231](https://github.com/jsboige/CoursIA/issues/16231)). Les modules Lean
`Fractional` et `MultiIssue` accompagnent les carnets 1 et 3 ; les carnets 2 et 4
sont purement numeriques.

### Revenir de la fraction optimale à l’estimation de ses paramètres

Le théorème fixe les paramètres du pari. Le [compagnon sur le biais d’optimisme](Kelly-02-Companion-Optimist-Bias-Python.ipynb) demande ce qui arrive si la probabilité utilisée pour choisir la fraction diffère de celle qui gouverne les gains. Calculez la fraction avec la première, puis la croissance attendue avec la seconde. La [variante fractionnaire](Kelly-01-Companion-Fractional-Python.ipynb) permet de suivre le coût d’une exposition réduite et sa sensibilité à l’erreur. Le passage à plusieurs actifs corrélés exigerait un autre modèle de la richesse et de ses risques.

## Approfondissements

| Fil | Où continuer | Ce qu'on y apprend |
|---|---|---|
| La preuve par la concavité | [Jalon ouvert](#jalon-ouvert-non-sorry-backed), `Kelly/Growth.lean` | la voie écartée — `StrictConcaveOn` puis le maximiseur unique de Mathlib — et pourquoi la tangente du log atteint le même résultat plus élémentairement |
| Au-delà du pari de Bernoulli | [Jalon ouvert](#jalon-ouvert-non-sorry-backed), module [`Kelly/Bet.lean`](Kelly/Bet.lean) | ce que le cadre canonique suppose (deux issues, cote connue) et ce qu'une distribution continue ou multi-issues demanderait en plus |
| Le position sizing en pratique | [`Kelly-01-Companion-Fractional-Python.ipynb`](Kelly-01-Companion-Fractional-Python.ipynb), [`Kelly-02-Companion-Optimist-Bias-Python.ipynb`](Kelly-02-Companion-Optimist-Bias-Python.ipynb) | pourquoi on joue une fraction de `f*` plutôt que `f*`, et pourquoi un `p` estimé surexpose même quand la formule est juste |
| La référence et la feuille de route | Kelly (1956), *A New Interpretation of Information Rate*, BSTJ ; [#4052](https://github.com/jsboige/CoursIA/issues/4052), [#4038](https://github.com/jsboige/CoursIA/issues/4038) | l'article d'origine, et la place de ce lake dans la roadmap Lean du dépôt (Tier 2) |
| La série qui consomme ce théorème | [QuantConnect](../README.md) | comment le position sizing démontré ici innerve les stratégies de la série trading, du sizing d'un pari au vol-targeting |
