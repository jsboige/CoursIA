# dynamics_lean — jeux répétés et équilibres en programmes

Lake Lean 4 de la sous-série [Dynamics](../README.md) de GameTheory. Il porte les
deux bibliothèques que les carnets de la sous-série lisent ou importent :
`RepeatedGames` et `ProgramGames`.

Ces bibliothèques vivaient dans le hub
[`game_theory_lean`](../../game_theory_lean/README.md). Elles en sont descendues
ensemble (#24183) pour suivre leurs carnets consommateurs : la doctrine des lakes
place un lake dans le dossier de la (sous-)série qui l'utilise. Elles restent
ensemble parce que `ProgramGames` importe `RepeatedGames.Stage`. Les modules ont
été déplacés tels quels : les noms d'import sont inchangés.

## Bibliothèques

### `RepeatedGames` — dilemme du prisonnier infiniment répété

| Module | Contenu |
|--------|---------|
| [Stage](RepeatedGames/Stage.lean) | Jeu de stage paramétré par `T > R > P > S` |
| [Discounting](RepeatedGames/Discounting.lean) | Paiements actualisés et sommes géométriques |
| [GrimTrigger](RepeatedGames/GrimTrigger.lean) | `grim_trigger_sustains_iff` : la condition incitative `δ ≥ (T−R)/(T−P)` |
| [Perfect](RepeatedGames/Perfect.lean) | Équilibre parfait en sous-jeux, principe de déviation unique, `grim_isSPE_iff` |
| [Folk](RepeatedGames/Folk.lean) | Rationalité individuelle et théorème de Folk actualisé (prouvé, voir État des preuves) |
| [Panel](RepeatedGames/Panel.lean) | Terrains d'entraînement du prouveur automatique |

### `ProgramGames` — équilibre en programmes

| Module | Contenu |
|--------|---------|
| [Basic](ProgramGames/Basic.lean) | Agents bornés totaux, `ProbeBot` coopère avec lui-même par sondage |
| [Bounded](ProgramGames/Bounded.lean) | Code public et budget fini explicites, interprète total |
| [FairBot](ProgramGames/FairBot.lean) | FairBot par le théorème de Löb : coopération mutuelle et inexploitabilité sous fiabilité |
| [Payor](ProgramGames/Payor.lean) | Cadre de Kripke, nécessité et lemme de Payor |

Chaque module substantiel a son miroir anglais `_en.lean` (mêmes énoncés et
mêmes preuves, seuls les commentaires diffèrent).

## État des preuves

Le lake ne porte plus aucun `sorry`. Le théorème phare `grim_trigger_sustains_iff`
est prouvé sans `sorry`. `folk_theorem_discounted`
([Folk.lean](RepeatedGames/Folk.lean) et son miroir) l'est aussi depuis la passe
40 de #1453 : une construction gloutonne de poids réalise toute cible faisable
comme paiement moyen actualisé, pour tout facteur d'actualisation `δ ≥ 3/4`.
L'énoncé demande une trajectoire, pas un profil de stratégies : la couche
d'équilibre du théorème de Fudenberg–Maskin (résistance aux déviations
unilatérales) reste hors périmètre. `panel_partial_coop_tendsto`
([Panel.lean](RepeatedGames/Panel.lean) et son miroir `_en`) est prouvé sans
`sorry` : ce module est un terrain d'entraînement du prouveur automatique, et
c'est le premier que le harnais multi-agents a fermé (passe 36, #1453) — preuve
trouvée par le harnais, rejetée à tort par sa garde, puis reprise de la trace.
Le compte canonique se mesure avec :

```bash
python scripts/lean/count_code_sorry.py --lake MyIA.AI.Notebooks/GameTheory/Dynamics/dynamics_lean --json
```

## Construction

```bash
lake exe cache get   # Mathlib précompilé
lake build
```

La CI construit ce lake et contrôle les axiomes des modules listés dans
[`scripts/lean/ci_lakes.json`](../../../../scripts/lean/ci_lakes.json).

## Carnets qui s'appuient sur ce lake

- [Dynamics-02 — Jeux répétés (Lean, Python)](../Dynamics-02-Jeux-Repetes-Lean-Python.ipynb) lit les énoncés des modules `RepeatedGames`.
- [Dynamics-04b — FairBot et Löb (Lean)](../Dynamics-04b-FairBot-Loeb-Lean.ipynb) importe `ProgramGames.FairBot` et `ProgramGames.Basic`.
- [Dynamics-05 — Agents bornés (Lean)](../Dynamics-05-Agents-Bornes-Lean.ipynb) importe `ProgramGames.Bounded`.
- [Dynamics-04c — Coopération payorienne](../Dynamics-04c-Cooperation-Payorienne-Kripke-CSharp.ipynb) renvoie aux énoncés de `ProgramGames.Payor`.
