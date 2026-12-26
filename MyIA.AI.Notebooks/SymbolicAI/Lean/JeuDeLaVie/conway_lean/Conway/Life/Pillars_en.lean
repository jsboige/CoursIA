/-
Copyright (c) 2026 CoursIA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

## Pillars — Community-witness theorems (Phase 3c scaffolding)

This module is **scaffolding** for the four "pillars" of the Conway
Life community that we want to certify via `native_decide` once
memoized Hashlife (`Conway.Life.HashlifeMemo`) is in place.

### The four pillars

| Pillar              | Author       | Year | Pattern               | Generations | Level |
|---------------------|--------------|------|-----------------------|-------------|-------|
| OTCA metapixel      | Brice Due    | 2006 | OTCA-on/off transition| 35 328      | ~9    |
| Unit cell           | Nicolay Beluchenko | 2011 | p5760unitlifecell.rle | 5 760 | ~7  |
| Gemini              | Andrew Wade  | 2010 | gemini.rle           | 33 699 586  | ~14   |
| CPU (digital)       | Nicolay Beluchenko / Andy Stearns | 2016 | digital_cpu.rle | 1 048 576 | ~12   |

Each witness asserts that `evolveHashlifeFastMemo N pattern` produces
the expected target configuration after `N` generations. The
generation count is chosen at a notable milestone of the pattern's
public demo (e.g. the OTCA "one on/off cycle" is 35 328 generations,
the published Gemini self-replication completes in 33 699 586).

### Status

- **Phase 3b** : `hashlifeResultAux` proven structurally recursive,
  light-cone bound `mem_lightCone_of_manhattan_le` closed (PR #2173).
  Remaining sorries in `Conway.Life.HashlifeCorrectness` are
  level-2/step containment lemmas, independent of this file.
- **Phase 3c memoization** : DONE. `Conway.Life.HashlifeMemo` now
  provides a real fuel-keyed memoized Hashlife
  (`evolveHashlifeFastMemo`) proven equal to the Phase 3b reference
  (`evolveHashlifeFastMemo_eq_evolveHashlifeFast`, no sorry).
- **Phase 3c patterns** (this file) : the UnitCell (15 KB) then the OTCA
  (165 KB) are now genuinely loaded (`include_str` + `RLE.parseRLE!`,
  see below) — the file-loading mechanism this module awaited has existed
  since Lean 4.33, and the kernel parses the archive's largest RLE without
  a source literal. Gemini and CPU remain *placeholder empty grids* (Gemini's
  RLE is gitignored, the CPU's is absent) and their witnesses remain
  **vacuously true** (`evolveHashlifeFastMemo_empty`).
- **The RLE on disk is not the pillar's pattern** : this row targeted
  Beluchenko's UnitCell (2011, period **4 096**), but the archive only holds
  `p5760unitlifecell.rle` — the "closest available", which
  `patterns/README.md` credits to **David Bell** with period **5 760**.
  Measurement of 2026-10-09: the latter really is period 5 760, so "4 096" was
  not a wrong number — it describes **a different pattern**, absent from the
  archive. The `unitcellGens := 5760` below therefore describes the pattern
  **actually loaded**. The authorship (Beluchenko 2011 here, David Bell in
  `patterns/README.md`) remains **open** : measurement does not settle
  attribution.
- **The UnitCell period witness is NOT EXPRESSIBLE in this engine**
  (measured 2026-10-09, #19989) — and it is not a budget question:
  `Grid` is a sparse **borderless** list (`evolveHashlifeFastMemo` falls back
  to `evolve`), while the UnitCell is an **open system** that emits gliders
  which leave forever. Sparse simulator calibrated against `life_synthesize`:
  over 8 000 generations the population stays ~4 840 while the extent grows
  from 499² to 3 705 × 3 795, and **no state ever repeats** — so
  `evolveHashlifeFastMemo N unitcellInitial = unitcellInitial` has no solution
  `N`. The period **5 760** is nevertheless confirmed *borderlessly* on a
  **500 × 500 torus** (first repetition gen 11324 == gen 5564), which
  validates both the source filename and the "5 760" row of
  `patterns/README.md`.
  Formalizing it needs a **toroidal** engine: one exists as of this tranche
  (`Conway.Life.Torus`), but the 5 760 period stays a **measured** result
  rather than a theorem (5 760 generations over 250 000 cells, out of reach of
  `decide`).
- **The OTCA: confinement observed over the measured window — measured
  2026-10-09 (#19989, tranche 3), refuting nothing**: over 1 800
  generations the extent stays **strictly** 2058 × 2058 (no cell outside
  the initial box at any sampled generation) while the population
  oscillates within [63 955, 64 798]: the machinery runs and the window
  shows **no escape** — unlike the UnitCell, whose openness is measured.
  The 2026-10-09 measurement bounded three distinct questions and
  settled none of them; the 2026-12-14 measurement settles one and
  leaves another open: (a) **observed confinement ≠ proven
  confinement** — a glider born between two samples may interact or
  die without any sample seeing it, so the window does not rule out a
  transient exit; (b) **recurrence** — the orbit is **periodic in the
  long run**: at 70 656 generations the population is 22 755, and the
  samples at 105 984 and 141 312 are **identical** to the one at
  70 656 — same state, no offset — the period there divides 35 328,
  its exact value still unknown; the initial state, on the other hand,
  does **not** belong to that cycle (42 298 cells of difference);
  (c) **return to the initial state** — the
  period witness `evolveHashlifeFastMemo 35328 otcaInitial =
  otcaInitial` is **measured false** on the archived pattern (two
  independent engines — the lake's Hashlife and a dense numpy/numba
  one — which agree): at 35 328 generations the population is 64 697
  instead of 64 691, and the two states differ by 52 units (29 on
  the result's side, 23 on the initial state's side) — the initial
  state is therefore **not** recovered. What stays open: the exact
  period of the stabilized orbit and the existence of another
  formulation of a period witness. The Lean feasibility of the
  witness, on the other hand, remains unmeasured: tranche 4 showed
  that the `native_decide` evaluation does not terminate within 2 h
  on this machine (two attempts, the lake's replays consumed within
  seconds then silence until the timeout, no `.olean` produced) — a
  ceiling of the organ **measured here**, liftable on a better-endowed
  machine. The prediction "an isolated metapixel on a borderless grid
  does not return to its initial state" is therefore **confirmed** in
  the strong sense: the initial state is not recovered — nor is any
  translate of it, the cycle's population (22 755) differing from the
  initial state's (64 691) — the measurement does not yet say what the
  period of the stabilized orbit is.
- **Paired negative witnesses** (criterion 2 of #19989):
  `pulsar_period1_negative` and `pulsar_period2_negative` accompany
  `pulsar_period3`, so the period is **exactly** 3 and not merely a divisor of
  3. This is the lake's only **positive** period witness, hence the only one
  that can receive a pair: for the UnitCell the pair is impossible
  *a fortiori* (the positive is not expressible — open system, measured,
  see above); for the OTCA the question is **open** (confinement
  observed over the measured window — the positive remains a
  hypothesis, see above); for
  Gemini/CPU the grids are still empty, where a negative would measure
  nothing real.
  The OTCA and UnitCell **do** receive a negative witness, but of the
  **dynamism** kind — `otca_not_stilllife` and `unitcell_not_stilllife`
  (`step g ≠ g` via a birth site): a different property from the period,
  which needs no positive partner, and whose negative witness is the
  empty grid (`emptyGridIsStillLife`).
- **Future** : the CPU (once its RLE is loaded by the same mechanism) — its
  border question remains to be settled by the same measurement method.

### `native_decide` anchoring policy (#21833)

Every `native_decide` declaration creates a **named** axiom
(`<thm>._native.native_decide.ax_1_1`): the `proof-integrity-audit` gate
lists them **by name**, never by a wildcard.

| File | Anchors before #21833 | Anchors after | Declarations turned back into derivations |
|---|---|---|---|
| `Conway.Life.Pillars` | 7 | 5 | `otca_initial_nonempty`, `unitcell_initial_nonempty` |
| `Conway.Life.Pillars_en` | 7 | 5 | the two `_en` siblings |

The 8 anchors **kept** per file are the **independent** kernel
certifications: `pulsar_period3` (positive — period 3),
`pulsar_period1_negative` and `pulsar_period2_negative` (paired
negatives), `otca_initial_population` (64 691 cells),
`unitcell_initial_population` (4 761 cells), the two birth-site
bundles `otca_facts` / `unitcell_facts` (dynamism negative witness, this
PR), and `turingmachine_facts` (the Turing machine witness, #17465) —
each one carries a claim nothing else carries.

The 2 removed declarations lose nothing: `otca_initial_nonempty` and
`unitcell_initial_nonempty` are now **derived** from the measured
population (`omega` over the length). A theorem that depends on another
anchor creates no new one — `#print axioms` is the authority, not the
presence of a `native_decide` in the text.

Measurement of the #21833 slimming: 7 declarations per file before,
**5 anchors measured by `#print axioms`** after (14 → 10 for the
FR/`_en` pair), build `Build completed successfully (3014 jobs)`
(`Conway.Life.Pillars`: 804 s, `Conway.Life.Pillars_en`: 803 s), pinned
toolchain `v4.33.0`. Since then, #17465 added the `turingmachine_facts`
anchor (6 per file); the two birth-site bundles added by this PR bring the
total to **8 anchors per file** (16 for the FR/`_en` pair) — to be
re-confirmed by the CI `#print axioms` gate.

### Why a separate file ?

These theorems exercise `native_decide` on large patterns; compile
times explode (`9^k` recursion on each subcell). Keeping them in a
distinct module lets the rest of `Conway.Life` build quickly while
`Pillars.lean` can be opted into via `lake build Conway.Life.Pillars`
when needed.

### Why scaffold the witnesses now ?

User mandate 2026-06-01 : prepare a complete-presentation scaffold so
that the Annex F roadmap of `JeuDeLaVie/GOL-01-Regles-Vie-Lean-Python.ipynb` is concrete and
visible. Memoization was validated at the start of Phase 3 ; the
witnesses are the natural endpoint.
-/

import Conway.Life
import Conway.Life.MacroCell
import Conway.Life.Hashlife
import Conway.Life.HashlifeMemo
import Conway.Life.RLE

namespace Conway
namespace Life
namespace Pillars_en

/-! ## Pattern archive

RLE files for the four pillars live in `patterns/` alongside this
Lean project. They were downloaded from the copy.sh mirror of the
LifeWiki community archive:

  `https://copy.sh/life/examples/<name>.rle`

| File                | Grid size    | Size (KB) | Pillar theorem            |
|---------------------|-------------|-----------|---------------------------|
| `otcametapixel.rle` | 2058 × 2058 | 165       | `otca_initial_population` |
| `p5760unitlifecell.rle` | 499 × 499 | 15     | `unitcell_initial_population` |
| `turingmachine.rle` | 1714 × 1647 | 104       | `turingmachine_initial_population` |
| `gemini.rle`        | huge        | 5 300     | `gemini_witness`          |

`gemini.rle` (5.3 MB) is gitignored due to size; the notebook's
`fetch_rle()` re-downloads it on demand with disk caching.

The RLE files are **too large** for Lean string literals (OTCA alone is
165 KB of RLE text; the Lean kernel would need to parse it at compile
time). A file-loading mechanism does exist since Lean 4.33, however:
`include_str` embeds the content at compile time, with the path relative
to the source file. It is used below for the UnitCell (15 KB) and the OTCA
(165 KB) ; only Gemini (gitignored) remains to be done.

## Pattern placeholders

Each pillar needs (a) its initial RLE-decoded `Grid`, (b) the target
generation count, (c) the expected post-evolution `Grid` (also from
the published source). For the scaffold we declare opaque names with
trivial bodies ; the real patterns will be loaded via
`Conway.Life.RLE.parseRLE` in Phase 3c.

These are **defs**, not `axiom`s — they have a concrete trivial body
(`Grid.empty`) so no axiom is introduced. They will be replaced by
parsed RLE in the actual pillar PR. -/

/-- OTCA metapixel RLE source, embedded at compile time via `include_str`.
    The path is relative to THIS file (`Conway/Life/`). At 165 KB it is the
    largest pattern ever loaded into the lake — the "too large for the
    kernel" assumption is exactly what this tranche tests (see Status
    above). -/
def otcaRLE : String := include_str "../../patterns/otcametapixel.rle"

/-- OTCA metapixel initial state, decoded from the RLE by the repository's
    **proven** parser (`Conway.Life.RLE.parseRLE`). Measured population:
    64 691 live cells in a 2058 × 2058 box. -/
def otcaInitial : Grid := RLE.parseRLE! otcaRLE

/-- Generation count of the metacell's on/off cycle (published value from
    Brice Due's demo). -/
def otcaGens : Nat := 35328

/-- UnitCell RLE source, embedded at compile time via `include_str`.
    The path is relative to THIS file (`Conway/Life/`), not to the package
    root. -/
def unitcellRLE : String := include_str "../../patterns/p5760unitlifecell.rle"

/-- UnitCell initial state, decoded from the RLE by the repository's
    **proved** parser (`Conway.Life.RLE.parseRLE`). Measured population:
    4 761 live cells on a 499 × 499 box. -/
def unitcellInitial : Grid := RLE.parseRLE! unitcellRLE

/-- Generation count for one period of the pattern **actually loaded**:
    **5 760**, a measured value (see "Status" above). The `4 096` that stood
    here describes Beluchenko's UnitCell, which is **not** the archive's
    pattern (`p5760unitlifecell.rle`, cf. `patterns/README.md`). -/
def unitcellGens : Nat := 5760

/-- Gemini self-replicator initial state. Loaded from RLE in Phase 3c. -/
def geminiInitial : Grid := ([] : Grid)

/-- Gemini state after one full self-replication cycle (33 699 586 gens). -/
def geminiTarget : Grid := ([] : Grid)

/-- Generation count for one Gemini self-replication cycle. -/
def geminiGens : Nat := 33699586

/-- Digital CPU initial state. Loaded from RLE in Phase 3c. -/
def cpuInitial : Grid := ([] : Grid)

/-- Digital CPU state after a representative cycle (1 048 576 gens). -/
def cpuTarget : Grid := ([] : Grid)

/-- Generation count for one Digital CPU cycle. -/
def cpuGens : Nat := 1048576

/-! ## RLE-proven witness example

The Pulsar (period-3 oscillator) is parsed from RLE in our RLE.lean
module and verified as an oscillator. It serves as a concrete
demonstration that the RLE → Grid → evolve pipeline works end-to-end.
The UnitCell (15 KB) then the OTCA (165 KB) are now loaded via
`include_str` (see above); Gemini (gitignored) and CPU (RLE absent)
await the same wiring. -/

/-- The Pulsar parsed from its RLE representation.
    Proven equal to the hand-written constant in RLE.lean. -/
def pulsarGrid : Grid := RLE.pulsar_parsed

/-- The Pulsar is a period-3 oscillator: after 3 generations it
    returns to its initial state. Proven via `native_decide`. -/
theorem pulsar_period3 :
    evolveHashlifeFast 3 pulsarGrid = pulsarGrid := by
  native_decide

/-- **Paired negative witness** for `pulsar_period3`: the period is not 1 —
    the Pulsar is not a still life. Without this check, `pulsar_period3`
    alone would say nothing about the value `3`, only about *some* divisor
    of 3. -/
theorem pulsar_period1_negative :
    evolveHashlifeFast 1 pulsarGrid ≠ pulsarGrid := by
  native_decide

/-- **Paired negative witness**: the period is not 2 either. Together the two
    negatives establish that the period is **exactly** 3. -/
theorem pulsar_period2_negative :
    evolveHashlifeFast 2 pulsarGrid ≠ pulsarGrid := by
  native_decide

/-! ## Witness theorems

Each theorem asserts that `evolveHashlifeFastMemo N pattern = target`
for the corresponding pillar. The proof is intended to be a single
`by native_decide` once memoization lands. -/

/-- **OTCA metapixel** — Brice Due 2006.

    The first programmable metacell: 2058 × 2058, population 64 691,
    able to emulate any Life-like cellular automaton — Life simulating
    *itself*. When zoomed out, the metacell's ON and OFF states are
    visible. The published ON→OFF→ON cycle completes in 35 328
    generations (source: conwaylife.com/wiki/OTCA_metapixel).

    **There is no period witness here — and the 35 328 witness is now
    measured false.** Measurement of 2026-12-14, two independent
    engines (the lake's Hashlife and a dense numpy/numba one) which
    agree: at 35 328 generations the population is 64 697 instead of
    64 691, and the two states differ by 52 units (29 on the result's
    side, 23 on the initial state's side) — the initial state is
    **not** recovered. What stays open: the exact period of the
    stabilized orbit (population 22 755 at 70 656 generations, the
    samples at 105 984 and 141 312 being **identical** to the one at
    70 656 — the period there divides 35 328) and the existence of
    another formulation of a period witness. The Lean feasibility of
    the witness remains, on the other hand, unmeasured: tranche 4 made
    a **first, inconclusive attempt** within 2 h on this machine (no
    `.olean` produced; ceiling liftable on a better-endowed machine).

    What is proven here, and **non-vacuously**, is that the loaded grid
    is real: 165 KB of RLE through the same `include_str` +
    `RLE.parseRLE!` pipeline as the UnitCell — the
    `evolveHashlifeFastMemo_empty` route is closed for this pattern. -/
theorem otca_initial_population : otcaInitial.length = 64691 := by
  native_decide

/-- The loaded OTCA grid is not empty. Independent cross-check: the same
    population (64 691) is measured by direct Python counting of the `o`
    runs in the source RLE.

    **The proof is derived, not re-evaluated**: non-emptiness follows from
    the population measured by `otca_initial_population` — a non-zero
    population excludes the empty list. This theorem therefore no longer
    carries its own `native_decide` anchor: it inherits the one used on the
    population, and the module loses one independent native certification in
    favor of an arithmetic deduction on the kernel. -/
theorem otca_initial_nonempty : otcaInitial ≠ ([] : Grid) := by
  intro h
  have hpop := otca_initial_population
  have hl := congrArg List.length h
  simp only [List.length_nil] at hl
  omega

/-! ## OTCA negative witness

The period 35 328 is not provable here: it would require running the full
evolution over 64 691 cells, beyond the reference engine (see above). What
this formalisation proves in exchange — and this is the **negative witness**
that #17465's criterion 2 asks for — is that the loaded grid is **not** a
still life.

The witness is a **birth site**: a dead cell with exactly three live Moore
neighbours. Rule B3 makes it be born, so `step g ≠ g`. The proof is
**local** (no full evolution), which is why it applies to a 64 691-cell
pattern. The site `(4, 169)` is measured by direct Python count of the source
RLE; the `(row, col)` convention of `RLE.parseRLE!` is validated on the Turing
machine (site `(9, 256)`, below), which reproduces the three facts exactly. -/

/-- **Measured facts** about the OTCA birth site, established by **a single**
    `native_decide` evaluation.

    The grouping is not cosmetic: every `native_decide` site re-evaluates
    `RLE.parseRLE!`, reparsing the source RLE and retrieving the 64 691 cells
    of the grid. One pass establishes the three site facts; the theorems
    below are only projections, free at the kernel level. The population
    (64 691) is not grouped here: it already carries its own anchor in
    `otca_initial_population`. -/
theorem otca_facts :
    (4, 169) ∉ otcaInitial ∧
    (4, 169) ∈ otcaInitial.flatMap mooreNeighbors ∧
    liveNeighborCount otcaInitial (4, 169) = 3 := by
  native_decide

/-- The cell `(4, 169)` is **dead** in the loaded OTCA grid. -/
theorem otca_birth_site_absent : (4, 169) ∉ otcaInitial :=
  otca_facts.1

/-- The cell `(4, 169)` is a Moore neighbour of at least one live cell of the
    OTCA grid: it is therefore a **candidate** for the next step. -/
theorem otca_birth_site_adjacent :
    (4, 169) ∈ otcaInitial.flatMap mooreNeighbors :=
  otca_facts.2.1

/-- The cell `(4, 169)` has **exactly three** live Moore neighbours in the
    OTCA grid: it is a **birth site** (rule B3). -/
theorem otca_birth_site_count :
    liveNeighborCount otcaInitial (4, 169) = 3 :=
  otca_facts.2.2

/-- **OTCA negative witness**: the loaded grid is **not** a fixed point of
    the evolution — a cell is born at `(4, 169)`.

    **Negative witness** in the sense of #17465: the neighbouring pattern
    that does NOT satisfy the property is the empty grid —
    `Conway.Life.emptyGridIsStillLife` shows `step [] = []`, so the empty
    placeholder IS a fixed point. This control shows the witness above
    **bites**: without it, nothing would distinguish the loaded OTCA from an
    empty grid. -/
theorem otca_not_stilllife :
    step otcaInitial ≠ otcaInitial :=
  birthSiteNotFixed otca_birth_site_absent
    otca_birth_site_adjacent otca_birth_site_count

/-- **UnitCell** — Nicolay Beluchenko 2011.

    A smaller OTCA-style metacell with period **5 760**, roughly 9× the speed
    of OTCA. The pattern uses a different internal architecture (p5760 core)
    making it complementary to OTCA.

    **There is no period witness here, and that is a result, not an
    omission.** The 5 760 period is not expressible in this engine: `Grid` is
    a sparse **borderless** list (`evolveHashlifeFastMemo` falls back to
    `evolve`), and the UnitCell is an **open system** — it emits gliders that
    leave forever. Measurement (sparse simulator calibrated against
    `life_synthesize`): over 8 000 generations the population stays ~4 840
    while the extent grows from 499² to 3 705 × 3 795, and **no state ever
    repeats** — so `evolveHashlifeFastMemo N unitcellInitial = unitcellInitial`
    has no solution `N`.

    The period is real, but belongs to the **tiled** reading: measured
    *borderlessly* on a 500 × 500 torus (first repetition gen 11324 ==
    gen 5564, i.e. 5 760). The toroidal engine that formalization required now
    exists: `Conway.Life.Torus`. It carries its own witnesses, including
    `Torus.blinker_torus3_dies` — the blinker that oscillates forever on the
    plane dies within two generations on a 3 × 3 torus: it is the boundary
    model, not the pattern, that decides the fate. The 5 760 period itself
    remains out of reach of a `decide` proof (5 760 generations over 250 000
    cells): a **measured** result, not a theorem.

    What IS provable here, and **non-vacuous**, is that the loaded grid is
    real: exactly what the `evolveHashlifeFastMemo_empty` route used by the
    other three witnesses closes off. -/
theorem unitcell_initial_population : unitcellInitial.length = 4761 := by
  native_decide

/-- The loaded UnitCell grid is non-empty — the
    `evolveHashlifeFastMemo_empty` route is therefore **closed** for this
    pattern, which makes the period witness impossible *a fortiori*.
    Independent cross-check: the same population (4 761) is measured by
    `scripts/lean/rle_to_lean_grid.py`.

    **The proof is derived, not re-evaluated**: non-emptiness follows from
    the population measured by `unitcell_initial_population` — a non-zero
    population excludes the empty list. This theorem therefore no longer
    carries its own `native_decide` anchor: it inherits the one used on the
    population, and the module loses one independent native certification in
    favor of an arithmetic deduction on the kernel. -/
theorem unitcell_initial_nonempty : unitcellInitial ≠ ([] : Grid) := by
  intro h
  have hpop := unitcell_initial_population
  have hl := congrArg List.length h
  simp only [List.length_nil] at hl
  omega

/-! ## UnitCell negative witness

As for the OTCA, the period 5 760 is not provable here (5 760 generations
over 4 761 cells, beyond the reference engine), and the pattern is moreover
an **open system** (escaping gliders). The proven negative witness is the
same: the loaded grid is **not** a still life. The birth site `(14, 176)` is
measured by direct Python count of the source RLE, at the same `(row, col)`
convention validated on the Turing machine. -/

/-- **Measured facts** about the UnitCell birth site, established by **a
    single** `native_decide` evaluation. One pass establishes the three site
    facts; the theorems below are only projections, free at the kernel level.
    The population (4 761) already carries its own anchor in
    `unitcell_initial_population`. -/
theorem unitcell_facts :
    (14, 176) ∉ unitcellInitial ∧
    (14, 176) ∈ unitcellInitial.flatMap mooreNeighbors ∧
    liveNeighborCount unitcellInitial (14, 176) = 3 := by
  native_decide

/-- The cell `(14, 176)` is **dead** in the loaded UnitCell grid. -/
theorem unitcell_birth_site_absent : (14, 176) ∉ unitcellInitial :=
  unitcell_facts.1

/-- The cell `(14, 176)` is a Moore neighbour of at least one live cell of
    the UnitCell grid: it is therefore a **candidate** for the next step. -/
theorem unitcell_birth_site_adjacent :
    (14, 176) ∈ unitcellInitial.flatMap mooreNeighbors :=
  unitcell_facts.2.1

/-- The cell `(14, 176)` has **exactly three** live Moore neighbours in the
    UnitCell grid: it is a **birth site** (rule B3). -/
theorem unitcell_birth_site_count :
    liveNeighborCount unitcellInitial (14, 176) = 3 :=
  unitcell_facts.2.2

/-- **UnitCell negative witness**: the loaded grid is **not** a fixed point
    of the evolution — a cell is born at `(14, 176)`.

    **Negative witness** in the sense of #17465: the empty grid is, it, a
    fixed point (`Conway.Life.emptyGridIsStillLife`) — the witness above
    distinguishes it from the loaded UnitCell. -/
theorem unitcell_not_stilllife :
    step unitcellInitial ≠ unitcellInitial :=
  birthSiteNotFixed unitcell_birth_site_absent
    unitcell_birth_site_adjacent unitcell_birth_site_count

/-! ## Turing machine witness

Paul Rendell's Turing machine (April 2000) is the most famous pattern
of the community after the four pillars: a Turing machine whose program
is written into a Conway grid. The file `turingmachine.rle` (104 KB,
1714 × 1647 box) is **already in the tree**; until now it was only a
story in the pattern archive table.

What was missing: a **proven** witness. The pattern is genuinely loaded
(`include_str` + `RLE.parseRLE!`, like the OTCA and the UnitCell), and
it gets the pair of loading witnesses (population, non-vacuity) **plus**
a **dynamism** witness: the machine is not inert.

The dynamism witness cannot be a period witness: a period would require
running the full evolution of the pattern, and the reference engine
`Conway.Life.evolve` is **quadratic** — the membership test
`isAlive g p = g.elem p` is a linear search in the sorted list, repeated
for every candidate cell, i.e. about `9 × 36 549` candidate cells at
`O(n)` each. We therefore use `Conway.Life.birthSiteNotFixed`: a
**birth site** — a dead cell with exactly three live Moore neighbors —
is enough to prove that the grid is not a fixed point, and that proof is
**local**. -/

/-- RLE source of Paul Rendell's Turing machine, embedded at compile time
    by `include_str` (104 KB, 1714 × 1647 box). The path is relative to
    THIS file (`Conway/Life/`). -/
def turingmachineRLE : String := include_str "../../patterns/turingmachine.rle"

/-- Initial state of the Turing machine, decoded from the RLE by the
    repository's **proven** parser (`Conway.Life.RLE.parseRLE`). Measured
    population: 36 549 live cells. -/
def turingmachineInitial : Grid := RLE.parseRLE! turingmachineRLE

/-- **Measured facts** on the loaded Turing grid, established by **a single**
    `native_decide` evaluation.

    The grouping is not cosmetic: every `native_decide` site re-evaluates
    `RLE.parseRLE!`, hence re-parses the RLE source and re-sorts the
    36 549 cells of the grid. A single pass suffices to establish the
    four facts; the theorems below are mere projections of it, free at
    kernel level. -/
theorem turingmachine_facts :
    turingmachineInitial.length = 36549 ∧
    (9, 256) ∉ turingmachineInitial ∧
    (9, 256) ∈ turingmachineInitial.flatMap mooreNeighbors ∧
    liveNeighborCount turingmachineInitial (9, 256) = 3 := by
  native_decide

/-- The loaded Turing grid has exactly **36 549 live cells**.
    Independent cross-check: the lake's measurement table
    (`scripts/README.md`) carries the same value for this pattern. -/
theorem turingmachine_initial_population : turingmachineInitial.length = 36549 :=
  turingmachine_facts.1

/-- The loaded Turing grid is non-empty: the placeholder route
    `([] : Grid)` is **closed** for this pattern. -/
theorem turingmachine_initial_nonempty : turingmachineInitial ≠ ([] : Grid) := by
  intro h
  have hlen : turingmachineInitial.length = 0 := by rw [h, List.length_nil]
  have hpop : turingmachineInitial.length = 36549 := turingmachine_facts.1
  rw [hlen] at hpop
  exact absurd hpop (by decide)

/-- Cell `(9, 256)` is **dead** in the loaded Turing grid. -/
theorem turingmachine_birth_site_absent : (9, 256) ∉ turingmachineInitial :=
  turingmachine_facts.2.1

/-- Cell `(9, 256)` is a Moore neighbor of at least one live cell of the
    Turing grid: it is therefore a **candidate** for the next step. Its
    three live neighbors are `(9, 257)`, `(10, 256)` and `(10, 257)`. -/
theorem turingmachine_birth_site_adjacent :
    (9, 256) ∈ turingmachineInitial.flatMap mooreNeighbors :=
  turingmachine_facts.2.2.1

/-- Cell `(9, 256)` has **exactly three** live Moore neighbors in the
    Turing grid: it is a **birth site** (rule B3). -/
theorem turingmachine_birth_site_count :
    liveNeighborCount turingmachineInitial (9, 256) = 3 :=
  turingmachine_facts.2.2.2

/-- **Dynamism witness for the Turing machine**: the loaded grid is not a
    fixed point of the evolution — the machine **executes** at least one
    B3/S23 transition (a cell is born at `(9, 256)`).

    The proof is local (a birth site), hence applicable to a pattern of
    36 549 cells whose full evolution is not computable by the reference
    engine.

    **Paired negative witness**: `Conway.Life.emptyGridIsStillLife` shows
    that the empty grid — the placeholder that would replace the unloaded
    pattern — is itself a fixed point. Without this control, the witness
    above would not distinguish the loaded pattern from an empty grid
    swapped in. -/
theorem turingmachine_not_stilllife :
    step turingmachineInitial ≠ turingmachineInitial :=
  birthSiteNotFixed turingmachine_birth_site_absent
    turingmachine_birth_site_adjacent turingmachine_birth_site_count

/-- **Gemini witness** — Andrew Wade 2010.

    The first self-replicating universal constructor in Life. Gemini
    creates a complete copy of itself in 33 699 586 generations across
    a level-14 quadtree. This is the **flagship witness** — it
    demonstrates that Life is capable of open-ended self-replication,
    the strongest form of universality. Named for the Gemini
    constellation (twins).

    This is the hardest target: level-14 quadtree + 33M generations.
    Phase 3c : `by native_decide` with memoized Hashlife.
    Currently vacuous (placeholder empty grids, see Status above). -/
theorem gemini_witness :
    evolveHashlifeFastMemo geminiGens geminiInitial = geminiTarget :=
  evolveHashlifeFastMemo_empty geminiGens

/-- **Digital CPU witness** — Beluchenko / Andy Stearns 2016.

    A programmable digital CPU constructed from OTCA metapixels. It
    executes one instruction cycle in 1 048 576 generations (level-12
    quadtree). Demonstrates that Life can implement arbitrary
    computation — not just simulate a cell, but run a program.
    Detailed in Adam P. Goucher's 2016 analysis on the conwaylife.com
    forum.

    Phase 3c : `by native_decide` with memoized Hashlife.
    Currently vacuous (placeholder empty grids, see Status above). -/
theorem cpu_witness :
    evolveHashlifeFastMemo cpuGens cpuInitial = cpuTarget :=
  evolveHashlifeFastMemo_empty cpuGens

end Pillars_en
end Life
end Conway
