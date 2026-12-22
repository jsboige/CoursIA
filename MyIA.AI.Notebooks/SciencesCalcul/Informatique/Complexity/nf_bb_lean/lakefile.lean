import Lake
open Lake DSL

/-!
# nf_bb_lean -- consommateur epingle de NF185

Jalon 2 de #27537 (Greffe D) : consommer le paquet Lean `jpointcalibration`
de `wlad-svennik/notes` au commit
`604f0f54fd564de283a92776e3c874ed9b529f9c`, **sans vendoring** (aucune
licence n'est publiee au niveau du depot amont).

L'amont publie ce paquet sous forme d'archive
`nf-bb185/NF_Eight_Row_185_Verification.zip`, pas comme un sous-repertoire
lisible : un `require ... from git ... / "sous-repertoire"` ne peut donc
rien atteindre. Les 268 sources epinglees sont materialisees par
`fetch_upstream.py` (telechargement au pin, empreinte SHA-256, extraction
bornee, verification de chaque fichier contre la table
`source-sha256.json` de l'amont) sous `.lake/upstream/nf185/src/`, hors
depot.

## Pourquoi une bibliotheque du consommateur, et non un paquet par chemin

L'amont n'a aucun `lean_lib` dans son `lakefile.toml` : il compile ses
modules un a un avec `lean -o` (son `replay.py`). Une dependance par chemin
lirait donc sa configuration sans jamais elaborer une de ses sources.
Mesure sur Lake 5.0.0 / Lean 4.35.0 : `lake build` y est vert sans rien
construire de l'amont, et l'import d'un de ses modules echoue.

La bibliotheque `NF185` porte donc les 268 modules amont par leurs noms
**explicites**, sous leur `srcDir` extrait, et c'est une cible par defaut
comme le temoin : `lake build` compile les 268. Une racine declaree sans
source fait echouer le build (mesure : `error: NF185: some modules have bad
imports or could not be read`). C'est pourquoi `fetch_upstream.py`
s'execute avant le build : sans sources, le build est rouge, pas creux.

Aucune option n'est imposee aux sources amont : elles portent les leurs
(127 `set_option maxHeartbeats`, 68 `set_option autoImplicit`, mesures sur
les 268 fichiers epingles). Les options du consommateur vivent sur sa
seule bibliotheque.

## Ce que ce lac n'est pas

Il n'est pas le paquet amont : il n'en reprend ni le nom, ni le
`lakefile.toml`, ni la dependance `doc-gen4` (sans usage pour le theoreme).
Il epingle la meme revision Mathlib (`56a005855ea`), au manifeste de ce
lac. Le toolchain suit l'amont (v4.35.0), groupe canonique du lac voisin
`busybeaver_lean` (doctrine R2).
-/

-- Mathlib a la revision de l'amont (son lake-manifest.json).
package «nf_bb_lean» where

require «mathlib» from git
  "https://github.com/leanprover-community/mathlib4"
  @ "56a005855ea17e0b0958f73ec801ae140b0a1679"

/-- Sources amont, extraites et epinglees hors depot : les 268 modules de
`source-sha256.json`, ni un de plus. Cible par defaut au meme titre que le
temoin : avec le seul temoin pour cible par defaut, `lake build` laissait
de cote `Table185Order`, qu'aucun module amont n'importe (mesure : ni
ligne de build ni `.olean` en quatre builds). -/
@[default_target]
lean_lib «NF185» where
  srcDir := ".lake/upstream/nf185/src"
  roots := #[
  `ArbitraryBooleanCounting, `ArbitraryBooleanFNF, `BinarySimulation,
  `Boot185, `BootFrame185, `C185PhysicalProtocol,
  `C188ChartRows, `C188GroundChart, `C188Logic,
  `C188Model, `C188RelabelBasis, `C188SearchCore,
  `C196Rows, `C200Rows, `C201GroundChart,
  `C201Logic, `C201Model, `C201Rows,
  `ChoppedChartNF, `ChoppedFour, `CombModelCore,
  `CombTheory, `CommandFields, `CompactEquivalence,
  `CompactLogic, `CompactModel, `CompactNF,
  `CompactRows, `ConNF.NF.Generic, `ConNF.NF.Hailperin,
  `ConNF.NF.NFModel, `ConNF.NF.NFUArith, `ConNF.NF.NFUConstr,
  `ConNF.NF.NFUCut, `ConNF.NF.NFUHartogs, `ConNF.NF.NFULadder,
  `ConNF.NF.NFUSat, `ConNF.NF.NFUSound, `CountSet,
  `CountWitness, `DedekindNaturals, `DominatedImplication,
  `Eight187Cold, `Eight187ColdBatches, `Eight187ColdCore,
  `Eight187ColdStartup, `Eight187Control, `Eight187Exact,
  `Eight187FrozenMP, `Eight187Literal, `Eight187Origin,
  `Eight187Outer, `Eight187Raw, `Eight187Register,
  `Eight187RegisterAX, `Eight187Rows, `Eight187Search,
  `Eight187SearchCore, `Eight187SearchWords, `Eight187Seed,
  `EightMachine185, `EightOrientation, `EightSeed,
  `End185, `FnBool, `FnInfinity,
  `FnInterpretsNFU, `FnSets, `FnTheory,
  `Foundation.FirstOrder.LJ.Basic, `Foundation.FirstOrder.LJ.GoedelGentzen, `Foundation.FirstOrder.LK.Basic,
  `Foundation.FirstOrder.LK.Completeness.CanonicalModel, `Foundation.FirstOrder.LK.Completeness.CountableSublanguage, `Foundation.FirstOrder.LK.Completeness.CounterModel,
  `Foundation.FirstOrder.LK.CutFree, `Foundation.FirstOrder.LK.Eq, `Foundation.FirstOrder.LK.Hauptsatz,
  `Foundation.FirstOrder.LK.Interpretation, `Foundation.FirstOrder.LK.Soundness, `Foundation.FirstOrder.SetTheory.BST.Basic,
  `Foundation.FirstOrder.SetTheory.Basic, `Foundation.FirstOrder.SetTheory.Basic.Hierarchy, `Foundation.FirstOrder.SetTheory.Basic.Misc,
  `Foundation.FirstOrder.SetTheory.Basic.Model, `Foundation.FirstOrder.SetTheory.Schemata, `Foundation.FirstOrder.SetTheory.Z.Basic,
  `Foundation.FirstOrder.SetTheory.Z.Model, `Foundation.FirstOrder.Syntax.Classical.BinderNotation, `Foundation.FirstOrder.Syntax.Classical.Bounding,
  `Foundation.FirstOrder.Syntax.Classical.BoundingHierarchy, `Foundation.FirstOrder.Syntax.Classical.Coding, `Foundation.FirstOrder.Syntax.Classical.Eq,
  `Foundation.FirstOrder.Syntax.Classical.Formula, `Foundation.FirstOrder.Syntax.Classical.Operator, `Foundation.FirstOrder.Syntax.Classical.Padding,
  `Foundation.FirstOrder.Syntax.Classical.Rew, `Foundation.FirstOrder.Syntax.Intuitionistic.Formula, `Foundation.FirstOrder.Syntax.Intuitionistic.Rew,
  `Foundation.FirstOrder.Tarski.AesopInit, `Foundation.FirstOrder.Tarski.Basic, `Foundation.FirstOrder.Tarski.Definability,
  `Foundation.FirstOrder.Tarski.Elementary, `Foundation.FirstOrder.Tarski.Eq, `Foundation.FirstOrder.Tarski.Model,
  `Foundation.FirstOrder.Tarski.Operator, `Foundation.FirstOrder.Tarski.Ultraproduct, `Foundation.Logic.Calculus,
  `Foundation.Logic.Entailment, `Foundation.Logic.ForcingRelation, `Foundation.Logic.LogicSymbol,
  `Foundation.Logic.Semantics, `Foundation.Propositional.Entailment.Cl, `Foundation.Propositional.Entailment.Int,
  `Foundation.Propositional.Entailment.Minimal, `Foundation.Syntax.Predicate.Language, `Foundation.Syntax.Predicate.Quantifier,
  `Foundation.Syntax.Predicate.Rew, `Foundation.Syntax.Predicate.Term, `Foundation.Vorspiel.AdjunctiveSet,
  `Foundation.Vorspiel.Empty, `Foundation.Vorspiel.ExistsUnique, `Foundation.Vorspiel.Fin.Basic,
  `Foundation.Vorspiel.Fin.Matrix, `Foundation.Vorspiel.Finset.Basic, `Foundation.Vorspiel.Finset.Card,
  `Foundation.Vorspiel.Function, `Foundation.Vorspiel.Graph, `Foundation.Vorspiel.IsEmpty,
  `Foundation.Vorspiel.List.Basic, `Foundation.Vorspiel.Matrix, `Foundation.Vorspiel.Multiset,
  `Foundation.Vorspiel.Nat.Basic, `Foundation.Vorspiel.Nat.Matrix, `Foundation.Vorspiel.NotationClass,
  `Foundation.Vorspiel.Option, `Foundation.Vorspiel.Order.Dense, `Foundation.Vorspiel.Quotient,
  `Foundation.Vorspiel.String, `FunctionCut, `GroundAlgebra,
  `GroundRows, `Host, `HostTerm,
  `JJ203Range, `MacModel, `MacTheories,
  `MachineBits, `MachineBoot, `MachineCountdown,
  `MachineFrame, `MachineSource, `MachineSourceData,
  `MachineTable, `Margin185, `MutualInterpretability,
  `NF185Exact, `NF188FiniteRows, `NF188OldBasis,
  `NF188Tester, `NF210.MachineSemantics, `NFChoiceForms,
  `NFFn, `NFInterpretations, `NFInterpretsComb,
  `NFInterpretsFn, `NFMac, `NFRel,
  `NFSpecker, `NFStrat, `NFTheories,
  `NFUConsistent, `NFUInterpretsNF, `NFUInterpretsNFEq,
  `NFUJensen, `NFUJensenModel, `NFUShift,
  `NFUTerm, `NormalizedBasis, `NormalizedToComb,
  `NumericalAXBatches, `NumericalAxioms, `NumericalCodes,
  `NumericalEmitter, `NumericalEmitterBatch, `NumericalEmitterChecking,
  `NumericalEmitterCode, `NumericalEmitterMachine, `NumericalEmitterMacros,
  `NumericalLogic, `NumericalModel, `NumericalOuter,
  `NumericalSemantics, `OrbitCounting, `P185ArithmeticPhaseComplete,
  `P185ArithmeticPhaseWords, `P185ArithmeticPhases, `P185ArithmeticReturnFinite,
  `P185CarryFinite, `P185CtrlWitness, `P185End,
  `P185MachineArithmeticReturnComplete, `P185MachineArithmeticReturns, `P185MachineBitsWord,
  `P185MachineCanonicalControl, `P185MachineCanonicalControlData, `P185MachineCanonicalControlMasks,
  `P185MachineCanonicalHalt, `P185MachineControlCarry, `P185MachineControlCarryCase,
  `P185MachineControlCarryComplete, `P185MachineControlCarryWords, `P185MachineControlCases,
  `P185MachineControlComplete, `P185MachineControlFrame, `P185MachineControlKernelArithmetic,
  `P185MachineControlKernelContracts, `P185MachineControlKernelControl, `P185MachineControlKernelEndpoint,
  `P185MachineControlKernelExecute, `P185MachineControlKernelExecution, `P185MachineControlKernelFiles,
  `P185MachineControlKernelLeft, `P185MachineControlKernelReverse, `P185MachineControlKernelRightShift,
  `P185MachineControlKernelSelectors, `P185MachineControlKernelWord, `P185MachineControlScan,
  `P185MachineDecrementWords, `P185MachineFrame, `P185MachineFrameCarry,
  `P185MachineFrameCarryGeometry, `P185MachineFrameDecrement, `P185MachineFrameIncrement,
  `P185MachineFrameIncrementWord, `P185MachineFrameUpdate, `P185MachineFrameWords,
  `P185MachineHaltGate, `P185MachineHaltWord, `P185MachineIngress,
  `P185MachineOpcode, `P185MachinePaddedWord, `P185MachinePhaseData,
  `P185MachinePhysicalArithmetic, `P185MachinePhysicalInterface, `P185MachinePhysicalValues,
  `P185MachinePrepare, `P185MachinePrepareComplete, `P185MachineRegisterSelection,
  `P185MachineSelectorRoundtrip, `P185MachineSource, `P185MachineSourceBounds,
  `P185MachineSourceData, `P185MachineSourceTargets, `P185MachineWordEncoding,
  `P185Signed, `P185SignedSource, `ProofCommands,
  `ProofWords, `RangeNFU, `SourceEnumeration,
  `SourceFields, `SourceRoundtrip, `TFmExtra,
  `Table185, `Table185Order, `WeakCalibration,
  `WeakTester,
  ]

/-- Temoin consommateur : cible par defaut de `lake build`. -/
@[default_target]
lean_lib «NfBb185» where
  leanOptions := #[⟨`autoImplicit, false⟩]
