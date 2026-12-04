import ShorECDLP.Submission.«2607_13816».Challenge.ResourceCertificate
import ShorECDLP.Submission.«2607_13816».Challenge.ActualPair

/-!
# B1.3: the Q-free coefficient table and the one-segment window programs

B1 drops R0's exact exceptional-point correction (`research/notes/B1-design.md`). This file
holds the program side; the basis maps, their validity and the agreement with R0 off the
exceptional event are in `B1Window.lean`.

- **The table.** R0's first-window rows carry the constant
  `65535·radixGeometric 16·h·G + 65535·radixGeometric 13·h·Q` (`firstWindowCoefficients`). B1
  drops it: row `i` is `firstWindowTable 0 ((2^(16*15)) • G) i` (`b1FirstWindowCoefficients`,
  B1-design §3.2), so no first-window row depends on Q. `b1CoefficientAt` has R0's 983,040-row
  shape and equals R0's `coefficientAt` on every row outside the first window
  (`b1CoefficientAt_of_ge`).
- **The window.** An addition window keeps one of R0's four segments, the coordinate program
  `sharedCoordinateProgram` (B1-design §1.3), inside R0's signed-address surround and bank
  relabeling (`b1Window`). The first window is R0's `actualFirstWindow`, read from the B1 table.
- **The plan and the entry.** `b1OuterPlan` uses these windows and resets `resetWires` (854 wires;
  the endpoint bank and comparator of `batchedResetWires` are never touched). The entry with `R`
  rounds is `streamingEntryB1Of R`.
- **Run lemmas** from every program to its source circuit, down to `b1OuterPlan_repeat_run`.
-/

namespace ShorECDLP.Paper2607_13816.ChallengeMigration
open ShorECDLP Quantum ShorECDLP.Challenge ShorECDLP.Secp256k1

/-! ## The table -/

/-- B1's first-window rows: R0's `firstWindowCoefficients` without its table constant, so the
`Q` coefficient is zero (B1-design §3.2). -/
def b1FirstWindowCoefficients (i : Nat) : PointCoeff :=
  coefficients ((i + (order-32768)) * 2^(16*15) + ((order+1)/2) * 2^(16*15)) 0

theorem b1FirstWindowTable_coefficients (P : Point) (hr : order • P = 0) (i : Nat) :
    firstWindowTable 0 ((2^(16*15)) • P) i =
      ((i + (order-32768)) * 2^(16*15) + ((order+1)/2) * 2^(16*15)) • P := by
  have hw : order • ((2^(16*15)) • P) = 0 := by
    rw [smul_comm, hr]
    exact nsmul_zero _
  rw [firstWindowTable, signedDigit_as_nsmul _ hw]
  simp only [signedWindowHalfPoint, add_nsmul, mul_smul, zero_add]

/-- Every B1 first-window row is a multiple of `G`; no row depends on the public key. -/
theorem b1FirstWindowCoefficients_point (i : Nat) (Q : Point) (hQ : order • Q = 0) :
    constantPoint Q (b1FirstWindowCoefficients i) = firstWindowTable 0 ((2^(16*15)) • G) i := by
  rw [b1FirstWindowCoefficients, coefficients_point _ _ Q hQ, zero_nsmul, add_zero]
  exact (b1FirstWindowTable_coefficients G generator_nsmul_eq_zero i).symm

/-- R0's 983,040-row layout, with B1's first-window rows. -/
def b1CoefficientAt (i : Fin 983040) : PointCoeff :=
  if i.val < 65536 then b1FirstWindowCoefficients i.val
  else if i.val < 557056 then
    leftCoefficients (14 - (i.val - 65536) / 32768) ((i.val - 65536) % 32768)
  else rightCoefficients (12 - (i.val - 557056) / 32768) ((i.val - 557056) % 32768)

def b1CoefficientTable : List PointCoeff := List.ofFn b1CoefficientAt

theorem b1CoefficientTable_length : b1CoefficientTable.length = 983040 := List.length_ofFn

theorem b1CoefficientAt_first (a : Fin 65536) :
    b1CoefficientAt (firstIndex a) = b1FirstWindowCoefficients a.val := by
  simp [b1CoefficientAt, firstIndex, a.isLt]

/-- Outside the first window, B1's table is R0's table. -/
theorem b1CoefficientAt_of_ge (i : Fin 983040) (h : 65536 ≤ i.val) :
    b1CoefficientAt i = coefficientAt i := by
  have h1 : ¬ i.val < 65536 := by omega
  simp only [b1CoefficientAt, coefficientAt, h1, if_false]

theorem b1CoefficientAt_window (w : OddWindow) (a : Fin 32768) :
    b1CoefficientAt (windowIndex w a) = oddWindowCoefficients w a := by
  have hge : 65536 ≤ (windowIndex w a).val := by
    cases w <;> simp only [windowIndex, leftIndex, rightIndex] <;> omega
  rw [b1CoefficientAt_of_ge _ hge]
  exact coefficientAt_window w a

/-- The first-window rows of the B1 table are exactly `b1FirstWindowCoefficients`. -/
theorem b1CoefficientTable_first (i : Fin 65536) :
    b1CoefficientTable[i.val]'(by rw [b1CoefficientTable_length]; omega) =
      b1FirstWindowCoefficients i.val := by
  simp only [b1CoefficientTable, List.getElem_ofFn]
  exact b1CoefficientAt_first i

/-! ## The first window, read from the B1 table -/

theorem b1FirstLookupOps_circuit (Q : Point) (hQ : order • Q = 0) :
    lookupCircuit (readConstant (fun i : Fin 65536 => b1FirstWindowCoefficients i.val) Q)
        firstLookupOps =
      physicalPointLookup (firstWindowTable 0 ((2^(16*15)) • G)) := by
  rw [firstLookupOps, unaryLookupOps_circuit]
  unfold physicalPointLookup directPointLookup tableLookupProgram tableLookup
  apply unaryAction_leaf_congr
  intro l hl q
  obtain ⟨i, hi, he⟩ := tableAddressTree_label _ 0 1 l hl
  have hlt : l < 65536 := by simpa [he] using hi
  rw [pointLeaf_instantiate]
  simp only [Nat.mod_eq_of_lt hlt, b1FirstWindowCoefficients_point _ Q hQ, pointTableMask]

theorem b1FirstLookupProgram_run (start : Nat) (Q : Point) (hQ : order • Q = 0)
    (history : Fin start → Bool) :
    ((firstLookupProgram start).instantiate
      (readConstant (fun i : Fin 65536 => b1FirstWindowCoefficients i.val) Q) history).run =
    (physicalPointLookup (firstWindowTable 0 ((2^(16*15)) • G))).run := by
  rw [firstLookupProgram, castFinish_instantiate, lookupProgram_run, b1FirstLookupOps_circuit Q hQ]

theorem b1FirstLookupProgram_tCount (start : Nat) (Q : Point) (hQ : order • Q = 0)
    (history : Fin start → Bool) :
    ((firstLookupProgram start).instantiate
      (readConstant (fun i : Fin 65536 => b1FirstWindowCoefficients i.val) Q) history).tCount =
      458745 := by
  rw [firstLookupProgram, castFinish_instantiate, lookupProgram_tCount, b1FirstLookupOps_circuit Q hQ]
  exact (physicalPointLookup_resources _).1

/-- B1's first source: the direct load of the Q-free first table. -/
noncomputable def b1FirstSource : AdaptiveCircuit :=
  physicalPointLookup (firstWindowTable 0 ((2^(16*15)) • G))

/-- R0's first-window program, read from the B1 table, loads the Q-free table. -/
theorem b1FirstWindow_run (start : Nat) (Q : Point) (hQ : order • Q = 0)
    (history : Fin start → Bool) :
    ((actualFirstWindow.program start).instantiate (readConstant b1CoefficientAt Q) history).run =
      b1FirstSource.run := by
  simp only [actualFirstWindow, reindexStraight_instantiate,
    readConstant_reindex firstIndex _ _ Q b1CoefficientAt_first]
  exact b1FirstLookupProgram_run start Q hQ history

/-! ## The one-segment addition window -/

theorem b1SharedCoordinateProgram_run (w : OddWindow) (start : Nat) (Q : Point)
    (hQ : order • Q = 0) (history : Fin start → Bool) :
    compiledRun (sharedCoordinateProgram w start) (readConstant b1CoefficientAt Q) history =
      (signedLookupCoordinateProgram (fun l => fieldValue (windowPoint Q w l) .x)
        (fun l => fieldValue (windowPoint Q w l) .y)).run := by
  unfold sharedCoordinateProgram reindexCompiled compiledRun
  rw [reindexStraight_instantiate, readConstant_reindex _ _ _ Q (b1CoefficientAt_window w)]
  exact coordinateProgram_run w start Q hQ history

theorem b1SharedCoordinateProgram_tCount (w : OddWindow) (start : Nat) (Q : Point)
    (hQ : order • Q = 0) (history : Fin start → Bool) :
    compiledTCount (sharedCoordinateProgram w start) (readConstant b1CoefficientAt Q) history =
      (signedLookupCoordinateProgram (fun l => fieldValue (windowPoint Q w l) .x)
        (fun l => fieldValue (windowPoint Q w l) .y)).tCount := by
  unfold sharedCoordinateProgram reindexCompiled compiledTCount
  rw [reindexStraight_instantiate, readConstant_reindex _ _ _ Q (b1CoefficientAt_window w)]
  exact coordinateProgram_tCount w start Q hQ history

attribute [local irreducible] sharedCoordinateProgram

/-- R0's `batchedWindowPrepared` with the core `[sharedCoordinateProgram w]`: no Y-negation
and no correction segment. -/
def b1WindowPrepared (w : OddWindow) (start : Nat) :
    (count : Nat) × Straight 983040 start (start+count) :=
  surroundCompiled (signedAddressCircuit 836 854 pointLookupAddress)
    (signedAddressCircuit 836 854 pointLookupAddress) (sharedCoordinateProgram w start)

noncomputable def b1WindowPreparedSource (Q : Point) (w : OddWindow) : AdaptiveCircuit :=
  (AdaptiveCircuit.unitary (signedAddressCircuit 836 854 pointLookupAddress) .done).seq
    ((signedLookupCoordinateProgram (fun l => fieldValue (windowPoint Q w l) .x)
        (fun l => fieldValue (windowPoint Q w l) .y)).seq
      (AdaptiveCircuit.unitary (signedAddressCircuit 836 854 pointLookupAddress) .done))

theorem b1WindowPrepared_run (w : OddWindow) (start : Nat) (Q : Point) (hQ : order • Q = 0)
    (history : Fin start → Bool) :
    compiledRun (b1WindowPrepared w start) (readConstant b1CoefficientAt Q) history =
      (b1WindowPreparedSource Q w).run :=
  surroundCompiled_run _ _ _ _ _ _ (b1SharedCoordinateProgram_run w start Q hQ history)

/-- The B1 addition window: the address bank is relabeled to 855–870, as in R0. -/
def b1Window (w : OddWindow) : OuterWindow 983040 :=
  closedWindow (relabelStraight (windowAddressPerm 855 (by decide)) (b1WindowPrepared w 0).2)

noncomputable def b1OddSource (Q : Point) (w : OddWindow) : AdaptiveCircuit :=
  (b1WindowPreparedSource Q w).relabel (windowAddressPerm 855 (by decide))

theorem b1Window_run (w : OddWindow) (start : Nat) (Q : Point) (hQ : order • Q = 0)
    (history : Fin start → Bool) :
    (((b1Window w).program start).instantiate (readConstant b1CoefficientAt Q) history).run =
      (b1OddSource Q w).run := by
  simp only [b1Window, b1OddSource, closedWindow_run, relabelStraight_instantiate,
    AdaptiveCircuit.run_relabel]
  exact congrArg (List.map (InstrumentBranch.relabel (windowAddressPerm 855 (by decide))))
    (b1WindowPrepared_run w 0 Q hQ Fin.elim0)

/-- The B1 addition window has the coordinate program's 30,272,702 records. -/
theorem b1Window_count (w : OddWindow) : (b1Window w).count = 30272702 := by
  unfold b1Window closedWindow
  change 0 + (b1WindowPrepared w 0).1 = 30272702
  rw [Nat.zero_add]
  have hp : (b1WindowPrepared w 0).1 = (sharedCoordinateProgram w 0).1 := by
    unfold b1WindowPrepared
    exact surroundCompiled_count _ _ _
  rw [hp, sharedCoordinateProgram_count]

/-! ## The plan, its sources and the entry -/

def b1LeftWindows : List (OuterWindow 983040) :=
  actualFirstWindow :: List.ofFn (fun k : Fin 15 => b1Window (.left ⟨14-k.val, by omega⟩))
def b1RightWindows : List (OuterWindow 983040) :=
  List.ofFn (fun k : Fin 13 => b1Window (.right ⟨12-k.val, by omega⟩))

theorem b1LeftWindows_length : b1LeftWindows.length = 16 := by simp [b1LeftWindows]
theorem b1RightWindows_length : b1RightWindows.length = 13 := by simp [b1RightWindows]

theorem b1LeftWindows_indices : b1LeftWindows = actualFirstWindow :: leftOddIndices.map b1Window := by
  simp only [b1LeftWindows, leftOddIndices, List.map_ofFn, Function.comp_def]
theorem b1RightWindows_indices : b1RightWindows = rightOddIndices.map b1Window := by
  simp only [b1RightWindows, rightOddIndices, List.map_ofFn, Function.comp_def]

/-- R0's plan shape with B1's windows; only `resetWires` is reset (B1-design §1.3). -/
def b1OuterPlan : OuterPlan 983040 :=
  standardOuterPlan ⟨b1LeftWindows.toArray, by simp [b1LeftWindows_length]⟩
    ⟨b1RightWindows.toArray, by simp [b1RightWindows_length]⟩ resetWires

noncomputable def b1LeftSources (Q : Point) : List AdaptiveCircuit :=
  b1FirstSource :: List.ofFn (fun k : Fin 15 => b1OddSource Q (.left ⟨14-k.val, by omega⟩))
noncomputable def b1RightSources (Q : Point) : List AdaptiveCircuit :=
  List.ofFn (fun k : Fin 13 => b1OddSource Q (.right ⟨12-k.val, by omega⟩))
noncomputable def b1RoundSource (Q : Point) : AdaptiveCircuit :=
  sourceOuterRound streamAddress.reverse (b1LeftSources Q) (b1RightSources Q) resetWires

theorem b1LeftSources_indices (Q : Point) :
    b1LeftSources Q = b1FirstSource :: leftOddIndices.map (b1OddSource Q) := by
  simp only [b1LeftSources, leftOddIndices, List.map_ofFn, Function.comp_def]
theorem b1RightSources_indices (Q : Point) :
    b1RightSources Q = rightOddIndices.map (b1OddSource Q) := by
  simp only [b1RightSources, rightOddIndices, List.map_ofFn, Function.comp_def]

private theorem b1_forall₂_ofFn {α β : Type} (R : α → β → Prop) {n : Nat}
    (a : Fin n → α) (b : Fin n → β) (h : ∀ i, R (a i) (b i)) :
    List.Forall₂ R (List.ofFn a) (List.ofFn b) := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [List.ofFn_succ]
    exact List.Forall₂.cons (h 0) (ih _ _ (fun i => h i.succ))

theorem b1LeftSources_run (Q : Point) (hQ : order • Q = 0) :
    List.Forall₂ (fun w c => ∀ start history,
      ((w.program start).instantiate (readConstant b1CoefficientAt Q) history).run = c.run)
      b1LeftWindows (b1LeftSources Q) := by
  apply List.Forall₂.cons
  · exact fun start history => b1FirstWindow_run start Q hQ history
  · apply b1_forall₂_ofFn
    intro k start history
    exact b1Window_run _ start Q hQ history

theorem b1RightSources_run (Q : Point) (hQ : order • Q = 0) :
    List.Forall₂ (fun w c => ∀ start history,
      ((w.program start).instantiate (readConstant b1CoefficientAt Q) history).run = c.run)
      b1RightWindows (b1RightSources Q) := by
  apply b1_forall₂_ofFn
  intro k start history
  exact b1Window_run _ start Q hQ history

attribute [local irreducible] b1LeftWindows b1RightWindows b1LeftSources b1RightSources

theorem b1OuterPlan_round_run (Q : Point) (hQ : order • Q = 0) (start : Nat)
    (history : Fin start → Bool) :
    ((b1OuterPlan.round start).instantiate (readConstant b1CoefficientAt Q) history).run =
      (b1RoundSource Q).run :=
  outerPlan_round_run b1OuterPlan _ _ _ (b1LeftSources_run Q hQ) (b1RightSources_run Q hQ)
    start history

attribute [local irreducible] b1OuterPlan b1RoundSource

theorem b1OuterPlan_repeat_run (Q : Point) (hQ : order • Q = 0) (count start : Nat)
    (history : Fin start → Bool) :
    ((b1OuterPlan.repeat count start).instantiate (readConstant b1CoefficientAt Q) history).run =
      (repeatWindowProgram (b1RoundSource Q) count).run :=
  outerPlan_repeat_run _ _ _ (b1OuterPlan_round_run Q hQ) count start history

/-- The B1 producer with `R` rounds and the public B1 coefficient table. -/
def streamingEntryB1Of (R : Nat) : StraightEntry :=
  fixedTableEntry b1CoefficientAt (b1OuterPlan.repeat R 0)

theorem streamingEntryB1Of_coefficients (R : Nat) :
    (streamingEntryB1Of R).coefficients = b1CoefficientTable := by
  simp only [streamingEntryB1Of, fixedTableEntry, b1CoefficientTable]

theorem streamingEntryB1Of_rows (R : Nat) : (streamingEntryB1Of R).coefficients.length = 983040 :=
  fixedTableEntry_rows _ _

theorem streamingEntryB1Of_instantiate (R : Nat) (Q : Point) :
    (streamingEntryB1Of R).instantiate Q =
      (b1OuterPlan.repeat R 0).instantiate (readConstant b1CoefficientAt Q) Fin.elim0 :=
  fixedTableEntry_instantiate _ _ Q

theorem streamingEntryB1Of_run (R : Nat) (Q : Point) (hQ : order • Q = 0) :
    ((streamingEntryB1Of R).instantiate Q).run = (repeatWindowProgram (b1RoundSource Q) R).run := by
  rw [streamingEntryB1Of_instantiate]
  exact b1OuterPlan_repeat_run Q hQ R 0 Fin.elim0

end ShorECDLP.Paper2607_13816.ChallengeMigration
