import ShorECDLP.Submission.«2607_13816».Challenge.A3FirstWindow
import ShorECDLP.Submission.«2607_13816».Challenge.ResourceCertificate
import ShorECDLP.Submission.«2607_13816».Challenge.WindowBudget
import ShorECDLP.Submission.«2607_13816».Challenge.CertificateAssembly

/-!
# A3.3c: the A3 round program (layout O3)

The round of layout O3 (`research/notes/A3-design.md` §2.5, DECISIONS D-013), in program order:

1. `X 836`.
2. The first block, built by hand: H on the bank 855..870, the mixed signed first window
   `a3FirstWindow` (65,535 records), the 9 left bits (`fourierProgram` on [870, …, 862], prior `[]`),
   then the 7 right bits ([861, …, 855], prior `[]`) behind their offset gates.
3. The left axis: `outerAxis` over the 16 left additions, with the 9 left records as prior.
4. The right axis: `outerAxis` over the 13 right additions, each followed by the offset gates of
   its bank, with the 7 right records as prior.
5. `X 836` and R0's reset list `batchedResetWires`.

The offset φ₂ = (2^12 − 1)/2^216 of the 215-bit right axis is realized by literal phase gates on the
bank (A3-design §3.3): on the wire measured i-th on the axis, `P .inverse (i+2)`, and `P .forward (i−10)`
when i ≥ 11. These are 419 gates. A window followed by its offset gates is `offsetWindow`; it has the
window's records, so R0's `outerAxis` lemmas apply to the right axis unchanged.

Delivered: the round `a3Round`, the one-round entry `a3Entry`, the decoder layout `a3Layout`
(⟨265, 203⟩, one trial), and every field of the protected `Certificate` except `success`:
- T ≤ 14,907,409,653 for every constant read (`a3Round_tCount_le`), so for every public key;
- records = 891,340,982 (`a3Stride_eq`, `a3Entry_measurements`);
- gate slots, qubits ≤ 3,932 through the support `completeBatchedSupport`, well-formedness, the table
  and candidate budgets.

`a3Entry_certificate_of_success` assembles the certificate from a success bound; that bound is A3.3d–A3.3e.
The 29 addition windows get read-independent T, slots, support and well-formedness here for any rows
(`rowWindow_*`), which covers left 15 (`Challenge/A3RowWindow.lean`).
-/

namespace ShorECDLP.Paper2607_13816.ChallengeMigration
open ShorECDLP Quantum ShorECDLP.Challenge ShorECDLP.Secp256k1

/- The window programs are large; unfolding them during unification exhausts the recursion depth
(BRIEF §10, `notes/A3.3b.md` §4). -/
attribute [local irreducible] a3FirstLookupProgram coordinateProgram yNegateProgram
  signedLookupCoordinateProgram batchedEndpointProgram

/-! ## Row windows at any rows: read-independent T, slots, support, well-formedness -/

section RowWindow

private theorem a3_old_in_complete : batchedResetWires ⊆ completeBatchedSupport :=
  List.subset_cons_of_subset 837 (List.Subset.refl _)

/-- Source circuits for the four segments of a row window under any constant read. -/
noncomputable def rowWindowSources (ρ : Fin 32768 → Fin 983040) (read : ConstantBit 983040 → Bool) :
    List AdaptiveCircuit :=
  [signedLookupCoordinateProgram (fun l => fieldValue (windowPoint 0 (.left 0) l) .x)
      (fun l => fieldValue (windowPoint 0 (.left 0) l) .y),
   windowYNegate,
   (batchSource read (rowBatchRows ρ) 1024 batchWindowTree 836 pointLookupPath batchSchedule).relabel
     batchPlacement,
   windowYNegate]

theorem rowWindowSources_tCount (ρ : Fin 32768 → Fin 983040) (read : ConstantBit 983040 → Bool) :
    (sequenceCircuit (rowWindowSources ρ read)).tCount = 514030776 := by
  unfold rowWindowSources
  rw [sequenceCircuit_four_tCount, (coordinate_numeric_counts _ _).1, windowYNegate_numeric_counts.1,
    AdaptiveCircuit.relabel_tCount, batchSource_tCount _ _ _ _ _ _ batchWindowTree_layout, batchSchedule_cost]
  have hn := tableAddressTree_nodes pointLookupAddress 0 1
  change batchWindowTree.internalNodes + 1 = 32768 at hn
  omega

theorem rowWindowCore_tCount_uniform (ρ : Fin 32768 → Fin 983040) (start : Nat)
    (read : ConstantBit 983040 → Bool) (history : Fin start → Bool) :
    compiledTCount (rowWindowCore ρ start) read history = (sequenceCircuit (rowWindowSources ρ read)).tCount := by
  apply sequenceProgram_tCount
  refine List.Forall₂.cons ?_ (List.Forall₂.cons ?_ (List.Forall₂.cons ?_ (List.Forall₂.cons ?_ .nil)))
  · intro cursor hist
    simp only [reindexCompiled, compiledTCount, reindexStraight_instantiate]
    exact coordinateProgram_tCount_uniform cursor _ hist
  · intro cursor hist
    simp only [reindexCompiled, compiledTCount, reindexStraight_instantiate]
    unfold windowYNegate
    exact yNegateProgram_tCount cursor _ hist
  · intro cursor hist
    simp only [relabelCompiled, compiledTCount, relabelStraight_instantiate, AdaptiveCircuit.relabel_tCount,
      batchedEndpointProgram, lookupProgram_tCount, batchOps_source]
  · intro cursor hist
    simp only [reindexCompiled, compiledTCount, reindexStraight_instantiate]
    unfold windowYNegate
    exact yNegateProgram_tCount cursor _ hist

/-- A row window has R0's T-count 514,030,776 under every constant read. -/
theorem rowWindow_tCount_uniform (ρ : Fin 32768 → Fin 983040) (start : Nat)
    (read : ConstantBit 983040 → Bool) (history : Fin start → Bool) :
    (((rowWindow ρ).program start).instantiate read history).tCount = 514030776 := by
  have hc := surroundCompiled_tCount (signedAddressCircuit 836 854 pointLookupAddress)
    (signedAddressCircuit 836 854 pointLookupAddress) (rowWindowCore ρ 0)
    (sequenceCircuit (rowWindowSources ρ read)) read Fin.elim0
    (rowWindowCore_tCount_uniform ρ 0 read Fin.elim0)
  simp only [AdaptiveCircuit.tCount, adaptive_tCount_seq, signedAddressCircuit_tCount,
    Nat.zero_add, Nat.add_zero, rowWindowSources_tCount] at hc
  simp only [rowWindow, closedWindow_run, relabelStraight_instantiate, AdaptiveCircuit.relabel_tCount]
  change compiledTCount (rowWindowPrepared ρ 0) read Fin.elim0 = _
  unfold rowWindowPrepared
  exact hc

theorem rowPlacedBatch_slots (ρ : Fin 32768 → Fin 983040) (start : Nat) :
    (relabelCompiled batchPlacement (batchedEndpointProgram (rowBatchRows ρ) 1024 batchWindowTree 836
      pointLookupPath start)).2.gateSlots ≤ 1183793236 := by
  simp only [relabelCompiled, relabelStraight_slots, batchedEndpointProgram, lookupProgram_slots]
  have h := batchOps_slots_le (rowBatchRows ρ) 1024 batchWindowTree 836 pointLookupPath batchSchedule
  rw [batchSlotBound_schedule] at h
  have hn := tableAddressTree_nodes pointLookupAddress 0 1
  change batchWindowTree.internalNodes + 1 = 32768 at hn
  omega

theorem rowWindowCore_slots (ρ : Fin 32768 → Fin 983040) (start : Nat) :
    (rowWindowCore ρ start).2.gateSlots ≤ 2683845980 := by
  have h := sequenceProgram_slots_le 983040 (rowWindowSegments ρ)
    ([1500000000, 26372, 1183793236, 26372] : List Nat) (by
      refine List.Forall₂.cons ?_ (List.Forall₂.cons ?_ (List.Forall₂.cons ?_ (List.Forall₂.cons ?_ .nil)))
      · intro s
        simp only [reindexCompiled_slots]
        exact coordinateProgram_slots s
      · intro s
        simp only [reindexCompiled_slots]
        exact yNegateProgram_slots_le s
      · intro s
        exact rowPlacedBatch_slots ρ s
      · intro s
        simp only [reindexCompiled_slots]
        exact yNegateProgram_slots_le s) start
  simpa only [rowWindowCore, List.sum_cons, List.sum_nil] using h

theorem rowWindowPrepared_slots (ρ : Fin 32768 → Fin 983040) (start : Nat) :
    (rowWindowPrepared ρ start).2.gateSlots ≤ 3000000000 := by
  have h := rowWindowCore_slots ρ start
  simp only [rowWindowPrepared, surroundCompiled_slots, signedAddressCircuit_length, pointLookupAddress,
    List.length_range']
  omega

/-- A row window has R0's slot bound. -/
theorem rowWindow_slots (ρ : Fin 32768 → Fin 983040) (start : Nat) :
    ((rowWindow ρ).program start).gateSlots ≤ 3000000000 := by
  simp only [rowWindow, closedWindow, shiftStraight_gateSlots, relabelStraight_slots]
  exact rowWindowPrepared_slots ρ 0

theorem rowBatch_support_raw (ρ : Fin 32768 → Fin 983040) (start : Nat) :
    straightWires (batchedEndpointProgram (rowBatchRows ρ) 1024 batchWindowTree 836 pointLookupPath
      start).2 ⊆ batchRawSupport := by
  apply batchedEndpointProgram_support
  · simp [batchRawSupport]
  · intro z hz; simp [batchRawSupport, hz]
  · intro z hz
    have h := (tableAddressTree_mem_index pointLookupAddress 0 1 z).mp hz
    simp [batchRawSupport, h]
  · intro z hz; simp [batchRawSupport, hz]

/-- A row window uses only labels of R0's complete allocation. -/
theorem rowWindow_support_static (ρ : Fin 32768 → Fin 983040) (start : Nat) :
    straightWires ((rowWindow ρ).program start) ⊆ completeBatchedSupport := by
  have hcoord cursor : (straightWires (reindexCompiled ρ (coordinateProgram cursor)).2).map
      (windowAddressPerm 855 (by decide)) ⊆ completeBatchedSupport := by
    simp only [reindexCompiled_support]
    intro z hz
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hz
    have h := coordinateProgram_support_static cursor hv
    rcases List.mem_cons.mp h with rfl | h
    · have he : windowAddressPerm 855 (by decide) 837 = 837 := by decide +kernel
      rw [he]
      exact List.mem_cons_self
    · exact a3_old_in_complete (List.mem_append_left _ (List.mem_append_left _ (windowBaseSupport_relocated v h)))
  have hneg cursor : (straightWires (reindexCompiled ρ (yNegateProgram cursor)).2).map
      (windowAddressPerm 855 (by decide)) ⊆ completeBatchedSupport := by
    simp only [reindexCompiled_support]
    intro z hz
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hz
    exact a3_old_in_complete (List.mem_append_left _ (List.mem_append_left _
      (windowBaseSupport_relocated v (yNegateProgram_support_static cursor hv))))
  have hbatch cursor : (straightWires (relabelCompiled batchPlacement (batchedEndpointProgram (rowBatchRows ρ)
      1024 batchWindowTree 836 pointLookupPath cursor)).2).map (windowAddressPerm 855 (by decide)) ⊆
      completeBatchedSupport := by
    simp only [relabelCompiled_support, List.map_map]
    intro z hz
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hz
    exact a3_old_in_complete (batchRawSupport_placed v (rowBatch_support_raw ρ cursor hv))
  have hcore cursor : (straightWires (rowWindowCore ρ cursor).2).map
      (windowAddressPerm 855 (by decide)) ⊆ completeBatchedSupport := by
    apply sequenceProgram_mapped_support
    simp only [rowWindowSegments, List.forall_mem_cons, List.mem_nil_iff, false_implies, implies_true, and_true]
    exact ⟨hcoord, hneg, hbatch, hneg⟩
  simp only [rowWindow, closedWindow, straightWires_shift, straightWires_relabel, rowWindowPrepared,
    surroundCompiled_support, List.map_append, List.append_subset]
  exact ⟨⟨signedAddressCircuit_support_static.trans a3_old_in_complete, hcore 0⟩,
    signedAddressCircuit_support_static.trans a3_old_in_complete⟩

theorem rowPlacedBatch_wellFormed (ρ : Fin 32768 → Fin 983040) (start : Nat) :
    (relabelCompiled batchPlacement (batchedEndpointProgram (rowBatchRows ρ) 1024 batchWindowTree 836
      pointLookupPath start)).2.WellFormed := by
  have hd : ∀ z ∈ 836::pointLookupPath, z < 1024 := by decide
  exact (relabelCompiled_wellFormed batchPlacement
    (batchedEndpointProgram (rowBatchRows ρ) 1024 batchWindowTree 836 pointLookupPath start)).mpr
    (batchedEndpointProgram_wellFormed _ _ _ _ _ batchWindowTree_layout hd start)

theorem rowWindowCore_wellFormed (ρ : Fin 32768 → Fin 983040) (start : Nat) :
    (rowWindowCore ρ start).2.WellFormed :=
  sequenceProgram_wellFormed 983040 (rowWindowSegments ρ) (fun p hp cursor => by
    simp only [rowWindowSegments, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact (reindexCompiled_wellFormed ρ (coordinateProgram cursor)).mpr (coordinateProgram_wellFormed cursor)
    · exact (reindexCompiled_wellFormed ρ (yNegateProgram cursor)).mpr (yNegateProgram_wellFormed cursor)
    · exact rowPlacedBatch_wellFormed ρ cursor
    · exact (reindexCompiled_wellFormed ρ (yNegateProgram cursor)).mpr (yNegateProgram_wellFormed cursor)) start

theorem rowWindowPrepared_wellFormed (ρ : Fin 32768 → Fin 983040) (start : Nat) :
    (rowWindowPrepared ρ start).2.WellFormed :=
  surroundCompiled_wellFormed _ _ _
    (signedAddressCircuit_wellFormed _ _ _ (by decide) (by decide))
    (signedAddressCircuit_wellFormed _ _ _ (by decide) (by decide))
    (rowWindowCore_wellFormed ρ start)

theorem rowWindow_wellFormed (ρ : Fin 32768 → Fin 983040) (start : Nat) :
    ((rowWindow ρ).program start).WellFormed :=
  shiftStraight_wellFormed _ _ ((relabelStraight_wellFormed _ _).mpr (rowWindowPrepared_wellFormed ρ 0))

end RowWindow

/-! ## The 29 addition windows, for every constant read -/

theorem a3AdditionWindow_tCount_uniform (W : A3AddWindow) (start : Nat) (read : ConstantBit 983040 → Bool)
    (history : Fin start → Bool) :
    (((a3AdditionWindow W).program start).instantiate read history).tCount = 514030776 :=
  rowWindow_tCount_uniform W.rows start read history

theorem a3AdditionWindow_slots (W : A3AddWindow) (start : Nat) :
    ((a3AdditionWindow W).program start).gateSlots ≤ 3000000000 :=
  rowWindow_slots W.rows start

theorem a3AdditionWindow_support_static (W : A3AddWindow) (start : Nat) :
    straightWires ((a3AdditionWindow W).program start) ⊆ completeBatchedSupport :=
  rowWindow_support_static W.rows start

theorem a3AdditionWindow_wellFormed (W : A3AddWindow) (start : Nat) :
    ((a3AdditionWindow W).program start).WellFormed :=
  rowWindow_wellFormed W.rows start

/-! ## Offset gates -/

/-- Literal gates in front of a straight-line continuation. -/
def literalGates {n s e : Nat} : List Gate → Straight n s e → Straight n s e
  | [], next => next
  | g :: gs, next => .gate (.literal g) (literalGates gs next)

/-- The offset gates on the wire measured `i`-th on an axis, for the offset φ = (2^t − 1)/2^(m+1)
(A3-design §3.3): `P .inverse (i+2)`, half a fine bin down, and, when `t ≤ i + 1`,
`P .forward (i+2−t)`, half a coarse bin up. -/
def offsetGates (t i : Nat) (w : Wire) : List Gate :=
  .P .inverse (i+2) w :: if t ≤ i+1 then [.P .forward (i+2-t) w] else []

/-- The offset gates of consecutive wires `ws`, the first at axis index `i`. -/
def offsetPhases {n s e : Nat} (t : Nat) : List Wire → Nat → Straight n s e → Straight n s e
  | [], _, next => next
  | w :: ws, i, next => literalGates (offsetGates t i w) (offsetPhases t ws (i+1) next)

/-- The number of offset gates on `k` consecutive wires from axis index `i`. -/
def offsetGateCount (t : Nat) : Nat → Nat → Nat
  | _, 0 => 0
  | i, k+1 => (if t ≤ i+1 then 2 else 1) + offsetGateCount t (i+1) k

theorem offsetGates_length (t i : Nat) (w : Wire) :
    (offsetGates t i w).length = if t ≤ i+1 then 2 else 1 := by
  unfold offsetGates
  by_cases h : t ≤ i + 1 <;> simp [h]

theorem offsetGates_tCount (t i : Nat) (w : Wire) :
    ShorECDLP.tCount (offsetGates t i w) = if t ≤ i+1 then 2 else 1 := by
  unfold offsetGates
  by_cases h : t ≤ i + 1 <;> simp [h, ShorECDLP.tCount, tCost]

theorem offsetGates_wellFormed (t i : Nat) (w : Wire) : ∀ g ∈ offsetGates t i w, g.WellFormed := by
  unfold offsetGates
  by_cases h : t ≤ i + 1 <;> simp [h, Gate.WellFormed]

theorem literalGates_tCount {n s e : Nat} (gs : List Gate) (next : Straight n s e)
    (read : ConstantBit n → Bool) (history : Fin s → Bool) :
    ((literalGates gs next).instantiate read history).tCount =
      ShorECDLP.tCount gs + (next.instantiate read history).tCount := by
  induction gs with
  | nil => simp [literalGates, ShorECDLP.tCount]
  | cons g gs ih =>
    have h : ((literalGates (g :: gs) next).instantiate read history).tCount =
        ShorECDLP.tCount [g] + ((literalGates gs next).instantiate read history).tCount := rfl
    rw [h, ih]
    simp only [ShorECDLP.tCount, List.map_cons, List.sum_cons, List.map_nil, List.sum_nil]
    omega

theorem offsetPhases_tCount {n s e : Nat} (t : Nat) (ws : List Wire) (i : Nat) (next : Straight n s e)
    (read : ConstantBit n → Bool) (history : Fin s → Bool) :
    ((offsetPhases t ws i next).instantiate read history).tCount =
      offsetGateCount t i ws.length + (next.instantiate read history).tCount := by
  induction ws generalizing i with
  | nil => simp [offsetPhases, offsetGateCount]
  | cons w ws ih =>
    simp only [offsetPhases]
    rw [literalGates_tCount, ih, offsetGates_tCount]
    simp only [List.length_cons, offsetGateCount]
    omega

theorem literalGates_slots {n s e : Nat} (gs : List Gate) (next : Straight n s e) :
    (literalGates gs next).gateSlots = gs.length + next.gateSlots := by
  induction gs with
  | nil => simp [literalGates]
  | cons g gs ih => simp only [literalGates, Straight.gateSlots, ih, List.length_cons]; omega

theorem offsetPhases_slots {n s e : Nat} (t : Nat) (ws : List Wire) (i : Nat) (next : Straight n s e) :
    (offsetPhases t ws i next).gateSlots = offsetGateCount t i ws.length + next.gateSlots := by
  induction ws generalizing i with
  | nil => simp [offsetPhases, offsetGateCount]
  | cons w ws ih =>
    simp only [offsetPhases]
    rw [literalGates_slots, ih, offsetGates_length]
    simp only [List.length_cons, offsetGateCount]
    omega

theorem literalGates_support {n s e : Nat} (gs : List Gate) (next : Straight n s e)
    (read : ConstantBit n → Bool) (history : Fin s → Bool) (support : List Wire)
    (hg : circuitWires gs ⊆ support) (hn : (next.instantiate read history).wires ⊆ support) :
    ((literalGates gs next).instantiate read history).wires ⊆ support := by
  induction gs with
  | nil => exact hn
  | cons g gs ih =>
    intro v hv
    change v ∈ circuitWires [g] ++ ((literalGates gs next).instantiate read history).wires at hv
    rcases List.mem_append.mp hv with hv | hv
    · apply hg
      simp only [circuitWires, List.flatMap_cons, List.flatMap_nil, List.append_nil] at hv ⊢
      exact List.mem_append_left _ hv
    · refine ih (fun z hz => hg ?_) hv
      simp only [circuitWires, List.flatMap_cons] at hz ⊢
      exact List.mem_append_right _ hz

theorem offsetGates_wires (t i : Nat) (w : Wire) : circuitWires (offsetGates t i w) ⊆ [w] := by
  unfold offsetGates
  split <;> simp [circuitWires, gateWires]

theorem offsetPhases_support {n s e : Nat} (t : Nat) (ws : List Wire) (i : Nat) (next : Straight n s e)
    (read : ConstantBit n → Bool) (history : Fin s → Bool) (support : List Wire)
    (hw : ws ⊆ support) (hn : (next.instantiate read history).wires ⊆ support) :
    ((offsetPhases t ws i next).instantiate read history).wires ⊆ support := by
  induction ws generalizing i with
  | nil => exact hn
  | cons w ws ih =>
    show ((literalGates (offsetGates t i w) (offsetPhases t ws (i+1) next)).instantiate read history).wires ⊆
      support
    apply literalGates_support _ _ read history support
    · intro z hz
      have h := offsetGates_wires t i w hz
      rw [List.mem_singleton] at h
      exact h ▸ hw List.mem_cons_self
    · exact ih (i+1) (fun z hz => hw (List.mem_cons_of_mem w hz))

theorem literalGates_wellFormed {n s e : Nat} (gs : List Gate) (next : Straight n s e)
    (hg : ∀ g ∈ gs, g.WellFormed) (hn : next.WellFormed) : (literalGates gs next).WellFormed := by
  induction gs with
  | nil => exact hn
  | cons g gs ih =>
    exact ⟨hg g List.mem_cons_self, ih (fun z hz => hg z (List.mem_cons_of_mem g hz))⟩

theorem offsetPhases_wellFormed {n s e : Nat} (t : Nat) (ws : List Wire) (i : Nat) (next : Straight n s e)
    (hn : next.WellFormed) : (offsetPhases t ws i next).WellFormed := by
  induction ws generalizing i with
  | nil => exact hn
  | cons w ws ih =>
    exact literalGates_wellFormed _ _ (offsetGates_wellFormed t i w) (ih (i+1))

/-! ## A window followed by the offset gates of its bank -/

/-- A window followed by the offset gates of its bank `wires`, the first wire at axis index `i`.
It writes the window's records, so `outerAxis` treats it as a window. -/
def offsetWindow {n : Nat} (t i : Nat) (wires : List Wire) (W : OuterWindow n) : OuterWindow n :=
  ⟨W.count, fun start => (W.program start).append (offsetPhases t wires i .done)⟩

theorem offsetWindow_count {n : Nat} (t i : Nat) (wires : List Wire) (W : OuterWindow n) :
    (offsetWindow t i wires W).count = W.count := rfl

theorem offsetWindow_tCount_le {n : Nat} (t i : Nat) (wires : List Wire) (W : OuterWindow n)
    (read : ConstantBit n → Bool) (cost : Nat)
    (hW : ∀ s h, ((W.program s).instantiate read h).tCount ≤ cost) (start : Nat) (history : Fin start → Bool) :
    (((offsetWindow t i wires W).program start).instantiate read history).tCount ≤
      cost + offsetGateCount t i wires.length := by
  show (((W.program start).append (offsetPhases t wires i .done)).instantiate read history).tCount ≤ _
  apply (outer_append_t_le _ _ read history (offsetGateCount t i wires.length) ?_).trans
  · have h := hW start history
    omega
  · intro h
    rw [offsetPhases_tCount]
    simp [Straight.instantiate, AdaptiveCircuit.tCount]

theorem offsetWindow_slots {n : Nat} (t i : Nat) (wires : List Wire) (W : OuterWindow n) (start : Nat) :
    ((offsetWindow t i wires W).program start).gateSlots =
      (W.program start).gateSlots + offsetGateCount t i wires.length := by
  change ((W.program start).append (offsetPhases t wires i .done)).gateSlots = _
  rw [Straight.gateSlots_append, offsetPhases_slots]
  simp [Straight.gateSlots]

theorem offsetWindow_support {n : Nat} (t i : Nat) (wires : List Wire) (W : OuterWindow n)
    (read : ConstantBit n → Bool) (support : List Wire) (hw : wires ⊆ support)
    (start : Nat) (history : Fin start → Bool)
    (hW : ∀ h, ((W.program start).instantiate read h).wires ⊆ support) :
    (((offsetWindow t i wires W).program start).instantiate read history).wires ⊆ support := by
  show (((W.program start).append (offsetPhases t wires i .done)).instantiate read history).wires ⊆ _
  apply outer_append_support _ _ read history support (hW history)
  intro h
  exact offsetPhases_support t wires i .done read h support hw (List.nil_subset _)

theorem offsetWindow_wellFormed {n : Nat} (t i : Nat) (wires : List Wire) (W : OuterWindow n) (start : Nat)
    (hW : (W.program start).WellFormed) : ((offsetWindow t i wires W).program start).WellFormed :=
  straight_append_wellFormed _ _ hW (offsetPhases_wellFormed t wires i .done trivial)

/-! ## The axes and the round -/

/-- R0's reused bank, most significant first: [870, …, 855]. -/
def a3BankWires : Vector Wire 16 := ⟨(List.range' 855 16).reverse.toArray, by simp⟩

theorem a3BankWires_toList : a3BankWires.toList = (List.range' 855 16).reverse := rfl

/-- The first window's left half, most significant first: [870, …, 862] (left multipliers 2^264..2^256). -/
def a3FirstLeftWires : List Wire := (List.range' 862 9).reverse

/-- The first window's right half, most significant first: [861, …, 855] (right multipliers 2^214..2^208). -/
def a3FirstRightWires : List Wire := (List.range' 855 7).reverse

@[simp] theorem a3FirstLeftWires_length : a3FirstLeftWires.length = 9 := by simp [a3FirstLeftWires]
@[simp] theorem a3FirstRightWires_length : a3FirstRightWires.length = 7 := by simp [a3FirstRightWires]

/-- The 13 right additions in program order (R0's right 12, …, 0), the `k`-th followed by the offset
gates of its bank at axis indices 7 + 16k, …, 22 + 16k. -/
def a3RightAxisWindows : List (OuterWindow 983040) :=
  List.ofFn (fun k : Fin 13 => offsetWindow 12 (7 + 16 * k.val) a3BankWires.toList
    (a3AdditionWindow (.reused (.right ⟨12 - k.val, by omega⟩))))

theorem a3RightAxisWindows_length : a3RightAxisWindows.length = 13 := by
  simp [a3RightAxisWindows]

theorem a3RightAxisWindows_mem (win : OuterWindow 983040) (h : win ∈ a3RightAxisWindows) :
    ∃ (k : Nat) (W : A3AddWindow), win = offsetWindow 12 (7 + 16 * k) a3BankWires.toList (a3AdditionWindow W) := by
  simp only [a3RightAxisWindows, List.mem_ofFn] at h
  obtain ⟨k, rfl⟩ := h
  exact ⟨k.val, _, rfl⟩

theorem a3RightAxisWindows_count (win : OuterWindow 983040) (h : win ∈ a3RightAxisWindows) :
    win.count = 30733484 := by
  obtain ⟨k, W, rfl⟩ := a3RightAxisWindows_mem win h
  rw [offsetWindow_count]
  exact a3AdditionWindow_count W

theorem a3RightAxisWindows_axisCount : axisCount a3RightAxisWindows = 399535500 := by
  rw [axisCount_constant _ 30733484, a3RightAxisWindows_length]
  exact a3RightAxisWindows_count

/-- The 9 left records of the first block, newest first. -/
def a3LeftPrior (start : Nat) : List (Fin (start + 65551)) :=
  (List.ofFn (fun i : Fin 9 => (⟨start + 65535 + i.val, by omega⟩ : Fin (start + 65551)))).reverse

/-- The 7 right records of the first block, newest first, seen from a later cursor. -/
def a3RightPrior (start shift : Nat) : List (Fin (start + 65551 + shift)) :=
  (List.ofFn (fun i : Fin 7 => (⟨start + 65544 + i.val, by omega⟩ : Fin (start + 65551 + shift)))).reverse

@[simp] theorem a3LeftPrior_length (start : Nat) : (a3LeftPrior start).length = 9 := by simp [a3LeftPrior]
@[simp] theorem a3RightPrior_length (start shift : Nat) : (a3RightPrior start shift).length = 7 := by
  simp [a3RightPrior]

/-- The first block (A3-design §2.5): H on the bank, the mixed first window, the 9 left bits, then the
7 right bits behind their offset gates (axis indices 0..6). Both halves start with prior `[]`. -/
def a3FirstBlock (start : Nat) : Straight 983040 start (start + 65551) :=
  castFinish (by have h := a3FirstWindow_count; omega)
    ((prepareOuterBank a3BankWires.toList.reverse (a3FirstWindow.program start)).append
      ((castFinish (by simp) (fourierProgram 983040 .inverse a3FirstLeftWires (start + a3FirstWindow.count)
          List.nil) :
          Straight 983040 (start + a3FirstWindow.count) (start + a3FirstWindow.count + 9)).append
        (castFinish (by simp) (offsetPhases 12 a3FirstRightWires 0
            (fourierProgram 983040 .inverse a3FirstRightWires (start + a3FirstWindow.count + 9) List.nil)) :
          Straight 983040 (start + a3FirstWindow.count + 9) (start + a3FirstWindow.count + 9 + 7))))

/-- The records of one round, as a literal: 65,551 + 491,736,000 + 399,535,500 + 3,931 (`a3Stride_split`).
A literal keeps the kernel from evaluating window counts. -/
def a3Stride : Nat := 891340982

theorem a3Stride_split :
    65551 + axisCount a3LeftAdditions + axisCount a3RightAxisWindows + batchedResetWires.length = a3Stride := by
  rw [a3LeftAdditions_axisCount, a3RightAxisWindows_axisCount, batchedResetWires_length]
  rfl

/-- One round of layout O3. -/
def a3Round (start : Nat) : Straight 983040 start (start + a3Stride) :=
  castFinish (by rw [← a3Stride_split]; simp only [Nat.add_assoc])
    (.gate (.literal (.X 836)) ((a3FirstBlock start).append
      ((outerAxis a3BankWires a3LeftAdditions (start + 65551) (a3LeftPrior start)).append
        ((outerAxis a3BankWires a3RightAxisWindows (start + 65551 + axisCount a3LeftAdditions)
            (a3RightPrior start (axisCount a3LeftAdditions))).append
          (.gate (.literal (.X 836)) (resetProgram 983040
            (start + 65551 + axisCount a3LeftAdditions + axisCount a3RightAxisWindows) batchedResetWires))))))

theorem a3Stride_eq : a3Stride = 891340982 := rfl

/-! ## T-count of the round, for every constant read -/

theorem outerAxis_listed_t_le {n : Nat} (wires : Vector Wire 16) (ws : List (OuterWindow n))
    (costs : List Nat) (read : ConstantBit n → Bool)
    (hw : List.Forall₂ (fun w c => ∀ s h, ((w.program s).instantiate read h).tCount ≤ c) ws costs)
    (start : Nat) (prior : List (Fin start)) (history : Fin start → Bool) :
    ((outerAxis wires ws start prior).instantiate read history).tCount ≤
      costs.sum + axisFeedback ws.length prior.length := by
  induction hw generalizing start with
  | nil => simp [outerAxis, axisFeedback, Straight.instantiate, AdaptiveCircuit.tCount]
  | @cons w c ws cs hwc hrest ih =>
    simp only [outerAxis, castFinish_instantiate]
    apply (outer_append_t_le _ _ read history
      (fourierSlots 16 prior.length + (cs.sum + axisFeedback ws.length (prior.length+16))) ?_).trans
    · simp only [prepareOuterBank_t, List.length_cons, List.sum_cons, axisFeedback]
      have h := hwc start history
      omega
    · intro h
      apply (outer_append_t_le _ _ read h (cs.sum + axisFeedback ws.length (prior.length+16)) ?_).trans
      · have hf := fourierProgram_t_le n .inverse wires.toList (start+w.count) (bankPrior w.count prior) read h
        simp only [Vector.length_toList, bankPrior_length] at hf
        simp only [castFinish_instantiate]
        omega
      · intro h₂
        simpa only [nextBankPrior_length] using ih _ (nextBankPrior w.count prior) h₂

theorem a3FirstBlock_tCount_le (read : ConstantBit 983040 → Bool) (start : Nat) (history : Fin start → Bool) :
    ((a3FirstBlock start).instantiate read history).tCount ≤ 458809 := by
  simp only [a3FirstBlock, castFinish_instantiate]
  apply (outer_append_t_le _ _ read history 64 ?_).trans
  · have hw := a3FirstWindow_tCount_uniform start read history
    rw [prepareOuterBank_t]
    omega
  · intro h
    apply (outer_append_t_le _ _ read h 28 ?_).trans
    · have hf := fourierProgram_t_le 983040 .inverse a3FirstLeftWires (start + a3FirstWindow.count) List.nil
        read h
      simp only [a3FirstLeftWires_length, List.length_nil] at hf
      have h36 : fourierSlots 9 0 = 36 := by decide
      rw [castFinish_instantiate]
      omega
    · intro h₂
      have hf := fourierProgram_t_le 983040 .inverse a3FirstRightWires (start + a3FirstWindow.count + 9)
        List.nil read h₂
      simp only [a3FirstRightWires_length, List.length_nil] at hf
      have h21 : fourierSlots 7 0 = 21 := by decide
      have h7 : offsetGateCount 12 0 a3FirstRightWires.length = 7 := by
        simp only [a3FirstRightWires_length]; decide
      rw [castFinish_instantiate, offsetPhases_tCount]
      omega

/-- Each left addition costs 514,030,776 T under every read. -/
theorem a3LeftAdditions_tCount (read : ConstantBit 983040 → Bool) :
    ∀ w ∈ a3LeftAdditions, ∀ s h, ((w.program s).instantiate read h).tCount ≤ 514030776 := by
  intro w hw s h
  obtain ⟨W, rfl⟩ := a3Additions_mem w (List.mem_append_left _ hw)
  exact (a3AdditionWindow_tCount_uniform W s read h).le

/-- Per-window costs of the right axis: the window and the offset gates of its bank. -/
def a3RightCosts : List Nat :=
  List.ofFn (fun k : Fin 13 => 514030776 + offsetGateCount 12 (7 + 16 * k.val) 16)

theorem a3RightCosts_sum : a3RightCosts.sum = 6682400500 := by
  decide

theorem forall₂_ofFn {α β : Type} {R : α → β → Prop} {n : Nat} (f : Fin n → α) (g : Fin n → β)
    (h : ∀ i, R (f i) (g i)) : List.Forall₂ R (List.ofFn f) (List.ofFn g) := by
  rw [List.forall₂_iff_get]
  refine ⟨by simp, fun i h₁ h₂ => ?_⟩
  simp only [List.get_eq_getElem, List.getElem_ofFn]
  exact h _

/-- A right addition with the offset gates of its bank, at axis indices 7 + 16k, …, 22 + 16k. -/
theorem a3RightAxisWindow_tCount_le (read : ConstantBit 983040 → Bool) (k : Nat) (W : A3AddWindow)
    (s : Nat) (h : Fin s → Bool) :
    (((offsetWindow 12 (7 + 16 * k) a3BankWires.toList (a3AdditionWindow W)).program s).instantiate
      read h).tCount ≤ 514030776 + offsetGateCount 12 (7 + 16 * k) 16 := by
  have ht := offsetWindow_tCount_le 12 (7 + 16 * k) a3BankWires.toList (a3AdditionWindow W) read 514030776
    (fun s h => (a3AdditionWindow_tCount_uniform W s read h).le) s h
  have hl : a3BankWires.toList.length = 16 := by simp
  rw [hl] at ht
  exact ht

theorem a3RightAxisWindows_costs (read : ConstantBit 983040 → Bool) :
    List.Forall₂ (fun w c => ∀ s h, ((w.program s).instantiate read h).tCount ≤ c)
      a3RightAxisWindows a3RightCosts :=
  forall₂_ofFn _ _ (fun k s h => a3RightAxisWindow_tCount_le read k.val
    (.reused (.right ⟨12 - k.val, by omega⟩)) s h)

/-- The round has at most 14,907,409,653 T under every constant read:
29 × 514,030,776 + 458,745 (first window) + 57,985 (feed-forward) + 419 (offset gates). -/
theorem a3Round_tCount_le (read : ConstantBit 983040 → Bool) (start : Nat) (history : Fin start → Bool) :
    ((a3Round start).instantiate read history).tCount ≤ 14907409653 := by
  simp only [a3Round, castFinish_instantiate, Straight.instantiate, TemplateGate.instantiate,
    AdaptiveCircuit.tCount, ShorECDLP.tCount, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    tCost, Nat.zero_add]
  have hfl : axisFeedback 16 9 = 34944 := by decide
  have hfr : axisFeedback 13 7 = 22984 := by decide
  apply (outer_append_t_le _ _ read history (8224492416 + 34944 + (6682400500 + 22984)) ?_).trans
  · have h := a3FirstBlock_tCount_le read start history
    omega
  · intro h
    apply (outer_append_t_le _ _ read h (6682400500 + 22984) ?_).trans
    · have hl := outerAxis_t_le a3BankWires a3LeftAdditions 514030776 read (a3LeftAdditions_tCount read)
        (start + 65551) (a3LeftPrior start) h
      rw [a3LeftAdditions_length, a3LeftPrior_length, hfl] at hl
      omega
    · intro h₂
      apply (outer_append_t_le _ _ read h₂ 0 ?_).trans
      · have hr := outerAxis_listed_t_le a3BankWires a3RightAxisWindows a3RightCosts read
          (a3RightAxisWindows_costs read) _ (a3RightPrior start (axisCount a3LeftAdditions)) h₂
        rw [a3RightCosts_sum, a3RightAxisWindows_length, a3RightPrior_length, hfr] at hr
        omega
      · intro h₃
        simp [Straight.instantiate, TemplateGate.instantiate, AdaptiveCircuit.tCount,
          ShorECDLP.tCount, tCost, resetProgram_t]

/-! ## Gate slots -/

theorem a3Windows_slots :
    ∀ w ∈ a3LeftAdditions ++ a3RightAxisWindows, ∀ s, (w.program s).gateSlots ≤ 3000000032 := by
  intro w hw s
  rcases List.mem_append.mp hw with hw | hw
  · obtain ⟨W, rfl⟩ := a3Additions_mem w (List.mem_append_left _ hw)
    exact (a3AdditionWindow_slots W s).trans (by decide)
  · obtain ⟨k, W, rfl⟩ := a3RightAxisWindows_mem w hw
    rw [offsetWindow_slots]
    have h := a3AdditionWindow_slots W s
    have hc : offsetGateCount 12 (7 + 16 * k) a3BankWires.toList.length ≤ 32 := by
      rw [show a3BankWires.toList.length = 16 by simp]
      have key : ∀ i k, offsetGateCount 12 i k ≤ 2 * k := by
        intro i k
        induction k generalizing i with
        | zero => simp [offsetGateCount]
        | succ k ih =>
          simp only [offsetGateCount]
          have := ih (i+1)
          split <;> omega
      exact key _ 16
    omega

theorem a3FirstBlock_slots (start : Nat) : (a3FirstBlock start).gateSlots ≤ 34275318 + 16 + 36 + 7 + 21 := by
  simp only [a3FirstBlock, castFinish_gateSlots, Straight.gateSlots_append, prepareOuterBank_slots, castFinish_gateSlots,
    fourierProgram_slots, offsetPhases_slots, List.length_reverse, Vector.length_toList, List.length_nil,
    a3FirstLeftWires_length, a3FirstRightWires_length]
  have h := a3FirstWindow_slots start
  have h36 : fourierSlots 9 0 = 36 := by decide
  have h21 : fourierSlots 7 0 = 21 := by decide
  have h7 : offsetGateCount 12 0 7 = 7 := by decide
  omega

theorem straight_gateSlots_gate {n s e : Nat} (g : TemplateGate n) (p : Straight n s e) :
    (Straight.gate g p).gateSlots = 1 + p.gateSlots := rfl

theorem straight_gate_wellFormed {n s e : Nat} (g : TemplateGate n) (p : Straight n s e)
    (hg : g.WellFormed) (hp : p.WellFormed) : (Straight.gate g p).WellFormed := ⟨hg, hp⟩

/-- Gate slots of one round: 29 windows of at most 3,000,000,032 slots, 480 H, the first window,
57,985 feed-forward slots, 7 first-block offset gates and the two `X 836`. -/
theorem a3Round_slots_le (start : Nat) : (a3Round start).gateSlots ≤ 87034334720 := by
  have hl := outerAxis_slots_le a3BankWires a3LeftAdditions 3000000032
    (fun w h => a3Windows_slots w (List.mem_append_left _ h)) (start + 65551) (a3LeftPrior start)
  have hr := outerAxis_slots_le a3BankWires a3RightAxisWindows 3000000032
    (fun w h => a3Windows_slots w (List.mem_append_right _ h)) _ (a3RightPrior start (axisCount a3LeftAdditions))
  rw [a3LeftAdditions_length, a3LeftPrior_length] at hl
  rw [a3RightAxisWindows_length, a3RightPrior_length] at hr
  have hfl : axisFeedback 16 9 = 34944 := by decide
  have hfr : axisFeedback 13 7 = 22984 := by decide
  have hb := a3FirstBlock_slots start
  unfold a3Round
  rw [castFinish_gateSlots, straight_gateSlots_gate, Straight.gateSlots_append, Straight.gateSlots_append,
    Straight.gateSlots_append, straight_gateSlots_gate, resetProgram_gateSlots]
  omega

/-! ## Support and well-formedness -/

theorem a3Bank_support : a3BankWires.toList ⊆ completeBatchedSupport := by
  intro w hw
  rw [a3BankWires_toList, List.mem_reverse, List.mem_range'_1] at hw
  simp only [completeBatchedSupport, batchedResetWires, resetWires, List.mem_cons, List.mem_append,
    List.mem_range, List.mem_range'_1]
  omega

theorem a3FirstLeft_support : a3FirstLeftWires ⊆ completeBatchedSupport := by
  intro w hw
  apply a3Bank_support
  simp only [a3FirstLeftWires, List.mem_reverse, List.mem_range'_1] at hw
  rw [a3BankWires_toList, List.mem_reverse, List.mem_range'_1]
  omega

theorem a3FirstRight_support : a3FirstRightWires ⊆ completeBatchedSupport := by
  intro w hw
  apply a3Bank_support
  simp only [a3FirstRightWires, List.mem_reverse, List.mem_range'_1] at hw
  rw [a3BankWires_toList, List.mem_reverse, List.mem_range'_1]
  omega

theorem a3FirstBlock_support (read : ConstantBit 983040 → Bool) (start : Nat) (history : Fin start → Bool) :
    ((a3FirstBlock start).instantiate read history).wires ⊆ completeBatchedSupport := by
  simp only [a3FirstBlock, castFinish_instantiate]
  apply outer_append_support _ _ read history completeBatchedSupport
  · apply prepareOuterBank_support _ _ _ read history (fun _ h => a3Bank_support (List.mem_reverse.mp h))
    exact (straight_instantiate_support _ read history).trans ((a3FirstWindow_support_static start).trans
      (fun _ h => a3_old_in_complete (List.mem_append_left _ (List.mem_append_left _ h))))
  · intro h
    apply outer_append_support _ _ read h completeBatchedSupport
    · rw [castFinish_instantiate]
      exact fourierProgram_support 983040 .inverse a3FirstLeftWires _ _ read h completeBatchedSupport
        a3FirstLeft_support
    · intro h₂
      rw [castFinish_instantiate]
      exact offsetPhases_support 12 a3FirstRightWires 0 _ read h₂ completeBatchedSupport a3FirstRight_support
        (fourierProgram_support 983040 .inverse a3FirstRightWires _ _ read h₂ completeBatchedSupport
          a3FirstRight_support)

theorem a3Windows_support (read : ConstantBit 983040 → Bool) :
    ∀ w ∈ a3LeftAdditions ++ a3RightAxisWindows, ∀ s h,
      ((w.program s).instantiate read h).wires ⊆ completeBatchedSupport := by
  intro w hw s h
  rcases List.mem_append.mp hw with hw | hw
  · obtain ⟨W, rfl⟩ := a3Additions_mem w (List.mem_append_left _ hw)
    exact (straight_instantiate_support _ read h).trans (a3AdditionWindow_support_static W s)
  · obtain ⟨k, W, rfl⟩ := a3RightAxisWindows_mem w hw
    exact offsetWindow_support _ _ _ _ read completeBatchedSupport a3Bank_support s h
      (fun h' => (straight_instantiate_support _ read h').trans (a3AdditionWindow_support_static W s))

/-- The round touches only the 3,932 labels of R0's complete allocation. -/
theorem a3Round_support (read : ConstantBit 983040 → Bool) (start : Nat) (history : Fin start → Bool) :
    ((a3Round start).instantiate read history).wires ⊆ completeBatchedSupport := by
  have hx : 836 ∈ completeBatchedSupport := by
    simp [completeBatchedSupport, batchedResetWires, resetWires]
  simp only [a3Round, castFinish_instantiate]
  apply outer_control_support _ _ _ _ hx
  apply outer_append_support _ _ read history completeBatchedSupport (a3FirstBlock_support read start history)
  intro h
  apply outer_append_support _ _ read h completeBatchedSupport
  · exact outerAxis_support _ _ completeBatchedSupport read a3Bank_support
      (fun w hw => a3Windows_support read w (List.mem_append_left _ hw)) _ _ _
  · intro h₂
    apply outer_append_support _ _ read h₂ completeBatchedSupport
    · exact outerAxis_support _ _ completeBatchedSupport read a3Bank_support
        (fun w hw => a3Windows_support read w (List.mem_append_right _ hw)) _ _ _
    · intro h₃
      exact outer_control_support _ _ _ _ hx (resetProgram_support _ _ _ completeBatchedSupport read h₃
        (List.subset_cons_of_subset 837 (List.Subset.refl _)))

theorem a3FirstBlock_wellFormed (start : Nat) : (a3FirstBlock start).WellFormed := by
  unfold a3FirstBlock
  rw [castFinish_wellFormed]
  refine straight_append_wellFormed _ _ (prepareOuterBank_wellFormed _ _ (a3FirstWindow_wellFormed start))
    (straight_append_wellFormed _ _ ?_ ?_)
  · rw [castFinish_wellFormed]
    exact fourierProgram_wellFormed 983040 .inverse a3FirstLeftWires (start + a3FirstWindow.count) List.nil
  · rw [castFinish_wellFormed]
    exact offsetPhases_wellFormed 12 a3FirstRightWires 0 _
      (fourierProgram_wellFormed 983040 .inverse a3FirstRightWires (start + a3FirstWindow.count + 9) List.nil)

theorem a3Windows_wellFormed : ∀ w ∈ a3LeftAdditions ++ a3RightAxisWindows, ∀ s, (w.program s).WellFormed := by
  intro w hw s
  rcases List.mem_append.mp hw with hw | hw
  · obtain ⟨W, rfl⟩ := a3Additions_mem w (List.mem_append_left _ hw)
    exact a3AdditionWindow_wellFormed W s
  · obtain ⟨k, W, rfl⟩ := a3RightAxisWindows_mem w hw
    exact offsetWindow_wellFormed _ _ _ _ s (a3AdditionWindow_wellFormed W s)

/-- The round's shape with abstract parts; stated generically so that no concrete program is reduced. -/
theorem roundShape_wellFormed {n s a b c : Nat} (first : Straight n s a) (L : Straight n a b) (R : Straight n b c)
    (ws : List Wire) (h1 : first.WellFormed) (hL : L.WellFormed) (hR : R.WellFormed) :
    (Straight.gate (.literal (.X 836)) (first.append (L.append (R.append
      (Straight.gate (.literal (.X 836)) (resetProgram n c ws)))))).WellFormed :=
  straight_gate_wellFormed _ _ trivial (straight_append_wellFormed _ _ h1 (straight_append_wellFormed _ _ hL
    (straight_append_wellFormed _ _ hR (straight_gate_wellFormed _ _ trivial (resetProgram_wellFormed n c ws)))))

theorem a3Round_wellFormed (start : Nat) : (a3Round start).WellFormed := by
  unfold a3Round
  rw [castFinish_wellFormed]
  exact roundShape_wellFormed _ _ _ batchedResetWires (a3FirstBlock_wellFormed start)
    (outerAxis_wellFormed a3BankWires a3LeftAdditions
      (fun w hw => a3Windows_wellFormed w (List.mem_append_left _ hw)) (start + 65551) (a3LeftPrior start))
    (outerAxis_wellFormed a3BankWires a3RightAxisWindows
      (fun w hw => a3Windows_wellFormed w (List.mem_append_right _ hw))
      (start + 65551 + axisCount a3LeftAdditions) (a3RightPrior start (axisCount a3LeftAdditions)))

/- From here on the round is used only through the lemmas above. -/
attribute [local irreducible] a3Round

/-! ## Decoder positions and layout -/

/-- ⟨265, 203⟩: 265 left bits; the top 203 of the 215 right bits (A3-design §1.6, §2.5). -/
def a3DecoderParams : DecoderParams := ⟨265, 203, by decide, by decide, by decide, by decide⟩

/-- The 265 left records of a round, least significant first: the first window's 9 left bits, then the
16 left additions. -/
def a3LeftFine (start : Nat) : List Nat :=
  List.range' (start + 65535) 9 ++ axisPositions a3LeftAdditions (start + 65551)

/-- The 215 right records of a round, least significant first: the first window's 7 right bits, then the
13 right additions. The decoder declares the top 203 (`drop 12`). -/
def a3RightFine (start : Nat) : List Nat :=
  List.range' (start + 65544) 7 ++ axisPositions a3RightAxisWindows (start + 65551 + axisCount a3LeftAdditions)

theorem a3LeftFine_length (start : Nat) : (a3LeftFine start).length = 265 := by
  simp [a3LeftFine, axisPositions_length, a3LeftAdditions_length]

theorem a3RightFine_length (start : Nat) : (a3RightFine start).length = 215 := by
  simp [a3RightFine, axisPositions_length, a3RightAxisWindows_length]

def a3Positions (start : Nat) : TrialPositions a3DecoderParams where
  left := ⟨(a3LeftFine start).toArray, by simp [a3LeftFine_length, a3DecoderParams]⟩
  right := ⟨((a3RightFine start).drop 12).toArray, by simp [a3RightFine_length, a3DecoderParams]⟩

/-- One trial, wrapped-shift decoding at ⟨265, 203⟩. -/
def a3Layout : DecodeLayout := ⟨.wrappedShift, a3DecoderParams, [a3Positions 0], by simp⟩

theorem a3LeftFine_lt (i : Nat) (hi : i ∈ a3LeftFine 0) : i < a3Stride := by
  simp only [a3LeftFine, Nat.zero_add, List.mem_append, List.mem_range'_1] at hi
  rw [a3Stride_eq]
  rcases hi with hi | hi
  · omega
  · have h := axisPositions_bounds a3LeftAdditions 65551 i hi
    rw [a3LeftAdditions_axisCount] at h
    omega

theorem a3RightFine_lt (i : Nat) (hi : i ∈ a3RightFine 0) : i < a3Stride := by
  simp only [a3RightFine, Nat.zero_add, List.mem_append, List.mem_range'_1] at hi
  rw [a3Stride_eq]
  rw [a3LeftAdditions_axisCount] at hi
  rcases hi with hi | hi
  · omega
  · have h := axisPositions_bounds a3RightAxisWindows (65551 + 491736000) i hi
    rw [a3RightAxisWindows_axisCount] at h
    omega

/-! ## The one-round entry -/

/-- The A3 producer: one round of layout O3 over the A3 table (A3.3a). -/
def a3Entry : StraightEntry := fixedTableEntry a3CoefficientAt (a3Round 0)

/-- Declared bounds: R0's 3,932 labels, and one round's T bound and records. -/
def a3Bounds : Bounds := ⟨3932, 14907409653, 891340982⟩

theorem a3Entry_instantiate (Q : Point) :
    a3Entry.instantiate Q = (a3Round 0).instantiate (readConstant a3CoefficientAt Q) Fin.elim0 :=
  fixedTableEntry_instantiate _ _ Q

private theorem a3_resources_tModel (c : AdaptiveCircuit) : (resources c).tModel = c.tCount := rfl
private theorem a3_resources_qubits (c : AdaptiveCircuit) : (resources c).qubits = c.qubitCount := rfl

theorem a3Entry_tModel (Q : Point) : (resources (a3Entry.instantiate Q)).tModel ≤ 14907409653 := by
  rw [a3_resources_tModel, a3Entry_instantiate]
  exact a3Round_tCount_le _ 0 Fin.elim0

theorem a3Entry_finalCursor : a3Entry.finalCursor = 891340982 := by
  rw [a3Entry, fixedTableEntry_cursor, Nat.zero_add, a3Stride_eq]

theorem a3Entry_measurements (Q : Point) : (resources (a3Entry.instantiate Q)).measurements = 891340982 := by
  rw [a3Entry, fixedTableEntry_measurements, Nat.zero_add, a3Stride_eq]

theorem a3Entry_qubitCount (Q : Point) : (a3Entry.instantiate Q).qubitCount ≤ 3932 := by
  rw [a3Entry_instantiate]
  have hs := a3Round_support (readConstant a3CoefficientAt Q) 0 Fin.elim0
  have hfin : ((a3Round 0).instantiate (readConstant a3CoefficientAt Q) Fin.elim0).wires.toFinset ⊆
      completeBatchedSupport.toFinset := by
    intro w hw
    exact List.mem_toFinset.mpr (hs (List.mem_toFinset.mp hw))
  have hc := (Finset.card_le_card hfin).trans ((List.toFinset_card_le _).trans_eq completeBatchedSupport_length)
  simpa only [AdaptiveCircuit.qubitCount, List.card_toFinset] using hc

theorem a3Entry_gateSlots : a3Entry.program.gateSlots ≤ 87034334720 := by
  rw [a3Entry, fixedTableEntry_slots]
  exact a3Round_slots_le 0

theorem a3Entry_tableBudget : a3Entry.coefficients.length ≤ officialLimits.coefficientRows := by
  rw [a3Entry, fixedTableEntry_rows]
  exact Nat.le_refl _

theorem a3Entry_wellFormed : a3Entry.program.WellFormed :=
  (fixedTableEntry_wellFormed a3CoefficientAt (a3Round 0)).mpr (a3Round_wellFormed 0)

/-- 2^54 + 2 candidates for the one trial, within `budget55` = 56·(2^49 + 2). -/
theorem a3Layout_candidateLimit : decoderCandidateLimit a3Layout.kind a3Layout.params = 2^54 + 2 := by
  decide +kernel

theorem a3Layout_trials_length : a3Layout.trials.length = 1 := rfl

theorem a3Layout_candidateBudget :
    a3Layout.trials.length * decoderCandidateLimit a3Layout.kind a3Layout.params ≤
      officialLimits.candidateChecks := by
  rw [a3Layout_candidateLimit, a3Layout_trials_length]
  show 1 * (2^54 + 2) ≤ 56 * (2^49 + 2)
  norm_num

/-- The record count also fits the frozen-`main` cap 47,471,340,504 (BRIEF §3). -/
theorem a3Entry_finalCursor_le_main : a3Entry.finalCursor ≤ 47471340504 := by
  rw [a3Entry_finalCursor]; norm_num

/-- Every actual branch has the round's 891,340,982 records. -/
theorem a3Entry_history_length (Q : Point) (b : InstrumentBranch) (hb : b ∈ (a3Entry.instantiate Q).run) :
    b.history.length = a3Stride := by
  rw [a3Entry_instantiate] at hb
  have h := straight_history_length (a3Round 0) (readConstant a3CoefficientAt Q) Fin.elim0 b hb
  simpa only [Nat.zero_add, Nat.sub_zero] using h

/-- Both protected decoder reads succeed on every actual branch: all positions precede the reset. -/
theorem a3Entry_reads (Q : Point) (b : InstrumentBranch) (hb : b ∈ (a3Entry.instantiate Q).run) :
    (∃ left, readWord b.history (a3Positions 0).left.toList = some left) ∧
    (∃ right, readWord b.history (a3Positions 0).right.toList = some right) := by
  have hl := a3Entry_history_length Q b hb
  have hp (i : Nat) (hi : i < a3Stride) : ∃ bit, b.history[i]? = some bit := by
    have hlt : i < b.history.length := by omega
    exact ⟨b.history[i], List.getElem?_eq_getElem hlt⟩
  refine ⟨readWord_present _ _ (fun i hi => hp i (a3LeftFine_lt i ?_)),
    readWord_present _ _ (fun i hi => hp i (a3RightFine_lt i ?_))⟩
  · simpa only [a3Positions, Vector.toList, List.toList_toArray] using hi
  · have hi' : i ∈ (a3RightFine 0).drop 12 := by
      simpa only [a3Positions, Vector.toList, List.toList_toArray] using hi
    exact List.mem_of_mem_drop hi'

attribute [local irreducible] a3Entry

/-- The protected certificate of the one-round A3 entry follows from its success bound. Every other
field is proved here; the success bound is A3.3d–A3.3e. -/
theorem a3Entry_certificate_of_success
    (hs : ∀ (Q : Point) (d : Nat), Q ≠ 0 → Q = d • G →
      (99 : ℝ) / 100 ≤ Instrument.bornMass
        ((a3Entry.instantiate Q).run.filter (fun b => (verifiedCandidate a3Layout Q b.history).isSome))
        (ket zeroBasisState)) :
    Certificate officialLimits a3Layout a3Entry a3Bounds where
  gateBudget := by
    have h := a3Entry_gateSlots
    show a3Entry.program.gateSlots ≤ 4000000000000000
    omega
  recordBudget := by
    rw [a3Entry_finalCursor]
    show 891340982 ≤ 50000000000
    norm_num
  tableBudget := a3Entry_tableBudget
  candidateBudget := a3Layout_candidateBudget
  wellFormed := a3Entry_wellFormed
  resources := fun Q => ⟨by rw [a3_resources_qubits]; exact a3Entry_qubitCount Q, a3Entry_tModel Q,
    (a3Entry_measurements Q).le⟩
  success := hs

end ShorECDLP.Paper2607_13816.ChallengeMigration
