import ShorECDLP.Submission.«2607_13816».Challenge.B1Table
import ShorECDLP.Submission.«2607_13816».Challenge.ParametricRounds
import ShorECDLP.Submission.«2607_13816».Challenge.WireRoles

/-!
# B1.4: support, T count, records, slots and the certificate fields of B1's entry

B1 (`research/notes/B1-design.md`) runs R0's round shape with the one-segment window `b1Window`
and resets only `resetWires` (`b1OuterPlan`, `Challenge/B1Table.lean`). This file proves the
resource side of `streamingEntryB1Of R` for every round count `R`. Every bound holds for every
constant read, so no hypothesis on the public key is needed.

- **Support.** Every wire of a B1 round lies in `837 :: resetWires` (`b1OuterPlan_round_support`):
  R0's legacy 854-wire reset list and the zero-divisor flag 837. That list has 855 distinct labels
  (`b1Support_card`), so the entry uses at most 855 qubits (`streamingEntryB1Of_qubitCount`).
- **T count.** A B1 addition window costs 510,203,526 T (`b1Window_tCount_uniform`) and the first
  window 458,745, so a round costs at most 14,286,211,641 (`b1OuterPlan_round_t_le`).
- **Records.** A round has exactly 847,702,509 records (`b1OuterPlan_stride`).
- **Slots, well-formedness, table and candidate budgets.**
- **The certificate fields.** `streamingEntryB1Of_certificate_of_success`: for every `R ≤ 56`, the
  success field alone gives the protected
  `Certificate officialLimits (b1OuterPlan.layoutOf R hR) (streamingEntryB1Of R) (streamingBoundsB1Of R)`
  with `streamingBoundsB1Of R = ⟨855, R * 14286211641, R * 847702509⟩`. The six-round instance is
  `streamingEntryB1_6_certificate_of_success`, with bounds ⟨855, 85717269846, 5086215054⟩.
-/

namespace ShorECDLP.Paper2607_13816.ChallengeMigration
open ShorECDLP Quantum ShorECDLP.Challenge ShorECDLP.Secp256k1

-- The coordinate program is unfolded only through its count, T, slot, support and
-- well-formedness lemmas; letting the unifier see into it recurses (BRIEF §10).
attribute [local irreducible] sharedCoordinateProgram signedLookupCoordinateProgram b1WindowPrepared

/-! ## The 855-label allocation -/

/-- B1's static allocation: R0's legacy 854-wire reset list `resetWires` and the zero-divisor flag
837, which the coordinate program touches (`sharedCoordinateProgram_touches837`) and the reset
omits. -/
abbrev b1Support : List Wire := 837 :: resetWires

theorem b1Support_length : b1Support.length = 855 := by
  simp only [b1Support, List.length_cons, resetWires_length]

/-- B1's allocation is the prefix of R0's `completeBatchedSupport` before the endpoint bank and
the comparator. -/
theorem b1Support_sublist : b1Support.Sublist completeBatchedSupport := by
  show (837 :: resetWires).Sublist
    (837 :: (resetWires ++ List.range' 1024 2565 ++ List.range' 4102 512))
  exact List.Sublist.cons₂ 837
    ((List.sublist_append_left resetWires (List.range' 1024 2565)).trans
      (List.sublist_append_left _ (List.range' 4102 512)))

theorem b1Support_subset_complete : b1Support ⊆ completeBatchedSupport :=
  b1Support_sublist.subset

theorem b1Support_nodup : b1Support.Nodup :=
  List.Nodup.sublist b1Support_sublist WireRoles.completeBatchedSupport_nodup

/-- The allocation has exactly 855 distinct labels. -/
theorem b1Support_card : b1Support.toFinset.card = 855 := by
  rw [List.toFinset_card_of_nodup b1Support_nodup, b1Support_length]

/-- The labels are 0–838 and the window bank 855–870. -/
theorem mem_b1Support (w : Wire) : w ∈ b1Support ↔ w < 839 ∨ (855 ≤ w ∧ w < 871) := by
  simp only [b1Support, resetWires, List.mem_cons, List.mem_append, List.mem_range,
    List.mem_range'_1, List.not_mem_nil, or_false]
  dsimp only [Wire] at *
  constructor <;> intro h <;> omega

theorem resetWires_subset_b1Support : resetWires ⊆ b1Support :=
  List.subset_cons_of_subset 837 (List.Subset.refl _)

theorem b1Support_control : 836 ∈ b1Support :=
  (mem_b1Support 836).mpr (Or.inl (by decide))

/-! ## Window supports -/

/-- R0's signed-address surround, after the bank relabeling, stays inside `resetWires`
(the proof of `signedAddressCircuit_support_static`, which states the weaker inclusion in
`batchedResetWires`). -/
theorem b1SignedAddress_support_static :
    (circuitWires (signedAddressCircuit 836 854 pointLookupAddress)).map
      (windowAddressPerm 855 (by decide)) ⊆ resetWires := by
  have hx (q : Wire) (hq : q ∈ windowBaseSupport) :
      circuitWires (tableXorGates q pointLookupAddress) ⊆ windowBaseSupport := by
    intro z hz
    obtain ⟨g, hg, hz⟩ := List.mem_flatMap.mp hz
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hg
    have hw' : w ∈ windowBaseSupport := by
      simp [windowBaseSupport, pointLookupAddress] at hw ⊢; omega
    rcases (show z = q ∨ z = w by simpa [gateWires] using hz) with rfl | rfl
    · exact hq
    · exact hw'
  have hp : circuitWires (signedAddressCircuit 836 854 pointLookupAddress) ⊆ windowBaseSupport := by
    simpa only [signedAddressCircuit, circuitWires, List.flatMap_append, List.append_subset] using
      And.intro (hx 836 (by simp [windowBaseSupport])) (hx 854 (by simp [windowBaseSupport]))
  intro z hz
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hz
  exact windowBaseSupport_relocated v (hp hv)

/-- B1's core, the coordinate program after the bank relabeling, stays inside `837 :: resetWires`. -/
theorem b1Coordinate_support_static (w : OddWindow) (start : Nat) :
    (straightWires (sharedCoordinateProgram w start).2).map
      (windowAddressPerm 855 (by decide)) ⊆ b1Support := by
  simp only [sharedCoordinateProgram, reindexCompiled_support]
  intro z hz
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hz
  rcases List.mem_cons.mp (coordinateProgram_support_static start hv) with rfl | h
  · rw [windowAddressPerm_core 855 (by decide) 837 (by decide)]
    exact List.mem_cons_self
  · exact List.mem_cons_of_mem _ (windowBaseSupport_relocated v h)

/-- Every B1 addition window, with its surround and relabeling, stays inside `837 :: resetWires`. -/
theorem b1Window_support_static (w : OddWindow) (start : Nat) :
    straightWires ((b1Window w).program start) ⊆ b1Support := by
  simp only [b1Window, closedWindow, straightWires_shift, straightWires_relabel,
    b1WindowPrepared, surroundCompiled_support, List.map_append, List.append_subset]
  exact ⟨⟨b1SignedAddress_support_static.trans resetWires_subset_b1Support,
    b1Coordinate_support_static w 0⟩,
    b1SignedAddress_support_static.trans resetWires_subset_b1Support⟩

/-- The 855th label is needed: every B1 addition window touches the zero-divisor flag 837, which
`resetWires` omits (R0's `sharedCoordinateProgram_touches837`). -/
theorem b1Window_touches837 (w : OddWindow) (start : Nat) :
    837 ∈ straightWires ((b1Window w).program start) := by
  simp only [b1Window, closedWindow, straightWires_shift, straightWires_relabel,
    b1WindowPrepared, surroundCompiled_support, List.map_append]
  exact List.mem_append_left _ (List.mem_append_right _ (sharedCoordinateProgram_touches837 w 0))

/-- So the 854-wire reset list alone does not contain a B1 window's support. -/
theorem b1Window_support_not_reset (w : OddWindow) (start : Nat) :
    ¬ straightWires ((b1Window w).program start) ⊆ resetWires :=
  fun h => (List.nodup_cons.mp b1Support_nodup).1 (h (b1Window_touches837 w start))

/-! ## T count of one window, for every constant read -/

private theorem b1_leaf_t_zero {n : Nat} (q : Wire) (ports : List (ConstantBit n × Wire))
    (read : ConstantBit n → Bool) :
    ShorECDLP.tCount ((lookupLeafGates q ports).flatMap (TemplateGate.instantiate read)) = 0 := by
  rw [lookupLeafGates_instantiate]
  induction ports.filter (fun p => read p.1) with
  | nil => rfl
  | cons p ps ih => simpa [ShorECDLP.tCount, tCost] using ih

private theorem b1_unary_t_congr (tree : UnaryActionTree) (f g : Nat → Wire → Circuit)
    (h : ∀ l w, ShorECDLP.tCount (f l w) = ShorECDLP.tCount (g l w))
    (q : Wire) (anc : List Wire) :
    (unaryAction .inc f tree q anc).tCount = (unaryAction .inc g tree q anc).tCount := by
  induction tree generalizing q anc with
  | leaf l => simp [unaryAction, AdaptiveCircuit.tCount, h]
  | node b z o ihz iho => cases anc <;>
      simp only [unaryAction, AdaptiveCircuit.tCount, adaptive_tCount_seq, ihz, iho]

/-- R0's first-window lookup costs 458,745 T under every constant read (the leaves are Clifford). -/
theorem firstLookupProgram_tCount_anyRead (start : Nat)
    (read : ConstantBit 65536 → Bool) (history : Fin start → Bool) :
    ((firstLookupProgram start).instantiate read history).tCount = 458745 := by
  have he : ((firstLookupProgram start).instantiate read history).tCount =
      ((firstLookupProgram start).instantiate
        (readConstant (fun i : Fin 65536 => firstWindowCoefficients i.val) 0) history).tCount := by
    simp only [firstLookupProgram, castFinish_instantiate, lookupProgram_tCount, firstLookupOps,
      unaryLookupOps_circuit]
    apply b1_unary_t_congr
    intro l w
    simp only [pointLeaf, b1_leaf_t_zero]
  exact he.trans (firstLookupProgram_tCount start 0 (by simp) history)

/-- B1's first window is R0's `actualFirstWindow`; it costs 458,745 T under every read. -/
theorem actualFirstWindow_tCount_anyRead (start : Nat) (read : ConstantBit 983040 → Bool)
    (history : Fin start → Bool) :
    ((actualFirstWindow.program start).instantiate read history).tCount = 458745 := by
  simp only [actualFirstWindow, reindexStraight_instantiate]
  exact firstLookupProgram_tCount_anyRead start _ history

/-- R0's signed-address surround adds no T gate, around any compiled core. Stated for an arbitrary
core: on the concrete coordinate program, `simp … at h` on `surroundCompiled_tCount` followed by
`exact h` made the kernel recurse (`research/notes/B1.4.md` §5). -/
theorem signedAddressSurround_tCount {n start : Nat}
    (p : (count : Nat) × Straight n start (start+count)) (read : ConstantBit n → Bool)
    (history : Fin start → Bool) (c : Nat) (hp : compiledTCount p read history = c) :
    compiledTCount (surroundCompiled (signedAddressCircuit 836 854 pointLookupAddress)
      (signedAddressCircuit 836 854 pointLookupAddress) p) read history = c := by
  rw [surroundCompiled_tCount (signedAddressCircuit 836 854 pointLookupAddress)
    (signedAddressCircuit 836 854 pointLookupAddress) p (p.2.instantiate read history) read
    history rfl]
  simp only [AdaptiveCircuit.tCount, adaptive_tCount_seq, signedAddressCircuit_tCount,
    Nat.zero_add, Nat.add_zero]
  exact hp

theorem b1WindowPrepared_tCount_uniform (w : OddWindow) (read : ConstantBit 983040 → Bool) :
    compiledTCount (b1WindowPrepared w 0) read Fin.elim0 = 510203526 := by
  unfold b1WindowPrepared
  exact signedAddressSurround_tCount _ read Fin.elim0 _
    (sharedCoordinateProgram_tCount_uniform w 0 read Fin.elim0)

/-- A B1 addition window costs the coordinate program's 510,203,526 T under every constant read:
the signed-address surround has no T gate. -/
theorem b1Window_tCount_uniform (w : OddWindow) (start : Nat) (read : ConstantBit 983040 → Bool)
    (history : Fin start → Bool) :
    (((b1Window w).program start).instantiate read history).tCount = 510203526 := by
  simp only [b1Window, closedWindow_run, relabelStraight_instantiate,
    AdaptiveCircuit.relabel_tCount]
  exact b1WindowPrepared_tCount_uniform w read

/-! ## Gate slots and well-formedness of one window -/

theorem b1WindowPrepared_slots (w : OddWindow) (start : Nat) :
    (b1WindowPrepared w start).2.gateSlots ≤ 1500000060 := by
  have h := sharedCoordinateProgram_slots w start
  simp only [b1WindowPrepared, surroundCompiled_slots, signedAddressCircuit_length,
    pointLookupAddress, List.length_range']
  omega

theorem b1WindowPrepared_wellFormed (w : OddWindow) (start : Nat) :
    (b1WindowPrepared w start).2.WellFormed := by
  unfold b1WindowPrepared
  exact surroundCompiled_wellFormed _ _ _
    (signedAddressCircuit_wellFormed _ _ _ (by decide) (by decide))
    (signedAddressCircuit_wellFormed _ _ _ (by decide) (by decide))
    (sharedCoordinateProgram_wellFormed w start)

theorem b1Window_slots (w : OddWindow) (start : Nat) :
    ((b1Window w).program start).gateSlots ≤ 1500000060 := by
  simp only [b1Window, closedWindow, shiftStraight_gateSlots, relabelStraight_slots]
  exact b1WindowPrepared_slots w 0

theorem b1Window_wellFormed (w : OddWindow) (start : Nat) :
    ((b1Window w).program start).WellFormed := by
  apply shiftStraight_wellFormed
  exact (relabelStraight_wellFormed _ _).mpr (b1WindowPrepared_wellFormed w 0)

attribute [local irreducible] b1Window actualFirstWindow firstLookupProgram

/-! ## The plan's windows -/

theorem b1OuterPlan_left : b1OuterPlan.left.toList = b1LeftWindows := by
  simp only [b1OuterPlan, standardOuterPlan, Vector.toList, List.toList_toArray]

theorem b1OuterPlan_right : b1OuterPlan.right.toList = b1RightWindows := by
  simp only [b1OuterPlan, standardOuterPlan, Vector.toList, List.toList_toArray]

theorem b1OuterPlan_wires : b1OuterPlan.wires.toList = (List.range' 855 16).reverse := by
  simp only [b1OuterPlan, standardOuterPlan, Vector.toList, List.toList_toArray]

theorem b1OuterPlan_reset : b1OuterPlan.reset = resetWires := by
  simp only [b1OuterPlan, standardOuterPlan]

/-- Membership in B1's window lists: the first window, or a B1 addition window. -/
theorem b1Windows_cases (window : OuterWindow 983040)
    (hw : window ∈ b1LeftWindows ++ b1RightWindows) :
    window = actualFirstWindow ∨ ∃ w : OddWindow, window = b1Window w := by
  simp only [b1LeftWindows, b1RightWindows, List.mem_append, List.mem_cons, List.mem_ofFn] at hw
  rcases hw with (rfl | ⟨k, rfl⟩) | ⟨k, rfl⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨_, rfl⟩
  · exact Or.inr ⟨_, rfl⟩

theorem b1Windows_support_static (window : OuterWindow 983040)
    (hw : window ∈ b1LeftWindows ++ b1RightWindows) (start : Nat) :
    straightWires (window.program start) ⊆ b1Support := by
  rcases b1Windows_cases window hw with rfl | ⟨w, rfl⟩
  · exact (actualFirstWindow_support_static start).trans resetWires_subset_b1Support
  · exact b1Window_support_static w start

/-! ## Round support and the qubit count -/

theorem b1OuterPlan_fourier_support : b1OuterPlan.wires.toList ⊆ b1Support := by
  rw [b1OuterPlan_wires]
  intro w hw
  rw [List.mem_reverse, List.mem_range'_1] at hw
  refine (mem_b1Support w).mpr (Or.inr ⟨hw.1, ?_⟩)
  dsimp only [Wire] at *
  omega

theorem b1OuterPlan_reset_support : b1OuterPlan.reset ⊆ b1Support := by
  rw [b1OuterPlan_reset]
  exact resetWires_subset_b1Support

theorem b1OuterPlan_windows_support (read : ConstantBit 983040 → Bool) :
    ∀ w ∈ b1OuterPlan.left.toList ++ b1OuterPlan.right.toList, ∀ s h,
      ((w.program s).instantiate read h).wires ⊆ b1Support := by
  intro w hw s h
  rw [b1OuterPlan_left, b1OuterPlan_right] at hw
  exact (straight_instantiate_support _ read h).trans (b1Windows_support_static w hw s)

/-- **Round support.** Every wire of a B1 round, for every constant read and history, lies in
`837 :: resetWires`. -/
theorem b1OuterPlan_round_support (read : ConstantBit 983040 → Bool) (start : Nat)
    (history : Fin start → Bool) :
    ((b1OuterPlan.round start).instantiate read history).wires ⊆ 837 :: resetWires :=
  b1OuterPlan.round_support b1Support read b1OuterPlan_fourier_support b1OuterPlan_reset_support
    b1Support_control (b1OuterPlan_windows_support read) start history

theorem b1OuterPlan_repeat_support (count start : Nat) (read : ConstantBit 983040 → Bool)
    (history : Fin start → Bool) :
    ((b1OuterPlan.repeat count start).instantiate read history).wires ⊆ 837 :: resetWires :=
  b1OuterPlan.repeat_support b1Support read b1OuterPlan_fourier_support b1OuterPlan_reset_support
    b1Support_control (b1OuterPlan_windows_support read) count start history

/-- An upper bound on the deduplicated wire set of any B1 repetition: 855 labels. -/
theorem b1OuterPlan_repeat_qubits_le (count start : Nat) (read : ConstantBit 983040 → Bool)
    (history : Fin start → Bool) :
    ((b1OuterPlan.repeat count start).instantiate read history).wires.toFinset.card ≤ 855 := by
  have hs := b1OuterPlan_repeat_support count start read history
  have hfin : ((b1OuterPlan.repeat count start).instantiate read history).wires.toFinset ⊆
      b1Support.toFinset := by
    intro w hw
    exact List.mem_toFinset.mpr (hs (List.mem_toFinset.mp hw))
  exact (Finset.card_le_card hfin).trans b1Support_card.le

/-! ## T count of a round -/

/-- Window costs that keep the much smaller first lookup (R0's `actualWindowTCost` pattern). -/
def b1WindowTCost (w : OuterWindow 983040) : Nat :=
  if w.count = 65535 then 458745 else 510203526

theorem b1WindowTCost_first : b1WindowTCost actualFirstWindow = 458745 := by
  rw [b1WindowTCost, actualFirstWindow_count, if_pos rfl]

theorem b1WindowTCost_window (w : OddWindow) : b1WindowTCost (b1Window w) = 510203526 := by
  rw [b1WindowTCost, b1Window_count, if_neg (by decide)]

theorem b1WindowTCost_bound (read : ConstantBit 983040 → Bool) :
    ∀ w ∈ b1LeftWindows ++ b1RightWindows, ∀ start history,
      ((w.program start).instantiate read history).tCount ≤ b1WindowTCost w := by
  intro window hw start history
  rcases b1Windows_cases window hw with rfl | ⟨w, rfl⟩
  · rw [actualFirstWindow_tCount_anyRead, b1WindowTCost_first]
  · rw [b1Window_tCount_uniform, b1WindowTCost_window]

/-- 458,745 + 28 · 510,203,526. -/
theorem b1WindowTCost_total :
    (b1LeftWindows.map b1WindowTCost).sum + (b1RightWindows.map b1WindowTCost).sum =
      14286157473 := by
  simp only [b1LeftWindows, b1RightWindows, List.map_cons, List.sum_cons, List.map_ofFn,
    Function.comp_def, b1WindowTCost_first, b1WindowTCost_window]
  simp

/-- **Per-round T.** 14,286,211,641 = 458,745 + 28 · 510,203,526 + 54,168 Fourier feed-forward
slots, for every constant read and history. -/
theorem b1OuterPlan_round_t_le (read : ConstantBit 983040 → Bool) (start : Nat)
    (history : Fin start → Bool) :
    ((b1OuterPlan.round start).instantiate read history).tCount ≤ 14286211641 := by
  have h := b1OuterPlan.round_weighted_t_le b1WindowTCost read
    (by rw [b1OuterPlan_left, b1OuterPlan_right]; exact b1WindowTCost_bound read) start history
  rw [b1OuterPlan_left, b1OuterPlan_right, b1WindowTCost_total] at h
  exact h

theorem b1OuterPlan_repeat_t_le (read : ConstantBit 983040 → Bool) (count start : Nat)
    (history : Fin start → Bool) :
    ((b1OuterPlan.repeat count start).instantiate read history).tCount ≤ count * 14286211641 :=
  b1OuterPlan.repeat_t_le_of_round 14286211641 read (b1OuterPlan_round_t_le read) count start
    history

/-! ## Records of a round -/

theorem b1LeftWindows_count : axisCount b1LeftWindows = 454156321 := by
  unfold b1LeftWindows
  rw [axisCount, actualFirstWindow_count]
  rw [axisCount_constant _ 30272702]
  · simp
  · intro w hw
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hw
    exact b1Window_count _

theorem b1RightWindows_count : axisCount b1RightWindows = 393545334 := by
  unfold b1RightWindows
  rw [axisCount_constant _ 30272702]
  · simp
  · intro w hw
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hw
    exact b1Window_count _

/-- **Per-round records.** 847,702,509 = (65,535 + 16) + 28 · (30,272,702 + 16) + 854 reset
records: the legacy streaming trial's count (B1-design §8). -/
theorem b1OuterPlan_stride : b1OuterPlan.stride = 847702509 := by
  have h := standardOuterPlan_lists_stride b1LeftWindows b1RightWindows
    b1LeftWindows_length b1RightWindows_length resetWires
  apply h.trans
  rw [b1LeftWindows_count, b1RightWindows_count, resetWires_length]

/-! ## Slots and well-formedness of the plan -/

theorem b1OuterPlan_windowSlots :
    ∀ w ∈ b1OuterPlan.left.toList ++ b1OuterPlan.right.toList,
      ∀ start, (w.program start).gateSlots ≤ 1500000060 := by
  intro window hw start
  rw [b1OuterPlan_left, b1OuterPlan_right] at hw
  rcases b1Windows_cases window hw with rfl | ⟨w, rfl⟩
  · exact (actualFirstWindow_slots start).trans (by decide)
  · exact b1Window_slots w start

/-- 43,500,056,374 = 29 · 1,500,000,060 + 54,634 slots per round (`OuterPlan.repeat_slots_le`). -/
theorem b1OuterPlan_repeat_slots_le (count start : Nat) :
    (b1OuterPlan.repeat count start).gateSlots ≤ count * 43500056374 :=
  b1OuterPlan.repeat_slots_le 1500000060 b1OuterPlan_windowSlots count start

theorem b1OuterPlan_windowsWellFormed : b1OuterPlan.WindowsWellFormed := by
  intro window hw start
  rw [b1OuterPlan_left, b1OuterPlan_right] at hw
  rcases b1Windows_cases window hw with rfl | ⟨w, rfl⟩
  · exact actualFirstWindow_wellFormed start
  · exact b1Window_wellFormed w start

attribute [local irreducible] b1LeftWindows b1RightWindows b1OuterPlan

theorem b1OuterPlan_round_wellFormed (start : Nat) : (b1OuterPlan.round start).WellFormed :=
  b1OuterPlan.round_wellFormed b1OuterPlan_windowsWellFormed start

theorem b1OuterPlan_repeat_wellFormed (count start : Nat) :
    (b1OuterPlan.repeat count start).WellFormed :=
  b1OuterPlan.repeat_wellFormed b1OuterPlan_windowsWellFormed count start

/-! ## The entry with `R` rounds -/

private theorem b1_resources_tModel (c : AdaptiveCircuit) : (resources c).tModel = c.tCount := rfl
private theorem b1_resources_qubits (c : AdaptiveCircuit) : (resources c).qubits = c.qubitCount :=
  rfl

theorem streamingEntryB1Of_qubitCount (R : Nat) (Q : Point) :
    ((streamingEntryB1Of R).instantiate Q).qubitCount ≤ 855 := by
  rw [streamingEntryB1Of_instantiate]
  simpa only [AdaptiveCircuit.qubitCount, List.card_toFinset] using
    b1OuterPlan_repeat_qubits_le R 0 (readConstant b1CoefficientAt Q) Fin.elim0

/-- `14286211641` is the uniform single-round T bound `b1OuterPlan_round_t_le`. -/
theorem streamingEntryB1Of_tModel (R : Nat) (Q : Point) :
    (resources ((streamingEntryB1Of R).instantiate Q)).tModel ≤ R * 14286211641 := by
  rw [b1_resources_tModel, streamingEntryB1Of_instantiate]
  exact b1OuterPlan_repeat_t_le (readConstant b1CoefficientAt Q) R 0 Fin.elim0

/-- `847702509` is the exact round stride `b1OuterPlan_stride`. -/
theorem streamingEntryB1Of_measurements (R : Nat) (Q : Point) :
    (resources ((streamingEntryB1Of R).instantiate Q)).measurements = R * 847702509 := by
  rw [streamingEntryB1Of, fixedTableEntry_measurements, Nat.zero_add, b1OuterPlan_stride]

theorem streamingEntryB1Of_finalCursor (R : Nat) :
    (streamingEntryB1Of R).finalCursor = R * 847702509 := by
  rw [streamingEntryB1Of, fixedTableEntry_cursor, Nat.zero_add, b1OuterPlan_stride]

theorem streamingEntryB1Of_gateSlots (R : Nat) :
    (streamingEntryB1Of R).program.gateSlots ≤ R * 43500056374 := by
  rw [streamingEntryB1Of, fixedTableEntry_slots]
  exact b1OuterPlan_repeat_slots_le R 0

/-- The B1 table has R0's 983,040 rows, the organizer's row limit. -/
theorem streamingEntryB1Of_tableBudget (R : Nat) :
    (streamingEntryB1Of R).coefficients.length ≤ officialLimits.coefficientRows := by
  rw [streamingEntryB1Of_rows]
  exact Nat.le_refl _

theorem streamingEntryB1Of_wellFormed (R : Nat) : (streamingEntryB1Of R).program.WellFormed :=
  (fixedTableEntry_wellFormed b1CoefficientAt (b1OuterPlan.repeat R 0)).mpr
    (b1OuterPlan_repeat_wellFormed R 0)

theorem b1LayoutOf_candidateBudget (R : Nat) (hR : R ≤ 56) :
    (b1OuterPlan.layoutOf R hR).trials.length *
      decoderCandidateLimit (b1OuterPlan.layoutOf R hR).kind (b1OuterPlan.layoutOf R hR).params ≤
      officialLimits.candidateChecks :=
  streaming_candidate_budget _ rfl rfl

theorem b1LayoutOf_trials_length (R : Nat) (hR : R ≤ 56) :
    (b1OuterPlan.layoutOf R hR).trials.length = R := by
  simp only [OuterPlan.layoutOf, List.length_ofFn]

/-- Declared bounds for `R` B1 rounds: 855 labels, and the single-round T bound and record
stride times `R`. -/
def streamingBoundsB1Of (R : Nat) : Bounds := ⟨855, R * 14286211641, R * 847702509⟩

theorem streamingEntryB1Of_resources (R : Nat) (Q : Point) :
    (resources ((streamingEntryB1Of R).instantiate Q)).qubits ≤ (streamingBoundsB1Of R).qubits ∧
    (resources ((streamingEntryB1Of R).instantiate Q)).tModel ≤ (streamingBoundsB1Of R).tModel ∧
    (resources ((streamingEntryB1Of R).instantiate Q)).measurements ≤
      (streamingBoundsB1Of R).measurements := by
  refine ⟨?_, streamingEntryB1Of_tModel R Q, (streamingEntryB1Of_measurements R Q).le⟩
  rw [b1_resources_qubits]
  exact streamingEntryB1Of_qubitCount R Q

/-- **The certificate fields.** For every `R ≤ 56` (the protected decoder's trial cap), every
`Certificate` field except `success` holds for `streamingEntryB1Of R` and its `R`-trial layout.
The success field is the remaining input (B1.7–B1.8). -/
theorem streamingEntryB1Of_certificate_of_success (R : Nat) (hR : R ≤ 56)
    (hs : ∀ (Q : Point) (d : Nat), Q ≠ 0 → Q = d • G →
      (99 : ℝ) / 100 ≤ Instrument.bornMass
        (((streamingEntryB1Of R).instantiate Q).run.filter
          (fun b => (verifiedCandidate (b1OuterPlan.layoutOf R hR) Q b.history).isSome))
        (ket zeroBasisState)) :
    Certificate officialLimits (b1OuterPlan.layoutOf R hR) (streamingEntryB1Of R)
      (streamingBoundsB1Of R) where
  gateBudget := by
    have h := streamingEntryB1Of_gateSlots R
    simp only [officialLimits]
    omega
  recordBudget := by
    rw [streamingEntryB1Of_finalCursor]
    simp only [officialLimits]
    omega
  tableBudget := streamingEntryB1Of_tableBudget R
  candidateBudget := b1LayoutOf_candidateBudget R hR
  wellFormed := streamingEntryB1Of_wellFormed R
  resources := streamingEntryB1Of_resources R
  success := hs

/-! ## Six rounds -/

/-- The declared bounds of the six-round B1 entry: ⟨855, 6 · 14,286,211,641, 6 · 847,702,509⟩. -/
def streamingBoundsB1_6 : Bounds := ⟨855, 85717269846, 5086215054⟩

theorem streamingBoundsB1_6_eq : streamingBoundsB1_6 = streamingBoundsB1Of 6 := rfl

theorem streamingBoundsB1_6_declaredScore : declaredScore streamingBoundsB1_6 = 85717269846 := rfl

theorem streamingEntryB1_6_tModel (Q : Point) :
    (resources ((streamingEntryB1Of 6).instantiate Q)).tModel ≤ 85717269846 :=
  streamingEntryB1Of_tModel 6 Q

theorem streamingEntryB1_6_measurements (Q : Point) :
    (resources ((streamingEntryB1Of 6).instantiate Q)).measurements = 5086215054 :=
  streamingEntryB1Of_measurements 6 Q

theorem streamingEntryB1_6_finalCursor : (streamingEntryB1Of 6).finalCursor = 5086215054 :=
  streamingEntryB1Of_finalCursor 6

/-- Six rounds fit the organizer's limits: 6 · 43,500,056,374 slots, 5,086,215,054 records,
983,040 rows and 6 decoder trials. -/
theorem streamingEntryB1_6_fits :
    (streamingEntryB1Of 6).program.gateSlots ≤ officialLimits.gateSlots ∧
    (streamingEntryB1Of 6).finalCursor ≤ officialLimits.measurements ∧
    (streamingEntryB1Of 6).coefficients.length ≤ officialLimits.coefficientRows ∧
    (b1OuterPlan.layoutOf 6 (by decide)).trials.length *
      decoderCandidateLimit (b1OuterPlan.layoutOf 6 (by decide)).kind
        (b1OuterPlan.layoutOf 6 (by decide)).params ≤ officialLimits.candidateChecks := by
  refine ⟨?_, ?_, streamingEntryB1Of_tableBudget 6, b1LayoutOf_candidateBudget 6 (by decide)⟩
  · have h := streamingEntryB1Of_gateSlots 6
    simp only [officialLimits]
    omega
  · rw [streamingEntryB1_6_finalCursor]
    simp only [officialLimits]
    omega

/-- The six-round certificate, conditional only on its success field (B1-design §6.4). -/
theorem streamingEntryB1_6_certificate_of_success
    (hs : ∀ (Q : Point) (d : Nat), Q ≠ 0 → Q = d • G →
      (99 : ℝ) / 100 ≤ Instrument.bornMass
        (((streamingEntryB1Of 6).instantiate Q).run.filter
          (fun b => (verifiedCandidate (b1OuterPlan.layoutOf 6 (by decide)) Q b.history).isSome))
        (ket zeroBasisState)) :
    Certificate officialLimits (b1OuterPlan.layoutOf 6 (by decide)) (streamingEntryB1Of 6)
      streamingBoundsB1_6 :=
  streamingEntryB1Of_certificate_of_success 6 (by decide) hs

end ShorECDLP.Paper2607_13816.ChallengeMigration
