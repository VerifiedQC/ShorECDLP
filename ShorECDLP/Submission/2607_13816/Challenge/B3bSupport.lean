import ShorECDLP.Submission.«2607_13816».Challenge.CoordinateSupport
import ShorECDLP.Submission.«2607_13816».Challenge.O3bProgram

/-!
# B3b, part 1: the compiled supports without wire 838 and without wire 7

Design: `research/notes/B3-design.md` §3.4 obligations 1–2 (revision 2), reviewed in
`research/notes/review-B3-rev2.md`; task D-028.

R34's support lemmas end in `windowBaseSupport`, which contains the infinity flag 838
(`Challenge/ArithmeticSupport.lean`). B3b needs the sharper facts below. Every statement is about the syntactic
support `straightWires`, which also counts disabled table-guarded gates and both outcomes of every record guard
(`straight_instantiate_support`), so it covers every instantiated circuit.

* **838 leaves the axes.** The 16 left and 13 right addition windows of R34's round, with their surround, bank
  relabeling, offset gates and Fourier feedback, use only `b3bSupport` = `0..837` and the bank `855..870`
  (`b3bLeftAxis_support`, `b3bRightAxis_support`). The chain repeats R34's proofs with `b3bCore` = `0..837`,
  `839..854` in place of `windowBaseSupport`: the EEA wrappers already stay in `range 580`, and every other piece
  names explicit ranges that avoid 838.
* **Wire 7 stays out of the first block.** A3's first block (bank Hadamards, the signed 16-bit lookup with its root
  836, path `519..534`, address `855..870` and point targets `263..518`, `580..835`, 838, the 16 Fourier bits and
  the offset gates) uses only `b3bFirstSupport` = `8..838` and `855..870` (`b3bFirstBlock_support`).
-/

namespace ShorECDLP.Paper2607_13816.ChallengeMigration
open ShorECDLP Quantum ShorECDLP.Challenge

/-! ## Label sets -/

/-- B1's window core without the infinity flag: `0..837` (with the zero flag 837) and the source bank `839..854`. -/
def b3bCore : List Wire := List.range 838 ++ List.range' 839 16

/-- B3b's labels: B1's 855 labels `b1Support` without the infinity flag 838. -/
def b3bSupport : List Wire := List.range 838 ++ List.range' 855 16

/-- A3's first block lives in `8..838` and the bank `855..870`; in particular it avoids wire 7. -/
def b3bFirstSupport : List Wire := List.range' 8 831 ++ List.range' 855 16

theorem mem_b3bCore (w : Nat) : w ∈ b3bCore ↔ w < 838 ∨ (839 ≤ w ∧ w < 855) := by
  simp only [b3bCore, List.mem_append, List.mem_range, List.mem_range'_1]

theorem mem_b3bSupport (w : Nat) : w ∈ b3bSupport ↔ w < 838 ∨ (855 ≤ w ∧ w < 871) := by
  simp only [b3bSupport, List.mem_append, List.mem_range, List.mem_range'_1]

theorem mem_b3bFirstSupport (w : Nat) :
    w ∈ b3bFirstSupport ↔ (8 ≤ w ∧ w < 839) ∨ (855 ≤ w ∧ w < 871) := by
  simp only [b3bFirstSupport, List.mem_append, List.mem_range'_1]

theorem b3bSupport_length : b3bSupport.length = 854 := by
  simp [b3bSupport]

theorem b3bSupport_838 : (838 : Wire) ∉ b3bSupport := by
  rw [mem_b3bSupport]; omega

theorem b3bFirstSupport_7 : (7 : Wire) ∉ b3bFirstSupport := by
  rw [mem_b3bFirstSupport]; omega

theorem b3bSupport_subset_b1Support : b3bSupport ⊆ b1Support := by
  intro w hw
  rw [mem_b3bSupport] at hw
  rw [mem_b1Support]
  dsimp only [Wire] at *
  omega

/-! ## Arithmetic pieces inside `b3bCore` -/

theorem b3bYNegate_support (start : Nat) :
    straightWires (yNegateProgram start).2 ⊆ b3bCore := by
  apply negativeNegateProgram_support
  all_goals try simp [b3bCore]
  all_goals intro w hw
  all_goals simp only [List.mem_append,List.mem_range'_1,List.mem_range] at hw ⊢
  all_goals omega

theorem b3bFieldLoad_support (field : PointField) (start : Nat) :
    straightWires (fieldLoadProgram field start) ⊆ b3bCore := by
  have hl : ∀ op ∈ fieldLoadOps field, lookupOpWires op ⊆ b3bCore := by
    apply unaryLookupOps_support
    · simp [b3bCore]
    · intro z hz
      simp only [pointLookupPath,List.mem_range'_1] at hz
      rw [mem_b3bCore]
      omega
    · intro z hz
      have h := (tableAddressTree_mem_index pointLookupAddress 0 1 z).mp hz
      simp only [pointLookupAddress,List.mem_range'_1] at h
      rw [mem_b3bCore]
      (try dsimp only [Wire] at *); omega
    · intro label q hq
      apply lookupLeafGates_support _ _ _ hq
      intro p hp
      have h := (List.of_mem_zip hp).2
      simp only [List.mem_range'_1] at h
      rw [mem_b3bCore]
      (try dsimp only [Wire] at *); omega
  simp only [fieldLoadProgram,straightWires_castFinish,lookupProgram_support]
  intro z hz
  obtain ⟨op,hop,hz⟩ := List.mem_flatMap.mp hz
  exact hl op hop hz

theorem b3bFieldLookupAdd_support (field : PointField) (acc : List Wire)
    (ha : acc ⊆ b3bCore) (hlen : acc.length = 256) (start : Nat) :
    straightWires (fieldLookupAddProgram field acc start).2 ⊆ b3bCore := by
  have had cursor : straightWires (modularAddProgram 32768 cursor (List.range' 7 256) acc
      secp256k1ReductionConstantBits ShorECDLP.p 836 559 560 561 558).2 ⊆ b3bCore := by
    apply modularAddProgram_support
    all_goals try exact ha
    all_goals try simp [hlen,secp256k1ReductionConstantBits,b3bCore]
    all_goals intro w hw
    all_goals simp only [List.mem_range'_1] at hw
    all_goals simp only [List.mem_append,List.mem_range,List.mem_range'_1]
    all_goals (try dsimp only [Wire] at *); omega
  simp only [fieldLookupAddProgram,appendCompiled_support,List.append_subset]
  exact ⟨b3bFieldLoad_support _ _,had _,b3bFieldLoad_support _ _⟩

theorem b3bSignedField_support (field : PointField) (start : Nat) :
    straightWires (signedFieldProgram field start).2 ⊆ b3bCore := by
  have hy : List.range' 580 256 ⊆ b3bCore := by
    intro w hw
    simp only [List.mem_range'_1] at hw
    rw [mem_b3bCore]
    omega
  simp only [signedFieldProgram,appendCompiled_support,List.append_subset]
  exact ⟨b3bYNegate_support _,b3bFieldLookupAdd_support _ _ hy (by simp) _,b3bYNegate_support _⟩

attribute [local irreducible] modularAddProgram modularSubProgram modularDoubleProgram modularHalveProgram
  squareAddProgram squareSubProgram squareProgram squareInverseProgram

theorem b3bPointSquare_support (n start : Nat) :
    straightWires (pointSquareProgram n start).2 ⊆ b3bCore := by
  apply squareSubtractProgram_support
  all_goals try simp [secp256k1ReductionConstantBits,b3bCore]
  all_goals intro w hw
  all_goals simp only [List.mem_range'_1,List.mem_append,List.mem_range] at hw ⊢
  all_goals omega

theorem b3bMultiplyWork_support (n start : Nat) :
    straightWires (multiplyWorkProgram n start).2 ⊆ b3bCore := by
  apply hornerProgram_support
  all_goals try simp [secp256k1ReductionConstantBits,b3bCore]
  all_goals intro w hw
  all_goals simp only [List.mem_range'_1,List.mem_append,List.mem_range] at hw ⊢
  all_goals omega

theorem b3bMultiplyData_support (n start : Nat) :
    straightWires (multiplyDataProgram n start).2 ⊆ b3bCore := by
  apply hornerProgram_support
  all_goals try simp [secp256k1ReductionConstantBits,b3bCore]
  all_goals intro w hw
  all_goals simp only [List.mem_range'_1,List.mem_append,List.mem_range] at hw ⊢
  all_goals omega

theorem b3bUnmultiplyData_support (n start : Nat) :
    straightWires (unmultiplyDataProgram n start).2 ⊆ b3bCore := by
  apply hornerInverseProgram_support
  all_goals try simp [b3bCore]
  all_goals intro w hw
  all_goals simp only [List.mem_range'_1,List.mem_append,List.mem_range] at hw ⊢
  all_goals omega

theorem b3bXNegate_support (n start : Nat) :
    straightWires (xNegateProgram n start).2 ⊆ b3bCore := by
  apply modularNegateProgram_support
  all_goals try simp [b3bCore]
  all_goals intro w hw
  all_goals simp only [List.mem_range'_1,List.mem_append,List.mem_range] at hw ⊢
  all_goals omega

/-! ## The measured division and multiplication inside `b3bCore` -/

private theorem b3b_exchanged_580 (w : Wire) (hw : w ∈ List.range 580) :
    eeaWorkspaceExchange w ∈ b3bCore := by
  have h : (List.range 580).all (fun w => decide (eeaWorkspaceExchange w < 837)) = true := by decide +kernel
  have hlt := of_decide_eq_true ((List.all_eq_true.mp h) w hw)
  rw [mem_b3bCore]
  exact Or.inl (Nat.lt_of_lt_of_le hlt (by decide))

theorem b3bForwardDataBank_support (n start : Nat) :
    straightWires (measuredForwardDataBankProgram n start).2 ⊆ b3bCore := by
  rw [measuredForwardDataBankProgram,relabelCompiled_support]
  intro w hw
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hw
  exact b3b_exchanged_580 v (measuredForwardWrapperProgram_support n start hv)

theorem b3bReverseDataBank_support (n start : Nat) :
    straightWires (measuredReverseDataBankProgram n start).2 ⊆ b3bCore := by
  rw [measuredReverseDataBankProgram,relabelCompiled_support]
  intro w hw
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hw
  exact b3b_exchanged_580 v (measuredReverseWrapperProgram_support n start hv)

private theorem b3b_swap_support : circuitWires fig15SwapOutput ⊆ List.range 836 := by
  intro w hw
  simp only [circuitWires,fig15SwapOutput,List.mem_flatMap] at hw
  obtain ⟨g,⟨i,hi,hg⟩,hw⟩ := hw
  simp only [List.mem_range] at hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with rfl | rfl | rfl <;>
    simp only [gateWires,List.mem_cons,List.not_mem_nil,or_false] at hw <;>
    simp only [List.mem_range] <;> dsimp only [Wire] at * <;> omega

private theorem b3b_range_in_core (k : Nat) (hk : k ≤ 838) : List.range k ⊆ b3bCore := by
  intro w hw
  have := List.mem_range.mp hw
  rw [mem_b3bCore]
  omega

private theorem b3b_data_in_core : List.range' 580 256 ⊆ b3bCore := by
  intro w hw
  simp only [List.mem_range'_1] at hw
  rw [mem_b3bCore]
  omega

attribute [local irreducible] unmultiplyDataProgram multiplyDataProgram multiplyWorkProgram
  measuredForwardWrapperProgram measuredForwardDataBankProgram measuredReverseDataBankProgram

theorem b3bDivisionCleanup_support (n start : Nat) :
    straightWires (divisionCleanupProgram n start).2 ⊆ b3bCore := by
  simp only [divisionCleanupProgram,appendLiteral,appendCompiled_support,literalProgram_support,List.append_subset]
  exact ⟨b3bUnmultiplyData_support n start,b3b_swap_support.trans (b3b_range_in_core _ (by omega))⟩

theorem b3bMultiplicationCleanup_support (n start : Nat) :
    straightWires (multiplicationCleanupProgram n start).2 ⊆ b3bCore := by
  simp only [multiplicationCleanupProgram,appendLiteral,appendCompiled_support,literalProgram_support,List.append_subset]
  exact ⟨b3bUnmultiplyData_support n start,b3bReverseDataBank_support n _,
    b3b_swap_support.trans (b3b_range_in_core _ (by omega))⟩

theorem b3bDivisionCorrection_support (n start : Nat) (prior : List (Fin start)) :
    straightWires (divisionCorrectionProgram n start prior).2 ⊆ b3bCore := by
  simp only [divisionCorrectionProgram,appendCompiled_support,List.append_subset]
  exact ⟨(correctionCompiled_support n start _ prior).trans b3b_data_in_core,b3bDivisionCleanup_support n start⟩

theorem b3bDivisionAfterReset_support (n start : Nat) (prior : List (Fin start)) :
    straightWires (divisionAfterResetProgram n start prior).2 ⊆ b3bCore := by
  simp only [divisionAfterResetProgram,appendRetaining,appendCompiled_support,List.append_subset]
  exact ⟨⟨b3bReverseDataBank_support n start,b3bMultiplyData_support n _⟩,b3bDivisionCorrection_support n _ _⟩

theorem b3bMultiplicationCorrection_support (n start : Nat) (prior : List (Fin start)) :
    straightWires (multiplicationCorrectionProgram n start prior).2 ⊆ b3bCore := by
  simp only [multiplicationCorrectionProgram,appendCompiled_support,List.append_subset]
  exact ⟨(correctionCompiled_support n start _ prior).trans b3b_data_in_core,
    b3bMultiplicationCleanup_support n start⟩

theorem b3bMultiplicationAfterReset_support (n start : Nat) (prior : List (Fin start)) :
    straightWires (multiplicationAfterResetProgram n start prior).2 ⊆ b3bCore := by
  simp only [multiplicationAfterResetProgram,appendRetaining,appendCompiled_support,List.append_subset]
  exact ⟨⟨b3bForwardDataBank_support n start,b3bMultiplyData_support n _⟩,
    b3bMultiplicationCorrection_support n _ _⟩

theorem b3bDivision_support (n start : Nat) :
    straightWires (divisionProgram n start).2 ⊆ b3bCore := by
  simp only [divisionProgram,appendCompiled_support,List.append_subset]
  refine ⟨⟨(measuredForwardWrapperProgram_support n start).trans (b3b_range_in_core _ (by omega)),
    b3bMultiplyWork_support n _⟩,?_⟩
  exact collectProgram_support n (divisionAfterResetProgram n) b3bCore
    (b3bDivisionAfterReset_support n) _ b3b_data_in_core _ _

theorem b3bMultiplication_support (n start : Nat) :
    straightWires (multiplicationProgram n start).2 ⊆ b3bCore := by
  simp only [multiplicationProgram,appendCompiled_support,List.append_subset]
  refine ⟨b3bMultiplyWork_support n start,?_⟩
  exact collectProgram_support n (multiplicationAfterResetProgram n) b3bCore
    (b3bMultiplicationAfterReset_support n) _ b3b_data_in_core _ _

/-! ## The zero-allowed wrappers and the coordinate program inside `b3bCore` -/

private theorem b3b_zero_layout : zeroAllowedLayout ⊆ b3bCore := by
  intro w hw
  simp only [zeroAllowedLayout,List.mem_append,List.mem_range,List.mem_singleton] at hw
  rw [mem_b3bCore]
  dsimp only [Wire] at *
  omega

private theorem b3b_zero_wrapper_literals :
    circuitWires fig15ZeroPrepare ⊆ b3bCore ∧ circuitWires fig15ZeroRestore ⊆ b3bCore := by
  constructor
  · intro w hw
    apply b3b_zero_layout
    apply secp256k1ZeroAllowedDivision_wires_subset
    simp only [secp256k1ZeroAllowedDivision,modularWires_seq,AdaptiveCircuit.wires,List.mem_append,
      List.not_mem_nil,or_false]
    exact Or.inl (Or.inl hw)
  · intro w hw
    apply b3b_zero_layout
    apply secp256k1ZeroAllowedDivision_wires_subset
    simp only [secp256k1ZeroAllowedDivision,modularWires_seq,AdaptiveCircuit.wires,List.mem_append,
      List.not_mem_nil,or_false]
    exact Or.inr hw

theorem b3bZeroDivision_support (n start : Nat) :
    straightWires (zeroDivisionProgram n start).2 ⊆ b3bCore := by
  simp only [zeroDivisionProgram,surroundCompiled_support,List.append_subset]
  exact ⟨⟨b3b_zero_wrapper_literals.1,b3bDivision_support n start⟩,b3b_zero_wrapper_literals.2⟩

theorem b3bZeroMultiplication_support (n start : Nat) :
    straightWires (zeroMultiplicationProgram n start).2 ⊆ b3bCore := by
  simp only [zeroMultiplicationProgram,surroundCompiled_support,List.append_subset]
  exact ⟨⟨b3b_zero_wrapper_literals.1,b3bMultiplication_support n start⟩,b3b_zero_wrapper_literals.2⟩

attribute [local irreducible] fieldLookupAddProgram signedFieldProgram zeroDivisionProgram
  pointSquareProgram zeroMultiplicationProgram xNegateProgram

/-- R0's coordinate program, the arithmetic of every B1 addition window, avoids the infinity flag 838. -/
theorem b3bCoordinate_support (start : Nat) :
    straightWires (coordinateProgram start).2 ⊆ b3bCore := by
  have ha : List.range' 263 256 ⊆ b3bCore := by
    intro w hw
    simp only [List.mem_range'_1] at hw
    rw [mem_b3bCore]
    omega
  have hf field cursor := b3bFieldLookupAdd_support field _ ha (by simp) cursor
  unfold coordinateProgram
  apply sequenceProgram_support
  intro seg hseg cursor
  simp only [coordinateSegments,List.mem_cons,List.mem_nil_iff,or_false] at hseg
  rcases hseg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact hf _ _
  · exact b3bSignedField_support _ _
  · exact b3bZeroDivision_support _ _
  · exact b3bPointSquare_support _ _
  · exact hf _ _
  · exact b3bZeroMultiplication_support _ _
  · exact b3bXNegate_support _ _
  · exact hf _ _
  · exact b3bSignedField_support _ _

/-! ## The B1 addition windows inside `b3bSupport` -/

/-- The bank relabeling moves the source bank `839..854` to `855..870` and fixes `0..837`. -/
theorem b3bCore_relocated (z : Wire) (hz : z ∈ b3bCore) :
    windowAddressPerm 855 (by decide) z ∈ b3bSupport := by
  change windowAddressSwap 855 z ∈ b3bSupport
  rw [mem_b3bCore] at hz
  rw [mem_b3bSupport]
  unfold windowAddressSwap
  split_ifs <;> omega

theorem b3bSignedAddress_support :
    (circuitWires (signedAddressCircuit 836 854 pointLookupAddress)).map
      (windowAddressPerm 855 (by decide)) ⊆ b3bSupport := by
  have hx (q : Wire) (hq : q ∈ b3bCore) :
      circuitWires (tableXorGates q pointLookupAddress) ⊆ b3bCore := by
    intro z hz
    obtain ⟨g, hg, hz⟩ := List.mem_flatMap.mp hz
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hg
    have hw' : w ∈ b3bCore := by
      simp only [pointLookupAddress, List.mem_range'_1] at hw
      rw [mem_b3bCore]
      omega
    rcases (show z = q ∨ z = w by simpa [gateWires] using hz) with rfl | rfl
    · exact hq
    · exact hw'
  have hp : circuitWires (signedAddressCircuit 836 854 pointLookupAddress) ⊆ b3bCore := by
    simpa only [signedAddressCircuit, circuitWires, List.flatMap_append, List.append_subset] using
      And.intro (hx 836 (by rw [mem_b3bCore]; omega)) (hx 854 (by rw [mem_b3bCore]; omega))
  intro z hz
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hz
  exact b3bCore_relocated v (hp hv)

theorem b3bRowCoordinate_support (ρ : Fin 32768 → Fin 983040) (start : Nat) :
    (straightWires (reindexCompiled ρ (coordinateProgram start)).2).map
      (windowAddressPerm 855 (by decide)) ⊆ b3bSupport := by
  simp only [reindexCompiled_support]
  intro z hz
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hz
  exact b3bCore_relocated v (b3bCoordinate_support start hv)

attribute [local irreducible] coordinateProgram

/-- **An addition window avoids 838.** B1's window at any rows, with its signed-address surround and bank relabeling,
uses only `b3bSupport`. -/
theorem b3bRowWindow_support (ρ : Fin 32768 → Fin 983040) (start : Nat) :
    straightWires ((b1RowWindow ρ).program start) ⊆ b3bSupport := by
  simp only [b1RowWindow, closedWindow, straightWires_shift, straightWires_relabel,
    b1RowWindowPrepared, surroundCompiled_support, List.map_append, List.append_subset]
  exact ⟨⟨b3bSignedAddress_support, b3bRowCoordinate_support ρ 0⟩, b3bSignedAddress_support⟩

theorem b3bAddWindow_support (W : A3AddWindow) (start : Nat) :
    straightWires ((o3bAddWindow W).program start) ⊆ b3bSupport :=
  b3bRowWindow_support W.rows start

/-! ## Both axes inside `b3bSupport` -/

theorem b3bBank_support : a3BankWires.toList ⊆ b3bSupport := by
  intro w hw
  rw [a3BankWires_toList, List.mem_reverse, List.mem_range'_1] at hw
  rw [mem_b3bSupport]
  omega

theorem b3bWindows_support (read : ConstantBit 983040 → Bool) :
    ∀ w ∈ o3bLeftAdditions ++ o3bRightAxisWindows, ∀ s h,
      ((w.program s).instantiate read h).wires ⊆ b3bSupport := by
  intro w hw s h
  rcases List.mem_append.mp hw with hw | hw
  · obtain ⟨W, rfl⟩ := o3bLeftAdditions_mem w hw
    exact (straight_instantiate_support _ read h).trans (b3bAddWindow_support W s)
  · obtain ⟨k, W, rfl⟩ := o3bRightAxisWindows_mem w hw
    exact offsetWindow_support _ _ _ _ read b3bSupport b3bBank_support s h
      (fun h' => (straight_instantiate_support _ read h').trans (b3bAddWindow_support W s))

/-- **The left axis avoids 838**, at every cursor, prior and history. -/
theorem b3bLeftAxis_support (read : ConstantBit 983040 → Bool) (start : Nat) (prior : List (Fin start))
    (history : Fin start → Bool) :
    ((outerAxis a3BankWires o3bLeftAdditions start prior).instantiate read history).wires ⊆ b3bSupport :=
  outerAxis_support _ _ b3bSupport read b3bBank_support
    (fun w hw => b3bWindows_support read w (List.mem_append_left _ hw)) _ _ _

/-- **The right axis avoids 838**, at every cursor, prior and history. -/
theorem b3bRightAxis_support (read : ConstantBit 983040 → Bool) (start : Nat) (prior : List (Fin start))
    (history : Fin start → Bool) :
    ((outerAxis a3BankWires o3bRightAxisWindows start prior).instantiate read history).wires ⊆ b3bSupport :=
  outerAxis_support _ _ b3bSupport read b3bBank_support
    (fun w hw => b3bWindows_support read w (List.mem_append_right _ hw)) _ _ _

/-! ## The first block avoids wire 7 -/

theorem b3bFirstLookupOps_support : ∀ op ∈ a3FirstLookupOps, lookupOpWires op ⊆ b3bFirstSupport := by
  apply unaryLookupOps_support
  · rw [mem_b3bFirstSupport]; omega
  · intro w hw
    simp only [List.mem_range'_1] at hw
    rw [mem_b3bFirstSupport]
    omega
  · intro w hw
    have h := (tableAddressTree_mem_index (List.range' 855 16) 0 1 w).mp hw
    simp only [List.mem_range'_1] at h
    rw [mem_b3bFirstSupport]
    omega
  · intro l q hq
    apply a3FirstLeaf_support _ q b3bFirstSupport hq
    intro w hw
    simp only [pointLogicalWires, pointCorrectionX, pointCorrectionYInf, List.mem_append,
      List.mem_range'_1, List.mem_cons, List.mem_nil_iff, or_false] at hw
    rcases hw with hw | hw | rfl <;> rw [mem_b3bFirstSupport] <;> omega

theorem b3bFirstWindow_support (start : Nat) :
    straightWires (a3FirstWindow.program start) ⊆ b3bFirstSupport := by
  simp only [a3FirstWindow, straightWires_reindex, a3FirstLookupProgram,
    straightWires_castFinish, lookupProgram_support]
  intro w hw
  obtain ⟨op, hop, hw⟩ := List.mem_flatMap.mp hw
  exact b3bFirstLookupOps_support op hop hw

private theorem b3b_firstBank : a3BankWires.toList ⊆ b3bFirstSupport := by
  intro w hw
  rw [a3BankWires_toList, List.mem_reverse, List.mem_range'_1] at hw
  rw [mem_b3bFirstSupport]
  omega

private theorem b3b_firstLeft : a3FirstLeftWires ⊆ b3bFirstSupport := by
  intro w hw
  simp only [a3FirstLeftWires, List.mem_reverse, List.mem_range'_1] at hw
  rw [mem_b3bFirstSupport]
  omega

private theorem b3b_firstRight : a3FirstRightWires ⊆ b3bFirstSupport := by
  intro w hw
  simp only [a3FirstRightWires, List.mem_reverse, List.mem_range'_1] at hw
  rw [mem_b3bFirstSupport]
  omega

/-- **A3's first block avoids wire 7**: every instantiated circuit uses only `b3bFirstSupport`. -/
theorem b3bFirstBlock_support (read : ConstantBit 983040 → Bool) (start : Nat) (history : Fin start → Bool) :
    ((a3FirstBlock start).instantiate read history).wires ⊆ b3bFirstSupport := by
  simp only [a3FirstBlock, castFinish_instantiate]
  apply outer_append_support _ _ read history b3bFirstSupport
  · apply prepareOuterBank_support _ _ _ read history (fun _ h => b3b_firstBank (List.mem_reverse.mp h))
    exact (straight_instantiate_support _ read history).trans (b3bFirstWindow_support start)
  · intro h
    apply outer_append_support _ _ read h b3bFirstSupport
    · rw [castFinish_instantiate]
      exact fourierProgram_support 983040 .inverse a3FirstLeftWires _ _ read h b3bFirstSupport b3b_firstLeft
    · intro h₂
      rw [castFinish_instantiate]
      exact offsetPhases_support 12 a3FirstRightWires 0 _ read h₂ b3bFirstSupport b3b_firstRight
        (fourierProgram_support 983040 .inverse a3FirstRightWires _ _ read h₂ b3bFirstSupport b3b_firstRight)

end ShorECDLP.Paper2607_13816.ChallengeMigration
