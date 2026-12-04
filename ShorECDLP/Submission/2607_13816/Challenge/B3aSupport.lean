import ShorECDLP.Submission.«2607_13816».Challenge.CoordinateSupport

/-!
# B3a, part 1: the compiled zero-allowed wrappers never name `ctrl` 836

B3a (`research/notes/B3a.md`, design `research/notes/B3-design.md` §2) hosts the zero-divisor flag 837 on
`ctrl` 836 inside the 58 zero-allowed wrappers of an O3b round. That is exact only if the compiled wrappers
never mention 836, disabled constant-controlled gates, record-controlled gates and measured wires included:
`straightWires` counts all of them (`Challenge/StructuralSupport.lean`).

The upstream support chain stops at `windowBaseSupport = range 837 ++ [838] ++ range' 839 16`
(`Challenge/InPlaceSupport.lean`), which contains 836. This file reruns the same chain with the support
`List.range 836`. Every step is the upstream proof with the support replaced:

- the EEA wrappers stay in `range 580` (`measuredForwardWrapperProgram_support`), and the workspace exchange
  maps `range 580` into `range 836` (`b3a_exchanged_lt836`, by `decide +kernel`);
- the Horner programs take their support as a parameter (`hornerProgram_support`), and every register and
  scratch wire they receive lies below 836 (X 263–518, Y 580–835, A 7–262, scratch 558–561);
- the register correction touches only Y (580–835) and the output swap stays in `range 836`.

Results: `divisionProgram_support_836`, `multiplicationProgram_support_836`, and for the wrappers
`zeroDivisionProgram_support_b3a` / `zeroMultiplicationProgram_support_b3a` (⊆ `zeroAllowedLayout = range 836 ++ [837]`) with
`zeroDivisionProgram_not836` / `zeroMultiplicationProgram_not836`.
-/

namespace ShorECDLP.Paper2607_13816.ChallengeMigration
open ShorECDLP Quantum ShorECDLP.Challenge

private theorem b3a_swap_support : circuitWires fig15SwapOutput ⊆ List.range 836 := by
  intro w hw
  simp only [circuitWires,fig15SwapOutput,List.mem_flatMap] at hw
  obtain ⟨g,⟨i,hi,hg⟩,hw⟩ := hw
  simp only [List.mem_range] at hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with rfl | rfl | rfl <;>
    simp only [gateWires,List.mem_cons,List.not_mem_nil,or_false] at hw <;>
    simp only [List.mem_range] <;> dsimp only [Wire] at * <;> omega

private theorem b3a_data_in : List.range' 580 256 ⊆ List.range 836 := by
  intro w hw
  simp only [List.mem_range'_1] at hw
  exact List.mem_range.mpr (by omega)

private theorem b3a_range580_in : List.range 580 ⊆ List.range 836 := by
  intro w hw
  exact List.mem_range.mpr (by have := List.mem_range.mp hw; omega)

/-- The EEA workspace exchange maps the EEA's 580 wires below 836. -/
theorem b3a_exchanged_lt836 (w : Wire) (hw : w ∈ List.range 580) :
    eeaWorkspaceExchange w ∈ List.range 836 := by
  have h : (List.range 580).all (fun w => decide (eeaWorkspaceExchange w < 836)) = true := by decide +kernel
  exact List.mem_range.mpr (of_decide_eq_true ((List.all_eq_true.mp h) w hw))

theorem measuredForwardDataBankProgram_support_836 (n start : Nat) :
    straightWires (measuredForwardDataBankProgram n start).2 ⊆ List.range 836 := by
  rw [measuredForwardDataBankProgram,relabelCompiled_support]
  intro w hw
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hw
  exact b3a_exchanged_lt836 v (measuredForwardWrapperProgram_support n start hv)

theorem measuredReverseDataBankProgram_support_836 (n start : Nat) :
    straightWires (measuredReverseDataBankProgram n start).2 ⊆ List.range 836 := by
  rw [measuredReverseDataBankProgram,relabelCompiled_support]
  intro w hw
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hw
  exact b3a_exchanged_lt836 v (measuredReverseWrapperProgram_support n start hv)

theorem multiplyWorkProgram_support_836 (n start : Nat) :
    straightWires (multiplyWorkProgram n start).2 ⊆ List.range 836 := by
  apply hornerProgram_support
  all_goals try simp [secp256k1ReductionConstantBits]
  all_goals intro w hw
  all_goals simp only [List.mem_range'_1,List.mem_range] at hw ⊢
  all_goals omega

theorem multiplyDataProgram_support_836 (n start : Nat) :
    straightWires (multiplyDataProgram n start).2 ⊆ List.range 836 := by
  apply hornerProgram_support
  all_goals try simp [secp256k1ReductionConstantBits]
  all_goals intro w hw
  all_goals simp only [List.mem_range'_1,List.mem_range] at hw ⊢
  all_goals omega

theorem unmultiplyDataProgram_support_836 (n start : Nat) :
    straightWires (unmultiplyDataProgram n start).2 ⊆ List.range 836 := by
  apply hornerInverseProgram_support
  all_goals try simp
  all_goals intro w hw
  all_goals simp only [List.mem_range'_1,List.mem_range] at hw ⊢
  all_goals omega

attribute [local irreducible] unmultiplyDataProgram multiplyDataProgram multiplyWorkProgram
  measuredForwardWrapperProgram measuredForwardDataBankProgram measuredReverseDataBankProgram

theorem divisionCleanupProgram_support_836 (n start : Nat) :
    straightWires (divisionCleanupProgram n start).2 ⊆ List.range 836 := by
  simp only [divisionCleanupProgram,appendLiteral,appendCompiled_support,literalProgram_support,List.append_subset]
  exact ⟨unmultiplyDataProgram_support_836 n start,b3a_swap_support⟩

theorem multiplicationCleanupProgram_support_836 (n start : Nat) :
    straightWires (multiplicationCleanupProgram n start).2 ⊆ List.range 836 := by
  simp only [multiplicationCleanupProgram,appendLiteral,appendCompiled_support,literalProgram_support,List.append_subset]
  exact ⟨unmultiplyDataProgram_support_836 n start,measuredReverseDataBankProgram_support_836 n _,b3a_swap_support⟩

theorem divisionCorrectionProgram_support_836 (n start : Nat) (prior : List (Fin start)) :
    straightWires (divisionCorrectionProgram n start prior).2 ⊆ List.range 836 := by
  simp only [divisionCorrectionProgram,appendCompiled_support,List.append_subset]
  exact ⟨(correctionCompiled_support n start _ prior).trans b3a_data_in,divisionCleanupProgram_support_836 n start⟩

theorem divisionAfterResetProgram_support_836 (n start : Nat) (prior : List (Fin start)) :
    straightWires (divisionAfterResetProgram n start prior).2 ⊆ List.range 836 := by
  simp only [divisionAfterResetProgram,appendRetaining,appendCompiled_support,List.append_subset]
  exact ⟨⟨measuredReverseDataBankProgram_support_836 n start,multiplyDataProgram_support_836 n _⟩,
    divisionCorrectionProgram_support_836 n _ _⟩

theorem multiplicationCorrectionProgram_support_836 (n start : Nat) (prior : List (Fin start)) :
    straightWires (multiplicationCorrectionProgram n start prior).2 ⊆ List.range 836 := by
  simp only [multiplicationCorrectionProgram,appendCompiled_support,List.append_subset]
  exact ⟨(correctionCompiled_support n start _ prior).trans b3a_data_in,multiplicationCleanupProgram_support_836 n start⟩

theorem multiplicationAfterResetProgram_support_836 (n start : Nat) (prior : List (Fin start)) :
    straightWires (multiplicationAfterResetProgram n start prior).2 ⊆ List.range 836 := by
  simp only [multiplicationAfterResetProgram,appendRetaining,appendCompiled_support,List.append_subset]
  exact ⟨⟨measuredForwardDataBankProgram_support_836 n start,multiplyDataProgram_support_836 n _⟩,
    multiplicationCorrectionProgram_support_836 n _ _⟩

/-- The compiled in-place division never names a wire at or above 836. -/
theorem divisionProgram_support_836 (n start : Nat) :
    straightWires (divisionProgram n start).2 ⊆ List.range 836 := by
  simp only [divisionProgram,appendCompiled_support,List.append_subset]
  refine ⟨⟨(measuredForwardWrapperProgram_support n start).trans b3a_range580_in,
    multiplyWorkProgram_support_836 n _⟩,?_⟩
  exact collectProgram_support n (divisionAfterResetProgram n) (List.range 836)
    (divisionAfterResetProgram_support_836 n) _ b3a_data_in _ _

/-- The compiled in-place multiplication never names a wire at or above 836. -/
theorem multiplicationProgram_support_836 (n start : Nat) :
    straightWires (multiplicationProgram n start).2 ⊆ List.range 836 := by
  simp only [multiplicationProgram,appendCompiled_support,List.append_subset]
  refine ⟨multiplyWorkProgram_support_836 n start,?_⟩
  exact collectProgram_support n (multiplicationAfterResetProgram n) (List.range 836)
    (multiplicationAfterResetProgram_support_836 n) _ b3a_data_in _ _

/-! ## The zero-allowed wrappers -/

private theorem b3a_zero_literals :
    circuitWires fig15ZeroPrepare ⊆ zeroAllowedLayout ∧
    circuitWires fig15ZeroRestore ⊆ zeroAllowedLayout := by
  constructor
  · intro w hw
    apply secp256k1ZeroAllowedDivision_wires_subset
    simp only [secp256k1ZeroAllowedDivision,modularWires_seq,AdaptiveCircuit.wires,List.mem_append,List.not_mem_nil,or_false]
    exact Or.inl (Or.inl hw)
  · intro w hw
    apply secp256k1ZeroAllowedDivision_wires_subset
    simp only [secp256k1ZeroAllowedDivision,modularWires_seq,AdaptiveCircuit.wires,List.mem_append,List.not_mem_nil,or_false]
    exact Or.inr hw

/-- The compiled zero-allowed division stays in `zeroAllowedLayout = range 836 ++ [837]`. -/
theorem zeroDivisionProgram_support_b3a (n start : Nat) :
    straightWires (zeroDivisionProgram n start).2 ⊆ zeroAllowedLayout := by
  simp only [zeroDivisionProgram,surroundCompiled_support,List.append_subset]
  exact ⟨⟨b3a_zero_literals.1,(divisionProgram_support_836 n start).trans (List.subset_append_left _ _)⟩,
    b3a_zero_literals.2⟩

/-- The compiled zero-allowed multiplication stays in `zeroAllowedLayout = range 836 ++ [837]`. -/
theorem zeroMultiplicationProgram_support_b3a (n start : Nat) :
    straightWires (zeroMultiplicationProgram n start).2 ⊆ zeroAllowedLayout := by
  simp only [zeroMultiplicationProgram,surroundCompiled_support,List.append_subset]
  exact ⟨⟨b3a_zero_literals.1,(multiplicationProgram_support_836 n start).trans (List.subset_append_left _ _)⟩,
    b3a_zero_literals.2⟩

theorem b3a_not836 {ws : List Wire} (h : ws ⊆ zeroAllowedLayout) : 836 ∉ ws := by
  intro hm
  have := h hm
  simp [zeroAllowedLayout] at this

/-- Obligation 1 of B3a for the division: the compiled wrapper never names `ctrl` 836. -/
theorem zeroDivisionProgram_not836 (n start : Nat) : 836 ∉ straightWires (zeroDivisionProgram n start).2 :=
  b3a_not836 (zeroDivisionProgram_support_b3a n start)

/-- Obligation 1 of B3a for the multiplication: the compiled wrapper never names `ctrl` 836. -/
theorem zeroMultiplicationProgram_not836 (n start : Nat) :
    836 ∉ straightWires (zeroMultiplicationProgram n start).2 :=
  b3a_not836 (zeroMultiplicationProgram_support_b3a n start)

end ShorECDLP.Paper2607_13816.ChallengeMigration
