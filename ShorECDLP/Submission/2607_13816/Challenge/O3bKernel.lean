import ShorECDLP.Submission.«2607_13816».Challenge.O3bIdealMass
import ShorECDLP.Submission.«2607_13816».Challenge.A3Kernel

/-!
# B1.10b, part 4: the O3b branch state as one sum over bank inputs

A3's kernel form (`a3BranchState_sum`, `Challenge/A3Kernel.lean`) writes each ideal branch of the A3 round as one
coherent sum over the bank inputs of all 30 windows, with the point written at the exact end of the walk. It rests
on `axisBranch_point`, which needs every window to act on point-written states as exact addition.

B1's windows are not exact on exceptional inputs, so this file states the same expansion on basis states,
as R9 (`Challenge/B1Axis.lean`) does for R0's layout, but for any window family with bank phases (A3's two axes):
- `WindowBasisSum`: each ideal, after H on the bank and before its Fourier branch, is a sum over the bank input
  of a phase times a basis step (`o3bLeft_basisSum`, and `o3bRight_basisSum` with A3's offset phases);
- `axisBranch_basis`, `o3bBasisKernel_inputs`: an axis along fixed outputs is one sum over input words, with
  A3's weights `a3InputWeight` (which do not depend on the window map) and the end state of the basis walk;
- `o3bBranchState_sum`: the O3b branch state is A3's first-block sum, then both axes, with the same coefficients
  as `a3BranchState_sum` and the end state `o3bInputEndState` of B1's walk in place of A3's point.
-/

namespace ShorECDLP.Paper2607_13816.ChallengeMigration
open ShorECDLP Quantum ShorECDLP.Challenge ShorECDLP.Secp256k1

noncomputable section

attribute [local irreducible] fourierOutcomes a3FirstLookupProgram coordinateProgram yNegateProgram
  signedLookupCoordinateProgram batchedEndpointProgram measureResetWithCorrection

/-! ## The basis-state kernel of an axis, for any window family with bank phases -/

section Generic

variable {ι : Type}

/-- A3's `WindowPointSum` on basis states: after H on the bank, the ideal of window `w` followed by its Fourier
branch is a sum over the bank input of the Fourier amplitude, a bank phase and one basis step. -/
def WindowBasisSum (ideal : ι → State →ₗ[ℂ] State) (step : ι → List Bool → BasisState → BasisState)
    (phase : ι → List Bool → ℂ) (V : BasisState → Prop) (ws : List ι) : Prop :=
  ∀ w ∈ ws, ∀ prior output (s : BasisState), V s → Clean streamAddress s →
    fourierBranch .inverse streamAddress.reverse prior output
      (ideal w (Quantum.run (streamAddress.map Gate.H) (ket s))) =
      (((((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) ^ 16) •
        ((fourierOutcomes 16).map (fun input =>
          (fourierBitAmplitude .inverse input.reverse prior output * phase w input) •
            ket (step w input s))).sum

/-- The steps keep `V` and leave the bank clear. -/
def StepsValid (step : ι → List Bool → BasisState → BasisState) (V : BasisState → Prop) (ws : List ι) : Prop :=
  ∀ w ∈ ws, ∀ input s, V s → V (step w input s) ∧ Clean streamAddress (step w input s)

/-- A3's `a3PointKernel` on basis states. -/
noncomputable def o3bBasisKernel (step : ι → List Bool → BasisState → BasisState) (phase : ι → List Bool → ℂ) :
    List (ι × List Bool) → List Bool → BasisState → State
  | [], _, s => ket s
  | (w, output) :: windows, prior, s =>
      (((((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) ^ 16) •
        ((fourierOutcomes 16).map (fun input =>
          (fourierBitAmplitude .inverse input.reverse prior output * phase w input) •
            o3bBasisKernel step phase windows (output.reverse ++ prior) (step w input s))).sum

/-- A3's `axisBranch_point` on basis states: along fixed outputs, the axis is one coherent basis sum. -/
theorem axisBranch_basis (ideal : ι → State →ₗ[ℂ] State) (step : ι → List Bool → BasisState → BasisState)
    (phase : ι → List Bool → ℂ) (V : BasisState → Prop) (ws : List ι)
    (h : WindowBasisSum ideal step phase V ws) (hv : StepsValid step V ws)
    (windows : List (ι × List Bool)) (hw : ∀ p ∈ windows, p.1 ∈ ws) (prior : List Bool)
    (s : BasisState) (hs : V s) (hz : Clean streamAddress s) :
    axisBranch ideal windows prior (ket s) = o3bBasisKernel step phase windows prior s := by
  induction windows generalizing prior s with
  | nil => rfl
  | cons p windows ih =>
    obtain ⟨w, output⟩ := p
    have hw0 : w ∈ ws := hw (w, output) List.mem_cons_self
    simp only [axisBranch, LinearMap.comp_apply]
    rw [h w hw0 prior output s hs hz]
    simp only [map_smul, map_list_sum, List.map_map, Function.comp_def, o3bBasisKernel]
    congr 2
    apply List.map_congr_left
    intro input _
    have hvs := hv w hw0 input s hs
    rw [ih (fun p hp => hw p (List.mem_cons_of_mem _ hp)) _ _ hvs.1 hvs.2]

/-- The end state of the basis walk along given bank inputs. -/
def o3bInputEndState (step : ι → List Bool → BasisState → BasisState) :
    List (ι × List Bool) → List (List Bool) → BasisState → BasisState
  | (w, _) :: windows, input :: inputs, s => o3bInputEndState step windows inputs (step w input s)
  | _, _, s => s

theorem o3bInputEndState_valid (step : ι → List Bool → BasisState → BasisState) (V : BasisState → Prop)
    (ws : List ι) (hv : StepsValid step V ws) (windows : List (ι × List Bool)) (hw : ∀ p ∈ windows, p.1 ∈ ws)
    (inputs : List (List Bool)) (s : BasisState) (hs : V s) (hz : Clean streamAddress s) :
    V (o3bInputEndState step windows inputs s) ∧ Clean streamAddress (o3bInputEndState step windows inputs s) := by
  induction windows generalizing inputs s with
  | nil => cases inputs <;> exact ⟨hs, hz⟩
  | cons p windows ih =>
    obtain ⟨w, output⟩ := p
    cases inputs with
    | nil => exact ⟨hs, hz⟩
    | cons input inputs =>
      have hvs := hv w (hw (w, output) List.mem_cons_self) input s hs
      exact ih (fun p hp => hw p (List.mem_cons_of_mem _ hp)) inputs _ hvs.1 hvs.2

private theorem o3bk_flat_sum {A B : Type} [AddCommMonoid B] (xs : List A) (f : A → List B) :
    (xs.flatMap f).sum = (xs.map (fun x => (f x).sum)).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [List.flatMap_cons, ih]

/-- A3's `a3PointKernel_inputs` on basis states: the branch is one sum over input words, with A3's weight
`a3InputWeight` for every window map. -/
theorem o3bBasisKernel_inputs (step : ι → List Bool → BasisState → BasisState) (phase : ι → List Bool → ℂ)
    (windows : List (ι × List Bool)) (prior : List Bool) (s : BasisState) :
    o3bBasisKernel step phase windows prior s =
      ((axisInputWords windows.length).map (fun inputs =>
        a3InputWeight phase windows prior inputs • ket (o3bInputEndState step windows inputs s))).sum := by
  induction windows generalizing prior s with
  | nil => simp [o3bBasisKernel, axisInputWords, a3InputWeight, o3bInputEndState]
  | cons p windows ih =>
    obtain ⟨w, output⟩ := p
    simp only [o3bBasisKernel, List.length_cons, axisInputWords, List.map_flatMap,
      List.map_map, Function.comp_def, a3InputWeight, o3bInputEndState, o3bk_flat_sum]
    simp_rw [ih]
    simp only [smul_smul, List.smul_sum, List.map_map, Function.comp_def]
    congr 1
    apply List.map_congr_left
    intro input _
    congr 1
    apply List.map_congr_left
    intro inputs _
    congr 1
    ring

/-- Both steps above at once: an axis on a valid clean basis state is one sum over input words. -/
theorem axisBranch_basis_inputs (ideal : ι → State →ₗ[ℂ] State) (step : ι → List Bool → BasisState → BasisState)
    (phase : ι → List Bool → ℂ) (V : BasisState → Prop) (ws : List ι)
    (h : WindowBasisSum ideal step phase V ws) (hv : StepsValid step V ws)
    (windows : List (ι × List Bool)) (hw : ∀ p ∈ windows, p.1 ∈ ws) (prior : List Bool)
    (s : BasisState) (hs : V s) (hz : Clean streamAddress s) :
    axisBranch ideal windows prior (ket s) =
      ((axisInputWords windows.length).map (fun inputs =>
        a3InputWeight phase windows prior inputs • ket (o3bInputEndState step windows inputs s))).sum := by
  rw [axisBranch_basis ideal step phase V ws h hv windows hw prior s hs hz, o3bBasisKernel_inputs]

end Generic

/-! ## O3b's two axes -/

/-- O3b's left step: write the bank word, apply B1's window under the window's key, clear the bank. -/
def o3bLeftStep (Q : Point) (W : A3AddWindow) (input : List Bool) (s : BasisState) : BasisState :=
  windowStep (b1WindowState (W.key Q)) W.template input s

/-- O3b's right step `k`: B1's window for R0's right window 12 − k (its offset gates are a phase). -/
def o3bRightStep (Q : Point) (k : Fin 13) (input : List Bool) (s : BasisState) : BasisState :=
  windowStep (b1WindowState Q) (a3RightTemplate k) input s

theorem o3bLeft_basisSum (Q : Point) (ws : List A3AddWindow) :
    WindowBasisSum (o3bLeftIdeal Q) (o3bLeftStep Q) (fun _ _ => 1) BatchedPointReady ws := by
  intro W _ prior output s hs hz
  rw [o3bLeftIdeal, window_branch_sum_of batchedPointReady_bankStable (b1WindowState_bankPreserving (W.key Q))
    W.template prior output s hs hz]
  simp only [mul_one, o3bLeftStep]

theorem o3bRight_basisSum (Q : Point) (ws : List (Fin 13)) :
    WindowBasisSum (o3bRightIdeal Q) (o3bRightStep Q) a3RightOffset BatchedPointReady ws := by
  intro k _ prior output s hs hz
  have hlen : streamAddress.length = 16 := by decide +kernel
  rw [o3bRightIdeal, LinearMap.comp_apply, a3BankWires_stream,
    window_branch_uniform_offset streamAddress (by decide +kernel) _ 12 (7 + 16 * k.val) prior output s hz
      (fun input hi => window_address_word_of batchedPointReady_bankStable (b1WindowState_bankPreserving Q)
        (a3RightTemplate k) s hs input ((fourierOutcomes_mem _ _).mp hi))]
  rw [hlen]
  rfl

theorem o3bLeft_stepsValid (Q : Point) (ws : List A3AddWindow) :
    StepsValid (o3bLeftStep Q) BatchedPointReady ws :=
  fun W _ input s hs => ⟨windowStep_valid batchedPointReady_bankStable
    (b1WindowState_bankPreserving (W.key Q)) W.template input s hs, windowStep_clean _ W.template input s⟩

theorem o3bRight_stepsValid (Q : Point) (ws : List (Fin 13)) :
    StepsValid (o3bRightStep Q) BatchedPointReady ws :=
  fun k _ input s hs => ⟨windowStep_valid batchedPointReady_bankStable
    (b1WindowState_bankPreserving Q) (a3RightTemplate k) input s hs, windowStep_clean _ (a3RightTemplate k) input s⟩

/-- A point written on the base state is ready, with a clean bank. -/
theorem o3b_pointWrite_base (P : Point) :
    BatchedPointReady (pointWrite P a3BaseState) ∧ Clean streamAddress (pointWrite P a3BaseState) := by
  refine ⟨pointWrite_batchedReady P a3BaseState (firstWindowInput_ready a3BaseState a3BaseState_input), ?_⟩
  intro v hv
  have hp := (show ∀ v ∈ streamAddress, v ∉ pointLogicalWires by decide +kernel) v hv
  simpa only [pointWrite, if_neg hp] using a3BaseState_clean v hv

/-! ## The O3b branch state as one sum over bank inputs -/

/-- The O3b branch state: A3's first-block sum, then one sum over the inputs of each axis, with the same
coefficients as A3's `a3BranchState_sum` and the end state of B1's basis walk in place of A3's point. -/
theorem o3bBranchState_sum (Q : Point) (bl br : List Bool)
    (lp : List (A3AddWindow × List Bool)) (rp : List (Fin 13 × List Bool)) :
    o3bBranchState Q bl br lp rp =
      (((((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) ^ 16) •
        ((fourierOutcomes 16).map (fun input =>
          (fourierBitAmplitude .inverse (input.reverse.take 9) List.nil bl *
            (offsetWordPhase 12 (input.reverse.drop 9) 0 *
              fourierBitAmplitude .inverse (input.reverse.drop 9) List.nil br)) •
          ((axisInputWords lp.length).map (fun iL =>
            a3InputWeight (fun _ _ => 1) lp bl.reverse iL •
              ((axisInputWords rp.length).map (fun iR =>
                a3InputWeight a3RightOffset rp br.reverse iR •
                  ket (o3bInputEndState (o3bRightStep Q) rp iR
                    (o3bInputEndState (o3bLeftStep Q) lp iL
                      (pointWrite (a3FirstTable Q (boolWordToNat input)) a3BaseState))))).sum)).sum)).sum := by
  unfold o3bBranchState a3FirstState
  rw [a3First_branch_sum Q bl br a3BaseState a3BaseState_clean]
  simp only [map_smul, map_list_sum, List.map_map, Function.comp_def]
  congr 1
  apply congrArg List.sum
  apply List.map_congr_left
  intro input _
  congr 1
  have h0 := o3b_pointWrite_base (a3FirstTable Q (boolWordToNat input))
  rw [axisBranch_basis_inputs (o3bLeftIdeal Q) (o3bLeftStep Q) (fun _ _ => 1) BatchedPointReady
    (lp.map Prod.fst) (o3bLeft_basisSum Q _) (o3bLeft_stepsValid Q _) lp
    (fun p hp => List.mem_map_of_mem hp) bl.reverse _ h0.1 h0.2]
  simp only [map_smul, map_list_sum, List.map_map, Function.comp_def]
  apply congrArg List.sum
  apply List.map_congr_left
  intro iL _
  congr 1
  have h1 := o3bInputEndState_valid (o3bLeftStep Q) BatchedPointReady (lp.map Prod.fst)
    (o3bLeft_stepsValid Q _) lp (fun p hp => List.mem_map_of_mem hp) iL _ h0.1 h0.2
  rw [axisBranch_basis_inputs (o3bRightIdeal Q) (o3bRightStep Q) a3RightOffset BatchedPointReady
    (rp.map Prod.fst) (o3bRight_basisSum Q _) (o3bRight_stepsValid Q _) rp
    (fun p hp => List.mem_map_of_mem hp) br.reverse _ h1.1 h1.2]

end
end ShorECDLP.Paper2607_13816.ChallengeMigration
