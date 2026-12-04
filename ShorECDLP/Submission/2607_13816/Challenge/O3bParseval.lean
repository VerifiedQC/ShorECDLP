import ShorECDLP.Submission.«2607_13816».Challenge.O3bKernel
import ShorECDLP.Submission.«2607_13816».Challenge.B1Parseval

/-!
# B1.10b, part 5: Parseval for A3's round kernel

`o3bBranchState_sum` (`Challenge/O3bKernel.lean`) and A3's `a3BranchState_sum` have the same coefficients: on each
output `o = (bl, br, lp, rp)` the branch state is `Σ_x K(o, x) • v x` over the input words `x = (input, iL, iR)`, with
`v x` the end state of the walk (`a3KernelState`). This file proves Parseval for that kernel (`a3KernelState_parseval`):

  `Σ_o normSq (Σ_x K(o, x) • v x) = 2^-480 · Σ_x normSq (v x)`.

This is R16's argument (`Challenge/B1Parseval.lean`) on A3's layout:
- one axis (`a3InputWeight_orthogonal`): R16's induction, for any window family whose bank phases have modulus one
  (`UnitPhase`). The left axis has phase 1; the right axis has A3's offset phases (`a3RightOffset_unit`);
- the first block (`a3FirstAmp_orthogonal`): the 9-bit and 7-bit Fourier halves are each orthonormal, the offset phase
  of the right half has modulus one, and a 16-bit input is fixed by its two halves;
- `list_parseval` (R16) for the flattened kernel (`a3Kernel_orthogonal`, `a3KernelState_flat`).
-/

namespace ShorECDLP.Paper2607_13816.ChallengeMigration
open ShorECDLP Quantum ShorECDLP.Challenge ShorECDLP.Secp256k1
open Quantum.PhaseEstimation

noncomputable section

attribute [local irreducible] fourierOutcomes

/-! ## Phases of modulus one -/

private theorem o3bp_phase (θ : ℝ) :
    starRingEnd ℂ (Complex.exp (Complex.I * (θ : ℂ))) * Complex.exp (Complex.I * (θ : ℂ)) = 1 := by
  rw [← Complex.exp_conj, ← Complex.exp_add, map_mul, Complex.conj_I, Complex.conj_ofReal]
  ring_nf
  exact Complex.exp_zero

theorem offsetBitPhase_unit (t i : Nat) : starRingEnd ℂ (offsetBitPhase t i) * offsetBitPhase t i = 1 := by
  rw [offsetBitPhase_eigenvalue]
  unfold eigenvalue
  exact o3bp_phase _

theorem offsetWordPhase_unit (t : Nat) (bs : List Bool) (i : Nat) :
    starRingEnd ℂ (offsetWordPhase t bs i) * offsetWordPhase t bs i = 1 := by
  induction bs generalizing i with
  | nil => simp [offsetWordPhase]
  | cons b bs ih =>
    have h := ih (i+1)
    cases b
    · simpa [offsetWordPhase] using h
    · have hb := offsetBitPhase_unit t i
      simp only [offsetWordPhase, if_true, map_mul]
      calc starRingEnd ℂ (offsetBitPhase t i) * starRingEnd ℂ (offsetWordPhase t bs (i + 1)) *
            (offsetBitPhase t i * offsetWordPhase t bs (i + 1))
          = (starRingEnd ℂ (offsetBitPhase t i) * offsetBitPhase t i) *
            (starRingEnd ℂ (offsetWordPhase t bs (i + 1)) * offsetWordPhase t bs (i + 1)) := by ring
        _ = 1 := by rw [hb, h, mul_one]

/-- A bank-phase family of modulus one. -/
def UnitPhase {ι : Type} (phase : ι → List Bool → ℂ) : Prop :=
  ∀ w x, starRingEnd ℂ (phase w x) * phase w x = 1

theorem unitPhase_one {ι : Type} : UnitPhase (fun (_ : ι) (_ : List Bool) => (1 : ℂ)) := by
  intro w x
  simp

theorem a3RightOffset_unit : UnitPhase a3RightOffset :=
  fun k input => offsetWordPhase_unit 12 input.reverse (7 + 16 * k.val)

/-! ## One axis -/

theorem o3b_outputPaths_length {ι : Type} (ws : List ι) (lp : List (ι × List Bool)) (h : lp ∈ outputPaths ws) :
    lp.length = ws.length := by
  have hm := congrArg List.length (outputPaths_fst ws lp h).1
  simpa only [List.length_map] using hm

private theorem o3bp_sqrt_sq :
    starRingEnd ℂ ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 16) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 16 =
      ((((1:ℝ)/2) ^ 16 : ℝ) : ℂ) := by
  rw [map_pow, Complex.conj_ofReal, ← mul_pow, ← Complex.ofReal_mul, ← mul_inv,
    Real.mul_self_sqrt (by norm_num)]
  norm_num

/-- One axis of any window family with unit bank phases: the input weights of distinct input words are orthogonal
over the output paths, and each has mass `2^-(16·|ws|)` (R16's `axisInputWeight_orthogonal`). -/
theorem a3InputWeight_orthogonal {ι : Type} (phase : ι → List Bool → ℂ) (hph : UnitPhase phase) (ws : List ι) :
    ∀ (prior : List Bool) (inputs inputs' : List (List Bool)),
      inputs ∈ axisInputWords ws.length → inputs' ∈ axisInputWords ws.length →
      ((outputPaths ws).map (fun lp => starRingEnd ℂ (a3InputWeight phase lp prior inputs) *
        a3InputWeight phase lp prior inputs')).sum =
        if inputs = inputs' then ((((1:ℝ)/2) ^ (16 * ws.length) : ℝ) : ℂ) else 0 := by
  induction ws with
  | nil =>
    intro prior inputs inputs' hi hi'
    have h0 : inputs = [] := List.length_eq_zero_iff.mp ((axisInputWords_mem _ _).mp hi).1
    have h0' : inputs' = [] := List.length_eq_zero_iff.mp ((axisInputWords_mem _ _).mp hi').1
    subst h0 h0'
    simp [outputPaths, a3InputWeight]
  | cons w ws ih =>
    intro prior inputs inputs' hi hi'
    obtain ⟨hl, hb⟩ := (axisInputWords_mem _ _).mp hi
    obtain ⟨hl', hb'⟩ := (axisInputWords_mem _ _).mp hi'
    cases inputs with
    | nil => simp at hl
    | cons x xs =>
      cases inputs' with
      | nil => simp at hl'
      | cons x' xs' =>
        simp only [List.length_cons, Nat.add_right_cancel_iff] at hl hl'
        have hx : x.reverse.length = 16 := by rw [List.length_reverse]; exact hb x (by simp)
        have hx' : x'.reverse.length = 16 := by rw [List.length_reverse]; exact hb' x' (by simp)
        have hxs : xs ∈ axisInputWords ws.length :=
          (axisInputWords_mem _ _).mpr ⟨hl, fun b h => hb b (List.mem_cons_of_mem _ h)⟩
        have hxs' : xs' ∈ axisInputWords ws.length :=
          (axisInputWords_mem _ _).mpr ⟨hl', fun b h => hb' b (List.mem_cons_of_mem _ h)⟩
        -- One window's output `bits`: the later paths are summed first, at the prior `bits.reverse ++ prior`.
        have hstep : ∀ bits : List Bool,
            ((outputPaths ws).map (fun path =>
              starRingEnd ℂ (a3InputWeight phase ((w, bits) :: path) prior (x :: xs)) *
                a3InputWeight phase ((w, bits) :: path) prior (x' :: xs'))).sum =
            (starRingEnd ℂ (fourierBitAmplitude .inverse x.reverse prior bits) *
                fourierBitAmplitude .inverse x'.reverse prior bits) *
              ((starRingEnd ℂ ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 16) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 16) *
                (starRingEnd ℂ (phase w x) * phase w x') *
                (if xs = xs' then ((((1:ℝ)/2) ^ (16 * ws.length) : ℝ) : ℂ) else 0)) := by
          intro bits
          have hterm : ∀ path : List (ι × List Bool),
              starRingEnd ℂ (a3InputWeight phase ((w, bits) :: path) prior (x :: xs)) *
                  a3InputWeight phase ((w, bits) :: path) prior (x' :: xs') =
                ((starRingEnd ℂ ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 16) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 16) *
                  ((starRingEnd ℂ (fourierBitAmplitude .inverse x.reverse prior bits) *
                      fourierBitAmplitude .inverse x'.reverse prior bits) *
                    (starRingEnd ℂ (phase w x) * phase w x'))) *
                (starRingEnd ℂ (a3InputWeight phase path (bits.reverse ++ prior) xs) *
                  a3InputWeight phase path (bits.reverse ++ prior) xs') := by
            intro path
            simp only [a3InputWeight, map_mul]
            ring
          rw [List.map_congr_left (fun path _ => hterm path), List.sum_map_mul_left,
            ih (bits.reverse ++ prior) xs xs' hxs hxs']
          ring
        have hL : ((outputPaths (w :: ws)).map (fun lp =>
              starRingEnd ℂ (a3InputWeight phase lp prior (x :: xs)) * a3InputWeight phase lp prior (x' :: xs'))).sum =
            ((fourierOutcomes 16).map (fun bits => ((outputPaths ws).map (fun path =>
              starRingEnd ℂ (a3InputWeight phase ((w, bits) :: path) prior (x :: xs)) *
                a3InputWeight phase ((w, bits) :: path) prior (x' :: xs'))).sum)).sum := by
          simp only [outputPaths, List.map_flatMap, b1p_sum_flatMap, List.map_map, Function.comp_def]
        rw [hL, List.map_congr_left (fun bits _ => hstep bits), List.sum_map_mul_right,
          fourierBitAmplitude_orthogonal .inverse 16 x.reverse x'.reverse prior hx hx']
        by_cases hxe : x = x'
        · subst hxe
          by_cases hxse : xs = xs'
          · subst hxse
            rw [if_pos rfl, if_pos rfl, if_pos rfl, o3bp_sqrt_sq, hph w x, List.length_cons]
            push_cast
            ring
          · rw [if_pos rfl, if_neg hxse, if_neg (fun h => hxse (List.cons.inj h).2)]
            ring
        · rw [if_neg (fun h => hxe (List.reverse_inj.mp h)), if_neg (fun h => hxe (List.cons.inj h).1)]
          ring

/-! ## The first block -/

/-- The first block's amplitude on a 16-bit bank input `input` for the outputs `bl` (9 bits) and `br` (7 bits). -/
def a3FirstAmp (input bl br : List Bool) : ℂ :=
  fourierBitAmplitude .inverse (input.reverse.take 9) List.nil bl *
    (offsetWordPhase 12 (input.reverse.drop 9) 0 * fourierBitAmplitude .inverse (input.reverse.drop 9) List.nil br)

theorem a3FirstAmp_orthogonal (input input' : List Bool) (hi : input.length = 16) (hi' : input'.length = 16) :
    ((fourierOutcomes 9).map (fun bl => ((fourierOutcomes 7).map (fun br =>
      starRingEnd ℂ (a3FirstAmp input bl br) * a3FirstAmp input' bl br)).sum)).sum =
      if input = input' then 1 else 0 := by
  have h9 : (input.reverse.take 9).length = 9 := by simp [hi]
  have h9' : (input'.reverse.take 9).length = 9 := by simp [hi']
  have h7 : (input.reverse.drop 9).length = 7 := by simp [hi]
  have h7' : (input'.reverse.drop 9).length = 7 := by simp [hi']
  have hterm : ∀ bl br : List Bool, starRingEnd ℂ (a3FirstAmp input bl br) * a3FirstAmp input' bl br =
      (starRingEnd ℂ (fourierBitAmplitude .inverse (input.reverse.take 9) List.nil bl) *
          fourierBitAmplitude .inverse (input'.reverse.take 9) List.nil bl) *
        ((starRingEnd ℂ (offsetWordPhase 12 (input.reverse.drop 9) 0) * offsetWordPhase 12 (input'.reverse.drop 9) 0) *
          (starRingEnd ℂ (fourierBitAmplitude .inverse (input.reverse.drop 9) List.nil br) *
            fourierBitAmplitude .inverse (input'.reverse.drop 9) List.nil br)) := by
    intro bl br
    simp only [a3FirstAmp, map_mul]
    ring
  have hinner : ∀ bl : List Bool, ((fourierOutcomes 7).map (fun br =>
      starRingEnd ℂ (a3FirstAmp input bl br) * a3FirstAmp input' bl br)).sum =
      (starRingEnd ℂ (fourierBitAmplitude .inverse (input.reverse.take 9) List.nil bl) *
          fourierBitAmplitude .inverse (input'.reverse.take 9) List.nil bl) *
        ((starRingEnd ℂ (offsetWordPhase 12 (input.reverse.drop 9) 0) * offsetWordPhase 12 (input'.reverse.drop 9) 0) *
          (if input.reverse.drop 9 = input'.reverse.drop 9 then 1 else 0)) := by
    intro bl
    rw [List.map_congr_left (fun br _ => hterm bl br), List.sum_map_mul_left, List.sum_map_mul_left,
      fourierBitAmplitude_orthogonal .inverse 7 _ _ List.nil h7 h7']
  rw [List.map_congr_left (fun bl _ => hinner bl), List.sum_map_mul_right,
    fourierBitAmplitude_orthogonal .inverse 9 _ _ List.nil h9 h9']
  have hsplit : input = input' ↔ input.reverse.take 9 = input'.reverse.take 9 ∧
      input.reverse.drop 9 = input'.reverse.drop 9 := by
    constructor
    · rintro rfl
      exact ⟨rfl, rfl⟩
    · rintro ⟨ht, hd⟩
      have hr : input.reverse = input'.reverse := by
        rw [← List.take_append_drop 9 input.reverse, ← List.take_append_drop 9 input'.reverse, ht, hd]
      exact List.reverse_inj.mp hr
  by_cases he : input = input'
  · subst he
    rw [if_pos rfl, if_pos rfl, if_pos rfl, offsetWordPhase_unit]
    ring
  · rw [if_neg he]
    by_cases ht : input.reverse.take 9 = input'.reverse.take 9
    · have hd : ¬ input.reverse.drop 9 = input'.reverse.drop 9 := fun hd => he (hsplit.mpr ⟨ht, hd⟩)
      rw [if_pos ht, if_neg hd]
      ring
    · rw [if_neg ht]
      ring

/-! ## The round kernel -/

/-- The output paths `(bl, br, lp, rp)` of the A3 and O3b rounds, in the order of `o3bEntry_accepted_paths`. -/
def a3Outputs : List (List Bool × List Bool × List (A3AddWindow × List Bool) × List (Fin 13 × List Bool)) :=
  (fourierOutcomes 9).flatMap (fun bl => (fourierOutcomes 7).flatMap (fun br =>
    (outputPaths a3LeftAdditionOrder).flatMap (fun lp =>
      (outputPaths (List.finRange 13)).map (fun rp => (bl, br, lp, rp)))))

/-- The weight `K(o, x)` of A3's branch states; it does not depend on the window maps. -/
def a3Kernel (o : List Bool × List Bool × List (A3AddWindow × List Bool) × List (Fin 13 × List Bool))
    (x : List Bool × List (List Bool) × List (List Bool)) : ℂ :=
  (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 16 * a3FirstAmp x.1 o.1 o.2.1 *
    a3InputWeight (fun _ _ => 1) o.2.2.1 o.1.reverse x.2.1 * a3InputWeight a3RightOffset o.2.2.2 o.2.1.reverse x.2.2

theorem a3LeftAdditionOrder_length : a3LeftAdditionOrder.length = 16 := by
  simp [a3LeftAdditionOrder]

/-- A3's round kernel has orthogonal columns of mass `2^-480`. -/
theorem a3Kernel_orthogonal (x x' : List Bool × List (List Bool) × List (List Bool))
    (hx : x ∈ twoAxesInputs 16 13) (hx' : x' ∈ twoAxesInputs 16 13) :
    (a3Outputs.map (fun o => starRingEnd ℂ (a3Kernel o x) * a3Kernel o x')).sum =
      if x = x' then ((((1:ℝ)/2) ^ 480 : ℝ) : ℂ) else 0 := by
  obtain ⟨fi, iL, iR⟩ := x
  obtain ⟨fi', iL', iR'⟩ := x'
  obtain ⟨hfi, hiL, hiR⟩ := (twoAxesInputs_mem _ _ _).mp hx
  obtain ⟨hfi', hiL', hiR'⟩ := (twoAxesInputs_mem _ _ _).mp hx'
  have hf : fi.length = 16 := (fourierOutcomes_mem _ _).mp hfi
  have hf' : fi'.length = 16 := (fourierOutcomes_mem _ _).mp hfi'
  have hL : ∀ prior : List Bool, ((outputPaths a3LeftAdditionOrder).map (fun lp =>
      starRingEnd ℂ (a3InputWeight (fun _ _ => 1) lp prior iL) * a3InputWeight (fun _ _ => 1) lp prior iL')).sum =
        if iL = iL' then ((((1:ℝ)/2) ^ (16 * 16) : ℝ) : ℂ) else 0 := by
    intro prior
    have h := a3InputWeight_orthogonal (fun (_ : A3AddWindow) (_ : List Bool) => (1 : ℂ)) unitPhase_one
      a3LeftAdditionOrder prior iL iL' (by rw [a3LeftAdditionOrder_length]; exact hiL)
      (by rw [a3LeftAdditionOrder_length]; exact hiL')
    rwa [a3LeftAdditionOrder_length] at h
  have hR : ∀ prior : List Bool, ((outputPaths (List.finRange 13)).map (fun rp =>
      starRingEnd ℂ (a3InputWeight a3RightOffset rp prior iR) * a3InputWeight a3RightOffset rp prior iR')).sum =
        if iR = iR' then ((((1:ℝ)/2) ^ (16 * 13) : ℝ) : ℂ) else 0 := by
    intro prior
    have h := a3InputWeight_orthogonal a3RightOffset a3RightOffset_unit (List.finRange 13) prior iR iR'
      (by rw [List.length_finRange]; exact hiR) (by rw [List.length_finRange]; exact hiR')
    rwa [List.length_finRange] at h
  have hterm : ∀ (o : List Bool × List Bool × List (A3AddWindow × List Bool) × List (Fin 13 × List Bool)),
      starRingEnd ℂ (a3Kernel o (fi, iL, iR)) * a3Kernel o (fi', iL', iR') =
        ((starRingEnd ℂ ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 16) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 16) *
          (starRingEnd ℂ (a3FirstAmp fi o.1 o.2.1) * a3FirstAmp fi' o.1 o.2.1)) *
        ((starRingEnd ℂ (a3InputWeight (fun _ _ => 1) o.2.2.1 o.1.reverse iL) *
            a3InputWeight (fun _ _ => 1) o.2.2.1 o.1.reverse iL') *
          (starRingEnd ℂ (a3InputWeight a3RightOffset o.2.2.2 o.2.1.reverse iR) *
            a3InputWeight a3RightOffset o.2.2.2 o.2.1.reverse iR')) := by
    intro o
    simp only [a3Kernel, map_mul]
    ring
  have hsum : (a3Outputs.map (fun o => starRingEnd ℂ (a3Kernel o (fi, iL, iR)) * a3Kernel o (fi', iL', iR'))).sum =
      (starRingEnd ℂ ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 16) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 16) *
        ((fourierOutcomes 9).map (fun bl => ((fourierOutcomes 7).map (fun br =>
          starRingEnd ℂ (a3FirstAmp fi bl br) * a3FirstAmp fi' bl br)).sum)).sum *
        ((if iL = iL' then ((((1:ℝ)/2) ^ (16 * 16) : ℝ) : ℂ) else 0) *
          (if iR = iR' then ((((1:ℝ)/2) ^ (16 * 13) : ℝ) : ℂ) else 0)) := by
    rw [List.map_congr_left (fun o _ => hterm o)]
    simp only [a3Outputs, List.map_flatMap, b1p_sum_flatMap, List.map_map, Function.comp_def,
      List.sum_map_mul_left, hR, List.sum_map_mul_right, hL]
  rw [hsum, a3FirstAmp_orthogonal fi fi' hf hf', o3bp_sqrt_sq]
  by_cases h1 : fi = fi'
  · by_cases h2 : iL = iL'
    · by_cases h3 : iR = iR'
      · subst h1 h2 h3
        simp only [if_true]
        push_cast
        simp only [mul_one, ← pow_add]
      · simp [h3]
    · simp [h2]
  · simp [h1]

/-- A3's round kernel applied to a family of states indexed by the input words: the shape of
`a3BranchState_sum` and `o3bBranchState_sum`. -/
def a3KernelState (bl br : List Bool) (lp : List (A3AddWindow × List Bool)) (rp : List (Fin 13 × List Bool))
    (v : List Bool → List (List Bool) → List (List Bool) → State) : State :=
  (((((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) ^ 16) •
    ((fourierOutcomes 16).map (fun input =>
      (fourierBitAmplitude .inverse (input.reverse.take 9) List.nil bl *
        (offsetWordPhase 12 (input.reverse.drop 9) 0 *
          fourierBitAmplitude .inverse (input.reverse.drop 9) List.nil br)) •
      ((axisInputWords lp.length).map (fun iL =>
        a3InputWeight (fun _ _ => 1) lp bl.reverse iL •
          ((axisInputWords rp.length).map (fun iR =>
            a3InputWeight a3RightOffset rp br.reverse iR • v input iL iR)).sum)).sum)).sum

theorem a3KernelState_flat (bl br : List Bool) (lp : List (A3AddWindow × List Bool))
    (rp : List (Fin 13 × List Bool)) (v : List Bool → List (List Bool) → List (List Bool) → State) :
    a3KernelState bl br lp rp v =
      ((twoAxesInputs lp.length rp.length).map (fun x =>
        a3Kernel (bl, br, lp, rp) x • v x.1 x.2.1 x.2.2)).sum := by
  simp only [a3KernelState, twoAxesInputs, a3Kernel, a3FirstAmp, List.map_flatMap, b1p_sum_flatMap,
    List.map_map, Function.comp_def, List.smul_sum, smul_smul, mul_assoc]

/-- **Parseval for A3's round kernel**: summed over every output, the squared norm of the kernel applied to `v` is
`2^-480` times the total squared norm of `v`. -/
theorem a3KernelState_parseval (v : List Bool → List (List Bool) → List (List Bool) → State) :
    ((fourierOutcomes 9).map (fun bl => ((fourierOutcomes 7).map (fun br =>
      ((outputPaths a3LeftAdditionOrder).map (fun lp =>
        ((outputPaths (List.finRange 13)).map (fun rp =>
          normSq (a3KernelState bl br lp rp v))).sum)).sum)).sum)).sum =
      ((1:ℝ)/2) ^ 480 *
        ((fourierOutcomes 16).map (fun input =>
          ((axisInputWords 16).map (fun iL =>
            ((axisInputWords 13).map (fun iR => normSq (v input iL iR))).sum)).sum)).sum := by
  have hl : ((fourierOutcomes 9).map (fun bl => ((fourierOutcomes 7).map (fun br =>
      ((outputPaths a3LeftAdditionOrder).map (fun lp =>
        ((outputPaths (List.finRange 13)).map (fun rp =>
          normSq (a3KernelState bl br lp rp v))).sum)).sum)).sum)).sum =
      (a3Outputs.map (fun o => normSq (((twoAxesInputs 16 13).map
        (fun x => a3Kernel o x • v x.1 x.2.1 x.2.2)).sum))).sum := by
    simp only [a3Outputs, List.map_flatMap, b1p_sum_flatMap, List.map_map, Function.comp_def]
    apply congrArg List.sum
    apply List.map_congr_left
    intro bl _
    apply congrArg List.sum
    apply List.map_congr_left
    intro br _
    apply congrArg List.sum
    apply List.map_congr_left
    intro lp hlp
    apply congrArg List.sum
    apply List.map_congr_left
    intro rp hrp
    rw [a3KernelState_flat, o3b_outputPaths_length _ _ hlp, o3b_outputPaths_length _ _ hrp,
      a3LeftAdditionOrder_length, List.length_finRange]
  have hr : ((fourierOutcomes 16).map (fun input =>
      ((axisInputWords 16).map (fun iL =>
        ((axisInputWords 13).map (fun iR => normSq (v input iL iR))).sum)).sum)).sum =
      ((twoAxesInputs 16 13).map (fun x => normSq (v x.1 x.2.1 x.2.2))).sum := by
    simp only [twoAxesInputs, List.map_flatMap, b1p_sum_flatMap, List.map_map, Function.comp_def]
  rw [hl, hr]
  exact list_parseval _ _ (twoAxesInputs_nodup _ _) a3Kernel _
    (fun x hx x' hx' => a3Kernel_orthogonal x x' hx hx') _

end
end ShorECDLP.Paper2607_13816.ChallengeMigration
