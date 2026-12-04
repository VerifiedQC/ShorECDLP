import ShorECDLP.Submission.«2607_13816».Challenge.A3Endpoint
import ShorECDLP.Submission.«2607_13816».Challenge.A3CharacterMass
import ShorECDLP.Submission.«2607_13816».OrderFinding.OffsetPair

/-!
# A3.3d, part 9: the ideal branch state and its Born mass

For fixed Fourier outputs, the ideal branch state of the A3 round (`a3BranchState`) is one coherent sum over the
bank inputs of all 30 windows (`a3BranchState_sum`). Its coefficients combine into the full 265-bit and 215-bit
Fourier kernels, with the right offset phase `e^{2πi·φ₂·b}` (`a3Weight_kernel`), and its end point is
`(a + d·b + c) • G` (`Challenge/A3Endpoint.lean`). Regrouping the inputs as the two register values
(`a3_inputs_regroup`) gives exactly the double sum of `offset_point_character_mass`, so

    normSq (a3BranchState Q bl br lp rp) = offsetPairMass order 265 215 d a3RightPhase (yL, yR)

with `yL` (`yR`) the 265 left (215 right) output bits (`a3BranchState_mass`).
-/

namespace ShorECDLP.Paper2607_13816.ChallengeMigration
open ShorECDLP Quantum ShorECDLP.Challenge ShorECDLP.Secp256k1
open Quantum.PhaseEstimation Quantum.OrderFinding

noncomputable section

attribute [local irreducible] fourierOutcomes a3FirstLookupProgram coordinateProgram yNegateProgram
  signedLookupCoordinateProgram batchedEndpointProgram batchedResetWires measureResetWithCorrection

/-! ## Regrouping list sums -/

theorem a3_flatMap_sum {A B : Type} [AddCommMonoid B] (xs : List A) (f : A → List B) :
    (xs.flatMap f).sum = (xs.map (fun x => (f x).sum)).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [List.flatMap_cons, ih]

theorem sum_outcomes_reverse {M : Type} [AddCommMonoid M] (n : Nat) (f : List Bool → M) :
    ((fourierOutcomes n).map f).sum = ((fourierOutcomes n).map (fun w => f w.reverse)).sum := by
  have h := ((fourierOutcomes_reverse_perm n).map f).sum_eq
  simpa only [List.map_map, Function.comp_def] using h.symm

theorem sum_outcomes_append {M : Type} [AddCommMonoid M] (n m : Nat) (f : List Bool → M) :
    ((fourierOutcomes (n + m)).map f).sum =
      ((fourierOutcomes n).map (fun u => ((fourierOutcomes m).map (fun v => f (u ++ v))).sum)).sum := by
  rw [fourierOutcomes_append, List.map_flatMap, a3_flatMap_sum]
  simp only [List.map_map, Function.comp_def]

theorem list_sum_comm {α β M : Type} [AddCommMonoid M] (xs : List α) (ys : List β) (f : α → β → M) :
    (xs.map (fun x => (ys.map (fun y => f x y)).sum)).sum =
      (ys.map (fun y => (xs.map (fun x => f x y)).sum)).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih, ← List.sum_map_add]

theorem sum_axisInputWords_flat {M : Type} [AddCommMonoid M] (k : Nat) (f : List Bool → M) :
    ((axisInputWords k).map (fun i => f (i.map List.reverse).flatten)).sum =
      ((fourierOutcomes (16 * k)).map f).sum := by
  have h := ((axisInputWords_msb_perm k).map f).sum_eq
  simpa only [List.map_map, Function.comp_def] using h

/-- The bank inputs of the 30 windows regroup as the two register values, MSB first: the first block's
16 inputs split as 9 left and 7 right bits. -/
theorem a3_inputs_regroup {M : Type} [AddCommMonoid M] (f : List Bool → List Bool → M) :
    ((fourierOutcomes 16).map (fun input =>
      ((axisInputWords 16).map (fun iL =>
        ((axisInputWords 13).map (fun iR =>
          f (input.reverse.take 9 ++ (iL.map List.reverse).flatten)
            (input.reverse.drop 9 ++ (iR.map List.reverse).flatten))).sum)).sum)).sum =
      ((fourierOutcomes 265).map (fun xL => ((fourierOutcomes 215).map (fun xR => f xL xR)).sum)).sum := by
  rw [sum_outcomes_reverse 16, show (16:Nat) = 9 + 7 from rfl, sum_outcomes_append 9 7]
  have hu (u v : List Bool) (hu : u ∈ fourierOutcomes 9) :
      (u ++ v).reverse.reverse.take 9 = u ∧ (u ++ v).reverse.reverse.drop 9 = v := by
    have hl := (fourierOutcomes_mem 9 u).mp hu
    rw [List.reverse_reverse]
    exact ⟨by simp [List.take_left' hl], by simp [List.drop_left' hl]⟩
  have h1 : ((fourierOutcomes 9).map (fun u => ((fourierOutcomes 7).map (fun v =>
      ((axisInputWords 16).map (fun iL => ((axisInputWords 13).map (fun iR =>
        f ((u ++ v).reverse.reverse.take 9 ++ (iL.map List.reverse).flatten)
          ((u ++ v).reverse.reverse.drop 9 ++ (iR.map List.reverse).flatten))).sum)).sum)).sum)).sum =
      ((fourierOutcomes 9).map (fun u => ((axisInputWords 16).map (fun iL =>
        ((fourierOutcomes 7).map (fun v => ((axisInputWords 13).map (fun iR =>
          f (u ++ (iL.map List.reverse).flatten) (v ++ (iR.map List.reverse).flatten))).sum)).sum)).sum)).sum := by
    apply congrArg List.sum
    apply List.map_congr_left
    intro u hu'
    rw [list_sum_comm]
    apply congrArg List.sum
    apply List.map_congr_left
    intro iL _
    apply congrArg List.sum
    apply List.map_congr_left
    intro v _
    rw [(hu u v hu').1, (hu u v hu').2]
  rw [h1]
  have hR (u : List Bool) (iL : List (List Bool)) :
      ((fourierOutcomes 7).map (fun v => ((axisInputWords 13).map (fun iR =>
        f (u ++ (iL.map List.reverse).flatten) (v ++ (iR.map List.reverse).flatten))).sum)).sum =
      ((fourierOutcomes 215).map (fun xR => f (u ++ (iL.map List.reverse).flatten) xR)).sum := by
    rw [show (215:Nat) = 7 + 16 * 13 from rfl, sum_outcomes_append 7 (16 * 13)]
    apply congrArg List.sum
    apply List.map_congr_left
    intro v _
    exact sum_axisInputWords_flat 13 (fun x => f (u ++ (iL.map List.reverse).flatten) (v ++ x))
  simp only [hR]
  rw [show (265:Nat) = 9 + 16 * 16 from rfl, sum_outcomes_append 9 (16 * 16)]
  apply congrArg List.sum
  apply List.map_congr_left
  intro u _
  exact sum_axisInputWords_flat 16 (fun x => ((fourierOutcomes 215).map (fun xR => f (u ++ x) xR)).sum)

/-! ## The right offset phases along a path -/

theorem offset_path_prod (rp : List (Fin 13 × List Bool)) (j : Nat)
    (hrp : rp.map (fun p => p.1.val) = List.range' j rp.length) (iR : List (List Bool))
    (hl : iR.length = rp.length) (hb : ∀ i ∈ iR, i.length = 16) :
    ((rp.zip iR).map (fun p => a3RightOffset p.1.1 p.2)).prod =
      offsetWordPhase 12 (iR.map List.reverse).flatten (7 + 16 * j) := by
  induction rp generalizing j iR with
  | nil =>
    have he : iR = [] := List.length_eq_zero_iff.mp (by simpa using hl)
    subst he
    simp [offsetWordPhase]
  | cons p rp ih =>
    cases iR with
    | nil => simp at hl
    | cons i is =>
      simp only [List.map_cons, List.length_cons, List.range'_succ, List.cons.injEq] at hrp
      rw [List.zip_cons_cons, List.map_cons, List.prod_cons,
        ih (j+1) hrp.2 is (by simpa using hl) (fun x hx => hb x (List.mem_cons_of_mem i hx)),
        List.map_cons, List.flatten_cons, offsetWordPhase_append, a3RightOffset, hrp.1, List.length_reverse,
        hb i (by simp), show 7 + 16 * (j + 1) = 7 + 16 * j + 16 by ring]

/-! ## The branch state as one sum over bank inputs -/

theorem a3BranchState_sum (Q : Point) (hQ : order • Q = 0) (hn : Q ≠ 0) (bl br : List Bool)
    (lp : List (A3AddWindow × List Bool)) (rp : List (Fin 13 × List Bool))
    (hlp : ∀ p ∈ lp, p.1 ∈ a3LeftAdditionOrder) (hrp : ∀ p ∈ rp, p.1 ∈ List.finRange 13) :
    a3BranchState Q bl br lp rp =
      (((((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) ^ 16) •
        ((fourierOutcomes 16).map (fun input =>
          (fourierBitAmplitude .inverse (input.reverse.take 9) List.nil bl *
            (offsetWordPhase 12 (input.reverse.drop 9) 0 *
              fourierBitAmplitude .inverse (input.reverse.drop 9) List.nil br)) •
          ((axisInputWords lp.length).map (fun iL =>
            a3InputWeight (fun _ _ => 1) lp bl.reverse iL •
              ((axisInputWords rp.length).map (fun iR =>
                a3InputWeight a3RightOffset rp br.reverse iR •
                  ket (pointWrite (a3InputEnd (a3RightDigit Q) rp iR
                    (a3InputEnd (a3LeftDigit Q) lp iL (a3FirstTable Q (boolWordToNat input)))) a3BaseState))).sum)).sum)).sum := by
  unfold a3BranchState a3FirstState
  rw [a3First_branch_sum Q bl br a3BaseState a3BaseState_clean]
  have hL := axisBranch_point (a3LeftIdeal Q) (a3LeftDigit Q) (fun _ _ => 1) a3BaseState a3LeftAdditionOrder
    (a3Left_pointSum Q hQ hn a3BaseState a3BaseState_input a3BaseState_clean _) lp hlp
  have hR := axisBranch_point (a3RightIdeal Q) (a3RightDigit Q) a3RightOffset a3BaseState (List.finRange 13)
    (a3Right_pointSum Q hQ hn a3BaseState a3BaseState_input a3BaseState_clean _) rp hrp
  simp only [map_smul, map_list_sum, List.map_map, Function.comp_def, hL, hR, a3PointKernel_inputs]

/-! ## The coefficient: the two full kernels and the offset -/

theorem a3Weight_kernel (bl br : List Bool) (hbl : bl.length = 9) (hbr : br.length = 7)
    (lp : List (A3AddWindow × List Bool)) (rp : List (Fin 13 × List Bool))
    (hlpf : lp.map Prod.fst = a3LeftAdditionOrder) (hlp2 : ∀ q ∈ lp, q.2.length = 16)
    (hrpf : rp.map Prod.fst = List.finRange 13) (hrp2 : ∀ q ∈ rp, q.2.length = 16)
    (input : List Bool) (hi : input.length = 16) (iL iR : List (List Bool))
    (hlL : iL.length = lp.length) (hlR : iR.length = rp.length)
    (hbL : ∀ i ∈ iL, i.length = 16) (hbR : ∀ i ∈ iR, i.length = 16) :
    (((((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) ^ 16) *
        ((fourierBitAmplitude .inverse (input.reverse.take 9) List.nil bl *
          (offsetWordPhase 12 (input.reverse.drop 9) 0 *
            fourierBitAmplitude .inverse (input.reverse.drop 9) List.nil br)) *
        (a3InputWeight (fun _ _ => 1) lp bl.reverse iL * a3InputWeight a3RightOffset rp br.reverse iR)) =
      ((((((Real.sqrt 2)⁻¹:ℝ):ℂ)^265) * ((((Real.sqrt 2)⁻¹:ℝ):ℂ)^215)) * (((((Real.sqrt 2)⁻¹:ℝ):ℂ)^265) * ((((Real.sqrt 2)⁻¹:ℝ):ℂ)^215))) *
        (dyadicFourierKernel .inverse 265 (fourierWordMSB (input.reverse.take 9 ++ (iL.map List.reverse).flatten))
            (fourierWordLSB (bl ++ (lp.map Prod.snd).flatten)) *
          (dyadicFourierKernel .inverse 215
              (fourierWordMSB (input.reverse.drop 9 ++ (iR.map List.reverse).flatten))
              (fourierWordLSB (br ++ (rp.map Prod.snd).flatten)) *
            eigenvalue (a3RightPhase *
              (fourierWordMSB (input.reverse.drop 9 ++ (iR.map List.reverse).flatten) : ℝ)))) := by
  set x : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) with hx
  have hlpl : lp.length = 16 := by rw [← List.length_map, hlpf]; simp [a3LeftAdditionOrder]
  have hrpl : rp.length = 13 := by rw [← List.length_map, hrpf]; simp
  have ht9 : (input.reverse.take 9).length = 9 := by simp [hi]
  have hd7 : (input.reverse.drop 9).length = 7 := by simp [hi]
  have hfl (is : List (List Bool)) (hb : ∀ i ∈ is, i.length = 16) (n : Nat) (hn : is.length = n) :
      (is.map List.reverse).flatten.length = 16 * n := by
    rw [fixed_windows_flatten_length 16 _ (fun j hj => by
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hj
      simpa only [List.length_reverse] using hb y hy), List.length_map, hn]
  rw [a3InputWeight_amplitude _ lp _ iL hlL, a3InputWeight_amplitude _ rp _ iR hlR]
  have hone : ((lp.zip iL).map (fun p => (fun (_ : A3AddWindow) (_ : List Bool) => (1:ℂ)) p.1.1 p.2)).prod = 1 := by
    simp
  have hrange : rp.map (fun p => p.1.val) = List.range' 0 rp.length := by
    rw [show (fun p : Fin 13 × List Bool => p.1.val) = (fun k : Fin 13 => k.val) ∘ Prod.fst from rfl,
      ← List.map_map, hrpf, List.map_coe_finRange_eq_range, hrpl, List.range_eq_range']
  rw [hone, offset_path_prod rp 0 hrange iR hlR hbR, Nat.mul_zero, Nat.add_zero]
  -- the two cross-window amplitudes
  have hpairs (ws : Type) (path : List (ws × List Bool)) (is : List (List Bool)) (hl : is.length = path.length)
      (h2 : ∀ q ∈ path, q.2.length = 16) (hb : ∀ i ∈ is, i.length = 16) :
      (((path.zip is).map (fun p => (p.2.reverse, p.1.2))).map Prod.fst) = is.map List.reverse ∧
      (((path.zip is).map (fun p => (p.2.reverse, p.1.2))).map Prod.snd) = path.map Prod.snd ∧
      ∀ w ∈ (path.zip is).map (fun p => (p.2.reverse, p.1.2)), w.2.length = w.1.length := by
    refine ⟨?_, ?_, ?_⟩
    · rw [List.map_map, show (Prod.fst ∘ fun p : (ws × List Bool) × List Bool => (p.2.reverse, p.1.2)) =
        List.reverse ∘ Prod.snd from rfl, ← List.map_map, List.map_snd_zip (by omega)]
    · rw [List.map_map, show (Prod.snd ∘ fun p : (ws × List Bool) × List Bool => (p.2.reverse, p.1.2)) =
        Prod.snd ∘ Prod.fst from rfl, ← List.map_map, List.map_fst_zip (by omega)]
    · intro w hw
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hw
      have hz := List.of_mem_zip hp
      simp only [List.length_reverse, h2 p.1 hz.1, hb p.2 hz.2]
  obtain ⟨hLf, hLs, hLl⟩ := hpairs A3AddWindow lp iL hlL hlp2 hbL
  obtain ⟨hRf, hRs, hRl⟩ := hpairs (Fin 13) rp iR hlR hrp2 hbR
  have hAL : fourierBitAmplitude .inverse (input.reverse.take 9) List.nil bl *
      windowFourierAmplitude .inverse ((lp.zip iL).map (fun p => (p.2.reverse, p.1.2))) bl.reverse =
      x ^ 265 * dyadicFourierKernel .inverse 265
        (fourierWordMSB (input.reverse.take 9 ++ (iL.map List.reverse).flatten))
        (fourierWordLSB (bl ++ (lp.map Prod.snd).flatten)) := by
    have h := windowFourierAmplitude_kernel .inverse
      ((input.reverse.take 9, bl) :: (lp.zip iL).map (fun p => (p.2.reverse, p.1.2)))
      (by
        intro w hw
        rcases List.mem_cons.mp hw with rfl | hw
        · simp [ht9, hbl]
        · exact hLl w hw)
    simp only [List.map_cons, List.flatten_cons, hLf, hLs, windowFourierAmplitude, List.append_nil] at h
    rw [h, List.length_append, ht9, hfl iL hbL 16 (hlL.trans hlpl)]
  have hAR : fourierBitAmplitude .inverse (input.reverse.drop 9) List.nil br *
      windowFourierAmplitude .inverse ((rp.zip iR).map (fun p => (p.2.reverse, p.1.2))) br.reverse =
      x ^ 215 * dyadicFourierKernel .inverse 215
        (fourierWordMSB (input.reverse.drop 9 ++ (iR.map List.reverse).flatten))
        (fourierWordLSB (br ++ (rp.map Prod.snd).flatten)) := by
    have h := windowFourierAmplitude_kernel .inverse
      ((input.reverse.drop 9, br) :: (rp.zip iR).map (fun p => (p.2.reverse, p.1.2)))
      (by
        intro w hw
        rcases List.mem_cons.mp hw with rfl | hw
        · simp [hd7, hbr]
        · exact hRl w hw)
    simp only [List.map_cons, List.flatten_cons, hRf, hRs, windowFourierAmplitude, List.append_nil] at h
    rw [h, List.length_append, hd7, hfl iR hbR 13 (hlR.trans hrpl)]
  have hoff : offsetWordPhase 12 (input.reverse.drop 9) 0 * offsetWordPhase 12 (iR.map List.reverse).flatten 7 =
      eigenvalue (a3RightPhase * (fourierWordMSB (input.reverse.drop 9 ++ (iR.map List.reverse).flatten) : ℝ)) := by
    rw [← a3RightPhase_eigenvalue _ (by rw [List.length_append, hd7, hfl iR hbR 13 (hlR.trans hrpl)]),
      offsetWordPhase_append, hd7]
  rw [hlpl, hrpl]
  calc _ = x ^ 16 * x ^ (16 * 16) * x ^ (16 * 13) *
        (fourierBitAmplitude .inverse (input.reverse.take 9) List.nil bl *
          windowFourierAmplitude .inverse ((lp.zip iL).map (fun p => (p.2.reverse, p.1.2))) bl.reverse) *
        (fourierBitAmplitude .inverse (input.reverse.drop 9) List.nil br *
          windowFourierAmplitude .inverse ((rp.zip iR).map (fun p => (p.2.reverse, p.1.2))) br.reverse) *
        (offsetWordPhase 12 (input.reverse.drop 9) 0 * offsetWordPhase 12 (iR.map List.reverse).flatten 7) := by
        ring
    _ = _ := by
      rw [hAL, hAR, hoff]
      ring

/-! ## The Born mass of a branch -/

/-- The summand after regrouping: register values `xL`, `xR` (MSB first) for the output words `yL`, `yR`. -/
noncomputable def a3Summand (d c : Nat) (yL yR : List Bool) (xL xR : List Bool) : State :=
  (((((((Real.sqrt 2)⁻¹:ℝ):ℂ)^265) * ((((Real.sqrt 2)⁻¹:ℝ):ℂ)^215)) * (((((Real.sqrt 2)⁻¹:ℝ):ℂ)^265) * ((((Real.sqrt 2)⁻¹:ℝ):ℂ)^215))) * (dyadicFourierKernel .inverse 265 (fourierWordMSB xL) (fourierWordLSB yL) *
      (dyadicFourierKernel .inverse 215 (fourierWordMSB xR) (fourierWordLSB yR) *
        eigenvalue (a3RightPhase * (fourierWordMSB xR : ℝ))))) •
    ket (pointWrite ((fourierWordMSB xL + d * fourierWordMSB xR + c) • G) a3BaseState)

/-- The Born mass of the ideal branch state is the offset pair law at the branch's two output words. -/
theorem a3BranchState_mass (Q : Point) (d : Nat) (hn : Q ≠ 0) (hd : Q = d • G)
    (bl br : List Bool) (hbl : bl ∈ fourierOutcomes 9) (hbr : br ∈ fourierOutcomes 7)
    (lp : List (A3AddWindow × List Bool)) (hlp : lp ∈ outputPaths a3LeftAdditionOrder)
    (rp : List (Fin 13 × List Bool)) (hrp : rp ∈ outputPaths (List.finRange 13))
    (hyL : fourierWordLSB (bl ++ (lp.map Prod.snd).flatten) < 2^265)
    (hyR : fourierWordLSB (br ++ (rp.map Prod.snd).flatten) < 2^215) :
    normSq (a3BranchState Q bl br lp rp) =
      offsetPairMass order 265 215 d a3RightPhase (⟨_, hyL⟩, ⟨_, hyR⟩) := by
  have hQ : order • Q = 0 := by rw [hd, smul_comm, generator_nsmul_eq_zero, nsmul_zero]
  obtain ⟨hlpf, hlp2⟩ := outputPaths_fst _ lp hlp
  obtain ⟨hrpf, hrp2⟩ := outputPaths_fst _ rp hrp
  have hlpl : lp.length = 16 := by rw [← List.length_map, hlpf]; simp [a3LeftAdditionOrder]
  have hrpl : rp.length = 13 := by rw [← List.length_map, hrpf]; simp
  have hbl' : bl.length = 9 := (fourierOutcomes_mem 9 bl).mp hbl
  have hbr' : br.length = 7 := (fourierOutcomes_mem 7 br).mp hbr
  have hlpm : ∀ p ∈ lp, p.1 ∈ a3LeftAdditionOrder := fun p hp => hlpf ▸ List.mem_map_of_mem hp
  have hrpm : ∀ p ∈ rp, p.1 ∈ List.finRange 13 := fun p hp => List.mem_finRange _
  obtain ⟨c, hc⟩ := a3_translation_exists Q d hd
  set yL := bl ++ (lp.map Prod.snd).flatten with hyLdef
  set yR := br ++ (rp.map Prod.snd).flatten with hyRdef
  have hsum : a3BranchState Q bl br lp rp =
      ((fourierOutcomes 265).map (fun xL => ((fourierOutcomes 215).map (fun xR =>
        a3Summand d c yL yR xL xR)).sum)).sum := by
    rw [a3BranchState_sum Q hQ hn bl br lp rp hlpm hrpm, hlpl, hrpl, ← a3_inputs_regroup]
    simp only [List.smul_sum, List.map_map, Function.comp_def, smul_smul]
    apply congrArg List.sum
    apply List.map_congr_left
    intro input hi
    have hi' : input.length = 16 := (fourierOutcomes_mem 16 input).mp hi
    apply congrArg List.sum
    apply List.map_congr_left
    intro iL hiL
    have hiL' := (axisInputWords_mem 16 iL).mp hiL
    apply congrArg List.sum
    apply List.map_congr_left
    intro iR hiR
    have hiR' := (axisInputWords_mem 13 iR).mp hiR
    rw [a3Weight_kernel bl br hbl' hbr' lp rp hlpf hlp2 hrpf hrp2 input hi' iL iR
        (hiL'.1.trans hlpl.symm) (hiR'.1.trans hrpl.symm) hiL'.2 hiR'.2,
      a3_endpoint Q hQ input hi' lp rp hlpf hrpf iL iR (hiL'.1.trans hlpl.symm) (hiR'.1.trans hrpl.symm)
        hiL'.2 hiR'.2, hc]
    rfl
  rw [hsum, sum_outcomes_reverse 265]
  have hinner (xL : List Bool) : ((fourierOutcomes 215).map (fun xR => a3Summand d c yL yR xL xR)).sum =
      ((fourierOutcomes 215).map (fun b => a3Summand d c yL yR xL b.reverse)).sum :=
    sum_outcomes_reverse 215 _
  simp only [hinner]
  simp only [a3Summand, fourierWordMSB_reverse]
  have hpull (f g : List Bool → List Bool → State) (k : ℂ) (hfg : ∀ a b, f a b = k • g a b) :
      ((fourierOutcomes 265).map (fun a => ((fourierOutcomes 215).map (fun b => f a b)).sum)).sum =
        k • ((fourierOutcomes 265).map (fun a => ((fourierOutcomes 215).map (fun b => g a b)).sum)).sum := by
    simp only [hfg]
    rw [List.smul_sum, List.map_map]
    apply congrArg List.sum
    apply List.map_congr_left
    intro a _
    rw [Function.comp_apply, List.smul_sum, List.map_map]
    rfl
  rw [hpull _ (fun a b => (dyadicFourierKernel .inverse 265 (boolWordToNat a) (fourierWordLSB yL) *
      (dyadicFourierKernel .inverse 215 (boolWordToNat b) (fourierWordLSB yR) *
        eigenvalue (a3RightPhase * (boolWordToNat b : ℝ)))) •
      ket (pointWrite ((boolWordToNat a + d * boolWordToNat b + c) • G) a3BaseState)) ((((((Real.sqrt 2)⁻¹:ℝ):ℂ)^265) * ((((Real.sqrt 2)⁻¹:ℝ):ℂ)^215)) * (((((Real.sqrt 2)⁻¹:ℝ):ℂ)^265) * ((((Real.sqrt 2)⁻¹:ℝ):ℂ)^215)))
      (fun a b => by rw [smul_smul])]
  letI : Fact (Nat.Prime order) := ⟨order_prime⟩
  have horder : addOrderOf G = order := addOrderOf_eq_prime generator_nsmul_eq_zero G_ne_zero
  have hlenL : yL.length = 265 := by
    rw [hyLdef, List.length_append, hbl', fixed_windows_flatten_length 16 _ (fun b hb => by
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hb
      exact hlp2 q hq), List.length_map, hlpl]
  have hlenR : yR.length = 215 := by
    rw [hyRdef, List.length_append, hbr', fixed_windows_flatten_length 16 _ (fun b hb => by
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hb
      exact hrp2 q hq), List.length_map, hrpl]
  have h := offset_point_character_mass order_prime G horder a3BaseState 265 215 d c a3RightPhase yL yR
    hlenL hlenR (⟨_, hyL⟩, ⟨_, hyR⟩) rfl rfl
  exact h

end
end ShorECDLP.Paper2607_13816.ChallengeMigration
