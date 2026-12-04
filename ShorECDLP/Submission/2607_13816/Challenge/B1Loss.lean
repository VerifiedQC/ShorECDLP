import ShorECDLP.Submission.«2607_13816».Challenge.B1Count
import ShorECDLP.Submission.«2607_13816».Challenge.B1Young
import ShorECDLP.Submission.«2607_13816».Challenge.AveragedRoundsSix

/-!
# B1.7: B1's round against R0's round (B1-design §6)

B1.5 (`B1Round.lean`, R20) compares B1's deferred round states `B_o` with the exact reference `E_o`,
which is B1's Q-free first load followed by R0's exact additions. B1.1 (`B1Count.lean`, R21) makes the
loss unconditional: `Σ_o normSq (B_o − E_o) ≤ 2^-236`. This file relates `E_o` to R0's own round and
finishes the comparison.

- **R0's round in the same form.** Under R0's fixed positions, R0's accepted mass is
  `Σ_o [accept o] · normSq R0_o` with `R0_o = twoAxesBasisState (actualFirstWindowState Q) (actualBatchedWindowState Q) o s₀`
  (`actualRoundSource_basis_mass`, from R0's `actualRoundSource_fixedPair_mass` and R9's
  `selectedSourceTwoAxes_mass_of_generic`, `actualSourcesTwoAxes_basis_mass`).
- **The first-table translation** (§6.3). R0's first point is B1's plus R0's table constant
  `A = axisWindowOffset G 16 + axisWindowOffset Q 13` (`actual_first_mapStep`). The exact walk commutes
  with the shift (`axisInputEnd_add`), so on every well-formed input word R0's end state is B1's
  shifted by `A` (`pointShift_walk`). `pointShift A s` is injective on basis states (`pointShift_injective`),
  so `R0_o` is a relabelling of `E_o` (`twoAxesBasisState_actual_eq_shift`) and
  `normSq R0_o = normSq E_o` for every output path (`normSq_twoAxesBasisState_actual`).
- **Young** (B1.2's `list_sum3_young_ite_of_le`, R22) with `t = 2^-118`, using R0's accepted mass ≤ 1
  (`actualRoundSource_total`): `b1Round_mass_ge`, B1's accepted mass ≥ R0's − 2^-100 for every acceptance predicate.
- **R0's round bounds transferred**: `b1Round_success_sextic` (273/500 − 2^-100, R5's),
  `b1Round_success_avg` (1129/2500 − 2^-100, R4's), `b1Round_success` (163/1000 − 2^-100, R3's).
-/

namespace ShorECDLP.Paper2607_13816.ChallengeMigration
open Quantum ShorECDLP.Challenge Secp256k1

noncomputable section

attribute [local irreducible] fourierOutcomes axisInputWords streamAddress

/-! ## 1. R0's round in the deferred basis-state form -/

/-- **R0's round accepted mass** under its fixed positions is `Σ_o [accept o] · normSq R0_o`, with
`R0_o = twoAxesBasisState (actualFirstWindowState Q) (actualBatchedWindowState Q) o s₀` (R9's chain
for R0's own sources, and R0's terminal is mass-neutral). -/
theorem actualRoundSource_basis_mass (Q : Point) (hQ : order • Q = 0) (hn : Q ≠ 0)
    (accept : Nat → Nat → Bool) :
    Instrument.bornMass ((actualRoundSource Q).run.filter
      (fun b => actualRoundFixedAccept accept b.history)) (ket zeroBasisState) =
      ((fourierOutcomes 16).map (fun firstOut =>
        ((windowOutputPaths leftOddIndices).map (fun lp =>
          ((windowOutputPaths rightOddIndices).map (fun rp =>
            if accept (fourierWordLSB ((lp.map Prod.snd).flatten.reverse ++ firstOut.reverse).reverse)
                (fourierWordLSB ((rp.map Prod.snd).flatten.reverse).reverse) then
              normSq (twoAxesBasisState (actualFirstWindowState Q) (actualBatchedWindowState Q)
                firstOut lp rp (zeroBasisState[836 ↦ true]))
            else 0)).sum)).sum)).sum := by
  rw [actualRoundSource_fixedPair_mass Q hQ hn accept,
    ← selectedSourceTwoAxes_mass_of_generic Q hQ hn (actualFirstSource Q)
      (actualFirstSource_coherent_input Q hQ) (actualOddSource Q) leftOddIndices rightOddIndices
      (fun w _ => actualOddSource_coherent Q hQ hn w) _ _
      (supportedOn_ket _ _ firstWindowInput_start),
    actualSourcesTwoAxes_basis_mass Q hQ hn leftOddIndices rightOddIndices _]
  apply congrArg List.sum
  apply List.map_congr_left
  intro firstOut _
  apply congrArg List.sum
  apply List.map_congr_left
  intro lp _
  apply congrArg List.sum
  apply List.map_congr_left
  intro rp _
  split_ifs
  · exact actual_terminal_mass _
  · simp [Instrument.bornMass]

/-! ## 2. The first-table translation (B1-design §6.3) -/

/-- Shift the point register by `A` on the basis states `pointWrite P s`; fix every other state. -/
noncomputable def pointShift (A : Point) (s b : BasisState) : BasisState := by
  classical
  exact if h : ∃ P, pointWrite P s = b then pointWrite (h.choose + A) s else b

theorem pointShift_pointWrite (A P : Point) (s : BasisState) :
    pointShift A s (pointWrite P s) = pointWrite (P + A) s := by
  have h : ∃ P', pointWrite P' s = pointWrite P s := ⟨P, rfl⟩
  unfold pointShift
  rw [dif_pos h, pointWrite_injective s h.choose_spec]

theorem pointShift_of_not (A : Point) (s b : BasisState) (h : ¬ ∃ P, pointWrite P s = b) :
    pointShift A s b = b := by
  unfold pointShift
  rw [dif_neg h]

theorem pointShift_injective (A : Point) (s : BasisState) : Function.Injective (pointShift A s) := by
  intro b1 b2 h
  by_cases h1 : ∃ P, pointWrite P s = b1 <;> by_cases h2 : ∃ P, pointWrite P s = b2
  · obtain ⟨P1, rfl⟩ := h1
    obtain ⟨P2, rfl⟩ := h2
    rw [pointShift_pointWrite, pointShift_pointWrite] at h
    rw [add_right_cancel (pointWrite_injective s h)]
  · obtain ⟨P1, rfl⟩ := h1
    rw [pointShift_pointWrite, pointShift_of_not A s b2 h2] at h
    exact absurd ⟨P1 + A, h⟩ h2
  · obtain ⟨P2, rfl⟩ := h2
    rw [pointShift_pointWrite, pointShift_of_not A s b1 h1] at h
    exact absurd ⟨P2 + A, h.symm⟩ h1
  · rwa [pointShift_of_not A s b1 h1, pointShift_of_not A s b2 h2] at h

/-- R0's table constant: its first point is B1's plus this point (`actual_first_assigned_clear`). -/
abbrev r0TableOffset (Q : Point) : Point := axisWindowOffset G 16 + axisWindowOffset Q 13

theorem actual_first_mapStep (Q : Point) (firstIn : List Bool) (hi : firstIn.length = 16) :
    mapStep (actualFirstWindowState Q) firstIn (zeroBasisState[836 ↦ true]) =
      pointWrite (b1FirstPoint firstIn + r0TableOffset Q) (zeroBasisState[836 ↦ true]) := by
  unfold mapStep
  rw [actual_first_assigned_clear Q _ b1_start_clean firstIn (hi.trans (by decide +kernel)),
    b1FirstPoint_eq, show (2:ℕ) ^ (16 * 15) = 65536 ^ 15 by norm_num, add_comm]

theorem axisInputEnd_add (Q : Point) (windows : List (OddWindow × List Bool))
    (inputs : List (List Bool)) (P A : Point) :
    axisInputEnd Q windows inputs (P + A) = axisInputEnd Q windows inputs P + A := by
  rw [axisInputEnd_sum, axisInputEnd_sum]
  abel

/-- On each well-formed input word, R0's exact walk ends at B1's exact walk shifted by R0's constant. -/
theorem pointShift_walk (Q : Point) (hQ : order • Q = 0) (hn : Q ≠ 0)
    (left right : List (OddWindow × List Bool)) (firstIn : List Bool)
    (inputsL inputsR : List (List Bool)) (hf : firstIn ∈ fourierOutcomes 16)
    (hl : inputsL ∈ axisInputWords left.length) (hr : inputsR ∈ axisInputWords right.length) :
    pointShift (r0TableOffset Q) (zeroBasisState[836 ↦ true])
        (axisInputEndState (actualBatchedWindowState Q) right inputsR
          (axisInputEndState (actualBatchedWindowState Q) left inputsL
            (mapStep b1FirstWindowState firstIn (zeroBasisState[836 ↦ true])))) =
      axisInputEndState (actualBatchedWindowState Q) right inputsR
        (axisInputEndState (actualBatchedWindowState Q) left inputsL
          (mapStep (actualFirstWindowState Q) firstIn (zeroBasisState[836 ↦ true]))) := by
  have hf' := (fourierOutcomes_mem 16 firstIn).mp hf
  have hl' := ((axisInputWords_mem _ inputsL).mp hl).2
  have hr' := ((axisInputWords_mem _ inputsR).mp hr).2
  rw [b1_first_assigned_point _ b1_start_clean firstIn hf', actual_first_mapStep Q firstIn hf',
    axisInputEndState_actual Q hQ hn _ firstWindowInput_start b1_start_clean left inputsL hl',
    axisInputEndState_actual Q hQ hn _ firstWindowInput_start b1_start_clean right inputsR hr',
    axisInputEndState_actual Q hQ hn _ firstWindowInput_start b1_start_clean left inputsL hl',
    axisInputEndState_actual Q hQ hn _ firstWindowInput_start b1_start_clean right inputsR hr',
    pointShift_pointWrite, axisInputEnd_add, axisInputEnd_add]

theorem lmapDomain_ket (f : BasisState → BasisState) (s : BasisState) :
    Finsupp.lmapDomain ℂ ℂ f (ket s) = ket (f s) := by
  simp [ket, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]

/-- R0's deferred round state is B1's exact reference relabelled by the point shift. -/
theorem twoAxesBasisState_actual_eq_shift (Q : Point) (hQ : order • Q = 0) (hn : Q ≠ 0)
    (firstOut : List Bool) (left right : List (OddWindow × List Bool)) :
    twoAxesBasisState (actualFirstWindowState Q) (actualBatchedWindowState Q) firstOut left right
        (zeroBasisState[836 ↦ true]) =
      Finsupp.lmapDomain ℂ ℂ (pointShift (r0TableOffset Q) (zeroBasisState[836 ↦ true]))
        (twoAxesBasisState b1FirstWindowState (actualBatchedWindowState Q) firstOut left right
          (zeroBasisState[836 ↦ true])) := by
  unfold twoAxesBasisState
  simp only [map_smul, map_list_sum, List.map_map, Function.comp_def, lmapDomain_ket]
  refine congrArg (fun z => (((((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) ^ 16) • z) ?_
  refine congrArg List.sum (List.map_congr_left (fun firstIn hf => ?_))
  refine congrArg (fun z => fourierBitAmplitude .inverse firstIn.reverse List.nil firstOut • z) ?_
  refine congrArg List.sum (List.map_congr_left (fun inputsL hl => ?_))
  refine congrArg (fun z => axisInputWeight left firstOut.reverse inputsL • z) ?_
  refine congrArg List.sum (List.map_congr_left (fun inputsR hr => ?_))
  refine congrArg (fun z => axisInputWeight right List.nil inputsR • z) ?_
  rw [pointShift_walk Q hQ hn left right firstIn inputsL inputsR hf hl hr]

/-- **The translation**: R0's deferred round state and B1's exact reference have the same squared
norm, for every output path. -/
theorem normSq_twoAxesBasisState_actual (Q : Point) (hQ : order • Q = 0) (hn : Q ≠ 0)
    (firstOut : List Bool) (left right : List (OddWindow × List Bool)) :
    normSq (twoAxesBasisState (actualFirstWindowState Q) (actualBatchedWindowState Q) firstOut left right
        (zeroBasisState[836 ↦ true])) =
      normSq (twoAxesBasisState b1FirstWindowState (actualBatchedWindowState Q) firstOut left right
        (zeroBasisState[836 ↦ true])) := by
  rw [twoAxesBasisState_actual_eq_shift Q hQ hn, Finsupp.lmapDomain_apply,
    normSq_mapDomain _ _ ((pointShift_injective _ _).injOn)]

/-! ## 3. The loss theorem (B1.7) -/

/-- The numeric end of B1.7: with `t = 2^-118` and `ε = 2^-236`, Young's loss is below `2^-100`. -/
theorem b1l_final (pE pB : ℝ) (htot : pE ≤ 1)
    (hY : (1 - ((1:ℝ)/2) ^ 118) * pE - (1 / ((1:ℝ)/2) ^ 118 - 1) * ((1:ℝ)/2) ^ 236 ≤ pB) :
    pE - 1 / 2 ^ 100 ≤ pB := by
  have h1 : ((1:ℝ)/2) ^ 118 * pE ≤ ((1:ℝ)/2) ^ 118 := mul_le_of_le_one_right (by positivity) htot
  have hc1 : (1 / ((1:ℝ)/2) ^ 118 - 1) * ((1:ℝ)/2) ^ 236 ≤ ((1:ℝ)/2) ^ 118 := by norm_num
  have hc2 : ((1:ℝ)/2) ^ 118 + ((1:ℝ)/2) ^ 118 ≤ 1 / 2 ^ 100 := by norm_num
  nlinarith

/-- **B1.7**: B1's round loses at most `2^-100` of R0's accepted mass, for every acceptance predicate. -/
theorem b1Round_mass_ge (Q : Point) (hQ : order • Q = 0) (hn : Q ≠ 0) (accept : Nat → Nat → Bool) :
    Instrument.bornMass ((actualRoundSource Q).run.filter
        (fun b => actualRoundFixedAccept accept b.history)) (ket zeroBasisState) - 1 / 2 ^ 100 ≤
      Instrument.bornMass ((b1RoundSource Q).run.filter
        (fun b => b1RoundFixedAccept accept b.history)) (ket zeroBasisState) := by
  have htot : Instrument.bornMass ((actualRoundSource Q).run.filter
      (fun b => actualRoundFixedAccept accept b.history)) (ket zeroBasisState) ≤ 1 :=
    (Instrument.bornMass_filter_le _ _ _).trans (actualRoundSource_total Q hQ).le
  have hE : Instrument.bornMass ((actualRoundSource Q).run.filter
      (fun b => actualRoundFixedAccept accept b.history)) (ket zeroBasisState) =
      ((fourierOutcomes 16).map (fun firstOut =>
        ((windowOutputPaths leftOddIndices).map (fun lp =>
          ((windowOutputPaths rightOddIndices).map (fun rp =>
            if accept (fourierWordLSB ((lp.map Prod.snd).flatten.reverse ++ firstOut.reverse).reverse)
                (fourierWordLSB ((rp.map Prod.snd).flatten.reverse).reverse) then
              normSq (twoAxesBasisState b1FirstWindowState (actualBatchedWindowState Q)
                firstOut lp rp (zeroBasisState[836 ↦ true]))
            else 0)).sum)).sum)).sum := by
    rw [actualRoundSource_basis_mass Q hQ hn accept]
    apply congrArg List.sum
    apply List.map_congr_left
    intro firstOut _
    apply congrArg List.sum
    apply List.map_congr_left
    intro lp _
    apply congrArg List.sum
    apply List.map_congr_left
    intro rp _
    rw [normSq_twoAxesBasisState_actual Q hQ hn]
  have hY := list_sum3_young_ite_of_le (fourierOutcomes 16) (windowOutputPaths leftOddIndices)
    (windowOutputPaths rightOddIndices)
    (fun firstOut lp rp =>
      accept (fourierWordLSB ((lp.map Prod.snd).flatten.reverse ++ firstOut.reverse).reverse)
        (fourierWordLSB ((rp.map Prod.snd).flatten.reverse).reverse))
    (fun firstOut lp rp => twoAxesBasisState b1FirstWindowState (actualBatchedWindowState Q)
      firstOut lp rp (zeroBasisState[836 ↦ true]))
    (fun firstOut lp rp => twoAxesBasisState b1FirstWindowState (b1WindowState Q)
      firstOut lp rp (zeroBasisState[836 ↦ true]))
    (((1:ℝ)/2) ^ 118) (by positivity) (by norm_num) _ (b1Round_delta_le_unconditional Q hQ hn)
  rw [b1RoundSource_fixedPair_mass Q hQ accept]
  rw [hE] at htot ⊢
  exact b1l_final _ _ htot hY

/-! ## 4. R0's round bounds transferred to B1 -/

/-- R5's sextic round bound (`streamingRound_success_sextic`) for B1's round. -/
theorem b1Round_success_sextic (Q : Point) (d : Nat) (hn : Q ≠ 0) (hd : Q = d • G) :
    (273:ℝ)/500 - 1 / 2 ^ 100 ≤ Instrument.bornMass ((b1RoundSource Q).run.filter
      (fun b => b1RoundFixedAccept (wrappedPairAccept legacyDecoderParams Q) b.history))
      (ket zeroBasisState) := by
  have hQ := publicPoint_order Q d hd
  have h1 := streamingRound_success_sextic Q d hn hd
  have h2 := b1Round_mass_ge Q hQ hn (wrappedPairAccept legacyDecoderParams Q)
  linarith

/-- R4's averaged round bound (`streamingRound_success_avg`) for B1's round. -/
theorem b1Round_success_avg (Q : Point) (d : Nat) (hn : Q ≠ 0) (hd : Q = d • G) :
    (1129:ℝ)/2500 - 1 / 2 ^ 100 ≤ Instrument.bornMass ((b1RoundSource Q).run.filter
      (fun b => b1RoundFixedAccept (wrappedPairAccept legacyDecoderParams Q) b.history))
      (ket zeroBasisState) := by
  have hQ := publicPoint_order Q d hd
  have h1 := streamingRound_success_avg Q d hn hd
  have h2 := b1Round_mass_ge Q hQ hn (wrappedPairAccept legacyDecoderParams Q)
  linarith

/-- R0's round bound (`streamingRound_success`) for B1's round. -/
theorem b1Round_success (Q : Point) (d : Nat) (hn : Q ≠ 0) (hd : Q = d • G) :
    (163:ℝ)/1000 - 1 / 2 ^ 100 ≤ Instrument.bornMass ((b1RoundSource Q).run.filter
      (fun b => b1RoundFixedAccept (wrappedPairAccept legacyDecoderParams Q) b.history))
      (ket zeroBasisState) := by
  have hQ := publicPoint_order Q d hd
  have h1 := streamingRound_success Q d hn hd
  have h2 := b1Round_mass_ge Q hQ hn (wrappedPairAccept legacyDecoderParams Q)
  linarith

end
end ShorECDLP.Paper2607_13816.ChallengeMigration
