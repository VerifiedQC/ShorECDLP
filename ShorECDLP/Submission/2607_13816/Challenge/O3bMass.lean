import ShorECDLP.Submission.«2607_13816».Challenge.O3bSplit
import ShorECDLP.Submission.«2607_13816».Challenge.B1Young
import ShorECDLP.Submission.«2607_13816».Challenge.B1Round

/-!
# B1.10b and B1.10c: O3b's accepted mass against A3's exact law

The pieces of `Challenge/O3bSplit.lean` assembled into the statements B1.10g uses. Sums over the outputs
`(bl, br, lp, rp)` are written `o3bOutSum`, sums over the input words `(input, iL, iR)` are written `o3bInSum`.

- `o3bEntry_accepted_kernel`, `a3Entry_accepted_kernel`: the protected accepted masses of O3b and of A3 as
  `Σ_o [accept o]·‖K_o(v)‖²`, with A3's kernel applied to B1's walk (`o3bWalkKet`) or to the exact walk (`a3ExactKet`).
- `o3bBranch_flag` (B1.10c): on each output the O3b mass is at least that of its part outside the O rows.
- `o3bEntry_accepted_ge`: for every eligible key and `0 < t ≤ 1`,
  `(1 − t)·Σ_o [accept o]·‖G_o‖² − (1/t − 1)·2·2^-480·#{words outside the O rows with an exceptional step}`
  is at most O3b's accepted mass, where `G_o` is A3's exact state restricted to the words outside the O rows.
  The flag split, R22's Young inequality, Parseval for A3's kernel and the agreement off the event give it.
- `a3Exact_total`, `a3Exact_off_on`, `a3Exact_split`, `a3Exact_ORow_mass`: A3's exact state `E_o = G_o + D_o` has total
  mass 1, the two parts are orthogonal in sum, and the O-row part `D` has mass `2^-16·#{O-row first digits}`.
  These are the hypotheses of B1.10e's punctured bound.
-/

namespace ShorECDLP.Paper2607_13816.ChallengeMigration
open ShorECDLP Quantum ShorECDLP.Challenge ShorECDLP.Secp256k1

noncomputable section

attribute [local instance low] Classical.propDecidable
attribute [local irreducible] fourierOutcomes

/-! ## The two sums -/

/-- A sum over the outputs `(bl, br, lp, rp)` of the A3 and O3b rounds. -/
def o3bOutSum (f : List Bool → List Bool → List (A3AddWindow × List Bool) → List (Fin 13 × List Bool) → ℝ) : ℝ :=
  ((fourierOutcomes 9).map (fun bl => ((fourierOutcomes 7).map (fun br =>
    ((outputPaths a3LeftAdditionOrder).map (fun lp =>
      ((outputPaths (List.finRange 13)).map (fun rp => f bl br lp rp)).sum)).sum)).sum)).sum

/-- A sum over the input words `(input, iL, iR)`. -/
def o3bInSum (g : List Bool → List (List Bool) → List (List Bool) → ℝ) : ℝ :=
  ((fourierOutcomes 16).map (fun input => ((axisInputWords 16).map (fun iL =>
    ((axisInputWords 13).map (fun iR => g input iL iR)).sum)).sum)).sum

theorem o3bOutSum_mono (f g : List Bool → List Bool → List (A3AddWindow × List Bool) → List (Fin 13 × List Bool) → ℝ)
    (h : ∀ bl br lp rp, f bl br lp rp ≤ g bl br lp rp) : o3bOutSum f ≤ o3bOutSum g := by
  unfold o3bOutSum
  apply List.sum_le_sum; intro bl _
  apply List.sum_le_sum; intro br _
  apply List.sum_le_sum; intro lp _
  apply List.sum_le_sum; intro rp _
  exact h bl br lp rp

theorem o3bOutSum_young
    (p : List Bool → List Bool → List (A3AddWindow × List Bool) → List (Fin 13 × List Bool) → Bool)
    (u w : List Bool → List Bool → List (A3AddWindow × List Bool) → List (Fin 13 × List Bool) → State)
    (t : ℝ) (ht : 0 < t) (ht1 : t ≤ 1) :
    (1 - t) * o3bOutSum (fun bl br lp rp => if p bl br lp rp then normSq (u bl br lp rp) else 0) -
        (1/t - 1) * o3bOutSum (fun bl br lp rp => normSq (w bl br lp rp - u bl br lp rp)) ≤
      o3bOutSum (fun bl br lp rp => if p bl br lp rp then normSq (w bl br lp rp) else 0) :=
  list_sum_young _ t _ _ _ fun bl _ => list_sum3_young_ite _ _ _ (p bl) (u bl) (w bl) t ht ht1

/-- Parseval for A3's kernel in this notation. -/
theorem o3bParseval (v : List Bool → List (List Bool) → List (List Bool) → State) :
    o3bOutSum (fun bl br lp rp => normSq (a3KernelState bl br lp rp v)) =
      ((1:ℝ)/2) ^ 480 * o3bInSum (fun input iL iR => normSq (v input iL iR)) :=
  a3KernelState_parseval v

theorem o3b_sum_const {A : Type} (l : List A) (c : ℝ) : (l.map (fun _ => c)).sum = l.length * c := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih, List.length_cons]; push_cast; ring

theorem o3bInSum_one : o3bInSum (fun _ _ _ => (1:ℝ)) = 2 ^ 480 := by
  unfold o3bInSum
  rw [List.map_congr_left (fun input _ => by
    rw [List.map_congr_left (fun iL _ => o3b_sum_const _ _), o3b_sum_const]), o3b_sum_const,
    fourierOutcomes_length, axisInputWords_length, axisInputWords_length,
    Nat.cast_pow, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, mul_one, ← pow_add, ← pow_add]

/-! ## The accepted masses in kernel form -/

/-- The protected decoder's acceptance of an output of the A3 and O3b rounds. -/
def o3bAccept (Q : Point) (bl br : List Bool) (lp : List (A3AddWindow × List Bool))
    (rp : List (Fin 13 × List Bool)) : Bool :=
  wrappedPairAccept a3DecoderParams Q (fourierWordLSB (bl ++ (lp.map Prod.snd).flatten))
    (fourierWordLSB ((br ++ (rp.map Prod.snd).flatten).drop 12))

/-- The kets of B1's walk. -/
def o3bWalkKet (Q : Point) : List Bool → List (List Bool) → List (List Bool) → State :=
  fun input iL iR => ket (o3bEnd Q input iL iR)

/-- The kets of A3's exact walk. -/
def a3ExactKet (Q : Point) : List Bool → List (List Bool) → List (List Bool) → State :=
  fun input iL iR => ket (a3End Q input iL iR)

theorem o3bEntry_accepted_kernel (Q : Point) (hQ : order • Q = 0) :
    Instrument.bornMass ((o3bEntry.instantiate Q).run.filter
        (fun b => (verifiedCandidate o3bLayout Q b.history).isSome)) (ket zeroBasisState) =
      o3bOutSum (fun bl br lp rp =>
        if o3bAccept Q bl br lp rp then normSq (a3KernelState bl br lp rp (o3bWalkKet Q)) else 0) := by
  rw [o3bEntry_accepted_paths Q hQ]
  unfold o3bOutSum o3bAccept
  apply congrArg List.sum; apply List.map_congr_left; intro bl _
  apply congrArg List.sum; apply List.map_congr_left; intro br _
  apply congrArg List.sum; apply List.map_congr_left; intro lp hlp
  apply congrArg List.sum; apply List.map_congr_left; intro rp hrp
  rw [o3bBranchState_kernel Q bl br lp rp hlp hrp]
  rfl

theorem a3Entry_accepted_kernel (Q : Point) (hQ : order • Q = 0) (hn : Q ≠ 0) :
    Instrument.bornMass ((a3Entry.instantiate Q).run.filter
        (fun b => (verifiedCandidate a3Layout Q b.history).isSome)) (ket zeroBasisState) =
      o3bOutSum (fun bl br lp rp =>
        if o3bAccept Q bl br lp rp then normSq (a3KernelState bl br lp rp (a3ExactKet Q)) else 0) := by
  rw [a3Entry_accepted_paths Q hQ hn]
  unfold o3bOutSum o3bAccept
  apply congrArg List.sum; apply List.map_congr_left; intro bl _
  apply congrArg List.sum; apply List.map_congr_left; intro br _
  apply congrArg List.sum; apply List.map_congr_left; intro lp hlp
  apply congrArg List.sum; apply List.map_congr_left; intro rp hrp
  rw [a3BranchState_kernel Q hQ hn bl br lp rp hlp hrp]
  rfl

/-! ## The flag (B1.10c) -/

theorem o3bOff_walk_supported (Q : Point) (input : List Bool) (iL iR : List (List Bool)) :
    SupportedOn (fun s => s 838 = false) (o3bOff Q (o3bWalkKet Q) input iL iR) := by
  unfold o3bOff o3bWalkKet
  split_ifs with h
  · exact supportedOn_zero _
  · apply supportedOn_ket
    cases h838 : o3bEnd Q input iL iR 838
    · rfl
    · exact absurd ((o3bEnd_838 Q input iL iR).mp h838) h

theorem o3bOn_walk_supported (Q : Point) (input : List Bool) (iL iR : List (List Bool)) :
    SupportedOn (fun s => s 838 = true) (o3bOn Q (o3bWalkKet Q) input iL iR) := by
  unfold o3bOn o3bWalkKet
  split_ifs with h
  · exact supportedOn_ket _ _ ((o3bEnd_838 Q input iL iR).mpr h)
  · exact supportedOn_zero _

/-- **B1.10c.** On each output, the O3b branch state's mass is at least that of its part outside the O rows: the
two parts have disjoint supports, told apart by the infinity bit on wire 838. -/
theorem o3bBranch_flag (Q : Point) (bl br : List Bool) (lp : List (A3AddWindow × List Bool))
    (rp : List (Fin 13 × List Bool)) :
    normSq (a3KernelState bl br lp rp (o3bOff Q (o3bWalkKet Q))) ≤
      normSq (a3KernelState bl br lp rp (o3bWalkKet Q)) := by
  have hsplit : a3KernelState bl br lp rp (o3bWalkKet Q) =
      a3KernelState bl br lp rp (o3bOff Q (o3bWalkKet Q)) + a3KernelState bl br lp rp (o3bOn Q (o3bWalkKet Q)) := by
    rw [← a3KernelState_add, o3bOff_add_on]
  have h0 := a3KernelState_supported _ bl br lp rp _ (o3bOff_walk_supported Q)
  have h1 := a3KernelState_supported _ bl br lp rp _ (o3bOn_walk_supported Q)
  rw [hsplit, o3b_normSq_add_of_disjoint _ _ (fun s hs => by
    by_contra hne
    have ha := h0 s hs
    have hb := h1 s hne
    simp only at ha hb
    rw [ha] at hb
    exact Bool.false_ne_true hb)]
  linarith [state_normSq_nonneg (a3KernelState bl br lp rp (o3bOn Q (o3bWalkKet Q)))]

/-! ## O3b's accepted mass against A3's exact part -/

/-- The perturbation: summed over the outputs, the difference of the restricted parts is at most twice `2^-480` per
word outside the O rows with an exceptional step. -/
theorem o3b_perturbation_le (Q : Point) (hQ : order • Q = 0) (hn : Q ≠ 0) :
    o3bOutSum (fun bl br lp rp => normSq (a3KernelState bl br lp rp (o3bOff Q (o3bWalkKet Q)) -
        a3KernelState bl br lp rp (o3bOff Q (a3ExactKet Q)))) ≤
      2 * ((1:ℝ)/2) ^ 480 * o3bInSum (fun input iL iR => if ¬ O3bORow Q input ∧ O3bBad Q input iL iR then 1 else 0) := by
  have hsub : ∀ bl br lp rp, a3KernelState bl br lp rp (o3bOff Q (o3bWalkKet Q)) -
      a3KernelState bl br lp rp (o3bOff Q (a3ExactKet Q)) =
      a3KernelState bl br lp rp (fun i a b => o3bOff Q (o3bWalkKet Q) i a b - o3bOff Q (a3ExactKet Q) i a b) :=
    fun bl br lp rp => (a3KernelState_sub bl br lp rp _ _).symm
  simp only [hsub]
  rw [o3bParseval, mul_comm 2, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  unfold o3bInSum
  rw [← List.sum_map_mul_left]
  apply List.sum_le_sum; intro input _
  rw [← List.sum_map_mul_left]
  apply List.sum_le_sum; intro iL hiL
  rw [← List.sum_map_mul_left]
  apply List.sum_le_sum; intro iR hiR
  dsimp only
  have hl : ∀ x ∈ iL, x.length = 16 := ((axisInputWords_mem _ _).mp hiL).2
  have hr : ∀ x ∈ iR, x.length = 16 := ((axisInputWords_mem _ _).mp hiR).2
  unfold o3bOff o3bWalkKet a3ExactKet
  by_cases hO : O3bORow Q input
  · simp [hO]
  · by_cases hB : O3bBad Q input iL iR
    · simp only [hO, if_false, not_false_eq_true, true_and, hB, if_true, mul_one]
      exact normSq_ket_sub_ket_le _ _
    · rw [o3bEnd_eq_a3End Q hQ hn input iL iR hl hr hB]
      simp [hO, hB]

/-- **O3b against A3's exact law** (B1.10b with B1.10c): for every eligible key and `0 < t ≤ 1`, O3b's protected
accepted mass is at least `(1 − t)` times A3's accepted mass restricted to the words outside the O rows, minus
`(1/t − 1)·2·2^-480` per word outside the O rows whose exact walk meets an exceptional point. -/
theorem o3bEntry_accepted_ge (Q : Point) (hQ : order • Q = 0) (hn : Q ≠ 0) (t : ℝ) (ht : 0 < t) (ht1 : t ≤ 1) :
    (1 - t) * o3bOutSum (fun bl br lp rp =>
        if o3bAccept Q bl br lp rp then normSq (a3KernelState bl br lp rp (o3bOff Q (a3ExactKet Q))) else 0) -
      (1/t - 1) * (2 * ((1:ℝ)/2) ^ 480 *
        o3bInSum (fun input iL iR => if ¬ O3bORow Q input ∧ O3bBad Q input iL iR then 1 else 0)) ≤
    Instrument.bornMass ((o3bEntry.instantiate Q).run.filter
        (fun b => (verifiedCandidate o3bLayout Q b.history).isSome)) (ket zeroBasisState) := by
  rw [o3bEntry_accepted_kernel Q hQ]
  have hY := o3bOutSum_young (o3bAccept Q)
    (fun bl br lp rp => a3KernelState bl br lp rp (o3bOff Q (a3ExactKet Q)))
    (fun bl br lp rp => a3KernelState bl br lp rp (o3bOff Q (o3bWalkKet Q))) t ht ht1
  have hP := o3b_perturbation_le Q hQ hn
  have hflag : o3bOutSum (fun bl br lp rp =>
        if o3bAccept Q bl br lp rp then normSq (a3KernelState bl br lp rp (o3bOff Q (o3bWalkKet Q))) else 0) ≤
      o3bOutSum (fun bl br lp rp =>
        if o3bAccept Q bl br lp rp then normSq (a3KernelState bl br lp rp (o3bWalkKet Q)) else 0) := by
    apply o3bOutSum_mono
    intro bl br lp rp
    split_ifs
    · exact o3bBranch_flag Q bl br lp rp
    · exact le_refl 0
  have hc := mul_le_mul_of_nonneg_left hP (young_coeff_nonneg ht ht1)
  exact ((sub_le_sub_left hc _).trans hY).trans hflag

/-! ## A3's exact law, split by the O rows -/

theorem a3Exact_off_on (Q : Point) (bl br : List Bool) (lp : List (A3AddWindow × List Bool))
    (rp : List (Fin 13 × List Bool)) :
    a3KernelState bl br lp rp (o3bOff Q (a3ExactKet Q)) + a3KernelState bl br lp rp (o3bOn Q (a3ExactKet Q)) =
      a3KernelState bl br lp rp (a3ExactKet Q) := by
  rw [← a3KernelState_add, o3bOff_add_on]

/-- A3's exact branch states have total mass 1. -/
theorem a3Exact_total (Q : Point) :
    o3bOutSum (fun bl br lp rp => normSq (a3KernelState bl br lp rp (a3ExactKet Q))) = 1 := by
  rw [o3bParseval]
  have h1 : o3bInSum (fun input iL iR => normSq (a3ExactKet Q input iL iR)) = 2 ^ 480 := by
    simp only [a3ExactKet, normSq_ket]
    exact o3bInSum_one
  rw [h1, ← mul_pow, show ((1:ℝ)/2 * 2) = 1 by norm_num, one_pow]

/-- The two parts of A3's exact branch states are orthogonal in sum. -/
theorem a3Exact_split (Q : Point) :
    o3bOutSum (fun bl br lp rp => normSq (a3KernelState bl br lp rp (o3bOff Q (a3ExactKet Q)) +
        a3KernelState bl br lp rp (o3bOn Q (a3ExactKet Q)))) =
      o3bOutSum (fun bl br lp rp => normSq (a3KernelState bl br lp rp (o3bOff Q (a3ExactKet Q)))) +
        o3bOutSum (fun bl br lp rp => normSq (a3KernelState bl br lp rp (o3bOn Q (a3ExactKet Q)))) := by
  simp only [a3Exact_off_on]
  rw [o3bParseval, o3bParseval, o3bParseval, ← mul_add]
  congr 1
  unfold o3bInSum
  rw [← List.sum_map_add]
  apply congrArg List.sum; apply List.map_congr_left; intro input _
  rw [← List.sum_map_add]
  apply congrArg List.sum; apply List.map_congr_left; intro iL _
  rw [← List.sum_map_add]
  apply congrArg List.sum; apply List.map_congr_left; intro iR _
  unfold o3bOff o3bOn
  dsimp only
  split_ifs <;> simp

private theorem o3bm_alg (a b c S : ℝ) (h : b * c = 1) : a * b * (S * c) = a * S := by
  calc a * b * (S * c) = a * S * (b * c) := by ring
    _ = a * S := by rw [h, mul_one]

/-- The O-row part of A3's exact branch states has mass `2^-16` per O-row first digit. -/
theorem a3Exact_ORow_mass (Q : Point) :
    o3bOutSum (fun bl br lp rp => normSq (a3KernelState bl br lp rp (o3bOn Q (a3ExactKet Q)))) =
      ((1:ℝ)/2) ^ 16 * ((fourierOutcomes 16).map (fun input => if O3bORow Q input then (1:ℝ) else 0)).sum := by
  rw [o3bParseval]
  have hin : ∀ input : List Bool,
      ((axisInputWords 16).map (fun iL => ((axisInputWords 13).map (fun iR =>
        normSq (o3bOn Q (a3ExactKet Q) input iL iR))).sum)).sum =
        (if O3bORow Q input then (1:ℝ) else 0) * 2 ^ 464 := by
    intro input
    unfold o3bOn a3ExactKet
    by_cases hO : O3bORow Q input
    · rw [if_pos hO, one_mul]
      rw [List.map_congr_left (fun iL _ => by
        rw [List.map_congr_left (fun iR _ => by rw [if_pos hO, normSq_ket]), o3b_sum_const]), o3b_sum_const,
        axisInputWords_length, axisInputWords_length, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, mul_one,
        ← pow_add]
    · simp [hO]
  unfold o3bInSum
  simp only [hin]
  rw [List.sum_map_mul_right, show (480:ℕ) = 16 + 464 from rfl, pow_add]
  have h2 : ((1:ℝ)/2) ^ 464 * 2 ^ 464 = 1 := by
    rw [div_pow, one_pow, div_mul_cancel₀]
    exact pow_ne_zero _ two_ne_zero
  exact o3bm_alg _ _ _ _ h2

end
end ShorECDLP.Paper2607_13816.ChallengeMigration
