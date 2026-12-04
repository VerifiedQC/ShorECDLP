import ShorECDLP.Submission.«2607_13816».Challenge.O3sRegroup

/-!
# B1.9f, first part (R28): the split block with a non-empty left prior

O3s's split window is O3′'s split Fourier block on a middle bank: H on the 16 bank wires 855..870,
the window's arithmetic (B1.9a's two pure additions, a bank-preserving map), the 9 left Fourier bits
on [870, …, 862] continuing the left history, the right offset gates, and the 7 right Fourier bits on
[861, …, 855] starting the right history. A3's first block is the same pattern with both priors []
(`fourierPair_run`, `split_branch_sum`). This file states it for any priors:

- `fourierPair_run_prior`: the instrument of the two Fourier halves with the offset gates between
  them, for any priors (the right prior read after the left bits);
- `split_branch_uniform`: after H on any bank `ws` and any map that keeps the bank's values, the two
  halves `L ++ R = ws.reverse` with any priors are one coherent sum over the bank input, with
  amplitude `fourierBitAmplitude (input.reverse.take |L|) pL bl ·
  offsetWordPhase t (input.reverse.drop |L|) i · fourierBitAmplitude (input.reverse.drop |L|) pR br`;
- `o3sSplit_map_branch_sum`: its instance on O3s's bank in B1's deferred (basis-state) form, with
  `mapStep` as the step (B1's `map_branch_sum` for one block);
- `splitAmplitude_orthogonal`: the block's amplitudes are orthonormal over its 16 outputs for every
  pair of priors (the per-block Parseval step).
-/

namespace ShorECDLP.Paper2607_13816.ChallengeMigration
open ShorECDLP Quantum ShorECDLP.Challenge ShorECDLP.Secp256k1
open Quantum.PhaseEstimation Quantum.OrderFinding

noncomputable section

attribute [local irreducible] fourierOutcomes

/-- **The split Fourier block as an instrument, for any priors** (`fourierPair_run` has both
priors []). The left half reads its prior `pL` from the history before the block; the right half
reads `pR` after the left bits. -/
theorem fourierPair_run_prior {n : Nat} (L R : List Wire) (t i s k l : Nat)
    (hk : s + L.length = s + k) (hl : s + k + R.length = s + k + l)
    (pL : List (Fin s)) (pR : List (Fin (s + k)))
    (read : ConstantBit n → Bool) (h : Fin s → Bool) :
    (((castFinish hk (fourierProgram n .inverse L s pL) : Straight n s (s + k)).append
      (castFinish hl (offsetPhases t R i (fourierProgram n .inverse R (s + k) pR)) :
        Straight n (s + k) (s + k + l))).instantiate read h).run =
      (fourierOutcomes L.length).flatMap (fun bl => (fourierOutcomes R.length).map (fun br =>
        (⟨bl ++ br, (fourierBranch .inverse R (pR.map (historyAfter (s + k) h bl)) br).comp
          ((Quantum.run (offsetGateList t R i)).comp
            (fourierBranch .inverse L (pL.map h) bl))⟩ : InstrumentBranch))) := by
  rw [straight_append_run_history, castFinish_instantiate, fourierProgram_run,
    semiclassicalFourier_run, List.flatMap_map]
  apply List.flatMap_congr
  intro bl _
  rw [castFinish_instantiate, offsetPhases_run]
  simp only [AdaptiveCircuit.run, fourierProgram_run, semiclassicalFourier_run, List.map_map]
  apply List.map_congr_left
  intro br _
  rfl

/-- O3s's case: the right half starts a fresh history (prior []). -/
theorem fourierPair_run_left_prior {n : Nat} (L R : List Wire) (t i s k l : Nat)
    (hk : s + L.length = s + k) (hl : s + k + R.length = s + k + l) (pL : List (Fin s))
    (read : ConstantBit n → Bool) (h : Fin s → Bool) :
    (((castFinish hk (fourierProgram n .inverse L s pL) : Straight n s (s + k)).append
      (castFinish hl (offsetPhases t R i (fourierProgram n .inverse R (s + k) List.nil)) :
        Straight n (s + k) (s + k + l))).instantiate read h).run =
      (fourierOutcomes L.length).flatMap (fun bl => (fourierOutcomes R.length).map (fun br =>
        (⟨bl ++ br, (fourierBranch .inverse R List.nil br).comp
          ((Quantum.run (offsetGateList t R i)).comp
            (fourierBranch .inverse L (pL.map h) bl))⟩ : InstrumentBranch))) := by
  rw [fourierPair_run_prior L R t i s k l hk hl pL List.nil read h]
  rfl

/-- **The split block's branch sum, for any priors and any bank-preserving map** (`split_branch_sum`
has both priors [] and a point load). After H on the bank `ws`, a map `f` that keeps the bank's
values, the left half `L` with prior `pL`, the offset gates on `R` and the right half `R` with
prior `pR` (`L ++ R = ws.reverse`), the state is one coherent sum over the bank input. -/
theorem split_branch_uniform (ws L R : List Wire) (hn : ws.Nodup) (hLR : L ++ R = ws.reverse)
    (f : BasisState → BasisState) (s : BasisState) (hz : Clean ws s)
    (hf : ∀ input ∈ fourierOutcomes ws.length, ws.map (f (phaseWordState ws input s)) = input)
    (t i : Nat) (pL pR bl br : List Bool) :
    (fourierBranch .inverse R pR br)
      (Quantum.run (offsetGateList t R i)
        (fourierBranch .inverse L pL bl
          (Finsupp.lmapDomain ℂ ℂ f (Quantum.run (ws.map Gate.H) (ket s))))) =
      (((((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) ^ ws.length) •
        ((fourierOutcomes ws.length).map (fun input =>
          (fourierBitAmplitude .inverse (input.reverse.take L.length) pL bl *
            (offsetWordPhase t (input.reverse.drop L.length) i *
              fourierBitAmplitude .inverse (input.reverse.drop L.length) pR br)) •
            ket (fourierClear ws.reverse (f (phaseWordState ws input s))))).sum := by
  classical
  have hnd : (L ++ R).Nodup := by rw [hLR]; exact List.nodup_reverse.mpr hn
  obtain ⟨hLn, hRn, hd⟩ := List.nodup_append.mp hnd
  rw [phaseHadamards_uniform ws hn s hz, map_smul, map_smul, map_smul, map_smul]
  congr 1
  simp only [phaseUniformSum, map_list_sum, List.map_map, Function.comp_def]
  apply congrArg List.sum
  apply List.map_congr_left
  intro input hi
  have hvals : (L ++ R).map (f (phaseWordState ws input s)) = input.reverse := by
    rw [hLR, List.map_reverse, hf input hi]
  have hLl : (L.map (f (phaseWordState ws input s))).length = L.length := by simp
  have hLv : L.map (f (phaseWordState ws input s)) = input.reverse.take L.length := by
    rw [← hvals, List.map_append, List.take_left' hLl]
  have hRv : R.map (f (phaseWordState ws input s)) = input.reverse.drop L.length := by
    rw [← hvals, List.map_append, List.drop_left' hLl]
  have hRc : R.map (fourierClear L (f (phaseWordState ws input s))) =
      R.map (f (phaseWordState ws input s)) := by
    apply List.map_congr_left
    intro w hw
    exact fourierClear_frame L _ w (fun hwL => hd w hwL w hw rfl)
  rw [show Finsupp.lmapDomain ℂ ℂ f (ket (phaseWordState ws input s)) =
      ket (f (phaseWordState ws input s)) by simp [ket],
    fourierBranch_ket, branchCoeff_amplitude .inverse L hLn, map_smul, offsetGateList_run_ket,
    map_smul, map_smul, fourierBranch_ket, branchCoeff_amplitude .inverse R hRn, smul_smul,
    smul_smul, hRc, hLv, hRv, ← fourierClear_append, hLR]
  congr 1
  ring

/-- **O3s's split block in B1's deferred form.** H on the bank 855..870, a map `f` that keeps the bank
(B1.9a's split addition on its validity predicate), the 9 left Fourier bits on [870, …, 862] with any
prior `pL` (in O3s the left axis's 256 earlier bits, newest first), the right offset gates and the
7 right Fourier bits on [861, …, 855] with any prior `pR` ([] in O3s): one coherent sum over the bank
input, ending in B1's basis step `mapStep f input s`. -/
theorem o3sSplit_map_branch_sum {V : BasisState → Prop} (hV : BankStable V)
    {f : BasisState → BasisState} (hbank : ∀ t, V t → ∀ v ∈ streamAddress, f t v = t v)
    (t i : Nat) (pL pR bl br : List Bool) (s : BasisState) (hs : V s)
    (hz : Clean streamAddress s) :
    (fourierBranch .inverse a3FirstRightWires pR br)
      (Quantum.run (offsetGateList t a3FirstRightWires i)
        (fourierBranch .inverse a3FirstLeftWires pL bl
          (Finsupp.lmapDomain ℂ ℂ f (Quantum.run (streamAddress.map Gate.H) (ket s))))) =
      (((((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) ^ 16) •
        ((fourierOutcomes 16).map (fun input =>
          (fourierBitAmplitude .inverse (input.reverse.take 9) pL bl *
            (offsetWordPhase t (input.reverse.drop 9) i *
              fourierBitAmplitude .inverse (input.reverse.drop 9) pR br)) •
            ket (mapStep f input s))).sum := by
  have hw : ∀ input ∈ fourierOutcomes streamAddress.length,
      streamAddress.map (f (phaseWordState streamAddress input s)) = input := by
    intro input hi
    calc
      _ = streamAddress.map (phaseWordState streamAddress input s) := by
        apply List.map_congr_left
        intro v hv
        exact hbank _ (bankStable_phaseWord hV input s hs) v hv
      _ = input := phaseWordState_word streamAddress a3First_streamAddress_nodup input
          ((fourierOutcomes_mem _ _).mp hi) s
  have h := split_branch_uniform streamAddress a3FirstLeftWires a3FirstRightWires
    a3First_streamAddress_nodup a3FirstWires_split f s hz hw t i pL pR bl br
  rw [a3FirstLeftWires_length, a3First_streamAddress_length] at h
  exact h

/-! ## The block's amplitudes are orthonormal -/

private theorem split_conj_mul_mul (A B C A' B' C' : ℂ) :
    starRingEnd ℂ (A * (B * C)) * (A' * (B' * C')) =
      (starRingEnd ℂ A * A') * (starRingEnd ℂ B * B') * (starRingEnd ℂ C * C') := by
  rw [map_mul, map_mul]
  ring

/-- The offset phase has modulus one. -/
theorem offsetWordPhase_conj_mul (t : Nat) (bits : List Bool) (i : Nat) :
    starRingEnd ℂ (offsetWordPhase t bits i) * offsetWordPhase t bits i = 1 := by
  rw [offsetWordPhase_eigenvalue]
  unfold eigenvalue
  rw [← Complex.exp_conj, ← Complex.exp_add, map_mul, Complex.conj_I, Complex.conj_ofReal]
  ring_nf
  exact Complex.exp_zero

/-- The split block's amplitude on a 16-bit bank input (in `streamAddress` order) for the outputs
`bl` (9 left bits) and `br` (7 right bits). -/
noncomputable def splitAmplitude (pL pR : List Bool) (t i : Nat) (input bl br : List Bool) : ℂ :=
  fourierBitAmplitude .inverse (input.reverse.take 9) pL bl *
    (offsetWordPhase t (input.reverse.drop 9) i *
      fourierBitAmplitude .inverse (input.reverse.drop 9) pR br)

/-- **Per-block Parseval.** For any priors and offset, the split block's amplitudes are orthonormal
over its outputs: `Σ_{bl, br} conj(A(input, bl, br)) · A(input', bl, br) = [input = input']`. -/
theorem splitAmplitude_orthogonal (pL pR : List Bool) (t i : Nat) (input input' : List Bool)
    (hi : input.length = 16) (hi' : input'.length = 16) :
    ((fourierOutcomes 9).map (fun bl => ((fourierOutcomes 7).map (fun br =>
      starRingEnd ℂ (splitAmplitude pL pR t i input bl br) *
        splitAmplitude pL pR t i input' bl br)).sum)).sum =
      if input = input' then 1 else 0 := by
  have h9 : (input.reverse.take 9).length = 9 := by simp [hi]
  have h9' : (input'.reverse.take 9).length = 9 := by simp [hi']
  have h7 : (input.reverse.drop 9).length = 7 := by simp [hi]
  have h7' : (input'.reverse.drop 9).length = 7 := by simp [hi']
  simp only [splitAmplitude, split_conj_mul_mul, List.sum_map_mul_left, List.sum_map_mul_right,
    fourierBitAmplitude_orthogonal .inverse 7 _ _ pR h7 h7']
  rw [fourierBitAmplitude_orthogonal .inverse 9 _ _ pL h9 h9']
  have hsplit : input = input' ↔
      input.reverse.take 9 = input'.reverse.take 9 ∧ input.reverse.drop 9 = input'.reverse.drop 9 := by
    constructor
    · rintro rfl
      exact ⟨rfl, rfl⟩
    · rintro ⟨ht, hd⟩
      have h := congrArg List.reverse (congrArg₂ (· ++ ·) ht hd)
      simpa only [List.take_append_drop, List.reverse_reverse] using h
  by_cases hT : input.reverse.take 9 = input'.reverse.take 9
  · by_cases hD : input.reverse.drop 9 = input'.reverse.drop 9
    · have he : input = input' := hsplit.mpr ⟨hT, hD⟩
      rw [if_pos hT, if_pos hD, if_pos he, ← hD, offsetWordPhase_conj_mul]
      ring
    · have he : ¬ input = input' := fun h => hD (hsplit.mp h).2
      rw [if_neg hD, if_neg he]
      ring
  · have he : ¬ input = input' := fun h => hT (hsplit.mp h).1
    rw [if_neg hT, if_neg he]
    ring

/-! ## Non-vacuity (AGENTS §6) -/

/-- The hypotheses of `o3sSplit_map_branch_sum` hold: the trivial predicate is bank-stable, the
identity keeps the bank, and the zero state is valid and clean. -/
theorem o3sSplit_map_branch_sum_hyps :
    BankStable (fun _ => True) ∧
      (∀ t : BasisState, (fun _ => True) t → ∀ v ∈ streamAddress, id t v = t v) ∧
      Clean streamAddress zeroBasisState :=
  ⟨fun _ _ _ _ _ => trivial, fun _ _ _ _ => rfl, fun _ _ => rfl⟩

end
end ShorECDLP.Paper2607_13816.ChallengeMigration
