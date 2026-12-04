import ShorECDLP.Submission.«2607_13816».Challenge.A3Kernel

/-!
# A3.3d: from the A3 round to the offset pair law

**Main theorem** (`a3Entry_accepted_mass`). For every public key `Q ≠ 0` with `Q = d • G`, the accepted mass
of the one-round A3 entry under the protected decoder is the offset pair law summed over the accepted outputs:

    Instrument.bornMass ((a3Entry.instantiate Q).run.filter
        (fun b => (verifiedCandidate a3Layout Q b.history).isSome)) (ket zeroBasisState)
      = ∑ out : Fin (2^265) × Fin (2^215),
          if wrappedPairAccept a3DecoderParams Q out.1.val (out.2.val / 2^12)
          then offsetPairMass order 265 215 d (halfBinOffset 215 12) out else 0

The chain (A3-design §7):
1. `a3Round_run` (`Challenge/A3RoundRun.lean`): the round in source form;
2. `a3Entry_accepted_selected` (`Challenge/A3Selection.lean`): the decoder filter selects a Fourier event;
3. `a3Entry_accepted_paths` (`Challenge/A3IdealMass.lean`): all arithmetic records are summed out;
4. `a3BranchState_mass` (`Challenge/A3Kernel.lean`): each ideal branch has the offset pair mass; the offset gates
   (`Challenge/A3Offset.lean`) shift the right phase by φ₂ and the dropped table constant drops out
   (`Challenge/A3CharacterMass.lean`, `Challenge/A3Endpoint.lean`);
5. here: the output paths regroup as the two output words, read as `Fin` values.

The right word that the decoder reads is the top 203 of the 215 right bits, i.e. `out.2.val / 2^12`.
-/

namespace ShorECDLP.Paper2607_13816.ChallengeMigration
open ShorECDLP Quantum ShorECDLP.Challenge ShorECDLP.Secp256k1

noncomputable section

attribute [local irreducible] fourierOutcomes a3FirstLookupProgram coordinateProgram yNegateProgram
  signedLookupCoordinateProgram batchedEndpointProgram batchedResetWires measureResetWithCorrection

/-! ## Output words -/

private theorem a3_outcome_words_perm (n : Nat) :
    ((fourierOutcomes n).map fourierWordLSB).Perm (List.range (2^n)) := by
  have hn : ((fourierOutcomes n).map fourierWordLSB).Nodup :=
    (fourierOutcomes_nodup n).map_on (by
      intro a ha b hb hv
      exact fourierWordLSB_injective a b
        (((fourierOutcomes_mem _ _).mp ha).trans ((fourierOutcomes_mem _ _).mp hb).symm) hv)
  apply (List.perm_ext_iff_of_nodup hn List.nodup_range).mpr
  intro k
  simp only [List.mem_map, List.mem_range]
  constructor
  · rintro ⟨bs, hbs, rfl⟩
    simpa only [(fourierOutcomes_mem _ _).mp hbs] using fourierWordLSB_lt bs
  · intro hk
    obtain ⟨bs, hlen, hv⟩ := fourierWordLSB_surjective n k hk
    exact ⟨bs, (fourierOutcomes_mem _ _).mpr hlen, hv⟩

private theorem a3_sum_map_range {M : Type} [AddCommMonoid M] (n : Nat) (f : Nat → M) :
    ((List.range n).map f).sum = ∑ x ∈ Finset.range n, f x := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ, ih, Finset.sum_range_succ]

/-- Summing over all `n`-bit outputs is summing over their `Fin (2^n)` values. -/
theorem sum_outcomes_lsb {M : Type} [AddCommMonoid M] (n : Nat) (g : Nat → M) :
    ((fourierOutcomes n).map (fun bs => g (fourierWordLSB bs))).sum = ∑ v : Fin (2^n), g v.val := by
  have h := ((a3_outcome_words_perm n).map g).sum_eq
  rw [List.map_map] at h
  rw [show (fun bs => g (fourierWordLSB bs)) = g ∘ fourierWordLSB from rfl, h, a3_sum_map_range,
    Fin.sum_univ_eq_sum_range]

theorem fourierWordLSB_drop (bs : List Bool) (k : Nat) :
    fourierWordLSB (bs.drop k) = fourierWordLSB bs / 2^k := by
  induction k generalizing bs with
  | zero => simp
  | succ k ih =>
    cases bs with
    | nil => simp [fourierWordLSB]
    | cons b bs =>
      have h : fourierWordLSB (b :: bs) / 2 = fourierWordLSB bs := by
        simp only [fourierWordLSB]
        cases b <;> simp only [Bool.toNat_false, Bool.toNat_true] <;> omega
      rw [List.drop_succ_cons, ih, pow_succ', ← Nat.div_div_eq_div_mul, h]

/-- The output paths of an axis regroup as its output words. -/
theorem sum_outputPaths {ι M : Type} [AddCommMonoid M] (ws : List ι) (f : List Bool → M) :
    ((outputPaths ws).map (fun path => f (path.map Prod.snd).flatten)).sum =
      ((fourierOutcomes (16 * ws.length)).map f).sum := by
  rw [outputPaths_zip, List.map_map, ← outputWords_sum ws.length f]
  apply congrArg List.sum
  apply List.map_congr_left
  intro outs houts
  have hl := ((axisInputWords_mem ws.length outs).mp houts).1
  simp only [Function.comp_apply]
  rw [List.map_snd_zip (by omega)]

/-! ## The main theorem -/

/-- The accepted mass at the output values `u` (left, 265 bits) and `v` (right, 215 bits). -/
noncomputable def a3AcceptMass (Q : Point) (d : Nat) (u v : Nat) : ℝ :=
  if hu : u < 2^265 then if hv : v < 2^215 then
    (if wrappedPairAccept a3DecoderParams Q u (v / 2^12) then
      offsetPairMass order 265 215 d (halfBinOffset 215 12) (⟨u, hu⟩, ⟨v, hv⟩) else 0)
  else 0 else 0

theorem a3_path_word_length {ι : Type} (ws : List ι) (k : Nat) (hk : ws.length = k)
    (bits : List Bool) (n : Nat) (hb : bits.length = n)
    (path : List (ι × List Bool)) (hp : path ∈ outputPaths ws) :
    (bits ++ (path.map Prod.snd).flatten).length = n + 16 * k := by
  obtain ⟨hf, h2⟩ := outputPaths_fst ws path hp
  rw [List.length_append, hb, fixed_windows_flatten_length 16 _ (fun b hb => by
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hb
    exact h2 q hq), List.length_map, ← List.length_map (f := Prod.fst), hf, hk]

/-- **A3.3d.** The accepted mass of the one-round A3 entry under the protected decoder is the offset pair law
`offsetPairMass order 265 215 d (halfBinOffset 215 12)` summed over the outputs the decoder accepts: all 265 left
bits and the top 203 right bits (`out.2.val / 2^12`). -/
theorem a3Entry_accepted_mass (Q : Point) (d : Nat) (hn : Q ≠ 0) (hd : Q = d • G) :
    Instrument.bornMass ((a3Entry.instantiate Q).run.filter
        (fun b => (verifiedCandidate a3Layout Q b.history).isSome)) (ket zeroBasisState) =
      ∑ out : Fin (2^265) × Fin (2^215),
        if wrappedPairAccept a3DecoderParams Q out.1.val (out.2.val / 2^12) then
          offsetPairMass order 265 215 d (halfBinOffset 215 12) out else 0 := by
  have hQ : order • Q = 0 := by rw [hd, smul_comm, generator_nsmul_eq_zero, nsmul_zero]
  rw [a3Entry_accepted_paths Q hQ hn]
  -- each branch term is the accepted mass at the branch's two output values
  have hterm : ∀ bl ∈ fourierOutcomes 9, ∀ br ∈ fourierOutcomes 7,
      ∀ lp ∈ outputPaths a3LeftAdditionOrder, ∀ rp ∈ outputPaths (List.finRange 13),
      (if wrappedPairAccept a3DecoderParams Q (fourierWordLSB (bl ++ (lp.map Prod.snd).flatten))
          (fourierWordLSB ((br ++ (rp.map Prod.snd).flatten).drop 12))
        then normSq (a3BranchState Q bl br lp rp) else 0) =
        a3AcceptMass Q d (fourierWordLSB (bl ++ (lp.map Prod.snd).flatten))
          (fourierWordLSB (br ++ (rp.map Prod.snd).flatten)) := by
    intro bl hbl br hbr lp hlp rp hrp
    have hlL := a3_path_word_length a3LeftAdditionOrder 16 (by simp [a3LeftAdditionOrder]) bl 9
      ((fourierOutcomes_mem 9 bl).mp hbl) lp hlp
    have hlR := a3_path_word_length (List.finRange 13) 13 (by simp) br 7
      ((fourierOutcomes_mem 7 br).mp hbr) rp hrp
    have hyL : fourierWordLSB (bl ++ (lp.map Prod.snd).flatten) < 2^265 := by
      have h := fourierWordLSB_lt (bl ++ (lp.map Prod.snd).flatten)
      rw [hlL, show 9 + 16 * 16 = 265 from rfl] at h
      exact h
    have hyR : fourierWordLSB (br ++ (rp.map Prod.snd).flatten) < 2^215 := by
      have h := fourierWordLSB_lt (br ++ (rp.map Prod.snd).flatten)
      rw [hlR, show 7 + 16 * 13 = 215 from rfl] at h
      exact h
    rw [a3AcceptMass, dif_pos hyL, dif_pos hyR, fourierWordLSB_drop,
      a3BranchState_mass Q d hn hd bl br hbl hbr lp hlp rp hrp hyL hyR]
    rfl
  have hsum : ((fourierOutcomes 9).map (fun bl => ((fourierOutcomes 7).map (fun br =>
      ((outputPaths a3LeftAdditionOrder).map (fun lp =>
        ((outputPaths (List.finRange 13)).map (fun rp =>
          if wrappedPairAccept a3DecoderParams Q (fourierWordLSB (bl ++ (lp.map Prod.snd).flatten))
              (fourierWordLSB ((br ++ (rp.map Prod.snd).flatten).drop 12))
          then normSq (a3BranchState Q bl br lp rp) else 0)).sum)).sum)).sum)).sum =
      ((fourierOutcomes 9).map (fun bl => ((outputPaths a3LeftAdditionOrder).map (fun lp =>
        ((fourierOutcomes 7).map (fun br => ((outputPaths (List.finRange 13)).map (fun rp =>
          a3AcceptMass Q d (fourierWordLSB (bl ++ (lp.map Prod.snd).flatten))
            (fourierWordLSB (br ++ (rp.map Prod.snd).flatten)))).sum)).sum)).sum)).sum := by
    apply congrArg List.sum
    apply List.map_congr_left
    intro bl hbl
    rw [list_sum_comm]
    apply congrArg List.sum
    apply List.map_congr_left
    intro lp hlp
    apply congrArg List.sum
    apply List.map_congr_left
    intro br hbr
    apply congrArg List.sum
    apply List.map_congr_left
    intro rp hrp
    exact hterm bl hbl br hbr lp hlp rp hrp
  rw [hsum]
  have hR (u : List Bool) :
      ((fourierOutcomes 7).map (fun br => ((outputPaths (List.finRange 13)).map (fun rp =>
        a3AcceptMass Q d (fourierWordLSB u) (fourierWordLSB (br ++ (rp.map Prod.snd).flatten)))).sum)).sum =
      ∑ v : Fin (2^215), a3AcceptMass Q d (fourierWordLSB u) v.val := by
    rw [← sum_outcomes_lsb 215, show (215:Nat) = 7 + 16 * (List.finRange 13).length by simp,
      sum_outcomes_append 7]
    apply congrArg List.sum
    apply List.map_congr_left
    intro br _
    exact sum_outputPaths (List.finRange 13) (fun x => a3AcceptMass Q d (fourierWordLSB u) (fourierWordLSB (br ++ x)))
  simp only [hR]
  rw [show (∑ out : Fin (2^265) × Fin (2^215),
      (if wrappedPairAccept a3DecoderParams Q out.1.val (out.2.val / 2^12) then
        offsetPairMass order 265 215 d (halfBinOffset 215 12) out else 0)) =
      ∑ u : Fin (2^265), ∑ v : Fin (2^215), a3AcceptMass Q d u.val v.val by
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro u _
    apply Finset.sum_congr rfl
    intro v _
    rw [a3AcceptMass, dif_pos u.isLt, dif_pos v.isLt]]
  rw [← sum_outcomes_lsb 265 (fun u => ∑ v : Fin (2^215), a3AcceptMass Q d u v.val),
    show (265:Nat) = 9 + 16 * a3LeftAdditionOrder.length by simp [a3LeftAdditionOrder], sum_outcomes_append 9]
  apply congrArg List.sum
  apply List.map_congr_left
  intro bl _
  exact sum_outputPaths a3LeftAdditionOrder
    (fun x => ∑ v : Fin (2^215), a3AcceptMass Q d (fourierWordLSB (bl ++ x)) v.val)

end
end ShorECDLP.Paper2607_13816.ChallengeMigration
