import ShorECDLP.Submission.«2607_13816».Challenge.O3bSuccess
import ShorECDLP.Submission.«2607_13816».Challenge.O3sCount
import ShorECDLP.Submission.«2607_13816».Challenge.O3bCount

/-!
# B1.10g, part 2: the bridge to B1.10d's counts and O3b's certificate

**O3b's one-round certificate** (`o3bEntry_certificate_unconditional`): the protected
`Certificate officialLimits o3bLayout o3bEntry o3bBounds` with `o3bBounds = ⟨855, 14796419403, 877975227⟩`
(qubits, T-model, measurements). Every field but success is R29's (`o3bEntry_certificate_of_success`). The success
field is `o3bEntry_success`: for every public key `Q = d • G`, `Q ≠ 0`, the protected decoder accepts with probability
at least 99/100.

The success bound is `o3bEntry_success_of_counts` (`Challenge/O3bSuccess.lean`) with B1.10d's counts (R30). The bridge:
- R33's walk predicates along the canonical window lists are R27's walk along the addends (`a3WalkBad_iff_addendWalk`,
  `a3InputEnd_eq_addendWalkEnd`), so R33's bad event is B1.10d's (`o3bBad_iff_o3bc`), and R33's O rows are B1.10d's
  (definitionally);
- hence `o3bORowMass Q = o3bcORowCount Q` and `o3bBadMass Q = o3bcBadCount Q` (`o3bORowMass_eq`, `o3bBadMass_eq`), and
  R30's bounds (`o3bcORowCount_le`: 128; `o3bcBadCountBound_holds`: 2^457; `o3bcORowBadCountBound_holds`: 2^280 for keys
  with an O row, with the case split `o3bc_oRow_dichotomy`) are the hypotheses of `o3bEntry_success_of_counts`.
-/

namespace ShorECDLP.Paper2607_13816.ChallengeMigration
open ShorECDLP Quantum ShorECDLP.Challenge ShorECDLP.Secp256k1

noncomputable section

/-! ## R33's walks as walks along addends -/

/-- A3's exceptional event along windows with empty outputs is R27's event along the addends of the windows. -/
theorem a3WalkBad_iff_addendWalk {ι : Type} (digit : ι → Nat → Point) :
    ∀ (ws : List ι) (inputs : List (List Bool)) (P : Point),
      a3WalkBad digit (ws.map (fun w => (w, []))) inputs P ↔
        addendWalkExceptional (List.zipWith (fun w x => digit w (boolWordToNat x)) ws inputs) P
  | [], inputs, P => by cases inputs <;> simp [a3WalkBad, addendWalkExceptional]
  | w :: ws, [], P => by simp [a3WalkBad, addendWalkExceptional]
  | w :: ws, x :: xs, P => by
    simp only [List.map_cons, a3WalkBad, List.zipWith_cons_cons, addendWalkExceptional]
    rw [a3WalkBad_iff_addendWalk digit ws xs]

/-- A3's end point along windows with empty outputs is R27's end point along their addends. -/
theorem a3InputEnd_eq_addendWalkEnd {ι : Type} (digit : ι → Nat → Point) :
    ∀ (ws : List ι) (inputs : List (List Bool)) (P : Point),
      a3InputEnd digit (ws.map (fun w => (w, []))) inputs P =
        addendWalkEnd (List.zipWith (fun w x => digit w (boolWordToNat x)) ws inputs) P
  | [], inputs, P => by cases inputs <;> rfl
  | w :: ws, [], P => rfl
  | w :: ws, x :: xs, P => by
    simp only [List.map_cons, a3InputEnd, List.zipWith_cons_cons, addendWalkEnd]
    exact a3InputEnd_eq_addendWalkEnd digit ws xs _

/-- R33's bad event as one walk along the 29 addends: the left addends from the first load, then the right addends. -/
theorem o3bBad_iff_addendWalk (Q : Point) (input : List Bool) (iL iR : List (List Bool)) :
    O3bBad Q input iL iR ↔
      addendWalkExceptional
        (List.zipWith (fun W x => a3LeftDigit Q W (boolWordToNat x)) a3LeftAdditionOrder iL ++
          List.zipWith (fun k x => a3RightDigit Q k (boolWordToNat x)) (List.finRange 13) iR)
        (a3FirstTable Q (boolWordToNat input)) := by
  rw [addendWalkExceptional_append, O3bBad, o3bLeftWins, o3bRightWins, a3WalkBad_iff_addendWalk,
    a3WalkBad_iff_addendWalk, a3InputEnd_eq_addendWalkEnd]

/-! ## R33's predicates are R30's -/

attribute [local instance low] Classical.propDecidable

/-- R33's bad event is B1.10d's: the same 29 addends along the same walk from the first load. -/
theorem o3bBad_iff_o3bc (Q : Point) (input : List Bool) (iL iR : List (List Bool)) :
    O3bBad Q input iL iR ↔ O3bcWalkExceptional Q input iL iR := by
  rw [o3bBad_iff_addendWalk, o3bcRightAddends_eq_a3]
  rfl

/-- R33's O rows are B1.10d's. -/
theorem o3bORow_iff_o3bc (Q : Point) (input : List Bool) : O3bORow Q input ↔ O3bcORow Q input := Iff.rfl

theorem o3bBad_indicator_eq (Q : Point) (input : List Bool) (iL iR : List (List Bool)) :
    (if ¬ O3bORow Q input ∧ O3bBad Q input iL iR then (1:ℝ) else 0) =
      (if ¬ O3bcORow Q input ∧ O3bcWalkExceptional Q input iL iR then (1:ℝ) else 0) := by
  have hb := o3bBad_iff_o3bc Q input iL iR
  have ho := o3bORow_iff_o3bc Q input
  by_cases h1 : O3bORow Q input
  · rw [if_neg (fun h => h.1 h1), if_neg (fun h => h.1 (ho.mp h1))]
  · by_cases h2 : O3bBad Q input iL iR
    · rw [if_pos ⟨h1, h2⟩, if_pos ⟨fun h => h1 (ho.mpr h), hb.mp h2⟩]
    · rw [if_neg (fun h => h2 h.2), if_neg (fun h => h2 (hb.mpr h.2))]

/-- The O-row count of R33's form is R30's. -/
theorem o3bORowMass_eq (Q : Point) : o3bORowMass Q = (o3bcORowCount Q : ℝ) := by
  rw [o3bcORowCount_real]
  unfold o3bORowMass
  apply congrArg List.sum
  apply List.map_congr_left
  intro input _
  by_cases h : O3bORow Q input
  · rw [if_pos h, if_pos ((o3bORow_iff_o3bc Q input).mp h)]
  · rw [if_neg h, if_neg (fun h' => h ((o3bORow_iff_o3bc Q input).mpr h'))]

/-- The bad-word count of R33's form is R30's. -/
theorem o3bBadMass_eq (Q : Point) : o3bBadMass Q = (o3bcBadCount Q : ℝ) := by
  rw [o3bcBadCount_real]
  unfold o3bBadMass o3bInSum
  apply congrArg List.sum; apply List.map_congr_left; intro input _
  apply congrArg List.sum; apply List.map_congr_left; intro iL _
  apply congrArg List.sum; apply List.map_congr_left; intro iR _
  exact o3bBad_indicator_eq Q input iL iR

/-! ## O3b's success and certificate -/

/-- **O3b's success** (B1.10g): for every public key `Q = d • G`, `Q ≠ 0`, the protected decoder accepts one O3b round
with probability at least 99/100. -/
theorem o3bEntry_success (Q : Point) (d : Nat) (hn : Q ≠ 0) (hd : Q = d • G) :
    (99:ℝ) / 100 ≤ Instrument.bornMass ((o3bEntry.instantiate Q).run.filter
      (fun b => (verifiedCandidate o3bLayout Q b.history).isSome)) (ket zeroBasisState) := by
  apply o3bEntry_success_of_counts Q d hn hd
  · rw [o3bORowMass_eq]
    exact_mod_cast o3bcORowCount_le Q
  · rw [o3bBadMass_eq]
    have h := o3bcBadCountBound_holds Q
    unfold O3bcBadCountBound at h
    calc (o3bcBadCount Q : ℝ) ≤ ((2 ^ 457 : ℕ) : ℝ) := Nat.cast_le.mpr h
      _ = 2 ^ 457 := by rw [Nat.cast_pow, Nat.cast_ofNat]
  · intro h0
    rw [o3bBadMass_eq]
    rcases o3bc_oRow_dichotomy Q with hO | hz
    · have h := o3bcORowBadCountBound_holds Q d hd hO
      unfold O3bcORowBadCountBound at h
      calc (o3bcBadCount Q : ℝ) ≤ ((2 ^ 280 : ℕ) : ℝ) := Nat.cast_le.mpr h
        _ = 2 ^ 280 := by rw [Nat.cast_pow, Nat.cast_ofNat]
    · exfalso
      apply h0
      rw [o3bORowMass_eq, hz, Nat.cast_zero]

/-- Non-vacuity: the generator `Q = G` (`d = 1`) meets the hypotheses. -/
theorem o3bEntry_success_generator :
    (99:ℝ) / 100 ≤ Instrument.bornMass ((o3bEntry.instantiate G).run.filter
      (fun b => (verifiedCandidate o3bLayout G b.history).isSome)) (ket zeroBasisState) :=
  o3bEntry_success G 1 G_ne_zero (one_nsmul G).symm

/-- **O3b's one-round certificate** (B1.10g): the protected certificate with `⟨855, 14796419403, 877975227⟩`. -/
theorem o3bEntry_certificate_unconditional : Certificate officialLimits o3bLayout o3bEntry o3bBounds :=
  o3bEntry_certificate_of_success o3bEntry_success

/-- The declared score is the T-model bound. -/
theorem o3bEntry_declaredScore : declaredScore o3bBounds = 14796419403 := rfl

/-- O3b's bounds are below R19's (A3's one-round certificate) in all three columns. -/
theorem o3bBounds_lt_a3Bounds :
    o3bBounds.qubits < a3Bounds.qubits ∧ o3bBounds.tModel < a3Bounds.tModel ∧
      o3bBounds.measurements < a3Bounds.measurements := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

end
end ShorECDLP.Paper2607_13816.ChallengeMigration
