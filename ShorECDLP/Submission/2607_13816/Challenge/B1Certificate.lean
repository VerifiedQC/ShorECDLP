import ShorECDLP.Submission.«2607_13816».Challenge.B1Loss
import ShorECDLP.Submission.«2607_13816».Challenge.B1Resources
import ShorECDLP.Submission.«2607_13816».Challenge.B1ZeroBranch

/-!
# B1.8: the protected certificate of B1's entry (R5 + B1: 855 qubits, six rounds)

B1.4 (`B1Resources.lean`, R23) proves every `Certificate` field of `streamingEntryB1Of R` except
`success`, and B1's zero-branch lemma (`B1ZeroBranch.lean`). B1.7 (`B1Loss.lean`, R24) bounds B1's
single round below by R0's: `b1Round_success_sextic`, ≥ 273/500 − 2^-100 for every public key.
This file closes the success field, following R0's parametric chain (`ParametricRounds.lean`,
`AveragedRoundsSix.lean`) with B1's round in place of R0's:

- **Records and round 0.** Every branch of `b1RoundSource` records one stride (`b1RoundSource_records`),
  and B1's fixed single-round acceptance is the plan's round-0 acceptance (`b1RoundFixedAccept_eq`).
- **The protected decoder.** On every branch of the compiled `R`-round program, the protected
  `verifiedCandidate` of B1's `R`-trial layout accepts exactly when some round accepts
  (`b1CompiledRepeat_verified_event_of`). Its accepted mass is the independent retry probability of
  B1's single round (`b1CompiledRepeat_verified_mass_of`, from `repeatWindowSuccess_mass` with B1's
  zero-branch lemma and total mass).
- **The threshold.** Six rounds reach 99/100 from `273/500 − 2^-100` (`b1_retry_sextic`, through 545/1000).
- **Certificates.** `streamingEntryB1Of_certificate` for every `6 ≤ R ≤ 56`, and its instances
  `streamingEntryB1_6_certificate_unconditional` (⟨855, 85,717,269,846, 5,086,215,054⟩),
  `streamingEntryB1_8_certificate_unconditional` and `streamingEntryB1_26_certificate_unconditional`.
-/

namespace ShorECDLP.Paper2607_13816.ChallengeMigration
open Quantum ShorECDLP.Challenge Secp256k1

attribute [local irreducible] b1OuterPlan b1RoundSource streamingEntryB1Of

/-! ## 1. Records and the positions of round 0 -/

private theorem b1_round_records_length {n : Nat} (p : OuterPlan n)
    (read : ConstantBit n → Bool) (b : InstrumentBranch)
    (hb : b ∈ ((p.round 0).instantiate read Fin.elim0).run) :
    b.history.length = p.stride := by
  have h := straight_history_length _ read Fin.elim0 b hb
  simpa only [Nat.zero_add, Nat.sub_zero] using h

/-- Every branch of B1's round records exactly one round stride. -/
theorem b1RoundSource_records (Q : Point) (hQ : order • Q = 0)
    (b : InstrumentBranch) (hb : b ∈ (b1RoundSource Q).run) :
    b.history.length = b1OuterPlan.stride := by
  rw [← b1OuterPlan_round_run Q hQ 0 Fin.elim0] at hb
  exact b1_round_records_length _ _ b hb

private theorem b1_roundAccept_zero {n : Nat} (p : OuterPlan n) (accept : Nat → Nat → Bool)
    (history : List Bool) :
    fixedPairAccept (p.positions ⟨0, by decide⟩).left.toList
      (p.positions ⟨0, by decide⟩).right.toList accept history =
        planRoundAccept p accept 0 history := by
  simp only [OuterPlan.positions, Vector.toList, List.toList_toArray, Nat.zero_mul, planRoundAccept]

/-- B1's single-round acceptance is the plan's round-0 acceptance. -/
theorem b1RoundFixedAccept_eq (accept : Nat → Nat → Bool) (history : List Bool) :
    b1RoundFixedAccept accept history = planRoundAccept b1OuterPlan accept 0 history :=
  b1_roundAccept_zero _ accept history

/-! ## 2. The protected decoder on B1's rounds -/

/-- The plan's `count`-round acceptance is the independent-retry event of B1's round. -/
theorem b1PlanRepeatAccept_retry (Q : Point) (hQ : order • Q = 0)
    (accept : Nat → Nat → Bool) (count : Nat) (b : InstrumentBranch)
    (hb : b ∈ (repeatWindowProgram (b1RoundSource Q) count).run) :
    planRepeatAccept b1OuterPlan accept count b.history =
      !repeatWindowFailed (b1RoundSource Q) (planRoundAccept b1OuterPlan accept 0) count b.history := by
  induction count generalizing b with
  | zero => rfl
  | succ count ih =>
    rw [repeatWindowProgram, AdaptiveCircuit.run_seq] at hb
    obtain ⟨a, ha, hc⟩ := List.mem_flatMap.mp hb
    obtain ⟨c, hcRun, rfl⟩ := List.mem_map.mp hc
    rw [show (a.seq c).history = a.history ++ c.history from rfl,
      planRepeatAccept_cons _ _ count _ _ (b1RoundSource_records Q hQ a ha), ih c hcRun]
    simp only [repeatWindowFailed, consumeAdaptiveHistory_run _ a ha,
      List.length_append, Nat.add_sub_cancel_right, List.take_left, Bool.not_and, Bool.not_not]

/-- The protected decoder of B1's `R`-trial layout tests the independent retry event of
`b1RoundSource` with B1's fixed single-round acceptance. -/
theorem b1CompiledRepeat_verified_event_of (R : Nat) (hR : R ≤ 56) (Q : Point)
    (hQ : order • Q = 0) (b : InstrumentBranch)
    (hb : b ∈ ((b1OuterPlan.repeat R 0).instantiate (readConstant b1CoefficientAt Q)
      Fin.elim0).run) :
    (verifiedCandidate (b1OuterPlan.layoutOf R hR) Q b.history).isSome =
      !repeatWindowFailed (b1RoundSource Q)
        (b1RoundFixedAccept (wrappedPairAccept legacyDecoderParams Q)) R b.history := by
  rw [OuterPlan.verified_repeat_event_of]
  have hh := b1PlanRepeatAccept_retry Q hQ (wrappedPairAccept legacyDecoderParams Q) R b
    (by rwa [b1OuterPlan_repeat_run Q hQ] at hb)
  have he : b1RoundFixedAccept (wrappedPairAccept legacyDecoderParams Q) =
      planRoundAccept b1OuterPlan (wrappedPairAccept legacyDecoderParams Q) 0 :=
    funext (b1RoundFixedAccept_eq _)
  rw [he]
  exact hh

/-- Repeating B1's round succeeds with the independent retry probability (B1's zero-branch
lemma and total mass, R23). -/
theorem b1CompiledRepeat_retry_mass (Q : Point) (hQ : order • Q = 0)
    (count start : Nat) (history : Fin start → Bool) (accept : List Bool → Bool) :
    Instrument.bornMass
      ((((b1OuterPlan.repeat count start).instantiate (readConstant b1CoefficientAt Q) history).run).filter
        (fun b => !repeatWindowFailed (b1RoundSource Q) accept count b.history)) (ket zeroBasisState) =
      independentRetrySuccessProbability
        (Instrument.bornMass ((b1RoundSource Q).run.filter (fun b => accept b.history))
          (ket zeroBasisState)) count := by
  rw [b1OuterPlan_repeat_run Q hQ count start history]
  exact repeatWindowSuccess_mass _ accept (b1RoundSource_zero_branch Q hQ) (b1RoundSource_total Q hQ)
    count

/-- **The protected decoder's accepted mass** for B1's `R`-round program is exactly the
independent retry probability of B1's single round. -/
theorem b1CompiledRepeat_verified_mass_of (R : Nat) (hR : R ≤ 56) (Q : Point) (hQ : order • Q = 0) :
    Instrument.bornMass
      ((((b1OuterPlan.repeat R 0).instantiate (readConstant b1CoefficientAt Q) Fin.elim0).run).filter
        (fun b => (verifiedCandidate (b1OuterPlan.layoutOf R hR) Q b.history).isSome))
        (ket zeroBasisState) =
      independentRetrySuccessProbability
        (Instrument.bornMass ((b1RoundSource Q).run.filter
          (fun b => b1RoundFixedAccept (wrappedPairAccept legacyDecoderParams Q) b.history))
          (ket zeroBasisState)) R := by
  have he := List.filter_congr (b1CompiledRepeat_verified_event_of R hR Q hQ)
  rw [he]
  exact b1CompiledRepeat_retry_mass Q hQ R 0 Fin.elim0 _

theorem b1RoundAcceptedMass_le_one (Q : Point) (hQ : order • Q = 0) :
    Instrument.bornMass ((b1RoundSource Q).run.filter
      (fun b => b1RoundFixedAccept (wrappedPairAccept legacyDecoderParams Q) b.history))
      (ket zeroBasisState) ≤ 1 :=
  (Instrument.bornMass_filter_le _ _ _).trans_eq (b1RoundSource_total Q hQ)

/-! ## 3. The retry threshold for B1's round bound -/

/-- Six or more independent rounds reach 99/100 from B1's round bound `273/500 − 2^-100`
(via `545/1000`, since `1 − (91/200)^6 ≥ 99/100`). -/
theorem b1_retry_sextic (trials : ℕ) (h6 : 6 ≤ trials) (p : ℝ)
    (hp : (273:ℝ)/500 - 1 / 2 ^ 100 ≤ p) (hp1 : p ≤ 1) :
    99 / 100 ≤ independentRetrySuccessProbability p trials := by
  have hp' : (545:ℝ)/1000 ≤ p := le_trans (by norm_num) hp
  have mono : Monotone (independentRetrySuccessProbability (545 / 1000)) := by
    intro m n hmn
    unfold independentRetrySuccessProbability
    exact sub_le_sub_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) hmn) _
  calc (99 / 100 : ℝ) ≤ independentRetrySuccessProbability (545 / 1000) 6 := by
        norm_num [independentRetrySuccessProbability]
    _ ≤ independentRetrySuccessProbability (545 / 1000) trials := mono h6
    _ ≤ independentRetrySuccessProbability p trials :=
        independentRetrySuccessProbability_mono trials hp1 hp'

/-! ## 4. The certificates -/

/-- **The success field** of B1's `R`-round entry, for `6 ≤ R ≤ 56` and every public key. -/
theorem streamingEntryB1Of_success (R : Nat) (h6 : 6 ≤ R) (hR : R ≤ 56)
    (Q : Point) (d : Nat) (hn : Q ≠ 0) (hd : Q = d • G) :
    (99:ℝ)/100 ≤ Instrument.bornMass
      (((streamingEntryB1Of R).instantiate Q).run.filter
        (fun b => (verifiedCandidate (b1OuterPlan.layoutOf R hR) Q b.history).isSome))
      (ket zeroBasisState) := by
  have hQ := publicPoint_order Q d hd
  rw [streamingEntryB1Of_instantiate, b1CompiledRepeat_verified_mass_of R hR Q hQ]
  exact b1_retry_sextic R h6 _ (b1Round_success_sextic Q d hn hd) (b1RoundAcceptedMass_le_one Q hQ)

/-- The protected certificate of B1's entry for every round count from 6 to the decoder cap. -/
theorem streamingEntryB1Of_certificate (R : Nat) (h6 : 6 ≤ R) (hR : R ≤ 56) :
    Certificate officialLimits (b1OuterPlan.layoutOf R hR) (streamingEntryB1Of R)
      (streamingBoundsB1Of R) :=
  streamingEntryB1Of_certificate_of_success R hR (streamingEntryB1Of_success R h6 hR)

/-- **The six-round B1 certificate (R5 + B1)**: 855 qubits, T-model ≤ 85,717,269,846,
5,086,215,054 records, success ≥ 99/100 for every public key. -/
theorem streamingEntryB1_6_certificate_unconditional :
    Certificate officialLimits (b1OuterPlan.layoutOf 6 (by decide)) (streamingEntryB1Of 6)
      streamingBoundsB1_6 :=
  streamingEntryB1_6_certificate_of_success (streamingEntryB1Of_success 6 le_rfl (by decide))

/-- The declared bounds of the eight-round B1 entry. -/
def streamingBoundsB1_8 : Bounds := ⟨855, 114289693128, 6781620072⟩

theorem streamingBoundsB1_8_eq : streamingBoundsB1_8 = streamingBoundsB1Of 8 := rfl

/-- The eight-round B1 certificate. -/
theorem streamingEntryB1_8_certificate_unconditional :
    Certificate officialLimits (b1OuterPlan.layoutOf 8 (by decide)) (streamingEntryB1Of 8)
      streamingBoundsB1_8 :=
  streamingEntryB1Of_certificate 8 (by decide) (by decide)

/-- The declared bounds of the 26-round B1 entry. -/
def streamingBoundsB1_26 : Bounds := ⟨855, 371441502666, 22040265234⟩

theorem streamingBoundsB1_26_eq : streamingBoundsB1_26 = streamingBoundsB1Of 26 := rfl

/-- The 26-round B1 certificate. -/
theorem streamingEntryB1_26_certificate_unconditional :
    Certificate officialLimits (b1OuterPlan.layoutOf 26 (by decide)) (streamingEntryB1Of 26)
      streamingBoundsB1_26 :=
  streamingEntryB1Of_certificate 26 (by decide) (by decide)

/-! ## 5. The scoreboard numbers, as theorems -/

theorem streamingBoundsB1_6_qubits : streamingBoundsB1_6.qubits = 855 := rfl
theorem streamingBoundsB1_6_tModel : streamingBoundsB1_6.tModel = 85717269846 := rfl
theorem streamingBoundsB1_6_measurements : streamingBoundsB1_6.measurements = 5086215054 := rfl
theorem streamingEntryB1_6_rounds : (b1OuterPlan.layoutOf 6 (by decide)).trials.length = 6 := by
  simp [OuterPlan.layoutOf]

end ShorECDLP.Paper2607_13816.ChallengeMigration
