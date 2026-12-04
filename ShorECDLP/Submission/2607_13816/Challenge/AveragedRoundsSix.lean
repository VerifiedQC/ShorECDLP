import ShorECDLP.Submission.«2607_13816».Challenge.AveragedRounds
import ShorECDLP.Submission.«2607_13816».OrderFinding.AveragedVerifiedSextic

/-!
# Six rounds from the sextic averaged bound (A2, stage 2)

`reducedVerifiedMass_lower_avg_sextic_numeric` gives `273/500 ≤` the single-trial verified mass.
This file transports it to the actual round, proves the sharp retry threshold for `273/500`
(six rounds), and builds the protected certificate for every `6 ≤ R ≤ 56`, instantiated at `R = 6`.
The non-success fields come from `streamingEntryOf_certificate_of_success`.
-/

namespace ShorECDLP.Paper2607_13816.ChallengeMigration
open Quantum ShorECDLP.Challenge Secp256k1
attribute [local irreducible] batchedOuterPlan actualRoundSource

/-! ## The sextic bound on the actual round -/

theorem wrappedIdeal_mass_lower_sextic (Q : Point) (hG : G≠0) (hQ : Q≠0) (hrQ : order • Q=0)
    (d : Nat) (hQd : Q=d • G) :
    (273:ℝ)/500 ≤ reducedRawIdealFourierEventMass G Q
      (fun xy => wrappedPairAccept legacyDecoderParams Q (fourierWordLSB xy.1)
        (fourierWordLSB xy.2)) := by
  rw [wrappedIdeal_mass_eq Q hG hQ hrQ, reducedRawIdealDecoder_eq Q hG hQ hrQ d hQd,
    reducedPhysicalVerifiedMass_eq Q hG hQ hrQ d hQd]
  exact reducedVerifiedMass_lower_avg_sextic_numeric Q d hQd

/-- Actual single-round accepted mass, with the protected decoder: the sextic averaged bound. -/
theorem streamingRound_success_sextic (Q : Point) (d : Nat) (hn : Q≠0) (hd : Q=d • G) :
    (273:ℝ)/500 ≤ Instrument.bornMass ((actualRoundSource Q).run.filter
      (fun b => actualRoundFixedAccept (wrappedPairAccept legacyDecoderParams Q) b.history))
      (ket zeroBasisState) := by
  have hQ := publicPoint_order Q d hd
  rw [actualRoundSource_fixedPair_mass Q hQ hn, selectedIdealTwoAxes_event_eq Q hQ hn]
  exact wrappedIdeal_mass_lower_sextic Q G_ne_zero hn hQ d hd

/-! ## The sharp retry threshold for `273/500` -/

/-- Six independent rounds are necessary and sufficient for 99/100, given only the
single-trial bound `273/500`. The universal quantifier includes the endpoint. -/
theorem independentRetry_guarantee_iff_sextic (trials : ℕ) :
    (∀ p : ℝ, 273 / 500 ≤ p → p ≤ 1 →
      99 / 100 ≤ independentRetrySuccessProbability p trials) ↔ 6 ≤ trials := by
  have mono : Monotone (independentRetrySuccessProbability (273 / 500)) := by
    intro m n hmn
    unfold independentRetrySuccessProbability
    exact sub_le_sub_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) hmn) _
  constructor
  · intro guarantee
    by_contra! h
    have h5 := (guarantee (273 / 500) le_rfl (by norm_num)).trans
      (mono (show trials ≤ 5 by omega))
    norm_num [independentRetrySuccessProbability] at h5
  · intro htrials p hp hp₁
    calc
      (99 / 100 : ℝ) ≤ independentRetrySuccessProbability (273 / 500) 6 := by
        norm_num [independentRetrySuccessProbability]
      _ ≤ independentRetrySuccessProbability (273 / 500) trials := mono htrials
      _ ≤ independentRetrySuccessProbability p trials :=
        independentRetrySuccessProbability_mono trials hp₁ hp

/-! ## The `R`-round entry for `6 ≤ R ≤ 56` -/

theorem actualCompiledRepeat_success_of_round_sextic (R : Nat) (h6 : 6 ≤ R) (hR : R ≤ 56)
    (Q : Point) (hQ : order • Q=0) (hn : Q≠0)
    (h : (273:ℝ)/500 ≤ Instrument.bornMass ((actualRoundSource Q).run.filter
      (fun b => actualRoundFixedAccept (wrappedPairAccept legacyDecoderParams Q) b.history))
      (ket zeroBasisState)) :
    (99:ℝ)/100 ≤ Instrument.bornMass
      ((((batchedOuterPlan.repeat R 0).instantiate (readConstant coefficientAt Q) Fin.elim0).run).filter
        (fun b => (verifiedCandidate (batchedOuterPlan.layoutOf R hR) Q b.history).isSome))
        (ket zeroBasisState) := by
  rw [actualCompiledRepeat_verified_mass_of R hR Q hQ hn]
  exact (independentRetry_guarantee_iff_sextic R).2 h6 _ h (actualRoundAcceptedMass_le_one Q hQ)

/-- Success of the `R`-round entry for every public key, by the protected final decoder. -/
theorem streamingEntryOf_success_sextic (R : Nat) (h6 : 6 ≤ R) (hR : R ≤ 56)
    (Q : Point) (d : Nat) (hn : Q≠0) (hd : Q=d • G) :
    (99:ℝ)/100 ≤ Instrument.bornMass
      (((streamingEntryOf R).instantiate Q).run.filter
        (fun b => (verifiedCandidate (batchedOuterPlan.layoutOf R hR) Q b.history).isSome))
      (ket zeroBasisState) := by
  rw [streamingEntryOf_instantiate]
  exact actualCompiledRepeat_success_of_round_sextic R h6 hR Q (publicPoint_order Q d hd) hn
    (streamingRound_success_sextic Q d hn hd)

/-- The protected certificate for every round count from 6 to the decoder cap 56. -/
theorem streamingEntryOf_certificate_sextic (R : Nat) (h6 : 6 ≤ R) (hR : R ≤ 56) :
    Certificate officialLimits (batchedOuterPlan.layoutOf R hR) (streamingEntryOf R)
      (streamingBoundsOf R) :=
  streamingEntryOf_certificate_of_success R hR (streamingEntryOf_success_sextic R h6 hR)

/-! ## The 6-round entry -/

/-- The 6-round layout. -/
def OuterPlan.layout6 {n : Nat} (p : OuterPlan n) : DecodeLayout := p.layoutOf 6 (by decide)

/-- The fixed 6-round producer. -/
def streamingEntry6 : StraightEntry := streamingEntryOf 6

/-- Upper bounds for 6 rounds: `86360247846 = 6 * 14393374641` and
`5163644892 = 6 * 860607482`. The qubit bound is not an exact cardinality claim. -/
def streamingBounds6 : Bounds := ⟨3932, 86360247846, 5163644892⟩

theorem streamingEntry6_qubitCount (Q : Point) :
    (streamingEntry6.instantiate Q).qubitCount ≤ 3932 :=
  streamingEntryOf_qubitCount 6 Q

theorem streamingEntry6_tModel (Q : Point) :
    (resources (streamingEntry6.instantiate Q)).tModel ≤ 86360247846 :=
  (streamingEntryOf_tModel 6 Q).trans (by norm_num)

theorem streamingEntry6_measurements (Q : Point) :
    (resources (streamingEntry6.instantiate Q)).measurements = 5163644892 :=
  (streamingEntryOf_measurements 6 Q).trans (by norm_num)

theorem streamingEntry6_finalCursor : streamingEntry6.finalCursor = 5163644892 :=
  (streamingEntryOf_finalCursor 6).trans (by norm_num)

theorem streamingEntry6_gateSlots : streamingEntry6.program.gateSlots ≤ 522000327804 :=
  (streamingEntryOf_gateSlots 6).trans (by norm_num)

/-- The 6-round record count fits under the frozen `main` measurement cap 47471340504. -/
theorem streamingEntry6_finalCursor_le_frozen_main :
    streamingEntry6.finalCursor ≤ 47471340504 := by
  rw [streamingEntry6_finalCursor]
  norm_num

/-- Success of the actual fixed 6-round entry, measured by the protected final decoder. -/
theorem streamingEntry6_success (Q : Point) (d : Nat) (hn : Q≠0) (hd : Q=d • G) :
    (99:ℝ)/100 ≤ Instrument.bornMass
      ((streamingEntry6.instantiate Q).run.filter
        (fun b => (verifiedCandidate batchedOuterPlan.layout6 Q b.history).isSome))
      (ket zeroBasisState) :=
  streamingEntryOf_success_sextic 6 le_rfl (by decide) Q d hn hd

/-- Unconditional protected certificate for the actual fixed 6-round streaming submission. -/
theorem streamingEntry6_certificate_unconditional :
    Certificate officialLimits batchedOuterPlan.layout6 streamingEntry6 streamingBounds6 :=
  streamingEntryOf_certificate_sextic 6 le_rfl (by decide)

/-- The 8-round certificate also follows from the sextic path. -/
theorem streamingEntry8_certificate_via_sextic :
    Certificate officialLimits batchedOuterPlan.layout8 streamingEntry8 streamingBounds8 :=
  streamingEntryOf_certificate_sextic 8 (by decide) (by decide)

end ShorECDLP.Paper2607_13816.ChallengeMigration
