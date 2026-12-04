import ShorECDLP.Submission.«2607_13816».Challenge.ParametricRounds
import ShorECDLP.Submission.«2607_13816».OrderFinding.AveragedVerified

/-!
# Eight rounds from the averaged per-round bound (A2, stage 1)

`reducedVerifiedMass_lower_avg` gives `1129/2500 ≤` the single-trial verified mass. This file
transports it to the actual round, as `streamingRound_success` does for `163/1000`, proves the
sharp retry threshold for `1129/2500` (eight rounds), and builds the protected certificate for
every `8 ≤ R ≤ 56`, instantiated at `R = 8`.
-/

namespace ShorECDLP.Paper2607_13816.ChallengeMigration
open Quantum ShorECDLP.Challenge Secp256k1
attribute [local irreducible] batchedOuterPlan actualRoundSource

/-! ## The averaged bound on the actual round -/

theorem wrappedIdeal_mass_lower_avg (Q : Point) (hG : G≠0) (hQ : Q≠0) (hrQ : order • Q=0)
    (d : Nat) (hQd : Q=d • G) :
    (1129:ℝ)/2500 ≤ reducedRawIdealFourierEventMass G Q
      (fun xy => wrappedPairAccept legacyDecoderParams Q (fourierWordLSB xy.1)
        (fourierWordLSB xy.2)) := by
  rw [wrappedIdeal_mass_eq Q hG hQ hrQ, reducedRawIdealDecoder_eq Q hG hQ hrQ d hQd,
    reducedPhysicalVerifiedMass_eq Q hG hQ hrQ d hQd]
  exact reducedVerifiedMass_lower_avg_numeric Q d hQd

/-- Actual single-round accepted mass, with the protected decoder: the averaged bound. -/
theorem streamingRound_success_avg (Q : Point) (d : Nat) (hn : Q≠0) (hd : Q=d • G) :
    (1129:ℝ)/2500 ≤ Instrument.bornMass ((actualRoundSource Q).run.filter
      (fun b => actualRoundFixedAccept (wrappedPairAccept legacyDecoderParams Q) b.history))
      (ket zeroBasisState) := by
  have hQ := publicPoint_order Q d hd
  rw [actualRoundSource_fixedPair_mass Q hQ hn, selectedIdealTwoAxes_event_eq Q hQ hn]
  exact wrappedIdeal_mass_lower_avg Q G_ne_zero hn hQ d hd

/-! ## The sharp retry threshold for `1129/2500` -/

/-- Eight independent rounds are necessary and sufficient for 99/100, given only the
single-trial bound `1129/2500`. The universal quantifier includes the endpoint. -/
theorem independentRetry_guarantee_iff_avg (trials : ℕ) :
    (∀ p : ℝ, 1129 / 2500 ≤ p → p ≤ 1 →
      99 / 100 ≤ independentRetrySuccessProbability p trials) ↔ 8 ≤ trials := by
  have mono : Monotone (independentRetrySuccessProbability (1129 / 2500)) := by
    intro m n hmn
    unfold independentRetrySuccessProbability
    exact sub_le_sub_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) hmn) _
  constructor
  · intro guarantee
    by_contra! h
    have h7 := (guarantee (1129 / 2500) le_rfl (by norm_num)).trans
      (mono (show trials ≤ 7 by omega))
    norm_num [independentRetrySuccessProbability] at h7
  · intro htrials p hp hp₁
    calc
      (99 / 100 : ℝ) ≤ independentRetrySuccessProbability (1129 / 2500) 8 := by
        norm_num [independentRetrySuccessProbability]
      _ ≤ independentRetrySuccessProbability (1129 / 2500) trials := mono htrials
      _ ≤ independentRetrySuccessProbability p trials :=
        independentRetrySuccessProbability_mono trials hp₁ hp

/-! ## The `R`-round entry for `8 ≤ R ≤ 56` -/

theorem actualCompiledRepeat_success_of_round_avg (R : Nat) (h8 : 8 ≤ R) (hR : R ≤ 56)
    (Q : Point) (hQ : order • Q=0) (hn : Q≠0)
    (h : (1129:ℝ)/2500 ≤ Instrument.bornMass ((actualRoundSource Q).run.filter
      (fun b => actualRoundFixedAccept (wrappedPairAccept legacyDecoderParams Q) b.history))
      (ket zeroBasisState)) :
    (99:ℝ)/100 ≤ Instrument.bornMass
      ((((batchedOuterPlan.repeat R 0).instantiate (readConstant coefficientAt Q) Fin.elim0).run).filter
        (fun b => (verifiedCandidate (batchedOuterPlan.layoutOf R hR) Q b.history).isSome))
        (ket zeroBasisState) := by
  rw [actualCompiledRepeat_verified_mass_of R hR Q hQ hn]
  exact (independentRetry_guarantee_iff_avg R).2 h8 _ h (actualRoundAcceptedMass_le_one Q hQ)

/-- Success of the `R`-round entry for every public key, by the protected final decoder. -/
theorem streamingEntryOf_success_avg (R : Nat) (h8 : 8 ≤ R) (hR : R ≤ 56)
    (Q : Point) (d : Nat) (hn : Q≠0) (hd : Q=d • G) :
    (99:ℝ)/100 ≤ Instrument.bornMass
      (((streamingEntryOf R).instantiate Q).run.filter
        (fun b => (verifiedCandidate (batchedOuterPlan.layoutOf R hR) Q b.history).isSome))
      (ket zeroBasisState) := by
  rw [streamingEntryOf_instantiate]
  exact actualCompiledRepeat_success_of_round_avg R h8 hR Q (publicPoint_order Q d hd) hn
    (streamingRound_success_avg Q d hn hd)

private theorem resources_qubits_eq (c : AdaptiveCircuit) :
    (resources c).qubits = c.qubitCount := rfl

/-- Every field of the protected certificate for `R ≤ 56` rounds except success. -/
theorem streamingEntryOf_certificate_of_success (R : Nat) (hR : R ≤ 56)
    (hsuccess : ∀ (Q : Point) (d : Nat), Q ≠ 0 → Q = d • G →
      (99 : ℝ) / 100 ≤ Instrument.bornMass
        (((streamingEntryOf R).instantiate Q).run.filter
          (fun b => (verifiedCandidate (batchedOuterPlan.layoutOf R hR) Q b.history).isSome))
        (ket zeroBasisState)) :
    Certificate officialLimits (batchedOuterPlan.layoutOf R hR) (streamingEntryOf R)
      (streamingBoundsOf R) where
  gateBudget := by
    have h := streamingEntryOf_gateSlots R
    simp only [officialLimits]
    omega
  recordBudget := by
    rw [streamingEntryOf_finalCursor]
    simp only [officialLimits]
    omega
  tableBudget := streamingEntryOf_tableBudget R
  candidateBudget := layoutOf_candidateBudget R hR
  wellFormed := streamingEntryOf_wellFormed R
  resources := fun Q => by
    refine ⟨?_, streamingEntryOf_tModel R Q, (streamingEntryOf_measurements R Q).le⟩
    rw [resources_qubits_eq]
    exact streamingEntryOf_qubitCount R Q
  success := hsuccess

/-- The protected certificate for every round count from 8 to the decoder cap 56. -/
theorem streamingEntryOf_certificate_avg (R : Nat) (h8 : 8 ≤ R) (hR : R ≤ 56) :
    Certificate officialLimits (batchedOuterPlan.layoutOf R hR) (streamingEntryOf R)
      (streamingBoundsOf R) :=
  streamingEntryOf_certificate_of_success R hR (streamingEntryOf_success_avg R h8 hR)

/-! ## The 8-round entry -/

/-- The 8-round layout. -/
def OuterPlan.layout8 {n : Nat} (p : OuterPlan n) : DecodeLayout := p.layoutOf 8 (by decide)

/-- The fixed 8-round producer. -/
def streamingEntry8 : StraightEntry := streamingEntryOf 8

/-- Upper bounds for 8 rounds: `115146997128 = 8 * 14393374641` and
`6884859856 = 8 * 860607482`. The qubit bound is not an exact cardinality claim. -/
def streamingBounds8 : Bounds := ⟨3932, 115146997128, 6884859856⟩

theorem streamingEntry8_qubitCount (Q : Point) :
    (streamingEntry8.instantiate Q).qubitCount ≤ 3932 :=
  streamingEntryOf_qubitCount 8 Q

theorem streamingEntry8_tModel (Q : Point) :
    (resources (streamingEntry8.instantiate Q)).tModel ≤ 115146997128 :=
  (streamingEntryOf_tModel 8 Q).trans (by norm_num)

theorem streamingEntry8_measurements (Q : Point) :
    (resources (streamingEntry8.instantiate Q)).measurements = 6884859856 :=
  (streamingEntryOf_measurements 8 Q).trans (by norm_num)

theorem streamingEntry8_finalCursor : streamingEntry8.finalCursor = 6884859856 :=
  (streamingEntryOf_finalCursor 8).trans (by norm_num)

theorem streamingEntry8_gateSlots : streamingEntry8.program.gateSlots ≤ 696000437072 :=
  (streamingEntryOf_gateSlots 8).trans (by norm_num)

/-- The 8-round record count fits under the frozen `main` measurement cap 47471340504. -/
theorem streamingEntry8_finalCursor_le_frozen_main :
    streamingEntry8.finalCursor ≤ 47471340504 := by
  rw [streamingEntry8_finalCursor]
  norm_num

/-- Success of the actual fixed 8-round entry, measured by the protected final decoder. -/
theorem streamingEntry8_success (Q : Point) (d : Nat) (hn : Q≠0) (hd : Q=d • G) :
    (99:ℝ)/100 ≤ Instrument.bornMass
      ((streamingEntry8.instantiate Q).run.filter
        (fun b => (verifiedCandidate batchedOuterPlan.layout8 Q b.history).isSome))
      (ket zeroBasisState) :=
  streamingEntryOf_success_avg 8 le_rfl (by decide) Q d hn hd

/-- Unconditional protected certificate for the actual fixed 8-round streaming submission. -/
theorem streamingEntry8_certificate_unconditional :
    Certificate officialLimits batchedOuterPlan.layout8 streamingEntry8 streamingBounds8 :=
  streamingEntryOf_certificate_avg 8 le_rfl (by decide)

/-- The 26-round certificate also follows from the averaged path. -/
theorem streamingEntry26_certificate_via_avg :
    Certificate officialLimits batchedOuterPlan.layout26 streamingEntry26 streamingBounds26 :=
  streamingEntryOf_certificate_avg 26 (by decide) (by decide)

end ShorECDLP.Paper2607_13816.ChallengeMigration
