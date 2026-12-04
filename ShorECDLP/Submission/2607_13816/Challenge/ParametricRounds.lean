import ShorECDLP.Submission.«2607_13816».Challenge.FinalCertificate
import ShorECDLP.Submission.«2607_13816».RetryThreshold

/-!
# Parametric round count for the streaming entry

`streamingEntry` runs `batchedOuterPlan.round` 56 times, and `batchedOuterPlan.layout` decodes
56 trials. Round `r` is read at offset `r * stride`, so no round depends on the total count.
This file states the construction for any count `R ≤ 56`, which is the protected decoder's
trial cap. It proves the protected certificate for every `26 ≤ R ≤ 56` from the 163/1000
single-round bound and the sharp retry threshold `independentRetry_guarantee_iff`, and then
instantiates `R = 26`. At `R = 56` the general objects are the upstream ones, and the upstream
certificate is re-derived through the general path.
-/

namespace ShorECDLP.Paper2607_13816.ChallengeMigration
open Quantum ShorECDLP.Challenge Secp256k1
attribute [local irreducible] batchedOuterPlan actualRoundSource

/-! ## Decoder layout for `R` rounds -/

/-- Decoder positions of round `r`: the formula of `OuterPlan.positions`, without `r < 56`. -/
def OuterPlan.roundPositions {n : Nat} (p : OuterPlan n) (r : Nat) :
    TrialPositions legacyDecoderParams where
  left := ⟨(axisPositions p.left.toList (r*p.stride)).toArray,
    by simp [axisPositions_length, legacyDecoderParams]⟩
  right := ⟨(axisPositions p.right.toList (r*p.stride+axisCount p.left.toList)).toArray,
    by simp [axisPositions_length, legacyDecoderParams]⟩

/-- The protected wrapped-shift layout that decodes the first `R` rounds. -/
def OuterPlan.layoutOf {n : Nat} (p : OuterPlan n) (R : Nat) (hR : R ≤ 56) : DecodeLayout :=
  ⟨.wrappedShift, legacyDecoderParams, List.ofFn (fun r : Fin R => p.roundPositions r.val),
    by rw [List.length_ofFn]; exact hR⟩

/-- At `R = 56` this is the upstream layout. -/
theorem OuterPlan.layoutOf_56 {n : Nat} (p : OuterPlan n) : p.layoutOf 56 le_rfl = p.layout :=
  rfl

/-- The 26-round layout. -/
def OuterPlan.layout26 {n : Nat} (p : OuterPlan n) : DecodeLayout := p.layoutOf 26 (by decide)

/-! ## The protected decoder tests the independent retry event of `R` rounds -/

theorem OuterPlan.verified_repeat_event_of {n : Nat} (p : OuterPlan n) (R : Nat) (hR : R ≤ 56)
    (Q : Point) (history : List Bool) :
    (verifiedCandidate (p.layoutOf R hR) Q history).isSome =
      planRepeatAccept p (wrappedPairAccept legacyDecoderParams Q) R history := by
  rw [OuterPlan.layoutOf, wrappedLayout_verified_any]
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, List.mem_ofFn, planRepeatAccept, List.mem_range]
  constructor
  · rintro ⟨pos, ⟨r, rfl⟩, hr⟩
    exact ⟨r.val, r.isLt, by
      simpa only [OuterPlan.roundPositions, Vector.toList, List.toList_toArray, planRoundAccept]
        using hr⟩
  · rintro ⟨r, hr, haccept⟩
    exact ⟨p.roundPositions r, ⟨⟨r, hr⟩, rfl⟩, by
      simpa only [OuterPlan.roundPositions, Vector.toList, List.toList_toArray, planRoundAccept]
        using haccept⟩

theorem actualCompiledRepeat_verified_event_of (R : Nat) (hR : R ≤ 56) (Q : Point)
    (hQ : order • Q=0) (b : InstrumentBranch)
    (hb : b ∈ ((batchedOuterPlan.repeat R 0).instantiate (readConstant coefficientAt Q)
      Fin.elim0).run) :
    (verifiedCandidate (batchedOuterPlan.layoutOf R hR) Q b.history).isSome =
      !repeatWindowFailed (actualRoundSource Q)
        (actualRoundFixedAccept (wrappedPairAccept legacyDecoderParams Q)) R b.history := by
  rw [OuterPlan.verified_repeat_event_of]
  have hh := planRepeatAccept_retry Q hQ (wrappedPairAccept legacyDecoderParams Q) R b
    (by rwa [batchedOuterPlan_repeat_run Q hQ] at hb)
  have he : actualRoundFixedAccept (wrappedPairAccept legacyDecoderParams Q) =
      planRoundAccept batchedOuterPlan (wrappedPairAccept legacyDecoderParams Q) 0 :=
    funext (actualRoundFixedAccept_eq _)
  rw [he]
  exact hh

/-- The protected final decoder accepts with exactly the independent retry probability. -/
theorem actualCompiledRepeat_verified_mass_of (R : Nat) (hR : R ≤ 56) (Q : Point)
    (hQ : order • Q=0) (hn : Q≠0) :
    Instrument.bornMass
      ((((batchedOuterPlan.repeat R 0).instantiate (readConstant coefficientAt Q) Fin.elim0).run).filter
        (fun b => (verifiedCandidate (batchedOuterPlan.layoutOf R hR) Q b.history).isSome))
        (ket zeroBasisState) =
      independentRetrySuccessProbability
        (Instrument.bornMass ((actualRoundSource Q).run.filter
          (fun b => actualRoundFixedAccept (wrappedPairAccept legacyDecoderParams Q) b.history))
          (ket zeroBasisState)) R := by
  have he := List.filter_congr (actualCompiledRepeat_verified_event_of R hR Q hQ)
  rw [he]
  exact actualCompiledRepeat_retry_mass Q hQ hn R 0 Fin.elim0 _

/-- Every count from 26 up to the decoder cap reaches 99/100, by the sharp retry threshold. -/
theorem actualCompiledRepeat_success_of_round_of (R : Nat) (h26 : 26 ≤ R) (hR : R ≤ 56)
    (Q : Point) (hQ : order • Q=0) (hn : Q≠0)
    (h : (163:ℝ)/1000 ≤ Instrument.bornMass ((actualRoundSource Q).run.filter
      (fun b => actualRoundFixedAccept (wrappedPairAccept legacyDecoderParams Q) b.history))
      (ket zeroBasisState)) :
    (99:ℝ)/100 ≤ Instrument.bornMass
      ((((batchedOuterPlan.repeat R 0).instantiate (readConstant coefficientAt Q) Fin.elim0).run).filter
        (fun b => (verifiedCandidate (batchedOuterPlan.layoutOf R hR) Q b.history).isSome))
        (ket zeroBasisState) := by
  rw [actualCompiledRepeat_verified_mass_of R hR Q hQ hn]
  exact (independentRetry_guarantee_iff R).2 h26 _ h (actualRoundAcceptedMass_le_one Q hQ)

/-! ## The `R`-round entry -/

/-- The fixed producer with `R` rounds and the public coefficient table. -/
def streamingEntryOf (R : Nat) : StraightEntry :=
  fixedTableEntry coefficientAt (batchedOuterPlan.repeat R 0)

/-- At `R = 56` this is the upstream entry. -/
theorem streamingEntryOf_56 : streamingEntryOf 56 = streamingEntry := rfl

theorem streamingEntryOf_instantiate (R : Nat) (Q : Point) :
    (streamingEntryOf R).instantiate Q =
      (batchedOuterPlan.repeat R 0).instantiate (readConstant coefficientAt Q) Fin.elim0 :=
  fixedTableEntry_instantiate _ _ Q

private theorem resources_tModel (c : AdaptiveCircuit) : (resources c).tModel = c.tCount := rfl
private theorem resources_qubits (c : AdaptiveCircuit) : (resources c).qubits = c.qubitCount := rfl

theorem streamingEntryOf_qubitCount (R : Nat) (Q : Point) :
    ((streamingEntryOf R).instantiate Q).qubitCount ≤ 3932 := by
  rw [streamingEntryOf_instantiate]
  simpa only [AdaptiveCircuit.qubitCount, List.card_toFinset] using
    batchedOuter_qubits_le_3932 R 0 (readConstant coefficientAt Q) Fin.elim0

/-- `14393374641` is the uniform single-round T bound `batchedOuterPlan_round_t_uniform`. -/
theorem streamingEntryOf_tModel (R : Nat) (Q : Point) :
    (resources ((streamingEntryOf R).instantiate Q)).tModel ≤ R * 14393374641 := by
  rw [resources_tModel, streamingEntryOf_instantiate]
  exact batchedOuterPlan.repeat_t_le_of_round 14393374641 (readConstant coefficientAt Q)
    (batchedOuterPlan_round_t_uniform Q) R 0 Fin.elim0

/-- `860607482` is the exact round stride `batchedOuterPlan_stride`. -/
theorem streamingEntryOf_measurements (R : Nat) (Q : Point) :
    (resources ((streamingEntryOf R).instantiate Q)).measurements = R * 860607482 := by
  rw [streamingEntryOf, fixedTableEntry_measurements, Nat.zero_add, batchedOuterPlan_stride]

theorem streamingEntryOf_finalCursor (R : Nat) :
    (streamingEntryOf R).finalCursor = R * 860607482 := by
  rw [streamingEntryOf, fixedTableEntry_cursor, Nat.zero_add, batchedOuterPlan_stride]

/-- `87000054634 = 29 * 3000000000 + 54634` slots per round (`OuterPlan.repeat_slots_le`). -/
theorem streamingEntryOf_gateSlots (R : Nat) :
    (streamingEntryOf R).program.gateSlots ≤ R * 87000054634 := by
  rw [streamingEntryOf, fixedTableEntry_slots]
  exact batchedOuterPlan.repeat_slots_le 3000000000 batchedOuterPlan_windowSlots R 0

theorem streamingEntryOf_tableBudget (R : Nat) :
    (streamingEntryOf R).coefficients.length ≤ officialLimits.coefficientRows := by
  rw [streamingEntryOf, fixedTableEntry_rows]
  exact Nat.le_refl _

theorem streamingEntryOf_wellFormed (R : Nat) : (streamingEntryOf R).program.WellFormed :=
  (fixedTableEntry_wellFormed coefficientAt (batchedOuterPlan.repeat R 0)).mpr
    (batchedOuterPlan_repeat_wellFormed R 0)

theorem layoutOf_candidateBudget (R : Nat) (hR : R ≤ 56) :
    (batchedOuterPlan.layoutOf R hR).trials.length *
      decoderCandidateLimit (batchedOuterPlan.layoutOf R hR).kind
        (batchedOuterPlan.layoutOf R hR).params ≤
      officialLimits.candidateChecks :=
  streaming_candidate_budget _ rfl rfl

/-- Success of the `R`-round entry for every public key, by the protected final decoder. -/
theorem streamingEntryOf_success (R : Nat) (h26 : 26 ≤ R) (hR : R ≤ 56)
    (Q : Point) (d : Nat) (hn : Q≠0) (hd : Q=d • G) :
    (99:ℝ)/100 ≤ Instrument.bornMass
      (((streamingEntryOf R).instantiate Q).run.filter
        (fun b => (verifiedCandidate (batchedOuterPlan.layoutOf R hR) Q b.history).isSome))
      (ket zeroBasisState) := by
  rw [streamingEntryOf_instantiate]
  exact actualCompiledRepeat_success_of_round_of R h26 hR Q (publicPoint_order Q d hd) hn
    (streamingRound_success Q d hn hd)

/-- Declared bounds for `R` rounds: the qubit bound, and the single-round T bound and
record stride times `R`. -/
def streamingBoundsOf (R : Nat) : Bounds := ⟨3932, R * 14393374641, R * 860607482⟩

/-- The protected certificate for every round count from 26 to the decoder cap 56. -/
theorem streamingEntryOf_certificate (R : Nat) (h26 : 26 ≤ R) (hR : R ≤ 56) :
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
    rw [resources_qubits]
    exact streamingEntryOf_qubitCount R Q
  success := streamingEntryOf_success R h26 hR

/-! ## The 26-round entry -/

/-- The fixed 26-round producer. -/
def streamingEntry26 : StraightEntry := streamingEntryOf 26

/-- Upper bounds for 26 rounds: `374227740666 = 26 * 14393374641` and
`22375794532 = 26 * 860607482`. The qubit bound is not an exact cardinality claim. -/
def streamingBounds26 : Bounds := ⟨3932, 374227740666, 22375794532⟩

theorem streamingEntry26_qubitCount (Q : Point) :
    (streamingEntry26.instantiate Q).qubitCount ≤ 3932 :=
  streamingEntryOf_qubitCount 26 Q

theorem streamingEntry26_tModel (Q : Point) :
    (resources (streamingEntry26.instantiate Q)).tModel ≤ 374227740666 :=
  (streamingEntryOf_tModel 26 Q).trans (by norm_num)

theorem streamingEntry26_measurements (Q : Point) :
    (resources (streamingEntry26.instantiate Q)).measurements = 22375794532 :=
  (streamingEntryOf_measurements 26 Q).trans (by norm_num)

theorem streamingEntry26_finalCursor : streamingEntry26.finalCursor = 22375794532 :=
  (streamingEntryOf_finalCursor 26).trans (by norm_num)

theorem streamingEntry26_gateSlots : streamingEntry26.program.gateSlots ≤ 2262001420484 :=
  (streamingEntryOf_gateSlots 26).trans (by norm_num)

/-- The 26-round record count fits under the frozen `main` measurement cap 47471340504. -/
theorem streamingEntry26_finalCursor_le_frozen_main :
    streamingEntry26.finalCursor ≤ 47471340504 := by
  rw [streamingEntry26_finalCursor]
  norm_num

/-- Success of the actual fixed 26-round entry, measured by the protected final decoder. -/
theorem streamingEntry26_success (Q : Point) (d : Nat) (hn : Q≠0) (hd : Q=d • G) :
    (99:ℝ)/100 ≤ Instrument.bornMass
      ((streamingEntry26.instantiate Q).run.filter
        (fun b => (verifiedCandidate batchedOuterPlan.layout26 Q b.history).isSome))
      (ket zeroBasisState) :=
  streamingEntryOf_success 26 le_rfl (by decide) Q d hn hd

/-- Unconditional protected certificate for the actual fixed 26-round streaming submission. -/
theorem streamingEntry26_certificate_unconditional :
    Certificate officialLimits batchedOuterPlan.layout26 streamingEntry26 streamingBounds26 :=
  streamingEntryOf_certificate 26 le_rfl (by decide)

/-! ## At `R = 56` the general path gives the upstream certificate -/

theorem streamingBoundsOf_56 : streamingBoundsOf 56 = streamingBounds := rfl

/-- The upstream 56-round certificate, re-derived through the parametric path. -/
theorem streamingEntry_certificate_via_rounds :
    Certificate officialLimits batchedOuterPlan.layout streamingEntry streamingBounds := by
  have h := streamingEntryOf_certificate 56 (by decide) le_rfl
  rwa [OuterPlan.layoutOf_56, streamingEntryOf_56, streamingBoundsOf_56] at h

end ShorECDLP.Paper2607_13816.ChallengeMigration
