import ShorECDLP.Submission.«2607_13816».Challenge.A3RoundRun

/-!
# A3.3d, part 6: the protected decoder selects a Fourier event

The protected `verifiedCandidate a3Layout Q` reads the 265 left records `a3LeftFine 0` and the top 203 of the
215 right records, `(a3RightFine 0).drop 12` (`a3Layout_verified_isSome`). On every branch of the round these
are Fourier records: the first block's 9 left (7 right) bits and the left (right) windows' bits
(`a3Tagged_readWords`). So filtering the round by the decoder is selecting a terminal by the Fourier tags:

    (a3Entry.instantiate Q).run.filter (decoder accepts) has the Born mass of
    a3Selected Q (fun lhs rhs => if accept (LSB lhs.reverse) (LSB (rhs.reverse.drop 12)) then tail else [])

on `ket (zeroBasisState[836 ↦ true])` (`a3Entry_accepted_selected`). Here `lhs` and `rhs` are the two axes'
Fourier histories, newest first.
-/

namespace ShorECDLP.Paper2607_13816.ChallengeMigration
open ShorECDLP Quantum ShorECDLP.Challenge ShorECDLP.Secp256k1

noncomputable section

attribute [local irreducible] a3FirstLookupProgram coordinateProgram yNegateProgram
  signedLookupCoordinateProgram batchedEndpointProgram batchedResetWires measureResetWithCorrection

/-! ## The decoder -/

theorem a3Layout_verified_isSome (Q : Point) (history : List Bool) :
    (verifiedCandidate a3Layout Q history).isSome =
      fixedPairAccept (a3LeftFine 0) ((a3RightFine 0).drop 12) (wrappedPairAccept a3DecoderParams Q) history :=
  wrappedTrial_verified_isSome a3DecoderParams Q (a3Positions 0) history

/-! ## The selected round and its tags -/

/-- The A3 round with a terminal selected by the two axes' Fourier histories (newest first). -/
noncomputable def a3Selected (Q : Point) (terminal : List Bool → List Bool → Instrument) : Instrument :=
  a3FirstSel Q (fun hl hr => selSource (a3LeftCall Q) a3LeftAdditionOrder hl (fun lhs =>
    selSource (a3RightCall Q) (List.finRange 13) hr (fun rhs => terminal lhs rhs)))

theorem a3Selected_constant (Q : Point) :
    a3Selected Q (fun _ _ => a3Tail.run) =
      a3FirstSel Q (fun hl hr => (streamAxis (a3LeftAdditionOrder.map (a3LeftCall Q)) hl
        (streamAxis ((List.finRange 13).map (a3RightCall Q)) hr a3Tail)).run) := by
  unfold a3Selected
  simp only [selSource_constant]

/-- The first block's branches with their Fourier tags (newest first). -/
noncomputable def a3FirstTagged (Q : Point) : List ((List Bool × List Bool) × InstrumentBranch) :=
  (AdaptiveCircuit.unitary (streamAddress.map Gate.H) .done).run.flatMap (fun h0 =>
    (physicalPointLookup (a3FirstTable Q)).run.flatMap (fun a =>
      (fourierOutcomes 9).flatMap (fun bl => (fourierOutcomes 7).map (fun br =>
        ((bl.reverse, br.reverse), h0.seq (a.seq ⟨bl ++ br, a3FirstFourierBranch bl br⟩))))))

theorem a3FirstSel_tagged (Q : Point) (next : List Bool → List Bool → Instrument) :
    a3FirstSel Q next = (a3FirstTagged Q).flatMap (fun t => (next t.1.1 t.1.2).map t.2.seq) := by
  unfold a3FirstSel a3FirstFourierInst a3FirstTagged Instrument.seq
  simp only [List.flatMap_assoc, List.flatMap_map, List.map_flatMap, List.map_map, Function.comp_def]
  apply List.flatMap_congr
  intro h0 _
  apply List.flatMap_congr
  intro a _
  apply List.flatMap_congr
  intro bl _
  apply List.flatMap_congr
  intro br _
  apply List.map_congr_left
  intro c _
  rw [branch_seq_assoc, branch_seq_assoc]

/-- The round's branches before the tail, with both axes' Fourier tags. -/
noncomputable def a3Tagged (Q : Point) : List ((List Bool × List Bool) × InstrumentBranch) :=
  (a3FirstTagged Q).flatMap (fun t0 =>
    (taggedSel (a3LeftCall Q) a3LeftAdditionOrder t0.1.1).flatMap (fun tl =>
      (taggedSel (a3RightCall Q) (List.finRange 13) t0.1.2).map (fun tr =>
        ((tl.1, tr.1), t0.2.seq (tl.2.seq tr.2)))))

theorem a3Selected_tagged (Q : Point) (terminal : List Bool → List Bool → Instrument) :
    a3Selected Q terminal = (a3Tagged Q).flatMap (fun t => (terminal t.1.1 t.1.2).map t.2.seq) := by
  unfold a3Selected
  rw [a3FirstSel_tagged]
  unfold a3Tagged
  simp only [selSource_tagged, List.flatMap_assoc, List.flatMap_map, List.map_flatMap, List.map_map,
    Function.comp_def]
  apply List.flatMap_congr
  intro t0 _
  apply List.flatMap_congr
  intro tl _
  apply List.flatMap_congr
  intro tr _
  apply List.map_congr_left
  intro c _
  rw [branch_seq_assoc, branch_seq_assoc]

/-! ## The decoder positions read the tags -/

theorem a3LeftCall_history_length (Q : Point) (hQ : order • Q = 0) (W : A3AddWindow)
    (b : InstrumentBranch) (hb : b ∈ (a3LeftCall Q W).run) : b.history.length = (a3AdditionWindow W).count := by
  rw [← a3LeftCall_run Q hQ W 0 Fin.elim0] at hb
  simpa only [Nat.zero_add, Nat.sub_zero] using
    straight_history_length ((a3AdditionWindow W).program 0) _ Fin.elim0 b hb

theorem a3RightCall_history_length (Q : Point) (hQ : order • Q = 0) (k : Fin 13)
    (b : InstrumentBranch) (hb : b ∈ (a3RightCall Q k).run) : b.history.length = (a3RightWin k).count := by
  rw [← a3RightCall_run Q hQ k 0 Fin.elim0] at hb
  simpa only [Nat.zero_add, Nat.sub_zero] using
    straight_history_length ((a3RightWin k).program 0) _ Fin.elim0 b hb

theorem positions_append_bits (history : List Bool) (xs ys : List Nat) (bx by' : List Bool)
    (hx : xs.map (fun i => history[i]?) = bx.map some) (hy : ys.map (fun i => history[i]?) = by'.map some) :
    (xs ++ ys).map (fun i => history[i]?) = (bx ++ by').map some := by
  rw [List.map_append, List.map_append, hx, hy]

/-- On every tagged branch, the decoder reads the left tag's 265 bits and the top 203 of the right tag's
215 bits, whatever follows. -/
theorem a3Tagged_readWords (Q : Point) (hQ : order • Q = 0)
    (t : (List Bool × List Bool) × InstrumentBranch) (ht : t ∈ a3Tagged Q) (after : List Bool) :
    readWord (t.2.history ++ after) (a3LeftFine 0) = some (fourierWordLSB t.1.1.reverse) ∧
    readWord (t.2.history ++ after) ((a3RightFine 0).drop 12) =
      some (fourierWordLSB (t.1.2.reverse.drop 12)) := by
  unfold a3Tagged at ht
  obtain ⟨t0, ht0, ht⟩ := List.mem_flatMap.mp ht
  obtain ⟨tl, htl, ht⟩ := List.mem_flatMap.mp ht
  obtain ⟨tr, htr, rfl⟩ := List.mem_map.mp ht
  unfold a3FirstTagged at ht0
  obtain ⟨h0, hh0, ht0⟩ := List.mem_flatMap.mp ht0
  obtain ⟨a, ha, ht0⟩ := List.mem_flatMap.mp ht0
  obtain ⟨bl, hbl, ht0⟩ := List.mem_flatMap.mp ht0
  obtain ⟨br, hbr, rfl⟩ := List.mem_map.mp ht0
  rw [AdaptiveCircuit.run_unitary_done, List.mem_singleton] at hh0
  subst hh0
  have hla := a3FirstLookup_records Q hQ a ha
  have hl : bl.length = 9 := (fourierOutcomes_mem 9 bl).mp hbl
  have hr : br.length = 7 := (fourierOutcomes_mem 7 br).mp hbr
  obtain ⟨lbits, hlt, hltag⟩ := taggedSel_transcript (a3LeftCall Q) a3AdditionWindow a3LeftAdditionOrder
    (fun W _ b hb => a3LeftCall_history_length Q hQ W b hb) _ tl htl
  obtain ⟨rbits, hrt, hrtag⟩ := taggedSel_transcript (a3RightCall Q) a3RightWin (List.finRange 13)
    (fun k _ b hb => a3RightCall_history_length Q hQ k b hb) _ tr htr
  have hLW : a3LeftAdditionOrder.map a3AdditionWindow = a3LeftAdditions := rfl
  have hRW : (List.finRange 13).map a3RightWin = a3RightAxisWindows := a3RightAxisWindows_eq.symm
  rw [hLW] at hlt
  rw [hRW] at hrt
  have hlen := hlt.history_length
  dsimp only at hltag hrtag ⊢
  rw [hltag, hrtag]
  simp only [List.reverse_append, List.reverse_reverse]
  have hfull : (((⟨[], Quantum.run (streamAddress.map Gate.H)⟩ : InstrumentBranch).seq
      (a.seq ⟨bl ++ br, a3FirstFourierBranch bl br⟩)).seq (tl.2.seq tr.2)).history ++ after =
      a.history ++ (bl ++ (br ++ (tl.2.history ++ (tr.2.history ++ after)))) := by
    simp only [InstrumentBranch.seq, List.nil_append, List.append_assoc]
  rw [hfull]
  constructor
  · apply readWord_of_actual_bits
    simp only [a3LeftFine, Nat.zero_add]
    apply positions_append_bits
    · have h := actual_bits_range a.history bl (br ++ (tl.2.history ++ (tr.2.history ++ after)))
      rw [hla, hl] at h
      simpa only [List.append_assoc] using h
    · have h := hlt.actual_bits (a.history ++ bl ++ br) (tr.2.history ++ after)
      simp only [List.length_append, hla, hl, hr] at h
      simpa only [List.append_assoc] using h
  · apply readWord_of_actual_bits
    simp only [a3RightFine, Nat.zero_add]
    rw [List.map_drop, positions_append_bits _ _ _ br rbits, List.map_drop]
    · have h := actual_bits_range (a.history ++ bl) br (tl.2.history ++ (tr.2.history ++ after))
      simp only [List.length_append, hla, hl, hr] at h
      simpa only [List.append_assoc] using h
    · have h := hrt.actual_bits (a.history ++ bl ++ br ++ tl.2.history) after
      simp only [List.length_append, hla, hl, hr, hlen] at h
      simpa only [List.append_assoc] using h

/-- Filtering by fixed record positions is selecting the terminal by the Fourier tags. -/
theorem a3Selected_filter (Q : Point) (hQ : order • Q = 0) (accept : Nat → Nat → Bool) :
    (a3Selected Q (fun _ _ => a3Tail.run)).filter
        (fun b => fixedPairAccept (a3LeftFine 0) ((a3RightFine 0).drop 12) accept b.history) =
      a3Selected Q (fun lhs rhs =>
        if accept (fourierWordLSB lhs.reverse) (fourierWordLSB (rhs.reverse.drop 12)) then a3Tail.run else []) := by
  rw [a3Selected_tagged, a3Selected_tagged, List.filter_flatMap]
  apply List.flatMap_congr
  intro t ht
  have hp (b : InstrumentBranch) :
      fixedPairAccept (a3LeftFine 0) ((a3RightFine 0).drop 12) accept (t.2.seq b).history =
        accept (fourierWordLSB t.1.1.reverse) (fourierWordLSB (t.1.2.reverse.drop 12)) := by
    have h := a3Tagged_readWords Q hQ t ht b.history
    simp only [fixedPairAccept, InstrumentBranch.seq, h.1, h.2, Option.bind_some, Option.map_some,
      Option.getD_some]
  rw [List.filter_map]
  simp only [Function.comp_def, hp]
  split <;> simp_all

theorem unitary_seq_filter (c : Circuit) (J : Instrument) (p : List Bool → Bool) :
    ((AdaptiveCircuit.unitary c .done).run.seq J).filter (fun b => p b.history) =
      (AdaptiveCircuit.unitary c .done).run.seq (J.filter (fun b => p b.history)) := by
  rw [AdaptiveCircuit.run_unitary_done]
  unfold Instrument.seq
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.filter_map]
  congr 1

/-- The accepted mass of the A3 entry is the mass of the round with the decoder's event as its terminal. -/
theorem a3Entry_accepted_selected (Q : Point) (hQ : order • Q = 0) :
    Instrument.bornMass ((a3Entry.instantiate Q).run.filter
        (fun b => (verifiedCandidate a3Layout Q b.history).isSome)) (ket zeroBasisState) =
      (a3Selected Q (fun lhs rhs =>
        if wrappedPairAccept a3DecoderParams Q (fourierWordLSB lhs.reverse) (fourierWordLSB (rhs.reverse.drop 12))
        then a3Tail.run else [])).bornMass (ket (zeroBasisState[836 ↦ true])) := by
  rw [a3Entry_instantiate, a3Round_run Q hQ, ← a3Selected_constant]
  simp only [a3Layout_verified_isSome]
  rw [unitary_seq_filter [.X 836] _
      (fixedPairAccept (a3LeftFine 0) ((a3RightFine 0).drop 12) (wrappedPairAccept a3DecoderParams Q)),
    a3Selected_filter Q hQ, unitary_done_seq_bornMass]
  have hx : Quantum.run [.X 836] (ket zeroBasisState) = ket (zeroBasisState[836 ↦ true]) := by
    simp [Quantum.run, applyGate_ket, onKet, zeroBasisState]
  rw [hx]

end
end ShorECDLP.Paper2607_13816.ChallengeMigration
