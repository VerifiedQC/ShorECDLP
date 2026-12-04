import ShorECDLP.Submission.«2607_13816».Challenge.O3bRoundRun
import ShorECDLP.Submission.«2607_13816».Challenge.A3Selection

/-!
# B1.10b, part 2: the protected decoder selects a Fourier event of the O3b round

This is `Challenge/A3Selection.lean` for O3b. The protected `verifiedCandidate o3bLayout Q` reads the 265 left
records `o3bLeftFine 0` and the top 203 of the 215 right records, `(o3bRightFine 0).drop 12`
(`o3bLayout_verified_isSome`). On every branch of the round these are Fourier records: the first block's 9 left
(7 right) bits and the left (right) windows' bits (`o3bTagged_readWords`). B1's windows write 30,272,702
records each, so the positions are O3b's own, not A3's. Filtering the round by the decoder is selecting a
terminal by the Fourier tags:

    (o3bEntry.instantiate Q).run.filter (decoder accepts) has the Born mass of
    o3bSelected Q (fun lhs rhs => if accept (LSB lhs.reverse) (LSB (rhs.reverse.drop 12)) then tail else [])

on `ket (zeroBasisState[836 ↦ true])` (`o3bEntry_accepted_selected`). Here `lhs` and `rhs` are the two axes'
Fourier histories, newest first.
-/

namespace ShorECDLP.Paper2607_13816.ChallengeMigration
open ShorECDLP Quantum ShorECDLP.Challenge ShorECDLP.Secp256k1

noncomputable section

attribute [local irreducible] a3FirstLookupProgram coordinateProgram yNegateProgram
  signedLookupCoordinateProgram batchedEndpointProgram measureResetWithCorrection

/-! ## The decoder -/

theorem o3bLayout_verified_isSome (Q : Point) (history : List Bool) :
    (verifiedCandidate o3bLayout Q history).isSome =
      fixedPairAccept (o3bLeftFine 0) ((o3bRightFine 0).drop 12) (wrappedPairAccept a3DecoderParams Q) history :=
  wrappedTrial_verified_isSome a3DecoderParams Q (o3bPositions 0) history

/-! ## The selected round and its tags -/

/-- The O3b round with a terminal selected by the two axes' Fourier histories (newest first). -/
noncomputable def o3bSelected (Q : Point) (terminal : List Bool → List Bool → Instrument) : Instrument :=
  a3FirstSel Q (fun hl hr => selSource (o3bLeftCall Q) a3LeftAdditionOrder hl (fun lhs =>
    selSource (o3bRightCall Q) (List.finRange 13) hr (fun rhs => terminal lhs rhs)))

theorem o3bSelected_constant (Q : Point) :
    o3bSelected Q (fun _ _ => o3bTail.run) =
      a3FirstSel Q (fun hl hr => (streamAxis (a3LeftAdditionOrder.map (o3bLeftCall Q)) hl
        (streamAxis ((List.finRange 13).map (o3bRightCall Q)) hr o3bTail)).run) := by
  unfold o3bSelected
  simp only [selSource_constant]

/-- The round's branches before the tail, with both axes' Fourier tags. -/
noncomputable def o3bTagged (Q : Point) : List ((List Bool × List Bool) × InstrumentBranch) :=
  (a3FirstTagged Q).flatMap (fun t0 =>
    (taggedSel (o3bLeftCall Q) a3LeftAdditionOrder t0.1.1).flatMap (fun tl =>
      (taggedSel (o3bRightCall Q) (List.finRange 13) t0.1.2).map (fun tr =>
        ((tl.1, tr.1), t0.2.seq (tl.2.seq tr.2)))))

theorem o3bSelected_tagged (Q : Point) (terminal : List Bool → List Bool → Instrument) :
    o3bSelected Q terminal = (o3bTagged Q).flatMap (fun t => (terminal t.1.1 t.1.2).map t.2.seq) := by
  unfold o3bSelected
  rw [a3FirstSel_tagged]
  unfold o3bTagged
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

theorem o3bLeftCall_history_length (Q : Point) (hQ : order • Q = 0) (W : A3AddWindow)
    (b : InstrumentBranch) (hb : b ∈ (o3bLeftCall Q W).run) : b.history.length = (o3bAddWindow W).count := by
  rw [← o3bLeftCall_run Q hQ W 0 Fin.elim0] at hb
  simpa only [Nat.zero_add, Nat.sub_zero] using
    straight_history_length ((o3bAddWindow W).program 0) _ Fin.elim0 b hb

theorem o3bRightCall_history_length (Q : Point) (hQ : order • Q = 0) (k : Fin 13)
    (b : InstrumentBranch) (hb : b ∈ (o3bRightCall Q k).run) : b.history.length = (o3bRightWin k).count := by
  rw [← o3bRightCall_run Q hQ k 0 Fin.elim0] at hb
  simpa only [Nat.zero_add, Nat.sub_zero] using
    straight_history_length ((o3bRightWin k).program 0) _ Fin.elim0 b hb

/-- On every tagged branch, the decoder reads the left tag's 265 bits and the top 203 of the right tag's
215 bits, whatever follows. -/
theorem o3bTagged_readWords (Q : Point) (hQ : order • Q = 0)
    (t : (List Bool × List Bool) × InstrumentBranch) (ht : t ∈ o3bTagged Q) (after : List Bool) :
    readWord (t.2.history ++ after) (o3bLeftFine 0) = some (fourierWordLSB t.1.1.reverse) ∧
    readWord (t.2.history ++ after) ((o3bRightFine 0).drop 12) =
      some (fourierWordLSB (t.1.2.reverse.drop 12)) := by
  unfold o3bTagged at ht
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
  obtain ⟨lbits, hlt, hltag⟩ := taggedSel_transcript (o3bLeftCall Q) o3bAddWindow a3LeftAdditionOrder
    (fun W _ b hb => o3bLeftCall_history_length Q hQ W b hb) _ tl htl
  obtain ⟨rbits, hrt, hrtag⟩ := taggedSel_transcript (o3bRightCall Q) o3bRightWin (List.finRange 13)
    (fun k _ b hb => o3bRightCall_history_length Q hQ k b hb) _ tr htr
  have hLW : a3LeftAdditionOrder.map o3bAddWindow = o3bLeftAdditions := rfl
  have hRW : (List.finRange 13).map o3bRightWin = o3bRightAxisWindows := o3bRightAxisWindows_eq.symm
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
    simp only [o3bLeftFine, Nat.zero_add]
    apply positions_append_bits
    · have h := actual_bits_range a.history bl (br ++ (tl.2.history ++ (tr.2.history ++ after)))
      rw [hla, hl] at h
      simpa only [List.append_assoc] using h
    · have h := hlt.actual_bits (a.history ++ bl ++ br) (tr.2.history ++ after)
      simp only [List.length_append, hla, hl, hr] at h
      simpa only [List.append_assoc] using h
  · apply readWord_of_actual_bits
    simp only [o3bRightFine, Nat.zero_add]
    rw [List.map_drop, positions_append_bits _ _ _ br rbits, List.map_drop]
    · have h := actual_bits_range (a.history ++ bl) br (tl.2.history ++ (tr.2.history ++ after))
      simp only [List.length_append, hla, hl, hr] at h
      simpa only [List.append_assoc] using h
    · have h := hrt.actual_bits (a.history ++ bl ++ br ++ tl.2.history) after
      simp only [List.length_append, hla, hl, hr, hlen] at h
      simpa only [List.append_assoc] using h

/-- Filtering by fixed record positions is selecting the terminal by the Fourier tags. -/
theorem o3bSelected_filter (Q : Point) (hQ : order • Q = 0) (accept : Nat → Nat → Bool) :
    (o3bSelected Q (fun _ _ => o3bTail.run)).filter
        (fun b => fixedPairAccept (o3bLeftFine 0) ((o3bRightFine 0).drop 12) accept b.history) =
      o3bSelected Q (fun lhs rhs =>
        if accept (fourierWordLSB lhs.reverse) (fourierWordLSB (rhs.reverse.drop 12)) then o3bTail.run else []) := by
  rw [o3bSelected_tagged, o3bSelected_tagged, List.filter_flatMap]
  apply List.flatMap_congr
  intro t ht
  have hp (b : InstrumentBranch) :
      fixedPairAccept (o3bLeftFine 0) ((o3bRightFine 0).drop 12) accept (t.2.seq b).history =
        accept (fourierWordLSB t.1.1.reverse) (fourierWordLSB (t.1.2.reverse.drop 12)) := by
    have h := o3bTagged_readWords Q hQ t ht b.history
    simp only [fixedPairAccept, InstrumentBranch.seq, h.1, h.2, Option.bind_some, Option.map_some,
      Option.getD_some]
  rw [List.filter_map]
  simp only [Function.comp_def, hp]
  split <;> simp_all

/-- The accepted mass of the O3b entry is the mass of the round with the decoder's event as its terminal. -/
theorem o3bEntry_accepted_selected (Q : Point) (hQ : order • Q = 0) :
    Instrument.bornMass ((o3bEntry.instantiate Q).run.filter
        (fun b => (verifiedCandidate o3bLayout Q b.history).isSome)) (ket zeroBasisState) =
      (o3bSelected Q (fun lhs rhs =>
        if wrappedPairAccept a3DecoderParams Q (fourierWordLSB lhs.reverse) (fourierWordLSB (rhs.reverse.drop 12))
        then o3bTail.run else [])).bornMass (ket (zeroBasisState[836 ↦ true])) := by
  rw [o3bEntry_instantiate, o3bRound_run Q hQ, ← o3bSelected_constant]
  simp only [o3bLayout_verified_isSome]
  rw [unitary_seq_filter [.X 836] _
      (fixedPairAccept (o3bLeftFine 0) ((o3bRightFine 0).drop 12) (wrappedPairAccept a3DecoderParams Q)),
    o3bSelected_filter Q hQ, unitary_done_seq_bornMass]
  have hx : Quantum.run [.X 836] (ket zeroBasisState) = ket (zeroBasisState[836 ↦ true]) := by
    simp [Quantum.run, applyGate_ket, onKet, zeroBasisState]
  rw [hx]

end
end ShorECDLP.Paper2607_13816.ChallengeMigration
