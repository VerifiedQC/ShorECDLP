import ShorECDLP.Submission.«2607_13816».Challenge.A3Selection

/-!
# A3.3d, part 7: the selected round has the ideal path mass

All arithmetic records are summed out: the lookup's 65,535 records by `a3FirstSel_mass`, and every window's by
`selSource_mass` (left windows under their keys, right windows with their offset gates). What remains is a sum
over the Fourier outputs of the first block (`bl`, `br`) and of the two axes (paths `lp`, `rp`) of the terminal's
mass on the ideal branch state `a3BranchState Q bl br lp rp` (`a3Selected_mass`).
-/

namespace ShorECDLP.Paper2607_13816.ChallengeMigration
open ShorECDLP Quantum ShorECDLP.Challenge ShorECDLP.Secp256k1

noncomputable section

attribute [local irreducible] fourierOutcomes a3FirstLookupProgram coordinateProgram yNegateProgram
  signedLookupCoordinateProgram batchedEndpointProgram batchedResetWires measureResetWithCorrection

/-- The base state: the query flag set, everything else clear. -/
def a3BaseState : BasisState := zeroBasisState[836 ↦ true]

theorem a3BaseState_input : FirstWindowInput a3BaseState := firstWindowInput_start

theorem a3BaseState_clean : Clean streamAddress a3BaseState := by
  intro v hv
  have hb : 855 ≤ v := by simpa [streamAddress, List.mem_range'_1] using (And.left (by
    simpa [streamAddress, List.mem_range'_1] using hv : 855 ≤ v ∧ v < 855 + 16))
  simp [a3BaseState, upd, zeroBasisState, show v ≠ 836 by dsimp only [Wire] at *; omega]

/-- The ideal state after the first block, for its outputs `bl` and `br`. -/
noncomputable def a3FirstState (Q : Point) (bl br : List Bool) : State :=
  a3FirstFourierBranch bl br
    (Finsupp.lmapDomain ℂ ℂ (a3FirstWindowState Q) (Quantum.run (streamAddress.map Gate.H) (ket a3BaseState)))

/-- The ideal branch state of the round for fixed Fourier outputs. -/
noncomputable def a3BranchState (Q : Point) (bl br : List Bool) (lp : List (A3AddWindow × List Bool))
    (rp : List (Fin 13 × List Bool)) : State :=
  axisBranch (a3RightIdeal Q) rp br.reverse (axisBranch (a3LeftIdeal Q) lp bl.reverse (a3FirstState Q bl br))

theorem a3FirstState_supported (Q : Point) (bl br : List Bool) :
    SupportedOn BatchedWindowValid (a3FirstState Q bl br) :=
  a3FirstFourierBranch_supported bl br _
    (a3FirstWindowState_supported Q _ (firstWindowInput_prepare _ (fun _ h => h) _
      (supportedOn_ket _ _ a3BaseState_input)))

theorem a3Left_coherent (Q : Point) (hQ : order • Q = 0) (hn : Q ≠ 0) (ws : List A3AddWindow) :
    WindowsCoherent (a3LeftCall Q) (a3LeftIdeal Q) BatchedWindowValid ws := by
  intro W _
  exact ⟨actualOddSource_coherent (W.key Q) (W.key_order Q hQ) (W.key_ne_zero Q hn) W.template,
    fun ψ hψ => actualBatchedWindowState_supported (W.key Q) (W.key_order Q hQ) (W.key_ne_zero Q hn)
      W.template ψ hψ⟩

theorem a3Right_coherent (Q : Point) (hQ : order • Q = 0) (hn : Q ≠ 0) (ws : List (Fin 13)) :
    WindowsCoherent (a3RightCall Q) (a3RightIdeal Q) BatchedWindowValid ws := by
  intro k _
  refine ⟨(actualOddSource_coherent Q hQ hn (a3RightTemplate k)).seq
      (CoherentlyImplementsOn.unitary _ (fun _ => True)) (fun _ _ _ _ => trivial), ?_⟩
  intro ψ hψ
  rw [a3RightIdeal, LinearMap.comp_apply]
  exact offsetGateList_supported _ _ _ _ _
    (actualBatchedWindowState_supported Q hQ hn (a3RightTemplate k) ψ hψ)

/-- The selected round's mass is the terminal's mass on the ideal branch states, summed over all Fourier
outputs. -/
theorem a3Selected_mass (Q : Point) (hQ : order • Q = 0) (hn : Q ≠ 0)
    (terminal : List Bool → List Bool → Instrument) :
    (a3Selected Q terminal).bornMass (ket a3BaseState) =
      ((fourierOutcomes 9).map (fun bl => ((fourierOutcomes 7).map (fun br =>
        ((outputPaths a3LeftAdditionOrder).map (fun lp =>
          ((outputPaths (List.finRange 13)).map (fun rp =>
            (terminal ((lp.map Prod.snd).flatten.reverse ++ bl.reverse)
              ((rp.map Prod.snd).flatten.reverse ++ br.reverse)).bornMass
              (a3BranchState Q bl br lp rp))).sum)).sum)).sum)).sum := by
  rw [a3Selected, a3FirstSel_mass Q hQ _ _ (supportedOn_ket _ _ a3BaseState_input),
    a3FirstFourierInst_mass]
  apply congrArg List.sum
  apply List.map_congr_left
  intro bl _
  apply congrArg List.sum
  apply List.map_congr_left
  intro br _
  have hψ := a3FirstState_supported Q bl br
  have hm := selSource_mass (a3LeftCall Q) (a3LeftIdeal Q) BatchedWindowValid batchedWindowValid_bankValid
    a3LeftAdditionOrder (a3Left_coherent Q hQ hn _) bl.reverse
    (fun lhs => selSource (a3RightCall Q) (List.finRange 13) br.reverse (fun rhs => terminal lhs rhs))
    (a3FirstState Q bl br) hψ
  have hc := selIdeal_terminal_congr (a3LeftIdeal Q) BatchedWindowValid batchedWindowValid_bankValid
    a3LeftAdditionOrder (fun W h => (a3Left_coherent Q hQ hn _ W h).2) bl.reverse
    (fun lhs => selSource (a3RightCall Q) (List.finRange 13) br.reverse (fun rhs => terminal lhs rhs))
    (fun lhs => selIdeal (a3RightIdeal Q) (List.finRange 13) br.reverse (fun rhs => terminal lhs rhs))
    (fun lhs φ hφ => selSource_mass (a3RightCall Q) (a3RightIdeal Q) BatchedWindowValid
      batchedWindowValid_bankValid (List.finRange 13) (a3Right_coherent Q hQ hn _) br.reverse _ φ hφ)
    (a3FirstState Q bl br) hψ
  change (selSource (a3LeftCall Q) a3LeftAdditionOrder bl.reverse
    (fun lhs => selSource (a3RightCall Q) (List.finRange 13) br.reverse (fun rhs => terminal lhs rhs))).bornMass
      (a3FirstState Q bl br) = _
  rw [hm, hc, selIdeal_paths_mass]
  apply congrArg List.sum
  apply List.map_congr_left
  intro lp _
  rw [selIdeal_paths_mass]
  rfl

/-- The accepted mass of the A3 entry as a sum over Fourier outputs of the ideal branch masses. -/
theorem a3Entry_accepted_paths (Q : Point) (hQ : order • Q = 0) (hn : Q ≠ 0) :
    Instrument.bornMass ((a3Entry.instantiate Q).run.filter
        (fun b => (verifiedCandidate a3Layout Q b.history).isSome)) (ket zeroBasisState) =
      ((fourierOutcomes 9).map (fun bl => ((fourierOutcomes 7).map (fun br =>
        ((outputPaths a3LeftAdditionOrder).map (fun lp =>
          ((outputPaths (List.finRange 13)).map (fun rp =>
            if wrappedPairAccept a3DecoderParams Q (fourierWordLSB (bl ++ (lp.map Prod.snd).flatten))
                (fourierWordLSB ((br ++ (rp.map Prod.snd).flatten).drop 12))
            then normSq (a3BranchState Q bl br lp rp) else 0)).sum)).sum)).sum)).sum := by
  rw [a3Entry_accepted_selected Q hQ, show zeroBasisState[836 ↦ true] = a3BaseState from rfl,
    a3Selected_mass Q hQ hn]
  apply congrArg List.sum
  apply List.map_congr_left
  intro bl _
  apply congrArg List.sum
  apply List.map_congr_left
  intro br _
  apply congrArg List.sum
  apply List.map_congr_left
  intro lp _
  apply congrArg List.sum
  apply List.map_congr_left
  intro rp _
  simp only [List.reverse_append, List.reverse_reverse]
  split_ifs
  · exact actual_terminal_mass _
  · rfl

end
end ShorECDLP.Paper2607_13816.ChallengeMigration
