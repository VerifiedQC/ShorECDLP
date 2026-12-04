import ShorECDLP.Submission.«2607_13816».Challenge.O3bSelection
import ShorECDLP.Submission.«2607_13816».Challenge.A3IdealMass
import ShorECDLP.Submission.«2607_13816».Challenge.B1Window

/-!
# B1.10b, part 3: the selected O3b round has the ideal path mass

This is `Challenge/A3IdealMass.lean` for O3b. All arithmetic records are summed out: the first lookup's
65,535 records by `a3FirstSel_mass` (A3's first block, unchanged), and every window's by `selSource_mass`
(A3's per-axis chain for any window family, `Challenge/A3Axis.lean`). The coherent ideal of an O3b window is
B1's basis map `b1WindowState` under the window's key, coherent on `BatchedPointReady` for every key
(`b1OddSource_coherent`, R13), and the right ones are followed by A3's offset gates. What remains is a sum over
the Fourier outputs of the first block (`bl`, `br`) and of the two axes (paths `lp`, `rp`) of the terminal's mass
on the branch state `o3bBranchState Q bl br lp rp` (`o3bSelected_mass`, `o3bEntry_accepted_paths`).

Unlike A3's chain, no hypothesis `Q ≠ 0` is needed: B1's windows are coherent on every ready state.
-/

namespace ShorECDLP.Paper2607_13816.ChallengeMigration
open ShorECDLP Quantum ShorECDLP.Challenge ShorECDLP.Secp256k1

noncomputable section

attribute [local irreducible] fourierOutcomes a3FirstLookupProgram coordinateProgram yNegateProgram
  signedLookupCoordinateProgram batchedEndpointProgram measureResetWithCorrection

/-! ## The ideals and their coherence -/

/-- O3b's left ideal: B1's basis map of the window's R0 template under the window's key. -/
noncomputable def o3bLeftIdeal (Q : Point) (W : A3AddWindow) : State →ₗ[ℂ] State :=
  Finsupp.lmapDomain ℂ ℂ (b1WindowState (W.key Q) W.template)

/-- O3b's right ideal `k`: B1's basis map of R0's right window 12 − k, then the offset gates of its bank. -/
noncomputable def o3bRightIdeal (Q : Point) (k : Fin 13) : State →ₗ[ℂ] State :=
  (Quantum.run (offsetGateList 12 a3BankWires.toList (7 + 16 * k.val))).comp
    (Finsupp.lmapDomain ℂ ℂ (b1WindowState Q (a3RightTemplate k)))

/-- `BatchedPointReady` is kept by the bank's H layer and every Fourier branch on the bank. -/
theorem batchedPointReady_bankValid : BankValid BatchedPointReady :=
  ⟨fun ψ hψ => bankStable_prepare batchedPointReady_bankStable streamAddress (fun _ h => h) ψ hψ,
   fun prior bits ψ hψ => bankStable_fourierBranch batchedPointReady_bankStable .inverse streamAddress.reverse
     (fun v hv => by simpa only [List.mem_reverse] using hv) prior bits ψ hψ⟩

theorem o3bLeft_coherent (Q : Point) (ws : List A3AddWindow) :
    WindowsCoherent (o3bLeftCall Q) (o3bLeftIdeal Q) BatchedPointReady ws := by
  intro W _
  exact ⟨b1OddSource_coherent (W.key Q) W.template,
    fun ψ hψ => lmapDomain_supported (fun s hs => b1WindowState_ready (W.key Q) W.template s hs) ψ hψ⟩

theorem o3bRight_coherent (Q : Point) (ws : List (Fin 13)) :
    WindowsCoherent (o3bRightCall Q) (o3bRightIdeal Q) BatchedPointReady ws := by
  intro k _
  refine ⟨(b1OddSource_coherent Q (a3RightTemplate k)).seq
      (CoherentlyImplementsOn.unitary _ (fun _ => True)) (fun _ _ _ _ => trivial), ?_⟩
  intro ψ hψ
  rw [o3bRightIdeal, LinearMap.comp_apply]
  exact offsetGateList_supported _ _ _ _ _
    (lmapDomain_supported (fun s hs => b1WindowState_ready Q (a3RightTemplate k) s hs) ψ hψ)

/-- A3's first state is supported on ready states (its window validity includes readiness). -/
theorem a3FirstState_pointReady (Q : Point) (bl br : List Bool) :
    SupportedOn BatchedPointReady (a3FirstState Q bl br) :=
  fun s hs => (a3FirstState_supported Q bl br s hs).1

/-! ## The branch state and the selected mass -/

/-- The branch state of the O3b round for fixed Fourier outputs: A3's first state, then B1's windows. -/
noncomputable def o3bBranchState (Q : Point) (bl br : List Bool) (lp : List (A3AddWindow × List Bool))
    (rp : List (Fin 13 × List Bool)) : State :=
  axisBranch (o3bRightIdeal Q) rp br.reverse (axisBranch (o3bLeftIdeal Q) lp bl.reverse (a3FirstState Q bl br))

/-- The selected round's mass is the terminal's mass on the branch states, summed over all Fourier outputs. -/
theorem o3bSelected_mass (Q : Point) (hQ : order • Q = 0)
    (terminal : List Bool → List Bool → Instrument) :
    (o3bSelected Q terminal).bornMass (ket a3BaseState) =
      ((fourierOutcomes 9).map (fun bl => ((fourierOutcomes 7).map (fun br =>
        ((outputPaths a3LeftAdditionOrder).map (fun lp =>
          ((outputPaths (List.finRange 13)).map (fun rp =>
            (terminal ((lp.map Prod.snd).flatten.reverse ++ bl.reverse)
              ((rp.map Prod.snd).flatten.reverse ++ br.reverse)).bornMass
              (o3bBranchState Q bl br lp rp))).sum)).sum)).sum)).sum := by
  rw [o3bSelected, a3FirstSel_mass Q hQ _ _ (supportedOn_ket _ _ a3BaseState_input),
    a3FirstFourierInst_mass]
  apply congrArg List.sum
  apply List.map_congr_left
  intro bl _
  apply congrArg List.sum
  apply List.map_congr_left
  intro br _
  have hψ := a3FirstState_pointReady Q bl br
  have hm := selSource_mass (o3bLeftCall Q) (o3bLeftIdeal Q) BatchedPointReady batchedPointReady_bankValid
    a3LeftAdditionOrder (o3bLeft_coherent Q _) bl.reverse
    (fun lhs => selSource (o3bRightCall Q) (List.finRange 13) br.reverse (fun rhs => terminal lhs rhs))
    (a3FirstState Q bl br) hψ
  have hc := selIdeal_terminal_congr (o3bLeftIdeal Q) BatchedPointReady batchedPointReady_bankValid
    a3LeftAdditionOrder (fun W h => (o3bLeft_coherent Q _ W h).2) bl.reverse
    (fun lhs => selSource (o3bRightCall Q) (List.finRange 13) br.reverse (fun rhs => terminal lhs rhs))
    (fun lhs => selIdeal (o3bRightIdeal Q) (List.finRange 13) br.reverse (fun rhs => terminal lhs rhs))
    (fun lhs φ hφ => selSource_mass (o3bRightCall Q) (o3bRightIdeal Q) BatchedPointReady
      batchedPointReady_bankValid (List.finRange 13) (o3bRight_coherent Q _) br.reverse _ φ hφ)
    (a3FirstState Q bl br) hψ
  change (selSource (o3bLeftCall Q) a3LeftAdditionOrder bl.reverse
    (fun lhs => selSource (o3bRightCall Q) (List.finRange 13) br.reverse (fun rhs => terminal lhs rhs))).bornMass
      (a3FirstState Q bl br) = _
  rw [hm, hc, selIdeal_paths_mass]
  apply congrArg List.sum
  apply List.map_congr_left
  intro lp _
  rw [selIdeal_paths_mass]
  rfl

/-- A unitary prefix moves into the state (R0's private `unitary_prefix_mass`, `IdealDistribution.lean`). -/
private theorem o3b_unitary_prefix_mass (c : Circuit) (tail : AdaptiveCircuit) (ψ : State) :
    (AdaptiveCircuit.unitary c tail).run.bornMass ψ = tail.run.bornMass (Quantum.run c ψ) := by
  simp only [AdaptiveCircuit.run, Instrument.bornMass, List.map_map, Function.comp_def]
  rfl

/-- B1's tail keeps the mass: `X 836` is unitary and the reset of `resetWires` sums its records out. -/
theorem o3bTail_mass (ψ : State) : o3bTail.run.bornMass ψ = normSq ψ := by
  calc
    _ = (measureResetWithCorrection resetWires (fun _ => [])).run.bornMass
        (Quantum.run [.X 836] ψ) := o3b_unitary_prefix_mass _ _ _
    _ = normSq (Quantum.run [.X 836] ψ) := resetRegister_mass _ _
    _ = normSq ψ := normSq_run _ (by simp [CircuitWellFormed, Gate.WellFormed]) ψ

/-- The accepted mass of the O3b entry as a sum over Fourier outputs of the branch masses. -/
theorem o3bEntry_accepted_paths (Q : Point) (hQ : order • Q = 0) :
    Instrument.bornMass ((o3bEntry.instantiate Q).run.filter
        (fun b => (verifiedCandidate o3bLayout Q b.history).isSome)) (ket zeroBasisState) =
      ((fourierOutcomes 9).map (fun bl => ((fourierOutcomes 7).map (fun br =>
        ((outputPaths a3LeftAdditionOrder).map (fun lp =>
          ((outputPaths (List.finRange 13)).map (fun rp =>
            if wrappedPairAccept a3DecoderParams Q (fourierWordLSB (bl ++ (lp.map Prod.snd).flatten))
                (fourierWordLSB ((br ++ (rp.map Prod.snd).flatten).drop 12))
            then normSq (o3bBranchState Q bl br lp rp) else 0)).sum)).sum)).sum)).sum := by
  rw [o3bEntry_accepted_selected Q hQ, show zeroBasisState[836 ↦ true] = a3BaseState from rfl,
    o3bSelected_mass Q hQ]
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
  · exact o3bTail_mass _
  · rfl

end
end ShorECDLP.Paper2607_13816.ChallengeMigration
