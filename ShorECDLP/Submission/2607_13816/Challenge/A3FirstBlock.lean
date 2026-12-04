import ShorECDLP.Submission.«2607_13816».Challenge.A3Axis

/-!
# A3.3d, part 4: the first block of the A3 round

The first block of layout O3 (`a3FirstBlock`, A3-design §2.5) is H on the bank 855..870, the mixed first
window (the lookup of `a3FirstTable Q`), the 9 left Fourier bits on [870, …, 862] with prior [], the right
offset gates of axis indices 0..6, and the 7 right Fourier bits on [861, …, 855] with prior [].

- `a3FirstFourierBranch bl br`: the Kraus map of the two Fourier halves for outputs `bl` (9 bits) and `br` (7 bits);
- `a3FirstSel Q next`: the first block with a continuation that sees only `bl` and `br` (newest first);
  `a3FirstSel_mass` sums out the 65,535 lookup records by coherence;
- `a3First_branch_sum`: on the base state the block is a coherent sum over the 16-bit bank input `input`
  (in `streamAddress` order). The left half reads `input.reverse.take 9` (wires 870..862), the right half
  `input.reverse.drop 9` (wires 861..855) behind the offset phase, and the loaded point is
  `a3FirstTable Q (boolWordToNat input)`.

The concrete wire lists are handled through generic lemmas (`split_branch_sum`, `split_branch_supported`):
stating them directly on the concrete lists timed out in the kernel (BRIEF §10).
-/

namespace ShorECDLP.Paper2607_13816.ChallengeMigration
open ShorECDLP Quantum ShorECDLP.Challenge ShorECDLP.Secp256k1

noncomputable section

attribute [local irreducible] fourierOutcomes

/-- The source of the first window coherently loads `a3FirstTable Q` on the first window's inputs. -/
theorem a3FirstLookup_coherent (Q : Point) (hQ : order • Q = 0) :
    CoherentlyImplementsOn (physicalPointLookup (a3FirstTable Q))
      (Finsupp.lmapDomain ℂ ℂ (a3FirstWindowState Q)) FirstWindowInput := by
  have h := a3FirstWindow_coherent_input Q hQ 0 Fin.elim0
  unfold CoherentlyImplementsOn at h ⊢
  rw [a3FirstWindow_run 0 Q hQ Fin.elim0] at h
  exact h

/-- The two Fourier halves of the first block, the right half behind its offset gates. -/
noncomputable def a3FirstFourierBranch (bl br : List Bool) : State →ₗ[ℂ] State :=
  (fourierBranch .inverse a3FirstRightWires List.nil br).comp
    ((Quantum.run (offsetGateList 12 a3FirstRightWires 0)).comp
      (fourierBranch .inverse a3FirstLeftWires List.nil bl))

/-- The first block's Fourier measurements with a continuation that sees only their bits, newest first. -/
noncomputable def a3FirstFourierInst (next : List Bool → List Bool → Instrument) : Instrument :=
  (fourierOutcomes 9).flatMap (fun bl => (fourierOutcomes 7).flatMap (fun br =>
    (next bl.reverse br.reverse).map (fun b =>
      InstrumentBranch.seq ⟨bl ++ br, a3FirstFourierBranch bl br⟩ b)))

/-- The first block (H on the bank, the lookup, the two Fourier halves) with a Fourier-only continuation. -/
noncomputable def a3FirstSel (Q : Point) (next : List Bool → List Bool → Instrument) : Instrument :=
  (AdaptiveCircuit.unitary (streamAddress.map Gate.H) .done).run.seq
    ((physicalPointLookup (a3FirstTable Q)).run.seq (a3FirstFourierInst next))

/-- The 65,535 lookup records are summed out. -/
theorem a3FirstSel_mass (Q : Point) (hQ : order • Q = 0) (next : List Bool → List Bool → Instrument)
    (ψ : State) (hψ : SupportedOn FirstWindowInput ψ) :
    (a3FirstSel Q next).bornMass ψ =
      (a3FirstFourierInst next).bornMass
        (Finsupp.lmapDomain ℂ ℂ (a3FirstWindowState Q) (Quantum.run (streamAddress.map Gate.H) ψ)) := by
  rw [a3FirstSel, unitary_done_seq_bornMass]
  exact (a3FirstLookup_coherent Q hQ).terminalMass (firstWindowInput_prepare _ (fun _ h => h) ψ hψ) _

theorem a3FirstFourierInst_mass (next : List Bool → List Bool → Instrument) (ψ : State) :
    (a3FirstFourierInst next).bornMass ψ =
      ((fourierOutcomes 9).map (fun bl => ((fourierOutcomes 7).map (fun br =>
        (next bl.reverse br.reverse).bornMass (a3FirstFourierBranch bl br ψ))).sum)).sum := by
  simp only [a3FirstFourierInst, Instrument.bornMass, List.map_flatMap, List.map_map, Function.comp_def,
    InstrumentBranch.seq, LinearMap.comp_apply]
  generalize fourierOutcomes 9 = ls
  induction ls with
  | nil => rfl
  | cons bl ls ih =>
    simp only [List.flatMap_cons, List.sum_append, List.map_cons, List.sum_cons, ih]
    congr 1
    generalize fourierOutcomes 7 = rs
    induction rs with
    | nil => rfl
    | cons br rs ih' =>
      simp only [List.flatMap_cons, List.sum_append, List.map_cons, List.sum_cons, ih']

/-- A continuation replacement only needs equality on the reached states. -/
theorem a3FirstFourierInst_mass_congr (next next' : List Bool → List Bool → Instrument) (ψ : State)
    (h : ∀ bl ∈ fourierOutcomes 9, ∀ br ∈ fourierOutcomes 7,
      (next bl.reverse br.reverse).bornMass (a3FirstFourierBranch bl br ψ) =
        (next' bl.reverse br.reverse).bornMass (a3FirstFourierBranch bl br ψ)) :
    (a3FirstFourierInst next).bornMass ψ = (a3FirstFourierInst next').bornMass ψ := by
  rw [a3FirstFourierInst_mass, a3FirstFourierInst_mass]
  congr 1
  apply List.map_congr_left
  intro bl hbl
  congr 1
  apply List.map_congr_left
  intro br hbr
  exact h bl hbl br hbr


theorem a3FirstLeftWires_stream : ∀ v ∈ a3FirstLeftWires, v ∈ streamAddress := by
  decide +kernel

theorem a3FirstRightWires_stream : ∀ v ∈ a3FirstRightWires, v ∈ streamAddress := by
  decide +kernel

theorem split_branch_supported (L R : List Wire) (hL : ∀ v ∈ L, v ∈ streamAddress)
    (hR : ∀ v ∈ R, v ∈ streamAddress) (t i : Nat) (bl br : List Bool) (ψ : State)
    (hψ : SupportedOn BatchedWindowValid ψ) :
    SupportedOn BatchedWindowValid ((fourierBranch .inverse R List.nil br)
      (Quantum.run (offsetGateList t R i) (fourierBranch .inverse L List.nil bl ψ))) :=
  batchedWindowValid_fourierBranch _ _ hR _ _ _
    (offsetGateList_supported _ _ _ _ _ (batchedWindowValid_fourierBranch _ _ hL _ _ _ hψ))

theorem a3FirstFourierBranch_apply (bl br : List Bool) (ψ : State) :
    a3FirstFourierBranch bl br ψ = (fourierBranch .inverse a3FirstRightWires List.nil br)
      (Quantum.run (offsetGateList 12 a3FirstRightWires 0)
        (fourierBranch .inverse a3FirstLeftWires List.nil bl ψ)) := by
  rw [a3FirstFourierBranch, LinearMap.comp_apply, LinearMap.comp_apply]

theorem a3FirstFourierBranch_supported (bl br : List Bool) (ψ : State)
    (hψ : SupportedOn BatchedWindowValid ψ) :
    SupportedOn BatchedWindowValid (a3FirstFourierBranch bl br ψ) := by
  rw [a3FirstFourierBranch_apply]
  exact split_branch_supported _ _ a3FirstLeftWires_stream a3FirstRightWires_stream 12 0 bl br ψ hψ

theorem fourierClear_append (xs ys : List Wire) (s : BasisState) :
    fourierClear (xs ++ ys) s = fourierClear ys (fourierClear xs s) := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih => exact ih _

theorem fourierClear_frame (ws : List Wire) (s : BasisState) (v : Wire) (hv : v ∉ ws) :
    fourierClear ws s v = s v := by
  rw [fourierClear_apply, if_neg hv]

/-- Two Fourier halves with prior [] and a diagonal offset between them, after a uniform bank and a
point load: one coherent sum over the bank input. -/
theorem split_branch_sum (ws L R : List Wire) (hn : ws.Nodup) (hLR : L ++ R = ws.reverse)
    (hLn : L.Nodup) (hRn : R.Nodup) (hd : ∀ v ∈ R, v ∉ L) (hpt : ∀ v ∈ ws, v ∉ pointLogicalWires)
    (table : List Bool → Point) (F : BasisState → BasisState) (s : BasisState) (hz : Clean ws s)
    (hF : ∀ input ∈ fourierOutcomes ws.length,
      F (phaseWordState ws input s) = pointWrite (table input) (phaseWordState ws input s))
    (t i : Nat) (bl br : List Bool) :
    (fourierBranch .inverse R List.nil br)
      (Quantum.run (offsetGateList t R i)
        (fourierBranch .inverse L List.nil bl
          (Finsupp.lmapDomain ℂ ℂ F (Quantum.run (ws.map Gate.H) (ket s))))) =
      (((((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) ^ ws.length) •
        ((fourierOutcomes ws.length).map (fun input =>
          (fourierBitAmplitude .inverse (L.map (phaseWordState ws input s)) List.nil bl *
            (offsetWordPhase t (R.map (phaseWordState ws input s)) i *
              fourierBitAmplitude .inverse (R.map (phaseWordState ws input s)) List.nil br)) •
            ket (pointWrite (table input) s))).sum := by
  classical
  have hLw : ∀ v ∈ L, v ∈ ws := by
    intro v hv
    have h : v ∈ L ++ R := List.mem_append_left _ hv
    rw [hLR] at h
    exact List.mem_reverse.mp h
  have hRw : ∀ v ∈ R, v ∈ ws := by
    intro v hv
    have h : v ∈ L ++ R := List.mem_append_right _ hv
    rw [hLR] at h
    exact List.mem_reverse.mp h
  rw [phaseHadamards_uniform ws hn s hz, map_smul, map_smul, map_smul, map_smul]
  congr 1
  simp only [phaseUniformSum, map_list_sum, List.map_map, Function.comp_def]
  apply congrArg List.sum
  apply List.map_congr_left
  intro input hi
  have hpw (us : List Wire) (hus : ∀ v ∈ us, v ∈ ws) (P : Point) (u : BasisState) :
      us.map (pointWrite P u) = us.map u := by
    apply List.map_congr_left
    intro v hv
    simp only [pointWrite, if_neg (hpt v (hus v hv))]
  have hRc (u : BasisState) : R.map (fourierClear L u) = R.map u := by
    apply List.map_congr_left
    intro v hv
    exact fourierClear_frame L u v (hd v hv)
  rw [show Finsupp.lmapDomain ℂ ℂ F (ket (phaseWordState ws input s)) =
    ket (F (phaseWordState ws input s)) by simp [ket], hF input hi,
    fourierBranch_ket, branchCoeff_amplitude .inverse L hLn,
    map_smul, offsetGateList_run_ket, map_smul, map_smul, fourierBranch_ket,
    branchCoeff_amplitude .inverse R hRn, smul_smul, smul_smul,
    hRc, hpw L hLw, hpw R hRw, ← fourierClear_append, hLR,
    clear_assigned_point ws input s hz hpt]
  congr 1
  ring

theorem a3First_streamAddress_nodup : streamAddress.Nodup := by decide +kernel
theorem a3First_streamAddress_length : streamAddress.length = 16 := by decide +kernel
theorem a3FirstWires_split : a3FirstLeftWires ++ a3FirstRightWires = streamAddress.reverse := by
  decide +kernel
theorem a3FirstLeftWires_nodup : a3FirstLeftWires.Nodup := by decide +kernel
theorem a3FirstRightWires_nodup : a3FirstRightWires.Nodup := by decide +kernel
theorem a3FirstWires_disjoint : ∀ v ∈ a3FirstRightWires, v ∉ a3FirstLeftWires := by decide +kernel
theorem a3_streamAddress_not_point : ∀ v ∈ streamAddress, v ∉ pointLogicalWires := by decide +kernel

theorem a3FirstWindowState_assigned (Q : Point) (input : List Bool) (hi : input.length = 16) (s : BasisState) :
    a3FirstWindowState Q (phaseWordState streamAddress input s) =
      pointWrite (a3FirstTable Q (boolWordToNat input)) (phaseWordState streamAddress input s) := by
  rw [a3FirstWindowState, a3FirstAddress_raw,
    assigned_window_digit input (by rw [hi, a3First_streamAddress_length]) s]

/-- The bank values of an assigned input, split as the two halves read them. -/
theorem a3FirstLeft_values (input : List Bool) (hi : input.length = 16) (s : BasisState) :
    a3FirstLeftWires.map (phaseWordState streamAddress input s) = input.reverse.take 9 := by
  have hw := phaseWordState_word streamAddress a3First_streamAddress_nodup input
    (by rw [hi, a3First_streamAddress_length]) s
  have he : a3FirstLeftWires = (streamAddress.drop 7).reverse := by decide +kernel
  rw [he, List.map_reverse, List.map_drop]
  change ((wireValues streamAddress (phaseWordState streamAddress input s)).drop 7).reverse = _
  rw [hw, List.reverse_drop, hi]

theorem a3FirstRight_values (input : List Bool) (hi : input.length = 16) (s : BasisState) :
    a3FirstRightWires.map (phaseWordState streamAddress input s) = input.reverse.drop 9 := by
  have hw := phaseWordState_word streamAddress a3First_streamAddress_nodup input
    (by rw [hi, a3First_streamAddress_length]) s
  have he : a3FirstRightWires = (streamAddress.take 7).reverse := by decide +kernel
  rw [he, List.map_reverse, List.map_take]
  change ((wireValues streamAddress (phaseWordState streamAddress input s)).take 7).reverse = _
  rw [hw, List.reverse_take, hi]

/-- On the base state, the first block is one coherent sum over its 16-bit bank input. -/
theorem a3First_branch_sum (Q : Point) (bl br : List Bool) (s : BasisState) (hz : Clean streamAddress s) :
    a3FirstFourierBranch bl br
      (Finsupp.lmapDomain ℂ ℂ (a3FirstWindowState Q) (Quantum.run (streamAddress.map Gate.H) (ket s))) =
      (((((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) ^ 16) •
        ((fourierOutcomes 16).map (fun input =>
          (fourierBitAmplitude .inverse (input.reverse.take 9) List.nil bl *
            (offsetWordPhase 12 (input.reverse.drop 9) 0 *
              fourierBitAmplitude .inverse (input.reverse.drop 9) List.nil br)) •
            ket (pointWrite (a3FirstTable Q (boolWordToNat input)) s))).sum := by
  rw [a3FirstFourierBranch_apply,
    split_branch_sum streamAddress a3FirstLeftWires a3FirstRightWires a3First_streamAddress_nodup
      a3FirstWires_split a3FirstLeftWires_nodup a3FirstRightWires_nodup a3FirstWires_disjoint
      a3_streamAddress_not_point (fun input => a3FirstTable Q (boolWordToNat input)) _ s hz
      (fun input hi => a3FirstWindowState_assigned Q input
        (by rw [← a3First_streamAddress_length]; exact (fourierOutcomes_mem _ _).mp hi) s) 12 0 bl br,
    a3First_streamAddress_length]
  apply congrArg (fun φ : State => (((((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) ^ 16) • φ)
  apply congrArg List.sum
  apply List.map_congr_left
  intro input hi
  have hi' : input.length = 16 := (fourierOutcomes_mem 16 input).mp hi
  rw [a3FirstLeft_values input hi' s, a3FirstRight_values input hi' s]
end
end ShorECDLP.Paper2607_13816.ChallengeMigration
