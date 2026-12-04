import ShorECDLP.Submission.«2607_13816».Challenge.IdealDistribution

/-!
# B1.5a: R0's per-axis deferral for any bank-preserving window map

R0 proves its per-axis lemmas for the corrected window `actualBatchedWindowState Q`:
`selectedSourceAxis_mass` (`AxisProbability.lean`) and `actualAxisBranch_point`
(`WindowBranchSum.lean`). This file states them for any window family
`F : OddWindow → BasisState → BasisState` and any validity predicate `V` such that
- `V` survives every write to the window bank `streamAddress` (`BankStable`);
- each `F w` maps `V` into `V` and leaves the bank unchanged on `V` (`BankPreserving`).

The kernel expansion is stated on basis states (`basisAxisKernel`), not on points:
one window step writes the bank word, applies `F w` and clears the bank (`windowStep`).
The Fourier weight of a whole input path, `axisInputWeight`, does not depend on `F`.
`basisAxisKernel_inputs` flattens the branch into one coherent sum over input words, and
`basisAxisKernel_sub` says that two window families differ only on the input words where
their walks differ (`WalkAgrees`, `axisInputEndState_agree`).

R0's statements are recovered from the generic ones at `F = actualBatchedWindowState Q`,
`V = BatchedWindowValid` (`selectedSourceAxis_mass_of_generic`,
`actualAxisBranch_point_of_basis`). That instantiation is the non-vacuity check: R0's own
window satisfies the hypotheses.
-/

namespace ShorECDLP.Paper2607_13816.ChallengeMigration
open Quantum ShorECDLP.Challenge Secp256k1
noncomputable section
attribute [local irreducible] fourierOutcomes streamAddress actualBatchedWindowState

/-! ## Structural hypotheses -/

/-- A validity predicate that survives any write to the window bank. -/
def BankStable (V : BasisState → Prop) : Prop :=
  ∀ s, V s → ∀ w ∈ streamAddress, ∀ b, V (s[w ↦ b])

/-- A window family that keeps `V` and leaves the bank unchanged on `V`. -/
structure BankPreserving (V : BasisState → Prop) (F : OddWindow → BasisState → BasisState) : Prop where
  valid : ∀ w s, V s → V (F w s)
  bank : ∀ w s, V s → ∀ v ∈ streamAddress, F w s v = s v

private theorem b1_support_add {V : BasisState → Prop} {ψ φ : State}
    (hψ : SupportedOn V ψ) (hφ : SupportedOn V φ) : SupportedOn V (ψ + φ) := by
  intro s hs
  by_cases h : ψ s = 0
  · exact hφ s (by simpa [h] using hs)
  · exact hψ s h

private theorem b1_support_smul {V : BasisState → Prop} {ψ : State} (c : ℂ)
    (hψ : SupportedOn V ψ) : SupportedOn V (c • ψ) := by
  intro s hs
  apply hψ s
  intro h
  exact hs (by simp [h])

private theorem b1_support_linear (V : BasisState → Prop) (L : State →ₗ[ℂ] State)
    (hL : ∀ s, V s → SupportedOn V (L (ket s))) (ψ : State)
    (hψ : SupportedOn V ψ) : SupportedOn V (L ψ) := by
  classical
  induction ψ using Finsupp.induction with
  | zero => simp
  | single_add s c ψ hs hc ih =>
    have hz : ψ s = 0 := by simpa using hs
    have hvs : V s := hψ s (by simp [hz, hc])
    have hvψ : SupportedOn V ψ := by
      intro u hu
      apply hψ u
      by_cases he : u = s
      · subst u; exact (hu hz).elim
      · simpa [he] using hu
    have he : Finsupp.single s c = c • ket s := by ext u; simp [ket]
    rw [map_add, he, map_smul]
    exact b1_support_add (b1_support_smul c (hL s hvs)) (ih hvψ)

theorem bankStable_phaseWord {V : BasisState → Prop} (hV : BankStable V)
    (input : List Bool) (s : BasisState) (hs : V s) :
    V (phaseWordState streamAddress input s) :=
  phaseWordState_preserves V streamAddress (fun t ht v hv b => hV t ht v hv b) input s hs

theorem bankStable_fourierClear {V : BasisState → Prop} (hV : BankStable V) (ws : List Wire)
    (hws : ∀ w ∈ ws, w ∈ streamAddress) (s : BasisState) (hs : V s) : V (fourierClear ws s) := by
  induction ws generalizing s with
  | nil => exact hs
  | cons w ws ih =>
    exact ih (fun v hv => hws v (List.mem_cons_of_mem w hv)) _
      (hV s hs w (hws w (by simp)) false)

theorem bankStable_fourierBranch {V : BasisState → Prop} (hV : BankStable V) (dir : PhaseDir)
    (ws : List Wire) (hws : ∀ w ∈ ws, w ∈ streamAddress) (prior bs : List Bool)
    (ψ : State) (hψ : SupportedOn V ψ) :
    SupportedOn V (fourierBranch dir ws prior bs ψ) := by
  apply b1_support_linear _ _ ?_ ψ hψ
  intro s hs
  rw [fourierBranch_ket]
  exact b1_support_smul _ (supportedOn_ket _ _ (bankStable_fourierClear hV ws hws s hs))

theorem bankStable_H {V : BasisState → Prop} (hV : BankStable V) (w : Wire)
    (hw : w ∈ streamAddress) (ψ : State) (hψ : SupportedOn V ψ) :
    SupportedOn V (applyGate (.H w) ψ) := by
  apply b1_support_linear _ _ ?_ ψ hψ
  intro s hs
  rw [applyGate_ket]
  exact b1_support_add
    (b1_support_smul _ (supportedOn_ket _ _ (hV s hs w hw false)))
    (b1_support_smul _ (supportedOn_ket _ _ (hV s hs w hw true)))

theorem bankStable_prepare {V : BasisState → Prop} (hV : BankStable V) (ws : List Wire)
    (hws : ∀ w ∈ ws, w ∈ streamAddress) (ψ : State) (hψ : SupportedOn V ψ) :
    SupportedOn V (Quantum.run (ws.map Gate.H) ψ) := by
  induction ws generalizing ψ with
  | nil => exact hψ
  | cons w ws ih =>
    exact ih (fun v hv => hws v (List.mem_cons_of_mem w hv)) _
      (bankStable_H hV w (hws w (by simp)) ψ hψ)

theorem bankPreserving_supported {V : BasisState → Prop}
    {F : OddWindow → BasisState → BasisState} (hF : ∀ w s, V s → V (F w s))
    (w : OddWindow) (ψ : State) (hψ : SupportedOn V ψ) :
    SupportedOn V (Finsupp.lmapDomain ℂ ℂ (F w) ψ) := by
  apply b1_support_linear _ _ ?_ ψ hψ
  intro s hs
  simpa [ket] using supportedOn_ket V _ (hF w s hs)

/-! ## The selected-source axis for any window map -/

/-- R0's `selectedIdealAxis` with `actualBatchedWindowState Q` replaced by any basis map. -/
noncomputable def selectedIdealAxisOf (F : OddWindow → BasisState → BasisState) :
    List OddWindow → List Bool → (List Bool → Instrument) → Instrument
  | [], prior, terminal => terminal prior
  | w :: ws, prior, terminal =>
      (fourierContinuationInstrument prior
        (fun bits => selectedIdealAxisOf F ws (bits.reverse ++ prior) terminal)).map
        (fun b => InstrumentBranch.seq
          ⟨[], (Finsupp.lmapDomain ℂ ℂ (F w)).comp
            (Quantum.run (streamAddress.map Gate.H))⟩ b)

theorem selectedIdealAxisOf_actual (Q : Point) (ws : List OddWindow) (prior : List Bool)
    (terminal : List Bool → Instrument) :
    selectedIdealAxisOf (actualBatchedWindowState Q) ws prior terminal =
      selectedIdealAxis Q ws prior terminal := by
  induction ws generalizing prior with
  | nil => rfl
  | cons w ws ih => simp only [selectedIdealAxisOf, selectedIdealAxis, ih]

theorem selectedIdealAxisOf_cons_mass (F : OddWindow → BasisState → BasisState)
    (w : OddWindow) (ws : List OddWindow) (prior : List Bool)
    (terminal : List Bool → Instrument) (ψ : State) :
    (selectedIdealAxisOf F (w :: ws) prior terminal).bornMass ψ =
      (fourierContinuationInstrument prior
        (fun bits => selectedIdealAxisOf F ws (bits.reverse ++ prior) terminal)).bornMass
        (Finsupp.lmapDomain ℂ ℂ (F w) (Quantum.run (streamAddress.map Gate.H) ψ)) := by
  simp only [selectedIdealAxisOf, Instrument.bornMass, List.map_map, Function.comp_def,
    InstrumentBranch.seq, LinearMap.comp_apply]

/-- `selectedSourceAxis_mass` for any window map: all arithmetic records are summed out
before an arbitrary selected terminal event. Only coherence on `V`, bank stability of `V`
and validity of `F` are used. -/
theorem selectedSourceAxisOf_mass {V : BasisState → Prop}
    {F : OddWindow → BasisState → BasisState}
    (hV : BankStable V) (hF : ∀ w s, V s → V (F w s))
    (call : OddWindow → AdaptiveCircuit) (ws : List OddWindow)
    (hcall : ∀ w ∈ ws, CoherentlyImplementsOn (call w) (Finsupp.lmapDomain ℂ ℂ (F w)) V)
    (prior : List Bool) (terminal : List Bool → Instrument)
    (ψ : State) (hψ : SupportedOn V ψ) :
    (selectedSourceAxis call ws prior terminal).bornMass ψ =
      (selectedIdealAxisOf F ws prior terminal).bornMass ψ := by
  induction ws generalizing prior ψ with
  | nil => rfl
  | cons w ws ih =>
    rw [selectedSourceAxis, streamBlockContinuation_mass (hcall w (by simp)) _ _ _
      (bankStable_prepare hV _ (fun _ h => h) ψ hψ), selectedIdealAxisOf_cons_mass]
    apply fourierContinuationInstrument_mass_congr
    intro bits _
    apply ih (fun v hv => hcall v (List.mem_cons_of_mem w hv))
    apply bankStable_fourierBranch hV
    · intro v hv
      simpa only [List.mem_reverse] using hv
    · exact bankPreserving_supported hF w _ (bankStable_prepare hV _ (fun _ h => h) ψ hψ)

/-! ## The branch kernel on basis states -/

/-- R0's `actualAxisBranch` with `actualBatchedWindowState Q` replaced by any basis map. -/
noncomputable def axisBranchOf (F : OddWindow → BasisState → BasisState) :
    List (OddWindow × List Bool) → List Bool → State →ₗ[ℂ] State
  | [], _ => LinearMap.id
  | (w, output) :: windows, prior =>
      (axisBranchOf F windows (output.reverse ++ prior)).comp
        ((fourierBranch .inverse streamAddress.reverse prior output).comp
          ((Finsupp.lmapDomain ℂ ℂ (F w)).comp
            (Quantum.run (streamAddress.map Gate.H))))

theorem axisBranchOf_actual (Q : Point) (windows : List (OddWindow × List Bool))
    (prior : List Bool) :
    axisBranchOf (actualBatchedWindowState Q) windows prior = actualAxisBranch Q windows prior := by
  induction windows generalizing prior with
  | nil => rfl
  | cons w windows ih =>
    rcases w with ⟨w, output⟩
    simp only [axisBranchOf, actualAxisBranch, ih]

/-- One window on basis states: write the bank word, apply the window map, clear the bank. -/
def windowStep (F : OddWindow → BasisState → BasisState) (w : OddWindow)
    (input : List Bool) (s : BasisState) : BasisState :=
  fourierClear streamAddress.reverse (F w (phaseWordState streamAddress input s))

/-- The coherent basis-state sum along fixed Fourier outputs. It replaces R0's point-valued
`pointAxisKernel`: the accumulator is a basis state, so an exceptional step needs no point. -/
noncomputable def basisAxisKernel (F : OddWindow → BasisState → BasisState) :
    List (OddWindow × List Bool) → List Bool → BasisState → State
  | [], _, s => ket s
  | (w, output) :: windows, prior, s =>
      (((((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) ^ 16) •
        ((fourierOutcomes 16).map (fun input =>
          fourierBitAmplitude .inverse input.reverse prior output •
            basisAxisKernel F windows (output.reverse ++ prior) (windowStep F w input s))).sum

theorem windowStep_clean (F : OddWindow → BasisState → BasisState) (w : OddWindow)
    (input : List Bool) (s : BasisState) : Clean streamAddress (windowStep F w input s) := by
  intro v hv
  rw [windowStep, fourierClear_apply]
  simp [List.mem_reverse, hv]

theorem windowStep_valid {V : BasisState → Prop} {F : OddWindow → BasisState → BasisState}
    (hV : BankStable V) (hF : BankPreserving V F) (w : OddWindow) (input : List Bool)
    (s : BasisState) (hs : V s) : V (windowStep F w input s) :=
  bankStable_fourierClear hV _ (fun v hv => by simpa only [List.mem_reverse] using hv) _
    (hF.valid w _ (bankStable_phaseWord hV input s hs))

theorem window_address_word_of {V : BasisState → Prop} {F : OddWindow → BasisState → BasisState}
    (hV : BankStable V) (hF : BankPreserving V F) (w : OddWindow) (s : BasisState) (hs : V s)
    (input : List Bool) (hi : input.length = streamAddress.length) :
    streamAddress.map (F w (phaseWordState streamAddress input s)) = input := by
  calc
    _ = streamAddress.map (phaseWordState streamAddress input s) := by
      apply List.map_congr_left
      intro v hv
      exact hF.bank w _ (bankStable_phaseWord hV input s hs) v hv
    _ = input := phaseWordState_word streamAddress (by decide +kernel) input hi s

/-- `actual_window_branch_sum` for any bank-preserving window map. -/
theorem window_branch_sum_of {V : BasisState → Prop} {F : OddWindow → BasisState → BasisState}
    (hV : BankStable V) (hF : BankPreserving V F) (w : OddWindow) (prior output : List Bool)
    (s : BasisState) (hs : V s) (hz : Clean streamAddress s) :
    fourierBranch .inverse streamAddress.reverse prior output
      (Finsupp.lmapDomain ℂ ℂ (F w) (Quantum.run (streamAddress.map Gate.H) (ket s))) =
      (((((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) ^ 16) •
        ((fourierOutcomes 16).map (fun input =>
          fourierBitAmplitude .inverse input.reverse prior output •
            ket (windowStep F w input s))).sum := by
  simpa only [show streamAddress.length = 16 by decide +kernel, windowStep] using
    window_branch_uniform .inverse streamAddress (by decide +kernel)
      (F w) prior output s hz
      (fun input hi => window_address_word_of hV hF w s hs input
        ((fourierOutcomes_mem _ _).mp hi))

/-- `actualAxisBranch_point` for any bank-preserving window map, on basis states. -/
theorem axisBranchOf_basis {V : BasisState → Prop} {F : OddWindow → BasisState → BasisState}
    (hV : BankStable V) (hF : BankPreserving V F)
    (windows : List (OddWindow × List Bool)) (prior : List Bool)
    (s : BasisState) (hs : V s) (hz : Clean streamAddress s) :
    axisBranchOf F windows prior (ket s) = basisAxisKernel F windows prior s := by
  induction windows generalizing prior s with
  | nil => rfl
  | cons w windows ih =>
    rcases w with ⟨w, output⟩
    simp only [axisBranchOf, LinearMap.comp_apply]
    rw [window_branch_sum_of hV hF w prior output s hs hz]
    simp only [map_smul, map_list_sum, List.map_map, Function.comp_def, basisAxisKernel]
    congr 2
    apply List.map_congr_left
    intro input _
    rw [ih _ _ (windowStep_valid hV hF w input s hs) (windowStep_clean F w input s)]

/-! ## One coherent sum over input words -/

/-- The end state of the walk along given input words. -/
def axisInputEndState (F : OddWindow → BasisState → BasisState) :
    List (OddWindow × List Bool) → List (List Bool) → BasisState → BasisState
  | (w, _) :: windows, input :: inputs, s => axisInputEndState F windows inputs (windowStep F w input s)
  | _, _, s => s

private theorem b1_flat_sum {A B : Type} [AddCommMonoid B] (xs : List A) (f : A → List B) :
    (xs.flatMap f).sum = (xs.map (fun x => (f x).sum)).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [List.flatMap_cons, ih]

/-- `pointAxisKernel_inputs` for basis states: the branch is one sum over input words, with
the same weight `axisInputWeight` for every window map. -/
theorem basisAxisKernel_inputs (F : OddWindow → BasisState → BasisState)
    (windows : List (OddWindow × List Bool)) (prior : List Bool) (s : BasisState) :
    basisAxisKernel F windows prior s =
      ((axisInputWords windows.length).map (fun inputs =>
        axisInputWeight windows prior inputs • ket (axisInputEndState F windows inputs s))).sum := by
  induction windows generalizing prior s with
  | nil => simp [basisAxisKernel, axisInputWords, axisInputWeight, axisInputEndState]
  | cons w windows ih =>
    rcases w with ⟨w, output⟩
    simp only [basisAxisKernel, List.length_cons, axisInputWords, List.map_flatMap,
      List.map_map, Function.comp_def, axisInputWeight, axisInputEndState, b1_flat_sum]
    simp_rw [ih]
    simp only [smul_smul, List.smul_sum, List.map_map, Function.comp_def]
    congr 1
    apply List.map_congr_left
    intro input _
    congr 1
    apply List.map_congr_left
    intro inputs _
    rw [mul_assoc]

/-! ## Agreement and difference of two window maps -/

/-- Along the walk of `E`, every step of `F` gives the same state as the step of `E`. -/
def WalkAgrees (F E : OddWindow → BasisState → BasisState) :
    List (OddWindow × List Bool) → List (List Bool) → BasisState → Prop
  | (w, _) :: windows, input :: inputs, s =>
      windowStep F w input s = windowStep E w input s ∧
        WalkAgrees F E windows inputs (windowStep E w input s)
  | _, _, _ => True

theorem axisInputEndState_agree (F E : OddWindow → BasisState → BasisState)
    (windows : List (OddWindow × List Bool)) (inputs : List (List Bool)) (s : BasisState)
    (h : WalkAgrees F E windows inputs s) :
    axisInputEndState F windows inputs s = axisInputEndState E windows inputs s := by
  induction windows generalizing inputs s with
  | nil => cases inputs <;> rfl
  | cons w windows ih =>
    rcases w with ⟨w, output⟩
    cases inputs with
    | nil => rfl
    | cons input inputs =>
      simp only [WalkAgrees] at h
      simp only [axisInputEndState, h.1]
      exact ih inputs _ h.2

/-- Two window maps give branch states that differ only by their bad input words. -/
theorem basisAxisKernel_sub (F E : OddWindow → BasisState → BasisState)
    (windows : List (OddWindow × List Bool)) (prior : List Bool) (s : BasisState)
    (bad : List (List Bool) → Bool)
    (hgood : ∀ inputs ∈ axisInputWords windows.length, bad inputs = false →
      axisInputEndState F windows inputs s = axisInputEndState E windows inputs s) :
    basisAxisKernel F windows prior s - basisAxisKernel E windows prior s =
      (((axisInputWords windows.length).filter bad).map (fun inputs =>
        axisInputWeight windows prior inputs •
          (ket (axisInputEndState F windows inputs s) -
            ket (axisInputEndState E windows inputs s)))).sum := by
  rw [basisAxisKernel_inputs, basisAxisKernel_inputs]
  generalize axisInputWords windows.length = xs at hgood ⊢
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have ih' := ih (fun y hy => hgood y (List.mem_cons_of_mem x hy))
    simp only [List.map_cons, List.sum_cons, List.filter_cons]
    by_cases hb : bad x = true
    · rw [if_pos hb, List.map_cons, List.sum_cons, ← ih', smul_sub]
      abel
    · rw [if_neg hb, ← ih', hgood x List.mem_cons_self (by simpa using hb)]
      abel

/-! ## The full per-axis chain for any window map -/

theorem selectedIdealAxisOf_paths (F : OddWindow → BasisState → BasisState)
    (windows : List OddWindow) (prior : List Bool) (terminal : List Bool → Instrument) :
    selectedIdealAxisOf F windows prior terminal =
      (windowOutputPaths windows).flatMap (fun path =>
        (terminal ((path.map Prod.snd).flatten.reverse ++ prior)).map (fun b =>
          InstrumentBranch.seq ⟨(path.map Prod.snd).flatten, axisBranchOf F path prior⟩ b)) := by
  induction windows generalizing prior with
  | nil =>
    simp only [selectedIdealAxisOf, windowOutputPaths, List.flatMap_cons, List.flatMap_nil,
      List.map_nil, List.flatten_nil, List.reverse_nil, List.nil_append, List.append_nil,
      axisBranchOf]
    apply Eq.symm
    exact List.map_id' _
  | cons w windows ih =>
    simp only [selectedIdealAxisOf, fourierContinuationInstrument, ih, windowOutputPaths,
      List.map_flatMap, List.flatMap_map, List.flatMap_assoc, List.map_map,
      Function.comp_def, List.map_cons, List.flatten_cons, List.reverse_append,
      List.append_assoc, axisBranchOf]
    apply List.flatMap_congr
    intro output _
    apply List.flatMap_congr
    intro path _
    apply List.map_congr_left
    intro b _
    cases b
    simp [InstrumentBranch.seq, LinearMap.comp_assoc, List.append_assoc]

theorem selectedIdealAxisOf_paths_mass (F : OddWindow → BasisState → BasisState)
    (windows : List OddWindow) (prior : List Bool) (terminal : List Bool → Instrument)
    (ψ : State) :
    (selectedIdealAxisOf F windows prior terminal).bornMass ψ =
      ((windowOutputPaths windows).map (fun path =>
        (terminal ((path.map Prod.snd).flatten.reverse ++ prior)).bornMass
          (axisBranchOf F path prior ψ))).sum := by
  rw [selectedIdealAxisOf_paths]
  simp only [Instrument.bornMass, List.map_flatMap, List.map_map,
    Function.comp_def, InstrumentBranch.seq, LinearMap.comp_apply]
  generalize windowOutputPaths windows = paths
  induction paths with
  | nil => rfl
  | cons path paths ih =>
    simpa only [List.flatMap_cons, List.map_cons, List.sum_cons, List.sum_append] using
      congrArg (_ + ·) ih

/-- The deferred per-axis form for any bank-preserving window map: the actual axis has the
Born mass of one coherent sum over input words per output path, before the terminal event. -/
theorem selectedSourceAxisOf_basis_mass {V : BasisState → Prop}
    {F : OddWindow → BasisState → BasisState}
    (hV : BankStable V) (hF : BankPreserving V F)
    (call : OddWindow → AdaptiveCircuit) (ws : List OddWindow)
    (hcall : ∀ w ∈ ws, CoherentlyImplementsOn (call w) (Finsupp.lmapDomain ℂ ℂ (F w)) V)
    (prior : List Bool) (terminal : List Bool → Instrument)
    (s : BasisState) (hs : V s) (hz : Clean streamAddress s) :
    (selectedSourceAxis call ws prior terminal).bornMass (ket s) =
      ((windowOutputPaths ws).map (fun path =>
        (terminal ((path.map Prod.snd).flatten.reverse ++ prior)).bornMass
          ((axisInputWords path.length).map (fun inputs =>
            axisInputWeight path prior inputs • ket (axisInputEndState F path inputs s))).sum)).sum := by
  rw [selectedSourceAxisOf_mass hV hF.valid call ws hcall prior terminal _ (supportedOn_ket _ _ hs),
    selectedIdealAxisOf_paths_mass]
  simp only [axisBranchOf_basis hV hF _ _ s hs hz, basisAxisKernel_inputs]

/-! ## R0 recovered from the generic statements (non-vacuity check) -/

theorem batchedWindowValid_bankStable : BankStable BatchedWindowValid :=
  fun s hs w hw b => batchedWindowValid_address_update s hs w hw b

theorem actualBatchedWindowState_bankPreserving (Q : Point) (hQ : order • Q = 0) (hn : Q ≠ 0) :
    BankPreserving BatchedWindowValid (actualBatchedWindowState Q) where
  valid w s hs := actualBatchedWindowState_valid Q hQ hn w s hs
  bank w s hs v hv := actualBatchedWindowState_frame Q hQ hn w s hs v
    ((show ∀ v ∈ streamAddress, v ∉ pointLogicalWires by decide +kernel) v hv)

/-- R0's `selectedSourceAxis_mass`, re-derived from `selectedSourceAxisOf_mass`. -/
theorem selectedSourceAxis_mass_of_generic (Q : Point) (hQ : order • Q = 0) (hn : Q ≠ 0)
    (call : OddWindow → AdaptiveCircuit) (ws : List OddWindow)
    (hcall : ∀ w ∈ ws, CoherentlyImplementsOn (call w)
      (Finsupp.lmapDomain ℂ ℂ (actualBatchedWindowState Q w)) BatchedWindowValid)
    (prior : List Bool) (terminal : List Bool → Instrument)
    (ψ : State) (hψ : SupportedOn BatchedWindowValid ψ) :
    (selectedSourceAxis call ws prior terminal).bornMass ψ =
      (selectedIdealAxis Q ws prior terminal).bornMass ψ := by
  rw [← selectedIdealAxisOf_actual]
  exact selectedSourceAxisOf_mass batchedWindowValid_bankStable
    (actualBatchedWindowState_bankPreserving Q hQ hn).valid call ws hcall prior terminal ψ hψ

/-- On a point-written state, one step of R0's window is exact point addition. -/
theorem windowStep_actual (Q : Point) (hQ : order • Q = 0) (hn : Q ≠ 0)
    (w : OddWindow) (P : Point) (s : BasisState) (hs : FirstWindowInput s)
    (hz : Clean streamAddress s) (input : List Bool) (hi : input.length = 16) :
    windowStep (actualBatchedWindowState Q) w input (pointWrite P s) =
      pointWrite (P + windowDigitPoint Q w (boolWordToNat input)) s :=
  actual_window_assigned_clear Q hQ hn w P s hs hz input
    (hi.trans (show streamAddress.length = 16 by decide +kernel).symm)

theorem axisInputEndState_actual (Q : Point) (hQ : order • Q = 0) (hn : Q ≠ 0)
    (s : BasisState) (hs : FirstWindowInput s) (hz : Clean streamAddress s)
    (windows : List (OddWindow × List Bool)) (inputs : List (List Bool))
    (hi : ∀ input ∈ inputs, input.length = 16) (P : Point) :
    axisInputEndState (actualBatchedWindowState Q) windows inputs (pointWrite P s) =
      pointWrite (axisInputEnd Q windows inputs P) s := by
  induction windows generalizing inputs P with
  | nil => cases inputs <;> rfl
  | cons w windows ih =>
    rcases w with ⟨w, output⟩
    cases inputs with
    | nil => rfl
    | cons input inputs =>
      simp only [axisInputEndState, axisInputEnd]
      rw [windowStep_actual Q hQ hn w P s hs hz input (hi input List.mem_cons_self)]
      exact ih inputs (fun x hx => hi x (List.mem_cons_of_mem _ hx)) _

/-- R0's `actualAxisBranch_point`, re-derived from `axisBranchOf_basis` and
`basisAxisKernel_inputs`. -/
theorem actualAxisBranch_point_of_basis (Q : Point) (hQ : order • Q = 0) (hn : Q ≠ 0)
    (s : BasisState) (hs : FirstWindowInput s) (hz : Clean streamAddress s)
    (windows : List (OddWindow × List Bool)) (prior : List Bool) (P : Point) :
    actualAxisBranch Q windows prior (ket (pointWrite P s)) =
      pointAxisKernel Q s windows prior P := by
  have hc : Clean streamAddress (pointWrite P s) := by
    intro v hv
    have hp := (show ∀ v ∈ streamAddress, v ∉ pointLogicalWires by decide +kernel) v hv
    simpa only [pointWrite, if_neg hp] using hz v hv
  rw [← axisBranchOf_actual, axisBranchOf_basis batchedWindowValid_bankStable
      (actualBatchedWindowState_bankPreserving Q hQ hn) windows prior _
      (firstWindowInput_pointWrite s hs P) hc,
    basisAxisKernel_inputs, pointAxisKernel_inputs]
  apply congrArg List.sum
  apply List.map_congr_left
  intro inputs hin
  rw [axisInputEndState_actual Q hQ hn s hs hz windows inputs ((axisInputWords_mem _ _).mp hin).2 P]

theorem walkAgrees_self (F : OddWindow → BasisState → BasisState)
    (windows : List (OddWindow × List Bool)) (inputs : List (List Bool)) (s : BasisState) :
    WalkAgrees F F windows inputs s := by
  induction windows generalizing inputs s with
  | nil => cases inputs <;> trivial
  | cons w windows ih =>
    rcases w with ⟨w, output⟩
    cases inputs with
    | nil => trivial
    | cons input inputs => exact ⟨rfl, ih inputs _⟩

/-! ## Two axes: a direct-load first window, then the left and right axes -/

theorem lmapDomain_supported {V V' : BasisState → Prop} {f : BasisState → BasisState}
    (hf : ∀ s, V s → V' (f s)) (ψ : State) (hψ : SupportedOn V ψ) :
    SupportedOn V' (Finsupp.lmapDomain ℂ ℂ f ψ) := by
  classical
  induction ψ using Finsupp.induction with
  | zero => simp
  | single_add s c ψ hs hc ih =>
    have hz : ψ s = 0 := by simpa using hs
    have hvs : V s := hψ s (by simp [hz, hc])
    have hvψ : SupportedOn V ψ := by
      intro u hu
      apply hψ u
      by_cases he : u = s
      · subst u; exact (hu hz).elim
      · simpa [he] using hu
    have he : Finsupp.single s c = c • ket s := by ext u; simp [ket]
    rw [map_add, he, map_smul]
    refine b1_support_add (b1_support_smul c ?_) (ih hvψ)
    simpa [ket] using supportedOn_ket V' _ (hf s hvs)

/-- The step of one bank-preserving map, such as the first window's direct load. -/
def mapStep (f : BasisState → BasisState) (input : List Bool) (s : BasisState) : BasisState :=
  fourierClear streamAddress.reverse (f (phaseWordState streamAddress input s))

theorem mapStep_clean (f : BasisState → BasisState) (input : List Bool) (s : BasisState) :
    Clean streamAddress (mapStep f input s) := by
  intro v hv
  rw [mapStep, fourierClear_apply]
  simp [List.mem_reverse, hv]

theorem map_branch_sum {V : BasisState → Prop} (hV : BankStable V) {f : BasisState → BasisState}
    (hbank : ∀ t, V t → ∀ v ∈ streamAddress, f t v = t v) (prior output : List Bool)
    (s : BasisState) (hs : V s) (hz : Clean streamAddress s) :
    fourierBranch .inverse streamAddress.reverse prior output
      (Finsupp.lmapDomain ℂ ℂ f (Quantum.run (streamAddress.map Gate.H) (ket s))) =
      (((((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) ^ 16) •
        ((fourierOutcomes 16).map (fun input =>
          fourierBitAmplitude .inverse input.reverse prior output • ket (mapStep f input s))).sum := by
  have hw : ∀ input ∈ fourierOutcomes streamAddress.length,
      streamAddress.map (f (phaseWordState streamAddress input s)) = input := by
    intro input hi
    calc
      _ = streamAddress.map (phaseWordState streamAddress input s) := by
        apply List.map_congr_left
        intro v hv
        exact hbank _ (bankStable_phaseWord hV input s hs) v hv
      _ = input := phaseWordState_word streamAddress (by decide +kernel) input
          ((fourierOutcomes_mem _ _).mp hi) s
  simpa only [show streamAddress.length = 16 by decide +kernel, mapStep] using
    window_branch_uniform .inverse streamAddress (by decide +kernel) f prior output s hz hw

theorem axisInputEndState_valid {V : BasisState → Prop} {F : OddWindow → BasisState → BasisState}
    (hV : BankStable V) (hF : BankPreserving V F)
    (windows : List (OddWindow × List Bool)) (inputs : List (List Bool))
    (s : BasisState) (hs : V s) : V (axisInputEndState F windows inputs s) := by
  induction windows generalizing inputs s with
  | nil => cases inputs <;> exact hs
  | cons w windows ih =>
    rcases w with ⟨w, output⟩
    cases inputs with
    | nil => exact hs
    | cons input inputs => exact ih inputs _ (windowStep_valid hV hF w input s hs)

theorem axisInputEndState_clean (F : OddWindow → BasisState → BasisState)
    (windows : List (OddWindow × List Bool)) (inputs : List (List Bool))
    (s : BasisState) (hz : Clean streamAddress s) :
    Clean streamAddress (axisInputEndState F windows inputs s) := by
  induction windows generalizing inputs s with
  | nil => cases inputs <;> exact hz
  | cons w windows ih =>
    rcases w with ⟨w, output⟩
    cases inputs with
    | nil => exact hz
    | cons input inputs => exact ih inputs _ (windowStep_clean F w input s)

theorem selectedIdealAxisOf_terminal_congr {V : BasisState → Prop}
    {F : OddWindow → BasisState → BasisState}
    (hV : BankStable V) (hF : ∀ w s, V s → V (F w s))
    (ws : List OddWindow) (prior : List Bool)
    (terminal terminal' : List Bool → Instrument)
    (he : ∀ prior ψ, SupportedOn V ψ →
      (terminal prior).bornMass ψ = (terminal' prior).bornMass ψ)
    (ψ : State) (hψ : SupportedOn V ψ) :
    (selectedIdealAxisOf F ws prior terminal).bornMass ψ =
      (selectedIdealAxisOf F ws prior terminal').bornMass ψ := by
  induction ws generalizing prior ψ with
  | nil => exact he prior ψ hψ
  | cons w ws ih =>
    rw [selectedIdealAxisOf_cons_mass, selectedIdealAxisOf_cons_mass]
    apply fourierContinuationInstrument_mass_congr
    intro bits _
    apply ih
    apply bankStable_fourierBranch hV
    · intro v hv; simpa only [List.mem_reverse] using hv
    · exact bankPreserving_supported hF w _ (bankStable_prepare hV _ (fun _ h => h) ψ hψ)

theorem selectedSourceAxisOf_terminal_congr {V : BasisState → Prop}
    {F : OddWindow → BasisState → BasisState}
    (hV : BankStable V) (hF : ∀ w s, V s → V (F w s))
    (call : OddWindow → AdaptiveCircuit) (ws : List OddWindow)
    (hcall : ∀ w ∈ ws, CoherentlyImplementsOn (call w) (Finsupp.lmapDomain ℂ ℂ (F w)) V)
    (prior : List Bool) (terminal terminal' : List Bool → Instrument)
    (he : ∀ prior ψ, SupportedOn V ψ →
      (terminal prior).bornMass ψ = (terminal' prior).bornMass ψ)
    (ψ : State) (hψ : SupportedOn V ψ) :
    (selectedSourceAxis call ws prior terminal).bornMass ψ =
      (selectedIdealAxisOf F ws prior terminal').bornMass ψ := by
  rw [selectedSourceAxisOf_mass hV hF call ws hcall prior terminal ψ hψ]
  exact selectedIdealAxisOf_terminal_congr hV hF ws prior terminal terminal' he ψ hψ

/-- R0's `selectedIdealTwoAxes` with both window maps replaced by arbitrary basis maps. -/
noncomputable def selectedIdealTwoAxesOf (first : BasisState → BasisState)
    (F : OddWindow → BasisState → BasisState) (left right : List OddWindow)
    (terminal : List Bool → List Bool → Instrument) : Instrument :=
  (fourierContinuationInstrument List.nil (fun bits =>
    selectedIdealAxisOf F left bits.reverse (fun lhs =>
      selectedIdealAxisOf F right List.nil (terminal lhs)))).map
    (fun b => InstrumentBranch.seq
      ⟨List.nil, (Finsupp.lmapDomain ℂ ℂ first).comp
        (Quantum.run (streamAddress.map Gate.H))⟩ b)

theorem selectedIdealTwoAxesOf_actual (Q : Point) (left right : List OddWindow)
    (terminal : List Bool → List Bool → Instrument) :
    selectedIdealTwoAxesOf (actualFirstWindowState Q) (actualBatchedWindowState Q) left right terminal =
      selectedIdealTwoAxes Q left right terminal := by
  simp only [selectedIdealTwoAxesOf, selectedIdealTwoAxes, selectedIdealAxisOf_actual]

/-- `selectedSourceTwoAxes_mass` for any first-window map and any odd-window map. -/
theorem selectedSourceTwoAxesOf_mass {V0 V : BasisState → Prop}
    {first : BasisState → BasisState} {F : OddWindow → BasisState → BasisState}
    (hV0 : BankStable V0) (hV : BankStable V)
    (hfirstV : ∀ s, V0 s → V (first s)) (hF : ∀ w s, V s → V (F w s))
    (firstCall : AdaptiveCircuit)
    (hfirst : CoherentlyImplementsOn firstCall (Finsupp.lmapDomain ℂ ℂ first) V0)
    (call : OddWindow → AdaptiveCircuit) (left right : List OddWindow)
    (hcall : ∀ w ∈ left ++ right, CoherentlyImplementsOn (call w)
      (Finsupp.lmapDomain ℂ ℂ (F w)) V)
    (terminal : List Bool → List Bool → Instrument)
    (ψ : State) (hψ : SupportedOn V0 ψ) :
    (selectedSourceTwoAxes firstCall call left right terminal).bornMass ψ =
      (selectedIdealTwoAxesOf first F left right terminal).bornMass ψ := by
  rw [selectedSourceTwoAxes, streamBlockContinuation_mass hfirst _ _ _
    (bankStable_prepare hV0 _ (fun _ h => h) ψ hψ)]
  have hm : (selectedIdealTwoAxesOf first F left right terminal).bornMass ψ =
      (fourierContinuationInstrument List.nil (fun bits =>
        selectedIdealAxisOf F left bits.reverse (fun lhs =>
          selectedIdealAxisOf F right List.nil (terminal lhs)))).bornMass
        (Finsupp.lmapDomain ℂ ℂ first (Quantum.run (streamAddress.map Gate.H) ψ)) := by
    simp only [selectedIdealTwoAxesOf, Instrument.bornMass, List.map_map, Function.comp_def,
      InstrumentBranch.seq, LinearMap.comp_apply]
  rw [hm]
  apply fourierContinuationInstrument_mass_congr
  intro bits _
  apply selectedSourceAxisOf_terminal_congr hV hF call left
    (fun w hw => hcall w (List.mem_append_left _ hw))
  · intro lhs φ hφ
    exact selectedSourceAxisOf_mass hV hF call right
      (fun w hw => hcall w (List.mem_append_right _ hw)) List.nil (terminal lhs) φ hφ
  · apply bankStable_fourierBranch hV
    · intro v hv; simpa only [List.mem_reverse] using hv
    · exact lmapDomain_supported hfirstV _ (bankStable_prepare hV0 _ (fun _ h => h) ψ hψ)

theorem selectedIdealTwoAxesOf_paths_mass (first : BasisState → BasisState)
    (F : OddWindow → BasisState → BasisState) (left right : List OddWindow)
    (terminal : List Bool → List Bool → Instrument) (ψ : State) :
    (selectedIdealTwoAxesOf first F left right terminal).bornMass ψ =
      ((fourierOutcomes 16).map (fun firstOut =>
        ((windowOutputPaths left).map (fun lp =>
          ((windowOutputPaths right).map (fun rp =>
            (terminal ((lp.map Prod.snd).flatten.reverse ++ firstOut.reverse)
              (rp.map Prod.snd).flatten.reverse).bornMass
                (axisBranchOf F rp List.nil (axisBranchOf F lp firstOut.reverse
                  (fourierBranch .inverse streamAddress.reverse List.nil firstOut
                    (Finsupp.lmapDomain ℂ ℂ first
                      (Quantum.run (streamAddress.map Gate.H) ψ))))))).sum)).sum)).sum := by
  have he : (selectedIdealTwoAxesOf first F left right terminal).bornMass ψ =
      (fourierContinuationInstrument List.nil (fun bits =>
        selectedIdealAxisOf F left bits.reverse (fun lhs =>
          selectedIdealAxisOf F right List.nil (terminal lhs)))).bornMass
        (Finsupp.lmapDomain ℂ ℂ first (Quantum.run (streamAddress.map Gate.H) ψ)) := by
    simp only [selectedIdealTwoAxesOf, Instrument.bornMass, List.map_map, Function.comp_def,
      InstrumentBranch.seq, LinearMap.comp_apply]
  rw [he, fourierContinuationInstrument_mass]
  simp_rw [selectedIdealAxisOf_paths_mass]
  simp only [List.append_nil]

/-- One round's branch state for fixed outputs: a coherent sum over the first input word and
the input words of both axes, with weights that do not depend on the window maps. -/
noncomputable def twoAxesBasisState (first : BasisState → BasisState)
    (F : OddWindow → BasisState → BasisState) (firstOut : List Bool)
    (left right : List (OddWindow × List Bool)) (s : BasisState) : State :=
  (((((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) ^ 16) •
    ((fourierOutcomes 16).map (fun firstIn =>
      fourierBitAmplitude .inverse firstIn.reverse List.nil firstOut •
        ((axisInputWords left.length).map (fun inputsL =>
          axisInputWeight left firstOut.reverse inputsL •
            ((axisInputWords right.length).map (fun inputsR =>
              axisInputWeight right List.nil inputsR •
                ket (axisInputEndState F right inputsR
                  (axisInputEndState F left inputsL (mapStep first firstIn s))))).sum)).sum)).sum

/-- `actual_two_axes_state_sum` for any bank-preserving maps, on basis states. -/
theorem twoAxesOf_state_sum {V0 V : BasisState → Prop}
    {first : BasisState → BasisState} {F : OddWindow → BasisState → BasisState}
    (hV0 : BankStable V0) (hV : BankStable V) (hfirstV : ∀ s, V0 s → V (first s))
    (hfirstBank : ∀ t, V0 t → ∀ v ∈ streamAddress, first t v = t v)
    (hF : BankPreserving V F)
    (firstOut : List Bool) (left right : List (OddWindow × List Bool))
    (s : BasisState) (hs : V0 s) (hz : Clean streamAddress s) :
    axisBranchOf F right List.nil (axisBranchOf F left firstOut.reverse
        (fourierBranch .inverse streamAddress.reverse List.nil firstOut
          (Finsupp.lmapDomain ℂ ℂ first (Quantum.run (streamAddress.map Gate.H) (ket s))))) =
      twoAxesBasisState first F firstOut left right s := by
  rw [map_branch_sum hV0 hfirstBank List.nil firstOut s hs hz, twoAxesBasisState]
  simp only [map_smul, map_list_sum, List.map_map, Function.comp_def]
  apply congrArg (fun φ : State => (((((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) ^ 16) • φ)
  apply congrArg List.sum
  apply List.map_congr_left
  intro firstIn _
  have hv1 : V (mapStep first firstIn s) :=
    bankStable_fourierClear hV _ (fun v hv => by simpa only [List.mem_reverse] using hv) _
      (hfirstV _ (bankStable_phaseWord hV0 firstIn s hs))
  rw [axisBranchOf_basis hV hF left _ _ hv1 (mapStep_clean first firstIn s),
    basisAxisKernel_inputs]
  simp only [map_smul, map_list_sum, List.map_map, Function.comp_def]
  apply congrArg (fun φ : State => fourierBitAmplitude .inverse firstIn.reverse List.nil firstOut • φ)
  apply congrArg List.sum
  apply List.map_congr_left
  intro inputsL _
  rw [axisBranchOf_basis hV hF right _ _
      (axisInputEndState_valid hV hF left inputsL _ hv1)
      (axisInputEndState_clean F left inputsL _ (mapStep_clean first firstIn s)),
    basisAxisKernel_inputs]

/-- The deferred round form for any bank-preserving maps: the actual two-axis program has the
Born mass of `twoAxesBasisState` on every output path, before the terminal event. -/
theorem selectedSourceTwoAxesOf_basis_mass {V0 V : BasisState → Prop}
    {first : BasisState → BasisState} {F : OddWindow → BasisState → BasisState}
    (hV0 : BankStable V0) (hV : BankStable V) (hfirstV : ∀ s, V0 s → V (first s))
    (hfirstBank : ∀ t, V0 t → ∀ v ∈ streamAddress, first t v = t v)
    (hF : BankPreserving V F)
    (firstCall : AdaptiveCircuit)
    (hfirst : CoherentlyImplementsOn firstCall (Finsupp.lmapDomain ℂ ℂ first) V0)
    (call : OddWindow → AdaptiveCircuit) (left right : List OddWindow)
    (hcall : ∀ w ∈ left ++ right, CoherentlyImplementsOn (call w)
      (Finsupp.lmapDomain ℂ ℂ (F w)) V)
    (terminal : List Bool → List Bool → Instrument)
    (s : BasisState) (hs : V0 s) (hz : Clean streamAddress s) :
    (selectedSourceTwoAxes firstCall call left right terminal).bornMass (ket s) =
      ((fourierOutcomes 16).map (fun firstOut =>
        ((windowOutputPaths left).map (fun lp =>
          ((windowOutputPaths right).map (fun rp =>
            (terminal ((lp.map Prod.snd).flatten.reverse ++ firstOut.reverse)
              (rp.map Prod.snd).flatten.reverse).bornMass
                (twoAxesBasisState first F firstOut lp rp s))).sum)).sum)).sum := by
  rw [selectedSourceTwoAxesOf_mass hV0 hV hfirstV hF.valid firstCall hfirst call left right hcall
      terminal _ (supportedOn_ket _ _ hs),
    selectedIdealTwoAxesOf_paths_mass]
  simp only [twoAxesOf_state_sum hV0 hV hfirstV hfirstBank hF _ _ _ s hs hz]

private theorem b1_sum_map_sub {A : Type} (xs : List A) (f g : A → State) :
    (xs.map f).sum - (xs.map g).sum = (xs.map (fun x => f x - g x)).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, ← ih]
    abel

/-- Two odd-window maps give round branch states that differ only by their bad input words:
the B1.5 identity Δ = Σ_{x bad} K(o, x)·(|F(x)⟩ − |E(x)⟩), with the same weights K. -/
theorem twoAxesBasisState_sub (first : BasisState → BasisState)
    (F E : OddWindow → BasisState → BasisState) (firstOut : List Bool)
    (left right : List (OddWindow × List Bool)) (s : BasisState)
    (bad : List Bool → List (List Bool) → List (List Bool) → Bool)
    (hgood : ∀ firstIn inputsL inputsR, bad firstIn inputsL inputsR = false →
      axisInputEndState F right inputsR (axisInputEndState F left inputsL (mapStep first firstIn s)) =
        axisInputEndState E right inputsR (axisInputEndState E left inputsL (mapStep first firstIn s))) :
    twoAxesBasisState first F firstOut left right s - twoAxesBasisState first E firstOut left right s =
      (((((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) ^ 16) •
        ((fourierOutcomes 16).map (fun firstIn =>
          fourierBitAmplitude .inverse firstIn.reverse List.nil firstOut •
            ((axisInputWords left.length).map (fun inputsL =>
              axisInputWeight left firstOut.reverse inputsL •
                ((axisInputWords right.length).map (fun inputsR =>
                  axisInputWeight right List.nil inputsR •
                    (if bad firstIn inputsL inputsR then
                      ket (axisInputEndState F right inputsR
                          (axisInputEndState F left inputsL (mapStep first firstIn s))) -
                        ket (axisInputEndState E right inputsR
                          (axisInputEndState E left inputsL (mapStep first firstIn s)))
                    else 0))).sum)).sum)).sum := by
  rw [twoAxesBasisState, twoAxesBasisState, ← smul_sub, b1_sum_map_sub]
  apply congrArg (fun φ : State => (((((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) ^ 16) • φ)
  apply congrArg List.sum
  apply List.map_congr_left
  intro firstIn _
  rw [← smul_sub, b1_sum_map_sub]
  apply congrArg (fun φ : State => fourierBitAmplitude .inverse firstIn.reverse List.nil firstOut • φ)
  apply congrArg List.sum
  apply List.map_congr_left
  intro inputsL _
  rw [← smul_sub, b1_sum_map_sub]
  apply congrArg (fun φ : State => axisInputWeight left firstOut.reverse inputsL • φ)
  apply congrArg List.sum
  apply List.map_congr_left
  intro inputsR _
  rw [← smul_sub]
  apply congrArg (fun φ : State => axisInputWeight right List.nil inputsR • φ)
  cases hb : bad firstIn inputsL inputsR
  · rw [if_neg (by simp), hgood firstIn inputsL inputsR hb, sub_self]
  · rw [if_pos rfl]

/-! ## R0's two-axis program satisfies the hypotheses (non-vacuity check) -/

theorem firstWindowInput_bankStable : BankStable FirstWindowInput :=
  fun s hs w hw b => firstWindowInput_update s hs w hw b

theorem actualFirstWindowState_bank (Q : Point) (t : BasisState) (_ : FirstWindowInput t)
    (v : Wire) (hv : v ∈ streamAddress) : actualFirstWindowState Q t v = t v := by
  have hp := (show ∀ v ∈ streamAddress, v ∉ pointLogicalWires by decide +kernel) v hv
  simp only [actualFirstWindowState, pointWrite, if_neg hp]

/-- R0's `selectedSourceTwoAxes_mass`, re-derived from `selectedSourceTwoAxesOf_mass`. -/
theorem selectedSourceTwoAxes_mass_of_generic (Q : Point) (hQ : order • Q = 0) (hn : Q ≠ 0)
    (first : AdaptiveCircuit)
    (hfirst : CoherentlyImplementsOn first
      (Finsupp.lmapDomain ℂ ℂ (actualFirstWindowState Q)) FirstWindowInput)
    (call : OddWindow → AdaptiveCircuit) (left right : List OddWindow)
    (hcall : ∀ w ∈ left ++ right, CoherentlyImplementsOn (call w)
      (Finsupp.lmapDomain ℂ ℂ (actualBatchedWindowState Q w)) BatchedWindowValid)
    (terminal : List Bool → List Bool → Instrument)
    (ψ : State) (hψ : SupportedOn FirstWindowInput ψ) :
    (selectedSourceTwoAxes first call left right terminal).bornMass ψ =
      (selectedIdealTwoAxes Q left right terminal).bornMass ψ := by
  rw [← selectedIdealTwoAxesOf_actual]
  exact selectedSourceTwoAxesOf_mass firstWindowInput_bankStable batchedWindowValid_bankStable
    (fun s hs => firstWindowInput_pointWrite s hs _)
    (actualBatchedWindowState_bankPreserving Q hQ hn).valid first hfirst call left right hcall
    terminal ψ hψ

/-- R0's actual sources, in the deferred basis-state form: every hypothesis of
`selectedSourceTwoAxesOf_basis_mass` is discharged for R0's own program. -/
theorem actualSourcesTwoAxes_basis_mass (Q : Point) (hQ : order • Q = 0) (hn : Q ≠ 0)
    (left right : List OddWindow) (terminal : List Bool → List Bool → Instrument) :
    (selectedSourceTwoAxes (actualFirstSource Q) (actualOddSource Q) left right terminal).bornMass
      (ket (zeroBasisState[836 ↦ true])) =
      ((fourierOutcomes 16).map (fun firstOut =>
        ((windowOutputPaths left).map (fun lp =>
          ((windowOutputPaths right).map (fun rp =>
            (terminal ((lp.map Prod.snd).flatten.reverse ++ firstOut.reverse)
              (rp.map Prod.snd).flatten.reverse).bornMass
                (twoAxesBasisState (actualFirstWindowState Q) (actualBatchedWindowState Q)
                  firstOut lp rp (zeroBasisState[836 ↦ true])))).sum)).sum)).sum :=
  selectedSourceTwoAxesOf_basis_mass firstWindowInput_bankStable batchedWindowValid_bankStable
    (fun s hs => firstWindowInput_pointWrite s hs _) (actualFirstWindowState_bank Q)
    (actualBatchedWindowState_bankPreserving Q hQ hn) _ (actualFirstSource_coherent_input Q hQ)
    _ left right (fun w _ => actualOddSource_coherent Q hQ hn w) terminal _
    firstWindowInput_start
    (by
      intro v hv
      have hb : 855 ≤ v := by simpa [streamAddress, List.mem_range'_1] using (And.left (by
        simpa [streamAddress, List.mem_range'_1] using hv : 855 ≤ v ∧ v < 855 + 16))
      simp [upd, zeroBasisState, show v ≠ 836 by dsimp only [Wire] at *; omega])

end
end ShorECDLP.Paper2607_13816.ChallengeMigration
