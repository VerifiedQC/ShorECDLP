import ShorECDLP.Submission.«2607_13816».Challenge.A3Offset
import ShorECDLP.Submission.«2607_13816».Challenge.IdealDistribution

/-!
# A3.3d, part 3: one axis of addition windows, for any window family

R0's per-axis chain (`Challenge/AxisProbability.lean`, `TaggedAxis.lean`, `WindowBranchSum.lean`) is stated for
`OddWindow` labels, one public key and the window state `actualBatchedWindowState Q w`. The A3 axes need other
families: the left axis has left 15 under the key `2^240 • G`, and every right window is followed by its offset
gates. This file restates the chain for any index type `ι` with a call `call w`, a coherent ideal `ideal w` and
an outer window `win w` (for the record count and the decoder positions):

- `selSource` / `selIdeal`: the selected source and ideal axes (R0's `selectedSourceAxis` / `selectedIdealAxis`);
- `selSource_mass`: all arithmetic records are summed out (R0's `selectedSourceAxis_mass`);
- `taggedSel`, `selSource_tagged`, `taggedSel_transcript`: the Fourier tags, read at the windows' positions;
- `selIdeal_paths_mass`: the ideal axis as a sum over output paths of the branch map `axisBranch`.

The bank is R0's: H on `streamAddress`, Fourier on `streamAddress.reverse` = `a3BankWires.toList`.
-/

namespace ShorECDLP.Paper2607_13816.ChallengeMigration
open ShorECDLP Quantum ShorECDLP.Challenge ShorECDLP.Secp256k1

noncomputable section

attribute [local irreducible] fourierOutcomes streamAddress

/-! ## Support helpers -/

theorem a3_support_add {V : BasisState → Prop} {ψ φ : State}
    (hψ : SupportedOn V ψ) (hφ : SupportedOn V φ) : SupportedOn V (ψ+φ) := by
  intro s hs
  by_cases h : ψ s = 0
  · exact hφ s (by simpa [h] using hs)
  · exact hψ s h

theorem a3_support_smul {V : BasisState → Prop} {ψ : State} (c : ℂ)
    (hψ : SupportedOn V ψ) : SupportedOn V (c • ψ) := by
  intro s hs
  apply hψ s
  intro h
  exact hs (by simp [h])

theorem a3_support_linear (V W : BasisState → Prop) (L : State →ₗ[ℂ] State)
    (hL : ∀ s, V s → SupportedOn W (L (ket s))) (ψ : State)
    (hψ : SupportedOn V ψ) : SupportedOn W (L ψ) := by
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
    exact a3_support_add (a3_support_smul c (hL s hvs)) (ih hvψ)

/-- Offset gates are diagonal, so they keep every support. -/
theorem offsetGateList_supported (V : BasisState → Prop) (t : Nat) (ws : List Wire) (i : Nat)
    (ψ : State) (hψ : SupportedOn V ψ) : SupportedOn V (Quantum.run (offsetGateList t ws i) ψ) := by
  apply a3_support_linear V V _ ?_ ψ hψ
  intro s hs
  rw [offsetGateList_run_ket]
  exact a3_support_smul _ (supportedOn_ket _ _ hs)

/-! ## Selected source and ideal axes -/

variable {ι : Type}

/-- R0's `selectedSourceAxis` for any window family. -/
noncomputable def selSource (call : ι → AdaptiveCircuit) :
    List ι → List Bool → (List Bool → Instrument) → Instrument
  | [], prior, terminal => terminal prior
  | w :: ws, prior, terminal =>
      streamBlockContinuation (call w) prior
        (fun bits => selSource call ws (bits.reverse ++ prior) terminal)

/-- R0's `selectedIdealAxis` for any family of ideal window maps. -/
noncomputable def selIdeal (ideal : ι → State →ₗ[ℂ] State) :
    List ι → List Bool → (List Bool → Instrument) → Instrument
  | [], prior, terminal => terminal prior
  | w :: ws, prior, terminal =>
      (fourierContinuationInstrument prior
        (fun bits => selIdeal ideal ws (bits.reverse ++ prior) terminal)).map
        (fun b => InstrumentBranch.seq ⟨[], (ideal w).comp (Quantum.run (streamAddress.map Gate.H))⟩ b)

theorem selIdeal_cons_mass (ideal : ι → State →ₗ[ℂ] State) (w : ι) (ws : List ι)
    (prior : List Bool) (terminal : List Bool → Instrument) (ψ : State) :
    (selIdeal ideal (w :: ws) prior terminal).bornMass ψ =
      (fourierContinuationInstrument prior
        (fun bits => selIdeal ideal ws (bits.reverse ++ prior) terminal)).bornMass
        (ideal w (Quantum.run (streamAddress.map Gate.H) ψ)) := by
  simp only [selIdeal, Instrument.bornMass, List.map_map, Function.comp_def,
    InstrumentBranch.seq, LinearMap.comp_apply]

/-- Validity of the shared bank: kept by its H gates and by its Fourier branches. -/
def BankValid (V : BasisState → Prop) : Prop :=
  (∀ ψ, SupportedOn V ψ → SupportedOn V (Quantum.run (streamAddress.map Gate.H) ψ)) ∧
  (∀ prior bits ψ, SupportedOn V ψ →
    SupportedOn V (fourierBranch .inverse streamAddress.reverse prior bits ψ))

theorem batchedWindowValid_bankValid : BankValid BatchedWindowValid :=
  ⟨fun ψ hψ => batchedWindowValid_prepare _ (fun _ h => h) ψ hψ,
   fun prior bits ψ hψ => batchedWindowValid_fourierBranch _ _
    (fun v hv => by simpa only [List.mem_reverse] using hv) prior bits ψ hψ⟩

/-- A window family whose calls coherently implement their ideals on `V`, which the ideals keep. -/
def WindowsCoherent (call : ι → AdaptiveCircuit) (ideal : ι → State →ₗ[ℂ] State)
    (V : BasisState → Prop) (ws : List ι) : Prop :=
  ∀ w ∈ ws, CoherentlyImplementsOn (call w) (ideal w) V ∧
    ∀ ψ, SupportedOn V ψ → SupportedOn V (ideal w ψ)

/-- All arithmetic records may be summed out before any selected terminal (R0's `selectedSourceAxis_mass`). -/
theorem selSource_mass (call : ι → AdaptiveCircuit) (ideal : ι → State →ₗ[ℂ] State)
    (V : BasisState → Prop) (hV : BankValid V) (ws : List ι) (hws : WindowsCoherent call ideal V ws)
    (prior : List Bool) (terminal : List Bool → Instrument) (ψ : State) (hψ : SupportedOn V ψ) :
    (selSource call ws prior terminal).bornMass ψ = (selIdeal ideal ws prior terminal).bornMass ψ := by
  induction ws generalizing prior ψ with
  | nil => rfl
  | cons w ws ih =>
    rw [selSource, streamBlockContinuation_mass (hws w (by simp)).1 _ _ _ (hV.1 ψ hψ),
      selIdeal_cons_mass]
    apply fourierContinuationInstrument_mass_congr
    intro bits _
    apply ih (fun v hv => hws v (List.mem_cons_of_mem w hv))
    exact hV.2 _ _ _ ((hws w (by simp)).2 _ (hV.1 ψ hψ))

/-- Replacing the terminal of an ideal axis only needs equality on valid states. -/
theorem selIdeal_terminal_congr (ideal : ι → State →ₗ[ℂ] State) (V : BasisState → Prop)
    (hV : BankValid V) (ws : List ι) (hws : ∀ w ∈ ws, ∀ ψ, SupportedOn V ψ → SupportedOn V (ideal w ψ))
    (prior : List Bool) (terminal terminal' : List Bool → Instrument)
    (he : ∀ prior ψ, SupportedOn V ψ → (terminal prior).bornMass ψ = (terminal' prior).bornMass ψ)
    (ψ : State) (hψ : SupportedOn V ψ) :
    (selIdeal ideal ws prior terminal).bornMass ψ = (selIdeal ideal ws prior terminal').bornMass ψ := by
  induction ws generalizing prior ψ with
  | nil => exact he prior ψ hψ
  | cons w ws ih =>
    rw [selIdeal_cons_mass, selIdeal_cons_mass]
    apply fourierContinuationInstrument_mass_congr
    intro bits _
    apply ih (fun v hv => hws v (List.mem_cons_of_mem w hv))
    exact hV.2 _ _ _ (hws w (by simp) _ (hV.1 ψ hψ))

/-- A constant terminal gives the actual stream axis (R0's `selectedSourceAxis_constant`). -/
theorem selSource_constant (call : ι → AdaptiveCircuit) (ws : List ι) (prior : List Bool)
    (tail : AdaptiveCircuit) :
    selSource call ws prior (fun _ => tail.run) = (streamAxis (ws.map call) prior tail).run := by
  induction ws generalizing prior with
  | nil => rfl
  | cons w ws ih =>
    simp only [selSource, List.map_cons, streamAxis_cons_run, streamBlockContinuation, ih]

/-! ## Fourier tags and the decoder positions -/

/-- R0's `taggedSourceAxis` for any window family. -/
noncomputable def taggedSel (call : ι → AdaptiveCircuit) :
    List ι → List Bool → List (List Bool × InstrumentBranch)
  | [], prior => [(prior, ⟨[], LinearMap.id⟩)]
  | w :: ws, prior => (streamBlockOutcomes (call w) prior).flatMap (fun a =>
      (taggedSel call ws (a.1.reverse ++ prior)).map (fun b => (b.1, a.2.seq b.2)))

theorem selSource_tagged (call : ι → AdaptiveCircuit) (ws : List ι) (prior : List Bool)
    (terminal : List Bool → Instrument) :
    selSource call ws prior terminal =
      (taggedSel call ws prior).flatMap (fun a => (terminal a.1).map a.2.seq) := by
  induction ws generalizing prior with
  | nil =>
    simp only [selSource, taggedSel, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    have he : (InstrumentBranch.seq ⟨[], LinearMap.id⟩) = (fun b => b) := by
      funext b
      cases b
      simp [InstrumentBranch.seq]
    rw [he, List.map_id']
  | cons w ws ih =>
    simp only [selSource, streamBlockContinuation, taggedSel, ih,
      List.flatMap_assoc, List.flatMap_map, List.map_flatMap, List.map_map, Function.comp_def]
    apply List.flatMap_congr
    intro a _
    apply List.flatMap_congr
    intro b _
    apply List.map_congr_left
    intro c _
    cases a with | mk atag a =>
      cases b with | mk btag b =>
        cases a; cases b; cases c
        simp only [InstrumentBranch.seq, List.append_assoc, LinearMap.comp_assoc]

/-- The tag of an axis branch is its Fourier record, newest first, in front of the prior; the records
are those of the windows `win w` (R0's `taggedSourceAxis_transcript`). -/
theorem taggedSel_transcript {n : Nat} (call : ι → AdaptiveCircuit) (win : ι → OuterWindow n)
    (ws : List ι) (hcount : ∀ w ∈ ws, ∀ b ∈ (call w).run, b.history.length = (win w).count)
    (prior : List Bool) (tagged : List Bool × InstrumentBranch)
    (ht : tagged ∈ taggedSel call ws prior) :
    ∃ bits, AxisTranscript (ws.map win) tagged.2.history bits ∧ tagged.1 = bits.reverse ++ prior := by
  induction ws generalizing prior tagged with
  | nil =>
    simp only [taggedSel, List.mem_singleton] at ht
    subst tagged
    exact ⟨[], AxisTranscript.nil, rfl⟩
  | cons w ws ih =>
    obtain ⟨a, ha, ht⟩ := List.mem_flatMap.mp ht
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ht
    obtain ⟨ar, har, hbits, hhist⟩ := streamBlockOutcomes_split (call w) _ (hcount w (by simp)) prior a ha
    obtain ⟨bits, htrans, hprior⟩ := ih (fun v hv => hcount v (List.mem_cons_of_mem w hv)) _ b hb
    refine ⟨a.1 ++ bits, ?_, ?_⟩
    · simpa only [List.map_cons, InstrumentBranch.seq, hhist, List.append_assoc] using
        AxisTranscript.cons (win w) (ws.map win) ar a.1 b.2.history bits har hbits htrans
    · simpa only [List.reverse_append, List.append_assoc] using hprior

/-! ## Output paths of an ideal axis -/

/-- R0's `actualAxisBranch` for any family of ideal window maps. -/
noncomputable def axisBranch (ideal : ι → State →ₗ[ℂ] State) :
    List (ι × List Bool) → List Bool → State →ₗ[ℂ] State
  | [], _ => LinearMap.id
  | (w, output) :: windows, prior =>
      (axisBranch ideal windows (output.reverse ++ prior)).comp
        ((fourierBranch .inverse streamAddress.reverse prior output).comp
          ((ideal w).comp (Quantum.run (streamAddress.map Gate.H))))

/-- R0's `windowOutputPaths` for any index type. -/
noncomputable def outputPaths : List ι → List (List (ι × List Bool))
  | [] => [[]]
  | w :: windows => (fourierOutcomes 16).flatMap (fun bits =>
      (outputPaths windows).map (fun path => (w, bits) :: path))

theorem selIdeal_paths (ideal : ι → State →ₗ[ℂ] State) (windows : List ι)
    (prior : List Bool) (terminal : List Bool → Instrument) :
    selIdeal ideal windows prior terminal =
      (outputPaths windows).flatMap (fun path =>
        (terminal ((path.map Prod.snd).flatten.reverse ++ prior)).map (fun b =>
          InstrumentBranch.seq ⟨(path.map Prod.snd).flatten, axisBranch ideal path prior⟩ b)) := by
  induction windows generalizing prior with
  | nil =>
    simp only [selIdeal, outputPaths, List.flatMap_cons, List.flatMap_nil,
      List.map_nil, List.flatten_nil, List.reverse_nil, List.nil_append, List.append_nil, axisBranch]
    apply Eq.symm
    apply List.map_id''
    intro b
    cases b
    simp [InstrumentBranch.seq]
  | cons w windows ih =>
    simp only [selIdeal, fourierContinuationInstrument, ih, outputPaths,
      List.map_flatMap, List.flatMap_map, List.flatMap_assoc, List.map_map,
      Function.comp_def, List.map_cons, List.flatten_cons, List.reverse_append,
      List.append_assoc, axisBranch]
    apply List.flatMap_congr
    intro output _
    apply List.flatMap_congr
    intro path _
    apply List.map_congr_left
    intro b _
    cases b
    simp [InstrumentBranch.seq, LinearMap.comp_assoc, List.append_assoc]

theorem selIdeal_paths_mass (ideal : ι → State →ₗ[ℂ] State) (windows : List ι)
    (prior : List Bool) (terminal : List Bool → Instrument) (ψ : State) :
    (selIdeal ideal windows prior terminal).bornMass ψ =
      ((outputPaths windows).map (fun path =>
        (terminal ((path.map Prod.snd).flatten.reverse ++ prior)).bornMass
          (axisBranch ideal path prior ψ))).sum := by
  rw [selIdeal_paths]
  simp only [Instrument.bornMass, List.map_flatMap, List.map_map,
    Function.comp_def, InstrumentBranch.seq, LinearMap.comp_apply]
  generalize outputPaths windows = paths
  induction paths with
  | nil => rfl
  | cons path paths ih =>
    simpa only [List.flatMap_cons, List.map_cons, List.sum_cons, List.sum_append] using
      congrArg (_ + ·) ih

theorem outputPaths_zip (windows : List ι) :
    outputPaths windows = (axisInputWords windows.length).map (windows.zip ·) := by
  induction windows with
  | nil => rfl
  | cons w windows ih =>
    simp only [outputPaths, List.length_cons, axisInputWords, List.map_flatMap,
      List.map_map, Function.comp_def, List.zip_cons_cons, ih]

/-! ## Point semantics of a window family -/

/-- On the base state `s`, every window of `ws` followed by its Fourier branch acts on a point-written state
as a coherent sum over its bank input (in `streamAddress` order): the digit point `digit w v`, `v` the input's
value, and the bank phase `phase w input`. -/
def WindowPointSum (ideal : ι → State →ₗ[ℂ] State) (digit : ι → Nat → Point) (phase : ι → List Bool → ℂ)
    (s : BasisState) (ws : List ι) : Prop :=
  ∀ w ∈ ws, ∀ prior output P,
    fourierBranch .inverse streamAddress.reverse prior output
      (ideal w (Quantum.run (streamAddress.map Gate.H) (ket (pointWrite P s)))) =
      (((((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) ^ 16) •
        ((fourierOutcomes 16).map (fun input =>
          (fourierBitAmplitude .inverse input.reverse prior output * phase w input) •
            ket (pointWrite (P + digit w (boolWordToNat input)) s))).sum

/-- R0's `pointAxisKernel` for any window family, with the bank phases. -/
noncomputable def a3PointKernel (digit : ι → Nat → Point) (phase : ι → List Bool → ℂ) (s : BasisState) :
    List (ι × List Bool) → List Bool → Point → State
  | [], _, P => ket (pointWrite P s)
  | (w, output) :: windows, prior, P =>
      (((((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) ^ 16) •
        ((fourierOutcomes 16).map (fun input =>
          (fourierBitAmplitude .inverse input.reverse prior output * phase w input) •
            a3PointKernel digit phase s windows (output.reverse ++ prior)
              (P + digit w (boolWordToNat input)))).sum

/-- R0's `actualAxisBranch_point`: along fixed outputs, the axis is one coherent point sum. -/
theorem axisBranch_point (ideal : ι → State →ₗ[ℂ] State) (digit : ι → Nat → Point)
    (phase : ι → List Bool → ℂ) (s : BasisState) (ws : List ι) (h : WindowPointSum ideal digit phase s ws)
    (windows : List (ι × List Bool)) (hw : ∀ p ∈ windows, p.1 ∈ ws) (prior : List Bool) (P : Point) :
    axisBranch ideal windows prior (ket (pointWrite P s)) = a3PointKernel digit phase s windows prior P := by
  induction windows generalizing prior P with
  | nil => rfl
  | cons p windows ih =>
    obtain ⟨w, output⟩ := p
    simp only [axisBranch, LinearMap.comp_apply]
    rw [h w (hw (w, output) (by simp)) prior output P]
    simp only [map_smul, map_list_sum, List.map_map, Function.comp_def,
      ih (fun p hp => hw p (List.mem_cons_of_mem _ hp)), a3PointKernel]

/-- The end point of a walk along given bank inputs. -/
noncomputable def a3InputEnd (digit : ι → Nat → Point) :
    List (ι × List Bool) → List (List Bool) → Point → Point
  | (w, _) :: windows, input :: inputs, P => a3InputEnd digit windows inputs (P + digit w (boolWordToNat input))
  | _, _, P => P

/-- The amplitude of a walk along given bank inputs. -/
noncomputable def a3InputWeight (phase : ι → List Bool → ℂ) :
    List (ι × List Bool) → List Bool → List (List Bool) → ℂ
  | (w, output) :: windows, prior, input :: inputs =>
      (((((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) ^ 16) *
        (fourierBitAmplitude .inverse input.reverse prior output * phase w input) *
          a3InputWeight phase windows (output.reverse ++ prior) inputs
  | _, _, _ => 1

private theorem a3_flat_sum {A B : Type} [AddCommMonoid B] (xs : List A) (f : A → List B) :
    (xs.flatMap f).sum = (xs.map (fun x => (f x).sum)).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [List.flatMap_cons, ih]

/-- R0's `pointAxisKernel_inputs`: the kernel is one sum over all bank input words. -/
theorem a3PointKernel_inputs (digit : ι → Nat → Point) (phase : ι → List Bool → ℂ) (s : BasisState)
    (windows : List (ι × List Bool)) (prior : List Bool) (P : Point) :
    a3PointKernel digit phase s windows prior P =
      ((axisInputWords windows.length).map (fun inputs =>
        a3InputWeight phase windows prior inputs •
          ket (pointWrite (a3InputEnd digit windows inputs P) s))).sum := by
  induction windows generalizing prior P with
  | nil => simp [a3PointKernel, axisInputWords, a3InputWeight, a3InputEnd]
  | cons p windows ih =>
    obtain ⟨w, output⟩ := p
    simp only [a3PointKernel, List.length_cons, axisInputWords, List.map_flatMap,
      List.map_map, Function.comp_def, a3InputWeight, a3InputEnd, a3_flat_sum]
    simp_rw [ih]
    simp only [smul_smul, List.smul_sum, List.map_map, Function.comp_def]
    congr 1
    apply List.map_congr_left
    intro input _
    congr 1
    apply List.map_congr_left
    intro inputs _
    congr 1
    ring

theorem a3InputEnd_sum (digit : ι → Nat → Point) (windows : List (ι × List Bool))
    (inputs : List (List Bool)) (P : Point) :
    a3InputEnd digit windows inputs P =
      P + ((windows.zip inputs).map (fun p => digit p.1.1 (boolWordToNat p.2))).sum := by
  induction windows generalizing inputs P with
  | nil => simp [a3InputEnd]
  | cons w windows ih =>
    cases inputs with
    | nil => simp [a3InputEnd]
    | cons input inputs =>
      obtain ⟨w, output⟩ := w
      simp only [a3InputEnd, List.zip_cons_cons, List.map_cons, List.sum_cons, ih]
      exact add_assoc _ _ _

/-- A walk's amplitude: the Hadamard factors, the bank phases and R0's cross-window Fourier amplitude. -/
theorem a3InputWeight_amplitude (phase : ι → List Bool → ℂ) (windows : List (ι × List Bool))
    (prior : List Bool) (inputs : List (List Bool)) (hl : inputs.length = windows.length) :
    a3InputWeight phase windows prior inputs =
      (((((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) ^ (16 * windows.length)) *
        ((windows.zip inputs).map (fun p => phase p.1.1 p.2)).prod *
        windowFourierAmplitude .inverse ((windows.zip inputs).map (fun p => (p.2.reverse, p.1.2))) prior := by
  induction windows generalizing prior inputs with
  | nil =>
    have he : inputs = [] := List.length_eq_zero_iff.mp hl
    subst inputs
    simp [a3InputWeight, windowFourierAmplitude]
  | cons w windows ih =>
    cases inputs with
    | nil => simp at hl
    | cons input inputs =>
      have ht : inputs.length = windows.length := by simpa using hl
      obtain ⟨w, output⟩ := w
      simp only [a3InputWeight, List.zip_cons_cons, List.map_cons, List.prod_cons,
        windowFourierAmplitude, List.length_cons]
      rw [ih _ inputs ht, show 16 * (windows.length + 1) = 16 + 16 * windows.length by omega, pow_add]
      ring

/-! ## The two A3 window families -/

theorem a3BankWires_stream : a3BankWires.toList = streamAddress.reverse := by
  rw [a3BankWires_toList]
  unfold streamAddress
  rfl

/-- `window_branch_uniform` with the offset gates between the window and its Fourier branch. -/
theorem window_branch_uniform_offset (ws : List Wire) (hn : ws.Nodup) (f : BasisState → BasisState)
    (t i : Nat) (prior output : List Bool) (s : BasisState) (hz : Clean ws s)
    (hf : ∀ input ∈ fourierOutcomes ws.length, ws.map (f (phaseWordState ws input s)) = input) :
    fourierBranch .inverse ws.reverse prior output
      (Quantum.run (offsetGateList t ws.reverse i)
        (Finsupp.lmapDomain ℂ ℂ f (Quantum.run (ws.map Gate.H) (ket s)))) =
      (((((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) ^ ws.length) •
        ((fourierOutcomes ws.length).map (fun input =>
          (fourierBitAmplitude .inverse input.reverse prior output * offsetWordPhase t input.reverse i) •
            ket (fourierClear ws.reverse (f (phaseWordState ws input s))))).sum := by
  classical
  rw [phaseHadamards_uniform ws hn s hz, map_smul, map_smul, map_smul]
  congr 1
  simp only [phaseUniformSum, map_list_sum, List.map_map, Function.comp_def]
  apply congrArg List.sum
  apply List.map_congr_left
  intro input hi
  rw [show Finsupp.lmapDomain ℂ ℂ f (ket (phaseWordState ws input s)) =
      ket (f (phaseWordState ws input s)) by simp [ket],
    offsetGateList_run_ket, map_smul, fourierBranch_ket,
    branchCoeff_amplitude .inverse ws.reverse (List.nodup_reverse.mpr hn), smul_smul,
    List.map_reverse, hf input hi, mul_comm]

/-- The left axis: each A3 addition window is R0's template window under its key (`a3AdditionWindow_run_eq`). -/
noncomputable def a3LeftIdeal (Q : Point) (W : A3AddWindow) : State →ₗ[ℂ] State :=
  Finsupp.lmapDomain ℂ ℂ (actualBatchedWindowState (W.key Q) W.template)

noncomputable def a3LeftDigit (Q : Point) (W : A3AddWindow) (v : Nat) : Point :=
  windowDigitPoint (W.key Q) W.template v

theorem a3Left_pointSum (Q : Point) (hQ : order • Q = 0) (hn : Q ≠ 0) (s : BasisState)
    (hs : FirstWindowInput s) (hz : Clean streamAddress s) (ws : List A3AddWindow) :
    WindowPointSum (a3LeftIdeal Q) (a3LeftDigit Q) (fun _ _ => 1) s ws := by
  intro W _ prior output P
  rw [a3LeftIdeal, actual_window_point_sum (W.key Q) (W.key_order Q hQ) (W.key_ne_zero Q hn)
    W.template prior output P s hs hz]
  simp only [mul_one, a3LeftDigit]

/-- The right axis: right window `k` (R0's right 12 − k) followed by the offset gates of its bank,
at axis indices 7 + 16k, … (`a3RightAxisWindows`). -/
def a3RightTemplate (k : Fin 13) : OddWindow := .right ⟨12 - k.val, by omega⟩

noncomputable def a3RightIdeal (Q : Point) (k : Fin 13) : State →ₗ[ℂ] State :=
  (Quantum.run (offsetGateList 12 a3BankWires.toList (7 + 16 * k.val))).comp
    (Finsupp.lmapDomain ℂ ℂ (actualBatchedWindowState Q (a3RightTemplate k)))

noncomputable def a3RightDigit (Q : Point) (k : Fin 13) (v : Nat) : Point :=
  windowDigitPoint Q (a3RightTemplate k) v

/-- The bank phase of right window `k` on its input (in `streamAddress` order). -/
noncomputable def a3RightOffset (k : Fin 13) (input : List Bool) : ℂ :=
  offsetWordPhase 12 input.reverse (7 + 16 * k.val)

theorem a3Right_pointSum (Q : Point) (hQ : order • Q = 0) (hn : Q ≠ 0) (s : BasisState)
    (hs : FirstWindowInput s) (hz : Clean streamAddress s) (ws : List (Fin 13)) :
    WindowPointSum (a3RightIdeal Q) (a3RightDigit Q) a3RightOffset s ws := by
  intro k _ prior output P
  have hc : Clean streamAddress (pointWrite P s) := by
    intro v hv
    have hp := (show ∀ v ∈ streamAddress, v ∉ pointLogicalWires by decide +kernel) v hv
    simpa only [pointWrite, if_neg hp] using hz v hv
  have hlen : streamAddress.length = 16 := by decide +kernel
  rw [a3RightIdeal, LinearMap.comp_apply, a3BankWires_stream,
    window_branch_uniform_offset streamAddress (by decide +kernel) _ 12 (7 + 16 * k.val) prior output _ hc
      (fun input hi => actual_window_address_word Q hQ hn _ _ (firstWindowInput_pointWrite s hs P) input
        ((fourierOutcomes_mem _ _).mp hi))]
  rw [hlen]
  apply congrArg (fun φ : State => (((((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) ^ 16) • φ)
  apply congrArg List.sum
  apply List.map_congr_left
  intro input hi
  rw [actual_window_assigned_clear Q hQ hn _ P s hs hz input
    (by simpa only [hlen] using (fourierOutcomes_mem 16 input).mp hi)]
  rfl

end
end ShorECDLP.Paper2607_13816.ChallengeMigration
