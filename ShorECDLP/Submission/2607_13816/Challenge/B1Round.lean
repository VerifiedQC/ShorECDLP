import ShorECDLP.Submission.«2607_13816».Challenge.B1Window
import ShorECDLP.Submission.«2607_13816».Challenge.B1Parseval

/-!
# B1.5: B1's round in deferred form, and its loss against the exact reference

This file instantiates R0's deferred two-axis chain (`B1Axis.lean`, R9) for B1's program
(`B1Table.lean`, `B1Window.lean`, R13) and bounds the difference with the exact reference by
Parseval (`B1Parseval.lean`, R16).

- **Fixed positions for any window family.** R0's `selectedSourceTwoAxes_fixed_filter`
  (`TaggedTwoAxes.lean`) hard-codes the record counts of `actualFirstWindow` and
  `actualBatchedWindow`; only `.count` is used, so `selectedSourceTwoAxes_fixed_filterOf` takes the
  first window and the window family as parameters. R0's lemma is its instance.
- **B1's round.** Under the fixed positions of `b1OuterPlan`, the accepted mass of B1's round is
  `Σ_o [accept o] · normSq B_o` with `B_o = twoAxesBasisState b1FirstWindowState (b1WindowState Q) o s₀`
  (`b1RoundSource_fixedPair_mass`, `b1CompiledRound_fixedPair_mass`).
- **The exact reference** is `E_o = twoAxesBasisState b1FirstWindowState (actualBatchedWindowState Q) o s₀`:
  B1's Q-free first load followed by R0's exact additions.
- **Bad words** (`b1Bad`): malformed words (review-R9 N3), and words whose exact walk starts some
  window on an exceptional point of that window's addend (`walkExceptional`). Off them the two walks
  agree (`b1_good_endState`, from `b1_windowStep_eq_actual`).
- **The loss.** `Σ_o normSq (B_o − E_o) ≤ 2 · 2^-(16·(1 + |left| + |right|)) · b1BadCount`
  (`b1Round_delta_le`); on R0's layout, with B1.1d's count `b1BadCount ≤ 2^227` taken as the
  named hypothesis `B1BadCountBound Q`, it is `≤ 2^-236` (`b1Round_delta_le_of_count`).
-/

namespace ShorECDLP.Paper2607_13816.ChallengeMigration
open Quantum ShorECDLP.Challenge Secp256k1
noncomputable section
attribute [local irreducible] fourierOutcomes streamAddress

/-! ## Fixed positions for any window family -/

theorem taggedSourceAxis_transcriptOf {n : Nat} (call : OddWindow → AdaptiveCircuit)
    (W : OddWindow → OuterWindow n) (ws : List OddWindow)
    (hcount : ∀ w ∈ ws, ∀ b ∈ (call w).run, b.history.length = (W w).count)
    (prior : List Bool) (tagged : List Bool × InstrumentBranch)
    (ht : tagged ∈ taggedSourceAxis call ws prior) :
    ∃ bits, AxisTranscript (ws.map W) tagged.2.history bits ∧
      tagged.1 = bits.reverse ++ prior := by
  induction ws generalizing prior tagged with
  | nil =>
    simp only [taggedSourceAxis, List.mem_singleton] at ht
    subst tagged
    exact ⟨[], AxisTranscript.nil, rfl⟩
  | cons w ws ih =>
    obtain ⟨a, ha, ht⟩ := List.mem_flatMap.mp ht
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ht
    obtain ⟨ar, har, hbits, hhist⟩ :=
      streamBlockOutcomes_split (call w) _ (hcount w (by simp)) prior a ha
    obtain ⟨bits, htrans, hprior⟩ := ih (fun v hv => hcount v (List.mem_cons_of_mem w hv)) _ b hb
    refine ⟨a.1 ++ bits, ?_, ?_⟩
    · simpa only [List.map_cons, InstrumentBranch.seq, hhist, List.append_assoc] using
        AxisTranscript.cons (W w) (ws.map W) ar a.1 b.2.history bits har hbits htrans
    · simpa only [List.reverse_append, List.append_assoc] using hprior

theorem taggedSourceTwoAxes_readWordsOf {n : Nat} (first : AdaptiveCircuit) (W0 : OuterWindow n)
    (hfirst : ∀ b ∈ first.run, b.history.length = W0.count)
    (call : OddWindow → AdaptiveCircuit) (W : OddWindow → OuterWindow n)
    (left right : List OddWindow)
    (hcall : ∀ w ∈ left ++ right, ∀ b ∈ (call w).run, b.history.length = (W w).count)
    (tagged : (List Bool × List Bool) × InstrumentBranch)
    (ht : tagged ∈ taggedSourceTwoAxes first call left right) (before after : List Bool) :
    readWord (before ++ tagged.2.history ++ after) (axisPositions (W0 :: left.map W) before.length) =
        some (fourierWordLSB tagged.1.1.reverse) ∧
    readWord (before ++ tagged.2.history ++ after)
      (axisPositions (right.map W) (before.length + axisCount (W0 :: left.map W))) =
        some (fourierWordLSB tagged.1.2.reverse) := by
  obtain ⟨a, ha, ht⟩ := List.mem_flatMap.mp ht
  obtain ⟨l, hl, ht⟩ := List.mem_flatMap.mp ht
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp ht
  obtain ⟨ar, har, hbs, hah⟩ := streamBlockOutcomes_split first _ hfirst List.nil a ha
  obtain ⟨lbs, hlt, hltag⟩ := taggedSourceAxis_transcriptOf call W left
    (fun w hw => hcall w (List.mem_append_left _ hw)) a.1.reverse l hl
  obtain ⟨rbs, hrt, hrtag⟩ := taggedSourceAxis_transcriptOf call W right
    (fun w hw => hcall w (List.mem_append_right _ hw)) List.nil r hr
  have hleft : AxisTranscript (W0 :: left.map W) (a.2.history ++ l.2.history) (a.1 ++ lbs) := by
    rw [hah]
    exact AxisTranscript.cons _ _ ar a.1 l.2.history lbs har hbs hlt
  have hlword := hleft.readWord before (r.2.history ++ after)
  have hrword := hrt.readWord (before ++ a.2.history ++ l.2.history) after
  have hllength := hleft.history_length
  constructor
  · simpa only [InstrumentBranch.seq, List.append_assoc, hltag, ← List.reverse_append,
      List.reverse_reverse] using hlword
  · have he : (before ++ a.2.history ++ l.2.history).length =
        before.length + axisCount (W0 :: left.map W) := by
      simpa only [List.length_append, Nat.add_assoc] using congrArg (before.length + ·) hllength
    rw [he] at hrword
    simpa only [InstrumentBranch.seq, List.append_assoc, hrtag, List.append_nil,
      List.reverse_reverse] using hrword

/-- R0's `selectedSourceTwoAxes_fixed_filter` for any first window `W0` and window family `W`:
fixed record positions select the same event as the Fourier tags. -/
theorem selectedSourceTwoAxes_fixed_filterOf {n : Nat} (first : AdaptiveCircuit)
    (W0 : OuterWindow n) (hfirst : ∀ b ∈ first.run, b.history.length = W0.count)
    (call : OddWindow → AdaptiveCircuit) (W : OddWindow → OuterWindow n)
    (left right : List OddWindow)
    (hcall : ∀ w ∈ left ++ right, ∀ b ∈ (call w).run, b.history.length = (W w).count)
    (tail : AdaptiveCircuit) (accept : Nat → Nat → Bool) :
    selectedSourceTwoAxes first call left right (fun lhs rhs =>
      if accept (fourierWordLSB lhs.reverse) (fourierWordLSB rhs.reverse) then tail.run else []) =
      (streamAxis (first :: left.map call) List.nil
        (streamAxis (right.map call) List.nil tail)).run.filter (fun (b : InstrumentBranch) =>
          fixedPairAccept (axisPositions (W0 :: left.map W) 0)
            (axisPositions (right.map W) (axisCount (W0 :: left.map W))) accept b.history) := by
  rw [← selectedSourceTwoAxes_constant first call left right tail]
  rw [selectedSourceTwoAxes_tagged, selectedSourceTwoAxes_tagged, List.filter_flatMap]
  apply List.flatMap_congr
  intro a ha
  have hp (b : InstrumentBranch) :
      fixedPairAccept (axisPositions (W0 :: left.map W) 0)
        (axisPositions (right.map W) (axisCount (W0 :: left.map W))) accept (a.2.seq b).history =
      accept (fourierWordLSB a.1.1.reverse) (fourierWordLSB a.1.2.reverse) := by
    have h := taggedSourceTwoAxes_readWordsOf first W0 hfirst call W left right hcall a ha
      List.nil b.history
    simp only [List.nil_append, List.length_nil, Nat.zero_add] at h
    simp only [fixedPairAccept, InstrumentBranch.seq, h.1, h.2, Option.bind_some,
      Option.map_some, Option.getD_some]
  rw [List.filter_map]
  simp only [Function.comp_def, hp]
  split <;> simp_all

/-- R0's lemma is the instance at R0's windows (non-vacuity of the window-family parameter). -/
theorem selectedSourceTwoAxes_fixed_filter_of_generic (first : AdaptiveCircuit)
    (hfirst : ∀ b ∈ first.run, b.history.length = actualFirstWindow.count)
    (call : OddWindow → AdaptiveCircuit) (left right : List OddWindow)
    (hcall : ∀ w ∈ left ++ right, ∀ b ∈ (call w).run,
      b.history.length = (actualBatchedWindow w).count)
    (tail : AdaptiveCircuit) (accept : Nat → Nat → Bool) :
    selectedSourceTwoAxes first call left right (fun lhs rhs =>
      if accept (fourierWordLSB lhs.reverse) (fourierWordLSB rhs.reverse) then tail.run else []) =
      (streamAxis (first :: left.map call) List.nil
        (streamAxis (right.map call) List.nil tail)).run.filter (fun (b : InstrumentBranch) =>
          fixedPairAccept (axisPositions (actualFirstWindow :: left.map actualBatchedWindow) 0)
            (axisPositions (right.map actualBatchedWindow)
              (axisCount (actualFirstWindow :: left.map actualBatchedWindow))) accept b.history) :=
  selectedSourceTwoAxes_fixed_filterOf first actualFirstWindow hfirst call actualBatchedWindow
    left right hcall tail accept

/-! ## B1's round under fixed positions -/

theorem b1OddSource_history_length (Q : Point) (hQ : order • Q = 0) (w : OddWindow)
    (b : InstrumentBranch) (hb : b ∈ (b1OddSource Q w).run) :
    b.history.length = (b1Window w).count := by
  have he := b1Window_run w 0 Q hQ Fin.elim0
  rw [← he] at hb
  simpa only [Nat.zero_add, Nat.sub_zero] using
    straight_history_length ((b1Window w).program 0) (readConstant b1CoefficientAt Q) Fin.elim0 b hb

theorem b1FirstSource_history_length (b : InstrumentBranch) (hb : b ∈ b1FirstSource.run) :
    b.history.length = actualFirstWindow.count := by
  have he := b1FirstWindow_run 0 0 (by simp) Fin.elim0
  rw [← he] at hb
  simpa only [Nat.zero_add, Nat.sub_zero] using
    straight_history_length (actualFirstWindow.program 0) (readConstant b1CoefficientAt 0)
      Fin.elim0 b hb

theorem b1_start_clean : Clean streamAddress (zeroBasisState[836 ↦ true]) := by
  intro v hv
  have hb : 855 ≤ v ∧ v < 871 := by simpa [streamAddress, List.mem_range'_1] using hv
  simp [upd, zeroBasisState, show v ≠ 836 by dsimp only [Wire] at *; omega]

/-- B1's two-axis sources under fixed positions, in the deferred basis-state form. -/
theorem b1Sources_fixedPair_mass (Q : Point) (hQ : order • Q = 0) (left right : List OddWindow)
    (tail : AdaptiveCircuit) (accept : Nat → Nat → Bool) :
    Instrument.bornMass ((streamAxis (b1FirstSource :: left.map (b1OddSource Q)) List.nil
      (streamAxis (right.map (b1OddSource Q)) List.nil tail)).run.filter (fun (b : InstrumentBranch) =>
        fixedPairAccept (axisPositions (actualFirstWindow :: left.map b1Window) 0)
          (axisPositions (right.map b1Window)
            (axisCount (actualFirstWindow :: left.map b1Window))) accept b.history))
      (ket (zeroBasisState[836 ↦ true])) =
      ((fourierOutcomes 16).map (fun firstOut =>
        ((windowOutputPaths left).map (fun lp =>
          ((windowOutputPaths right).map (fun rp =>
            Instrument.bornMass
              (if accept (fourierWordLSB ((lp.map Prod.snd).flatten.reverse ++ firstOut.reverse).reverse)
                  (fourierWordLSB ((rp.map Prod.snd).flatten.reverse).reverse) then tail.run else [])
              (twoAxesBasisState b1FirstWindowState (b1WindowState Q) firstOut lp rp
                (zeroBasisState[836 ↦ true])))).sum)).sum)).sum := by
  rw [← selectedSourceTwoAxes_fixed_filterOf b1FirstSource actualFirstWindow
    b1FirstSource_history_length (b1OddSource Q) b1Window left right
    (fun w _ b hb => b1OddSource_history_length Q hQ w b hb) tail accept]
  exact b1SourcesTwoAxes_basis_mass Q left right _

/-- The reset tail of B1's round keeps the Born mass (`resetRegister_mass`). -/
theorem b1_terminal_mass (ψ : State) :
    (AdaptiveCircuit.unitary [.X 836]
      (measureResetWithCorrection resetWires (fun _ => []))).run.bornMass ψ = normSq ψ := by
  have hu : (AdaptiveCircuit.unitary [.X 836]
      (measureResetWithCorrection resetWires (fun _ => []))).run.bornMass ψ =
      (measureResetWithCorrection resetWires (fun _ => [])).run.bornMass (Quantum.run [.X 836] ψ) := by
    simp only [AdaptiveCircuit.run, Instrument.bornMass, List.map_map, Function.comp_def]
    rfl
  rw [hu, resetRegister_mass]
  exact normSq_run _ (by simp [CircuitWellFormed, Gate.WellFormed]) ψ

/-- The fixed pair of evaluator words of B1's single round (trial 0 of `b1OuterPlan`). -/
def b1RoundFixedAccept (accept : Nat → Nat → Bool) (history : List Bool) : Bool :=
  fixedPairAccept (b1OuterPlan.positions ⟨0, by decide⟩).left.toList
    (b1OuterPlan.positions ⟨0, by decide⟩).right.toList accept history

private theorem b1_positions_zero {n : Nat} (p : OuterPlan n) :
    (p.positions ⟨0, by decide⟩).left.toList = axisPositions p.left.toList 0 ∧
    (p.positions ⟨0, by decide⟩).right.toList =
      axisPositions p.right.toList (axisCount p.left.toList) := by
  simp only [OuterPlan.positions, Vector.toList, List.toList_toArray, Nat.zero_mul, Nat.zero_add]
  trivial

theorem b1RoundFixedAccept_positions (accept : Nat → Nat → Bool) (history : List Bool) :
    b1RoundFixedAccept accept history =
      fixedPairAccept (axisPositions (actualFirstWindow :: leftOddIndices.map b1Window) 0)
        (axisPositions (rightOddIndices.map b1Window)
          (axisCount (actualFirstWindow :: leftOddIndices.map b1Window))) accept history := by
  have hl : b1OuterPlan.left.toList = actualFirstWindow :: leftOddIndices.map b1Window := by
    rw [← b1LeftWindows_indices]
    simp only [b1OuterPlan, standardOuterPlan, Vector.toList, List.toList_toArray]
  have hr : b1OuterPlan.right.toList = rightOddIndices.map b1Window := by
    rw [← b1RightWindows_indices]
    simp only [b1OuterPlan, standardOuterPlan, Vector.toList, List.toList_toArray]
  rw [b1RoundFixedAccept, (b1_positions_zero b1OuterPlan).1, (b1_positions_zero b1OuterPlan).2, hl, hr]

/-- **B1.5, the round.** The accepted mass of B1's round under its fixed positions is the sum, over
the output paths `o`, of `[accept o] · normSq B_o` with `B_o` B1's deferred round state. -/
theorem b1RoundSource_fixedPair_mass (Q : Point) (hQ : order • Q = 0) (accept : Nat → Nat → Bool) :
    Instrument.bornMass ((b1RoundSource Q).run.filter
      (fun b => b1RoundFixedAccept accept b.history)) (ket zeroBasisState) =
      ((fourierOutcomes 16).map (fun firstOut =>
        ((windowOutputPaths leftOddIndices).map (fun lp =>
          ((windowOutputPaths rightOddIndices).map (fun rp =>
            if accept (fourierWordLSB ((lp.map Prod.snd).flatten.reverse ++ firstOut.reverse).reverse)
                (fourierWordLSB ((rp.map Prod.snd).flatten.reverse).reverse) then
              normSq (twoAxesBasisState b1FirstWindowState (b1WindowState Q) firstOut lp rp
                (zeroBasisState[836 ↦ true]))
            else 0)).sum)).sum)).sum := by
  rw [b1RoundSource, sourceOuterRound_streamAxis, unitary_history_filter_mass]
  have hx : Quantum.run [.X 836] (ket zeroBasisState) = ket (zeroBasisState[836 ↦ true]) := by
    simp [Quantum.run, applyGate_ket, onKet, zeroBasisState]
  rw [hx, b1LeftSources_indices, b1RightSources_indices]
  simp only [b1RoundFixedAccept_positions]
  rw [b1Sources_fixedPair_mass Q hQ leftOddIndices rightOddIndices _ accept]
  apply congrArg List.sum
  apply List.map_congr_left
  intro firstOut _
  apply congrArg List.sum
  apply List.map_congr_left
  intro lp _
  apply congrArg List.sum
  apply List.map_congr_left
  intro rp _
  split_ifs
  · exact b1_terminal_mass _
  · simp [Instrument.bornMass]

/-- The same for the compiled round of `b1OuterPlan`, read from the B1 table. -/
theorem b1CompiledRound_fixedPair_mass (Q : Point) (hQ : order • Q = 0)
    (accept : Nat → Nat → Bool) (start : Nat) (history : Fin start → Bool) :
    Instrument.bornMass
      (((b1OuterPlan.round start).instantiate (readConstant b1CoefficientAt Q) history).run.filter
        (fun b => b1RoundFixedAccept accept b.history)) (ket zeroBasisState) =
      ((fourierOutcomes 16).map (fun firstOut =>
        ((windowOutputPaths leftOddIndices).map (fun lp =>
          ((windowOutputPaths rightOddIndices).map (fun rp =>
            if accept (fourierWordLSB ((lp.map Prod.snd).flatten.reverse ++ firstOut.reverse).reverse)
                (fourierWordLSB ((rp.map Prod.snd).flatten.reverse).reverse) then
              normSq (twoAxesBasisState b1FirstWindowState (b1WindowState Q) firstOut lp rp
                (zeroBasisState[836 ↦ true]))
            else 0)).sum)).sum)).sum := by
  rw [b1OuterPlan_round_run Q hQ start history]
  exact b1RoundSource_fixedPair_mass Q hQ accept

/-! ## Bad words along the exact walk -/

/-- Some window of the exact walk from `P` starts on an exceptional point of its addend
`windowDigitPoint Q w (boolWordToNat input)` (`fig14ExceptionalPoints`, B1-design §1.4). -/
def walkExceptional (Q : Point) : List (OddWindow × List Bool) → List (List Bool) → Point → Prop
  | (w, _) :: windows, input :: inputs, P =>
      P ∈ fig14ExceptionalPoints (windowDigitPoint Q w (boolWordToNat input)) ∨
        walkExceptional Q windows inputs (P + windowDigitPoint Q w (boolWordToNat input))
  | _, _, _ => False

/-- Off the exceptional event, every B1 window step agrees with R0's step along R0's walk. -/
theorem walkAgrees_b1_of_not_exceptional (Q : Point) (hQ : order • Q = 0) (hn : Q ≠ 0)
    (s : BasisState) (hs : FirstWindowInput s) (hz : Clean streamAddress s) :
    ∀ (windows : List (OddWindow × List Bool)) (inputs : List (List Bool)),
      (∀ input ∈ inputs, input.length = 16) → ∀ P : Point, ¬ walkExceptional Q windows inputs P →
        WalkAgrees (b1WindowState Q) (actualBatchedWindowState Q) windows inputs (pointWrite P s) := by
  intro windows
  induction windows with
  | nil => intro inputs _ P _; cases inputs <;> trivial
  | cons wo windows ih =>
    rcases wo with ⟨w, o⟩
    intro inputs hi P hP
    cases inputs with
    | nil => trivial
    | cons input inputs =>
      simp only [walkExceptional, not_or] at hP
      have hl : input.length = 16 := hi input List.mem_cons_self
      refine ⟨b1_windowStep_eq_actual Q hQ hn w P s hs hz input hl hP.1, ?_⟩
      rw [windowStep_actual Q hQ hn w P s hs hz input hl]
      exact ih inputs (fun x hx => hi x (List.mem_cons_of_mem _ hx)) _ hP.2

theorem b1_axisInputEndState_of_not_exceptional (Q : Point) (hQ : order • Q = 0) (hn : Q ≠ 0)
    (s : BasisState) (hs : FirstWindowInput s) (hz : Clean streamAddress s)
    (windows : List (OddWindow × List Bool)) (inputs : List (List Bool))
    (hi : ∀ input ∈ inputs, input.length = 16) (P : Point)
    (hP : ¬ walkExceptional Q windows inputs P) :
    axisInputEndState (b1WindowState Q) windows inputs (pointWrite P s) =
      pointWrite (axisInputEnd Q windows inputs P) s :=
  (axisInputEndState_agree _ _ windows inputs _
    (walkAgrees_b1_of_not_exceptional Q hQ hn s hs hz windows inputs hi P hP)).trans
    (axisInputEndState_actual Q hQ hn s hs hz windows inputs hi P)

/-- The first point of B1's exact walk: row `firstIn` of the Q-free first table. -/
def b1FirstPoint (firstIn : List Bool) : Point :=
  firstWindowTable 0 ((2^(16*15)) • G) (boolWordToNat firstIn)

theorem b1_first_assigned_point (s : BasisState) (hz : Clean streamAddress s)
    (input : List Bool) (hi : input.length = 16) :
    mapStep b1FirstWindowState input s = pointWrite (b1FirstPoint input) s :=
  b1_first_assigned_clear s hz input hi

/-- B1's bad input words: malformed words (review-R9 N3), and words whose exact walk (the Q-free
first row, then R0's exact additions on the left and then the right axis) starts some window on an
exceptional point of its addend. -/
def B1BadWord (Q : Point) (left right : List OddWindow) (firstIn : List Bool)
    (inputsL inputsR : List (List Bool)) : Prop :=
  ¬ (firstIn ∈ fourierOutcomes 16 ∧ inputsL ∈ axisInputWords left.length ∧
      inputsR ∈ axisInputWords right.length) ∨
    walkExceptional Q (left.map (fun w => (w, List.nil))) inputsL (b1FirstPoint firstIn) ∨
    walkExceptional Q (right.map (fun w => (w, List.nil))) inputsR
      (axisInputEnd Q (left.map (fun w => (w, List.nil))) inputsL (b1FirstPoint firstIn))

/-- `B1BadWord` as a Boolean, for `twoAxesBasisState_sub_parseval`. -/
def b1Bad (Q : Point) (left right : List OddWindow) (firstIn : List Bool)
    (inputsL inputsR : List (List Bool)) : Bool := by
  classical
  exact decide (B1BadWord Q left right firstIn inputsL inputsR)

theorem b1Bad_eq_false_iff (Q : Point) (left right : List OddWindow) (firstIn : List Bool)
    (inputsL inputsR : List (List Bool)) :
    b1Bad Q left right firstIn inputsL inputsR = false ↔ ¬ B1BadWord Q left right firstIn inputsL inputsR := by
  unfold b1Bad
  exact decide_eq_false_iff_not

/-- On a good word, B1's round walk ends where the exact walk ends. -/
theorem b1_good_endState (Q : Point) (hQ : order • Q = 0) (hn : Q ≠ 0) (left right : List OddWindow)
    (firstIn : List Bool) (inputsL inputsR : List (List Bool))
    (hb : b1Bad Q left right firstIn inputsL inputsR = false) :
    axisInputEndState (b1WindowState Q) (right.map (fun w => (w, List.nil))) inputsR
        (axisInputEndState (b1WindowState Q) (left.map (fun w => (w, List.nil))) inputsL
          (mapStep b1FirstWindowState firstIn (zeroBasisState[836 ↦ true]))) =
      axisInputEndState (actualBatchedWindowState Q) (right.map (fun w => (w, List.nil))) inputsR
        (axisInputEndState (actualBatchedWindowState Q) (left.map (fun w => (w, List.nil))) inputsL
          (mapStep b1FirstWindowState firstIn (zeroBasisState[836 ↦ true]))) := by
  have hw := (b1Bad_eq_false_iff Q left right firstIn inputsL inputsR).mp hb
  simp only [B1BadWord, not_or, not_not] at hw
  obtain ⟨⟨hfi, hiL, hiR⟩, hexL, hexR⟩ := hw
  have hfl : firstIn.length = 16 := (fourierOutcomes_mem _ _).mp hfi
  have hLi : ∀ input ∈ inputsL, input.length = 16 := ((axisInputWords_mem _ _).mp hiL).2
  have hRi : ∀ input ∈ inputsR, input.length = 16 := ((axisInputWords_mem _ _).mp hiR).2
  have hs := firstWindowInput_start
  have hz := b1_start_clean
  rw [b1_first_assigned_point _ hz firstIn hfl,
    b1_axisInputEndState_of_not_exceptional Q hQ hn _ hs hz _ inputsL hLi _ hexL,
    axisInputEndState_actual Q hQ hn _ hs hz _ inputsL hLi,
    b1_axisInputEndState_of_not_exceptional Q hQ hn _ hs hz _ inputsR hRi _ hexR,
    axisInputEndState_actual Q hQ hn _ hs hz _ inputsR hRi]

/-! ## The loss against the exact reference -/

/-- **B1.5, the loss as an identity.** Summed over every output path, the squared norm of
`B_o − E_o` (B1's round state minus the exact reference) is `2^-(16·(1 + |left| + |right|))` times
the squared norms of `ket F(x) − ket E(x)` over the bad words. -/
theorem b1Round_delta_parseval (Q : Point) (hQ : order • Q = 0) (hn : Q ≠ 0)
    (left right : List OddWindow) :
    ((fourierOutcomes 16).map (fun firstOut =>
      ((windowOutputPaths left).map (fun lp =>
        ((windowOutputPaths right).map (fun rp =>
          normSq (twoAxesBasisState b1FirstWindowState (b1WindowState Q) firstOut lp rp
              (zeroBasisState[836 ↦ true]) -
            twoAxesBasisState b1FirstWindowState (actualBatchedWindowState Q) firstOut lp rp
              (zeroBasisState[836 ↦ true])))).sum)).sum)).sum =
      ((1:ℝ)/2) ^ (16 * (1 + left.length + right.length)) *
        ((fourierOutcomes 16).map (fun firstIn =>
          ((axisInputWords left.length).map (fun inputsL =>
            ((axisInputWords right.length).map (fun inputsR =>
              if b1Bad Q left right firstIn inputsL inputsR then
                normSq (ket (axisInputEndState (b1WindowState Q) (right.map (fun w => (w, List.nil)))
                    inputsR (axisInputEndState (b1WindowState Q) (left.map (fun w => (w, List.nil)))
                      inputsL (mapStep b1FirstWindowState firstIn (zeroBasisState[836 ↦ true])))) -
                  ket (axisInputEndState (actualBatchedWindowState Q) (right.map (fun w => (w, List.nil)))
                    inputsR (axisInputEndState (actualBatchedWindowState Q)
                      (left.map (fun w => (w, List.nil))) inputsL
                      (mapStep b1FirstWindowState firstIn (zeroBasisState[836 ↦ true])))))
              else 0)).sum)).sum)).sum :=
  twoAxesBasisState_sub_parseval b1FirstWindowState (b1WindowState Q) (actualBatchedWindowState Q)
    left right (zeroBasisState[836 ↦ true]) (b1Bad Q left right)
    (fun firstIn inputsL inputsR hb => b1_good_endState Q hQ hn left right firstIn inputsL inputsR hb)

theorem normSq_ket_sub_ket_le (a b : BasisState) : normSq (ket a - ket b) ≤ 2 := by
  by_cases h : a = b
  · subst h
    simp
  · have he : ket a - ket b = ket a + (-1 : ℂ) • ket b := by
      rw [sub_eq_add_neg, neg_one_smul]
    rw [he, normSq, inner_add_add, inner_smul_right, inner_smul_left, inner_smul_smul,
      inner_ket_self, inner_ket_self, inner_ket_ne h, inner_ket_ne (Ne.symm h)]
    simp
    norm_num

/-- The number of bad well-formed input words (malformed words are not counted: the sums range
over well-formed words only). -/
def b1BadCount (Q : Point) (left right : List OddWindow) : Nat :=
  ((fourierOutcomes 16).map (fun firstIn =>
    ((axisInputWords left.length).map (fun inputsL =>
      ((axisInputWords right.length).map (fun inputsR =>
        if b1Bad Q left right firstIn inputsL inputsR then 1 else 0)).sum)).sum)).sum

private theorem b1r_sum_le {A : Type} (xs : List A) (f g : A → ℝ) (h : ∀ x ∈ xs, f x ≤ g x) :
    (xs.map f).sum ≤ (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add_le_add (h x List.mem_cons_self) (ih (fun y hy => h y (List.mem_cons_of_mem _ hy)))

private theorem b1r_cast_sum {A : Type} (xs : List A) (f : A → Nat) :
    (((xs.map f).sum : Nat) : ℝ) = (xs.map (fun x => (f x : ℝ))).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih]

/-- **B1.5, the loss bound.** `Σ_o normSq (B_o − E_o) ≤ 2 · 2^-(16·(1 + |left| + |right|)) · #bad`. -/
theorem b1Round_delta_le (Q : Point) (hQ : order • Q = 0) (hn : Q ≠ 0) (left right : List OddWindow) :
    ((fourierOutcomes 16).map (fun firstOut =>
      ((windowOutputPaths left).map (fun lp =>
        ((windowOutputPaths right).map (fun rp =>
          normSq (twoAxesBasisState b1FirstWindowState (b1WindowState Q) firstOut lp rp
              (zeroBasisState[836 ↦ true]) -
            twoAxesBasisState b1FirstWindowState (actualBatchedWindowState Q) firstOut lp rp
              (zeroBasisState[836 ↦ true])))).sum)).sum)).sum ≤
      2 * ((1:ℝ)/2) ^ (16 * (1 + left.length + right.length)) * (b1BadCount Q left right : ℝ) := by
  rw [b1Round_delta_parseval Q hQ hn left right, mul_comm 2, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [b1BadCount, b1r_cast_sum, ← List.sum_map_mul_left]
  apply b1r_sum_le
  intro firstIn _
  rw [b1r_cast_sum, ← List.sum_map_mul_left]
  apply b1r_sum_le
  intro inputsL _
  rw [b1r_cast_sum, ← List.sum_map_mul_left]
  apply b1r_sum_le
  intro inputsR _
  split_ifs
  · simpa using normSq_ket_sub_ket_le _ _
  · simp

/-- B1.1d's count, the named hypothesis of B1.5: at most `2^227` bad words on R0's layout
(B1-design §4.4; proved by B1.1, not here). -/
def B1BadCountBound (Q : Point) : Prop := b1BadCount Q leftOddIndices rightOddIndices ≤ 2 ^ 227

/-- **B1.5 on R0's layout**: under B1.1d's count, `Σ_o normSq (B_o − E_o) ≤ 2^-236`. -/
theorem b1Round_delta_le_of_count (Q : Point) (hQ : order • Q = 0) (hn : Q ≠ 0)
    (hcount : B1BadCountBound Q) :
    ((fourierOutcomes 16).map (fun firstOut =>
      ((windowOutputPaths leftOddIndices).map (fun lp =>
        ((windowOutputPaths rightOddIndices).map (fun rp =>
          normSq (twoAxesBasisState b1FirstWindowState (b1WindowState Q) firstOut lp rp
              (zeroBasisState[836 ↦ true]) -
            twoAxesBasisState b1FirstWindowState (actualBatchedWindowState Q) firstOut lp rp
              (zeroBasisState[836 ↦ true])))).sum)).sum)).sum ≤ ((1:ℝ)/2) ^ 236 := by
  have h := b1Round_delta_le Q hQ hn leftOddIndices rightOddIndices
  rw [leftOddIndices_length, rightOddIndices_length] at h
  have hc : (b1BadCount Q leftOddIndices rightOddIndices : ℝ) ≤ 2 ^ 227 := by
    exact_mod_cast hcount
  calc _ ≤ 2 * ((1:ℝ)/2) ^ (16 * (1 + 15 + 13)) * (b1BadCount Q leftOddIndices rightOddIndices : ℝ) := h
    _ ≤ 2 * ((1:ℝ)/2) ^ (16 * (1 + 15 + 13)) * 2 ^ 227 := by gcongr
    _ = ((1:ℝ)/2) ^ 236 := by
        rw [show 16 * (1 + 15 + 13) = 236 + 228 by norm_num, pow_add]
        have h2 : ((1:ℝ)/2) ^ 228 * 2 ^ 228 = 1 := by rw [← mul_pow]; norm_num
        calc 2 * (((1:ℝ)/2) ^ 236 * ((1:ℝ)/2) ^ 228) * 2 ^ 227
            = ((1:ℝ)/2) ^ 236 * (((1:ℝ)/2) ^ 228 * 2 ^ 228) := by ring
          _ = ((1:ℝ)/2) ^ 236 := by rw [h2, mul_one]

/-- **B1.5, summary.** B1's round has the accepted mass `Σ_o [accept o] · normSq B_o` for every
acceptance predicate, and under B1.1d's count its deferred states are within `2^-236` (summed squared
norm) of the exact reference `E_o`. -/
theorem b1Round_deferred (Q : Point) (hQ : order • Q = 0) (hn : Q ≠ 0)
    (hcount : B1BadCountBound Q) (accept : Nat → Nat → Bool) :
    Instrument.bornMass ((b1RoundSource Q).run.filter
      (fun b => b1RoundFixedAccept accept b.history)) (ket zeroBasisState) =
      ((fourierOutcomes 16).map (fun firstOut =>
        ((windowOutputPaths leftOddIndices).map (fun lp =>
          ((windowOutputPaths rightOddIndices).map (fun rp =>
            if accept (fourierWordLSB ((lp.map Prod.snd).flatten.reverse ++ firstOut.reverse).reverse)
                (fourierWordLSB ((rp.map Prod.snd).flatten.reverse).reverse) then
              normSq (twoAxesBasisState b1FirstWindowState (b1WindowState Q) firstOut lp rp
                (zeroBasisState[836 ↦ true]))
            else 0)).sum)).sum)).sum ∧
    ((fourierOutcomes 16).map (fun firstOut =>
      ((windowOutputPaths leftOddIndices).map (fun lp =>
        ((windowOutputPaths rightOddIndices).map (fun rp =>
          normSq (twoAxesBasisState b1FirstWindowState (b1WindowState Q) firstOut lp rp
              (zeroBasisState[836 ↦ true]) -
            twoAxesBasisState b1FirstWindowState (actualBatchedWindowState Q) firstOut lp rp
              (zeroBasisState[836 ↦ true])))).sum)).sum)).sum ≤ ((1:ℝ)/2) ^ 236 :=
  ⟨b1RoundSource_fixedPair_mass Q hQ accept, b1Round_delta_le_of_count Q hQ hn hcount⟩

end
end ShorECDLP.Paper2607_13816.ChallengeMigration
