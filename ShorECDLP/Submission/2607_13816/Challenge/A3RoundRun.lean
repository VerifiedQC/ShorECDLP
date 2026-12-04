import ShorECDLP.Submission.«2607_13816».Challenge.A3FirstBlock

/-!
# A3.3d, part 5: the run of the A3 round in source form

`a3Round_run`: the instantiated round `a3Round 0` under the A3 table runs as

    X 836; a3FirstSel Q (fun hl hr => streamAxis left hl (streamAxis right hr tail))

where `a3FirstSel` is the first block with a Fourier-only continuation (`Challenge/A3FirstBlock.lean`), `hl` and
`hr` are the first block's 9 left and 7 right Fourier bits (newest first), `left` are the 16 left additions as
R0 sources under their keys (`a3LeftCall`), `right` the 13 right additions followed by their offset gates
(`a3RightCall`), and `tail` is `X 836` and R0's reset.

The history of the straight-line program enters the two axes only through their priors: the left axis reads the
first block's records 65,535..65,543 and the right axis its records 65,544..65,550 (`a3LeftPrior`,
`a3RightPrior`).
-/

namespace ShorECDLP.Paper2607_13816.ChallengeMigration
open ShorECDLP Quantum ShorECDLP.Challenge ShorECDLP.Secp256k1

noncomputable section

attribute [local irreducible] a3FirstLookupProgram coordinateProgram yNegateProgram
  signedLookupCoordinateProgram batchedEndpointProgram batchedResetWires measureResetWithCorrection

/-! ## Window calls -/

/-- Left addition `W` as a source: R0's template window under the window's key. -/
noncomputable def a3LeftCall (Q : Point) (W : A3AddWindow) : AdaptiveCircuit :=
  actualOddSource (W.key Q) W.template

/-- Right addition `k` (R0's right 12 − k) followed by the offset gates of its bank. -/
noncomputable def a3RightCall (Q : Point) (k : Fin 13) : AdaptiveCircuit :=
  (actualOddSource Q (a3RightTemplate k)).seq
    (.unitary (offsetGateList 12 a3BankWires.toList (7 + 16 * k.val)) .done)

/-- Right addition `k` as an outer window. -/
def a3RightWin (k : Fin 13) : OuterWindow 983040 :=
  offsetWindow 12 (7 + 16 * k.val) a3BankWires.toList (a3AdditionWindow (.reused (a3RightTemplate k)))

theorem a3RightAxisWindows_eq : a3RightAxisWindows = (List.finRange 13).map a3RightWin := by
  rw [a3RightAxisWindows, List.ofFn_eq_map]
  rfl

theorem a3LeftCall_run (Q : Point) (hQ : order • Q = 0) (W : A3AddWindow) (start : Nat)
    (history : Fin start → Bool) :
    (((a3AdditionWindow W).program start).instantiate (readConstant a3CoefficientAt Q) history).run =
      (a3LeftCall Q W).run :=
  a3AdditionWindow_run W Q hQ start history

theorem a3RightCall_run (Q : Point) (hQ : order • Q = 0) (k : Fin 13) (start : Nat)
    (history : Fin start → Bool) :
    (((a3RightWin k).program start).instantiate (readConstant a3CoefficientAt Q) history).run =
      (a3RightCall Q k).run := by
  change ((((a3AdditionWindow (.reused (a3RightTemplate k))).program start).append
    (offsetPhases 12 a3BankWires.toList (7 + 16 * k.val) .done)).instantiate _ history).run = _
  rw [append_run_fixed _ _ _ _ (.unitary (offsetGateList 12 a3BankWires.toList (7 + 16 * k.val)) .done)
      (fun h => by rw [offsetPhases_run]; rfl),
    AdaptiveCircuit.run_seq, a3RightCall, AdaptiveCircuit.run_seq, a3AdditionWindow_run _ Q hQ]
  rfl

theorem a3Left_forall₂ (Q : Point) (hQ : order • Q = 0) :
    List.Forall₂ (fun w c => ∀ start history,
      ((w.program start).instantiate (readConstant a3CoefficientAt Q) history).run = c.run)
      a3LeftAdditions (a3LeftAdditionOrder.map (a3LeftCall Q)) := by
  unfold a3LeftAdditions
  rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
  apply List.forall₂_same.mpr
  intro W _ start history
  exact a3LeftCall_run Q hQ W start history

theorem a3Right_forall₂ (Q : Point) (hQ : order • Q = 0) :
    List.Forall₂ (fun w c => ∀ start history,
      ((w.program start).instantiate (readConstant a3CoefficientAt Q) history).run = c.run)
      a3RightAxisWindows ((List.finRange 13).map (a3RightCall Q)) := by
  rw [a3RightAxisWindows_eq, List.forall₂_map_left_iff, List.forall₂_map_right_iff]
  apply List.forall₂_same.mpr
  intro k _ start history
  exact a3RightCall_run Q hQ k start history

/-! ## The part after the first block -/

/-- The round's tail: `X 836` and R0's reset. -/
noncomputable def a3Tail : AdaptiveCircuit :=
  AdaptiveCircuit.unitary [.X 836] (measureResetWithCorrection batchedResetWires (fun _ => []))

/-- The 7 right Fourier bits of the first block, newest first, read from a history. -/
def a3RightBits (start : Nat) (h : Fin (start + 65551) → Bool) : List Bool :=
  (List.ofFn (fun i : Fin 7 => h ⟨start + 65544 + i.val, by omega⟩)).reverse

theorem xReset_run {n : Nat} (cursor : Nat) (ws : List Wire) (read : ConstantBit n → Bool)
    (h : Fin cursor → Bool) :
    ((Straight.gate (.literal (.X 836)) (resetProgram n cursor ws)).instantiate read h).run =
      (AdaptiveCircuit.unitary [.X 836] (measureResetWithCorrection ws (fun _ => []))).run := by
  simp only [Straight.instantiate, TemplateGate.instantiate, AdaptiveCircuit.run, resetProgram_run]

theorem a3Tail_run {n : Nat} (cursor : Nat) (read : ConstantBit n → Bool) (h : Fin cursor → Bool) :
    ((Straight.gate (.literal (.X 836)) (resetProgram n cursor batchedResetWires)).instantiate read h).run =
      a3Tail.run :=
  xReset_run cursor batchedResetWires read h

theorem a3RightPrior_map (start shift : Nat) (h : Fin (start + 65551) → Bool) (bits : List Bool) :
    (a3RightPrior start shift).map (historyAfter (start + 65551 + shift) h bits) = a3RightBits start h := by
  simp only [a3RightPrior, a3RightBits, List.map_reverse, List.map_ofFn, Function.comp_def]
  apply congrArg List.reverse
  apply congrArg List.ofFn
  funext i
  exact historyAfter_old _ _ _ (by dsimp only; omega)

/-- After the first block, both axes and the tail run as stream axes; the history enters only through
the two priors. -/
theorem a3Rest_run (Q : Point) (hQ : order • Q = 0) (start : Nat) (h : Fin (start + 65551) → Bool) :
    (((outerAxis a3BankWires a3LeftAdditions (start + 65551) (a3LeftPrior start)).append
      ((outerAxis a3BankWires a3RightAxisWindows (start + 65551 + axisCount a3LeftAdditions)
          (a3RightPrior start (axisCount a3LeftAdditions))).append
        (.gate (.literal (.X 836)) (resetProgram 983040
          (start + 65551 + axisCount a3LeftAdditions + axisCount a3RightAxisWindows) batchedResetWires)))).instantiate
        (readConstant a3CoefficientAt Q) h).run =
      (streamAxis (a3LeftAdditionOrder.map (a3LeftCall Q)) ((a3LeftPrior start).map h)
        (streamAxis ((List.finRange 13).map (a3RightCall Q)) (a3RightBits start h) a3Tail)).run := by
  have hRP (h' : Fin (start + 65551 + axisCount a3LeftAdditions) → Bool) :
      (((outerAxis a3BankWires a3RightAxisWindows (start + 65551 + axisCount a3LeftAdditions)
          (a3RightPrior start (axisCount a3LeftAdditions))).append
        (.gate (.literal (.X 836)) (resetProgram 983040
          (start + 65551 + axisCount a3LeftAdditions + axisCount a3RightAxisWindows) batchedResetWires))).instantiate
        (readConstant a3CoefficientAt Q) h').run =
      (streamAxis ((List.finRange 13).map (a3RightCall Q))
        ((a3RightPrior start (axisCount a3LeftAdditions)).map h') a3Tail).run := by
    rw [append_run_fixed _ _ _ _ a3Tail (fun _ => a3Tail_run _ _ _), AdaptiveCircuit.run_seq,
      outerAxis_run _ _ _ _ (a3Right_forall₂ Q hQ), ← AdaptiveCircuit.run_seq, a3BankWires_stream,
      sourceOuterAxis_seq_streamAxis]
  rw [straight_append_run_history, outerAxis_run _ _ _ _ (a3Left_forall₂ Q hQ)]
  simp only [hRP, a3RightPrior_map]
  rw [a3BankWires_stream, ← sourceOuterAxis_seq_streamAxis (a3LeftAdditionOrder.map (a3LeftCall Q))
    ((a3LeftPrior start).map h), AdaptiveCircuit.run_seq]
  rfl

/-! ## The first block followed by a history-dependent suffix -/

theorem branch_seq_assoc (a b c : InstrumentBranch) : (a.seq b).seq c = a.seq (b.seq c) := by
  cases a; cases b; cases c
  simp only [InstrumentBranch.seq, List.append_assoc, LinearMap.comp_assoc]

theorem a3_getD_block (a bl br : List Bool) (ha : a.length = 65535) (hl : bl.length = 9) (i : Nat) (hi : i < 9) :
    (a ++ (bl ++ br)).getD (65535 + i) false = bl[i]'(by omega) := by
  rw [List.getD_append_right _ _ _ _ (by omega), show 65535 + i - a.length = i by omega,
    List.getD_append _ _ _ _ (by omega), List.getD_eq_getElem]

theorem a3_getD_block_right (a bl br : List Bool) (ha : a.length = 65535) (hl : bl.length = 9)
    (hr : br.length = 7) (i : Nat) (hi : i < 7) :
    (a ++ (bl ++ br)).getD (65544 + i) false = br[i]'(by omega) := by
  rw [List.getD_append_right _ _ _ _ (by omega), show 65544 + i - a.length = 9 + i by omega,
    List.getD_append_right _ _ _ _ (by omega), show 9 + i - bl.length = i by omega, List.getD_eq_getElem]

/-- The left prior reads the first block's 9 left bits. -/
theorem a3LeftPrior_after (start : Nat) (history : Fin start → Bool) (a bl br : List Bool)
    (ha : a.length = 65535) (hl : bl.length = 9) :
    (a3LeftPrior start).map (historyAfter (start + 65551) history (a ++ (bl ++ br))) = bl.reverse := by
  simp only [a3LeftPrior, List.map_reverse, List.map_ofFn, Function.comp_def]
  apply congrArg List.reverse
  apply List.ext_getElem
  · simp [hl]
  · intro i h1 h2
    simp only [List.getElem_ofFn]
    rw [historyAfter_new _ _ _ (by dsimp only; omega)]
    dsimp only
    rw [show start + 65535 + i - start = 65535 + i by omega]
    exact a3_getD_block a bl br ha hl i (by simpa using h1)

/-- The right prior reads the first block's 7 right bits. -/
theorem a3RightBits_after (start : Nat) (history : Fin start → Bool) (a bl br : List Bool)
    (ha : a.length = 65535) (hl : bl.length = 9) (hr : br.length = 7) :
    a3RightBits start (historyAfter (start + 65551) history (a ++ (bl ++ br))) = br.reverse := by
  simp only [a3RightBits]
  apply congrArg List.reverse
  apply List.ext_getElem
  · simp [hr]
  · intro i h1 h2
    simp only [List.getElem_ofFn]
    rw [historyAfter_new _ _ _ (by dsimp only; omega)]
    dsimp only
    rw [show start + 65544 + i - start = 65544 + i by omega]
    exact a3_getD_block_right a bl br ha hl hr i (by simpa using h1)

theorem a3FirstLookup_records (Q : Point) (hQ : order • Q = 0) (a : InstrumentBranch)
    (ha : a ∈ (physicalPointLookup (a3FirstTable Q)).run) : a.history.length = 65535 := by
  rw [← a3FirstWindow_run 0 Q hQ Fin.elim0] at ha
  exact a3FirstWindow_records 0 _ Fin.elim0 a ha

theorem unitary_run_seq (c : Circuit) (X : AdaptiveCircuit) :
    (AdaptiveCircuit.unitary c X).run = (AdaptiveCircuit.unitary c .done).run.seq X.run := by
  rw [← AdaptiveCircuit.run_seq]
  rfl

/-- Two Fourier halves with prior [] and offset gates in between, for any wires. -/
theorem fourierPair_run {n : Nat} (L R : List Wire) (t i s k l : Nat)
    (hk : s + L.length = s + k) (hl : s + k + R.length = s + k + l)
    (read : ConstantBit n → Bool) (h : Fin s → Bool) :
    (((castFinish hk (fourierProgram n .inverse L s List.nil) : Straight n s (s + k)).append
      (castFinish hl (offsetPhases t R i (fourierProgram n .inverse R (s + k) List.nil)) :
        Straight n (s + k) (s + k + l))).instantiate read h).run =
      (fourierOutcomes L.length).flatMap (fun bl => (fourierOutcomes R.length).map (fun br =>
        (⟨bl ++ br, (fourierBranch .inverse R List.nil br).comp
          ((Quantum.run (offsetGateList t R i)).comp (fourierBranch .inverse L List.nil bl))⟩ :
          InstrumentBranch))) := by
  rw [straight_append_run_history, castFinish_instantiate, fourierProgram_run, semiclassicalFourier_run,
    List.flatMap_map]
  apply List.flatMap_congr
  intro bl _
  rw [castFinish_instantiate, offsetPhases_run]
  simp only [AdaptiveCircuit.run, fourierProgram_run, semiclassicalFourier_run, List.map_map, List.map_nil]
  apply List.map_congr_left
  intro br _
  rfl

/-- The first block's run: H on the bank, the lookup, the two Fourier halves. -/
theorem a3FirstBlock_run (Q : Point) (hQ : order • Q = 0) (start : Nat) (history : Fin start → Bool) :
    ((a3FirstBlock start).instantiate (readConstant a3CoefficientAt Q) history).run =
      (AdaptiveCircuit.unitary (streamAddress.map Gate.H) .done).run.seq
        ((physicalPointLookup (a3FirstTable Q)).run.seq
          ((fourierOutcomes 9).flatMap (fun bl => (fourierOutcomes 7).map (fun br =>
            (⟨bl ++ br, a3FirstFourierBranch bl br⟩ : InstrumentBranch))))) := by
  rw [a3FirstBlock, castFinish_instantiate, prepareOuterBank_append_run, a3BankWires_stream,
    List.reverse_reverse, unitary_run_seq, straight_append_run_history, a3FirstWindow_run start Q hQ history]
  refine congrArg (Instrument.seq (AdaptiveCircuit.unitary (streamAddress.map Gate.H) .done).run) ?_
  unfold Instrument.seq
  apply List.flatMap_congr
  intro a _
  rw [fourierPair_run a3FirstLeftWires a3FirstRightWires 12 0 _ 9 7 _ _ _ _, a3FirstLeftWires_length,
    a3FirstRightWires_length, List.map_flatMap, List.map_flatMap]
  apply List.flatMap_congr
  intro bl _
  rw [List.map_map, List.map_map]
  rfl

/-- The first block followed by a suffix whose run depends on the history only through the two priors. -/
theorem a3FirstBlock_append_run (Q : Point) (hQ : order • Q = 0) (start : Nat) (history : Fin start → Bool)
    {e : Nat} (q : Straight 983040 (start + 65551) e) (next : List Bool → List Bool → AdaptiveCircuit)
    (hq : ∀ h : Fin (start + 65551) → Bool,
      (q.instantiate (readConstant a3CoefficientAt Q) h).run =
        (next ((a3LeftPrior start).map h) (a3RightBits start h)).run) :
    (((a3FirstBlock start).append q).instantiate (readConstant a3CoefficientAt Q) history).run =
      a3FirstSel Q (fun hl hr => (next hl hr).run) := by
  rw [straight_append_run_history, a3FirstBlock_run Q hQ start history]
  simp only [hq]
  unfold a3FirstSel a3FirstFourierInst Instrument.seq
  rw [AdaptiveCircuit.run_unitary_done]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.flatMap_assoc, List.flatMap_map,
    List.map_flatMap, List.map_map, Function.comp_def]
  apply List.flatMap_congr
  intro a ha
  apply List.flatMap_congr
  intro bl hbl
  apply List.flatMap_congr
  intro br hbr
  have hla := a3FirstLookup_records Q hQ a ha
  have hl : bl.length = 9 := (fourierOutcomes_mem 9 bl).mp hbl
  have hr : br.length = 7 := (fourierOutcomes_mem 7 br).mp hbr
  have hh : ((⟨[], Quantum.run (streamAddress.map Gate.H)⟩ : InstrumentBranch).seq
      (a.seq ⟨bl ++ br, a3FirstFourierBranch bl br⟩)).history = a.history ++ (bl ++ br) := rfl
  rw [hh, a3LeftPrior_after start history a.history bl br hla hl,
    a3RightBits_after start history a.history bl br hla hl hr]
  apply List.map_congr_left
  intro c _
  rw [branch_seq_assoc, branch_seq_assoc]

/-- The A3 round in source form: `X 836`, the first block with its Fourier-only continuation, the left and
right stream axes with the first block's bits as priors, and the tail. -/
theorem a3Round_run (Q : Point) (hQ : order • Q = 0) :
    ((a3Round 0).instantiate (readConstant a3CoefficientAt Q) Fin.elim0).run =
      (AdaptiveCircuit.unitary [.X 836] .done).run.seq
        (a3FirstSel Q (fun hl hr =>
          (streamAxis (a3LeftAdditionOrder.map (a3LeftCall Q)) hl
            (streamAxis ((List.finRange 13).map (a3RightCall Q)) hr a3Tail)).run)) := by
  rw [a3Round, castFinish_instantiate]
  change (AdaptiveCircuit.unitary [.X 836] (Straight.instantiate (readConstant a3CoefficientAt Q) Fin.elim0
    ((a3FirstBlock 0).append _))).run = _
  rw [unitary_run_seq]
  refine congrArg (Instrument.seq (AdaptiveCircuit.unitary [.X 836] .done).run) ?_
  exact a3FirstBlock_append_run Q hQ 0 Fin.elim0 _ _ (fun h => a3Rest_run Q hQ 0 h)

end
end ShorECDLP.Paper2607_13816.ChallengeMigration
