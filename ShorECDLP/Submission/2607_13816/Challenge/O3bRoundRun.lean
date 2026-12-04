import ShorECDLP.Submission.«2607_13816».Challenge.O3bProgram
import ShorECDLP.Submission.«2607_13816».Challenge.A3RoundRun

/-!
# B1.10b, part 1: the run of the O3b round in source form

`o3bRound_run`: the instantiated round `o3bRound 0` under A3's table runs as

    X 836; a3FirstSel Q (fun hl hr => streamAxis left hl (streamAxis right hr tail))

This is `a3Round_run` (`Challenge/A3RoundRun.lean`) with B1's windows. The first block is A3's
(`a3FirstSel`, unchanged). The left additions are B1's sources under their keys (`o3bLeftCall`), and the
right additions are B1's sources followed by their offset gates (`o3bRightCall`). The tail is `X 836` and
B1's reset of `resetWires`.

The history of the straight-line program enters the two axes only through their priors, as in A3: the left
axis reads the first block's records 65,535..65,543 and the right axis its records 65,544..65,550.
-/

namespace ShorECDLP.Paper2607_13816.ChallengeMigration
open ShorECDLP Quantum ShorECDLP.Challenge ShorECDLP.Secp256k1

noncomputable section

attribute [local irreducible] a3FirstLookupProgram coordinateProgram yNegateProgram
  signedLookupCoordinateProgram batchedEndpointProgram measureResetWithCorrection

/-! ## Window calls -/

/-- Left addition `W` as a source: B1's source for its R0 template under the window's key. -/
noncomputable def o3bLeftCall (Q : Point) (W : A3AddWindow) : AdaptiveCircuit :=
  b1OddSource (W.key Q) W.template

/-- Right addition `k` (R0's right 12 − k): B1's source followed by the offset gates of its bank. -/
noncomputable def o3bRightCall (Q : Point) (k : Fin 13) : AdaptiveCircuit :=
  (b1OddSource Q (a3RightTemplate k)).seq
    (.unitary (offsetGateList 12 a3BankWires.toList (7 + 16 * k.val)) .done)

/-- Right addition `k` as an outer window. -/
def o3bRightWin (k : Fin 13) : OuterWindow 983040 :=
  offsetWindow 12 (7 + 16 * k.val) a3BankWires.toList (o3bAddWindow (.reused (a3RightTemplate k)))

theorem o3bRightAxisWindows_eq : o3bRightAxisWindows = (List.finRange 13).map o3bRightWin := by
  rw [o3bRightAxisWindows, List.ofFn_eq_map]
  rfl

theorem o3bLeftCall_run (Q : Point) (hQ : order • Q = 0) (W : A3AddWindow) (start : Nat)
    (history : Fin start → Bool) :
    (((o3bAddWindow W).program start).instantiate (readConstant a3CoefficientAt Q) history).run =
      (o3bLeftCall Q W).run :=
  o3bAddWindow_run W Q hQ start history

theorem o3bRightCall_run (Q : Point) (hQ : order • Q = 0) (k : Fin 13) (start : Nat)
    (history : Fin start → Bool) :
    (((o3bRightWin k).program start).instantiate (readConstant a3CoefficientAt Q) history).run =
      (o3bRightCall Q k).run := by
  change ((((o3bAddWindow (.reused (a3RightTemplate k))).program start).append
    (offsetPhases 12 a3BankWires.toList (7 + 16 * k.val) .done)).instantiate _ history).run = _
  rw [append_run_fixed _ _ _ _ (.unitary (offsetGateList 12 a3BankWires.toList (7 + 16 * k.val)) .done)
      (fun h => by rw [offsetPhases_run]; rfl),
    AdaptiveCircuit.run_seq, o3bRightCall, AdaptiveCircuit.run_seq, o3bAddWindow_run _ Q hQ]
  rfl

theorem o3bLeft_forall₂ (Q : Point) (hQ : order • Q = 0) :
    List.Forall₂ (fun w c => ∀ start history,
      ((w.program start).instantiate (readConstant a3CoefficientAt Q) history).run = c.run)
      o3bLeftAdditions (a3LeftAdditionOrder.map (o3bLeftCall Q)) := by
  unfold o3bLeftAdditions
  rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
  apply List.forall₂_same.mpr
  intro W _ start history
  exact o3bLeftCall_run Q hQ W start history

theorem o3bRight_forall₂ (Q : Point) (hQ : order • Q = 0) :
    List.Forall₂ (fun w c => ∀ start history,
      ((w.program start).instantiate (readConstant a3CoefficientAt Q) history).run = c.run)
      o3bRightAxisWindows ((List.finRange 13).map (o3bRightCall Q)) := by
  rw [o3bRightAxisWindows_eq, List.forall₂_map_left_iff, List.forall₂_map_right_iff]
  apply List.forall₂_same.mpr
  intro k _ start history
  exact o3bRightCall_run Q hQ k start history

/-! ## The part after the first block -/

/-- The round's tail: `X 836` and B1's reset of `resetWires`. -/
noncomputable def o3bTail : AdaptiveCircuit :=
  AdaptiveCircuit.unitary [.X 836] (measureResetWithCorrection resetWires (fun _ => []))

theorem o3bTail_run {n : Nat} (cursor : Nat) (read : ConstantBit n → Bool) (h : Fin cursor → Bool) :
    ((Straight.gate (.literal (.X 836)) (resetProgram n cursor resetWires)).instantiate read h).run =
      o3bTail.run :=
  xReset_run cursor resetWires read h

/-- After the first block, both axes and the tail run as stream axes; the history enters only through
the two priors. -/
theorem o3bRest_run (Q : Point) (hQ : order • Q = 0) (start : Nat) (h : Fin (start + 65551) → Bool) :
    (((outerAxis a3BankWires o3bLeftAdditions (start + 65551) (a3LeftPrior start)).append
      ((outerAxis a3BankWires o3bRightAxisWindows (start + 65551 + axisCount o3bLeftAdditions)
          (a3RightPrior start (axisCount o3bLeftAdditions))).append
        (.gate (.literal (.X 836)) (resetProgram 983040
          (start + 65551 + axisCount o3bLeftAdditions + axisCount o3bRightAxisWindows) resetWires)))).instantiate
        (readConstant a3CoefficientAt Q) h).run =
      (streamAxis (a3LeftAdditionOrder.map (o3bLeftCall Q)) ((a3LeftPrior start).map h)
        (streamAxis ((List.finRange 13).map (o3bRightCall Q)) (a3RightBits start h) o3bTail)).run := by
  have hRP (h' : Fin (start + 65551 + axisCount o3bLeftAdditions) → Bool) :
      (((outerAxis a3BankWires o3bRightAxisWindows (start + 65551 + axisCount o3bLeftAdditions)
          (a3RightPrior start (axisCount o3bLeftAdditions))).append
        (.gate (.literal (.X 836)) (resetProgram 983040
          (start + 65551 + axisCount o3bLeftAdditions + axisCount o3bRightAxisWindows) resetWires))).instantiate
        (readConstant a3CoefficientAt Q) h').run =
      (streamAxis ((List.finRange 13).map (o3bRightCall Q))
        ((a3RightPrior start (axisCount o3bLeftAdditions)).map h') o3bTail).run := by
    rw [append_run_fixed _ _ _ _ o3bTail (fun _ => o3bTail_run _ _ _), AdaptiveCircuit.run_seq,
      outerAxis_run _ _ _ _ (o3bRight_forall₂ Q hQ), ← AdaptiveCircuit.run_seq, a3BankWires_stream,
      sourceOuterAxis_seq_streamAxis]
  rw [straight_append_run_history, outerAxis_run _ _ _ _ (o3bLeft_forall₂ Q hQ)]
  simp only [hRP, a3RightPrior_map]
  rw [a3BankWires_stream, ← sourceOuterAxis_seq_streamAxis (a3LeftAdditionOrder.map (o3bLeftCall Q))
    ((a3LeftPrior start).map h), AdaptiveCircuit.run_seq]
  rfl

/-- The O3b round in source form: `X 836`, A3's first block with its Fourier-only continuation, the left and
right stream axes of B1's sources with the first block's bits as priors, and B1's tail. -/
theorem o3bRound_run (Q : Point) (hQ : order • Q = 0) :
    ((o3bRound 0).instantiate (readConstant a3CoefficientAt Q) Fin.elim0).run =
      (AdaptiveCircuit.unitary [.X 836] .done).run.seq
        (a3FirstSel Q (fun hl hr =>
          (streamAxis (a3LeftAdditionOrder.map (o3bLeftCall Q)) hl
            (streamAxis ((List.finRange 13).map (o3bRightCall Q)) hr o3bTail)).run)) := by
  rw [o3bRound, castFinish_instantiate]
  change (AdaptiveCircuit.unitary [.X 836] (Straight.instantiate (readConstant a3CoefficientAt Q) Fin.elim0
    ((a3FirstBlock 0).append _))).run = _
  rw [unitary_run_seq]
  refine congrArg (Instrument.seq (AdaptiveCircuit.unitary [.X 836] .done).run) ?_
  exact a3FirstBlock_append_run Q hQ 0 Fin.elim0 _ _ (fun h => o3bRest_run Q hQ 0 h)

end
end ShorECDLP.Paper2607_13816.ChallengeMigration
