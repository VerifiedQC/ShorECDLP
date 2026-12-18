import ShorECDLP.Challenge.Distributed

namespace ShorECDLP.Distributed.Smoke
open Quantum

/-- The two nodes apply opposite phases to their halves of Φ⁺. -/
def opposite : Program where
  nodes := [[0], [1]]
  pairs := [(0, 1)]
  body := .unitary [.P .forward 3 0, .P .inverse 3 1] .done

def bell (out : List (List Bool × State)) : Prop :=
  out = [([], (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) •
    (ket zeroBasisState + ket (zeroBasisState[0 ↦ true][1 ↦ true])))]

def limits : Budget := { qubitsPerNode := 1, nodeCount := 2, bellPairs := 1, tGates := 2 }

private theorem phases (s : BasisState) (h : s 0 = s 1) :
    Quantum.run [.P .forward 3 0, .P .inverse 3 1] (ket s) = ket s := by
  rw [run_cons, run_singleton, applyGate_P_ket, map_smul, applyGate_P_ket, h]
  have cancel : phaseCoeff .forward 3 * phaseCoeff .inverse 3 = 1 :=
    phaseCoeff_mul_adjoint .forward 3
  cases s 1 <;> simp [smul_smul, cancel]

private theorem unitaryOutput (nodes : List (List Wire)) (pairs : List (Wire × Wire))
    (gs : Circuit) :
    (Program.mk nodes pairs (.unitary gs .done)).output =
      [(([] : List Bool), Quantum.run gs (Quantum.run (prepare pairs) (ket zeroBasisState)))] := by
  unfold Program.output
  change ((AdaptiveCircuit.unitary (prepare pairs) .done).seq (.unitary gs .done)).run.map _ = _
  rw [AdaptiveCircuit.run_seq, AdaptiveCircuit.run_unitary_done, AdaptiveCircuit.run_unitary_done]
  simp only [Instrument.seq, InstrumentBranch.seq, List.flatMap_cons, List.map_cons, List.map_nil,
    List.flatMap_nil, List.append_nil, LinearMap.comp_apply]

theorem opposite_certificate : Certificate bell limits opposite := by
  refine ⟨by decide, ?_⟩
  unfold bell opposite
  rw [unitaryOutput, prepare_pair zeroBasisState 0 1 (by decide) rfl rfl, map_smul, map_add,
    phases zeroBasisState rfl, phases (zeroBasisState[0 ↦ true][1 ↦ true]) rfl]

example : opposite.report = some limits := by decide
example : ¬ opposite.Fits { limits with tGates := 1 } := by decide
example : ¬ opposite.Fits { limits with bellPairs := 0 } := by decide
example : ¬ opposite.Fits { limits with qubitsPerNode := 0 } := by decide
example : ¬ opposite.Fits { limits with nodeCount := 1 } := by decide

/-- The middle node needs two Bell halves and one additional slot.
An X measurement on node 0 controls operations on nodes 1 and 2. -/
def feedForward : Program where
  nodes := [[0], [1, 2, 3], [4]]
  pairs := [(0, 1), (2, 4)]
  body := .unitary [.P .forward 3 4] (.xMeasureReset 0
    (.unitary [.CCX 1 2 3] .done)
    (.unitary [.P .forward 1 1, .P .forward 2 2, .P .inverse 3 4] .done))

example : feedForward.report = some ⟨3, 3, 2, 8⟩ := by decide
example : historyT feedForward.circuit ([false]) = some 8 := by decide
example : historyT feedForward.circuit ([true]) = some 2 := by decide
example : historyT feedForward.circuit ([]) = none := by decide
example : historyT feedForward.circuit ([true, false]) = none := by decide
example : ¬ feedForward.Fits ⟨2, 3, 2, 8⟩ := by decide
example : ({ feedForward with body := .done } : Program).report =
    some ⟨3, 3, 2, 0⟩ := by decide
example : (Program.mk ([[7]]) ([]) (.xMeasureReset 7 .done .done)).report =
    some ⟨1, 1, 0, 0⟩ := by decide

-- Invalid allocations and Bell links.
example : ¬ (Program.mk ([]) ([]) .done).Legal := by decide
example : ¬ (Program.mk ([[0], [0]]) ([]) .done).Legal := by decide
example : ¬ (Program.mk ([[0, 1]]) ([(0, 1)]) .done).Legal := by decide
example : ¬ (Program.mk ([[0], [1]]) ([(0, 2)]) .done).Legal := by decide
example : ¬ (Program.mk ([[0], [1, 2]]) ([(0, 1), (2, 0)]) .done).Legal := by decide

-- No cross-node gates, undeclared wires, aliased controls or finer unsynthesized rotations.
example : ({ opposite with body := .unitary [.CX 0 1] .done } : Program).report = none := by decide
example : ¬ (Program.mk ([[0]]) ([]) (.unitary [.CX 0 0] .done)).Legal := by decide
example : ¬ (Program.mk ([[0]]) ([]) (.unitary [.P .forward 4 0] .done)).Legal := by decide
example : ¬ (Program.mk ([[0]]) ([]) (.xMeasureReset 1 .done .done)).Legal := by decide
example : ¬ (Program.mk ([[0]]) ([]) (.xMeasureReset 0 .done (.unitary [.H 1] .done))).Legal :=
  by decide

end ShorECDLP.Distributed.Smoke
