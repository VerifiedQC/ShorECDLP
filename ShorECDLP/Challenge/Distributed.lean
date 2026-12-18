import ShorECDLP.Framework.Distributed

/-! # Four independent resource bounds for distributed circuits -/

namespace ShorECDLP.Distributed
open Quantum

/-- Logical T or T† gates. Use the repository's seven-T CCX convention.
Only exponents up to 3 are legal. The lower exponents are Clifford gates. -/
def blockT (gs : Circuit) : Nat :=
  (gs.map fun g => match g with
    | .P _ k _ => if k = 3 then 1 else 0
    | _ => tCost g).sum

/-- Sum over nodes on a given path, then maximize over measurement outcomes. -/
def worstT : AdaptiveCircuit → Nat
  | .done => 0
  | .unitary gs next => blockT gs + worstT next
  | .xMeasureReset _ a b => max (worstT a) (worstT b)

/-- Replay the T cost of a complete measurement record in execution order. -/
def historyT : AdaptiveCircuit → List Bool → Option Nat
  | .done, [] => some 0
  | .done, _ :: _ => none
  | .unitary gs next, h => (historyT next h).map (blockT gs + ·)
  | .xMeasureReset _ _ _, [] => none
  | .xMeasureReset _ a _, false :: h => historyT a h
  | .xMeasureReset _ _ b, true :: h => historyT b h

theorem historyT_le (a : AdaptiveCircuit) (r : InstrumentBranch) (hr : r ∈ a.run) :
    ∃ k, historyT a r.history = some k ∧ k ≤ worstT a := by
  induction a generalizing r with
  | done =>
    obtain rfl := List.mem_singleton.mp hr
    exact ⟨0, rfl, le_rfl⟩
  | unitary gs next ih =>
    rw [AdaptiveCircuit.run] at hr
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hr
    obtain ⟨k, hk, hle⟩ := ih s hs
    refine ⟨blockT gs + k, ?_, Nat.add_le_add_left hle _⟩
    change (historyT next s.history).map (blockT gs + ·) = _
    rw [hk]; rfl
  | xMeasureReset w a b ia ib =>
    rw [AdaptiveCircuit.run] at hr
    rcases List.mem_append.mp hr with ha | hb
    · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ha
      obtain ⟨k, hk, hle⟩ := ia s hs
      exact ⟨k, hk, hle.trans (Nat.le_max_left _ _)⟩
    · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hb
      obtain ⟨k, hk, hle⟩ := ib s hs
      exact ⟨k, hk, hle.trans (Nat.le_max_right _ _)⟩

def peak : List (List Wire) → Nat
  | [] => 0
  | ws :: rest => max ws.length (peak rest)

theorem peak_le_iff (nodes : List (List Wire)) (q : Nat) :
    peak nodes ≤ q ↔ ∀ ws ∈ nodes, ws.length ≤ q := by
  induction nodes with
  | nil => simp [peak]
  | cons ws rest ih => simp [peak, ih]

structure Budget where
  qubitsPerNode : Nat
  nodeCount : Nat
  bellPairs : Nat
  tGates : Nat
  deriving DecidableEq, Repr

/-- Static provisioning includes idle slots and unused Bell states. -/
def Program.resources (p : Program) : Budget where
  qubitsPerNode := peak p.nodes
  nodeCount := p.nodes.length
  bellPairs := p.pairs.length
  tGates := worstT p.circuit

/-- Raw counts have meaning only on legal circuits. -/
def Program.report (p : Program) : Option Budget :=
  if p.Legal then some p.resources else none

def Program.Fits (p : Program) (cap : Budget) : Prop :=
  p.Legal ∧ p.resources.tGates ≤ cap.tGates ∧
  p.resources.bellPairs ≤ cap.bellPairs ∧
  p.resources.qubitsPerNode ≤ cap.qubitsPerNode ∧
  p.resources.nodeCount ≤ cap.nodeCount

instance (p : Program) (cap : Budget) : Decidable (p.Fits cap) := by
  unfold Program.Fits
  infer_instance

theorem Program.Fits.history {p : Program} {cap : Budget} (h : p.Fits cap)
    {record : List Bool × State} (hr : record ∈ p.output) :
    ∃ k, historyT p.circuit record.1 = some k ∧ k ≤ cap.tGates := by
  obtain ⟨r, hmem, rfl⟩ := List.mem_map.mp hr
  obtain ⟨k, hk, hle⟩ := historyT_le p.circuit r hmem
  exact ⟨k, hk, hle.trans h.2.1⟩

theorem Program.Fits.slots {p : Program} {cap : Budget} (h : p.Fits cap) :
    p.nodes.flatten.length ≤ cap.nodeCount * cap.qubitsPerNode := by
  have bound (nodes : List (List Wire)) (hq : peak nodes ≤ cap.qubitsPerNode) :
      nodes.flatten.length ≤ nodes.length * cap.qubitsPerNode := by
    induction nodes with
    | nil => simp
    | cons ws rest ih =>
      rw [peak, max_le_iff] at hq
      rw [List.flatten_cons, List.length_append, List.length_cons, Nat.succ_mul, Nat.add_comm]
      exact Nat.add_le_add (ih hq.2) hq.1
  exact (bound _ h.2.2.2.1).trans (Nat.mul_le_mul_right _ h.2.2.2.2)

/-- The caller fixes the output specification and the four caps. Both proofs
refer to the same execution, including the same shared pairs. -/
structure Certificate (spec : List (List Bool × State) → Prop)
    (cap : Budget) (p : Program) : Prop where
  fits : p.Fits cap
  correct : spec p.output

end ShorECDLP.Distributed
