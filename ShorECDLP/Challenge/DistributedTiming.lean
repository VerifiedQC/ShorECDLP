import ShorECDLP.Challenge.Distributed

/-!
# Elapsed time with one serial gate engine per node

The evaluator fixes a common hardware profile. The clock starts with the
supplied Bell pairs ready. Gates on distinct nodes can overlap. The last
measurement record must reach every node before the execution is complete.
-/

namespace ShorECDLP.Distributed
open Quantum

/-- Durations are integer microseconds. A broadcast is one concurrent fanout.
The CCX duration is independent of the seven-T resource charge. -/
structure Timing where
  cliffordUs : Nat
  tUs : Nat
  ccxUs : Nat
  measureResetUs : Nat
  broadcastUs : Nat
  deriving Repr, DecidableEq

def Timing.gateUs (hw : Timing) : Gate → Nat
  | .CCX _ _ _ => hw.ccxUs
  | .P _ 3 _ => hw.tUs
  | _ => hw.cliffordUs

/-- The key is the node's fixed, disjoint allocation of wires. Empty nodes
have no local operations and receive the same classical broadcasts. -/
abbrev Clocks := List Wire → Nat

def finish (nodes : List (List Wire)) (s : Clocks) : Nat :=
  (nodes.map s).foldr max 0

/-- Only local gates advance this node. Adjacent blocks introduce no barrier. -/
def Timing.advance (hw : Timing) (s : Clocks) (gs : Circuit) : Clocks :=
  fun ws => s ws + (gs.map fun g =>
    if ∀ w ∈ gateWires g, w ∈ ws then hw.gateUs g else 0).sum

theorem Timing.advance_append (hw : Timing) (s : Clocks) (a b : Circuit) :
    hw.advance s (a ++ b) = hw.advance (hw.advance s a) b := by
  funext ws
  simp [Timing.advance, Nat.add_assoc]

/-- A measurement may overlap previously issued work at other nodes. Each
remote continuation waits for both local work and delivery of the new bit. -/
def Timing.measure (hw : Timing) (nodes : List (List Wire)) (s : Clocks) (w : Wire) :
    Clocks :=
  let ready := finish nodes fun ws => if w ∈ ws then s ws + hw.measureResetUs else 0
  fun ws => if w ∈ ws then s ws + hw.measureResetUs else max (s ws) (ready + hw.broadcastUs)

def elapsed (hw : Timing) (nodes : List (List Wire)) : AdaptiveCircuit → Clocks → Nat
  | .done, s => finish nodes s
  | .unitary gs next, s => elapsed hw nodes next (hw.advance s gs)
  | .xMeasureReset w a b, s =>
    let s' := hw.measure nodes s w
    max (elapsed hw nodes a s') (elapsed hw nodes b s')

theorem elapsed_append (hw : Timing) (nodes : List (List Wire)) (s : Clocks)
    (a b : Circuit) (next : AdaptiveCircuit) :
    elapsed hw nodes (.unitary (a ++ b) next) s =
      elapsed hw nodes (.unitary a (.unitary b next)) s := by
  simp only [elapsed, Timing.advance_append]

/-- Worst-case completion time from preshared inputs through final broadcast. -/
def Program.timeUs (p : Program) (hw : Timing) : Nat :=
  elapsed hw p.nodes p.body (fun _ => 0)

/-- Diagnostic for legal programs within budget. Ranking also requires a
certificate for the evaluator's output specification. -/
def Program.score? (p : Program) (hw : Timing) (cap : Budget) : Option Nat :=
  if p.Fits cap then some (p.timeUs hw) else none

/-- A checked score is computed from the very same certified program. -/
def Ranked (spec : List (List Bool × State) → Prop) (hw : Timing) (cap : Budget)
    (p : Program) (us : Nat) : Prop :=
  Certificate spec cap p ∧ p.timeUs hw = us

theorem ranked_iff (spec : List (List Bool × State) → Prop) (hw : Timing) (cap : Budget)
    (p : Program) (us : Nat) :
    Ranked spec hw cap p us ↔ p.score? hw cap = some us ∧ spec p.output := by
  constructor
  · rintro ⟨cert, rfl⟩
    exact ⟨by simp [Program.score?, cert.fits], cert.correct⟩
  · rintro ⟨hs, hc⟩
    by_cases h : p.Fits cap
    · exact ⟨⟨h, hc⟩, by simpa [Program.score?, h] using hs⟩
    · simp [Program.score?, h] at hs

/-- Replay a complete history. Reject both missing and extra outcomes. -/
def historyUs (hw : Timing) (nodes : List (List Wire)) :
    AdaptiveCircuit → Clocks → List Bool → Option Nat
  | .done, s, [] => some (finish nodes s)
  | .done, _, _ :: _ => none
  | .unitary gs next, s, h => historyUs hw nodes next (hw.advance s gs) h
  | .xMeasureReset _ _ _, _, [] => none
  | .xMeasureReset w a _, s, false :: h => historyUs hw nodes a (hw.measure nodes s w) h
  | .xMeasureReset w _ b, s, true :: h => historyUs hw nodes b (hw.measure nodes s w) h

theorem historyUs_le (hw : Timing) (nodes : List (List Wire))
    (a : AdaptiveCircuit) (s : Clocks) (r : InstrumentBranch) (hr : r ∈ a.run) :
    ∃ k, historyUs hw nodes a s r.history = some k ∧ k ≤ elapsed hw nodes a s := by
  induction a generalizing s r with
  | done =>
    obtain rfl := List.mem_singleton.mp hr
    exact ⟨finish nodes s, rfl, le_rfl⟩
  | unitary gs next ih =>
    rw [AdaptiveCircuit.run] at hr
    obtain ⟨child, hc, rfl⟩ := List.mem_map.mp hr
    exact ih (hw.advance s gs) child hc
  | xMeasureReset w a b ia ib =>
    rw [AdaptiveCircuit.run] at hr
    rcases List.mem_append.mp hr with ha | hb
    · obtain ⟨child, hc, rfl⟩ := List.mem_map.mp ha
      obtain ⟨k, hk, hle⟩ := ia (hw.measure nodes s w) child hc
      exact ⟨k, hk, hle.trans (Nat.le_max_left _ _)⟩
    · obtain ⟨child, hc, rfl⟩ := List.mem_map.mp hb
      obtain ⟨k, hk, hle⟩ := ib (hw.measure nodes s w) child hc
      exact ⟨k, hk, hle.trans (Nat.le_max_right _ _)⟩

/-- Preparation contributes no measurement outcomes. Start the clocks at body entry. -/
theorem Program.historyUs_le (p : Program) (hw : Timing)
    {record : List Bool × State} (hr : record ∈ p.output) :
    ∃ k, historyUs hw p.nodes p.body (fun _ => 0) record.1 = some k ∧
      k ≤ p.timeUs hw := by
  obtain ⟨r, hmem, rfl⟩ := List.mem_map.mp hr
  rw [Program.circuit, AdaptiveCircuit.run] at hmem
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hmem
  exact Distributed.historyUs_le hw p.nodes p.body (fun _ => 0) b hb

end ShorECDLP.Distributed
