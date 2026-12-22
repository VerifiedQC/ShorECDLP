import ShorECDLP.Framework.InstructionSet
import Mathlib.Data.List.Defs

/-
# Resource model — framework layer (curve- and construction-agnostic)

A circuit's static qubit count is the number of distinct wire labels touched by
its gates.  The time metric is a **naive, simple T-count**: Cliffords `{X, H, CX}`
are free, a Toffoli `CCX` costs 7
(the standard unitary Toffoli), and either direction of a phase rotation `P` costs 1.
`tCount` sums this over a circuit.

This is deliberately the *simple baseline*. A submission that wants a different or tighter
count (a 4-T Toffoli under measurement, an exact rotation-synthesis cost, a separate Toffoli
tally, …) proves that as its own theorem submission-side; the framework does not bake it in.

The measures are **construction-agnostic**: they make no claim about which curve, reduction,
inversion, or QFT a submission used. Those are submission choices, and the note explaining
how to read a particular number lives **submission-side** beside the constants it describes
(see `ShorECDLP/Submission/`). Keeping `framework/` disclosure-free keeps this a small audited
base that can judge any submission.
-/

namespace ShorECDLP

/-- All wires read or written by a primitive gate. -/
def gateWires : Gate → List Wire
  | .X t       => [t]
  | .H t       => [t]
  | .CX c t    => [c, t]
  | .CCX a b t => [a, b, t]
  | .P _ _ t   => [t]

/-- The (not necessarily duplicate-free) support of a circuit. -/
def circuitWires (c : Circuit) : List Wire := c.flatMap gateWires

/-- Number of distinct qubit wires touched by a static circuit. -/
def qubitCount (c : Circuit) : Nat := (circuitWires c).dedup.length

/-- Naive T-count of a single primitive gate: Cliffords free, Toffoli 7,
either direction of a phase rotation 1. -/
def tCost : Gate → Nat
  | .X _       => 0
  | .H _       => 0
  | .CX _ _    => 0
  | .CCX _ _ _ => 7
  | .P _ _ _   => 1

@[simp]
theorem tCost_adjoint (g : Gate) :
    tCost g.adjoint = tCost g := by
  cases g <;> rfl

/-- Naive T-count of a circuit. This is the quantity every `tCount ≤ bound` theorem in
M1–M5 is stated about — always about the *same* constructed circuit that the correctness
proof is about (the same-`program`-term discipline). -/
def tCount (c : Circuit) : Nat := (c.map tCost).sum

@[simp] theorem tCount_nil : tCount [] = 0 := rfl

@[simp] theorem tCount_cons (g : Gate) (c : Circuit) :
    tCount (g :: c) = tCost g + tCount c := rfl

theorem tCount_append (c₁ c₂ : Circuit) :
    tCount (c₁ ++ c₂) = tCount c₁ + tCount c₂ := by
  induction c₁ with
  | nil => simp
  | cons g c ih => simp [ih, Nat.add_assoc]

@[simp]
theorem tCount_adjoint (c : Circuit) :
    tCount (Circuit.adjoint c) = tCount c := by
  induction c with
  | nil => rfl
  | cons g c ih =>
      rw [circuit_adjoint_cons, tCount_append, ih]
      change tCount c + tCost g.adjoint = tCost g + tCount c
      rw [tCost_adjoint]
      exact Nat.add_comm _ _

/-- Realistic fault-tolerant T-cost of a single primitive gate:
- Clifford gates (`X`, `H`, `CX`) and Clifford phase rotations `P _ k _` with `k ≤ 2`
  (`I`, `Z`, `S`, `S†`) cost `0`.
- `T` / `T†` (`P _ 3 _`) costs `1`.
- Small-angle non-Clifford dyadic phase rotations `P _ k _` with `k ≥ 4` (`±2π / 2^k`) are
  charged a Ross–Selinger-style synthesis cost of `3 * k` T-gates so unbounded-precision
  rotations cannot be priced as a single T-gate.
- Unitary Toffoli `CCX` costs `7`. -/
def realisticTCost : Gate → Nat
  | .X _       => 0
  | .H _       => 0
  | .CX _ _    => 0
  | .CCX _ _ _ => 7
  | .P _ k _   => if k ≤ 2 then 0 else if k = 3 then 1 else 3 * k

@[simp]
theorem realisticTCost_adjoint (g : Gate) :
    realisticTCost g.adjoint = realisticTCost g := by
  cases g <;> rfl

/-- Realistic Clifford-free, rotation-synthesis-aware T-count of a static circuit. -/
def realisticTCount (c : Circuit) : Nat := (c.map realisticTCost).sum

@[simp] theorem realisticTCount_nil : realisticTCount [] = 0 := rfl

@[simp] theorem realisticTCount_cons (g : Gate) (c : Circuit) :
    realisticTCount (g :: c) = realisticTCost g + realisticTCount c := rfl

theorem realisticTCount_append (c₁ c₂ : Circuit) :
    realisticTCount (c₁ ++ c₂) = realisticTCount c₁ + realisticTCount c₂ := by
  induction c₁ with
  | nil => simp
  | cons g c ih => simp [ih, Nat.add_assoc]

@[simp]
theorem realisticTCount_adjoint (c : Circuit) :
    realisticTCount (Circuit.adjoint c) = realisticTCount c := by
  induction c with
  | nil => rfl
  | cons g c ih =>
      rw [circuit_adjoint_cons, realisticTCount_append, ih]
      change realisticTCount c + realisticTCost g.adjoint = realisticTCost g + realisticTCount c
      rw [realisticTCost_adjoint]
      exact Nat.add_comm _ _

/-- On gates whose phase rotations satisfy `k ≤ 3` (Clifford + `T`), `realisticTCost ≤ tCost`. -/
theorem realisticTCost_le_tCost_of_le_three (g : Gate)
    (h : ∀ dir k t, g = .P dir k t → k ≤ 3) :
    realisticTCost g ≤ tCost g := by
  cases g with
  | P dir k t =>
      have hk := h dir k t rfl
      simp only [realisticTCost, tCost]
      split
      · omega
      · split <;> omega
  | X _ => simp [realisticTCost, tCost]
  | H _ => simp [realisticTCost, tCost]
  | CX _ _ => simp [realisticTCost, tCost]
  | CCX _ _ _ => simp [realisticTCost, tCost]

/-- On gates whose phase rotations satisfy `k ≤ K`, the synthesis penalty over `tCost` is at
most `3 * K` per non-Clifford rotation (`k ≥ 4`). -/
theorem realisticTCost_le_tCost_add_phase (g : Gate) (K : Nat)
    (h : ∀ dir k t, g = .P dir k t → k ≤ K) :
    realisticTCost g ≤ tCost g +
      (match g with | .P _ k _ => if 4 ≤ k then 3 * K else 0 | _ => 0) := by
  cases g with
  | P dir k t =>
      have hk := h dir k t rfl
      simp only [realisticTCost, tCost]
      split
      · omega
      · split
        · omega
        · split <;> omega
  | X _ => simp [realisticTCost, tCost]
  | H _ => simp [realisticTCost, tCost]
  | CX _ _ => simp [realisticTCost, tCost]
  | CCX _ _ _ => simp [realisticTCost, tCost]

end ShorECDLP
