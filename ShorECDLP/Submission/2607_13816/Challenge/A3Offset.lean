import ShorECDLP.Submission.«2607_13816».Challenge.A3Round

/-!
# A3.3d, part 1: the semantics of the right offset gates

The right axis of layout O3 carries literal phase gates (`offsetGates`, `offsetPhases` in
`Challenge/A3Round.lean`, A3-design §3.3). This file proves what they do:

- `offsetPhases_run`: a block of offset gates instantiates to one unitary, the circuit
  `offsetGateList t ws i`, in front of its continuation;
- `offsetGateList_run_ket`: on a basis state that circuit multiplies by the phase
  `offsetWordPhase t (ws.map s) i` of the wire values;
- `offsetWordPhase_eigenvalue`: that phase is `e^{2πi·φ·x}` with `x` the MSB-first value of the
  wire values and `φ = (2^t − 1)/2^(i+L+1)`, `L` the number of wires;
- `offsetWordPhase_append`: phases of consecutive wire blocks multiply, so the 14 banks of the right
  axis together give `e^{2πi·φ₂·b}` on the 215-bit register value `b`, with
  φ₂ = (2^12 − 1)/2^216 (`a3RightPhase_eigenvalue`).
-/

namespace ShorECDLP.Paper2607_13816.ChallengeMigration
open ShorECDLP Quantum ShorECDLP.Challenge ShorECDLP.Secp256k1
open Quantum.PhaseEstimation Quantum.OrderFinding

noncomputable section

/-! ## Unitary blocks -/

/- `unitary_nil_run` (`Challenge/GidneyCompare.lean`) drops an empty unitary block. -/

theorem unitary_run_congr (c : Circuit) {X Y : AdaptiveCircuit} (h : X.run = Y.run) :
    (AdaptiveCircuit.unitary c X).run = (AdaptiveCircuit.unitary c Y).run := by
  simp only [AdaptiveCircuit.run, h]

theorem unitary_unitary_run (c d : Circuit) (next : AdaptiveCircuit) :
    (AdaptiveCircuit.unitary c (.unitary d next)).run = (AdaptiveCircuit.unitary (c ++ d) next).run := by
  simp only [AdaptiveCircuit.run, List.map_map]
  apply List.map_congr_left
  intro b hb
  cases b
  simp only [Function.comp_apply, Quantum.run_append_map]
  rfl

theorem literalGates_run {n s e : Nat} (gs : List Gate) (next : Straight n s e)
    (read : ConstantBit n → Bool) (history : Fin s → Bool) :
    ((literalGates gs next).instantiate read history).run =
      (AdaptiveCircuit.unitary gs (next.instantiate read history)).run := by
  induction gs with
  | nil => exact (unitary_nil_run _).symm
  | cons g gs ih =>
    change (AdaptiveCircuit.unitary [g] ((literalGates gs next).instantiate read history)).run = _
    rw [unitary_run_congr _ ih, unitary_unitary_run]
    rfl

/-- The offset gates of consecutive wires `ws`, the first at axis index `i`, as one circuit. -/
def offsetGateList (t : Nat) : List Wire → Nat → List Gate
  | [], _ => []
  | w :: ws, i => offsetGates t i w ++ offsetGateList t ws (i+1)

/-- A block of offset gates instantiates to the one unitary `offsetGateList`. -/
theorem offsetPhases_run {n s e : Nat} (t : Nat) (ws : List Wire) (i : Nat) (next : Straight n s e)
    (read : ConstantBit n → Bool) (history : Fin s → Bool) :
    ((offsetPhases t ws i next).instantiate read history).run =
      (AdaptiveCircuit.unitary (offsetGateList t ws i) (next.instantiate read history)).run := by
  induction ws generalizing i with
  | nil => exact (unitary_nil_run _).symm
  | cons w ws ih =>
    simp only [offsetPhases, offsetGateList]
    rw [literalGates_run, unitary_run_congr _ (ih (i+1)), unitary_unitary_run]

/-! ## The phase on a basis state -/

/-- The phase that the offset gates of axis index `i` put on |1⟩. -/
def offsetBitPhase (t i : Nat) : ℂ :=
  phaseCoeff .inverse (i+2) * (if t ≤ i+1 then phaseCoeff .forward (i+2-t) else 1)

/-- The phase of the offset gates on consecutive wire values, the first at axis index `i`. -/
def offsetWordPhase (t : Nat) : List Bool → Nat → ℂ
  | [], _ => 1
  | b :: bs, i => (if b then offsetBitPhase t i else 1) * offsetWordPhase t bs (i+1)

theorem offsetGates_run_ket (t i : Nat) (w : Wire) (s : BasisState) :
    Quantum.run (offsetGates t i w) (ket s) = (if s w then offsetBitPhase t i else 1) • ket s := by
  unfold offsetGates offsetBitPhase
  by_cases ht : t ≤ i+1
  · simp only [if_pos ht, Quantum.run_cons, Quantum.run_nil, applyGate_P_ket, map_smul, smul_smul]
    cases s w <;> simp
  · simp only [if_neg ht, Quantum.run_cons, Quantum.run_nil, applyGate_P_ket]
    cases s w <;> simp

theorem offsetGateList_run_ket (t : Nat) (ws : List Wire) (i : Nat) (s : BasisState) :
    Quantum.run (offsetGateList t ws i) (ket s) = offsetWordPhase t (ws.map s) i • ket s := by
  induction ws generalizing i with
  | nil => simp [offsetGateList, offsetWordPhase]
  | cons w ws ih =>
    simp only [offsetGateList, Quantum.run_append, offsetGates_run_ket, map_smul, ih, smul_smul,
      List.map_cons, offsetWordPhase]

/-! ## The phase identity (A3-design §3.3) -/

theorem eigenvalue_natCast (k : Nat) : eigenvalue (k : ℝ) = 1 := by
  unfold eigenvalue
  have h : Complex.I * (((2 * Real.pi * (k : ℝ)) : ℝ) : ℂ) = (k : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast
    ring
  rw [h, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow]

theorem phaseCoeff_inverse_eigenvalue (k : Nat) : phaseCoeff .inverse k = eigenvalue (-(1 / 2^k)) := by
  unfold phaseCoeff phaseAngle eigenvalue
  congr 1
  push_cast
  ring

theorem phaseCoeff_forward_eigenvalue (k : Nat) : phaseCoeff .forward k = eigenvalue (1 / 2^k) := by
  unfold phaseCoeff phaseAngle eigenvalue
  congr 1
  push_cast
  ring

/-- The offset of one wire is `e^{2πi(2^t − 1)/2^(i+2)}`: the integer part of the coarse half-bin
drops out when `t ≥ i + 2`. -/
theorem offsetBitPhase_eigenvalue (t i : Nat) :
    offsetBitPhase t i = eigenvalue (((2:ℝ)^t - 1) / 2^(i+2)) := by
  unfold offsetBitPhase
  rw [phaseCoeff_inverse_eigenvalue]
  by_cases ht : t ≤ i+1
  · rw [if_pos ht, phaseCoeff_forward_eigenvalue, ← eigenvalue_add]
    congr 1
    obtain ⟨k, hk⟩ : ∃ k, i + 2 = k + t := ⟨i + 2 - t, by omega⟩
    rw [show i + 2 - t = k by omega, hk, pow_add]
    have hp : (0:ℝ) < 2^k := by positivity
    have hq : (0:ℝ) < 2^t := by positivity
    field_simp
    ring
  · rw [if_neg ht, mul_one]
    have hk : t = (t - (i+2)) + (i+2) := by omega
    have he : ((2:ℝ)^t - 1) / 2^(i+2) = (((2^(t-(i+2)) : Nat) : ℝ)) + (-(1 / 2^(i+2))) := by
      rw [hk, pow_add]
      push_cast
      rw [show t - (i+2) + (i+2) - (i+2) = t - (i+2) by omega]
      have hp : (0:ℝ) < 2^(i+2) := by positivity
      field_simp
      ring
    rw [he, eigenvalue_add, eigenvalue_natCast, one_mul]

theorem fourierWordMSB_cons (b : Bool) (bs : List Bool) :
    fourierWordMSB (b :: bs) = 2^bs.length * b.toNat + fourierWordMSB bs := rfl

/-- The offset phase of a wire block is `e^{2πi·φ·x}`, `x` its MSB-first value and
`φ = (2^t − 1)/2^(i+L+1)`. -/
theorem offsetWordPhase_eigenvalue (t : Nat) (bits : List Bool) (i : Nat) :
    offsetWordPhase t bits i =
      eigenvalue (((2:ℝ)^t - 1) / 2^(i + bits.length + 1) * (fourierWordMSB bits : ℝ)) := by
  induction bits generalizing i with
  | nil => simp [offsetWordPhase, fourierWordMSB, eigenvalue]
  | cons b bs ih =>
    rw [offsetWordPhase, ih (i+1), fourierWordMSB_cons]
    have hsplit : ((2:ℝ)^t - 1) / 2^(i + (b :: bs).length + 1) *
          (((2^bs.length * b.toNat + fourierWordMSB bs : Nat)) : ℝ) =
        ((2:ℝ)^t - 1) / 2^(i+2) * (b.toNat : ℝ) +
          ((2:ℝ)^t - 1) / 2^(i + 1 + bs.length + 1) * (fourierWordMSB bs : ℝ) := by
      simp only [List.length_cons]
      push_cast
      rw [show i + (bs.length + 1) + 1 = (i + 2) + bs.length by omega,
        show i + 1 + bs.length + 1 = (i + 2) + bs.length by omega, pow_add]
      have hp : (0:ℝ) < 2^(i+2) := by positivity
      have hq : (0:ℝ) < 2^bs.length := by positivity
      field_simp
    rw [hsplit, eigenvalue_add]
    congr 1
    cases b
    · simp [eigenvalue]
    · simp [offsetBitPhase_eigenvalue]

theorem offsetWordPhase_append (t : Nat) (xs ys : List Bool) (i : Nat) :
    offsetWordPhase t (xs ++ ys) i = offsetWordPhase t xs i * offsetWordPhase t ys (i + xs.length) := by
  induction xs generalizing i with
  | nil => simp [offsetWordPhase]
  | cons x xs ih =>
    simp only [List.cons_append, offsetWordPhase, ih (i+1), List.length_cons]
    rw [show i + 1 + xs.length = i + (xs.length + 1) by omega]
    ring

/-- The right offset of layout O3, φ₂ = (2^12 − 1)/2^216 (A3-design §3.3, t = 12, m = 215). -/
def a3RightPhase : ℝ := ((2:ℝ)^12 - 1) / 2^216

/-- On the 215 right-axis bits in measurement order, the offset gates multiply by `e^{2πi·φ₂·b}`,
`b` the register value. -/
theorem a3RightPhase_eigenvalue (bits : List Bool) (hlen : bits.length = 215) :
    offsetWordPhase 12 bits 0 = eigenvalue (a3RightPhase * (fourierWordMSB bits : ℝ)) := by
  rw [offsetWordPhase_eigenvalue, hlen]
  rfl

end
end ShorECDLP.Paper2607_13816.ChallengeMigration
