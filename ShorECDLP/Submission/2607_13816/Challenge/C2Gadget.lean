import ShorECDLP.Submission.«2607_13816».Challenge.A3Offset
import ShorECDLP.Submission.«2607_13816».Challenge.DecoderSlots
import ShorECDLP.Submission.«2607_13816».Challenge.EEACoreSupport
import ShorECDLP.Submission.«2607_13816».Challenge.LookupPhysical

/-!
# C2b: the AND gadget and Jones's Toffoli

Design: `research/notes/C2-design.md` §2 (reviewed in `research/notes/review-C2.md`; domain fixed by D-025).

* `c2AndGadget a b s` computes `a ∧ b` into a clean wire `s` with four `k = 3` phases and one `k = 2` phase and
  no `CCX`: its protected T-model price is 5 (`c2AndGadget_tCount`), against 7 for one `CCX`.
* `c2Jones a b t s` is Jones's Toffoli: the AND into the clean scratch `s`, a `CX s t`, and upstream's measured
  erase `measuredAndErase a b s`. On every input whose scratch is clean it coherently implements `CCX a b t`
  (`c2Jones_coherent`).
* `c2JonesStraight` is its straight-line form: `literalGates` followed by upstream's `andEraseProgram`, with one
  record, 15 gate slots and T-model 5 under every read and history.

The `H`-free lemma `c2_run_ket_noH` keeps kernel terms small: a gate-by-gate `simp` through the eight diagonal
gates timed out in the kernel (research/BRIEF.md §10).
-/

namespace ShorECDLP.Paper2607_13816.ChallengeMigration

open ShorECDLP Quantum ShorECDLP.Challenge

/-! ## Basis-state updates -/

theorem c2_upd_upd (σ : BasisState) (i : Wire) (b c : Bool) : σ[i ↦ b][i ↦ c] = σ[i ↦ c] := by
  funext j
  by_cases h : j = i <;> simp [upd, h]

theorem c2_upd_eq_self (τ : BasisState) (i : Wire) (v : Bool) (h : τ i = v) : τ[i ↦ v] = τ := by
  funext j
  by_cases hj : j = i
  · subst hj; simp [h]
  · simp [upd, hj]

theorem c2_upd_comm (σ : BasisState) (i j : Wire) (x y : Bool) (h : i ≠ j) :
    σ[i ↦ x][j ↦ y] = σ[j ↦ y][i ↦ x] := by
  funext w
  by_cases hi : w = i <;> by_cases hj : w = j <;> simp_all [upd]

/-! ## `H`-free circuits: a phase times a permuted basis ket -/

/-- The scalar an `H`-free gate puts on a basis ket. -/
noncomputable def c2GatePhase : Gate → BasisState → ℂ
  | .P dir k t, τ => if τ t then phaseCoeff dir k else 1
  | _, _ => 1

/-- The basis state an `H`-free gate maps a basis ket to. -/
def c2GateMap : Gate → BasisState → BasisState
  | .X t, τ => τ[t ↦ !τ t]
  | .CX c t, τ => τ[t ↦ Bool.xor (τ t) (τ c)]
  | .CCX a b t, τ => τ[t ↦ Bool.xor (τ t) (τ a && τ b)]
  | _, τ => τ

/-- The gate is not a Hadamard. -/
def C2NoH : Gate → Prop
  | .H _ => False
  | _ => True

theorem c2_applyGate_ket_noH (g : Gate) (hg : C2NoH g) (τ : BasisState) :
    applyGate g (ket τ) = c2GatePhase g τ • ket (c2GateMap g τ) := by
  cases g with
  | H t => exact hg.elim
  | P dir k t => rw [applyGate_P_ket]; rfl
  | X t => simp [c2GatePhase, c2GateMap, onKet]
  | CX c t => simp [c2GatePhase, c2GateMap, onKet]
  | CCX a b t => simp [c2GatePhase, c2GateMap, onKet]

/-- The product of the gate scalars along an `H`-free circuit. -/
noncomputable def c2CircPhase : Circuit → BasisState → ℂ
  | [], _ => 1
  | g :: c, τ => c2GatePhase g τ * c2CircPhase c (c2GateMap g τ)

/-- The basis state an `H`-free circuit maps a basis ket to. -/
def c2CircMap : Circuit → BasisState → BasisState
  | [], τ => τ
  | g :: c, τ => c2CircMap c (c2GateMap g τ)

theorem c2_run_ket_noH (c : Circuit) (hc : ∀ g ∈ c, C2NoH g) (τ : BasisState) :
    Quantum.run c (ket τ) = c2CircPhase c τ • ket (c2CircMap c τ) := by
  induction c generalizing τ with
  | nil => simp [c2CircPhase, c2CircMap]
  | cons g c ih =>
    rw [Quantum.run_cons, c2_applyGate_ket_noH g (hc g List.mem_cons_self) τ, LinearMap.map_smul,
      ih (fun g' hg' => hc g' (List.mem_cons_of_mem g hg')), smul_smul]
    rfl

/-! ## Phase values -/

theorem c2_omega_sq : phaseCoeff .forward 3 * phaseCoeff .forward 3 = Complex.I := by
  unfold phaseCoeff phaseAngle
  rw [← Complex.exp_add]
  have h : Complex.I * ((2 * Real.pi / (2:ℝ) ^ 3 : ℝ) : ℂ) + Complex.I * ((2 * Real.pi / (2:ℝ) ^ 3 : ℝ) : ℂ)
      = (Real.pi : ℂ) / 2 * Complex.I := by push_cast; ring
  rw [h, Complex.exp_pi_div_two_mul_I]

theorem c2_omega'_sq : phaseCoeff .inverse 3 * phaseCoeff .inverse 3 = -Complex.I := by
  unfold phaseCoeff phaseAngle
  rw [← Complex.exp_add]
  have h : Complex.I * ((-(2 * Real.pi / (2:ℝ) ^ 3) : ℝ) : ℂ) +
      Complex.I * ((-(2 * Real.pi / (2:ℝ) ^ 3) : ℝ) : ℂ) = -(Real.pi : ℂ) / 2 * Complex.I := by
    push_cast; ring
  rw [h, Complex.exp_neg_pi_div_two_mul_I]

theorem c2_iota_eq : phaseCoeff .forward 2 = Complex.I := by
  unfold phaseCoeff phaseAngle
  have h : Complex.I * ((2 * Real.pi / (2:ℝ) ^ 2 : ℝ) : ℂ) = (Real.pi : ℂ) / 2 * Complex.I := by
    push_cast; ring
  rw [h, Complex.exp_pi_div_two_mul_I]

theorem c2_omega_mul_omega' : phaseCoeff .forward 3 * phaseCoeff .inverse 3 = 1 :=
  phaseCoeff_mul_adjoint .forward 3

theorem c2_invSqrtTwo_sq :
    ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) * ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) = 1 / 2 := by
  rw [← Complex.ofReal_mul]
  have : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (1 / 2 : ℝ) := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num : (0:ℝ) ≤ 2)]; norm_num
  rw [this]; push_cast; ring

/-! ## The AND gadget -/

/-- The diagonal middle of the gadget: the phase `(π/4)(t − a⊕t − b⊕t + a⊕b⊕t)` on the target `s`. -/
def c2AndDiag (a b s : Wire) : Circuit :=
  [.P .forward 3 s, .CX a s, .P .inverse 3 s, .CX b s, .P .forward 3 s, .CX a s,
    .P .inverse 3 s, .CX b s]

/-- Gidney's logical-AND into a clean wire `s`: `H`, the diagonal phase, `H`, and an `S` that removes `(−i)^{ab}`. -/
def c2AndGadget (a b s : Wire) : Circuit :=
  [.H s] ++ c2AndDiag a b s ++ [.H s, .P .forward 2 s]

theorem c2AndDiag_map (a b s : Wire) (has : a ≠ s) (hbs : b ≠ s) (τ : BasisState) :
    c2CircMap (c2AndDiag a b s) τ = τ := by
  cases hc : τ s <;> cases hx : τ a <;> cases hy : τ b <;>
  · simp only [c2AndDiag, c2CircMap, c2GateMap, upd_same, c2_upd_upd, upd_other _ _ _ has,
      upd_other _ _ _ hbs, hc, hx, hy, Bool.false_xor, Bool.true_xor, Bool.not_true, Bool.not_false]
    exact c2_upd_eq_self τ s _ hc

theorem c2AndDiag_ket (a b s : Wire) (has : a ≠ s) (hbs : b ≠ s) (τ : BasisState) :
    Quantum.run (c2AndDiag a b s) (ket τ) = c2CircPhase (c2AndDiag a b s) τ • ket τ := by
  rw [c2_run_ket_noH _ (by simp [c2AndDiag, C2NoH]) τ, c2AndDiag_map a b s has hbs τ]

theorem c2AndDiag_phase (a b s : Wire) (has : a ≠ s) (hbs : b ≠ s) (τ : BasisState) :
    c2CircPhase (c2AndDiag a b s) τ =
      (if τ s then phaseCoeff .forward 3 else 1) *
      ((if Bool.xor (τ s) (τ a) then phaseCoeff .inverse 3 else 1) *
      ((if Bool.xor (Bool.xor (τ s) (τ a)) (τ b) then phaseCoeff .forward 3 else 1) *
      ((if Bool.xor (τ s) (τ b) then phaseCoeff .inverse 3 else 1)))) := by
  cases hc : τ s <;> cases hx : τ a <;> cases hy : τ b <;>
  · simp only [c2AndDiag, c2CircPhase, c2GatePhase, c2GateMap, upd_same, c2_upd_upd, upd_other _ _ _ has,
      upd_other _ _ _ hbs, hc, hx, hy, Bool.not_true, Bool.not_false,
      mul_one, one_mul, Bool.xor_false, Bool.xor_true]

/-- **The AND gadget on a clean target**: `|a, b, 0⟩_s ↦ |a, b, a ∧ b⟩_s` exactly, with no phase. -/
theorem c2AndGadget_ket (a b s : Wire) (has : a ≠ s) (hbs : b ≠ s)
    (σ : BasisState) (hσ : σ s = false) :
    Quantum.run (c2AndGadget a b s) (ket σ) = ket (σ[s ↦ (σ a && σ b)]) := by
  set r : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) with hr
  set σ1 := σ[s ↦ true] with hσ1
  have h1s : σ1 s = true := upd_same σ s true
  have h1a : σ1 a = σ a := upd_other σ s true has
  have h1b : σ1 b = σ b := upd_other σ s true hbs
  have hσ0 : σ[s ↦ false] = σ := c2_upd_eq_self σ s false hσ
  have h10 : σ1[s ↦ false] = σ := by rw [hσ1, c2_upd_upd, hσ0]
  have h11 : σ1[s ↦ true] = σ1 := by rw [hσ1, c2_upd_upd]
  have hH0 : applyGate (.H s) (ket σ) = r • ket σ + r • ket σ1 := by
    rw [applyGate_H_ket, hσ0, hσ]; simp only [Bool.false_eq_true, if_false, mul_one]; rfl
  have hH1 : applyGate (.H s) (ket σ1) = r • ket σ + (-r) • ket σ1 := by
    rw [applyGate_H_ket, h10, h11, h1s]; simp only [if_true, mul_neg, mul_one]; rfl
  have hP0 : applyGate (.P .forward 2 s) (ket σ) = ket σ := by
    rw [applyGate_P_ket, hσ]; simp
  have hP1 : applyGate (.P .forward 2 s) (ket σ1) = phaseCoeff .forward 2 • ket σ1 := by
    rw [applyGate_P_ket, h1s]; simp
  have hT0 : Quantum.run [.H s, .P .forward 2 s] (ket σ) =
      r • ket σ + (r * phaseCoeff .forward 2) • ket σ1 := by
    rw [Quantum.run_cons, Quantum.run_singleton, hH0, map_add, map_smul, map_smul, hP0, hP1, smul_smul]
  have hT1 : Quantum.run [.H s, .P .forward 2 s] (ket σ1) =
      r • ket σ + (-r * phaseCoeff .forward 2) • ket σ1 := by
    rw [Quantum.run_cons, Quantum.run_singleton, hH1, map_add, map_smul, map_smul, hP0, hP1, smul_smul]
  rw [c2AndGadget, Quantum.run_append, Quantum.run_append, Quantum.run_singleton, hH0, map_add,
    map_smul, map_smul, c2AndDiag_ket a b s has hbs σ, c2AndDiag_ket a b s has hbs σ1, map_add, map_smul,
    map_smul, map_smul, map_smul, hT0, hT1, c2AndDiag_phase a b s has hbs σ,
    c2AndDiag_phase a b s has hbs σ1, h1s, h1a, h1b, hσ]
  have hrr : r * r = 1 / 2 := c2_invSqrtTwo_sq
  cases hx : σ a <;> cases hy : σ b <;>
    simp only [Bool.xor_false, Bool.xor_true, Bool.not_true,
      Bool.not_false, if_true, if_false, Bool.false_eq_true, mul_one, one_mul, Bool.and_self,
      Bool.and_false, Bool.false_and, hσ0]
  · calc _ = (r * r * (1 + phaseCoeff .forward 3 * (phaseCoeff .inverse 3 * (phaseCoeff .forward 3 *
              phaseCoeff .inverse 3)))) • ket σ + (r * r * phaseCoeff .forward 2 * (1 - phaseCoeff .forward 3 *
              (phaseCoeff .inverse 3 * (phaseCoeff .forward 3 * phaseCoeff .inverse 3)))) • ket σ1 := by module
      _ = ket σ := by
        rw [c2_omega_mul_omega', mul_one, c2_omega_mul_omega', hrr]; norm_num
  · calc _ = (r * r * (phaseCoeff .forward 3 * phaseCoeff .inverse 3 + phaseCoeff .forward 3 *
              phaseCoeff .inverse 3)) • ket σ + (r * r * phaseCoeff .forward 2 * (phaseCoeff .forward 3 *
              phaseCoeff .inverse 3 - phaseCoeff .forward 3 * phaseCoeff .inverse 3)) • ket σ1 := by module
      _ = ket σ := by
        rw [c2_omega_mul_omega', hrr]; norm_num
  · calc _ = (r * r * (phaseCoeff .inverse 3 * phaseCoeff .forward 3 + phaseCoeff .forward 3 *
              phaseCoeff .inverse 3)) • ket σ + (r * r * phaseCoeff .forward 2 * (phaseCoeff .inverse 3 *
              phaseCoeff .forward 3 - phaseCoeff .forward 3 * phaseCoeff .inverse 3)) • ket σ1 := by module
      _ = ket σ := by
        rw [mul_comm (phaseCoeff .inverse 3), c2_omega_mul_omega', hrr]; norm_num
  · calc _ = (r * r * (phaseCoeff .inverse 3 * phaseCoeff .inverse 3 + phaseCoeff .forward 3 *
              phaseCoeff .forward 3)) • ket σ + (r * r * phaseCoeff .forward 2 * (phaseCoeff .inverse 3 *
              phaseCoeff .inverse 3 - phaseCoeff .forward 3 * phaseCoeff .forward 3)) • ket σ1 := by module
      _ = ket σ1 := by
        rw [c2_omega'_sq, c2_omega_sq, c2_iota_eq, hrr]
        have h0 : (1 / 2 : ℂ) * (-Complex.I + Complex.I) = 0 := by ring
        have h1 : (1 / 2 : ℂ) * Complex.I * (-Complex.I - Complex.I) = 1 := by
          linear_combination (-1 : ℂ) * Complex.I_sq
        rw [h0, h1, zero_smul, one_smul, zero_add]

theorem c2AndGadget_tCount (a b s : Wire) : ShorECDLP.tCount (c2AndGadget a b s) = 5 := by
  simp [c2AndGadget, c2AndDiag, ShorECDLP.tCount, tCost]

theorem c2AndGadget_length (a b s : Wire) : (c2AndGadget a b s).length = 11 := rfl

theorem c2AndGadget_wellFormed (a b s : Wire) (has : a ≠ s) (hbs : b ≠ s) :
    ∀ g ∈ c2AndGadget a b s, g.WellFormed := by
  simp [c2AndGadget, c2AndDiag, Gate.WellFormed, has, hbs]

theorem c2AndGadget_wires (a b s : Wire) : circuitWires (c2AndGadget a b s) ⊆ [a, b, s] := by
  intro w hw
  simp only [c2AndGadget, c2AndDiag, circuitWires, gateWires, List.cons_append, List.nil_append,
    List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_cons,
    List.not_mem_nil, or_false] at hw ⊢
  tauto

/-! ## Jones's Toffoli -/

/-- Jones's Toffoli: compute `a ∧ b` into the clean scratch `s`, copy it onto `t`, and erase `s` by X-measurement
with the controlled-Z correction (upstream's `measuredAndErase`). -/
noncomputable def c2Jones (a b t s : Wire) : AdaptiveCircuit :=
  .unitary (c2AndGadget a b s ++ [.CX s t]) (measuredAndErase a b s)

/-- Coherent refinement reads the ideal map only on valid basis kets. -/
theorem c2_coherent_congr {p : AdaptiveCircuit} {I₁ I₂ : State →ₗ[ℂ] State} {V : BasisState → Prop}
    (h : CoherentlyImplementsOn p I₁ V) (hagree : ∀ σ, V σ → I₁ (ket σ) = I₂ (ket σ)) :
    CoherentlyImplementsOn p I₂ V := by
  obtain ⟨cs, hal, hm⟩ := h
  refine ⟨cs, hal.imp ?_, hm⟩
  intro br c hb σ hσ
  rw [← hagree σ hσ]
  exact hb σ hσ

/-- The unitary part of Jones's Toffoli on a clean scratch. -/
theorem c2Jones_unitary_ket (a b t s : Wire) (has : a ≠ s) (hbs : b ≠ s) (hts : t ≠ s)
    (σ : BasisState) (hσ : σ s = false) :
    Quantum.run (c2AndGadget a b s ++ [.CX s t]) (ket σ) =
      ket ((σ[s ↦ (σ a && σ b)])[t ↦ Bool.xor (σ t) (σ a && σ b)]) := by
  rw [Quantum.run_append, c2AndGadget_ket a b s has hbs σ hσ, Quantum.run_singleton, applyGate_CX_ket,
    upd_same, upd_other _ _ _ hts]

/-- **Jones's Toffoli coherently implements `CCX a b t`** on every input whose scratch `s` is clean. The four
wires must be distinct: an aliased `CCX` breaks the measured erase (`research/notes/review-C2.md`). -/
theorem c2Jones_coherent (a b t s : Wire) (hab : a ≠ b) (hat : a ≠ t) (hbt : b ≠ t)
    (has : a ≠ s) (hbs : b ≠ s) (hts : t ≠ s) :
    CoherentlyImplementsOn (c2Jones a b t s) (Quantum.run [.CCX a b t]) (fun σ => σ s = false) := by
  have hst : s ≠ t := fun h => hts h.symm
  have hfirst := CoherentlyImplementsOn.unitary (c2AndGadget a b s ++ [.CX s t])
    (fun σ : BasisState => σ s = false)
  have hsecond := measuredAndErase_coherent a b s hab has hbs
  have hseq := hfirst.seq hsecond (by
    intro σ hσ
    rw [c2Jones_unitary_ket a b t s has hbs hts σ hσ]
    apply supportedOn_ket
    show _ = (_ && _)
    rw [upd_other _ _ _ hst, upd_same, upd_other _ _ _ hat, upd_other _ _ _ has,
      upd_other _ _ _ hbt, upd_other _ _ _ hbs])
  refine c2_coherent_congr hseq ?_
  intro σ hσ
  rw [LinearMap.comp_apply, c2Jones_unitary_ket a b t s has hbs hts σ hσ, clearRegisterMap_ket,
    Quantum.run_singleton, applyGate_CCX_ket]
  congr 1
  simp only [clearRegister]
  rw [c2_upd_comm _ s t _ _ hst, c2_upd_upd]
  exact c2_upd_eq_self _ s false (by rw [upd_other _ _ _ hst, hσ])

theorem c2Jones_tCount (a b t s : Wire) : (c2Jones a b t s).tCount = 5 := by
  simp [c2Jones, measuredAndErase, measureResetWithCorrection, measuredAndCorrection, controlledZ,
    AdaptiveCircuit.tCount, c2AndGadget, c2AndDiag, ShorECDLP.tCount, tCost]

theorem c2Jones_measurementCount (a b t s : Wire) : (c2Jones a b t s).measurementCount = 1 := by
  simp [c2Jones, measuredAndErase, measureResetWithCorrection, AdaptiveCircuit.measurementCount]

theorem c2Jones_toffoliCount (a b t s : Wire) : toffoliCount (c2Jones a b t s) = 0 := by
  simp [c2Jones, measuredAndErase, measureResetWithCorrection, measuredAndCorrection, controlledZ,
    toffoliCount, c2AndGadget, c2AndDiag]

theorem c2Jones_nonCliffordCount (a b t s : Wire) : nonCliffordCount (c2Jones a b t s) = 4 := by
  simp [c2Jones, measuredAndErase, measureResetWithCorrection, measuredAndCorrection, controlledZ,
    nonCliffordCount, c2AndGadget, c2AndDiag]

/-- One `CCX` against Jones's Toffoli under the protected counters. -/
theorem c2_ccx_resources (a b t : Wire) :
    (resources (.unitary [.CCX a b t] .done)).tModel = 7 ∧
      (resources (.unitary [.CCX a b t] .done)).toffoli = 1 ∧
      (resources (.unitary [.CCX a b t] .done)).nonClifford = 1 ∧
      (resources (.unitary [.CCX a b t] .done)).measurements = 0 := by
  simp [resources, AdaptiveCircuit.tCount, AdaptiveCircuit.measurementCount, toffoliCount,
    nonCliffordCount, ShorECDLP.tCount, tCost]

theorem c2Jones_resources (a b t s : Wire) :
    (resources (c2Jones a b t s)).tModel = 5 ∧ (resources (c2Jones a b t s)).toffoli = 0 ∧
      (resources (c2Jones a b t s)).nonClifford = 4 ∧ (resources (c2Jones a b t s)).measurements = 1 :=
  ⟨c2Jones_tCount a b t s, c2Jones_toffoliCount a b t s, c2Jones_nonCliffordCount a b t s,
    c2Jones_measurementCount a b t s⟩

/-! ## The straight-line form -/

/-- Jones's Toffoli as a straight-line fragment: the twelve literal gates, then upstream's `andEraseProgram`
(one record). -/
def c2JonesStraight (n start : Nat) (a b t s : Wire) : Straight n start (start+1) :=
  literalGates (c2AndGadget a b s ++ [.CX s t]) (andEraseProgram n start a b s)

theorem c2JonesStraight_run (n start : Nat) (a b t s : Wire)
    (read : ConstantBit n → Bool) (history : Fin start → Bool) :
    ((c2JonesStraight n start a b t s).instantiate read history).run = (c2Jones a b t s).run := by
  rw [c2JonesStraight, literalGates_run]
  exact unitary_run_congr _ (andEraseProgram_run n start a b s read history)

/-- Every instantiation of the fragment coherently implements `CCX a b t` on a clean scratch. -/
theorem c2JonesStraight_coherent (n start : Nat) (a b t s : Wire)
    (read : ConstantBit n → Bool) (history : Fin start → Bool)
    (hab : a ≠ b) (hat : a ≠ t) (hbt : b ≠ t) (has : a ≠ s) (hbs : b ≠ s) (hts : t ≠ s) :
    CoherentlyImplementsOn ((c2JonesStraight n start a b t s).instantiate read history)
      (Quantum.run [.CCX a b t]) (fun σ => σ s = false) := by
  unfold CoherentlyImplementsOn
  rw [c2JonesStraight_run]
  exact c2Jones_coherent a b t s hab hat hbt has hbs hts

theorem c2JonesStraight_slots (n start : Nat) (a b t s : Wire) :
    (c2JonesStraight n start a b t s).gateSlots = 15 := by
  rw [c2JonesStraight, literalGates_slots, andEraseProgram_slots]
  rfl

theorem c2JonesStraight_tCount (n start : Nat) (a b t s : Wire)
    (read : ConstantBit n → Bool) (history : Fin start → Bool) :
    ((c2JonesStraight n start a b t s).instantiate read history).tCount = 5 := by
  rw [c2JonesStraight, literalGates_tCount, andEraseProgram_tCount, ShorECDLP.tCount_append,
    c2AndGadget_tCount]
  simp [ShorECDLP.tCount, tCost]

theorem c2JonesStraight_measurementCount (n start : Nat) (a b t s : Wire)
    (read : ConstantBit n → Bool) (history : Fin start → Bool) :
    ((c2JonesStraight n start a b t s).instantiate read history).measurementCount = 1 := by
  rw [Straight.measurementCount]
  omega

theorem c2JonesStraight_wellFormed (n start : Nat) (a b t s : Wire)
    (hab : a ≠ b) (has : a ≠ s) (hbs : b ≠ s) (hts : t ≠ s) :
    (c2JonesStraight n start a b t s).WellFormed := by
  apply literalGates_wellFormed
  · intro g hg
    rcases List.mem_append.mp hg with hg | hg
    · exact c2AndGadget_wellFormed a b s has hbs g hg
    · rw [List.mem_singleton] at hg
      subst hg
      exact fun h => hts h.symm
  · exact andEraseProgram_wellFormed n start a b s hab

theorem c2_straightWires_literalGates {n s e : Nat} (gs : List Gate) (next : Straight n s e) :
    straightWires (literalGates gs next) = circuitWires gs ++ straightWires next := by
  induction gs with
  | nil => simp [literalGates, circuitWires]
  | cons g gs ih =>
    simp [literalGates, straightWires, templateGateWires, circuitWires, ih, List.append_assoc]

/-- The fragment mentions only its four wires. -/
theorem c2JonesStraight_support (n start : Nat) (a b t s : Wire) (support : List Wire)
    (ha : a ∈ support) (hb : b ∈ support) (ht : t ∈ support) (hs : s ∈ support) :
    straightWires (c2JonesStraight n start a b t s) ⊆ support := by
  rw [c2JonesStraight, c2_straightWires_literalGates]
  intro w hw
  rcases List.mem_append.mp hw with hw | hw
  · have hgw : circuitWires (c2AndGadget a b s ++ [.CX s t]) =
        circuitWires (c2AndGadget a b s) ++ [s, t] := by
      simp [circuitWires, gateWires]
    rw [hgw] at hw
    rcases List.mem_append.mp hw with hw | hw
    · have := c2AndGadget_wires a b s hw
      simp only [List.mem_cons, List.not_mem_nil, or_false] at this
      rcases this with rfl | rfl | rfl <;> assumption
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl <;> assumption
  · exact andEraseProgram_support n start a b s support ha hb hs hw

end ShorECDLP.Paper2607_13816.ChallengeMigration
