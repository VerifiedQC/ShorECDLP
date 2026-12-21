import ShorECDLP.Framework.Distributed
import Mathlib.Logic.Equiv.Defs

/-!
# Wire relabeling equivariance and exact quantum teleportation

This module establishes wire-permutation equivariance for primitive gates and
circuits, defines the single-qubit Bell-state teleportation gadget
`teleportCircuit` and its multi-qubit register extension `teleportRegCircuit`,
and proves that teleporting clean-destination wires leaves every downstream
instrument's filtered Born mass identical to the swapped quantum state.
-/

namespace ShorECDLP.Distributed

open Quantum

/-! ## Wire relabeling equivariance -/

/-- Relabel all wire indices of a primitive gate by a bijection `σ`. -/
def relabelGate (σ : Wire ≃ Wire) : Gate → Gate
  | .X t => .X (σ t)
  | .H t => .H (σ t)
  | .CX c t => .CX (σ c) (σ t)
  | .CCX a b t => .CCX (σ a) (σ b) (σ t)
  | .P dir k t => .P dir k (σ t)

/-- Relabel every gate in a circuit by `σ`. -/
def relabelCircuit (σ : Wire ≃ Wire) (c : Circuit) : Circuit :=
  c.map (relabelGate σ)

/-- Transport a computational basis state along wire bijection `σ`. -/
def relabelBasis (σ : Wire ≃ Wire) (s : BasisState) : BasisState :=
  fun w => s (σ.symm w)

/-- Linear wire-relabeling operator on finitely supported quantum states. -/
noncomputable def relabelState (σ : Wire ≃ Wire) : State →ₗ[ℂ] State :=
  Finsupp.linearCombination ℂ (fun s => ket (relabelBasis σ s))

@[simp]
theorem relabelState_ket (σ : Wire ≃ Wire) (s : BasisState) :
    relabelState σ (ket s) = ket (relabelBasis σ s) := by
  classical
  simp [relabelState, ket]

@[simp]
private theorem relabelBasis_apply (σ : Wire ≃ Wire) (s : BasisState) (w : Wire) :
    relabelBasis σ s (σ w) = s w := by
  simp [relabelBasis]

private theorem relabelBasis_upd (σ : Wire ≃ Wire) (s : BasisState) (w : Wire) (b : Bool) :
    relabelBasis σ (s[w ↦ b]) = (relabelBasis σ s)[σ w ↦ b] := by
  funext v
  by_cases h : v = σ w
  · subst v
    simp [relabelBasis, upd]
  · have hv : σ.symm v ≠ w := by
      intro he
      apply h
      rw [← he]
      simp
    simp [relabelBasis, upd, h, hv]

private theorem relabelBasis_comp (σ τ : Wire ≃ Wire) (s : BasisState) :
    relabelBasis σ (relabelBasis τ s) = relabelBasis (τ.trans σ) s := by
  funext w
  simp [relabelBasis]

private theorem relabelBasis_id (s : BasisState) :
    relabelBasis (Equiv.refl Wire) s = s := by
  funext w
  rfl

private theorem relabelBasis_injective (σ : Wire ≃ Wire) :
    Function.Injective (relabelBasis σ) := by
  intro s t h
  funext w
  have hw := congrFun h (σ w)
  simpa [relabelBasis] using hw

/-- Composition of state relabelings corresponds to equivalence composition. -/
theorem relabelState_comp (σ τ : Wire ≃ Wire) (ψ : State) :
    relabelState σ (relabelState τ ψ) = relabelState (τ.trans σ) ψ := by
  induction ψ using Finsupp.induction_linear with
  | zero => simp
  | add ψ φ ihψ ihφ => simp only [map_add, ihψ, ihφ]
  | single s c =>
    have hsingle : Finsupp.single s c = c • ket s := by ext v; simp [ket]
    rw [hsingle, map_smul, map_smul, map_smul, relabelState_ket, relabelState_ket,
      relabelState_ket, relabelBasis_comp]

/-- The identity permutation acts trivially on quantum states. -/
theorem relabelState_id (ψ : State) :
    relabelState (Equiv.refl Wire) ψ = ψ := by
  induction ψ using Finsupp.induction_linear with
  | zero => simp
  | add ψ φ ihψ ihφ => simp only [map_add, ihψ, ihφ]
  | single s c =>
    have hsingle : Finsupp.single s c = c • ket s := by ext v; simp [ket]
    rw [hsingle, map_smul, relabelState_ket, relabelBasis_id]

/-- Wire relabeling is unitary and preserves squared norm. -/
theorem relabelState_normSq (σ : Wire ≃ Wire) (ψ : State) :
    normSq (relabelState σ ψ) = normSq ψ := by
  have hinner : PreservesInner (relabelState σ) := by
    apply preservesInner_of_kets
    intro s t
    rw [relabelState_ket, relabelState_ket]
    by_cases h : s = t
    · subst t; simp
    · have h' : relabelBasis σ s ≠ relabelBasis σ t :=
        fun he => h (relabelBasis_injective σ he)
      simp [h, h']
  exact hinner.preservesNormSq ψ

/-- Applying a relabeled gate commutes with relabeling the quantum state. -/
theorem applyGate_relabelGate (σ : Wire ≃ Wire) (g : Gate) (ψ : State) :
    applyGate (relabelGate σ g) (relabelState σ ψ) = relabelState σ (applyGate g ψ) := by
  induction ψ using Finsupp.induction_linear with
  | zero => simp
  | add ψ φ ihψ ihφ => simp only [map_add, ihψ, ihφ]
  | single s c =>
    have hsingle : Finsupp.single s c = c • ket s := by ext v; simp [ket]
    rw [hsingle]
    simp only [map_smul, relabelState_ket]
    congr 1
    cases g with
    | X t => simp [relabelGate, onKet, relabelBasis_upd]
    | H t =>
      simp only [relabelGate, applyGate_H_ket, map_add, map_smul, relabelState_ket,
        relabelBasis_apply, relabelBasis_upd]
    | CX a t => simp [relabelGate, onKet, relabelBasis_upd]
    | CCX a b t => simp [relabelGate, onKet, relabelBasis_upd]
    | P dir k t =>
      simp only [relabelGate, applyGate_P_ket, map_smul, relabelState_ket,
        relabelBasis_apply]

/-- Running a relabeled circuit commutes with relabeling the quantum state. -/
theorem run_relabelCircuit (σ : Wire ≃ Wire) (c : Circuit) (ψ : State) :
    Quantum.run (relabelCircuit σ c) (relabelState σ ψ) =
      relabelState σ (Quantum.run c ψ) := by
  induction c generalizing ψ with
  | nil => rfl
  | cons g gs ih =>
    simp only [relabelCircuit, List.map_cons, run_cons, applyGate_relabelGate]
    exact ih (applyGate g ψ)

private theorem relabelBasis_swap_eq_of_clean (u v : Wire) (s : BasisState)
    (hu : s u = false) (hv : s v = false) :
    relabelBasis (Equiv.swap u v) s = s := by
  funext w
  simp only [relabelBasis, Equiv.symm_swap]
  by_cases hwu : w = u
  · subst w; rw [Equiv.swap_apply_left, hu, hv]
  · by_cases hwv : w = v
    · subst w; rw [Equiv.swap_apply_right, hu, hv]
    · rw [Equiv.swap_apply_of_ne_of_ne hwu hwv]

/-- Swapping two wires that are both clean leaves the quantum state unchanged. -/
theorem relabelState_swap_eq_of_clean (u v : Wire) (ψ : State)
    (hu : ∀ s, ψ s ≠ 0 → s u = false)
    (hv : ∀ s, ψ s ≠ 0 → s v = false) :
    relabelState (Equiv.swap u v) ψ = ψ := by
  classical
  induction ψ using Finsupp.induction with
  | zero => simp
  | single_add s c ψ hs hc ih =>
    have hz : ψ s = 0 := by simpa using hs
    have hsu : s u = false := hu s (by simp [hz, hc])
    have hsv : s v = false := hv s (by simp [hz, hc])
    have hψu : ∀ t, ψ t ≠ 0 → t u = false := by
      intro t ht
      apply hu t
      by_cases he : t = s
      · subst t; exact (ht hz).elim
      · simpa [Ne.symm he] using ht
    have hψv : ∀ t, ψ t ≠ 0 → t v = false := by
      intro t ht
      apply hv t
      by_cases he : t = s
      · subst t; exact (ht hz).elim
      · simpa [Ne.symm he] using ht
    have hsingle : Finsupp.single s c = c • ket s := by ext x; simp [ket]
    rw [map_add, hsingle, map_smul, relabelState_ket,
      relabelBasis_swap_eq_of_clean u v s hsu hsv, ih hψu hψv]

private theorem relabelState_apply_eq_zero_of_true (σ : Wire ≃ Wire) (w : Wire)
    (ψ : State) (h : ∀ s, ψ s ≠ 0 → s (σ.symm w) = false)
    (u : BasisState) (hu : u w = true) :
    relabelState σ ψ u = 0 := by
  classical
  induction ψ using Finsupp.induction with
  | zero => simp
  | single_add s c ψ hs hc ih =>
    have hz : ψ s = 0 := by simpa using hs
    have hsw : s (σ.symm w) = false := h s (by simp [hz, hc])
    have hψ : ∀ t, ψ t ≠ 0 → t (σ.symm w) = false := by
      intro t ht
      apply h t
      by_cases he : t = s
      · subst t; exact (ht hz).elim
      · simpa [Ne.symm he] using ht
    have hsingle : Finsupp.single s c = c • ket s := by ext x; simp [ket]
    rw [map_add, hsingle, map_smul, relabelState_ket, Finsupp.add_apply, Finsupp.smul_apply]
    have hne : relabelBasis σ s ≠ u := by
      intro he
      have hbit := congrFun he w
      simp [relabelBasis, hsw, hu] at hbit
    rw [ket_ne hne, ih hψ]
    simp

/-- Relabeling transports wire cleanliness along `σ`. -/
theorem relabelState_clean (σ : Wire ≃ Wire) (w : Wire) (ψ : State)
    (h : ∀ s, ψ s ≠ 0 → s (σ.symm w) = false) :
    ∀ s, relabelState σ ψ s ≠ 0 → s w = false := by
  intro u hu
  cases hut : u w with
  | false => rfl
  | true => exact (hu (relabelState_apply_eq_zero_of_true σ w ψ h u hut)).elim

/-! ## Exact single-qubit teleportation circuit -/

/-- Exact single-qubit quantum teleportation from `src` to `b` using EPR pair `(a, b)`.
All Clifford Pauli corrections (`X`, `Z = H X H`, `Z X = X; H X H`) are dispatched
classically from the two Bell-measurement outcomes, and both `src` and `a` are reset
to `|0⟩`. -/
def teleportCircuit (src a b : Wire) : DistributedCircuit :=
  .epr a b
    (.unitary [.CX src a]
      (.xMeasureReset src
        (.unitary [.H a]
          (.xMeasureReset a
            .done
            (.unitary [.X b] .done)))
        (.unitary [.H a]
          (.xMeasureReset a
            (.unitary [.H b, .X b, .H b] .done)
            (.unitary [.X b, .H b, .X b, .H b] .done)))))

private theorem history_len_done :
    ∀ br ∈ DistributedCircuit.done.run, br.history.length = 0 := by
  intro br hbr
  simp only [DistributedCircuit.run, List.mem_singleton] at hbr
  subst br
  rfl

private theorem history_len_unitary (gs : Circuit) (next : DistributedCircuit) (n : Nat)
    (h : ∀ br ∈ next.run, br.history.length = n) :
    ∀ br ∈ (DistributedCircuit.unitary gs next).run, br.history.length = n := by
  intro br hbr
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hbr
  exact h b hb

private theorem history_len_epr (a b : Wire) (next : DistributedCircuit) (n : Nat)
    (h : ∀ br ∈ next.run, br.history.length = n) :
    ∀ br ∈ (DistributedCircuit.epr a b next).run, br.history.length = n := by
  intro br hbr
  simp only [DistributedCircuit.run, List.mem_append, List.mem_map] at hbr
  rcases hbr with (((⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩) | ⟨x, hx, rfl⟩) | ⟨x, hx, rfl⟩) <;>
    exact h x hx

private theorem history_len_xMeasureReset (w : Wire) (f t : DistributedCircuit) (n : Nat)
    (hf : ∀ br ∈ f.run, br.history.length = n)
    (ht : ∀ br ∈ t.run, br.history.length = n) :
    ∀ br ∈ (DistributedCircuit.xMeasureReset w f t).run, br.history.length = n + 1 := by
  intro br hbr
  simp only [DistributedCircuit.run, List.mem_append, List.mem_map] at hbr
  rcases hbr with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
  · simpa using congrArg Nat.succ (hf x hx)
  · simpa using congrArg Nat.succ (ht x hx)

/-- Every execution branch of `teleportCircuit` records exactly two measurement outcomes. -/
theorem teleportCircuit_history_length (src a b : Wire)
    (br : InstrumentBranch) (h : br ∈ (teleportCircuit src a b).run) :
    br.history.length = 2 := by
  refine history_len_epr a b _ 2 (history_len_unitary _ _ 2 ?_) br h
  refine history_len_xMeasureReset src _ _ 1 ?_ ?_
  · refine history_len_unitary _ _ 1 (history_len_xMeasureReset a _ _ 0 history_len_done ?_)
    exact history_len_unitary _ _ 0 history_len_done
  · refine history_len_unitary _ _ 1 (history_len_xMeasureReset a _ _ 0 ?_ ?_)
    · exact history_len_unitary _ _ 0 history_len_done
    · exact history_len_unitary _ _ 0 history_len_done

/-- `teleportCircuit src a b` touches only the three wires `[src, a, b]`. -/
theorem teleportCircuit_wires (src a b : Wire) :
    (teleportCircuit src a b).wires ⊆ [src, a, b] := by
  intro w hw
  simp only [teleportCircuit, DistributedCircuit.wires, circuitWires, gateWires,
    List.flatMap_cons, List.flatMap_nil, List.mem_cons, List.mem_append,
    List.not_mem_nil, or_false] at hw ⊢
  by_cases h1 : w = src
  · exact Or.inl h1
  · by_cases h2 : w = a
    · exact Or.inr (Or.inl h2)
    · by_cases h3 : w = b
      · exact Or.inr (Or.inr h3)
      · simp [h1, h2, h3] at hw

private theorem hCoeff_mul_self :
    (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = (1 / 2 : ℂ) := by
  have hsqrt_ne : Real.sqrt 2 ≠ 0 := by positivity
  have hr : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (1 / 2 : ℝ) := by
    field_simp [hsqrt_ne]
    have hsqrt : Real.sqrt 2 * Real.sqrt 2 = (2 : ℝ) :=
      Real.mul_self_sqrt (by norm_num)
    nlinarith
  have hc := congrArg (fun x : ℝ => (x : ℂ)) hr
  simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_one,
    Complex.ofReal_ofNat] at hc
  exact hc

private theorem upd_twice' (s : BasisState) (t : Wire) (x y : Bool) :
    s[t ↦ x][t ↦ y] = s[t ↦ y] := by
  funext i
  by_cases hi : i = t <;> simp [upd, hi]

private theorem upd_self' (s : BasisState) (t : Wire) (x : Bool) (h : s t = x) :
    s[t ↦ x] = s := by
  funext i
  by_cases hi : i = t
  · subst i; simp [h]
  · simp [upd, hi]

private theorem run_HXH_ket (b : Wire) (s : BasisState) :
    Quantum.run [.H b, .X b, .H b] (ket s) =
      (if s b then (-1 : ℂ) else 1) • ket s := by
  change applyGate (.H b) (applyGate (.X b) (applyGate (.H b) (ket s))) = _
  rw [applyGate_H_ket, applyGate_add, applyGate_smul, applyGate_smul,
    applyGate_X_ket, applyGate_X_ket]
  simp only [upd_same, Bool.not_false, Bool.not_true, upd_twice']
  rw [applyGate_add, applyGate_smul, applyGate_smul,
    applyGate_H_ket, applyGate_H_ket]
  simp only [upd_same, upd_twice', smul_add, smul_smul]
  cases hb : s b with
  | false =>
    have hs : s[b ↦ false] = s := upd_self' s b false hb
    rw [hs]
    simp only [Bool.false_eq_true, if_true, if_false,
      mul_neg, mul_one, hCoeff_mul_self]
    module
  | true =>
    have hs : s[b ↦ true] = s := upd_self' s b true hb
    rw [hs]
    simp only [Bool.false_eq_true, if_true, if_false,
      mul_neg, neg_mul, mul_one, hCoeff_mul_self]
    module

private theorem run_XHXH_ket (b : Wire) (s : BasisState) :
    Quantum.run [.X b, .H b, .X b, .H b] (ket s) =
      (if !s b then (-1 : ℂ) else 1) • ket (s[b ↦ !s b]) := by
  rw [run_cons, applyGate_X_ket, run_HXH_ket, upd_same]

private theorem relabelBasis_swap_eq (src b : Wire) (hsb : src ≠ b)
    (s : BasisState) (hb : s b = false) :
    relabelBasis (Equiv.swap src b) s = s[src ↦ false][b ↦ s src] := by
  funext w
  simp only [relabelBasis, Equiv.symm_swap]
  by_cases hwb : w = b
  · subst w; rw [Equiv.swap_apply_right, upd_same]
  · by_cases hws : w = src
    · subst w; rw [Equiv.swap_apply_left, upd_other _ _ _ hsb, upd_same, hb]
    · rw [Equiv.swap_apply_of_ne_of_ne hws hwb, upd_other _ _ _ hwb, upd_other _ _ _ hws]

private def teleportCorr (b : Wire) (m1 m2 : Bool) : Circuit :=
  match m1, m2 with
  | false, false => []
  | false, true => [.X b]
  | true, false => [.H b, .X b, .H b]
  | true, true => [.X b, .H b, .X b, .H b]

private theorem teleportBranch_ket (src a b : Wire)
    (hsa : src ≠ a) (hsb : src ≠ b) (hab : a ≠ b)
    (m1 m2 : Bool) (s : BasisState) (ha : s a = false) (hb : s b = false) :
    Quantum.run (teleportCorr b m1 m2)
      (xResetKraus a m2
        (Quantum.run [.H a]
          (xResetKraus src m1
            (Quantum.run [.CX src a]
              (Quantum.run [.H a, .CX a b] (ket s)))))) =
    ((1 / 2 : ℂ) • ket (relabelBasis (Equiv.swap src b) s)) := by
  have hs_a : s[a ↦ false] = s := upd_self' s a false ha
  have hs_b : s[b ↦ false] = s := upd_self' s b false hb
  have h1 : Quantum.run [.H a, .CX a b] (ket s) =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • ket s +
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • ket (s[a ↦ true][b ↦ true]) := by
    simp only [run_cons, run_nil, applyGate_H_ket, applyGate_add, applyGate_smul,
      applyGate_CX_ket, ha, hs_a, Bool.false_eq_true, if_false, mul_one]
    have hsb1 : s[b ↦ Bool.xor (s b) false] = s := by
      rw [hb]
      simpa using hs_b
    have hsb2 : s[a ↦ true][b ↦ Bool.xor (s[a ↦ true] b) (s[a ↦ true] a)] =
        s[a ↦ true][b ↦ true] := by
      rw [upd_other s a true hab.symm, upd_same, hb]
      rfl
    rw [hsb1, hsb2]
  have h2 : Quantum.run [.CX src a] (Quantum.run [.H a, .CX a b] (ket s)) =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • ket (s[a ↦ s src]) +
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • ket (s[a ↦ true][b ↦ true][a ↦ !(s src)]) := by
    rw [h1, run_singleton, applyGate_add, applyGate_smul, applyGate_smul,
      applyGate_CX_ket, applyGate_CX_ket]
    have hcx1 : s[a ↦ Bool.xor (s a) (s src)] = s[a ↦ s src] := by
      rw [ha]; simp
    have hcx2 : s[a ↦ true][b ↦ true][a ↦
        Bool.xor (s[a ↦ true][b ↦ true] a) (s[a ↦ true][b ↦ true] src)] =
        s[a ↦ true][b ↦ true][a ↦ !(s src)] := by
      rw [upd_other _ b true hab, upd_same, upd_other _ b true hsb, upd_other _ a true hsa]
      simp
    rw [hcx1, hcx2]
  have h3 : xResetKraus src m1 (Quantum.run [.CX src a]
      (Quantum.run [.H a, .CX a b] (ket s))) =
      ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * xResetCoeff m1 (s src)) •
        ket (s[a ↦ s src][src ↦ false]) +
      ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * xResetCoeff m1 (s src)) •
        ket (s[a ↦ true][b ↦ true][a ↦ !(s src)][src ↦ false]) := by
    rw [h2, map_add, map_smul, map_smul, xResetKraus_ket, xResetKraus_ket]
    rw [upd_other s a (s src) hsa]
    rw [upd_other _ a (!(s src)) hsa, upd_other _ b true hsb, upd_other s a true hsa]
    rw [smul_smul, smul_smul]
  have h4 : xResetKraus a m2 (Quantum.run [.H a]
      (xResetKraus src m1 (Quantum.run [.CX src a]
        (Quantum.run [.H a, .CX a b] (ket s))))) =
      ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * xResetCoeff m1 (s src)) •
        (if s src = m2 then ket (s[src ↦ false][b ↦ false]) else 0) +
      ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * xResetCoeff m1 (s src)) •
        (if (!s src) = m2 then ket (s[src ↦ false][b ↦ true]) else 0) := by
    rw [run_singleton, xResetKraus_apply_H, h3, map_add, map_smul, map_smul,
      zResetKraus_ket, zResetKraus_ket]
    rw [upd_other _ src false hsa.symm, upd_same]
    rw [upd_other _ src false hsa.symm, upd_same]
    have hst0 : s[a ↦ s src][src ↦ false][a ↦ false] = s[src ↦ false][b ↦ false] := by
      funext w
      by_cases hwa : w = a
      · subst w; simp [upd, hsa.symm, hab, ha]
      · by_cases hwb : w = b
        · subst w; simp [upd, hwa, hsb.symm, hb]
        · by_cases hws : w = src
          · subst w; simp [upd, hwa, hwb]
          · simp [upd, hwa, hwb, hws]
    have hst1 : s[a ↦ true][b ↦ true][a ↦ !(s src)][src ↦ false][a ↦ false] =
        s[src ↦ false][b ↦ true] := by
      funext w
      by_cases hwa : w = a
      · subst w; simp [upd, hsa.symm, hab, ha]
      · by_cases hwb : w = b
        · subst w; simp [upd, hwa, hsb.symm]
        · by_cases hws : w = src
          · subst w; simp [upd, hwa, hwb]
          · simp [upd, hwa, hwb, hws]
    rw [hst0, hst1]
  rw [h4, relabelBasis_swap_eq src b hsb s hb]
  have hcoeff : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * xResetCoeff m1 (s src) =
      (1 / 2 : ℂ) * (if m1 && s src then (-1 : ℂ) else 1) := by
    unfold xResetCoeff
    rw [← mul_assoc, hCoeff_mul_self]
  rw [hcoeff]
  cases m1 with
  | false =>
    cases m2 with
    | false =>
      cases hx : s src <;>
        simp only [teleportCorr, Bool.false_and, Bool.not_false, Bool.not_true,
          Bool.false_eq_true, Bool.true_eq_false, if_true, if_false,
          smul_zero, add_zero, zero_add, mul_one, run_nil]
    | true =>
      cases hx : s src <;>
        simp only [teleportCorr, Bool.false_and, Bool.not_false, Bool.not_true,
          Bool.false_eq_true, if_true, if_false,
          smul_zero, add_zero, zero_add, mul_one, run_singleton, map_smul,
          applyGate_X_ket, upd_same, upd_twice']
  | true =>
    cases m2 with
    | false =>
      cases hx : s src <;>
        simp only [teleportCorr, Bool.true_and, Bool.not_false, Bool.not_true,
          Bool.false_eq_true, Bool.true_eq_false, if_true, if_false,
          smul_zero, add_zero, zero_add, mul_one, mul_neg, map_smul,
          run_HXH_ket, upd_same, smul_smul, neg_neg]
    | true =>
      cases hx : s src <;>
        simp only [teleportCorr, Bool.true_and, Bool.not_false, Bool.not_true,
          Bool.false_eq_true, if_true, if_false,
          smul_zero, add_zero, zero_add, mul_one, mul_neg, map_smul,
          run_XHXH_ket, upd_same, upd_twice', smul_smul, neg_neg]

private theorem teleportBranch_eq (src a b : Wire)
    (hsa : src ≠ a) (hsb : src ≠ b) (hab : a ≠ b)
    (m1 m2 : Bool) (ψ : State)
    (ha : ∀ s, ψ s ≠ 0 → s a = false)
    (hb : ∀ s, ψ s ≠ 0 → s b = false) :
    Quantum.run (teleportCorr b m1 m2)
      (xResetKraus a m2
        (Quantum.run [.H a]
          (xResetKraus src m1
            (Quantum.run [.CX src a]
              (eprKraus a b false false ψ))))) =
    ((1 / 2 : ℂ) • relabelState (Equiv.swap src b) ψ) := by
  rw [eprKraus_ff_of_clean a b ψ ha hb]
  classical
  induction ψ using Finsupp.induction with
  | zero => simp
  | single_add s c ψ hs hc ih =>
    have hz : ψ s = 0 := by simpa using hs
    have hsa_bit : s a = false := ha s (by simp [hz, hc])
    have hsb_bit : s b = false := hb s (by simp [hz, hc])
    have hψa : ∀ t, ψ t ≠ 0 → t a = false := by
      intro t ht
      apply ha t
      by_cases he : t = s
      · subst t; exact (ht hz).elim
      · simpa [Ne.symm he] using ht
    have hψb : ∀ t, ψ t ≠ 0 → t b = false := by
      intro t ht
      apply hb t
      by_cases he : t = s
      · subst t; exact (ht hz).elim
      · simpa [Ne.symm he] using ht
    have hsingle : Finsupp.single s c = c • ket s := by ext x; simp [ket]
    rw [hsingle]
    simp only [map_add, map_smul, relabelState_ket]
    rw [teleportBranch_ket src a b hsa hsb hab m1 m2 s hsa_bit hsb_bit, ih hψa hψb]
    rw [smul_add, smul_comm c (1 / 2 : ℂ)]

private theorem normSq_smul (c : ℂ) (ψ : State) :
    normSq (c • ψ) = Complex.normSq c * normSq ψ := by
  unfold normSq
  rw [inner_smul_smul, ← Complex.normSq_eq_conj_mul_self]
  simp

private theorem bornMass_zero (J : Instrument) :
    Instrument.bornMass J 0 = 0 := by
  induction J with
  | nil => rfl
  | cons b rest ih =>
    change normSq (b.kraus 0) + Instrument.bornMass rest 0 = 0
    rw [map_zero, normSq_zero, zero_add, ih]

private theorem bornMass_smul (J : Instrument) (c : ℂ) (ψ : State) :
    Instrument.bornMass J (c • ψ) = Complex.normSq c * Instrument.bornMass J ψ := by
  induction J with
  | nil => simp [Instrument.bornMass]
  | cons b rest ih =>
    simp only [Instrument.bornMass, List.map_cons, List.sum_cons, map_smul, normSq_smul] at ih ⊢
    rw [ih, mul_add]

private theorem bornMass_filter_seq_branch (b1 : InstrumentBranch) (J : Instrument)
    (p q : InstrumentBranch → Bool) (hpq : ∀ b2 ∈ J, p (b1.seq b2) = q b2) (ψ : State) :
    Instrument.bornMass ((J.map fun b2 => b1.seq b2).filter p) ψ =
      Instrument.bornMass (J.filter q) (b1.kraus ψ) := by
  induction J with
  | nil => rfl
  | cons b2 rest ih =>
    have hhead : p (b1.seq b2) = q b2 := hpq b2 (List.mem_cons.mpr (Or.inl rfl))
    have hrest : ∀ b ∈ rest, p (b1.seq b) = q b := fun b hb =>
      hpq b (List.mem_cons.mpr (Or.inr hb))
    simp only [List.map_cons, List.filter_cons, hhead]
    cases q b2 with
    | false =>
      simp only [Bool.false_eq_true, if_false]
      exact ih hrest
    | true =>
      simp only [if_true, Instrument.bornMass, List.map_cons, List.sum_cons] at ih ⊢
      rw [ih hrest]
      rfl

private theorem bornMass_filter_seq (I J : Instrument)
    (p q : InstrumentBranch → Bool)
    (hpq : ∀ b1 ∈ I, ∀ b2 ∈ J, p (b1.seq b2) = q b2) (ψ : State) :
    Instrument.bornMass ((Instrument.seq I J).filter p) ψ =
      (I.map fun b1 => Instrument.bornMass (J.filter q) (b1.kraus ψ)).sum := by
  induction I with
  | nil => rfl
  | cons b1 rest ih =>
    have h1 : ∀ b2 ∈ J, p (b1.seq b2) = q b2 := hpq b1 (List.mem_cons.mpr (Or.inl rfl))
    have hrest : ∀ b ∈ rest, ∀ b2 ∈ J, p (b.seq b2) = q b2 :=
      fun b hb => hpq b (List.mem_cons.mpr (Or.inr hb))
    simp only [Instrument.seq, List.flatMap_cons, List.filter_append, List.map_cons, List.sum_cons]
    have hbm_app : ∀ (A B : Instrument),
        Instrument.bornMass (A ++ B) ψ = Instrument.bornMass A ψ + Instrument.bornMass B ψ := by
      intro A B; simp [Instrument.bornMass]
    rw [hbm_app, bornMass_filter_seq_branch b1 J p q h1 ψ]
    exact congrArg _ (ih hrest)

private def teleportBody (src a b : Wire) : DistributedCircuit :=
  .unitary [.CX src a]
    (.xMeasureReset src
      (.unitary [.H a]
        (.xMeasureReset a
          .done
          (.unitary [.X b] .done)))
      (.unitary [.H a]
        (.xMeasureReset a
          (.unitary [.H b, .X b, .H b] .done)
          (.unitary [.X b, .H b, .X b, .H b] .done))))

private theorem teleportCircuit_eq_epr (src a b : Wire) :
    teleportCircuit src a b = .epr a b (teleportBody src a b) := rfl

private theorem sum_bornMass_zero (I J : Instrument) :
    (I.map fun br => Instrument.bornMass J (br.kraus 0)).sum = 0 := by
  induction I with
  | nil => rfl
  | cons br rest ih =>
    change Instrument.bornMass J (br.kraus 0) +
        (rest.map fun br => Instrument.bornMass J (br.kraus 0)).sum = 0
    rw [map_zero, bornMass_zero, zero_add, ih]

private theorem map_sum_done (F : State → ℝ) (ψ : State) :
    (DistributedCircuit.done.run.map fun br => F (br.kraus ψ)).sum = F ψ := by
  simp [DistributedCircuit.run]

private theorem map_sum_unitary (gs : Circuit) (next : DistributedCircuit)
    (F : State → ℝ) (ψ : State) :
    ((DistributedCircuit.unitary gs next).run.map fun br => F (br.kraus ψ)).sum =
      (next.run.map fun br => F (br.kraus (Quantum.run gs ψ))).sum := by
  rw [DistributedCircuit.run, List.map_map]
  rfl

private theorem map_sum_xMeasureReset (w : Wire) (f t : DistributedCircuit)
    (F : State → ℝ) (ψ : State) :
    ((DistributedCircuit.xMeasureReset w f t).run.map fun br => F (br.kraus ψ)).sum =
      (f.run.map fun br => F (br.kraus (xResetKraus w false ψ))).sum +
      (t.run.map fun br => F (br.kraus (xResetKraus w true ψ))).sum := by
  rw [DistributedCircuit.run, List.map_append, List.sum_append, List.map_map, List.map_map]
  rfl

private theorem map_sum_epr (a b : Wire) (next : DistributedCircuit)
    (F : State → ℝ) (ψ : State) :
    ((DistributedCircuit.epr a b next).run.map fun br => F (br.kraus ψ)).sum =
      (next.run.map fun br => F (br.kraus (eprKraus a b false false ψ))).sum +
      (next.run.map fun br => F (br.kraus (eprKraus a b false true ψ))).sum +
      (next.run.map fun br => F (br.kraus (eprKraus a b true false ψ))).sum +
      (next.run.map fun br => F (br.kraus (eprKraus a b true true ψ))).sum := by
  rw [DistributedCircuit.run, List.map_append, List.map_append, List.map_append,
    List.sum_append, List.sum_append, List.sum_append,
    List.map_map, List.map_map, List.map_map, List.map_map]
  rfl

/-- Exact Born-mass equivalence for single-qubit teleportation followed by any
instrument `J`: when `a` and `b` are clean in `ψ`, teleporting `src` to `b`
produces the exact same filtered Born mass as running `J` on the wire-swapped
state `relabelState (Equiv.swap src b) ψ`. -/
theorem teleportCircuit_run_seq_bornMass (src a b : Wire)
    (hsa : src ≠ a) (hsb : src ≠ b) (hab : a ≠ b)
    (ψ : State)
    (ha : ∀ s, ψ s ≠ 0 → s a = false)
    (hb : ∀ s, ψ s ≠ 0 → s b = false)
    (J : Instrument) (p q : InstrumentBranch → Bool)
    (hpq : ∀ b1 ∈ (teleportCircuit src a b).run, ∀ b2 ∈ J, p (b1.seq b2) = q b2) :
    Instrument.bornMass ((Instrument.seq (teleportCircuit src a b).run J).filter p) ψ =
      Instrument.bornMass (J.filter q) (relabelState (Equiv.swap src b) ψ) := by
  rw [bornMass_filter_seq (teleportCircuit src a b).run J p q hpq ψ]
  have hff : xResetKraus a false (Quantum.run [.H a]
      (xResetKraus src false (Quantum.run [.CX src a] (eprKraus a b false false ψ)))) =
      (1 / 2 : ℂ) • relabelState (Equiv.swap src b) ψ :=
    teleportBranch_eq src a b hsa hsb hab false false ψ ha hb
  have hft : Quantum.run [.X b] (xResetKraus a true (Quantum.run [.H a]
      (xResetKraus src false (Quantum.run [.CX src a] (eprKraus a b false false ψ))))) =
      (1 / 2 : ℂ) • relabelState (Equiv.swap src b) ψ :=
    teleportBranch_eq src a b hsa hsb hab false true ψ ha hb
  have htf : Quantum.run [.H b, .X b, .H b] (xResetKraus a false (Quantum.run [.H a]
      (xResetKraus src true (Quantum.run [.CX src a] (eprKraus a b false false ψ))))) =
      (1 / 2 : ℂ) • relabelState (Equiv.swap src b) ψ :=
    teleportBranch_eq src a b hsa hsb hab true false ψ ha hb
  have htt : Quantum.run [.X b, .H b, .X b, .H b] (xResetKraus a true (Quantum.run [.H a]
      (xResetKraus src true (Quantum.run [.CX src a] (eprKraus a b false false ψ))))) =
      (1 / 2 : ℂ) • relabelState (Equiv.swap src b) ψ :=
    teleportBranch_eq src a b hsa hsb hab true true ψ ha hb
  have hhalf : Complex.normSq (1 / 2 : ℂ) = (1 / 4 : ℝ) := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, Complex.normSq_ofReal]
    norm_num
  rw [teleportCircuit_eq_epr, map_sum_epr]
  rw [eprKraus_ft_of_clean a b ψ ha hb,
    eprKraus_tf_of_clean a b ψ ha,
    eprKraus_tt_of_clean a b ψ ha,
    sum_bornMass_zero, add_zero, add_zero, add_zero]
  unfold teleportBody
  rw [map_sum_unitary, map_sum_xMeasureReset,
    map_sum_unitary, map_sum_xMeasureReset, map_sum_done, map_sum_unitary, map_sum_done,
    map_sum_unitary, map_sum_xMeasureReset, map_sum_unitary, map_sum_done,
    map_sum_unitary, map_sum_done]
  rw [hff, hft, htf, htt, bornMass_smul, hhalf]
  ring

/-! ## Multi-qubit register teleportation -/

/-- Teleport a list of `(source, destination)` wire pairs sequentially using a
reusable local communication ancilla `comm`. -/
def teleportRegCircuit (comm : Wire) : List (Wire × Wire) → DistributedCircuit
  | [] => .done
  | (s, d) :: rest => (teleportCircuit s comm d).seq (teleportRegCircuit comm rest)

/-- Every branch of `teleportRegCircuit comm pairs` records `2 * pairs.length` outcomes. -/
theorem teleportRegCircuit_history_length (comm : Wire) (pairs : List (Wire × Wire))
    (br : InstrumentBranch) (h : br ∈ (teleportRegCircuit comm pairs).run) :
    br.history.length = 2 * pairs.length := by
  induction pairs generalizing br with
  | nil =>
    simp only [teleportRegCircuit, DistributedCircuit.run, List.mem_singleton] at h
    subst br
    rfl
  | cons p rest ih =>
    rcases p with ⟨s, d⟩
    simp only [teleportRegCircuit, DistributedCircuit.run_seq, Instrument.seq,
      List.mem_flatMap, List.mem_map] at h
    obtain ⟨b1, hb1, b2, hb2, rfl⟩ := h
    simp only [InstrumentBranch.seq, List.length_append, List.length_cons]
    rw [teleportCircuit_history_length s comm d b1 hb1, ih b2 hb2]
    omega

/-- `teleportRegCircuit comm pairs` touches only `comm` and the paired endpoints. -/
theorem teleportRegCircuit_wires (comm : Wire) (pairs : List (Wire × Wire)) :
    (teleportRegCircuit comm pairs).wires ⊆
      comm :: (pairs.map Prod.fst ++ pairs.map Prod.snd) := by
  induction pairs with
  | nil =>
    intro w hw
    simp [teleportRegCircuit, DistributedCircuit.wires] at hw
  | cons p rest ih =>
    rcases p with ⟨s, d⟩
    intro w hw
    simp only [teleportRegCircuit, DistributedCircuit.wires_seq] at hw
    simp only [List.map_cons, List.mem_cons, List.mem_append]
    rcases hw with hhd | htl
    · have hmem := teleportCircuit_wires s comm d hhd
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl | rfl
      · exact Or.inr (Or.inl (Or.inl rfl))
      · exact Or.inl rfl
      · exact Or.inr (Or.inr (Or.inl rfl))
    · have hmem := ih htl
      simp only [List.mem_cons, List.mem_append] at hmem
      rcases hmem with rfl | h1 | h2
      · exact Or.inl rfl
      · exact Or.inr (Or.inl (Or.inr h1))
      · exact Or.inr (Or.inr (Or.inr h2))

/-- Composition of pairwise wire swaps induced by a list of teleportation pairs. -/
def swapPairsEquiv : List (Wire × Wire) → (Wire ≃ Wire)
  | [] => Equiv.refl _
  | (s, d) :: rest => (Equiv.swap s d).trans (swapPairsEquiv rest)

private theorem flatMap_map_seq (a : InstrumentBranch) (B C : Instrument) :
    ((B.map fun b => a.seq b).flatMap fun ab => C.map fun c => ab.seq c) =
      (B.flatMap fun b => C.map fun c => b.seq c).map fun bc => a.seq bc := by
  induction B with
  | nil => rfl
  | cons b rest ih =>
    simp only [List.map_cons, List.flatMap_cons, List.map_append]
    rw [ih]
    congr 1
    rw [List.map_map]
    apply List.map_congr_left
    intro c _
    simp [InstrumentBranch.seq, List.append_assoc, LinearMap.comp_assoc]

private theorem instrument_seq_assoc (A B C : Instrument) :
    Instrument.seq (Instrument.seq A B) C = Instrument.seq A (Instrument.seq B C) := by
  induction A with
  | nil => rfl
  | cons a rest ih =>
    simp only [Instrument.seq, List.flatMap_cons, List.flatMap_append]
    rw [flatMap_map_seq]
    exact congrArg _ ih

private theorem distributedCircuit_run_nonempty (dc : DistributedCircuit) :
    ∃ b0, b0 ∈ dc.run := by
  induction dc with
  | done => exact ⟨_, List.mem_cons.mpr (Or.inl rfl)⟩
  | unitary _ _ ih =>
    obtain ⟨b, hb⟩ := ih
    exact ⟨_, List.mem_map.mpr ⟨b, hb, rfl⟩⟩
  | xMeasureReset _ _ _ ihf _ =>
    obtain ⟨b, hb⟩ := ihf
    exact ⟨_, List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨b, hb, rfl⟩))⟩
  | epr _ _ _ ih =>
    obtain ⟨br, hbr⟩ := ih
    exact ⟨_, List.mem_append.mpr (Or.inl (List.mem_append.mpr
      (Or.inl (List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨br, hbr, rfl⟩))))))⟩

/-- Exact Born-mass equivalence for register teleportation followed by any
instrument `J`: when `comm` and all destination wires are clean in `ψ` and all
wires `(comm :: pairs.map Prod.fst ++ pairs.map Prod.snd)` are distinct,
teleporting `pairs` yields the exact same filtered Born mass as running `J` on
`relabelState (swapPairsEquiv pairs) ψ`. -/
theorem teleportRegCircuit_run_seq_bornMass (comm : Wire) (pairs : List (Wire × Wire))
    (hnd : (comm :: (pairs.map Prod.fst ++ pairs.map Prod.snd)).Nodup)
    (ψ : State)
    (hcomm : ∀ st, ψ st ≠ 0 → st comm = false)
    (hdst : ∀ p ∈ pairs, ∀ st, ψ st ≠ 0 → st p.2 = false)
    (J : Instrument) (p q : InstrumentBranch → Bool)
    (hpq : ∀ b1 ∈ (teleportRegCircuit comm pairs).run, ∀ b2 ∈ J, p (b1.seq b2) = q b2) :
    Instrument.bornMass ((Instrument.seq (teleportRegCircuit comm pairs).run J).filter p) ψ =
      Instrument.bornMass (J.filter q) (relabelState (swapPairsEquiv pairs) ψ) := by
  induction pairs generalizing ψ p with
  | nil =>
    rw [bornMass_filter_seq _ J p q hpq ψ]
    simp [teleportRegCircuit, DistributedCircuit.run, swapPairsEquiv, relabelState_id]
  | cons hd rest ih =>
    rcases hd with ⟨s, d⟩
    simp only [List.map_cons, List.cons_append] at hnd
    obtain ⟨hcomm_not, htail⟩ := List.nodup_cons.mp hnd
    obtain ⟨hs_not, htail'⟩ := List.nodup_cons.mp htail
    obtain ⟨hA_nd, hB_nd, hAB⟩ := List.nodup_append.mp htail'
    obtain ⟨hd_notB, hB'⟩ := List.nodup_cons.mp hB_nd
    have hsa : s ≠ comm := by
      intro h; apply hcomm_not; rw [← h]
      exact List.mem_cons.mpr (Or.inl rfl)
    have hsb : s ≠ d := by
      intro h; apply hs_not; rw [h]
      exact List.mem_append.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))
    have hab : comm ≠ d := by
      intro h; apply hcomm_not; rw [h]
      exact List.mem_cons.mpr (Or.inr (List.mem_append.mpr
        (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))
    have hnd_rest : (comm :: (rest.map Prod.fst ++ rest.map Prod.snd)).Nodup := by
      refine List.nodup_cons.mpr ⟨?_, ?_⟩
      · intro hc
        apply hcomm_not
        simp only [List.mem_cons, List.mem_append] at hc ⊢
        rcases hc with h1 | h2
        · exact Or.inr (Or.inl h1)
        · exact Or.inr (Or.inr (Or.inr h2))
      · refine List.nodup_append.mpr ⟨hA_nd, hB', ?_⟩
        intro x hx y hy
        exact hAB x hx y (List.mem_cons.mpr (Or.inr hy))
    have hd_clean : ∀ st, ψ st ≠ 0 → st d = false :=
      hdst (s, d) (List.mem_cons.mpr (Or.inl rfl))
    obtain ⟨b0, hb0⟩ := distributedCircuit_run_nonempty (teleportCircuit s comm d)
    let q' : InstrumentBranch → Bool := fun b2' => p (b0.seq b2')
    have hpq_hd : ∀ b1 ∈ (teleportCircuit s comm d).run,
        ∀ b2' ∈ Instrument.seq (teleportRegCircuit comm rest).run J,
          p (b1.seq b2') = q' b2' := by
      intro b1 hb1 b2' hb2'
      simp only [Instrument.seq, List.mem_flatMap, List.mem_map] at hb2'
      obtain ⟨br, hbr, bj, hbj, rfl⟩ := hb2'
      have h1mem : b1.seq br ∈ (teleportRegCircuit comm ((s, d) :: rest)).run := by
        simp only [teleportRegCircuit, DistributedCircuit.run_seq, Instrument.seq,
          List.mem_flatMap, List.mem_map]
        exact ⟨b1, hb1, br, hbr, rfl⟩
      have h0mem : b0.seq br ∈ (teleportRegCircuit comm ((s, d) :: rest)).run := by
        simp only [teleportRegCircuit, DistributedCircuit.run_seq, Instrument.seq,
          List.mem_flatMap, List.mem_map]
        exact ⟨b0, hb0, br, hbr, rfl⟩
      have hseq1 : b1.seq (br.seq bj) = (b1.seq br).seq bj := by
        simp [InstrumentBranch.seq, List.append_assoc, LinearMap.comp_assoc]
      have hseq0 : b0.seq (br.seq bj) = (b0.seq br).seq bj := by
        simp [InstrumentBranch.seq, List.append_assoc, LinearMap.comp_assoc]
      change p (b1.seq (br.seq bj)) = p (b0.seq (br.seq bj))
      rw [hseq1, hseq0, hpq _ h1mem bj hbj, hpq _ h0mem bj hbj]
    have hpq_rest : ∀ br ∈ (teleportRegCircuit comm rest).run, ∀ bj ∈ J,
        q' (br.seq bj) = q bj := by
      intro br hbr bj hbj
      have h0mem : b0.seq br ∈ (teleportRegCircuit comm ((s, d) :: rest)).run := by
        simp only [teleportRegCircuit, DistributedCircuit.run_seq, Instrument.seq,
          List.mem_flatMap, List.mem_map]
        exact ⟨b0, hb0, br, hbr, rfl⟩
      have hseq0 : b0.seq (br.seq bj) = (b0.seq br).seq bj := by
        simp [InstrumentBranch.seq, List.append_assoc, LinearMap.comp_assoc]
      change p (b0.seq (br.seq bj)) = q bj
      rw [hseq0]
      exact hpq _ h0mem bj hbj
    have hcomm' : ∀ st, relabelState (Equiv.swap s d) ψ st ≠ 0 → st comm = false := by
      apply relabelState_clean (Equiv.swap s d) comm ψ
      intro st hst
      rw [Equiv.symm_swap, Equiv.swap_apply_of_ne_of_ne hsa.symm hab]
      exact hcomm st hst
    have hdst' : ∀ r ∈ rest, ∀ st, relabelState (Equiv.swap s d) ψ st ≠ 0 → st r.2 = false := by
      intro r hr
      apply relabelState_clean (Equiv.swap s d) r.2 ψ
      have hr_mem : r.2 ∈ rest.map Prod.snd := List.mem_map.mpr ⟨r, hr, rfl⟩
      have hrs : r.2 ≠ s := by
        intro h; apply hs_not; rw [← h]
        exact List.mem_append.mpr (Or.inr (List.mem_cons.mpr (Or.inr hr_mem)))
      have hrd : r.2 ≠ d := by
        intro h; apply hd_notB; rw [← h]
        exact hr_mem
      intro st hst
      rw [Equiv.symm_swap, Equiv.swap_apply_of_ne_of_ne hrs hrd]
      exact hdst r (List.mem_cons.mpr (Or.inr hr)) st hst
    simp only [teleportRegCircuit, DistributedCircuit.run_seq]
    rw [instrument_seq_assoc]
    rw [teleportCircuit_run_seq_bornMass s comm d hsa hsb hab ψ hcomm hd_clean
      (Instrument.seq (teleportRegCircuit comm rest).run J) p q' hpq_hd]
    rw [ih hnd_rest (relabelState (Equiv.swap s d) ψ) hcomm' hdst' q' hpq_rest]
    rw [relabelState_comp]
    rfl

end ShorECDLP.Distributed
