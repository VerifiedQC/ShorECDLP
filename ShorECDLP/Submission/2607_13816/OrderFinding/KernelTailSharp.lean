import ShorECDLP.Submission.«2607_13816».OrderFinding.KernelTail

/-!
# Sharper kernel tails (R17′, task B1.10f)

`research/notes/B1.10-o3b.md` §4. R14 (`KernelTail.lean`) bounds the phase kernel with Jordan's inequality
`|sin πδ| ≥ 2|δ|`, which gives the constant `1/4` in `|A|² ≤ 1/(4(Nδ)²)`. Near the peak the true constant is
`1/π²`. This file restates R14's chain with that constant:

* **(S)** `sq_le_sin_sq_mul_sharp`: `x² ≤ sin²x·(1 + x²)` on `(0, π/2]`, from Mathlib's `x ≤ tan x`
  (`Real.le_tan`). Equivalently `1/sin²x ≤ 1/x² + 1`.
* **(K′)** `normSq_geom_le_sharp`: for `0 < |δ| ≤ 1/2`,
  `|N⁻¹ Σ_{x<N} e(δ)^x|² ≤ 1/(π²(Nδ)²) + 1/N² = (1 + η)/(π²(Nδ)²)` with `η = π²δ²`
  (`normSq_geom_le_mul_sharp`). The bound holds on the whole range `|δ| ≤ 1/2`, so no split into near and far
  terms is needed: each term pays an additive `1/N²`, at most `1/N` per tail in total.
* **(K′)+(M)** `normSq_geom_tail_sharp`, `paperPhaseAmplitude_tail_sharp`: `≤ (1/β² + 1/γ²)/π² + 1/N²`.

The envelopes, with R14's hypotheses unchanged:

* **left** `leftTail_le_sharp`, `leftWindowMass_ge_sharp`: the left window keeps mass
  `≥ 1 − (4/π²)·1/(2H − 1) − 1/2^n`;
* **right** `rightTail_le_sharp`, `rightWindowMass_ge_sharp`: the right window keeps mass
  `≥ 1 − (4/π²)·rightTailBound (2^t) a − 1/2^(q+t)`.

So both of R14's failure terms are multiplied by `4/π² < 0.406`, up to the additive `2^-n` and `2^-(q+t)`.
-/

namespace ShorECDLP.Paper2607_13816
open ShorECDLP.Quantum.PhaseEstimation
open scoped BigOperators
noncomputable section

/-! ## (S) and (K′) -/

/-- (S): `x² ≤ sin²x · (1 + x²)` for `0 < x ≤ π/2`, i.e. `1/sin²x ≤ 1/x² + 1`. From `x ≤ tan x`:
`x cos x ≤ sin x`, so `x²(1 − sin²x) ≤ sin²x`. -/
theorem sq_le_sin_sq_mul_sharp (x : ℝ) (h0 : 0 < x) (h1 : x ≤ Real.pi / 2) :
    x^2 ≤ Real.sin x ^ 2 * (1 + x^2) := by
  rcases lt_or_eq_of_le h1 with h1 | h1
  · have ht := Real.le_tan h0.le h1
    have hc : 0 < Real.cos x := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], h1⟩
    rw [Real.tan_eq_sin_div_cos, le_div_iff₀ hc] at ht
    have hxc : 0 ≤ x * Real.cos x := by positivity
    have h2 : (x * Real.cos x)^2 ≤ Real.sin x ^ 2 := pow_le_pow_left₀ hxc ht 2
    have h3 := Real.sin_sq_add_cos_sq x
    nlinarith
  · rw [h1, Real.sin_pi_div_two]
    nlinarith

/-- (K′): the normalized geometric phase sum has squared modulus at most `1/(π²(Nδ)²) + 1/N²` when
`0 < |δ| ≤ 1/2`. R14's `normSq_geom_le` has `1/(4(Nδ)²)`. -/
theorem normSq_geom_le_sharp (N : ℕ) (hN : 0 < N) (δ : ℝ) (h0 : δ ≠ 0) (h1 : |δ| ≤ 1/2) :
    Complex.normSq (((N:ℂ)⁻¹) * ∑ x ∈ Finset.range N, eigenvalue δ ^ x) ≤
      1 / (Real.pi^2 * ((N:ℝ) * δ)^2) + 1 / (N:ℝ)^2 := by
  have hpi := Real.pi_pos
  have hδ : 0 < |δ| := abs_pos.mpr h0
  have hNR : (0:ℝ) < N := by exact_mod_cast hN
  have hx0 : 0 < Real.pi * |δ| := by positivity
  have hx1 : Real.pi * |δ| ≤ Real.pi / 2 := by nlinarith
  have hsq := sq_le_sin_sq_mul_sharp (Real.pi * |δ|) hx0 hx1
  have hsin2 : Real.sin (Real.pi * |δ|) ^ 2 = |Real.sin (Real.pi * δ)| ^ 2 := by
    rw [sq_abs]
    rcases abs_cases δ with ⟨h, _⟩ | ⟨h, _⟩
    · rw [h]
    · rw [h, mul_neg, Real.sin_neg, neg_sq]
  have hpd : (Real.pi * |δ|)^2 = Real.pi^2 * δ^2 := by rw [mul_pow, sq_abs]
  rw [hsin2, hpd] at hsq
  set s := |Real.sin (Real.pi * δ)| with hs
  have hs0 : 0 ≤ s := abs_nonneg _
  have hpd0 : 0 < Real.pi^2 * δ^2 := by positivity
  have hspos : 0 < s := by
    rcases lt_or_eq_of_le hs0 with h | h
    · exact h
    · rw [← h] at hsq; nlinarith
  have hden : ‖eigenvalue δ - 1‖ = 2 * s := by
    unfold eigenvalue
    rw [Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul, abs_two, hs]
    congr 3
    ring
  have hne : eigenvalue δ ≠ 1 := by
    intro h
    have h0' : ‖eigenvalue δ - 1‖ = 0 := by rw [h, sub_self, norm_zero]
    rw [hden] at h0'
    linarith
  have hnum : ‖eigenvalue δ ^ N - 1‖ ≤ 2 := by
    calc ‖eigenvalue δ ^ N - 1‖ ≤ ‖eigenvalue δ ^ N‖ + ‖(1:ℂ)‖ := norm_sub_le _ _
      _ = 2 := by rw [norm_pow, norm_eigenvalue, one_pow, norm_one]; norm_num
  have hsum : ‖∑ x ∈ Finset.range N, eigenvalue δ ^ x‖ ≤ 1 / s := by
    rw [geom_sum_eq hne N, norm_div, hden]
    rw [div_le_div_iff₀ (by linarith) hspos]
    nlinarith
  have hinv : (1 / s)^2 ≤ 1 / (Real.pi^2 * δ^2) + 1 := by
    rw [div_pow, one_pow, div_add_one (ne_of_gt hpd0), div_le_div_iff₀ (by positivity) hpd0]
    linarith
  rw [Complex.normSq_eq_norm_sq, norm_mul, norm_inv, Complex.norm_natCast]
  have hs1 : 0 ≤ ‖∑ x ∈ Finset.range N, eigenvalue δ ^ x‖ := norm_nonneg _
  calc ((N:ℝ)⁻¹ * ‖∑ x ∈ Finset.range N, eigenvalue δ ^ x‖)^2
      ≤ ((N:ℝ)⁻¹ * (1 / s))^2 := by
        apply pow_le_pow_left₀ (by positivity)
        exact mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = ((N:ℝ)⁻¹)^2 * (1 / s)^2 := by ring
    _ ≤ ((N:ℝ)⁻¹)^2 * (1 / (Real.pi^2 * δ^2) + 1) :=
        mul_le_mul_of_nonneg_left hinv (by positivity)
    _ = 1 / (Real.pi^2 * ((N:ℝ) * δ)^2) + 1 / (N:ℝ)^2 := by
        field_simp

/-- (K′) in multiplicative form: `(1 + η)/(π²(Nδ)²)` with `η = π²δ²`, which is tiny near the peak. -/
theorem normSq_geom_le_mul_sharp (N : ℕ) (hN : 0 < N) (δ : ℝ) (h0 : δ ≠ 0) (h1 : |δ| ≤ 1/2) :
    Complex.normSq (((N:ℂ)⁻¹) * ∑ x ∈ Finset.range N, eigenvalue δ ^ x) ≤
      (1 + Real.pi^2 * δ^2) / (Real.pi^2 * ((N:ℝ) * δ)^2) := by
  have h := normSq_geom_le_sharp N hN δ h0 h1
  have hpi := Real.pi_pos
  have hNR : (0:ℝ) < N := by exact_mod_cast hN
  have he : (1 + Real.pi^2 * δ^2) / (Real.pi^2 * ((N:ℝ) * δ)^2) =
      1 / (Real.pi^2 * ((N:ℝ) * δ)^2) + 1 / (N:ℝ)^2 := by
    field_simp
  rw [he]
  exact h

/-- (K′)+(M): an outcome whose offset from the peak is `β` one way round the circle and `γ` the other way has
kernel mass at most `(1/β² + 1/γ²)/π² + 1/N²`. R14's `normSq_geom_tail` has `(1/β² + 1/γ²)/4`. -/
theorem normSq_geom_tail_sharp (N : ℕ) (hN : 0 < N) (δ β γ : ℝ) (z : ℤ) (hβ : 0 < β) (hγ : 0 < γ)
    (hβγ : β + γ = N) (hδ : (N:ℝ) * δ = β + z * N) :
    Complex.normSq (((N:ℂ)⁻¹) * ∑ x ∈ Finset.range N, eigenvalue δ ^ x) ≤
      (1/β^2 + 1/γ^2) / Real.pi^2 + 1 / (N:ℝ)^2 := by
  have hNR : (0:ℝ) < N := by exact_mod_cast hN
  have hpi2 : 0 < Real.pi^2 := by positivity
  have hδ' : δ = β / N + z := by
    field_simp
    linarith
  have hb : 0 ≤ 1/β^2 := by positivity
  have hg : 0 ≤ 1/γ^2 := by positivity
  by_cases hle : β ≤ γ
  · have he : eigenvalue δ = eigenvalue (β / N) := by rw [hδ', eigenvalue_add_int]
    rw [he]
    have hK := normSq_geom_le_sharp N hN (β / N) (by positivity) (by
      rw [abs_of_pos (by positivity)]
      rw [div_le_iff₀ hNR]
      linarith)
    have hNb : (N:ℝ) * (β / N) = β := by field_simp
    rw [hNb] at hK
    have h1 : 1 / (Real.pi^2 * β^2) = (1/β^2) / Real.pi^2 := by ring
    have h2 : (1/β^2) / Real.pi^2 ≤ (1/β^2 + 1/γ^2) / Real.pi^2 :=
      div_le_div_of_nonneg_right (by linarith) hpi2.le
    rw [h1] at hK
    linarith
  · have he : eigenvalue δ = eigenvalue (-(γ / N)) := by
      have hg : γ / N = 1 - β / N := by
        field_simp
        linarith
      have h2 : δ = -(γ / N) + ((z + 1 : ℤ) : ℝ) := by
        rw [hδ', hg]
        push_cast
        ring
      rw [h2, eigenvalue_add_int]
    rw [he]
    have hK := normSq_geom_le_sharp N hN (-(γ / N)) (by
      have : 0 < γ / N := by positivity
      linarith) (by
      rw [abs_neg, abs_of_pos (by positivity)]
      rw [div_le_iff₀ hNR]
      linarith)
    have hNg : ((N:ℝ) * -(γ / N))^2 = γ^2 := by field_simp
    rw [hNg] at hK
    have h1 : 1 / (Real.pi^2 * γ^2) = (1/γ^2) / Real.pi^2 := by ring
    have h2 : (1/γ^2) / Real.pi^2 ≤ (1/β^2 + 1/γ^2) / Real.pi^2 :=
      div_le_div_of_nonneg_right (by linarith) hpi2.le
    rw [h1] at hK
    linarith

/-- (K′)+(M) for the paper's phase amplitude: the bin offset is `2^m θ − y`. -/
theorem paperPhaseAmplitude_tail_sharp (m : ℕ) (θ : ℝ) (y : ℕ) (β γ : ℝ) (z : ℤ) (hβ : 0 < β) (hγ : 0 < γ)
    (hβγ : β + γ = ((2^m:ℕ):ℝ)) (hpos : ((2^m:ℕ):ℝ) * θ - y = β + z * ((2^m:ℕ):ℝ)) :
    Complex.normSq (paperPhaseAmplitude m θ y) ≤ (1/β^2 + 1/γ^2) / Real.pi^2 + 1 / (((2^m:ℕ):ℝ))^2 := by
  unfold paperPhaseAmplitude
  have hN : 0 < 2^m := by positivity
  apply normSq_geom_tail_sharp (2^m) hN _ β γ z hβ hγ hβγ
  have hNR : ((2^m:ℕ):ℝ) ≠ 0 := by positivity
  rw [mul_sub, mul_div_cancel₀ _ hNR]
  exact hpos

/-! ## The left envelope -/

/-- The left envelope, sharp. If `2^n θ = U + f` with `0 ≤ f < 1`, then outside the `2H` outcomes `U+1−H, …, U+H`
the kernel mass is at most `(4/π²)·1/(2H − 1) + 1/2^n`. Same hypotheses as R14's `leftTail_le`. -/
theorem leftTail_le_sharp (n U H : ℕ) (θ : ℝ) (hU : (U:ℝ) ≤ ((2^n:ℕ):ℝ) * θ)
    (hU' : ((2^n:ℕ):ℝ) * θ < U + 1) (hH : 1 ≤ H) (hHU : H ≤ U + 1) (hUN : U + H < 2^n) :
    ∑ x ∈ (Finset.univ : Finset (Fin (2^n))).filter (fun x => ¬ (U + 1 ≤ x.val + H ∧ x.val ≤ U + H)),
      Complex.normSq (paperPhaseAmplitude n θ x.val) ≤
        4 / Real.pi^2 * (1 / (2*(H:ℝ) - 1)) + 1 / (2:ℝ)^n := by
  classical
  have hNpos : 0 < 2^n := by positivity
  have hNR : ((2^n:ℕ):ℝ) = (2:ℝ)^n := by push_cast; rfl
  have hpi2 : 0 < Real.pi^2 := by positivity
  set f : ℝ := ((2^n:ℕ):ℝ) * θ - U with hf
  have hf0 : 0 ≤ f := by rw [hf]; linarith
  have hf1 : f < 1 := by rw [hf]; linarith
  have hHR : (1:ℝ) ≤ H := by exact_mod_cast hH
  let u : Fin (2^n) := ⟨U, by omega⟩
  let F : Fin (2^n) → ℝ := fun x => Complex.normSq (paperPhaseAmplitude n θ x.val)
  let P : Fin (2^n) → Prop := fun x => ¬ (U + 1 ≤ x.val + H ∧ x.val ≤ U + H)
  let C : ℕ → Prop := fun j => H + 1 ≤ j ∧ j ≤ 2^n - H
  let Bd : ℕ → ℝ := fun j =>
    (1 / (((2^n:ℕ):ℝ) - j + f)^2 + 1 / ((j:ℝ) - f)^2) / Real.pi^2 + 1 / (((2^n:ℕ):ℝ))^2
  have hBd : ∀ j, 0 ≤ Bd j := fun j => by dsimp only [Bd]; positivity
  -- Step A: re-index the outcomes as x = U + j mod 2^n.
  have hA : ∑ x ∈ (Finset.univ : Finset (Fin (2^n))).filter P, F x =
      ∑ j : Fin (2^n), if P (u + j) then F (u + j) else 0 := by
    rw [Finset.sum_filter]
    exact (Equiv.sum_comp (Equiv.addLeft u) (fun x => if P x then F x else 0)).symm
  -- Step B: each failing outcome is at offset j ∈ [H+1, 2^n − H], and (K′)+(M) bounds it.
  have hB : ∀ j : Fin (2^n), (if P (u + j) then F (u + j) else 0) ≤ if C j.val then Bd j.val else 0 := by
    intro j
    have hval : (u + j).val = (U + j.val) % 2^n := by rw [Fin.val_add]
    by_cases hP : P (u + j)
    · rw [if_pos hP]
      have hj := j.isLt
      have hC : C j.val := by
        dsimp only [C]
        dsimp only [P] at hP
        rw [hval] at hP
        constructor
        · by_contra hlt
          apply hP
          rw [Nat.mod_eq_of_lt (by omega)]
          omega
        · by_contra hlt
          apply hP
          have h2 : (U + j.val) % 2^n = U + j.val - 2^n := by
            rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
          rw [h2]
          omega
      rw [if_pos hC]
      dsimp only [C] at hC
      have hjR : ((H:ℝ) + 1) ≤ (j.val:ℝ) := by exact_mod_cast hC.1
      have hjR' : (j.val:ℝ) + H ≤ ((2^n:ℕ):ℝ) := by
        have : j.val + H ≤ 2^n := by omega
        exact_mod_cast this
      have hdm := Nat.mod_add_div (U + j.val) (2^n)
      have hdmR : (((U + j.val) % 2^n : ℕ) : ℝ) + ((2^n:ℕ):ℝ) * (((U + j.val) / 2^n : ℕ) : ℝ) =
          (U:ℝ) + j.val := by exact_mod_cast hdm
      dsimp only [F, Bd]
      rw [hval]
      apply paperPhaseAmplitude_tail_sharp n θ _ (((2^n:ℕ):ℝ) - j.val + f) ((j.val:ℝ) - f)
        ((((U + j.val) / 2^n : ℕ) : ℤ) - 1)
      · linarith
      · linarith
      · ring
      · rw [Int.cast_sub, Int.cast_natCast, Int.cast_one]
        linear_combination (-1:ℝ) * hdmR - hf
    · rw [if_neg hP]
      split
      · exact hBd _
      · exact le_refl _
  -- Step C: the bound is a sum over the run [H+1, 2^n − H].
  have hC : ∑ j : Fin (2^n), (if C j.val then Bd j.val else 0) =
      ∑ j ∈ Finset.Ico (H+1) (2^n - H + 1), Bd j := by
    rw [Fin.sum_univ_eq_sum_range (fun j => if C j then Bd j else 0) (2^n), ← Finset.sum_filter]
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext j
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico, C]
    omega
  -- Step D: the run's two tails telescope.
  have hL1 : ∑ j ∈ Finset.Ico (H+1) (2^n - H + 1), 1 / ((j:ℝ) - f)^2 ≤ 1 / ((H:ℝ) + 1/2 - f) := by
    have he : ∀ j ∈ Finset.Ico (H+1) (2^n - H + 1),
        1 / ((j:ℝ) - f)^2 = 1 / (((H:ℝ) + 1 - f) + ((j:ℝ) - ((H + 1 : ℕ):ℝ)))^2 := by
      intro j _; push_cast; ring_nf
    rw [Finset.sum_congr rfl he, sum_Ico_inv_sq_shift]
    have h := sum_range_inv_sq_le ((H:ℝ) + 1 - f) (by linarith) (2^n - H + 1 - (H + 1))
    have he2 : (H:ℝ) + 1 - f - 1/2 = (H:ℝ) + 1/2 - f := by ring
    rw [he2] at h
    exact h
  have hL2 : ∑ j ∈ Finset.Ico (H+1) (2^n - H + 1), 1 / (((2^n:ℕ):ℝ) - j + f)^2 ≤
      1 / ((H:ℝ) - 1/2 + f) := by
    have hcast : (((2^n - H + 1 : ℕ)) : ℝ) = ((2^n:ℕ):ℝ) - H + 1 := by
      have : 2^n - H + 1 + H = 2^n + 1 := by omega
      have hR : (((2^n - H + 1 : ℕ)) : ℝ) + H = ((2^n:ℕ):ℝ) + 1 := by exact_mod_cast this
      linarith
    have he : ∀ j ∈ Finset.Ico (H+1) (2^n - H + 1),
        1 / (((2^n:ℕ):ℝ) - j + f)^2 = 1 / (((H:ℝ) + f) + (((2^n - H + 1 : ℕ):ℝ) - 1 - j))^2 := by
      intro j _; rw [hcast]; ring_nf
    rw [Finset.sum_congr rfl he, sum_Ico_inv_sq_reflect _ _ (by omega)]
    have h := sum_range_inv_sq_le ((H:ℝ) + f) (by linarith) (2^n - H + 1 - (H + 1))
    have he2 : (H:ℝ) + f - 1/2 = (H:ℝ) - 1/2 + f := by ring
    rw [he2] at h
    exact h
  -- Step E: the additive terms, one per failing outcome, sum to at most 1/2^n.
  have hsum : ∑ j ∈ Finset.Ico (H+1) (2^n - H + 1), Bd j =
      (∑ j ∈ Finset.Ico (H+1) (2^n - H + 1), 1 / (((2^n:ℕ):ℝ) - j + f)^2 +
        ∑ j ∈ Finset.Ico (H+1) (2^n - H + 1), 1 / ((j:ℝ) - f)^2) / Real.pi^2 +
      ((2^n - H + 1 - (H + 1) : ℕ) : ℝ) * (1 / (((2^n:ℕ):ℝ))^2) := by
    dsimp only [Bd]
    rw [Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const,
      Nat.card_Ico, nsmul_eq_mul]
  have hcnt : ((2^n - H + 1 - (H + 1) : ℕ) : ℝ) * (1 / (((2^n:ℕ):ℝ))^2) ≤ 1 / (2:ℝ)^n := by
    have hle : ((2^n - H + 1 - (H + 1) : ℕ) : ℝ) ≤ ((2^n:ℕ):ℝ) := by
      exact_mod_cast (by omega : 2^n - H + 1 - (H + 1) ≤ 2^n)
    rw [hNR] at hle ⊢
    have h2 : (0:ℝ) < (2:ℝ)^n := by positivity
    calc ((2^n - H + 1 - (H + 1) : ℕ) : ℝ) * (1 / ((2:ℝ)^n)^2)
        ≤ (2:ℝ)^n * (1 / ((2:ℝ)^n)^2) := mul_le_mul_of_nonneg_right hle (by positivity)
      _ = 1 / (2:ℝ)^n := by field_simp
  have h1 : 1 / ((H:ℝ) + 1/2 - f) ≤ 1 / ((H:ℝ) - 1/2) :=
    one_div_le_one_div_of_le (by linarith) (by linarith)
  have h2 : 1 / ((H:ℝ) - 1/2 + f) ≤ 1 / ((H:ℝ) - 1/2) :=
    one_div_le_one_div_of_le (by linarith) (by linarith)
  have hfin : (1 / ((H:ℝ) - 1/2) + 1 / ((H:ℝ) - 1/2)) / Real.pi^2 = 4 / Real.pi^2 * (1 / (2*(H:ℝ) - 1)) := by
    have : (H:ℝ) - 1/2 ≠ 0 := by linarith
    have : 2*(H:ℝ) - 1 ≠ 0 := by linarith
    field_simp
    ring
  have hD : (∑ j ∈ Finset.Ico (H+1) (2^n - H + 1), 1 / (((2^n:ℕ):ℝ) - j + f)^2 +
        ∑ j ∈ Finset.Ico (H+1) (2^n - H + 1), 1 / ((j:ℝ) - f)^2) / Real.pi^2 ≤
      (1 / ((H:ℝ) - 1/2) + 1 / ((H:ℝ) - 1/2)) / Real.pi^2 :=
    div_le_div_of_nonneg_right (by linarith) hpi2.le
  calc ∑ x ∈ (Finset.univ : Finset (Fin (2^n))).filter (fun x => ¬ (U + 1 ≤ x.val + H ∧ x.val ≤ U + H)),
        Complex.normSq (paperPhaseAmplitude n θ x.val)
      = ∑ j : Fin (2^n), if P (u + j) then F (u + j) else 0 := hA
    _ ≤ ∑ j : Fin (2^n), if C j.val then Bd j.val else 0 := Finset.sum_le_sum (fun j _ => hB j)
    _ = ∑ j ∈ Finset.Ico (H+1) (2^n - H + 1), Bd j := hC
    _ ≤ 4 / Real.pi^2 * (1 / (2*(H:ℝ) - 1)) + 1 / (2:ℝ)^n := by
        rw [hsum, ← hfin]
        linarith

/-- The sharp left envelope on the A3 left window: for `1 ≤ k < r`, `1 ≤ H` and `2rH < 2^n`, the outcomes
outside `leftWindow r n H k` carry kernel mass at most `(4/π²)·1/(2H − 1) + 1/2^n`. -/
theorem leftWindow_tail_le_sharp (r n H k : ℕ) (hk0 : 0 < k) (hkr : k < r) (hH : 1 ≤ H) (hHn : 2*r*H < 2^n) :
    ∑ x ∈ (Finset.univ : Finset (Fin (2^n))).filter (fun x => x ∉ leftWindow r n H k),
      Complex.normSq (paperPhaseAmplitude n ((k:ℝ)/r) x.val) ≤
        4 / Real.pi^2 * (1 / (2*(H:ℝ) - 1)) + 1 / (2:ℝ)^n := by
  have hr : 0 < r := by omega
  have hrR : (0:ℝ) < r := by exact_mod_cast hr
  have h1 : r * (2^n*k/r) ≤ 2^n*k := Nat.mul_div_le _ _
  have h2 : 2^n*k < r * (2^n*k/r + 1) := Nat.lt_mul_div_succ _ hr
  have hU : ((2^n*k/r : ℕ):ℝ) ≤ ((2^n:ℕ):ℝ) * ((k:ℝ)/r) := by
    rw [← mul_div_assoc, le_div_iff₀ hrR]
    have : (2^n*k/r) * r ≤ 2^n*k := by rw [Nat.mul_comm (2^n*k/r) r]; exact h1
    exact_mod_cast this
  have hU' : ((2^n:ℕ):ℝ) * ((k:ℝ)/r) < ((2^n*k/r : ℕ):ℝ) + 1 := by
    rw [← mul_div_assoc, div_lt_iff₀ hrR]
    have : 2^n*k < (2^n*k/r + 1) * r := by rw [Nat.mul_comm (2^n*k/r + 1) r]; exact h2
    exact_mod_cast this
  have hk1 : 2^n ≤ 2^n * k := Nat.le_mul_of_pos_right _ hk0
  have hHU : H ≤ 2^n*k/r + 1 := by
    have : 2 * H ≤ 2^n*k/r := by
      apply (Nat.le_div_iff_mul_le hr).mpr
      nlinarith
    omega
  have hUN : 2^n*k/r + H < 2^n := by
    have hk2 : 2^n * (k + 1) ≤ 2^n * r := Nat.mul_le_mul_left _ hkr
    have : r * (2^n*k/r + 2*H) < r * 2^n := by nlinarith
    have := Nat.lt_of_mul_lt_mul_left this
    omega
  have hfilt : (Finset.univ : Finset (Fin (2^n))).filter (fun x => x ∉ leftWindow r n H k) =
      (Finset.univ : Finset (Fin (2^n))).filter
        (fun x => ¬ (2^n*k/r + 1 ≤ x.val + H ∧ x.val ≤ 2^n*k/r + H)) := by
    ext x
    simp [leftWindow]
  rw [hfilt]
  exact leftTail_le_sharp n (2^n*k/r) H _ hU hU' hH hHU hUN

/-- The left window keeps mass at least `1 − (4/π²)·1/(2H − 1) − 1/2^n`, uniformly in `1 ≤ k < r`. -/
theorem leftWindowMass_ge_sharp (r n H k : ℕ) (hk0 : 0 < k) (hkr : k < r) (hH : 1 ≤ H) (hHn : 2*r*H < 2^n) :
    1 - 4 / Real.pi^2 * (1 / (2*(H:ℝ) - 1)) - 1 / (2:ℝ)^n ≤ leftWindowMass r n H k := by
  classical
  have htot := paperPhaseAmplitude_totalMass ((k:ℝ)/r) n
  have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin (2^n)))
    (fun x => x ∈ leftWindow r n H k) (fun x => Complex.normSq (paperPhaseAmplitude n ((k:ℝ)/r) x.val))
  have hfilt : (Finset.univ : Finset (Fin (2^n))).filter (fun x => x ∈ leftWindow r n H k) =
      leftWindow r n H k := by
    ext x; simp
  rw [hfilt, htot] at hsplit
  have ht := leftWindow_tail_le_sharp r n H k hk0 hkr hH hHn
  unfold leftWindowMass
  linarith

/-! ## The right envelope -/

/-- The right envelope, sharp. If `2^(q+t) θ = 2^t·Y + a − 1/2` with `0 ≤ a < 2^t`, then the outcomes whose
declared word `y / 2^t` is not `Y mod 2^q` carry kernel mass at most `(4/π²)·rightTailBound (2^t) a + 1/2^(q+t)`.
Same hypotheses as R14's `rightTail_le`. -/
theorem rightTail_le_sharp (q t Y : ℕ) (θ a : ℝ) (ha0 : 0 ≤ a) (haS : a < (2:ℝ)^t)
    (hθ : ((2^(q+t):ℕ):ℝ) * θ = ((2^t:ℕ):ℝ) * Y + a - 1/2) :
    ∑ y ∈ (Finset.univ : Finset (Fin (2^(q+t)))).filter (fun y => ¬ (y.val / 2^t = Y % 2^q)),
      Complex.normSq (paperPhaseAmplitude (q+t) θ y.val) ≤
        4 / Real.pi^2 * rightTailBound (2^t) a + 1 / (2:ℝ)^(q+t) := by
  classical
  have hS : 0 < 2^t := by positivity
  have hQ : 0 < 2^q := by positivity
  have hNS : 2^(q+t) = 2^t * 2^q := by rw [pow_add, Nat.mul_comm]
  have hSR : ((2^t:ℕ):ℝ) = (2:ℝ)^t := by push_cast; rfl
  have hNR : ((2^(q+t):ℕ):ℝ) = (2:ℝ)^(q+t) := by push_cast; rfl
  have hpi2 : 0 < Real.pi^2 := by positivity
  have hY' : Y % 2^q < 2^q := Nat.mod_lt _ hQ
  have hSY : 2^t * (Y % 2^q) + 2^t ≤ 2^(q+t) := by
    rw [hNS, ← Nat.mul_succ]
    exact Nat.mul_le_mul_left _ hY'
  let u : Fin (2^(q+t)) := ⟨2^t * (Y % 2^q), by omega⟩
  let F : Fin (2^(q+t)) → ℝ := fun y => Complex.normSq (paperPhaseAmplitude (q+t) θ y.val)
  let P : Fin (2^(q+t)) → Prop := fun y => ¬ (y.val / 2^t = Y % 2^q)
  let C : ℕ → Prop := fun j => 2^t ≤ j ∧ j < 2^(q+t)
  let Bd : ℕ → ℝ := fun j =>
    (1 / (((2^(q+t):ℕ):ℝ) - j + a - 1/2)^2 + 1 / ((j:ℝ) - a + 1/2)^2) / Real.pi^2 +
      1 / (((2^(q+t):ℕ):ℝ))^2
  have hBd : ∀ j, 0 ≤ Bd j := fun j => by dsimp only [Bd]; positivity
  have hA : ∑ y ∈ (Finset.univ : Finset (Fin (2^(q+t)))).filter P, F y =
      ∑ j : Fin (2^(q+t)), if P (u + j) then F (u + j) else 0 := by
    rw [Finset.sum_filter]
    exact (Equiv.sum_comp (Equiv.addLeft u) (fun y => if P y then F y else 0)).symm
  have hB : ∀ j : Fin (2^(q+t)), (if P (u + j) then F (u + j) else 0) ≤
      if C j.val then Bd j.val else 0 := by
    intro j
    have hval : (u + j).val = (2^t * (Y % 2^q) + j.val) % 2^(q+t) := by rw [Fin.val_add]
    have hj := j.isLt
    by_cases hP : P (u + j)
    · rw [if_pos hP]
      have hC : C j.val := by
        refine ⟨?_, hj⟩
        by_contra hlt
        apply hP
        rw [hval, Nat.mod_eq_of_lt (by omega)]
        rw [Nat.mul_comm, Nat.add_comm, Nat.add_mul_div_right _ _ hS, Nat.div_eq_of_lt (by omega),
          Nat.zero_add]
      rw [if_pos hC]
      have hjS : ((2^t:ℕ):ℝ) ≤ (j.val:ℝ) := by exact_mod_cast hC.1
      have hjN : (j.val:ℝ) + 1 ≤ ((2^(q+t):ℕ):ℝ) := by exact_mod_cast hC.2
      have hdm := Nat.mod_add_div (2^t * (Y % 2^q) + j.val) (2^(q+t))
      have hdmR : (((2^t * (Y % 2^q) + j.val) % 2^(q+t) : ℕ) : ℝ) +
          ((2^(q+t):ℕ):ℝ) * (((2^t * (Y % 2^q) + j.val) / 2^(q+t) : ℕ) : ℝ) =
          ((2^t:ℕ):ℝ) * ((Y % 2^q : ℕ):ℝ) + j.val := by exact_mod_cast hdm
      have hdY := Nat.mod_add_div Y (2^q)
      have hdYR : ((2^t:ℕ):ℝ) * ((Y % 2^q : ℕ):ℝ) + ((2^(q+t):ℕ):ℝ) * ((Y / 2^q : ℕ):ℝ) =
          ((2^t:ℕ):ℝ) * Y := by
        have : 2^t * (Y % 2^q) + 2^(q+t) * (Y / 2^q) = 2^t * Y := by
          rw [hNS, Nat.mul_assoc, ← Nat.mul_add, hdY]
        exact_mod_cast this
      dsimp only [F, Bd]
      rw [hval]
      apply paperPhaseAmplitude_tail_sharp (q+t) θ _ (((2^(q+t):ℕ):ℝ) - j.val + a - 1/2)
        ((j.val:ℝ) - a + 1/2)
        ((Y / 2^q : ℕ) + ((2^t * (Y % 2^q) + j.val) / 2^(q+t) : ℕ) - 1)
      · linarith
      · rw [hSR] at hjS; linarith
      · ring
      · rw [Int.cast_sub, Int.cast_add, Int.cast_natCast, Int.cast_natCast, Int.cast_one]
        linear_combination hθ - hdmR - hdYR
    · rw [if_neg hP]
      split
      · exact hBd _
      · exact le_refl _
  have hC : ∑ j : Fin (2^(q+t)), (if C j.val then Bd j.val else 0) =
      ∑ j ∈ Finset.Ico (2^t : ℕ) (2^(q+t) : ℕ), Bd j := by
    rw [Fin.sum_univ_eq_sum_range (fun j => if C j then Bd j else 0) (2^(q+t)), ← Finset.sum_filter]
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext j
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico, C]
    omega
  have hSN : 2^t ≤ 2^(q+t) := by omega
  have hR1 : ∑ j ∈ Finset.Ico (2^t : ℕ) (2^(q+t) : ℕ), 1 / ((j:ℝ) - a + 1/2)^2 ≤
      1 / ((2:ℝ)^t - a + 1/2)^2 + 1 / ((2:ℝ)^t - a + 1) := by
    have he : ∀ j ∈ Finset.Ico (2^t : ℕ) (2^(q+t) : ℕ),
        1 / ((j:ℝ) - a + 1/2)^2 = 1 / (((2:ℝ)^t - a + 1/2) + ((j:ℝ) - ((2^t : ℕ):ℝ)))^2 := by
      intro j _; rw [hSR]; ring_nf
    rw [Finset.sum_congr rfl he, sum_Ico_inv_sq_shift]
    have h := sum_range_inv_sq_le' ((2:ℝ)^t - a + 1/2) (by linarith) (2^(q+t) - 2^t)
    have he2 : (2:ℝ)^t - a + 1/2 + 1/2 = (2:ℝ)^t - a + 1 := by ring
    rw [he2] at h
    exact h
  have hR2 : ∑ j ∈ Finset.Ico (2^t : ℕ) (2^(q+t) : ℕ), 1 / (((2^(q+t):ℕ):ℝ) - j + a - 1/2)^2 ≤
      1 / (a + 1/2)^2 + 1 / (a + 1) := by
    have he : ∀ j ∈ Finset.Ico (2^t : ℕ) (2^(q+t) : ℕ),
        1 / (((2^(q+t):ℕ):ℝ) - j + a - 1/2)^2 = 1 / ((a + 1/2) + (((2^(q+t) : ℕ):ℝ) - 1 - j))^2 := by
      intro j _; ring_nf
    rw [Finset.sum_congr rfl he, sum_Ico_inv_sq_reflect _ _ hSN]
    have h := sum_range_inv_sq_le' (a + 1/2) (by linarith) (2^(q+t) - 2^t)
    have he2 : a + 1/2 + 1/2 = a + 1 := by ring
    rw [he2] at h
    exact h
  have hsum : ∑ j ∈ Finset.Ico (2^t : ℕ) (2^(q+t) : ℕ), Bd j =
      (∑ j ∈ Finset.Ico (2^t : ℕ) (2^(q+t) : ℕ), 1 / (((2^(q+t):ℕ):ℝ) - j + a - 1/2)^2 +
        ∑ j ∈ Finset.Ico (2^t : ℕ) (2^(q+t) : ℕ), 1 / ((j:ℝ) - a + 1/2)^2) / Real.pi^2 +
      ((2^(q+t) - 2^t : ℕ) : ℝ) * (1 / (((2^(q+t):ℕ):ℝ))^2) := by
    dsimp only [Bd]
    rw [Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const,
      Nat.card_Ico, nsmul_eq_mul]
  have hcnt : ((2^(q+t) - 2^t : ℕ) : ℝ) * (1 / (((2^(q+t):ℕ):ℝ))^2) ≤ 1 / (2:ℝ)^(q+t) := by
    have hle : ((2^(q+t) - 2^t : ℕ) : ℝ) ≤ ((2^(q+t):ℕ):ℝ) := by
      exact_mod_cast (Nat.sub_le (2^(q+t)) (2^t))
    rw [hNR] at hle ⊢
    have h2 : (0:ℝ) < (2:ℝ)^(q+t) := by positivity
    calc ((2^(q+t) - 2^t : ℕ) : ℝ) * (1 / ((2:ℝ)^(q+t))^2)
        ≤ (2:ℝ)^(q+t) * (1 / ((2:ℝ)^(q+t))^2) := mul_le_mul_of_nonneg_right hle (by positivity)
      _ = 1 / (2:ℝ)^(q+t) := by field_simp
  have hfin : (1 / (a + 1/2)^2 + 1 / (a + 1) + (1 / ((2:ℝ)^t - a + 1/2)^2 + 1 / ((2:ℝ)^t - a + 1))) /
      Real.pi^2 = 4 / Real.pi^2 * rightTailBound (2^t) a := by
    unfold rightTailBound
    field_simp
    ring
  have hD : (∑ j ∈ Finset.Ico (2^t : ℕ) (2^(q+t) : ℕ), 1 / (((2^(q+t):ℕ):ℝ) - j + a - 1/2)^2 +
        ∑ j ∈ Finset.Ico (2^t : ℕ) (2^(q+t) : ℕ), 1 / ((j:ℝ) - a + 1/2)^2) / Real.pi^2 ≤
      (1 / (a + 1/2)^2 + 1 / (a + 1) + (1 / ((2:ℝ)^t - a + 1/2)^2 + 1 / ((2:ℝ)^t - a + 1))) /
        Real.pi^2 :=
    div_le_div_of_nonneg_right (by linarith) hpi2.le
  calc ∑ y ∈ (Finset.univ : Finset (Fin (2^(q+t)))).filter (fun y => ¬ (y.val / 2^t = Y % 2^q)),
        Complex.normSq (paperPhaseAmplitude (q+t) θ y.val)
      = ∑ j : Fin (2^(q+t)), if P (u + j) then F (u + j) else 0 := hA
    _ ≤ ∑ j : Fin (2^(q+t)), if C j.val then Bd j.val else 0 := Finset.sum_le_sum (fun j _ => hB j)
    _ = ∑ j ∈ Finset.Ico (2^t : ℕ) (2^(q+t) : ℕ), Bd j := hC
    _ ≤ 4 / Real.pi^2 * rightTailBound (2^t) a + 1 / (2:ℝ)^(q+t) := by
        rw [hsum, ← hfin]
        linarith

/-- The sharp right envelope on the A3 right window, under the half-bin offset. -/
theorem rightWindow_tail_le_sharp (r q t l : ℕ) (hr : 0 < r) :
    ∑ y ∈ (Finset.univ : Finset (Fin (2^(q+t)))).filter (fun y => y ∉ rightWindow r q t l),
      Complex.normSq (paperPhaseAmplitude (q+t) ((l:ℝ)/r + halfBinOffset (q+t) t) y.val) ≤
        4 / Real.pi^2 * rightTailBound (2^t) (rightBinPosition r q t l) + 1 / (2:ℝ)^(q+t) := by
  have hfilt : (Finset.univ : Finset (Fin (2^(q+t)))).filter (fun y => y ∉ rightWindow r q t l) =
      (Finset.univ : Finset (Fin (2^(q+t)))).filter
        (fun y => ¬ (y.val / 2^t = (2*2^q*l + r)/(2*r) % 2^q)) := by
    ext y
    simp [rightWindow, a3RightWord]
  rw [hfilt]
  exact rightTail_le_sharp q t _ _ _ (rightBinPosition_nonneg r q t l) (rightBinPosition_lt r q t l hr)
    (rightPeak_eq r q t l hr)

/-- The right window keeps mass at least `1 − (4/π²)·rightTailBound (2^t) a − 1/2^(q+t)`, under the half-bin
offset. -/
theorem rightWindowMass_ge_sharp (r q t l : ℕ) (hr : 0 < r) :
    1 - 4 / Real.pi^2 * rightTailBound (2^t) (rightBinPosition r q t l) - 1 / (2:ℝ)^(q+t) ≤
      rightWindowMass r q t l (halfBinOffset (q+t) t) := by
  classical
  have htot := paperPhaseAmplitude_totalMass ((l:ℝ)/r + halfBinOffset (q+t) t) (q+t)
  have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin (2^(q+t))))
    (fun y => y ∈ rightWindow r q t l)
    (fun y => Complex.normSq (paperPhaseAmplitude (q+t) ((l:ℝ)/r + halfBinOffset (q+t) t) y.val))
  have hfilt : (Finset.univ : Finset (Fin (2^(q+t)))).filter (fun y => y ∈ rightWindow r q t l) =
      rightWindow r q t l := by
    ext y; simp
  rw [hfilt, htot] at hsplit
  have ht := rightWindow_tail_le_sharp r q t l hr
  unfold rightWindowMass
  linarith

end
end ShorECDLP.Paper2607_13816
