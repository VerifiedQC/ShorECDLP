import ShorECDLP.Submission.«2607_13816».OrderFinding.OffsetPair

/-!
# Kernel tails and the two envelopes of the A3 success bound (A3.2a)

`research/notes/A3-design.md` §5.2–§5.3. For `N = 2^m` the phase kernel `|A_m(θ, y)|²` is
`sin²(πD)/(N² sin²(πD/N))` with `D = Nθ − y`. Three elementary lemmas bound its tails:

* **(K)** `normSq_geom_le`: for `0 < |δ| ≤ 1/2`, `|N⁻¹ Σ_{x<N} e(δ)^x|² ≤ 1/(4(Nδ)²)`, by the geometric sum and
  Jordan's inequality `|sin x| ≥ 2|x|/π`.
* **(K)+(M)** `paperPhaseAmplitude_tail`: if `Nθ − y ≡ β (mod N)` with `β, γ > 0` and `β + γ = N`, then
  `|A_m(θ, y)|² ≤ (1/β² + 1/γ²)/4`. The two distances are the ways around the circle; the bound charges the
  outcome to both, so no split point is needed.
* **(T)** `sum_range_inv_sq_le`: `Σ_{i<L} 1/(c+i)² ≤ 1/(c − 1/2)` for `c > 1/2`, and
  `sum_range_inv_sq_le'`: `≤ 1/c² + 1/(c + 1/2)` for `c > 0`, by `(c+i)² ≥ (c+i−1/2)(c+i+1/2)` and telescoping.

The envelopes:

* **left** `leftWindowMass_ge`: for `1 ≤ k < r`, `1 ≤ H` and `2rH < 2^n`, the left window keeps mass
  `≥ 1 − 1/(2H − 1)`;
* **right** `rightWindowMass_ge`: under the half-bin offset `halfBinOffset (q+t) t`, the right window of `l` keeps
  mass `≥ 1 − rightTailBound (2^t) a`, where `a = 2^t·o/(2r)` and `o = (2·2^q·l + r) mod 2r` is the position of the
  true phase inside its coarse bin.
-/

namespace ShorECDLP.Paper2607_13816
open ShorECDLP.Quantum.PhaseEstimation
open scoped BigOperators
noncomputable section

/-! ## (K) and (M) -/

theorem eigenvalue_add_int (δ : ℝ) (z : ℤ) : eigenvalue (δ + z) = eigenvalue δ := by
  unfold eigenvalue
  rw [Complex.exp_eq_exp_iff_exists_int]
  exact ⟨z, by push_cast; ring⟩

theorem norm_eigenvalue (δ : ℝ) : ‖eigenvalue δ‖ = 1 := by
  unfold eigenvalue
  exact Complex.norm_exp_I_mul_ofReal _

/-- (K): the normalized geometric phase sum has squared modulus at most `1/(4(Nδ)²)` when `0 < |δ| ≤ 1/2`. -/
theorem normSq_geom_le (N : ℕ) (hN : 0 < N) (δ : ℝ) (h0 : δ ≠ 0) (h1 : |δ| ≤ 1/2) :
    Complex.normSq (((N:ℂ)⁻¹) * ∑ x ∈ Finset.range N, eigenvalue δ ^ x) ≤ 1 / (4 * ((N:ℝ) * δ)^2) := by
  have hpi := Real.pi_pos
  have hδ : 0 < |δ| := abs_pos.mpr h0
  have hNR : (0:ℝ) < N := by exact_mod_cast hN
  have hx : |Real.pi * δ| ≤ Real.pi / 2 := by
    rw [abs_mul, abs_of_pos hpi]; nlinarith
  have hj := Real.mul_abs_le_abs_sin hx
  have hsin : 2 * |δ| ≤ |Real.sin (Real.pi * δ)| := by
    rw [abs_mul, abs_of_pos hpi] at hj
    calc 2 * |δ| = 2 / Real.pi * (Real.pi * |δ|) := by field_simp
      _ ≤ _ := hj
  have hden : ‖eigenvalue δ - 1‖ = 2 * |Real.sin (Real.pi * δ)| := by
    unfold eigenvalue
    rw [Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul, abs_two]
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
  have hsum : ‖∑ x ∈ Finset.range N, eigenvalue δ ^ x‖ ≤ 1 / (2 * |δ|) := by
    rw [geom_sum_eq hne N, norm_div, hden]
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  rw [Complex.normSq_eq_norm_sq, norm_mul, norm_inv, Complex.norm_natCast]
  have hs0 : 0 ≤ ‖∑ x ∈ Finset.range N, eigenvalue δ ^ x‖ := norm_nonneg _
  calc ((N:ℝ)⁻¹ * ‖∑ x ∈ Finset.range N, eigenvalue δ ^ x‖)^2
      ≤ ((N:ℝ)⁻¹ * (1 / (2 * |δ|)))^2 := by
        apply pow_le_pow_left₀ (by positivity)
        exact mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = 1 / (4 * ((N:ℝ) * δ)^2) := by
        have ha : |δ|^2 = δ^2 := sq_abs δ
        rw [mul_pow, inv_pow, div_pow, one_pow, mul_pow (2:ℝ) |δ| 2, ha, mul_pow (N:ℝ) δ 2]
        field_simp
        ring

/-- (K)+(M): an outcome whose offset from the peak is `β` one way round the circle and `γ` the other way has
kernel mass at most `(1/β² + 1/γ²)/4`. -/
theorem normSq_geom_tail (N : ℕ) (hN : 0 < N) (δ β γ : ℝ) (z : ℤ) (hβ : 0 < β) (hγ : 0 < γ)
    (hβγ : β + γ = N) (hδ : (N:ℝ) * δ = β + z * N) :
    Complex.normSq (((N:ℂ)⁻¹) * ∑ x ∈ Finset.range N, eigenvalue δ ^ x) ≤ (1/β^2 + 1/γ^2) / 4 := by
  have hNR : (0:ℝ) < N := by exact_mod_cast hN
  have hδ' : δ = β / N + z := by
    field_simp
    linarith
  have hb : 0 ≤ 1/β^2 := by positivity
  have hg : 0 ≤ 1/γ^2 := by positivity
  by_cases hle : β ≤ γ
  · have he : eigenvalue δ = eigenvalue (β / N) := by rw [hδ', eigenvalue_add_int]
    rw [he]
    have hK := normSq_geom_le N hN (β / N) (by positivity) (by
      rw [abs_of_pos (by positivity)]
      rw [div_le_iff₀ hNR]
      linarith)
    have hNb : (N:ℝ) * (β / N) = β := by field_simp
    rw [hNb] at hK
    calc _ ≤ 1 / (4 * β^2) := hK
      _ ≤ (1/β^2 + 1/γ^2) / 4 := by
        rw [show 1 / (4 * β^2) = (1/β^2)/4 by ring]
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
    have hK := normSq_geom_le N hN (-(γ / N)) (by
      have : 0 < γ / N := by positivity
      linarith) (by
      rw [abs_neg, abs_of_pos (by positivity)]
      rw [div_le_iff₀ hNR]
      linarith)
    have hNg : ((N:ℝ) * -(γ / N))^2 = γ^2 := by field_simp
    rw [hNg] at hK
    calc _ ≤ 1 / (4 * γ^2) := hK
      _ ≤ (1/β^2 + 1/γ^2) / 4 := by
        rw [show 1 / (4 * γ^2) = (1/γ^2)/4 by ring]
        linarith

/-- (K)+(M) for the paper's phase amplitude: the bin offset is `2^m θ − y`. -/
theorem paperPhaseAmplitude_tail (m : ℕ) (θ : ℝ) (y : ℕ) (β γ : ℝ) (z : ℤ) (hβ : 0 < β) (hγ : 0 < γ)
    (hβγ : β + γ = ((2^m:ℕ):ℝ)) (hpos : ((2^m:ℕ):ℝ) * θ - y = β + z * ((2^m:ℕ):ℝ)) :
    Complex.normSq (paperPhaseAmplitude m θ y) ≤ (1/β^2 + 1/γ^2) / 4 := by
  unfold paperPhaseAmplitude
  have hN : 0 < 2^m := by positivity
  apply normSq_geom_tail (2^m) hN _ β γ z hβ hγ hβγ
  have hNR : ((2^m:ℕ):ℝ) ≠ 0 := by positivity
  rw [mul_sub, mul_div_cancel₀ _ hNR]
  exact hpos

/-! ## (T) -/

theorem inv_sq_le_telescope (A : ℝ) (hA : 1/2 < A) :
    1 / A^2 ≤ 1 / (A - 1/2) - 1 / (A + 1/2) := by
  have h1 : 0 < A - 1/2 := by linarith
  have h2 : 0 < A + 1/2 := by linarith
  rw [div_sub_div _ _ (ne_of_gt h1) (ne_of_gt h2)]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

/-- (T), exact form: `Σ_{i<L} 1/(c+i)² ≤ 1/(c − 1/2) − 1/(c + L − 1/2)` for `c > 1/2`. -/
theorem sum_range_inv_sq_le_sub (c : ℝ) (hc : 1/2 < c) (L : ℕ) :
    ∑ i ∈ Finset.range L, 1 / (c + i)^2 ≤ 1 / (c - 1/2) - 1 / (c + L - 1/2) := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Finset.sum_range_succ]
    have hL : (0:ℝ) ≤ L := Nat.cast_nonneg L
    have hstep := inv_sq_le_telescope (c + L) (by linarith)
    have he : c + ((L + 1 : ℕ) : ℝ) - 1/2 = c + L + 1/2 := by push_cast; ring
    have he' : c + (L:ℝ) - 1/2 = c + L - 1/2 := rfl
    rw [he]
    linarith

/-- (T) for `c > 1/2`. -/
theorem sum_range_inv_sq_le (c : ℝ) (hc : 1/2 < c) (L : ℕ) :
    ∑ i ∈ Finset.range L, 1 / (c + i)^2 ≤ 1 / (c - 1/2) := by
  have h := sum_range_inv_sq_le_sub c hc L
  have hL : (0:ℝ) ≤ L := Nat.cast_nonneg L
  have hpos : 0 < 1 / (c + L - 1/2) := by
    apply div_pos one_pos
    linarith
  linarith

/-- (T) for `c > 0`: the first term is kept, the rest telescopes from `c + 1`. -/
theorem sum_range_inv_sq_le' (c : ℝ) (hc : 0 < c) (L : ℕ) :
    ∑ i ∈ Finset.range L, 1 / (c + i)^2 ≤ 1 / c^2 + 1 / (c + 1/2) := by
  cases L with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty]
    positivity
  | succ L =>
    rw [Finset.sum_range_succ']
    have h := sum_range_inv_sq_le (c + 1) (by linarith) L
    have he : ∀ i ∈ Finset.range L, 1 / (c + ((i + 1 : ℕ) : ℝ))^2 = 1 / ((c + 1) + i)^2 := by
      intro i _
      push_cast
      ring_nf
    rw [Finset.sum_congr rfl he]
    have he2 : c + 1 - 1/2 = c + 1/2 := by ring
    rw [he2] at h
    simp only [Nat.cast_zero, add_zero]
    linarith

/-! ## Sums over a run of outcomes -/

/-- A run of failing outcomes `j ∈ [A, B)` at distances `c + (j − A)`. -/
theorem sum_Ico_inv_sq_shift (A B : ℕ) (c : ℝ) :
    ∑ j ∈ Finset.Ico A B, 1 / (c + ((j:ℝ) - A))^2 = ∑ i ∈ Finset.range (B - A), 1 / (c + i)^2 := by
  rw [Finset.sum_Ico_eq_sum_range]
  apply Finset.sum_congr rfl
  intro i _
  push_cast
  ring_nf

/-- The same run seen from the other side: distances `c + (B − 1 − j)`. -/
theorem sum_Ico_inv_sq_reflect (A B : ℕ) (hAB : A ≤ B) (c : ℝ) :
    ∑ j ∈ Finset.Ico A B, 1 / (c + ((B:ℝ) - 1 - j))^2 = ∑ i ∈ Finset.range (B - A), 1 / (c + i)^2 := by
  rw [Finset.sum_Ico_eq_sum_range, ← Finset.sum_range_reflect (fun i => 1 / (c + (i:ℝ))^2) (B - A)]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' := Finset.mem_range.mp hi
  have hn : B - A - 1 - i + (A + i) + 1 = B := by omega
  have hR : ((B - A - 1 - i : ℕ) : ℝ) + ((A + i : ℕ) : ℝ) + 1 = (B:ℝ) := by exact_mod_cast hn
  have he : (B:ℝ) - 1 - ((A + i : ℕ) : ℝ) = ((B - A - 1 - i : ℕ) : ℝ) := by linarith
  rw [he]

/-! ## The left envelope -/

/-- The left envelope. If `2^n θ = U + f` with `0 ≤ f < 1`, then outside the `2H` outcomes `U+1−H, …, U+H`
the kernel mass is at most `1/(2H − 1)`. The window must not wrap: `H ≤ U + 1` and `U + H < 2^n`. -/
theorem leftTail_le (n U H : ℕ) (θ : ℝ) (hU : (U:ℝ) ≤ ((2^n:ℕ):ℝ) * θ)
    (hU' : ((2^n:ℕ):ℝ) * θ < U + 1) (hH : 1 ≤ H) (hHU : H ≤ U + 1) (hUN : U + H < 2^n) :
    ∑ x ∈ (Finset.univ : Finset (Fin (2^n))).filter (fun x => ¬ (U + 1 ≤ x.val + H ∧ x.val ≤ U + H)),
      Complex.normSq (paperPhaseAmplitude n θ x.val) ≤ 1 / (2*(H:ℝ) - 1) := by
  classical
  have hNpos : 0 < 2^n := by positivity
  have hNR : ((2^n:ℕ):ℝ) = (2:ℝ)^n := by push_cast; rfl
  set f : ℝ := ((2^n:ℕ):ℝ) * θ - U with hf
  have hf0 : 0 ≤ f := by rw [hf]; linarith
  have hf1 : f < 1 := by rw [hf]; linarith
  have hHR : (1:ℝ) ≤ H := by exact_mod_cast hH
  let u : Fin (2^n) := ⟨U, by omega⟩
  let F : Fin (2^n) → ℝ := fun x => Complex.normSq (paperPhaseAmplitude n θ x.val)
  let P : Fin (2^n) → Prop := fun x => ¬ (U + 1 ≤ x.val + H ∧ x.val ≤ U + H)
  let C : ℕ → Prop := fun j => H + 1 ≤ j ∧ j ≤ 2^n - H
  let Bd : ℕ → ℝ := fun j => (1 / (((2^n:ℕ):ℝ) - j + f)^2 + 1 / ((j:ℝ) - f)^2) / 4
  have hBd : ∀ j, 0 ≤ Bd j := fun j => by dsimp only [Bd]; positivity
  -- Step A: re-index the outcomes as x = U + j mod 2^n.
  have hA : ∑ x ∈ (Finset.univ : Finset (Fin (2^n))).filter P, F x =
      ∑ j : Fin (2^n), if P (u + j) then F (u + j) else 0 := by
    rw [Finset.sum_filter]
    exact (Equiv.sum_comp (Equiv.addLeft u) (fun x => if P x then F x else 0)).symm
  -- Step B: each failing outcome is at offset j ∈ [H+1, 2^n − H], and (KM) bounds it.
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
      apply paperPhaseAmplitude_tail n θ _ (((2^n:ℕ):ℝ) - j.val + f) ((j.val:ℝ) - f)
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
  -- Step E: assemble.
  have hsum : ∑ j ∈ Finset.Ico (H+1) (2^n - H + 1), Bd j =
      (∑ j ∈ Finset.Ico (H+1) (2^n - H + 1), 1 / (((2^n:ℕ):ℝ) - j + f)^2 +
        ∑ j ∈ Finset.Ico (H+1) (2^n - H + 1), 1 / ((j:ℝ) - f)^2) / 4 := by
    dsimp only [Bd]
    rw [← Finset.sum_div, Finset.sum_add_distrib]
  have h1 : 1 / ((H:ℝ) + 1/2 - f) ≤ 1 / ((H:ℝ) - 1/2) :=
    one_div_le_one_div_of_le (by linarith) (by linarith)
  have h2 : 1 / ((H:ℝ) - 1/2 + f) ≤ 1 / ((H:ℝ) - 1/2) :=
    one_div_le_one_div_of_le (by linarith) (by linarith)
  have hfin : (1 / ((H:ℝ) - 1/2) + 1 / ((H:ℝ) - 1/2)) / 4 = 1 / (2*(H:ℝ) - 1) := by
    have : (H:ℝ) - 1/2 ≠ 0 := by linarith
    have : 2*(H:ℝ) - 1 ≠ 0 := by linarith
    field_simp
    ring
  calc ∑ x ∈ (Finset.univ : Finset (Fin (2^n))).filter (fun x => ¬ (U + 1 ≤ x.val + H ∧ x.val ≤ U + H)),
        Complex.normSq (paperPhaseAmplitude n θ x.val)
      = ∑ j : Fin (2^n), if P (u + j) then F (u + j) else 0 := hA
    _ ≤ ∑ j : Fin (2^n), if C j.val then Bd j.val else 0 := Finset.sum_le_sum (fun j _ => hB j)
    _ = ∑ j ∈ Finset.Ico (H+1) (2^n - H + 1), Bd j := hC
    _ ≤ (1 / ((H:ℝ) - 1/2 + f) + 1 / ((H:ℝ) + 1/2 - f)) / 4 := by
        rw [hsum]; linarith
    _ ≤ (1 / ((H:ℝ) - 1/2) + 1 / ((H:ℝ) - 1/2)) / 4 := by linarith
    _ = 1 / (2*(H:ℝ) - 1) := hfin

/-- The left envelope on the A3 left window: for `1 ≤ k < r`, `1 ≤ H` and `2rH < 2^n`, the outcomes outside
`leftWindow r n H k` carry kernel mass at most `1/(2H − 1)`. -/
theorem leftWindow_tail_le (r n H k : ℕ) (hk0 : 0 < k) (hkr : k < r) (hH : 1 ≤ H) (hHn : 2*r*H < 2^n) :
    ∑ x ∈ (Finset.univ : Finset (Fin (2^n))).filter (fun x => x ∉ leftWindow r n H k),
      Complex.normSq (paperPhaseAmplitude n ((k:ℝ)/r) x.val) ≤ 1 / (2*(H:ℝ) - 1) := by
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
  exact leftTail_le n (2^n*k/r) H _ hU hU' hH hHU hUN

/-- The left window keeps mass at least `1 − 1/(2H − 1)`, uniformly in `1 ≤ k < r`. -/
theorem leftWindowMass_ge (r n H k : ℕ) (hk0 : 0 < k) (hkr : k < r) (hH : 1 ≤ H) (hHn : 2*r*H < 2^n) :
    1 - 1 / (2*(H:ℝ) - 1) ≤ leftWindowMass r n H k := by
  classical
  have htot := paperPhaseAmplitude_totalMass ((k:ℝ)/r) n
  have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin (2^n)))
    (fun x => x ∈ leftWindow r n H k) (fun x => Complex.normSq (paperPhaseAmplitude n ((k:ℝ)/r) x.val))
  have hfilt : (Finset.univ : Finset (Fin (2^n))).filter (fun x => x ∈ leftWindow r n H k) =
      leftWindow r n H k := by
    ext x; simp
  rw [hfilt, htot] at hsplit
  have ht := leftWindow_tail_le r n H k hk0 hkr hH hHn
  unfold leftWindowMass
  linarith

/-! ## The right envelope -/

/-- The per-position right envelope `h(a) = ¼[(a+½)⁻² + (a+1)⁻¹ + (S−a+½)⁻² + (S−a+1)⁻¹]` (A3-design §5.3). -/
def rightTailBound (S a : ℝ) : ℝ :=
  (1 / (a + 1/2)^2 + 1 / (a + 1) + 1 / (S - a + 1/2)^2 + 1 / (S - a + 1)) / 4

/-- Position of the true right phase inside its coarse bin, in fine-bin units:
`a = 2^t·o/(2r)` with `o = (2·2^q·l + r) mod 2r`. -/
def rightBinPosition (r q t l : ℕ) : ℝ := (2:ℝ)^t * (((2*2^q*l + r) % (2*r) : ℕ) : ℝ) / (2 * r)

/-- The right envelope. If `2^(q+t) θ = 2^t·Y + a − 1/2` with `0 ≤ a < 2^t`, then the outcomes whose declared
word `y / 2^t` is not `Y mod 2^q` carry kernel mass at most `rightTailBound (2^t) a`. -/
theorem rightTail_le (q t Y : ℕ) (θ a : ℝ) (ha0 : 0 ≤ a) (haS : a < (2:ℝ)^t)
    (hθ : ((2^(q+t):ℕ):ℝ) * θ = ((2^t:ℕ):ℝ) * Y + a - 1/2) :
    ∑ y ∈ (Finset.univ : Finset (Fin (2^(q+t)))).filter (fun y => ¬ (y.val / 2^t = Y % 2^q)),
      Complex.normSq (paperPhaseAmplitude (q+t) θ y.val) ≤ rightTailBound (2^t) a := by
  classical
  have hS : 0 < 2^t := by positivity
  have hQ : 0 < 2^q := by positivity
  have hNS : 2^(q+t) = 2^t * 2^q := by rw [pow_add, Nat.mul_comm]
  have hSR : ((2^t:ℕ):ℝ) = (2:ℝ)^t := by push_cast; rfl
  have hY' : Y % 2^q < 2^q := Nat.mod_lt _ hQ
  have hSY : 2^t * (Y % 2^q) + 2^t ≤ 2^(q+t) := by
    rw [hNS, ← Nat.mul_succ]
    exact Nat.mul_le_mul_left _ hY'
  let u : Fin (2^(q+t)) := ⟨2^t * (Y % 2^q), by omega⟩
  let F : Fin (2^(q+t)) → ℝ := fun y => Complex.normSq (paperPhaseAmplitude (q+t) θ y.val)
  let P : Fin (2^(q+t)) → Prop := fun y => ¬ (y.val / 2^t = Y % 2^q)
  let C : ℕ → Prop := fun j => 2^t ≤ j ∧ j < 2^(q+t)
  let Bd : ℕ → ℝ := fun j => (1 / (((2^(q+t):ℕ):ℝ) - j + a - 1/2)^2 + 1 / ((j:ℝ) - a + 1/2)^2) / 4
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
      apply paperPhaseAmplitude_tail (q+t) θ _ (((2^(q+t):ℕ):ℝ) - j.val + a - 1/2) ((j.val:ℝ) - a + 1/2)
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
        ∑ j ∈ Finset.Ico (2^t : ℕ) (2^(q+t) : ℕ), 1 / ((j:ℝ) - a + 1/2)^2) / 4 := by
    dsimp only [Bd]
    rw [← Finset.sum_div, Finset.sum_add_distrib]
  calc ∑ y ∈ (Finset.univ : Finset (Fin (2^(q+t)))).filter (fun y => ¬ (y.val / 2^t = Y % 2^q)),
        Complex.normSq (paperPhaseAmplitude (q+t) θ y.val)
      = ∑ j : Fin (2^(q+t)), if P (u + j) then F (u + j) else 0 := hA
    _ ≤ ∑ j : Fin (2^(q+t)), if C j.val then Bd j.val else 0 := Finset.sum_le_sum (fun j _ => hB j)
    _ = ∑ j ∈ Finset.Ico (2^t : ℕ) (2^(q+t) : ℕ), Bd j := hC
    _ ≤ rightTailBound (2^t) a := by
        rw [hsum]
        unfold rightTailBound
        linarith

/-- The half-bin offset puts the true right phase at `2^t·Y + a − 1/2`, with `Y` the nearest coarse bin
`⌊2^q l/r + 1/2⌋` and `a = rightBinPosition r q t l ∈ [0, 2^t)`. -/
theorem rightPeak_eq (r q t l : ℕ) (hr : 0 < r) :
    ((2^(q+t):ℕ):ℝ) * ((l:ℝ)/r + halfBinOffset (q+t) t) =
      ((2^t:ℕ):ℝ) * (((2*2^q*l + r)/(2*r) : ℕ) : ℝ) + rightBinPosition r q t l - 1/2 := by
  have hrR : (r:ℝ) ≠ 0 := by positivity
  have hdm := Nat.div_add_mod (2*2^q*l + r) (2*r)
  have hdmR : 2*(r:ℝ)*(((2*2^q*l + r)/(2*r) : ℕ) : ℝ) + (((2*2^q*l + r) % (2*r) : ℕ) : ℝ) =
      2*(2:ℝ)^q*l + r := by exact_mod_cast hdm
  have hY : (((2*2^q*l + r)/(2*r) : ℕ) : ℝ) =
      (2*(2:ℝ)^q*l + r - (((2*2^q*l + r) % (2*r) : ℕ) : ℝ)) / (2*r) := by
    field_simp
    linarith
  unfold halfBinOffset rightBinPosition
  have hN : ((2^(q+t):ℕ):ℝ) = (2:ℝ)^q * (2:ℝ)^t := by push_cast; ring
  have hS : ((2^t:ℕ):ℝ) = (2:ℝ)^t := by push_cast; ring
  have h2 : (2:ℝ)^(q+t+1) = 2 * ((2:ℝ)^q * (2:ℝ)^t) := by ring
  rw [hN, hS, h2, hY]
  field_simp
  ring

theorem rightBinPosition_nonneg (r q t l : ℕ) : 0 ≤ rightBinPosition r q t l := by
  unfold rightBinPosition; positivity

theorem rightBinPosition_lt (r q t l : ℕ) (hr : 0 < r) : rightBinPosition r q t l < (2:ℝ)^t := by
  have hrR : (0:ℝ) < r := by exact_mod_cast hr
  have ho : (2*2^q*l + r) % (2*r) < 2*r := Nat.mod_lt _ (by omega)
  have hoR : (((2*2^q*l + r) % (2*r) : ℕ) : ℝ) < 2 * r := by exact_mod_cast ho
  unfold rightBinPosition
  rw [div_lt_iff₀ (by positivity)]
  have : (0:ℝ) < (2:ℝ)^t := by positivity
  nlinarith

/-- The right envelope on the A3 right window, under the half-bin offset. -/
theorem rightWindow_tail_le (r q t l : ℕ) (hr : 0 < r) :
    ∑ y ∈ (Finset.univ : Finset (Fin (2^(q+t)))).filter (fun y => y ∉ rightWindow r q t l),
      Complex.normSq (paperPhaseAmplitude (q+t) ((l:ℝ)/r + halfBinOffset (q+t) t) y.val) ≤
        rightTailBound (2^t) (rightBinPosition r q t l) := by
  have hfilt : (Finset.univ : Finset (Fin (2^(q+t)))).filter (fun y => y ∉ rightWindow r q t l) =
      (Finset.univ : Finset (Fin (2^(q+t)))).filter
        (fun y => ¬ (y.val / 2^t = (2*2^q*l + r)/(2*r) % 2^q)) := by
    ext y
    simp [rightWindow, a3RightWord]
  rw [hfilt]
  exact rightTail_le q t _ _ _ (rightBinPosition_nonneg r q t l) (rightBinPosition_lt r q t l hr)
    (rightPeak_eq r q t l hr)

/-- The right window keeps mass at least `1 − rightTailBound (2^t) a`, under the half-bin offset. -/
theorem rightWindowMass_ge (r q t l : ℕ) (hr : 0 < r) :
    1 - rightTailBound (2^t) (rightBinPosition r q t l) ≤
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
  have ht := rightWindow_tail_le r q t l hr
  unfold rightWindowMass
  linarith

end
end ShorECDLP.Paper2607_13816
