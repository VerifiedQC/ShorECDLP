import ShorECDLP.Submission.«2607_13816».OrderFinding.AveragedKernel
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# A sextic lower bound for the Fourier phase kernel (A2 stage 2, lemma L1')

* `cos_ge_sextic`: `cos t ≥ 1 - t²/2 + t⁴/24 - t⁶/720` for every real `t`, by a derivative chain on
  `t ≥ 0` and evenness. Mathlib has only the quadratic bound.
* The discrete moments `D_j(N) = Σ_{x,y<N} (x-y)^j` for `j = 4, 6`:
  `30 D₄ = N²(N²-1)(2N²-3)` and `84 D₆ = N²(N²-1)(3N⁴-11N²+10)`.
* `geom_average_sextic`: for `δ = Nα` with `δ² ≤ 1/4`, the averaged geometric phase sum has squared
  modulus at least `1 - (π²/3)δ² + (2π⁴/45)δ⁴ - (π⁶/315)δ⁶`. The exact slack is
  `(π²/3)α²(1 - (π²/3)δ²) + (π⁴/15)α⁴ + (π⁶/945)α⁶(14N⁴ - 21N² + 10) ≥ 0`, so no `N`-dependent
  correction is left.
-/

namespace ShorECDLP.Paper2607_13816
open ShorECDLP.Quantum.PhaseEstimation
open scoped BigOperators
noncomputable section

/-- A function that vanishes at 0 and has a nonnegative derivative on `[0, ∞)` is nonnegative there. -/
theorem nonneg_of_hasDerivAt_nonneg {f f' : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (f' x) x)
    (h0 : f 0 = 0) (hf' : ∀ x, 0 ≤ x → 0 ≤ f' x) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ f x := by
  have hmono : MonotoneOn f (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact fun y _ => (hf y).continuousAt.continuousWithinAt
    · exact fun y _ => (hf y).differentiableAt.differentiableWithinAt
    · intro y hy
      rw [interior_Ici] at hy
      rw [(hf y).deriv]
      exact hf' y (le_of_lt hy)
  have h := hmono Set.self_mem_Ici (Set.mem_Ici.mpr hx) hx
  rw [h0] at h
  exact h

theorem sin_ge_cubic {x : ℝ} (hx : 0 ≤ x) : x - x^3/6 ≤ Real.sin x := by
  have h := nonneg_of_hasDerivAt_nonneg (f := fun t => Real.sin t - t + t^3/6)
    (f' := fun t => Real.cos t - 1 + t^2/2) ?_ (by simp) ?_ hx
  · simp only at h; linarith
  · intro t
    have h := ((Real.hasDerivAt_sin t).sub (hasDerivAt_id' t)).add ((hasDerivAt_pow 3 t).div_const 6)
    convert h using 1
    push_cast; ring
  · intro t _
    have := Real.one_sub_sq_div_two_le_cos (x := t)
    linarith

theorem cos_le_quartic {x : ℝ} (hx : 0 ≤ x) : Real.cos x ≤ 1 - x^2/2 + x^4/24 := by
  have h := nonneg_of_hasDerivAt_nonneg (f := fun t => 1 - t^2/2 + t^4/24 - Real.cos t)
    (f' := fun t => -t + t^3/6 + Real.sin t) ?_ (by simp) ?_ hx
  · simp only at h; linarith
  · intro t
    have h := ((((hasDerivAt_const t (1:ℝ)).sub ((hasDerivAt_pow 2 t).div_const 2)).add
      ((hasDerivAt_pow 4 t).div_const 24)).sub (Real.hasDerivAt_cos t))
    convert h using 1
    push_cast; ring
  · intro t ht
    have := sin_ge_cubic ht
    linarith

theorem sin_le_quintic {x : ℝ} (hx : 0 ≤ x) : Real.sin x ≤ x - x^3/6 + x^5/120 := by
  have h := nonneg_of_hasDerivAt_nonneg (f := fun t => t - t^3/6 + t^5/120 - Real.sin t)
    (f' := fun t => 1 - t^2/2 + t^4/24 - Real.cos t) ?_ (by simp) ?_ hx
  · simp only at h; linarith
  · intro t
    have h := ((((hasDerivAt_id' t).sub ((hasDerivAt_pow 3 t).div_const 6)).add
      ((hasDerivAt_pow 5 t).div_const 120)).sub (Real.hasDerivAt_sin t))
    convert h using 1
    push_cast; ring
  · intro t ht
    have := cos_le_quartic ht
    linarith

theorem cos_ge_sextic_of_nonneg {x : ℝ} (hx : 0 ≤ x) :
    1 - x^2/2 + x^4/24 - x^6/720 ≤ Real.cos x := by
  have h := nonneg_of_hasDerivAt_nonneg
    (f := fun t => Real.cos t - 1 + t^2/2 - t^4/24 + t^6/720)
    (f' := fun t => -Real.sin t + t - t^3/6 + t^5/120) ?_ (by simp) ?_ hx
  · simp only at h; linarith
  · intro t
    have h := (((((Real.hasDerivAt_cos t).sub (hasDerivAt_const t (1:ℝ))).add
      ((hasDerivAt_pow 2 t).div_const 2)).sub ((hasDerivAt_pow 4 t).div_const 24)).add
      ((hasDerivAt_pow 6 t).div_const 720))
    convert h using 1
    push_cast; ring
  · intro t ht
    have := sin_le_quintic ht
    linarith

/-- The degree-6 Taylor lower bound for cosine, for every real `x`. -/
theorem cos_ge_sextic (x : ℝ) : 1 - x^2/2 + x^4/24 - x^6/720 ≤ Real.cos x := by
  rcases le_total 0 x with hx | hx
  · exact cos_ge_sextic_of_nonneg hx
  · have h := cos_ge_sextic_of_nonneg (neg_nonneg.mpr hx)
    rw [Real.cos_neg] at h
    have e2 : (-x)^2 = x^2 := by ring
    have e4 : (-x)^4 = x^4 := by ring
    have e6 : (-x)^6 = x^6 := by ring
    rw [e2, e4, e6] at h
    exact h

/-- `Σ_{x,y<N+1} f(x-y)` splits into the `N × N` block, the two edges and the corner. -/
theorem double_sum_range_succ (f : ℝ → ℝ) (N : ℕ) :
    ∑ x ∈ Finset.range (N+1), ∑ y ∈ Finset.range (N+1), f ((x:ℝ) - y) =
      ∑ x ∈ Finset.range N, ∑ y ∈ Finset.range N, f ((x:ℝ) - y) +
      ∑ x ∈ Finset.range N, (f ((x:ℝ) - N) + f ((N:ℝ) - x)) + f 0 := by
  simp only [Finset.sum_range_succ, Finset.sum_add_distrib, sub_self]
  ring

theorem sum_range_sub_pow_succ (j N : ℕ) :
    ∑ x ∈ Finset.range (N+1), (((N+1:ℕ):ℝ) - x)^j =
      ∑ x ∈ Finset.range N, ((N:ℝ) - x)^j + ((N:ℝ)+1)^j := by
  rw [Finset.sum_range_succ']
  push_cast
  congr 1
  · apply Finset.sum_congr rfl
    intro x _
    ring_nf
  · simp

theorem sum_range_sub_pow4 (N : ℕ) :
    30 * ∑ x ∈ Finset.range N, ((N:ℝ) - x)^4 =
      (N:ℝ)*((N:ℝ)+1)*(2*(N:ℝ)+1)*(3*(N:ℝ)^2+3*(N:ℝ)-1) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [sum_range_sub_pow_succ, mul_add, ih]
    push_cast
    ring

theorem sum_range_sub_pow6 (N : ℕ) :
    42 * ∑ x ∈ Finset.range N, ((N:ℝ) - x)^6 =
      (N:ℝ)*((N:ℝ)+1)*(2*(N:ℝ)+1)*(3*(N:ℝ)^4+6*(N:ℝ)^3-3*(N:ℝ)+1) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [sum_range_sub_pow_succ, mul_add, ih]
    push_cast
    ring

/-- Fourth moment of the difference of two uniform indices below `N`. -/
theorem sum_range_sub_pow4_double (N : ℕ) :
    30 * ∑ x ∈ Finset.range N, ∑ y ∈ Finset.range N, ((x:ℝ)-(y:ℝ))^4 =
      (N:ℝ)^2*((N:ℝ)^2-1)*(2*(N:ℝ)^2-3) := by
  induction N with
  | zero => simp
  | succ n ih =>
    have h := double_sum_range_succ (fun t => t^4) n
    simp only at h
    rw [h]
    have hedge : ∑ x ∈ Finset.range n, (((x:ℝ) - n)^4 + ((n:ℝ) - x)^4) =
        2 * ∑ x ∈ Finset.range n, ((n:ℝ) - x)^4 := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      ring
    rw [hedge]
    have hp := sum_range_sub_pow4 n
    push_cast
    linear_combination ih + 2 * hp

/-- Sixth moment of the difference of two uniform indices below `N`. -/
theorem sum_range_sub_pow6_double (N : ℕ) :
    84 * ∑ x ∈ Finset.range N, ∑ y ∈ Finset.range N, ((x:ℝ)-(y:ℝ))^6 =
      (N:ℝ)^2*((N:ℝ)^2-1)*(3*(N:ℝ)^4-11*(N:ℝ)^2+10) := by
  induction N with
  | zero => simp
  | succ n ih =>
    have h := double_sum_range_succ (fun t => t^6) n
    simp only at h
    rw [h]
    have hedge : ∑ x ∈ Finset.range n, (((x:ℝ) - n)^6 + ((n:ℝ) - x)^6) =
        2 * ∑ x ∈ Finset.range n, ((n:ℝ) - x)^6 := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      ring
    rw [hedge]
    have hp := sum_range_sub_pow6 n
    push_cast
    linear_combination ih + 4 * hp

theorem double_sum_poly (s : Finset ℕ) (a b c : ℝ) (f g h : ℕ → ℕ → ℝ) :
    ∑ x ∈ s, ∑ y ∈ s, (1 - a * f x y + b * g x y - c * h x y) =
      (s.card:ℝ)^2 - a * ∑ x ∈ s, ∑ y ∈ s, f x y + b * ∑ x ∈ s, ∑ y ∈ s, g x y -
        c * ∑ x ∈ s, ∑ y ∈ s, h x y := by
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
    mul_one, ← Finset.mul_sum]
  ring

/-- L1' (stage 2): the sextic lower bound on the averaged geometric phase sum. -/
theorem geom_average_sextic (N : ℕ) (hN : 0 < N) (α : ℝ) (hδ : ((N:ℝ)*α)^2 ≤ 1/4) :
    1 - Real.pi^2/3*((N:ℝ)*α)^2 + 2*Real.pi^4/45*((N:ℝ)*α)^4 - Real.pi^6/315*((N:ℝ)*α)^6 ≤
      Complex.normSq (((N:ℂ)⁻¹) * ∑ x ∈ Finset.range N, eigenvalue α ^ x) := by
  rw [Complex.normSq_mul, normSq_geom_eq, Complex.normSq_inv, Complex.normSq_natCast]
  have hNR : (0:ℝ) < N := by exact_mod_cast hN
  have hNN : (0:ℝ) < (N:ℝ)*N := mul_pos hNR hNR
  have hsum := Finset.sum_le_sum (fun x (_ : x ∈ Finset.range N) =>
    Finset.sum_le_sum (fun y (_ : y ∈ Finset.range N) =>
      (cos_ge_sextic (2*Real.pi*α*((x:ℝ)-(y:ℝ))))))
  have hpoly : ∀ x y : ℕ,
      1 - (2*Real.pi*α*((x:ℝ)-(y:ℝ)))^2/2 + (2*Real.pi*α*((x:ℝ)-(y:ℝ)))^4/24 -
        (2*Real.pi*α*((x:ℝ)-(y:ℝ)))^6/720 =
      1 - (2*Real.pi^2*α^2) * ((x:ℝ)-(y:ℝ))^2 + (2*Real.pi^4*α^4/3) * ((x:ℝ)-(y:ℝ))^4 -
        (4*Real.pi^6*α^6/45) * ((x:ℝ)-(y:ℝ))^6 := by
    intro x y
    ring
  simp only [hpoly] at hsum
  rw [double_sum_poly, Finset.card_range, sum_range_sub_sq] at hsum
  have h4 := sum_range_sub_pow4_double N
  have h6 := sum_range_sub_pow6_double N
  set D4 := ∑ x ∈ Finset.range N, ∑ y ∈ Finset.range N, ((x:ℝ)-(y:ℝ))^4
  set D6 := ∑ x ∈ Finset.range N, ∑ y ∈ Finset.range N, ((x:ℝ)-(y:ℝ))^6
  set S := ∑ x ∈ Finset.range N, ∑ y ∈ Finset.range N, Real.cos (2*Real.pi*α*((x:ℝ)-(y:ℝ)))
  rw [le_inv_mul_iff₀ hNN]
  have hpi2 : Real.pi^2 < 10 := by
    have := Real.pi_lt_d2
    have := Real.pi_pos
    nlinarith
  set δ := (N:ℝ)*α with hδdef
  have hs1 : 0 ≤ Real.pi^2/3*α^2*(1 - Real.pi^2/3*δ^2) := by
    apply mul_nonneg (by positivity)
    nlinarith
  have hs2 : 0 ≤ Real.pi^4/15*α^4 := by positivity
  have hs3 : 0 ≤ Real.pi^6/945*α^6*(14*(N:ℝ)^4 - 21*(N:ℝ)^2 + 10) := by
    apply mul_nonneg (by positivity)
    nlinarith [sq_nonneg ((N:ℝ)^2 - 3/4)]
  have hkey : (N:ℝ)^2 - 2*Real.pi^2*α^2 * ((N:ℝ)^2*((N:ℝ)^2-1)/6) +
      2*Real.pi^4*α^4/3 * D4 - 4*Real.pi^6*α^6/45 * D6 -
      (1 - Real.pi^2/3*δ^2 + 2*Real.pi^4/45*δ^4 - Real.pi^6/315*δ^6) * ((N:ℝ)*N) =
      (N:ℝ)^2 * (Real.pi^2/3*α^2*(1 - Real.pi^2/3*δ^2) + Real.pi^4/15*α^4 +
        Real.pi^6/945*α^6*(14*(N:ℝ)^4 - 21*(N:ℝ)^2 + 10)) := by
    have hD4 : D4 = (N:ℝ)^2*((N:ℝ)^2-1)*(2*(N:ℝ)^2-3)/30 := by linarith
    have hD6 : D6 = (N:ℝ)^2*((N:ℝ)^2-1)*(3*(N:ℝ)^4-11*(N:ℝ)^2+10)/84 := by linarith
    rw [hD4, hD6, hδdef]
    ring
  have hpos : 0 ≤ (N:ℝ)^2 * (Real.pi^2/3*α^2*(1 - Real.pi^2/3*δ^2) + Real.pi^4/15*α^4 +
      Real.pi^6/945*α^6*(14*(N:ℝ)^4 - 21*(N:ℝ)^2 + 10)) := by positivity
  linarith

/-- L1' for the paper's phase amplitude, with the bin offset `2^p θ - v`. -/
theorem paperPhaseAmplitude_sextic (p : ℕ) (θ : ℝ) (v : ℕ)
    (hδ : (((2^p:ℕ):ℝ)*θ - v)^2 ≤ 1/4) :
    1 - Real.pi^2/3*(((2^p:ℕ):ℝ)*θ - v)^2 + 2*Real.pi^4/45*(((2^p:ℕ):ℝ)*θ - v)^4 -
      Real.pi^6/315*(((2^p:ℕ):ℝ)*θ - v)^6 ≤ Complex.normSq (paperPhaseAmplitude p θ v) := by
  have hN : 0 < 2^p := by positivity
  have hNR : ((2^p:ℕ):ℝ) ≠ 0 := by positivity
  have he : ((2^p:ℕ):ℝ) * (θ - (v:ℝ)/((2^p:ℕ):ℝ)) = ((2^p:ℕ):ℝ)*θ - v := by
    field_simp
  have h := geom_average_sextic (2^p) hN (θ - (v:ℝ)/((2^p:ℕ):ℝ)) (by rw [he]; exact hδ)
  rw [he] at h
  exact h

end
end ShorECDLP.Paper2607_13816
