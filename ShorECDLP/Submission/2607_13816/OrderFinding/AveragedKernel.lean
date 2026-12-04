import ShorECDLP.Submission.«2607_13816».OrderFinding.PeakMass

/-!
# A quadratic lower bound for the Fourier phase kernel (A2, lemma L1)

For `N > 0` and any real offset `δ`, the squared modulus of `N⁻¹ Σ_{x<N} e^{2πiδx}` equals
`N⁻² Σ_{x,y<N} cos(2πδ(x-y))`. With `cos t ≥ 1 - t²/2` and
`Σ_{x,y<N} (x-y)² = N²(N²-1)/6` it is at least `1 - (π²/3)(Nδ)²`, and with `cos t ≤ 1` it is
at most `1`. Both bounds hold for every `δ`, so no case split on the nearest bin is needed.
-/

namespace ShorECDLP.Paper2607_13816
open ShorECDLP.Quantum.PhaseEstimation
open scoped BigOperators
noncomputable section

theorem sum_range_cast_id (N : ℕ) :
    ∑ x ∈ Finset.range N, (x:ℝ) = (N:ℝ)*((N:ℝ)-1)/2 := by
  induction N with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

theorem sum_range_cast_sq (N : ℕ) :
    ∑ x ∈ Finset.range N, (x:ℝ)^2 = (N:ℝ)*((N:ℝ)-1)*(2*(N:ℝ)-1)/6 := by
  induction N with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

/-- Second moment of the difference of two uniform indices below `N`. -/
theorem sum_range_sub_sq (N : ℕ) :
    ∑ x ∈ Finset.range N, ∑ y ∈ Finset.range N, ((x:ℝ)-(y:ℝ))^2 =
      (N:ℝ)^2*((N:ℝ)^2-1)/6 := by
  have h : ∀ x y : ℝ, (x-y)^2 = x^2 + y^2 - 2*x*y := fun x y => by ring
  simp only [h, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul]
  rw [← Finset.sum_mul_sum]
  simp only [← Finset.mul_sum]
  rw [sum_range_cast_sq, sum_range_cast_id]
  ring

/-- The squared modulus of a geometric phase sum as a double cosine sum. -/
theorem normSq_geom_eq (N : ℕ) (δ : ℝ) :
    Complex.normSq (∑ x ∈ Finset.range N, eigenvalue δ ^ x) =
      ∑ x ∈ Finset.range N, ∑ y ∈ Finset.range N,
        Real.cos (2*Real.pi*δ*((x:ℝ)-(y:ℝ))) := by
  have hterm : ∀ x : ℕ, eigenvalue δ ^ x =
      Complex.exp (((2*Real.pi*δ*x : ℝ) : ℂ) * Complex.I) := by
    intro x
    rw [eigenvalue_pow_eq_eigenvalue_mul]
    unfold eigenvalue
    congr 1
    rw [mul_comm]
    congr 1
    push_cast
    ring
  simp only [hterm]
  rw [Complex.normSq_apply, Complex.re_sum, Complex.im_sum]
  simp only [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  rw [Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro y _
  rw [show 2*Real.pi*δ*((x:ℝ)-(y:ℝ)) = 2*Real.pi*δ*x - 2*Real.pi*δ*y by ring, Real.cos_sub]

/-- L1: the averaged geometric phase sum has squared modulus in `[1 - (π²/3)(Nδ)², 1]`. -/
theorem geom_average_bounds (N : ℕ) (hN : 0 < N) (δ : ℝ) :
    1 - Real.pi^2/3*((N:ℝ)*δ)^2 ≤
        Complex.normSq (((N:ℂ)⁻¹) * ∑ x ∈ Finset.range N, eigenvalue δ ^ x) ∧
      Complex.normSq (((N:ℂ)⁻¹) * ∑ x ∈ Finset.range N, eigenvalue δ ^ x) ≤ 1 := by
  rw [Complex.normSq_mul, normSq_geom_eq, Complex.normSq_inv, Complex.normSq_natCast]
  have hNR : (0:ℝ) < N := by exact_mod_cast hN
  have hNN : (0:ℝ) < (N:ℝ)*N := mul_pos hNR hNR
  constructor
  · have hsum := Finset.sum_le_sum (fun x (_ : x ∈ Finset.range N) =>
      Finset.sum_le_sum (fun y (_ : y ∈ Finset.range N) =>
        (Real.one_sub_sq_div_two_le_cos (x := 2*Real.pi*δ*((x:ℝ)-(y:ℝ))))))
    have heq : ∑ x ∈ Finset.range N, ∑ y ∈ Finset.range N,
        (1 - (2*Real.pi*δ*((x:ℝ)-(y:ℝ)))^2/2) =
          (N:ℝ)^2 - 2*Real.pi^2*δ^2 * ((N:ℝ)^2*((N:ℝ)^2-1)/6) := by
      rw [← sum_range_sub_sq]
      simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        Finset.mul_sum]
      apply congrArg₂ _ (by ring)
      apply Finset.sum_congr rfl; intro x _
      apply Finset.sum_congr rfl; intro y _
      ring
    rw [heq] at hsum
    rw [le_inv_mul_iff₀ hNN]
    have hpi : 0 ≤ Real.pi^2*δ^2 := by positivity
    nlinarith
  · have hsum := Finset.sum_le_sum (fun x (_ : x ∈ Finset.range N) =>
      Finset.sum_le_sum (fun y (_ : y ∈ Finset.range N) =>
        (Real.cos_le_one (2*Real.pi*δ*((x:ℝ)-(y:ℝ))))))
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at hsum
    rw [inv_mul_le_iff₀ hNN]
    linarith

/-- L1 for the paper's phase amplitude: the bin offset is `2^p θ - v`. -/
theorem paperPhaseAmplitude_bounds (p : ℕ) (θ : ℝ) (v : ℕ) :
    1 - Real.pi^2/3*(((2^p:ℕ):ℝ)*θ - v)^2 ≤ Complex.normSq (paperPhaseAmplitude p θ v) ∧
      Complex.normSq (paperPhaseAmplitude p θ v) ≤ 1 := by
  have hN : 0 < 2^p := by positivity
  have h := geom_average_bounds (2^p) hN (θ - (v:ℝ)/((2^p:ℕ):ℝ))
  have hNR : ((2^p:ℕ):ℝ) ≠ 0 := by positivity
  have he : ((2^p:ℕ):ℝ) * (θ - (v:ℝ)/((2^p:ℕ):ℝ)) = ((2^p:ℕ):ℝ)*θ - v := by
    field_simp
  rw [he] at h
  exact h

end
end ShorECDLP.Paper2607_13816
