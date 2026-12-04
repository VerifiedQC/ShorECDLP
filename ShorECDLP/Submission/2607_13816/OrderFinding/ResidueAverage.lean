import ShorECDLP.Submission.«2607_13816».OrderFinding.PeakMass

/-!
# Residue averages for the averaged success bound (A2, lemmas L2 and L3)

* `sum_fin_mul_mod` (L2): for a prime `r` and `r ∤ c`, `k ↦ c·k mod r` permutes the residues,
  so any sum of a function of `(c·k) % r` over `k : Fin r` equals the plain residue sum.
* `sum_fin_centSq` (L3): for odd `r`, the centred squared residues sum to `(r³ - r)/12`.
* `peak_offset_sq`: the nearest-bin numerator `(2K + r)/(2r)` leaves the offset
  `K - r·⌊(2K + r)/(2r)⌋`, whose square is `centSq r (K % r)`.
-/

namespace ShorECDLP.Paper2607_13816
open scoped BigOperators
noncomputable section

/-- Squared distance from `j` to the multiple of `r` that the nearest-bin peak rounds to.
For `j < r` this is `min(j, r-j)²`, the square of the centred residue. -/
def centSq (r j : ℕ) : ℕ := if 2*j < r then j^2 else (r-j)^2

theorem six_mul_sum_range_sq (m : ℕ) :
    6 * ∑ i ∈ Finset.range (m+1), i^2 = m*(m+1)*(2*m+1) := by
  induction m with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, mul_add, ih]; ring

theorem sum_centSq_odd (m : ℕ) :
    ∑ j ∈ Finset.range (2*m+1), centSq (2*m+1) j = 2 * ∑ i ∈ Finset.range (m+1), i^2 := by
  have hsplit : 2*m+1 = (m+1)+m := by ring
  rw [hsplit, Finset.sum_range_add]
  have h1 : ∑ j ∈ Finset.range (m+1), centSq ((m+1)+m) j = ∑ i ∈ Finset.range (m+1), i^2 := by
    apply Finset.sum_congr rfl
    intro j hj
    have := Finset.mem_range.mp hj
    unfold centSq
    rw [if_pos (by omega)]
  have h2 : ∑ t ∈ Finset.range m, centSq ((m+1)+m) ((m+1)+t) =
      ∑ i ∈ Finset.range (m+1), i^2 := by
    have hc : ∀ t ∈ Finset.range m,
        centSq ((m+1)+m) ((m+1)+t) = (fun s => (s+1)^2) (m - 1 - t) := by
      intro t ht
      have := Finset.mem_range.mp ht
      unfold centSq
      rw [if_neg (by omega)]
      congr 1
      omega
    rw [Finset.sum_congr rfl hc, Finset.sum_range_reflect (fun s => (s+1)^2) m,
      Finset.sum_range_succ' (fun i => i^2)]
    simp
  rw [h1, h2]
  ring

/-- Second moment of the centred residues: `12 Σ_{j<r} centSq r j + r = r³` for odd `r`. -/
theorem twelve_mul_sum_centSq (r : ℕ) (hodd : r % 2 = 1) :
    12 * ∑ j ∈ Finset.range r, centSq r j + r = r^3 := by
  obtain ⟨m, rfl⟩ : ∃ m, r = 2*m+1 := ⟨r/2, by omega⟩
  rw [sum_centSq_odd]
  have h6 := six_mul_sum_range_sq m
  calc 12 * (2 * ∑ i ∈ Finset.range (m+1), i^2) + (2*m+1)
      = 4 * (6 * ∑ i ∈ Finset.range (m+1), i^2) + (2*m+1) := by ring
    _ = (2*m+1)^3 := by rw [h6]; ring

theorem sum_fin_centSq (r : ℕ) (hodd : r % 2 = 1) :
    ∑ k : Fin r, (centSq r k.val : ℝ) = ((r:ℝ)^3 - r)/12 := by
  rw [Fin.sum_univ_eq_sum_range (fun j => (centSq r j : ℝ)) r]
  have h := twelve_mul_sum_centSq r hodd
  have hR : (12:ℝ) * (∑ j ∈ Finset.range r, (centSq r j : ℝ)) + r = (r:ℝ)^3 := by
    exact_mod_cast h
  linarith

theorem centSq_zero (r : ℕ) (hr : 0 < r) : centSq r 0 = 0 := by
  unfold centSq; rw [if_pos (by omega)]; rfl

/-- Multiplication by a unit permutes the residues, so any residue average is unchanged. -/
theorem sum_fin_mul_mod (r : ℕ) [Fact (Nat.Prime r)] (c : ℕ) (hc : ¬ r ∣ c)
    {M : Type*} [AddCommMonoid M] (g : ℕ → M) :
    ∑ k : Fin r, g ((c * k.val) % r) = ∑ k : Fin r, g k.val := by
  have hr := (Fact.out : Nat.Prime r).pos
  have hc' : (c : ZMod r) ≠ 0 := fun h => hc ((ZMod.natCast_eq_zero_iff c r).mp h)
  let φ : Fin r → Fin r := fun k => ⟨(c * k.val) % r, Nat.mod_lt _ hr⟩
  have hinj : Function.Injective φ := by
    intro a b hab
    have h1 : (c * a.val) % r = (c * b.val) % r := congrArg Fin.val hab
    have h2 := (ZMod.natCast_eq_natCast_iff' (c * a.val) (c * b.val) r).mpr h1
    push_cast at h2
    have h3 := mul_left_cancel₀ hc' h2
    have h4 := (ZMod.natCast_eq_natCast_iff' a.val b.val r).mp h3
    rw [Nat.mod_eq_of_lt a.isLt, Nat.mod_eq_of_lt b.isLt] at h4
    exact Fin.ext h4
  exact (Finite.injective_iff_bijective.mp hinj).sum_comp (fun k : Fin r => g k.val)

/-- Every residue average of `centSq` is at most the uniform one, whether or not `c` is a unit. -/
theorem sum_fin_centSq_mul_le (r : ℕ) [Fact (Nat.Prime r)] (c : ℕ) :
    ∑ k : Fin r, (centSq r ((c * k.val) % r) : ℝ) ≤ ∑ k : Fin r, (centSq r k.val : ℝ) := by
  have hr := (Fact.out : Nat.Prime r).pos
  by_cases hc : r ∣ c
  · have h0 : ∀ k : Fin r, (centSq r ((c * k.val) % r) : ℝ) = 0 := by
      intro k
      rw [Nat.mod_eq_zero_of_dvd (Dvd.dvd.mul_right hc k.val), centSq_zero r hr, Nat.cast_zero]
    simp only [h0, Finset.sum_const_zero]
    exact Finset.sum_nonneg (fun k _ => by positivity)
  · exact (sum_fin_mul_mod r c hc (fun j => (centSq r j : ℝ))).le

/-- The offset of the nearest-bin numerator `(2K + r)/(2r)` is the centred residue of `K`. -/
theorem peak_offset_sq (r K : ℕ) (hr : 0 < r) :
    ((K:ℝ) - (r:ℝ) * (((2*K + r)/(2*r) : ℕ) : ℝ))^2 = (centSq r (K % r) : ℝ) := by
  have hdm := Nat.div_add_mod K r
  have hj : K % r < r := Nat.mod_lt _ hr
  have hv : (2*K + r)/(2*r) = (2*(K % r) + r)/(2*r) + K / r := by
    rw [← Nat.add_mul_div_left _ _ (by omega : 0 < 2*r)]
    congr 1
    nth_rewrite 1 [← hdm]
    ring
  have hK : (K:ℝ) = (r:ℝ) * ((K / r : ℕ) : ℝ) + ((K % r : ℕ) : ℝ) := by
    exact_mod_cast hdm.symm
  unfold centSq
  split_ifs with h
  · have h0 : (2*(K % r) + r)/(2*r) = 0 := Nat.div_eq_of_lt (by omega)
    rw [hv, h0, zero_add, hK]
    push_cast
    ring
  · have h1 : (2*(K % r) + r)/(2*r) = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
    rw [hv, h1, hK, Nat.cast_pow, Nat.cast_sub hj.le]
    push_cast
    ring

end
end ShorECDLP.Paper2607_13816
