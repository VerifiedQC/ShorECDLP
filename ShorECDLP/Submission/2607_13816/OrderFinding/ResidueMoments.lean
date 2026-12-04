import ShorECDLP.Submission.«2607_13816».OrderFinding.ResidueAverage

/-!
# Higher residue moments for the averaged bound (A2 stage 2, lemma L3')

For odd `r`:
* `four_mul_centSq_le`: `4·centSq r j ≤ r²`, so every normalized offset `centSq/r²` is at most `1/4`;
* `sum_fin_centSq_sq`: `Σ_j centSq(j)² = r(r²-1)(3r²-7)/240` (exact);
* `sum_fin_centSq_cube_le`: `Σ_j centSq(j)³ ≤ r⁷/448`;
* `sum_fin_mul_mod_ge`: for any `g` with `g j ≤ g 0`, `Σ_k g k ≤ Σ_k g((c·k) % r)`, for every `c`.
  This covers the case `r ∣ c`, where the left axis sees offset zero for every character.
-/

namespace ShorECDLP.Paper2607_13816
open scoped BigOperators
noncomputable section

theorem four_mul_centSq_le (r j : ℕ) : 4 * centSq r j ≤ r^2 := by
  unfold centSq
  split_ifs with h
  · calc 4 * j^2 = (2*j)^2 := by ring
      _ ≤ r^2 := Nat.pow_le_pow_left (le_of_lt h) 2
  · have h2 : 2*(r-j) ≤ r := by omega
    calc 4*(r-j)^2 = (2*(r-j))^2 := by ring
      _ ≤ r^2 := Nat.pow_le_pow_left h2 2

/-- The centred residues of an odd modulus split into two copies of the squares `i²`, `i ≤ m`. -/
theorem sum_centSq_odd_comp {M : Type*} [AddCommMonoid M] (f : ℕ → M) (m : ℕ) :
    ∑ j ∈ Finset.range (2*m+1), f (centSq (2*m+1) j) =
      ∑ i ∈ Finset.range (m+1), f (i^2) + ∑ t ∈ Finset.range m, f ((t+1)^2) := by
  have hsplit : 2*m+1 = (m+1)+m := by ring
  rw [hsplit, Finset.sum_range_add]
  congr 1
  · apply Finset.sum_congr rfl
    intro j hj
    have := Finset.mem_range.mp hj
    unfold centSq
    rw [if_pos (by omega)]
  · have hc : ∀ t ∈ Finset.range m,
        f (centSq ((m+1)+m) ((m+1)+t)) = (fun s => f ((s+1)^2)) (m - 1 - t) := by
      intro t ht
      have := Finset.mem_range.mp ht
      unfold centSq
      rw [if_neg (by omega)]
      have he : (m+1)+m - ((m+1)+t) = m - 1 - t + 1 := by omega
      rw [he]
    rw [Finset.sum_congr rfl hc, Finset.sum_range_reflect (fun s => f ((s+1)^2)) m]

theorem sum_range_pow4_real (m : ℕ) :
    30 * ∑ i ∈ Finset.range (m+1), ((i:ℝ))^4 =
      (m:ℝ)*((m:ℝ)+1)*(2*(m:ℝ)+1)*(3*(m:ℝ)^2+3*(m:ℝ)-1) := by
  induction m with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, mul_add, ih]; push_cast; ring

theorem sum_range_pow6_real (m : ℕ) :
    42 * ∑ i ∈ Finset.range (m+1), ((i:ℝ))^6 =
      (m:ℝ)*((m:ℝ)+1)*(2*(m:ℝ)+1)*(3*(m:ℝ)^4+6*(m:ℝ)^3-3*(m:ℝ)+1) := by
  induction m with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, mul_add, ih]; push_cast; ring

/-- Two copies of `Σ_{i ≤ m} i^(2e)`, as reals, for `e ≥ 1`. -/
theorem sum_fin_centSq_pow_eq (m e : ℕ) (he : 0 < e) :
    ∑ k : Fin (2*m+1), ((centSq (2*m+1) k.val : ℝ))^e =
      2 * ∑ i ∈ Finset.range (m+1), ((i:ℝ))^(2*e) := by
  rw [Fin.sum_univ_eq_sum_range (fun j => ((centSq (2*m+1) j : ℝ))^e) (2*m+1),
    sum_centSq_odd_comp (fun c => ((c:ℝ))^e) m]
  have h1 : ∑ i ∈ Finset.range (m+1), (((i^2:ℕ):ℝ))^e =
      ∑ i ∈ Finset.range (m+1), ((i:ℝ))^(2*e) := by
    apply Finset.sum_congr rfl
    intro i _
    push_cast
    ring
  have h2 : ∑ t ∈ Finset.range m, ((((t+1)^2:ℕ):ℝ))^e =
      ∑ i ∈ Finset.range (m+1), ((i:ℝ))^(2*e) := by
    rw [Finset.sum_range_succ' (fun i => ((i:ℝ))^(2*e))]
    have h0 : ((0:ℕ):ℝ)^(2*e) = 0 := by
      rw [Nat.cast_zero]
      exact zero_pow (by omega)
    rw [h0, add_zero]
    apply Finset.sum_congr rfl
    intro t _
    push_cast
    rw [← pow_mul]
  rw [h1, h2]
  ring

/-- Fourth moment of the centred residues (exact). -/
theorem sum_fin_centSq_sq (r : ℕ) (hodd : r % 2 = 1) :
    ∑ k : Fin r, ((centSq r k.val : ℝ))^2 = (r:ℝ)*((r:ℝ)^2-1)*(3*(r:ℝ)^2-7)/240 := by
  obtain ⟨m, rfl⟩ : ∃ m, r = 2*m+1 := ⟨r/2, by omega⟩
  rw [sum_fin_centSq_pow_eq m 2 (by norm_num)]
  have h := sum_range_pow4_real m
  push_cast
  linear_combination h / 15

/-- Sixth moment of the centred residues: at most `r⁷/448`. -/
theorem sum_fin_centSq_cube_le (r : ℕ) (hodd : r % 2 = 1) :
    ∑ k : Fin r, ((centSq r k.val : ℝ))^3 ≤ (r:ℝ)^7/448 := by
  obtain ⟨m, rfl⟩ : ∃ m, r = 2*m+1 := ⟨r/2, by omega⟩
  rw [sum_fin_centSq_pow_eq m 3 (by norm_num)]
  have h := sum_range_pow6_real m
  set S := ∑ i ∈ Finset.range (m+1), ((i:ℝ))^(2*3)
  have hS : 42 * S = (m:ℝ)*((m:ℝ)+1)*(2*(m:ℝ)+1)*(3*(m:ℝ)^4+6*(m:ℝ)^3-3*(m:ℝ)+1) := by
    simpa using h
  set s : ℝ := (m:ℝ)*((m:ℝ)+1) with hs
  have hkey : (((2*m+1:ℕ):ℝ))^7/448 - 2*S =
      (2*(m:ℝ)+1)*(112*s^2 - 28/3*s + 1)/448 := by
    have hS' : S = (m:ℝ)*((m:ℝ)+1)*(2*(m:ℝ)+1)*(3*(m:ℝ)^4+6*(m:ℝ)^3-3*(m:ℝ)+1)/42 := by
      linarith
    rw [hS', hs]
    push_cast
    ring
  have hm : (0:ℝ) ≤ m := Nat.cast_nonneg m
  have hpos : 0 ≤ (2*(m:ℝ)+1)*(112*s^2 - 28/3*s + 1)/448 := by
    apply div_nonneg _ (by norm_num)
    apply mul_nonneg (by linarith)
    nlinarith [sq_nonneg (s - 1/24)]
  linarith

/-- If `g j ≤ g 0` for every `j`, then multiplying the residue by any `c` can only raise the sum. -/
theorem sum_fin_mul_mod_ge (r : ℕ) [Fact (Nat.Prime r)] (c : ℕ) (g : ℕ → ℝ)
    (hg : ∀ j, g j ≤ g 0) :
    ∑ k : Fin r, g k.val ≤ ∑ k : Fin r, g ((c * k.val) % r) := by
  by_cases hc : r ∣ c
  · have h0 : ∀ k : Fin r, g ((c * k.val) % r) = g 0 := fun k => by
      rw [Nat.mod_eq_zero_of_dvd (Dvd.dvd.mul_right hc k.val)]
    simp only [h0]
    exact Finset.sum_le_sum (fun k _ => hg k.val)
  · exact (sum_fin_mul_mod r c hc g).symm.le

end
end ShorECDLP.Paper2607_13816
