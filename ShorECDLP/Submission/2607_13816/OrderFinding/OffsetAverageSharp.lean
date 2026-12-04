import Mathlib.Analysis.Real.Pi.Bounds
import ShorECDLP.Submission.«2607_13816».OrderFinding.KernelTailSharp
import ShorECDLP.Submission.«2607_13816».OrderFinding.OffsetAverage

/-!
# The one-round A3 coverage bound with the sharp kernel constant (R17′, task B1.10f)

`research/notes/B1.10-o3b.md` §4. R17 (`OffsetAverage.lean`) assembles the coverage bound from R14's envelopes.
With the sharp envelopes of `KernelTailSharp.lean` the same assembly gives

    1 − 1/r − (4/π²)·[1/(2H − 1) + (1/2^t + 1/r)(6 + t)/2] − 1/2^n − 1/2^(q+t) ≤ a3CoverageMass r n q t d φ

(`a3CoverageMass_lower_sharp`), with the half-bin offset `φ = halfBinOffset (q+t) t`, for every `d` with `r ∤ d`.
R17's two failure terms are multiplied by `4/π²`; the last two terms are the additive errors of (K′).
The averaged right term (`sum_rightTailBound_le_sharp`) reuses R17's `sum_rightTailBound_le` as it stands.

At the A3 parameters (order, 265, 203, 12, H = 256), with `3.14 < π` (`Real.pi_gt_d2`), the bound is
`≥ 0.99831 > 9983/10000` (`a3CoverageMass_secp_sharp`). R17's `a3CoverageMass_secp` gives 99/100 (0.99585).
-/

namespace ShorECDLP.Paper2607_13816
open scoped BigOperators
noncomputable section

/-! ## The averaged right term -/

/-- The averaged sharp right failure: for `r ∤ d`, the per-`k` right failures `(4/π²)·h(a(d·k mod r)) + 1/2^(q+t)`
sum to at most `(4/π²)·(r/2^t + 1)(6 + t)/2 + r/2^(q+t)`. From R17's `sum_rightTailBound_le`. -/
theorem sum_rightTailBound_le_sharp (r q t d : ℕ) [Fact (Nat.Prime r)] (hr2 : r ≠ 2) (hd : ¬ r ∣ d) :
    ∑ k : Fin r, (4 / Real.pi^2 * rightTailBound ((2:ℝ)^t) (rightBinPosition r q t ((d * k.val) % r)) +
        1 / (2:ℝ)^(q+t)) ≤
      4 / Real.pi^2 * (((r:ℝ)/2^t + 1) * (6 + t) / 2) + (r:ℝ) / (2:ℝ)^(q+t) := by
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  have h := sum_rightTailBound_le r q t d hr2 hd
  have hp : 0 ≤ 4 / Real.pi^2 := by positivity
  have hm := mul_le_mul_of_nonneg_left h hp
  have he : (r:ℝ) * (1 / (2:ℝ)^(q+t)) = (r:ℝ) / (2:ℝ)^(q+t) := by ring
  linarith

/-! ## Assembly -/

/-- The one-round A3 coverage bound with the sharp kernel constant, for every `d` with `r ∤ d`:
`1 − 1/r − (4/π²)·[1/(2H − 1) + (1/2^t + 1/r)(6 + t)/2] − 1/2^n − 1/2^(q+t) ≤
a3CoverageMass r n q t d (halfBinOffset (q+t) t)`. Same hypotheses as R17's `a3CoverageMass_lower`. -/
theorem a3CoverageMass_lower_sharp (r n q t d H : ℕ) [Fact (Nat.Prime r)] (hr2 : r ≠ 2) (hd : ¬ r ∣ d)
    (hH : 1 ≤ H) (hHn : 2*r*H < 2^n) :
    1 - 1/(r:ℝ) - 4 / Real.pi^2 * (1/(2*(H:ℝ) - 1) + (1/(2:ℝ)^t + 1/r) * (6 + t) / 2)
        - 1/(2:ℝ)^n - 1/(2:ℝ)^(q+t) ≤
      a3CoverageMass r n q t d (halfBinOffset (q+t) t) := by
  classical
  have hp : Nat.Prime r := Fact.out
  have hr := hp.pos
  have hrR : (0:ℝ) < r := by exact_mod_cast hr
  have hHR : (1:ℝ) ≤ H := by exact_mod_cast hH
  have hc0 : 0 ≤ 4 / Real.pi^2 := by positivity
  have hL0 : 0 ≤ 1/(2*(H:ℝ) - 1) := div_nonneg zero_le_one (by linarith)
  have hεL0 : 0 ≤ 4 / Real.pi^2 * (1/(2*(H:ℝ) - 1)) + 1/(2:ℝ)^n := by positivity
  let S : Finset (Fin r) := Finset.univ.filter (fun k : Fin r => k.val ≠ 0)
  let g : Fin r → ℝ := fun k =>
    4 / Real.pi^2 * rightTailBound ((2:ℝ)^t) (rightBinPosition r q t ((d*k.val) % r)) + 1/(2:ℝ)^(q+t)
  have hg0 : ∀ k, 0 ≤ g k := fun k => by
    have := rightTailBound_nonneg _ _ (rightBinPosition_nonneg r q t ((d*k.val) % r))
      (rightBinPosition_lt r q t ((d*k.val) % r) hr).le
    dsimp only [g]
    positivity
  have hcard : (S.card : ℝ) = (r:ℝ) - 1 := by
    have he : S = Finset.univ.erase (⟨0,hr⟩ : Fin r) := by
      ext k
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
      constructor
      · intro hn he; exact hn (congrArg Fin.val he)
      · intro hn he; exact hn (Fin.ext he)
    rw [he, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
      Nat.cast_sub (by omega), Nat.cast_one]
  have hterm : ∀ k ∈ S, 1 - (4 / Real.pi^2 * (1/(2*(H:ℝ) - 1)) + 1/(2:ℝ)^n) - g k ≤
      leftWindowMass r n H k.val * rightWindowMass r q t ((d*k.val) % r) (halfBinOffset (q+t) t) := by
    intro k hk
    have hk0 : k.val ≠ 0 := (Finset.mem_filter.mp hk).2
    have hL := leftWindowMass_ge_sharp r n H k.val (Nat.pos_of_ne_zero hk0) k.isLt hH hHn
    have hR := rightWindowMass_ge_sharp r q t ((d*k.val) % r) hr
    have hL1 := leftWindowMass_le_one r n H k.val
    have hR1 := rightWindowMass_le_one r q t ((d*k.val) % r) (halfBinOffset (q+t) t)
    have hF : leftWindowMass r n H k.val + rightWindowMass r q t ((d*k.val) % r) (halfBinOffset (q+t) t) - 1 ≤
        leftWindowMass r n H k.val * rightWindowMass r q t ((d*k.val) % r) (halfBinOffset (q+t) t) := by
      nlinarith
    dsimp only [g]
    linarith
  have hsumS : ∑ k ∈ S, g k ≤
      4 / Real.pi^2 * (((r:ℝ)/2^t + 1) * (6 + t) / 2) + (r:ℝ) / (2:ℝ)^(q+t) := by
    calc ∑ k ∈ S, g k ≤ ∑ k : Fin r, g k :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun k _ _ => hg0 k)
      _ ≤ 4 / Real.pi^2 * (((r:ℝ)/2^t + 1) * (6 + t) / 2) + (r:ℝ) / (2:ℝ)^(q+t) :=
          sum_rightTailBound_le_sharp r q t d hr2 hd
  have hwin := a3CoverageMass_ge_windows r n q t d H (halfBinOffset (q+t) t) hHn
  have hlow : ∑ k ∈ S, (1 - (4 / Real.pi^2 * (1/(2*(H:ℝ) - 1)) + 1/(2:ℝ)^n) - g k) ≤
      ∑ k ∈ S, leftWindowMass r n H k.val * rightWindowMass r q t ((d*k.val) % r) (halfBinOffset (q+t) t) :=
    Finset.sum_le_sum hterm
  have hlin : ∑ k ∈ S, (1 - (4 / Real.pi^2 * (1/(2*(H:ℝ) - 1)) + 1/(2:ℝ)^n) - g k) =
      (S.card:ℝ) * (1 - (4 / Real.pi^2 * (1/(2*(H:ℝ) - 1)) + 1/(2:ℝ)^n)) - ∑ k ∈ S, g k := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  have hexp : (1/(r:ℝ)) * (((r:ℝ) - 1) * (1 - (4 / Real.pi^2 * (1/(2*(H:ℝ) - 1)) + 1/(2:ℝ)^n)) -
        (4 / Real.pi^2 * (((r:ℝ)/2^t + 1) * (6 + t) / 2) + (r:ℝ) / (2:ℝ)^(q+t))) =
      1 - 1/(r:ℝ) - 4 / Real.pi^2 * (1/(2*(H:ℝ) - 1) + (1/(2:ℝ)^t + 1/r) * (6 + t) / 2)
        - 1/(2:ℝ)^n - 1/(2:ℝ)^(q+t) + (4 / Real.pi^2 * (1/(2*(H:ℝ) - 1)) + 1/(2:ℝ)^n) / r := by
    field_simp
    ring
  have hextra : 0 ≤ (4 / Real.pi^2 * (1/(2*(H:ℝ) - 1)) + 1/(2:ℝ)^n) / r := div_nonneg hεL0 hrR.le
  calc 1 - 1/(r:ℝ) - 4 / Real.pi^2 * (1/(2*(H:ℝ) - 1) + (1/(2:ℝ)^t + 1/r) * (6 + t) / 2)
        - 1/(2:ℝ)^n - 1/(2:ℝ)^(q+t)
      ≤ (1/(r:ℝ)) * (((r:ℝ) - 1) * (1 - (4 / Real.pi^2 * (1/(2*(H:ℝ) - 1)) + 1/(2:ℝ)^n)) -
          (4 / Real.pi^2 * (((r:ℝ)/2^t + 1) * (6 + t) / 2) + (r:ℝ) / (2:ℝ)^(q+t))) := by
        rw [hexp]; linarith
    _ ≤ (1/(r:ℝ)) * ∑ k ∈ S, (1 - (4 / Real.pi^2 * (1/(2*(H:ℝ) - 1)) + 1/(2:ℝ)^n) - g k) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [hlin, hcard]
        linarith
    _ ≤ (1/(r:ℝ)) * ∑ k ∈ S,
          leftWindowMass r n H k.val * rightWindowMass r q t ((d*k.val) % r) (halfBinOffset (q+t) t) :=
        mul_le_mul_of_nonneg_left hlow (by positivity)
    _ ≤ a3CoverageMass r n q t d (halfBinOffset (q+t) t) := hwin

/-! ## The A3 numbers -/

/-- R17′: one round of A3 covers the true logarithm with probability at least 9983/10000, at the A3 parameters
(order, left 265 bits, right 215 bits declaring the top 203, H = 256), for every `d` with `order ∤ d`.
R17's `a3CoverageMass_secp` gives 99/100. -/
theorem a3CoverageMass_secp_sharp (d : ℕ) (hd : ¬ ShorECDLP.order ∣ d) :
    (9983:ℝ)/10000 ≤ a3CoverageMass ShorECDLP.order 265 203 12 d (halfBinOffset 215 12) := by
  letI : Fact (Nat.Prime ShorECDLP.order) := ⟨ShorECDLP.Secp256k1.order_prime⟩
  -- the numeric side facts first, while no hypothesis mentions `a3CoverageMass`
  have ho : (2:ℝ)^255 ≤ (ShorECDLP.order:ℝ) := by exact_mod_cast order_ge_two_pow_255
  have h255 : (0:ℝ) < (2:ℝ)^255 := by positivity
  have hinv : 1/(ShorECDLP.order:ℝ) ≤ 1/(2:ℝ)^255 := one_div_le_one_div_of_le h255 ho
  have hinv0 : 0 ≤ 1/(ShorECDLP.order:ℝ) := div_nonneg zero_le_one (Nat.cast_nonneg _)
  have h265 : 1/(2:ℝ)^265 ≤ 1/(2:ℝ)^255 :=
    one_div_le_one_div_of_le h255 (pow_le_pow_right₀ (by norm_num) (by norm_num))
  have hpi : (3.14:ℝ) < Real.pi := Real.pi_gt_d2
  have hc : 4 / Real.pi^2 ≤ 4 / (3.14:ℝ)^2 := by
    apply div_le_div_of_nonneg_left (by norm_num) (by norm_num)
    exact pow_le_pow_left₀ (by norm_num) hpi.le 2
  have hX0 : 0 ≤ 1/(2*(256:ℝ) - 1) + (1/(2:ℝ)^12 + 1/(ShorECDLP.order:ℝ)) * (6 + 12) / 2 := by
    have : (0:ℝ) ≤ 1/(2*(256:ℝ) - 1) + 1/(2:ℝ)^12 * (6 + 12) / 2 := by norm_num
    nlinarith
  have hX : 1/(2*(256:ℝ) - 1) + (1/(2:ℝ)^12 + 1/(ShorECDLP.order:ℝ)) * (6 + 12) / 2 ≤
      1/(2*(256:ℝ) - 1) + (1/(2:ℝ)^12 + 1/(2:ℝ)^255) * (6 + 12) / 2 := by
    linarith
  have hcX : 4 / Real.pi^2 * (1/(2*(256:ℝ) - 1) + (1/(2:ℝ)^12 + 1/(ShorECDLP.order:ℝ)) * (6 + 12) / 2) ≤
      4 / (3.14:ℝ)^2 * (1/(2*(256:ℝ) - 1) + (1/(2:ℝ)^12 + 1/(2:ℝ)^255) * (6 + 12) / 2) :=
    mul_le_mul hc hX hX0 (by norm_num)
  have hnum : (9983:ℝ)/10000 ≤ 1 - 1/(2:ℝ)^255 -
      4 / (3.14:ℝ)^2 * (1/(2*(256:ℝ) - 1) + (1/(2:ℝ)^12 + 1/(2:ℝ)^255) * (6 + 12) / 2) -
      1/(2:ℝ)^255 - 1/(2:ℝ)^215 := by
    norm_num
  have e256 : ((256:ℕ):ℝ) = 256 := by norm_num
  have e12 : ((12:ℕ):ℝ) = 12 := by norm_num
  have e215 : (2:ℝ)^(203+12) = (2:ℝ)^215 := rfl
  have h := a3CoverageMass_lower_sharp ShorECDLP.order 265 203 12 d 256 order_ne_two hd (by norm_num)
    a3LeftCondition
  rw [e256, e12, e215] at h
  refine le_trans ?_ h
  -- keep `2^265` opaque: it is above Lean's exponent-evaluation threshold of 256
  generalize (2:ℝ)^265 = A at h265 ⊢
  linarith

end
end ShorECDLP.Paper2607_13816
