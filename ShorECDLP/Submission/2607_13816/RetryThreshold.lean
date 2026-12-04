import ShorECDLP.Framework.Repetition
import Mathlib.Tactic.NormNum

namespace ShorECDLP.Paper2607_13816

open ShorECDLP

/-- The sharp retry threshold given only the single-trial lower bound.
The universal quantifier includes the endpoint where that bound is attained. -/
theorem independentRetry_guarantee_iff (trials : ℕ) :
    (∀ p : ℝ, 163 / 1000 ≤ p → p ≤ 1 →
      99 / 100 ≤ independentRetrySuccessProbability p trials) ↔ 26 ≤ trials := by
  have mono : Monotone (independentRetrySuccessProbability (163 / 1000)) := by
    intro m n hmn
    unfold independentRetrySuccessProbability
    exact sub_le_sub_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) hmn) _
  constructor
  · intro guarantee
    by_contra! h
    have h25 := (guarantee (163 / 1000) le_rfl (by norm_num)).trans
      (mono (show trials ≤ 25 by omega))
    norm_num [independentRetrySuccessProbability] at h25
  · intro htrials p hp hp₁
    calc
      (99 / 100 : ℝ) ≤ independentRetrySuccessProbability (163 / 1000) 26 := by
        norm_num [independentRetrySuccessProbability]
      _ ≤ independentRetrySuccessProbability (163 / 1000) trials := mono htrials
      _ ≤ independentRetrySuccessProbability p trials :=
        independentRetrySuccessProbability_mono trials hp₁ hp

end ShorECDLP.Paper2607_13816
