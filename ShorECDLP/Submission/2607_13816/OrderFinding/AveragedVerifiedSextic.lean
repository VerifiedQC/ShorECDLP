import ShorECDLP.Submission.«2607_13816».OrderFinding.AveragedKernelSextic
import ShorECDLP.Submission.«2607_13816».OrderFinding.ResidueMoments
import ShorECDLP.Submission.«2607_13816».OrderFinding.AveragedVerified

/-!
# The averaged per-round success bound, stage 2 (A2)

Each nearest-bin factor is at least `sexticFactor u = 1 - (π²/3)u + (2π⁴/45)u² - (π⁶/315)u³`,
with `u = centSq/r² ≤ 1/4` (`geom_average_sextic`). On `[0, 1/4]`, `sexticFactor ≤ 1 = sexticFactor 0`,
so multiplying the residue by any `c` can only raise its sum (`sum_fin_mul_mod_ge`). The residue
moments give `(2/r) Σ_j sexticFactor(u_j) - 1 - 1/r ≥ 1 - π²/18 + π⁴/900 - π⁶/70560 - 2/r`,
for every `d`. For secp256k1, `secpSuccessBound_avg_sextic_numeric` gives `273/500 = 0.546`.
-/

namespace ShorECDLP.Paper2607_13816
open ShorECDLP.Quantum.PhaseEstimation ShorECDLP.Secp256k1
open scoped BigOperators
noncomputable section

/-- The stage-2 lower bound on one nearest-bin factor, as a function of `u = δ²`. -/
def sexticFactor (u : ℝ) : ℝ := 1 - Real.pi^2/3*u + 2*Real.pi^4/45*u^2 - Real.pi^6/315*u^3

theorem sexticFactor_zero : sexticFactor 0 = 1 := by
  unfold sexticFactor
  ring

theorem sexticFactor_le_one {u : ℝ} (hu0 : 0 ≤ u) (hu : u ≤ 1/4) : sexticFactor u ≤ 1 := by
  unfold sexticFactor
  have hpi := Real.pi_lt_d2
  have hpp := Real.pi_pos
  have hp2 : Real.pi^2 < 10 := by nlinarith
  have hp2n : 0 ≤ Real.pi^2 := by positivity
  have hpu : Real.pi^2 * u ≤ Real.pi^2/4 := by nlinarith
  have h1 : 2*Real.pi^4/45*u ≤ Real.pi^2/3 := by
    have : 2*Real.pi^4/45*u = 2*Real.pi^2/45*(Real.pi^2*u) := by ring
    rw [this]
    have : 2*Real.pi^2/45*(Real.pi^2*u) ≤ 2*Real.pi^2/45*(Real.pi^2/4) :=
      mul_le_mul_of_nonneg_left hpu (by positivity)
    nlinarith
  have h2 : 2*Real.pi^4/45*u^2 ≤ Real.pi^2/3*u := by
    have : 2*Real.pi^4/45*u^2 = (2*Real.pi^4/45*u)*u := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_right h1 hu0
  have h3 : 0 ≤ Real.pi^6/315*u^3 := by positivity
  linarith

theorem centSq_div_le (r j : ℕ) (hr : 0 < r) :
    0 ≤ (centSq r j : ℝ)/(r:ℝ)^2 ∧ (centSq r j : ℝ)/(r:ℝ)^2 ≤ 1/4 := by
  have hrR : (0:ℝ) < (r:ℝ)^2 := by positivity
  refine ⟨by positivity, ?_⟩
  rw [div_le_iff₀ hrR]
  have h := four_mul_centSq_le r j
  have h' : (4:ℝ) * (centSq r j : ℝ) ≤ (r:ℝ)^2 := by exact_mod_cast h
  linarith

/-- The nearest-bin factor at numerator `j`, stage 2. -/
theorem nearestBin_factor_sextic (r p j : ℕ) (hr : 0 < r) :
    sexticFactor ((centSq r ((2^p * j) % r) : ℝ)/(r:ℝ)^2) ≤
      Complex.normSq (paperPhaseAmplitude p ((j:ℝ)/r) ((2*2^p*j + r)/(2*r))) := by
  have hv : (2*2^p*j + r)/(2*r) = (2*(2^p*j) + r)/(2*r) := by rw [Nat.mul_assoc]
  have hrR : (r:ℝ) ≠ 0 := by positivity
  have hoff : ((2^p:ℕ):ℝ) * ((j:ℝ)/r) - ((((2*2^p*j + r)/(2*r) : ℕ)) : ℝ) =
      (((2^p*j : ℕ) : ℝ) - (r:ℝ) * ((((2*(2^p*j) + r)/(2*r) : ℕ)) : ℝ))/r := by
    rw [hv]
    push_cast
    field_simp
  have hsq : (((2^p:ℕ):ℝ) * ((j:ℝ)/r) - ((((2*2^p*j + r)/(2*r) : ℕ)) : ℝ))^2 =
      (centSq r ((2^p*j)%r) : ℝ)/(r:ℝ)^2 := by
    rw [hoff, div_pow, peak_offset_sq r (2^p*j) hr]
  have hu := (centSq_div_le r ((2^p*j)%r) hr).2
  have h := paperPhaseAmplitude_sextic p ((j:ℝ)/r) ((2*2^p*j + r)/(2*r)) (by rw [hsq]; exact hu)
  calc sexticFactor ((centSq r ((2^p * j) % r) : ℝ)/(r:ℝ)^2)
      = 1 - Real.pi^2/3*(((2^p:ℕ):ℝ) * ((j:ℝ)/r) - ((((2*2^p*j + r)/(2*r) : ℕ)) : ℝ))^2 +
          2*Real.pi^4/45*(((2^p:ℕ):ℝ) * ((j:ℝ)/r) - ((((2*2^p*j + r)/(2*r) : ℕ)) : ℝ))^4 -
          Real.pi^6/315*(((2^p:ℕ):ℝ) * ((j:ℝ)/r) - ((((2*2^p*j + r)/(2*r) : ℕ)) : ℝ))^6 := by
        rw [← hsq]
        unfold sexticFactor
        ring
    _ ≤ _ := h

theorem paperPeak_factor_sextic (r n : ℕ) (hn : r < 2^n) (k : Fin r) :
    sexticFactor ((centSq r ((2^n * k.val) % r) : ℝ)/(r:ℝ)^2) ≤
      Complex.normSq (paperPhaseAmplitude n ((k.val:ℝ)/r) (paperPeak r n hn k).val) :=
  nearestBin_factor_sextic r n k.val (by have := k.isLt; omega)

theorem reducedPeak_factor_sextic (r m : ℕ) (l : Fin r) :
    sexticFactor ((centSq r ((2^m * l.val) % r) : ℝ)/(r:ℝ)^2) ≤
      Complex.normSq (paperPhaseAmplitude m ((l.val:ℝ)/r) (reducedPeak r m l).val) := by
  rw [reducedPeak_amplitude]
  exact nearestBin_factor_sextic r m l.val (by have := l.isLt; omega)

/-- The uniform residue average of `sexticFactor`, bounded below by the residue moments. -/
theorem sum_fin_sexticFactor_ge (r : ℕ) (hr : 0 < r) (hodd : r % 2 = 1) :
    (r:ℝ) - Real.pi^2/3*(((r:ℝ)^3 - r)/12)/(r:ℝ)^2 +
        2*Real.pi^4/45*((r:ℝ)*((r:ℝ)^2-1)*(3*(r:ℝ)^2-7)/240)/(r:ℝ)^4 -
        Real.pi^6/315*((r:ℝ)^7/448)/(r:ℝ)^6 ≤
      ∑ k : Fin r, sexticFactor ((centSq r k.val : ℝ)/(r:ℝ)^2) := by
  have hr2 : (0:ℝ) < (r:ℝ)^2 := by positivity
  have hm2 := sum_fin_centSq r hodd
  have hm4 := sum_fin_centSq_sq r hodd
  have hm6 := sum_fin_centSq_cube_le r hodd
  have hexp : ∑ k : Fin r, sexticFactor ((centSq r k.val : ℝ)/(r:ℝ)^2) =
      (r:ℝ) - Real.pi^2/3*(∑ k : Fin r, (centSq r k.val : ℝ))/(r:ℝ)^2 +
        2*Real.pi^4/45*(∑ k : Fin r, ((centSq r k.val : ℝ))^2)/(r:ℝ)^4 -
        Real.pi^6/315*(∑ k : Fin r, ((centSq r k.val : ℝ))^3)/(r:ℝ)^6 := by
    unfold sexticFactor
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, Finset.sum_div,
      Finset.mul_sum, div_pow]
    apply congrArg₂ _ (congrArg₂ _ (congrArg₂ _ rfl ?_) ?_) ?_ <;>
      apply Finset.sum_congr rfl <;> intro k _ <;> field_simp
  rw [hexp, hm2, hm4]
  have h6 : Real.pi^6/315*(∑ k : Fin r, ((centSq r k.val : ℝ))^3)/(r:ℝ)^6 ≤
      Real.pi^6/315*((r:ℝ)^7/448)/(r:ℝ)^6 := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact mul_le_mul_of_nonneg_left hm6 (by positivity)
  linarith

/-- Stage 2 of A2: the sextic averaged bound on the coverage mass, for every `d`. -/
theorem reducedCoverageMass_lower_avg_sextic (r n m d : Nat) [Fact (Nat.Prime r)]
    (hodd : r % 2 = 1) (hprecision : r<2^n) :
    1 - Real.pi^2/18 + Real.pi^4/900 - Real.pi^6/70560 - 2/(r:ℝ) ≤ reducedCoverageMass r n m d := by
  classical
  have hr := (Fact.out : Nat.Prime r).pos
  have hrR : (0:ℝ) < r := by exact_mod_cast hr
  have hr1 : (1:ℝ) ≤ r := by exact_mod_cast hr
  let S : Finset (Fin r) := Finset.univ.filter (fun k : Fin r => k.val ≠ 0)
  let a : Fin r → ℝ := fun k =>
    Complex.normSq (paperPhaseAmplitude n ((k.val:ℝ)/r) (paperPeak r n hprecision k).val)
  let b : Fin r → ℝ := fun k =>
    Complex.normSq (paperPhaseAmplitude m ((((d*k.val)%r:Nat):ℝ)/r)
      (reducedPeak r m (paperCharacterProduct d k)).val)
  let g : ℕ → ℝ := fun j => sexticFactor ((centSq r j : ℝ)/(r:ℝ)^2)
  have hg0 : g 0 = 1 := by
    simp only [g, centSq_zero r hr, Nat.cast_zero, zero_div, sexticFactor_zero]
  have hg : ∀ j, g j ≤ g 0 := by
    intro j
    rw [hg0]
    exact sexticFactor_le_one (centSq_div_le r j hr).1 (centSq_div_le r j hr).2
  have ha1 : ∀ k, a k ≤ 1 := fun k => (paperPhaseAmplitude_bounds _ _ _).2
  have hb1 : ∀ k, b k ≤ 1 := fun k => (paperPhaseAmplitude_bounds _ _ _).2
  have ha : ∀ k : Fin r, g ((2^n * k.val) % r) ≤ a k :=
    fun k => paperPeak_factor_sextic r n hprecision k
  have hb : ∀ k : Fin r, g (((2^m * d) * k.val) % r) ≤ b k := by
    intro k
    have h := reducedPeak_factor_sextic r m (paperCharacterProduct d k)
    have he : (2^m * (paperCharacterProduct d k).val) % r = ((2^m * d) * k.val) % r := by
      change (2^m * ((d*k.val)%r)) % r = _
      rw [Nat.mul_mod_mod, Nat.mul_assoc]
    rw [he] at h
    exact h
  have hS : S = Finset.univ.erase (⟨0,hr⟩ : Fin r) := by
    ext k
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
    constructor
    · intro hn he; exact hn (congrArg Fin.val he)
    · intro hn he; exact hn (Fin.ext he)
  have hcard : (S.card : ℝ) = (r:ℝ) - 1 := by
    rw [hS, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
      Nat.cast_sub (by omega), Nat.cast_one]
  set G : ℝ := ∑ k : Fin r, g k.val with hGdef
  have hsumS : ∀ c : ℕ, G - 1 ≤ ∑ k ∈ S, g ((c * k.val) % r) := by
    intro c
    have hfull := sum_fin_mul_mod_ge r c g hg
    have hsplit := Finset.add_sum_erase Finset.univ (fun k : Fin r => g ((c * k.val) % r))
      (Finset.mem_univ (⟨0,hr⟩ : Fin r))
    simp only [Nat.mul_zero, Nat.zero_mod, hg0] at hsplit
    rw [hS]
    linarith
  have hab : ∑ k ∈ S, (g ((2^n * k.val) % r) + g (((2^m * d) * k.val) % r) - 1) ≤
      ∑ k ∈ S, a k * b k := by
    apply Finset.sum_le_sum
    intro k _
    have h4 := frechet_mul (a k) (b k) (ha1 k) (hb1 k)
    linarith [ha k, hb k]
  have hlin : ∑ k ∈ S, (g ((2^n * k.val) % r) + g (((2^m * d) * k.val) % r) - 1) =
      ∑ k ∈ S, g ((2^n * k.val) % r) + ∑ k ∈ S, g (((2^m * d) * k.val) % r) - (S.card:ℝ) := by
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hT : 2*(G - 1) - ((r:ℝ) - 1) ≤ ∑ k ∈ S, a k * b k := by
    rw [hlin, hcard] at hab
    linarith [hsumS (2^n), hsumS (2^m * d)]
  have hpeak : (1/(r:ℝ)) * ∑ k ∈ S, a k * b k ≤ reducedCoverageMass r n m d :=
    reducedCoverageMass_ge_peakSum r n m d hprecision
  have hG := sum_fin_sexticFactor_ge r hr hodd
  -- the closing inequality in `r`
  set L : ℝ := (r:ℝ) - Real.pi^2/3*(((r:ℝ)^3 - r)/12)/(r:ℝ)^2 +
      2*Real.pi^4/45*((r:ℝ)*((r:ℝ)^2-1)*(3*(r:ℝ)^2-7)/240)/(r:ℝ)^4 -
      Real.pi^6/315*((r:ℝ)^7/448)/(r:ℝ)^6 with hL
  have hLG : L ≤ G := hG
  have hpi4 : Real.pi^4 < 270 := by
    have hpi := Real.pi_lt_d2
    have hpp := Real.pi_pos
    have : Real.pi^2 < 10 := by nlinarith
    nlinarith
  have hclose : 1 - Real.pi^2/18 + Real.pi^4/900 - Real.pi^6/70560 - 2/(r:ℝ) ≤
      (1/(r:ℝ)) * (2*(L - 1) - ((r:ℝ) - 1)) := by
    have hid : (1/(r:ℝ)) * (2*(L - 1) - ((r:ℝ) - 1)) -
        (1 - Real.pi^2/18 + Real.pi^4/900 - Real.pi^6/70560 - 2/(r:ℝ)) =
        ((r:ℝ)^2 * ((r:ℝ) - Real.pi^4/270) + Real.pi^2/18*(r:ℝ)^2 + 7*Real.pi^4/2700)/(r:ℝ)^4 := by
      rw [hL]
      field_simp
      ring
    have hnum : 0 ≤ ((r:ℝ)^2 * ((r:ℝ) - Real.pi^4/270) + Real.pi^2/18*(r:ℝ)^2 +
        7*Real.pi^4/2700)/(r:ℝ)^4 := by
      apply div_nonneg _ (by positivity)
      have : 0 ≤ (r:ℝ) - Real.pi^4/270 := by linarith
      positivity
    linarith
  calc 1 - Real.pi^2/18 + Real.pi^4/900 - Real.pi^6/70560 - 2/(r:ℝ)
      ≤ (1/(r:ℝ)) * (2*(L - 1) - ((r:ℝ) - 1)) := hclose
    _ ≤ (1/(r:ℝ)) * (2*(G - 1) - ((r:ℝ) - 1)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        linarith
    _ ≤ (1/(r:ℝ)) * ∑ k ∈ S, a k * b k := mul_le_mul_of_nonneg_left hT (by positivity)
    _ ≤ reducedCoverageMass r n m d := hpeak

/-- Stage 2 of A2 for secp256k1, with the hypotheses of `reducedVerifiedMass_lower`. -/
theorem reducedVerifiedMass_lower_avg_sextic (Q : Point) (d : Nat) (hQd : Q=d • G) :
    1 - Real.pi^2/18 + Real.pi^4/900 - Real.pi^6/70560 - 2/(order:ℝ) ≤ reducedVerifiedMass Q d := by
  letI : Fact (Nat.Prime order) := ⟨order_prime⟩
  rw [reducedVerifiedMass_eq Q d hQd]
  exact reducedCoverageMass_lower_avg_sextic order 256 208 d order_odd reducedLeftPrecision_order

/-- `273/500 = 0.546 ≤ 1 - π²/18 + π⁴/900 - π⁶/70560 - 2/order`, from `3.1415 < π < 3.1416`. -/
theorem secpSuccessBound_avg_sextic_numeric :
    (273:ℝ)/500 ≤ 1 - Real.pi^2/18 + Real.pi^4/900 - Real.pi^6/70560 - 2/(order:ℝ) := by
  have ho : (100000:ℝ) ≤ order := by exact_mod_cast (show 100000 ≤ order by decide +kernel)
  have hlo := Real.pi_gt_d4
  have hhi := Real.pi_lt_d4
  have hpp := Real.pi_pos
  have h2 : Real.pi^2 < (3.1416:ℝ)^2 := pow_lt_pow_left₀ hhi hpp.le (by norm_num)
  have h4 : (3.1415:ℝ)^4 < Real.pi^4 := pow_lt_pow_left₀ hlo (by norm_num) (by norm_num)
  have h6 : Real.pi^6 < (3.1416:ℝ)^6 := pow_lt_pow_left₀ hhi hpp.le (by norm_num)
  have h2' : Real.pi^2 < 98697/10000 := by norm_num at h2; linarith
  have h4' : 973976/10000 < Real.pi^4 := by norm_num at h4; linarith
  have h6' : Real.pi^6 < 961426/1000 := by norm_num at h6; linarith
  have hinv : 2/(order:ℝ) ≤ 2/100000 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) ho
  linarith

theorem reducedVerifiedMass_lower_avg_sextic_numeric (Q : Point) (d : Nat) (hQd : Q=d • G) :
    (273:ℝ)/500 ≤ reducedVerifiedMass Q d :=
  secpSuccessBound_avg_sextic_numeric.trans (reducedVerifiedMass_lower_avg_sextic Q d hQd)

end
end ShorECDLP.Paper2607_13816
