import ShorECDLP.Submission.«2607_13816».OrderFinding.AveragedKernel
import ShorECDLP.Submission.«2607_13816».OrderFinding.ResidueAverage
import ShorECDLP.Submission.«2607_13816».OrderFinding.ReducedVerified

/-!
# The averaged per-round success bound, stage 1 (A2, lemmas L4 and L5)

`reducedCoverageMass_lower` bounds each nearest-bin factor by `4/π²` separately. Here the two
factors `a_k, b_k ∈ [0, 1]` of character `k ≠ 0` are kept, and

* Fréchet (L4): `a_k b_k ≥ a_k + b_k - 1`;
* L1: `a_k ≥ 1 - (π²/3)·centSq r (2^n k mod r)/r²`, and the same for `b_k` with `2^m d k`;
* L2 and L3: summed over `k`, each centred residue sum is at most `(r³ - r)/12`.

So the coverage mass is at least `1 - π²/18 - 1/r`, for every `d`. The `k = 0` term is dropped
and costs `1/r`. For secp256k1 this is `reducedVerifiedMass_lower_avg`, with the same hypotheses
as `reducedVerifiedMass_lower`, and `secpSuccessBound_avg_numeric` gives `1129/2500 = 0.4516`.
-/

namespace ShorECDLP.Paper2607_13816
open ShorECDLP.Quantum.PhaseEstimation ShorECDLP.Secp256k1
open scoped BigOperators
noncomputable section

/-- The nearest-bin factor at numerator `j`, with the sample `(2·2^p·j + r)/(2r)`. -/
theorem nearestBin_factor_lower (r p j : ℕ) (hr : 0 < r) :
    1 - Real.pi^2/3 * ((centSq r ((2^p * j) % r) : ℝ)/(r:ℝ)^2) ≤
      Complex.normSq (paperPhaseAmplitude p ((j:ℝ)/r) ((2*2^p*j + r)/(2*r))) := by
  have h := (paperPhaseAmplitude_bounds p ((j:ℝ)/r) ((2*2^p*j + r)/(2*r))).1
  have hv : (2*2^p*j + r)/(2*r) = (2*(2^p*j) + r)/(2*r) := by rw [Nat.mul_assoc]
  have hrR : (r:ℝ) ≠ 0 := by positivity
  have hoff : ((2^p:ℕ):ℝ) * ((j:ℝ)/r) - ((((2*2^p*j + r)/(2*r) : ℕ)) : ℝ) =
      (((2^p*j : ℕ) : ℝ) - (r:ℝ) * ((((2*(2^p*j) + r)/(2*r) : ℕ)) : ℝ))/r := by
    rw [hv]
    push_cast
    field_simp
  rw [hoff, div_pow, peak_offset_sq r (2^p*j) hr] at h
  exact h

theorem paperPeak_factor_lower (r n : ℕ) (hn : r < 2^n) (k : Fin r) :
    1 - Real.pi^2/3 * ((centSq r ((2^n * k.val) % r) : ℝ)/(r:ℝ)^2) ≤
      Complex.normSq (paperPhaseAmplitude n ((k.val:ℝ)/r) (paperPeak r n hn k).val) :=
  nearestBin_factor_lower r n k.val (by have := k.isLt; omega)

private theorem eigenvalue_sub_one_eq (phase : ℝ) : eigenvalue (phase-1)=eigenvalue phase := by
  unfold eigenvalue
  rw [Complex.exp_eq_exp_iff_exists_int]
  refine ⟨-1, ?_⟩
  push_cast
  ring

private theorem paperPhaseAmplitude_endpoint (precision : Nat) (phase : ℝ) :
    paperPhaseAmplitude precision phase (2^precision) = paperPhaseAmplitude precision phase 0 := by
  unfold paperPhaseAmplitude
  simp only [Nat.cast_zero, zero_div, sub_zero]
  have hN : ((2^precision:Nat):ℝ) ≠ 0 := by positivity
  simp only [div_self hN, eigenvalue_sub_one_eq]

/-- Wrapping the endpoint sample back to zero does not change the amplitude. -/
theorem reducedPeak_amplitude (r m : ℕ) (l : Fin r) (θ : ℝ) :
    paperPhaseAmplitude m θ (reducedPeak r m l).val =
      paperPhaseAmplitude m θ (reducedPeakRaw r m l) := by
  have hle := reducedPeakRaw_le r m l
  by_cases heq : reducedPeakRaw r m l = 2^m
  · simp only [reducedPeak, heq, Nat.mod_self]
    exact (paperPhaseAmplitude_endpoint m θ).symm
  · simp only [reducedPeak, Nat.mod_eq_of_lt (by omega : reducedPeakRaw r m l < 2^m)]

theorem reducedPeak_factor_lower (r m : ℕ) (l : Fin r) :
    1 - Real.pi^2/3 * ((centSq r ((2^m * l.val) % r) : ℝ)/(r:ℝ)^2) ≤
      Complex.normSq (paperPhaseAmplitude m ((l.val:ℝ)/r) (reducedPeak r m l).val) := by
  rw [reducedPeak_amplitude]
  exact nearestBin_factor_lower r m l.val (by have := l.isLt; omega)

/-- The coverage mass is at least the average over nonzero characters of the product of the two
nearest-bin factors: the per-`k` split of `reducedCoverageMass_lower`, with the product kept. -/
theorem reducedCoverageMass_ge_peakSum (r n m d : Nat) [Fact (Nat.Prime r)]
    (hprecision : r<2^n) :
    (1/(r:ℝ)) * ∑ k ∈ Finset.univ.filter (fun k : Fin r => k.val ≠ 0),
      Complex.normSq (paperPhaseAmplitude n ((k.val:ℝ)/r) (paperPeak r n hprecision k).val) *
      Complex.normSq (paperPhaseAmplitude m ((((d*k.val)%r:Nat):ℝ)/r)
        (reducedPeak r m (paperCharacterProduct d k)).val) ≤
    reducedCoverageMass r n m d := by
  classical
  let S : Finset (Fin r) := Finset.univ.filter (fun k => k.val ≠ 0)
  let peak := asymmetricPairPeak r n m d hprecision
  let term : Fin r → ℝ := fun k =>
    Complex.normSq (paperPhaseAmplitude n ((k.val:ℝ)/r) (paperPeak r n hprecision k).val) *
      Complex.normSq (paperPhaseAmplitude m ((((d*k.val)%r:Nat):ℝ)/r)
        (reducedPeak r m (paperCharacterProduct d k)).val)
  let f : (Fin (2^n) × Fin (2^m)) → ℝ := fun out =>
    if (d:ZMod r) ∈ reducedShiftCandidates r n m out
      then asymmetricPairMass r n m d out else 0
  have hf : ∀ out, 0 ≤ f out := by
    intro out
    dsimp [f]
    split
    · exact asymmetricPairMass_nonneg _ _ _ _ _
    · rfl
  have hp : ∀ k ∈ S, (1/(r:ℝ)) * term k ≤ f (peak k) := by
    intro k hk
    have hn : k.val ≠ 0 := (Finset.mem_filter.mp hk).2
    dsimp [f, peak]
    have hkz : (k.val : ZMod r) ≠ 0 := by
      intro hz
      have hv := congrArg ZMod.val hz
      simp only [ZMod.val_natCast_of_lt k.isLt, ZMod.val_zero] at hv
      exact hn hv
    have hm : (d:ZMod r) ∈ reducedShiftCandidates r n m
        (asymmetricPairPeak r n m d hprecision k) :=
      reducedShiftCandidates_correct r n m d hprecision k hkz
    rw [if_pos hm]
    unfold asymmetricPairMass
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact Finset.single_le_sum (f := fun i : Fin r =>
        Complex.normSq (paperPhaseAmplitude n ((i.val:ℝ)/r)
          (asymmetricPairPeak r n m d hprecision k).1.val) *
        Complex.normSq (paperPhaseAmplitude m ((((d*i.val)%r:Nat):ℝ)/r)
          (asymmetricPairPeak r n m d hprecision k).2.val))
      (fun i _ => mul_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _))
      (Finset.mem_univ k)
  calc
    (1/(r:ℝ)) * ∑ k ∈ S, term k = ∑ k ∈ S, (1/(r:ℝ)) * term k := Finset.mul_sum _ _ _
    _ ≤ ∑ k ∈ S, f (peak k) := Finset.sum_le_sum hp
    _ = ∑ out ∈ S.image peak, f out := by
      rw [Finset.sum_image]
      intro k _ l _ he
      exact asymmetricPairPeak_injective r n m d hprecision he
    _ ≤ ∑ out, f out := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ _) (fun out _ _ => hf out)
    _ = reducedCoverageMass r n m d := rfl

/-- L4 (Fréchet): for `a, b ≤ 1`, `a + b - 1 ≤ a b`. -/
theorem frechet_mul (a b : ℝ) (ha : a ≤ 1) (hb : b ≤ 1) : a + b - 1 ≤ a * b := by
  nlinarith

/-- L5: the averaged bound `1 - π²/18 - 1/r` on the coverage mass, for every `d`. -/
theorem reducedCoverageMass_lower_avg (r n m d : Nat) [Fact (Nat.Prime r)]
    (hodd : r % 2 = 1) (hprecision : r<2^n) :
    1 - Real.pi^2/18 - 1/(r:ℝ) ≤ reducedCoverageMass r n m d := by
  classical
  have hr := (Fact.out : Nat.Prime r).pos
  have hrR : (0:ℝ) < r := by exact_mod_cast hr
  let S : Finset (Fin r) := Finset.univ.filter (fun k : Fin r => k.val ≠ 0)
  let a : Fin r → ℝ := fun k =>
    Complex.normSq (paperPhaseAmplitude n ((k.val:ℝ)/r) (paperPeak r n hprecision k).val)
  let b : Fin r → ℝ := fun k =>
    Complex.normSq (paperPhaseAmplitude m ((((d*k.val)%r:Nat):ℝ)/r)
      (reducedPeak r m (paperCharacterProduct d k)).val)
  let s₁ : Fin r → ℝ := fun k => (centSq r ((2^n * k.val) % r) : ℝ)
  let s₂ : Fin r → ℝ := fun k => (centSq r (((2^m * d) * k.val) % r) : ℝ)
  have ha1 : ∀ k, a k ≤ 1 := fun k => (paperPhaseAmplitude_bounds _ _ _).2
  have hb1 : ∀ k, b k ≤ 1 := fun k => (paperPhaseAmplitude_bounds _ _ _).2
  have ha : ∀ k, 1 - Real.pi^2/3 * (s₁ k/(r:ℝ)^2) ≤ a k :=
    fun k => paperPeak_factor_lower r n hprecision k
  have hb : ∀ k, 1 - Real.pi^2/3 * (s₂ k/(r:ℝ)^2) ≤ b k := by
    intro k
    have h := reducedPeak_factor_lower r m (paperCharacterProduct d k)
    have he : (2^m * (paperCharacterProduct d k).val) % r = ((2^m * d) * k.val) % r := by
      change (2^m * ((d*k.val)%r)) % r = _
      rw [Nat.mul_mod_mod, Nat.mul_assoc]
    rw [he] at h
    exact h
  have hcard : (S.card : ℝ) = (r:ℝ) - 1 := by
    have he : S = Finset.univ.erase (⟨0,hr⟩ : Fin r) := by
      ext k
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
      constructor
      · intro hn he; exact hn (congrArg Fin.val he)
      · intro hn he; exact hn (Fin.ext he)
    rw [he, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
      Nat.cast_sub (by omega), Nat.cast_one]
  have hmom : ∀ c : ℕ, ∑ k ∈ S, (centSq r ((c * k.val) % r) : ℝ) ≤ ((r:ℝ)^3 - r)/12 := by
    intro c
    calc ∑ k ∈ S, (centSq r ((c * k.val) % r) : ℝ)
        ≤ ∑ k : Fin r, (centSq r ((c * k.val) % r) : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            (fun k _ _ => by positivity)
      _ ≤ ∑ k : Fin r, (centSq r k.val : ℝ) := sum_fin_centSq_mul_le r c
      _ = ((r:ℝ)^3 - r)/12 := sum_fin_centSq r hodd
  have hs₁ : ∑ k ∈ S, s₁ k ≤ ((r:ℝ)^3 - r)/12 := hmom (2^n)
  have hs₂ : ∑ k ∈ S, s₂ k ≤ ((r:ℝ)^3 - r)/12 := hmom (2^m * d)
  set c : ℝ := Real.pi^2/3/(r:ℝ)^2 with hc
  have hc0 : 0 ≤ c := by positivity
  have hab : ∑ k ∈ S, (1 - c * (s₁ k + s₂ k)) ≤ ∑ k ∈ S, a k * b k := by
    apply Finset.sum_le_sum
    intro k _
    have h4 := frechet_mul (a k) (b k) (ha1 k) (hb1 k)
    have h1 := ha k
    have h2 := hb k
    have hsplit : 1 - c * (s₁ k + s₂ k) =
        (1 - Real.pi^2/3 * (s₁ k/(r:ℝ)^2)) + (1 - Real.pi^2/3 * (s₂ k/(r:ℝ)^2)) - 1 := by
      rw [hc]; ring
    linarith
  have hlin : ∑ k ∈ S, (1 - c * (s₁ k + s₂ k)) =
      (S.card:ℝ) - c * (∑ k ∈ S, s₁ k + ∑ k ∈ S, s₂ k) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, ← Finset.mul_sum,
      Finset.sum_add_distrib]
  have hT : (r:ℝ) - 1 - c * (2*(((r:ℝ)^3 - r)/12)) ≤ ∑ k ∈ S, a k * b k := by
    rw [hlin, hcard] at hab
    have hle : c * (∑ k ∈ S, s₁ k + ∑ k ∈ S, s₂ k) ≤ c * (2*(((r:ℝ)^3 - r)/12)) :=
      mul_le_mul_of_nonneg_left (by linarith) hc0
    linarith
  have hpeak : (1/(r:ℝ)) * ∑ k ∈ S, a k * b k ≤ reducedCoverageMass r n m d :=
    reducedCoverageMass_ge_peakSum r n m d hprecision
  have hval : (1/(r:ℝ)) * ((r:ℝ) - 1 - c * (2*(((r:ℝ)^3 - r)/12))) =
      1 - Real.pi^2/18 - 1/(r:ℝ) + Real.pi^2/(18*(r:ℝ)^2) := by
    rw [hc]
    field_simp
    ring
  have hextra : 0 ≤ Real.pi^2/(18*(r:ℝ)^2) := by positivity
  calc 1 - Real.pi^2/18 - 1/(r:ℝ)
      ≤ (1/(r:ℝ)) * ((r:ℝ) - 1 - c * (2*(((r:ℝ)^3 - r)/12))) := by rw [hval]; linarith
    _ ≤ (1/(r:ℝ)) * ∑ k ∈ S, a k * b k := mul_le_mul_of_nonneg_left hT (by positivity)
    _ ≤ reducedCoverageMass r n m d := hpeak

/-- The secp256k1 group order is odd. -/
theorem order_odd : ShorECDLP.order % 2 = 1 := by
  decide +kernel

/-- Stage 1 of A2: the averaged single-trial bound, with the hypotheses of
`reducedVerifiedMass_lower`. It holds for every `d`, including `d ≡ 0`. -/
theorem reducedVerifiedMass_lower_avg (Q : Point) (d : Nat) (hQd : Q=d • G) :
    1 - Real.pi^2/18 - 1/(order:ℝ) ≤ reducedVerifiedMass Q d := by
  letI : Fact (Nat.Prime order) := ⟨order_prime⟩
  rw [reducedVerifiedMass_eq Q d hQd]
  exact reducedCoverageMass_lower_avg order 256 208 d order_odd reducedLeftPrecision_order

/-- `1129/2500 = 0.4516 ≤ 1 - π²/18 - 1/order`, from `π < 3.1416`. -/
theorem secpSuccessBound_avg_numeric :
    (1129:ℝ)/2500 ≤ 1 - Real.pi^2/18 - 1/(order:ℝ) := by
  have ho : (100000:ℝ) ≤ order := by exact_mod_cast (show 100000 ≤ order by decide +kernel)
  have hpi := Real.pi_lt_d4
  have hpp := Real.pi_pos
  have hp2 : Real.pi^2 < (3.1416:ℝ)^2 := by nlinarith
  have hp2' : Real.pi^2 < 98697/10000 := by norm_num at hp2; linarith
  have hinv : 1/(order:ℝ) ≤ 1/100000 := one_div_le_one_div_of_le (by norm_num) ho
  linarith

theorem reducedVerifiedMass_lower_avg_numeric (Q : Point) (d : Nat) (hQd : Q=d • G) :
    (1129:ℝ)/2500 ≤ reducedVerifiedMass Q d :=
  secpSuccessBound_avg_numeric.trans (reducedVerifiedMass_lower_avg Q d hQd)

end
end ShorECDLP.Paper2607_13816
