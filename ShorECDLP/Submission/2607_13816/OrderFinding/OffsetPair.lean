import ShorECDLP.Submission.«2607_13816».OrderFinding.ReducedCoverage

/-!
# The offset two-axis law of the A3 single round (A3.1a)

The A3 round (`research/notes/A3-design.md` §5.1) measures `n` bits on the left axis and `m` bits on the
right axis, and adds a fixed phase offset `φ` to the right axis. Its ideal outcome law is

    P(x, y) = (1/r) Σ_{k < r} |A_n(k/r, x)|² · |A_m((d·k mod r)/r + φ, y)|²,

where `A_p(θ, v)` is `paperPhaseAmplitude p θ v`. This is `asymmetricPairMass` with `φ` added to the
right phase; `φ = 0` recovers it (`offsetPairMass_zero`). The law is nonnegative and has total mass 1
for every `φ`.

The A3 entry uses `r = order`, `n = 265`, `m = 215` and `φ = halfBinOffset 215 12 = (2^12 - 1)/2^216`.
-/

namespace ShorECDLP.Paper2607_13816
open scoped BigOperators
noncomputable section

/-- The two-axis character mixture with a fixed phase offset `φ` on the right axis. -/
def offsetPairMass (r n m d : Nat) (φ : ℝ) (out : Fin (2^n) × Fin (2^m)) : ℝ :=
  (1/(r:ℝ)) * ∑ k : Fin r,
    Complex.normSq (paperPhaseAmplitude n ((k.val:ℝ)/r) out.1.val) *
      Complex.normSq (paperPhaseAmplitude m ((((d*k.val)%r:Nat):ℝ)/r + φ) out.2.val)

/-- With no offset the law is the existing asymmetric pair law. -/
theorem offsetPairMass_zero (r n m d : Nat) (out : Fin (2^n) × Fin (2^m)) :
    offsetPairMass r n m d 0 out = asymmetricPairMass r n m d out := by
  simp only [offsetPairMass, asymmetricPairMass, add_zero]

theorem offsetPairMass_nonneg (r n m d : Nat) (φ : ℝ) (out : Fin (2^n) × Fin (2^m)) :
    0 ≤ offsetPairMass r n m d φ out := by
  unfold offsetPairMass
  apply mul_nonneg (by positivity)
  exact Finset.sum_nonneg (fun _ _ => mul_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _))

/-- The offset law is a probability law for every offset. -/
theorem offsetPairMass_total (r n m d : Nat) (φ : ℝ) (hr : 0 < r) :
    ∑ out : Fin (2^n) × Fin (2^m), offsetPairMass r n m d φ out = 1 := by
  unfold offsetPairMass
  rw [← Finset.mul_sum, Finset.sum_comm]
  have h (k : Fin r) :
      ∑ out : Fin (2^n) × Fin (2^m),
        Complex.normSq (paperPhaseAmplitude n ((k.val:ℝ)/r) out.1.val) *
        Complex.normSq (paperPhaseAmplitude m ((((d*k.val)%r:Nat):ℝ)/r + φ) out.2.val) = 1 := by
    rw [Fintype.sum_prod_type]
    simp only [← Finset.mul_sum, paperPhaseAmplitude_totalMass, mul_one]
  simp_rw [h]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  have hr' : (r:ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hr
  exact one_div_mul_cancel hr'

/-- Half a coarse bin minus half a fine bin, for an `m`-bit register that declares its top `m - t`
bits: `(2^t - 1)/2^(m+1)` (A3-design §3.3). -/
def halfBinOffset (m t : Nat) : ℝ := ((2:ℝ)^t - 1) / 2^(m+1)

/-- The A3 right offset φ₂ = (2^12 - 1)/2^216. -/
theorem halfBinOffset_a3 : halfBinOffset 215 12 = ((2:ℝ)^12 - 1) / 2^216 := rfl

/-! ## Declared words, candidates and the coverage mass

The right register has `q + t` bits and the decoder declares its top `q` bits (A3-design §1.5). The left
register has `n` bits and the decoder declares all of them. -/

/-- The declared right word: the top `q` bits of a `(q+t)`-bit right outcome. -/
def a3RightWord (t y : Nat) : Nat := y / 2^t

theorem a3RightWord_lt (q t : Nat) (y : Fin (2^(q+t))) : a3RightWord t y.val < 2^q := by
  unfold a3RightWord
  apply Nat.div_lt_of_lt_mul
  have h : 2^(q+t) = 2^t * 2^q := by rw [pow_add, Nat.mul_comm]
  exact h ▸ y.isLt

/-- The protected `wrappedShift` candidates on the full left word and the declared right word. -/
def a3Candidates (r n q t : Nat) (out : Fin (2^n) × Fin (2^(q+t))) : Finset (ZMod r) :=
  (wrappedNumeratorCandidates r q (a3RightWord t out.2.val)).image
    (fun (l : Nat) => (l : ZMod r) * (Quantum.OrderFinding.nearestNumerator r n out.1.val : ZMod r)⁻¹)

theorem a3Candidates_card (r n q t : Nat) (out : Fin (2^n) × Fin (2^(q+t))) :
    (a3Candidates r n q t out).card ≤ 2*(r/2^q+2) :=
  (Finset.card_image_le).trans (wrappedNumeratorCandidates_card _ _ _)

/-- Probability, under the offset law, that the candidate list contains the true logarithm `d`. -/
def a3CoverageMass (r n q t d : Nat) (φ : ℝ) : ℝ :=
  ∑ out : Fin (2^n) × Fin (2^(q+t)),
    if (d:ZMod r) ∈ a3Candidates r n q t out then offsetPairMass r n (q+t) d φ out else 0

/-! ## The acceptance windows and the reading lemmas (A3-design §1.2, §1.5) -/

/-- The left window of character `k`: the `2H` outcomes `U+1-H, …, U+H` around `U = ⌊2^n k/r⌋`. -/
def leftWindow (r n H k : Nat) : Finset (Fin (2^n)) :=
  Finset.univ.filter (fun x => 2^n*k/r + 1 ≤ x.val + H ∧ x.val ≤ 2^n*k/r + H)

/-- The right window of numerator `l`: the outcomes whose declared word is the nearest `q`-bit bin
`⌊2^q l/r + 1/2⌋` of `l/r`, taken mod `2^q`. -/
def rightWindow (r q t l : Nat) : Finset (Fin (2^(q+t))) :=
  Finset.univ.filter (fun y => a3RightWord t y.val = (2*2^q*l + r)/(2*r) % 2^q)

/-- Left reading lemma: when `2rH < 2^n`, every outcome of the left window decodes to `k`. -/
theorem leftWindow_decode (r n H k : Nat) (hr : 0 < r) (hH : 2*r*H < 2^n)
    (x : Fin (2^n)) (hx : x ∈ leftWindow r n H k) :
    Quantum.OrderFinding.nearestNumerator r n x.val = k := by
  have hx' := (Finset.mem_filter.mp hx).2
  have h1 : r * (2^n*k/r) ≤ 2^n*k := Nat.mul_div_le (2^n*k) r
  have h2 : 2^n*k < r * (2^n*k/r + 1) := Nat.lt_mul_div_succ (2^n*k) hr
  have h3 : r * (2^n*k/r + 1) ≤ r * (x.val + H) := Nat.mul_le_mul_left r hx'.1
  have h4 : r * x.val ≤ r * (2^n*k/r + H) := Nat.mul_le_mul_left r hx'.2
  rw [Nat.mul_add, Nat.mul_one] at h2 h3
  rw [Nat.mul_add] at h3 h4
  unfold Quantum.OrderFinding.nearestNumerator
  apply Nat.div_eq_of_lt_le
  · nlinarith
  · nlinarith

/-- The left condition `2rH < 2^n` holds at the A3 parameters `(r, n, H) = (order, 265, 256)`. -/
theorem a3LeftCondition : 2 * ShorECDLP.order * 256 < 2^265 := by decide +kernel

/-- Right reading lemma: every outcome of the right window lists the numerator `l`, including the wrap
of the top bin `2^q` to the declared word `0`. -/
theorem rightWindow_mem (r q t l : Nat) (hl : l < r) (y : Fin (2^(q+t)))
    (hy : y ∈ rightWindow r q t l) :
    l ∈ wrappedNumeratorCandidates r q (a3RightWord t y.val) := by
  have hy' := (Finset.mem_filter.mp hy).2
  have hpeak : a3RightWord t y.val = (reducedPeak r q ⟨l, hl⟩).val := hy'
  rw [hpeak]
  exact reducedPeak_mem_candidates r q ⟨l, hl⟩

/-- The sufficient event (A3-design §1.5): for `k ≠ 0`, an outcome in the left window of `k` and in the
right window of `d·k mod r` lists the true logarithm `d`. -/
theorem a3Candidates_correct (r n q t d H : Nat) [Fact (Nat.Prime r)] (hH : 2*r*H < 2^n)
    (k : Fin r) (hk : k.val ≠ 0) (out : Fin (2^n) × Fin (2^(q+t)))
    (hx : out.1 ∈ leftWindow r n H k.val) (hy : out.2 ∈ rightWindow r q t ((d*k.val) % r)) :
    (d : ZMod r) ∈ a3Candidates r n q t out := by
  have hr := (Fact.out : Nat.Prime r).pos
  have hkz : (k.val : ZMod r) ≠ 0 := by
    intro hz
    have hv := congrArg ZMod.val hz
    simp only [ZMod.val_natCast_of_lt k.isLt, ZMod.val_zero] at hv
    exact hk hv
  unfold a3Candidates
  apply Finset.mem_image.mpr
  refine ⟨(d*k.val) % r, rightWindow_mem r q t _ (Nat.mod_lt _ hr) out.2 hy, ?_⟩
  rw [leftWindow_decode r n H k.val hr hH out.1 hx]
  simp [Nat.cast_mul, hkz]

/-- Vacuity witness: the peak `U = ⌊2^n k/r⌋` lies in its own left window when `H ≥ 1`. -/
theorem leftWindow_peak_mem (r n H k : Nat) (hH : 1 ≤ H) (hU : 2^n*k/r < 2^n) :
    (⟨2^n*k/r, hU⟩ : Fin (2^n)) ∈ leftWindow r n H k := by
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _, ?_, ?_⟩ <;> dsimp only <;> omega

/-- Vacuity witness: the outcome `2^t · (⌊2^q l/r + 1/2⌋ mod 2^q)` lies in the right window of `l`. -/
theorem rightWindow_bin_mem (r q t l : Nat) :
    (⟨2^t * ((2*2^q*l + r)/(2*r) % 2^q), by
      have hv : (2*2^q*l + r)/(2*r) % 2^q < 2^q := Nat.mod_lt _ (by positivity)
      have ht : 0 < 2^t := by positivity
      calc 2^t * ((2*2^q*l + r)/(2*r) % 2^q) < 2^t * 2^q := Nat.mul_lt_mul_of_pos_left hv ht
        _ = 2^(q+t) := by rw [pow_add, Nat.mul_comm]⟩ : Fin (2^(q+t))) ∈ rightWindow r q t l := by
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _, ?_⟩
  unfold a3RightWord
  exact Nat.mul_div_cancel_left _ (by positivity)

/-! ## The window decomposition -/

/-- Mass of the left window of character `k`. -/
def leftWindowMass (r n H k : Nat) : ℝ :=
  ∑ x ∈ leftWindow r n H k, Complex.normSq (paperPhaseAmplitude n ((k:ℝ)/r) x.val)

/-- Mass of the right window of numerator `l`, under the offset `φ`. -/
def rightWindowMass (r q t l : Nat) (φ : ℝ) : ℝ :=
  ∑ y ∈ rightWindow r q t l, Complex.normSq (paperPhaseAmplitude (q+t) ((l:ℝ)/r + φ) y.val)

theorem leftWindowMass_nonneg (r n H k : Nat) : 0 ≤ leftWindowMass r n H k :=
  Finset.sum_nonneg (fun _ _ => Complex.normSq_nonneg _)

theorem rightWindowMass_nonneg (r q t l : Nat) (φ : ℝ) : 0 ≤ rightWindowMass r q t l φ :=
  Finset.sum_nonneg (fun _ _ => Complex.normSq_nonneg _)

/-- The window decomposition: the coverage mass is at least the average over `k ≠ 0` of the product
of the two window masses. No independence of the two axes is used. -/
theorem a3CoverageMass_ge_windows (r n q t d H : Nat) [Fact (Nat.Prime r)] (φ : ℝ)
    (hH : 2*r*H < 2^n) :
    (1/(r:ℝ)) * ∑ k ∈ (Finset.univ : Finset (Fin r)).filter (fun k => k.val ≠ 0),
        leftWindowMass r n H k.val * rightWindowMass r q t ((d*k.val) % r) φ ≤
      a3CoverageMass r n q t d φ := by
  classical
  let L : Fin r → Fin (2^n) → ℝ := fun k x =>
    Complex.normSq (paperPhaseAmplitude n ((k.val:ℝ)/r) x.val)
  let R : Fin r → Fin (2^(q+t)) → ℝ := fun k y =>
    Complex.normSq (paperPhaseAmplitude (q+t) ((((d*k.val)%r:Nat):ℝ)/r + φ) y.val)
  let f : Fin r → Fin (2^n) × Fin (2^(q+t)) → ℝ := fun k out =>
    if (d:ZMod r) ∈ a3Candidates r n q t out then L k out.1 * R k out.2 else 0
  have hf : ∀ k out, 0 ≤ f k out := by
    intro k out
    dsimp only [f]
    split
    · exact mul_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)
    · exact le_refl _
  have hcov : a3CoverageMass r n q t d φ = (1/(r:ℝ)) * ∑ k : Fin r, ∑ out, f k out := by
    unfold a3CoverageMass offsetPairMass
    rw [Finset.sum_comm, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro out _
    dsimp only [f, L, R]
    split
    · rfl
    · simp
  have hk : ∀ k ∈ (Finset.univ : Finset (Fin r)).filter (fun k => k.val ≠ 0),
      leftWindowMass r n H k.val * rightWindowMass r q t ((d*k.val) % r) φ ≤ ∑ out, f k out := by
    intro k hk
    have hk0 : k.val ≠ 0 := (Finset.mem_filter.mp hk).2
    calc leftWindowMass r n H k.val * rightWindowMass r q t ((d*k.val) % r) φ
        = ∑ out ∈ leftWindow r n H k.val ×ˢ rightWindow r q t ((d*k.val) % r), L k out.1 * R k out.2 := by
          unfold leftWindowMass rightWindowMass
          rw [Finset.sum_mul_sum, Finset.sum_product]
      _ = ∑ out ∈ leftWindow r n H k.val ×ˢ rightWindow r q t ((d*k.val) % r), f k out := by
          apply Finset.sum_congr rfl
          intro out hout
          obtain ⟨hx, hy⟩ := Finset.mem_product.mp hout
          dsimp only [f]
          rw [if_pos (a3Candidates_correct r n q t d H hH k hk0 out hx hy)]
      _ ≤ ∑ out, f k out :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun out _ _ => hf k out)
  rw [hcov]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc ∑ k ∈ (Finset.univ : Finset (Fin r)).filter (fun k => k.val ≠ 0),
        leftWindowMass r n H k.val * rightWindowMass r q t ((d*k.val) % r) φ
      ≤ ∑ k ∈ (Finset.univ : Finset (Fin r)).filter (fun k => k.val ≠ 0), ∑ out, f k out :=
        Finset.sum_le_sum hk
    _ ≤ ∑ k : Fin r, ∑ out, f k out :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun k _ _ => Finset.sum_nonneg (fun out _ => hf k out))

end
end ShorECDLP.Paper2607_13816
