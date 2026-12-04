import ShorECDLP.Submission.«2607_13816».OrderFinding.KernelTail
import ShorECDLP.Submission.«2607_13816».OrderFinding.ResidueAverage

/-!
# The averaged right envelope and the one-round A3 success bound (A3.2b)

`research/notes/A3-design.md` §5.3–§5.4. With the window decomposition (`a3CoverageMass_ge_windows`) and the two
envelopes (`leftWindowMass_ge`, `rightWindowMass_ge`), Fréchet's inequality gives, for each `k ≠ 0`,

    P_L(k) · P_R(d·k mod r) ≥ 1 − 1/(2H − 1) − h(a(d·k mod r)),

where `h = rightTailBound (2^t)` and `a = rightBinPosition r q t`. The average of the last term is exact:

* L2 (`sum_fin_mul_mod`) for `k ↦ d·k` and for `l ↦ 2^q·l` (both units mod the odd prime `r`), and a shift of
  `Fin r`, turn `Σ_k h(a(d·k mod r))` into `Σ_{j<r} h(2^t (2j+1)/(2r))`, independent of `d`
  (`sum_rightTailBound_le`);
* on a unit cell `[c, c+1)`, `h ≤ h₁(c) + h₁(2^t − 1 − c)` with `h₁` decreasing (`rightHalfTail_anti`), a cell holds
  at most `(r−1)/2^t + 1` of the points (`card_cell_le`), `Σ_{c<2^t} (c+1/2)⁻² ≤ 5` and `Σ_{c<2^t} 1/(c+1) ≤ 1 + t`
  (`sum_odd_rightTailBound_le`).

So `a3CoverageMass_lower`: `1 − 1/r − 1/(2H − 1) − (1/2^t + 1/r)(6 + t)/2 ≤ a3CoverageMass r n q t d φ` with the half-bin
offset `φ = halfBinOffset (q+t) t`, for every `d` with `r ∤ d`. At the A3 parameters
(order, 265, 203, 12, H = 256) this is `≥ 99/100` (`a3CoverageMass_secp`).
-/

namespace ShorECDLP.Paper2607_13816
open scoped BigOperators
noncomputable section

/-! ## Window masses are at most one -/

theorem leftWindowMass_le_one (r n H k : ℕ) : leftWindowMass r n H k ≤ 1 := by
  rw [← paperPhaseAmplitude_totalMass ((k:ℝ)/r) n]
  unfold leftWindowMass
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    (fun _ _ _ => Complex.normSq_nonneg _)

theorem rightWindowMass_le_one (r q t l : ℕ) (φ : ℝ) : rightWindowMass r q t l φ ≤ 1 := by
  rw [← paperPhaseAmplitude_totalMass ((l:ℝ)/r + φ) (q+t)]
  unfold rightWindowMass
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    (fun _ _ _ => Complex.normSq_nonneg _)

/-! ## Half of the right envelope -/

/-- `h₁(x) = ¼[(x+½)⁻² + (x+1)⁻¹]`; the right envelope is `h(a) = h₁(a) + h₁(S − a)`. -/
def rightHalfTail (x : ℝ) : ℝ := (1 / (x + 1/2)^2 + 1 / (x + 1)) / 4

theorem rightTailBound_eq_half (S a : ℝ) :
    rightTailBound S a = rightHalfTail a + rightHalfTail (S - a) := by
  unfold rightTailBound rightHalfTail
  ring_nf

theorem rightHalfTail_nonneg (x : ℝ) (hx : 0 ≤ x) : 0 ≤ rightHalfTail x := by
  unfold rightHalfTail
  have h1 : 0 < (x + 1/2)^2 := pow_pos (by linarith) 2
  have h2 : 0 < x + 1 := by linarith
  have := div_pos one_pos h1
  have := div_pos one_pos h2
  linarith

theorem rightHalfTail_anti (x y : ℝ) (hx : 0 ≤ x) (hxy : x ≤ y) : rightHalfTail y ≤ rightHalfTail x := by
  unfold rightHalfTail
  have h1 : 1 / (y + 1/2)^2 ≤ 1 / (x + 1/2)^2 :=
    one_div_le_one_div_of_le (pow_pos (by linarith) 2) (by nlinarith)
  have h2 : 1 / (y + 1) ≤ 1 / (x + 1) := one_div_le_one_div_of_le (by linarith) (by linarith)
  linarith

theorem rightTailBound_nonneg (S a : ℝ) (ha : 0 ≤ a) (haS : a ≤ S) : 0 ≤ rightTailBound S a := by
  rw [rightTailBound_eq_half]
  have := rightHalfTail_nonneg a ha
  have := rightHalfTail_nonneg (S - a) (by linarith)
  linarith

/-! ## The cell sums -/

/-- `Σ_{c<S} (c + 1/2)⁻² ≤ 4 + 1 = 5`, from (T) at `c = 1/2`. -/
theorem sum_range_inv_half_sq_le (S : ℕ) : ∑ c ∈ Finset.range S, 1 / ((c:ℝ) + 1/2)^2 ≤ 5 := by
  have h := sum_range_inv_sq_le' (1/2) (by norm_num) S
  have he : ∀ c ∈ Finset.range S, 1 / ((c:ℝ) + 1/2)^2 = 1 / (1/2 + (c:ℝ))^2 := by
    intro c _; rw [add_comm]
  rw [Finset.sum_congr rfl he]
  have h5 : (1:ℝ) / (1/2)^2 + 1 / (1/2 + 1/2) = 5 := by norm_num
  linarith

/-- The harmonic number of `2^t` is at most `1 + t`: each doubling adds at most one. -/
theorem sum_range_inv_succ_le (t : ℕ) : ∑ c ∈ Finset.range (2^t), 1 / ((c:ℝ) + 1) ≤ 1 + t := by
  induction t with
  | zero => norm_num
  | succ t ih =>
    rw [pow_succ, mul_two, Finset.sum_range_add]
    have hS : (0:ℝ) < (2:ℝ)^t := by positivity
    have h : ∑ c ∈ Finset.range (2^t), 1 / (((2^t + c : ℕ) : ℝ) + 1) ≤ 1 := by
      calc ∑ c ∈ Finset.range (2^t), 1 / (((2^t + c : ℕ) : ℝ) + 1)
          ≤ ∑ c ∈ Finset.range (2^t), 1 / (2:ℝ)^t := by
            apply Finset.sum_le_sum
            intro c _
            apply one_div_le_one_div_of_le hS
            push_cast
            have : (0:ℝ) ≤ c := Nat.cast_nonneg c
            linarith
        _ = 1 := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
            push_cast
            field_simp
    push_cast at h ⊢
    linarith

theorem sum_rightHalfTail_le (t : ℕ) : ∑ c ∈ Finset.range (2^t), rightHalfTail c ≤ (6 + t) / 4 := by
  unfold rightHalfTail
  rw [← Finset.sum_div, Finset.sum_add_distrib]
  have h1 := sum_range_inv_half_sq_le (2^t)
  have h2 := sum_range_inv_succ_le t
  linarith

/-! ## Counting the points in a cell -/

/-- A finite set of naturals whose elements differ by at most `D` has at most `D + 1` elements. -/
theorem card_le_of_spread (J : Finset ℕ) (D : ℕ) (h : ∀ i ∈ J, ∀ j ∈ J, i ≤ j → j - i ≤ D) :
    J.card ≤ D + 1 := by
  rcases J.eq_empty_or_nonempty with hJ | hJ
  · simp [hJ]
  · have hsub : J ⊆ Finset.Icc (J.min' hJ) (J.min' hJ + D) := by
      intro j hj
      have h1 := J.min'_le j hj
      have h2 := h _ (J.min'_mem hJ) j hj h1
      rw [Finset.mem_Icc]
      omega
    calc J.card ≤ (Finset.Icc (J.min' hJ) (J.min' hJ + D)).card := Finset.card_le_card hsub
      _ = D + 1 := by rw [Nat.card_Icc]; omega

/-- The points `S(2j+1)/(2r)`, `j < r`, put at most `(r−1)/S + 1` of themselves in each unit cell. -/
theorem card_cell_le (r S c : ℕ) (hr : 0 < r) (hS : 0 < S) :
    ((Finset.range r).filter (fun j => S*(2*j+1)/(2*r) = c)).card ≤ (r-1)/S + 1 := by
  apply card_le_of_spread
  intro i hi j hj hij
  simp only [Finset.mem_filter, Finset.mem_range] at hi hj
  have hi1 : c * (2*r) ≤ S*(2*i+1) := by
    have := Nat.div_mul_le_self (S*(2*i+1)) (2*r)
    rw [hi.2] at this
    exact this
  have hj1 : S*(2*j+1) < 2*r * (c+1) := by
    have := Nat.lt_mul_div_succ (S*(2*j+1)) (by omega : 0 < 2*r)
    rw [hj.2] at this
    exact this
  obtain ⟨e, rfl⟩ : ∃ e, j = i + e := ⟨j - i, by omega⟩
  have he : e * S < r := by nlinarith
  rw [Nat.add_sub_cancel_left]
  apply (Nat.le_div_iff_mul_le hS).mpr
  omega

/-- The averaged right envelope over the `r` odd points `2^t(2j+1)/(2r)`. -/
theorem sum_odd_rightTailBound_le (r t : ℕ) (hr : 0 < r) :
    ∑ j ∈ Finset.range r, rightTailBound ((2:ℝ)^t) ((2:ℝ)^t * ((2*j+1 : ℕ):ℝ) / (2*r)) ≤
      ((r:ℝ)/2^t + 1) * (6 + t) / 2 := by
  classical
  have hS : 0 < 2^t := by positivity
  have hSR : ((2^t:ℕ):ℝ) = (2:ℝ)^t := by push_cast; rfl
  have hSpos : (0:ℝ) < (2:ℝ)^t := by positivity
  have hrR : (0:ℝ) < r := by exact_mod_cast hr
  let cj : ℕ → ℕ := fun j => 2^t*(2*j+1)/(2*r)
  let g₂ : ℕ → ℝ := fun c => rightHalfTail c + rightHalfTail ((2^t - 1 - c : ℕ) : ℝ)
  have hg₂ : ∀ c, 0 ≤ g₂ c := fun c =>
    add_nonneg (rightHalfTail_nonneg _ (Nat.cast_nonneg _)) (rightHalfTail_nonneg _ (Nat.cast_nonneg _))
  -- each point is bounded by the value of its cell
  have hpt : ∀ j ∈ Finset.range r,
      rightTailBound ((2:ℝ)^t) ((2:ℝ)^t * ((2*j+1 : ℕ):ℝ) / (2*r)) ≤ g₂ (cj j) := by
    intro j hj
    have hj' := Finset.mem_range.mp hj
    have hc1 : cj j * (2*r) ≤ 2^t*(2*j+1) := Nat.div_mul_le_self _ _
    have hc2 : 2^t*(2*j+1) < 2*r * (cj j + 1) := Nat.lt_mul_div_succ _ (by omega)
    have hcS : cj j < 2^t := by
      apply (Nat.div_lt_iff_lt_mul (by omega)).mpr
      nlinarith
    have hc1R : ((cj j : ℕ):ℝ) * (2*r) ≤ (2:ℝ)^t * ((2*j+1 : ℕ):ℝ) := by
      rw [← hSR]; exact_mod_cast hc1
    have hc2R : (2:ℝ)^t * ((2*j+1 : ℕ):ℝ) < 2*r * (((cj j : ℕ):ℝ) + 1) := by
      rw [← hSR]; exact_mod_cast hc2
    have hlo : ((cj j : ℕ):ℝ) ≤ (2:ℝ)^t * ((2*j+1 : ℕ):ℝ) / (2*r) := by
      rw [le_div_iff₀ (by positivity)]; exact hc1R
    have hhi : (2:ℝ)^t * ((2*j+1 : ℕ):ℝ) / (2*r) < ((cj j : ℕ):ℝ) + 1 := by
      rw [div_lt_iff₀ (by positivity)]; linarith
    have hrefl : ((2^t - 1 - cj j : ℕ) : ℝ) = (2:ℝ)^t - 1 - (cj j : ℕ) := by
      have hn : 2^t - 1 - cj j + cj j + 1 = 2^t := by omega
      have hR : ((2^t - 1 - cj j : ℕ) : ℝ) + ((cj j : ℕ):ℝ) + 1 = ((2^t:ℕ):ℝ) := by exact_mod_cast hn
      rw [hSR] at hR
      linarith
    rw [rightTailBound_eq_half]
    dsimp only [g₂]
    have h1 := rightHalfTail_anti ((cj j : ℕ):ℝ) ((2:ℝ)^t * ((2*j+1 : ℕ):ℝ) / (2*r)) (Nat.cast_nonneg _) hlo
    have h2 := rightHalfTail_anti ((2^t - 1 - cj j : ℕ) : ℝ)
      ((2:ℝ)^t - (2:ℝ)^t * ((2*j+1 : ℕ):ℝ) / (2*r)) (Nat.cast_nonneg _) (by rw [hrefl]; linarith)
    linarith
  -- group the points by cell
  have hmaps : ∀ j ∈ Finset.range r, cj j ∈ Finset.range (2^t) := by
    intro j hj
    have hj' := Finset.mem_range.mp hj
    apply Finset.mem_range.mpr
    apply (Nat.div_lt_iff_lt_mul (by omega)).mpr
    nlinarith
  have hcount : ∀ c, (((Finset.range r).filter (fun j => cj j = c)).card : ℝ) ≤ (r:ℝ)/2^t + 1 := by
    intro c
    have h := card_cell_le r (2^t) c hr hS
    have hcast : (((r-1)/2^t : ℕ) : ℝ) ≤ (r:ℝ)/2^t := by
      calc (((r-1)/2^t : ℕ) : ℝ) ≤ ((r-1 : ℕ):ℝ) / ((2^t:ℕ):ℝ) := Nat.cast_div_le
        _ ≤ (r:ℝ) / 2^t := by
          rw [hSR]
          apply div_le_div_of_nonneg_right _ hSpos.le
          exact_mod_cast Nat.sub_le r 1
    have h' : (((Finset.range r).filter (fun j => cj j = c)).card : ℝ) ≤ (((r-1)/2^t : ℕ) : ℝ) + 1 := by
      exact_mod_cast h
    linarith
  have hreflsum : ∑ c ∈ Finset.range (2^t), rightHalfTail ((2^t - 1 - c : ℕ) : ℝ) =
      ∑ c ∈ Finset.range (2^t), rightHalfTail c :=
    Finset.sum_range_reflect (fun c => rightHalfTail (c:ℝ)) (2^t)
  calc ∑ j ∈ Finset.range r, rightTailBound ((2:ℝ)^t) ((2:ℝ)^t * ((2*j+1 : ℕ):ℝ) / (2*r))
      ≤ ∑ j ∈ Finset.range r, g₂ (cj j) := Finset.sum_le_sum hpt
    _ = ∑ c ∈ Finset.range (2^t), ∑ j ∈ (Finset.range r).filter (fun j => cj j = c), g₂ (cj j) :=
        (Finset.sum_fiberwise_of_maps_to hmaps _).symm
    _ = ∑ c ∈ Finset.range (2^t), (((Finset.range r).filter (fun j => cj j = c)).card : ℝ) * g₂ c := by
        apply Finset.sum_congr rfl
        intro c _
        rw [Finset.sum_congr rfl (fun j hj => by rw [(Finset.mem_filter.mp hj).2]), Finset.sum_const,
          nsmul_eq_mul]
    _ ≤ ∑ c ∈ Finset.range (2^t), ((r:ℝ)/2^t + 1) * g₂ c := by
        apply Finset.sum_le_sum
        intro c _
        exact mul_le_mul_of_nonneg_right (hcount c) (hg₂ c)
    _ = ((r:ℝ)/2^t + 1) * (2 * ∑ c ∈ Finset.range (2^t), rightHalfTail c) := by
        rw [← Finset.mul_sum]
        congr 1
        dsimp only [g₂]
        rw [Finset.sum_add_distrib, hreflsum]
        ring
    _ ≤ ((r:ℝ)/2^t + 1) * (2 * ((6 + t) / 4)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have := sum_rightHalfTail_le t
        linarith
    _ = ((r:ℝ)/2^t + 1) * (6 + t) / 2 := by ring

/-! ## The average over k -/

/-- The bin position of numerator `l` depends only on `2^q·l mod r`. -/
theorem rightBinPosition_eq (r q t l : ℕ) :
    rightBinPosition r q t l = (2:ℝ)^t * (((2*((2^q*l) % r) + r) % (2*r) : ℕ) : ℝ) / (2*r) := by
  unfold rightBinPosition
  have h := Nat.mod_add_div (2^q*l) r
  have he : 2*2^q*l + r = (2*((2^q*l) % r) + r) + (2*r) * ((2^q*l) / r) := by
    rw [Nat.mul_assoc 2 (2^q) l]
    nlinarith [h]
  rw [he, Nat.add_mul_mod_self_left]

/-- Shifting a residue by `(r+1)/2` maps it to the odd numerator `2j + 1` of the bin positions. -/
theorem oddPos_shift (r j : ℕ) (hodd : r % 2 = 1) (hj : j < r) :
    (2 * ((j + (r+1)/2) % r) + r) % (2*r) = 2*j + 1 := by
  by_cases hlt : j + (r+1)/2 < r
  · rw [Nat.mod_eq_of_lt hlt]
    have h1 : 2 * (j + (r+1)/2) + r = (2*j + 1) + 2*r := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (show 2*j + 1 < 2*r by omega)]
  · have hge : r ≤ j + (r+1)/2 := by omega
    rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (show j + (r+1)/2 - r < r by omega)]
    have h1 : 2 * (j + (r+1)/2 - r) + r = 2*j + 1 := by omega
    rw [h1, Nat.mod_eq_of_lt (show 2*j + 1 < 2*r by omega)]

/-- The averaged right envelope (A3-design §5.3): for `r ∤ d`, `Σ_k h(a(d·k mod r)) ≤ (r/2^t + 1)(6 + t)/2`. -/
theorem sum_rightTailBound_le (r q t d : ℕ) [Fact (Nat.Prime r)] (hr2 : r ≠ 2) (hd : ¬ r ∣ d) :
    ∑ k : Fin r, rightTailBound ((2:ℝ)^t) (rightBinPosition r q t ((d * k.val) % r)) ≤
      ((r:ℝ)/2^t + 1) * (6 + t) / 2 := by
  classical
  have hp : Nat.Prime r := Fact.out
  have hr := hp.pos
  have hodd : r % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two hr2)
  have hq : ¬ r ∣ 2^q := fun h =>
    hr2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h))
  haveI : NeZero r := ⟨hr.ne'⟩
  have hr2' : 2 ≤ r := hp.two_le
  let G₂ : ℕ → ℝ := fun m =>
    rightTailBound ((2:ℝ)^t) ((2:ℝ)^t * (((2*m + r) % (2*r) : ℕ) : ℝ) / (2*r))
  let c₀ : Fin r := ⟨(r+1)/2, by omega⟩
  calc ∑ k : Fin r, rightTailBound ((2:ℝ)^t) (rightBinPosition r q t ((d * k.val) % r))
      = ∑ k : Fin r, rightTailBound ((2:ℝ)^t) (rightBinPosition r q t k.val) :=
        sum_fin_mul_mod r d hd (fun l => rightTailBound ((2:ℝ)^t) (rightBinPosition r q t l))
    _ = ∑ k : Fin r, G₂ ((2^q * k.val) % r) := by
        apply Finset.sum_congr rfl
        intro k _
        dsimp only [G₂]
        rw [rightBinPosition_eq]
    _ = ∑ k : Fin r, G₂ k.val := sum_fin_mul_mod r (2^q) hq G₂
    _ = ∑ j : Fin r, G₂ (j + c₀).val :=
        (Equiv.sum_comp (Equiv.addRight c₀) (fun m : Fin r => G₂ m.val)).symm
    _ = ∑ j : Fin r, rightTailBound ((2:ℝ)^t) ((2:ℝ)^t * ((2*j.val+1 : ℕ):ℝ) / (2*r)) := by
        apply Finset.sum_congr rfl
        intro j _
        dsimp only [G₂]
        rw [Fin.val_add, oddPos_shift r j.val hodd j.isLt]
    _ = ∑ j ∈ Finset.range r, rightTailBound ((2:ℝ)^t) ((2:ℝ)^t * ((2*j+1 : ℕ):ℝ) / (2*r)) :=
        Fin.sum_univ_eq_sum_range (fun j => rightTailBound ((2:ℝ)^t) ((2:ℝ)^t * ((2*j+1 : ℕ):ℝ) / (2*r))) r
    _ ≤ ((r:ℝ)/2^t + 1) * (6 + t) / 2 := sum_odd_rightTailBound_le r t hr

/-! ## Assembly -/

/-- The one-round A3 success bound on the coverage mass (A3-design §5.4), for every `d` with `r ∤ d`:
`1 − 1/r − 1/(2H − 1) − (1/2^t + 1/r)(6 + t)/2 ≤ a3CoverageMass r n q t d (halfBinOffset (q+t) t)`. -/
theorem a3CoverageMass_lower (r n q t d H : ℕ) [Fact (Nat.Prime r)] (hr2 : r ≠ 2) (hd : ¬ r ∣ d)
    (hH : 1 ≤ H) (hHn : 2*r*H < 2^n) :
    1 - 1/(r:ℝ) - 1/(2*(H:ℝ) - 1) - (1/(2:ℝ)^t + 1/r) * (6 + t) / 2 ≤
      a3CoverageMass r n q t d (halfBinOffset (q+t) t) := by
  classical
  have hp : Nat.Prime r := Fact.out
  have hr := hp.pos
  have hrR : (0:ℝ) < r := by exact_mod_cast hr
  have hHR : (1:ℝ) ≤ H := by exact_mod_cast hH
  have hεL0 : 0 ≤ 1/(2*(H:ℝ) - 1) := div_nonneg zero_le_one (by linarith)
  let S : Finset (Fin r) := Finset.univ.filter (fun k : Fin r => k.val ≠ 0)
  let g : Fin r → ℝ := fun k => rightTailBound ((2:ℝ)^t) (rightBinPosition r q t ((d*k.val) % r))
  have hg0 : ∀ k, 0 ≤ g k := fun k =>
    rightTailBound_nonneg _ _ (rightBinPosition_nonneg r q t _) (rightBinPosition_lt r q t _ hr).le
  have hcard : (S.card : ℝ) = (r:ℝ) - 1 := by
    have he : S = Finset.univ.erase (⟨0,hr⟩ : Fin r) := by
      ext k
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
      constructor
      · intro hn he; exact hn (congrArg Fin.val he)
      · intro hn he; exact hn (Fin.ext he)
    rw [he, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
      Nat.cast_sub (by omega), Nat.cast_one]
  have hterm : ∀ k ∈ S, 1 - 1/(2*(H:ℝ) - 1) - g k ≤
      leftWindowMass r n H k.val * rightWindowMass r q t ((d*k.val) % r) (halfBinOffset (q+t) t) := by
    intro k hk
    have hk0 : k.val ≠ 0 := (Finset.mem_filter.mp hk).2
    have hL := leftWindowMass_ge r n H k.val (Nat.pos_of_ne_zero hk0) k.isLt hH hHn
    have hR := rightWindowMass_ge r q t ((d*k.val) % r) hr
    have hL1 := leftWindowMass_le_one r n H k.val
    have hR1 := rightWindowMass_le_one r q t ((d*k.val) % r) (halfBinOffset (q+t) t)
    have hF : leftWindowMass r n H k.val + rightWindowMass r q t ((d*k.val) % r) (halfBinOffset (q+t) t) - 1 ≤
        leftWindowMass r n H k.val * rightWindowMass r q t ((d*k.val) % r) (halfBinOffset (q+t) t) := by
      nlinarith
    dsimp only [g]
    linarith
  have hsumS : ∑ k ∈ S, g k ≤ ((r:ℝ)/2^t + 1) * (6 + t) / 2 := by
    calc ∑ k ∈ S, g k ≤ ∑ k : Fin r, g k :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun k _ _ => hg0 k)
      _ ≤ ((r:ℝ)/2^t + 1) * (6 + t) / 2 := sum_rightTailBound_le r q t d hr2 hd
  have hwin := a3CoverageMass_ge_windows r n q t d H (halfBinOffset (q+t) t) hHn
  have hlow : ∑ k ∈ S, (1 - 1/(2*(H:ℝ) - 1) - g k) ≤
      ∑ k ∈ S, leftWindowMass r n H k.val * rightWindowMass r q t ((d*k.val) % r) (halfBinOffset (q+t) t) :=
    Finset.sum_le_sum hterm
  have hlin : ∑ k ∈ S, (1 - 1/(2*(H:ℝ) - 1) - g k) =
      (S.card:ℝ) * (1 - 1/(2*(H:ℝ) - 1)) - ∑ k ∈ S, g k := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  have hexp : (1/(r:ℝ)) * (((r:ℝ) - 1) * (1 - 1/(2*(H:ℝ) - 1)) - ((r:ℝ)/2^t + 1) * (6 + t) / 2) =
      1 - 1/(r:ℝ) - 1/(2*(H:ℝ) - 1) + (1/(2*(H:ℝ) - 1))/r - (1/(2:ℝ)^t + 1/r) * (6 + t) / 2 := by
    field_simp
    ring
  have hextra : 0 ≤ (1/(2*(H:ℝ) - 1))/r := div_nonneg hεL0 hrR.le
  calc 1 - 1/(r:ℝ) - 1/(2*(H:ℝ) - 1) - (1/(2:ℝ)^t + 1/r) * (6 + t) / 2
      ≤ (1/(r:ℝ)) * (((r:ℝ) - 1) * (1 - 1/(2*(H:ℝ) - 1)) - ((r:ℝ)/2^t + 1) * (6 + t) / 2) := by
        rw [hexp]; linarith
    _ ≤ (1/(r:ℝ)) * ∑ k ∈ S, (1 - 1/(2*(H:ℝ) - 1) - g k) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [hlin, hcard]
        linarith
    _ ≤ (1/(r:ℝ)) * ∑ k ∈ S,
          leftWindowMass r n H k.val * rightWindowMass r q t ((d*k.val) % r) (halfBinOffset (q+t) t) :=
        mul_le_mul_of_nonneg_left hlow (by positivity)
    _ ≤ a3CoverageMass r n q t d (halfBinOffset (q+t) t) := hwin

/-! ## The A3 numbers -/

theorem order_ge_two_pow_255 : 2^255 ≤ ShorECDLP.order := by decide +kernel

theorem order_ne_two : ShorECDLP.order ≠ 2 := by decide +kernel

/-- One round of A3 covers the true logarithm with probability at least 99/100, at the A3 parameters
(order, left 265 bits, right 215 bits declaring the top 203, H = 256), for every `d` with `order ∤ d`. -/
theorem a3CoverageMass_secp (d : ℕ) (hd : ¬ ShorECDLP.order ∣ d) :
    (99:ℝ)/100 ≤ a3CoverageMass ShorECDLP.order 265 203 12 d (halfBinOffset 215 12) := by
  letI : Fact (Nat.Prime ShorECDLP.order) := ⟨ShorECDLP.Secp256k1.order_prime⟩
  have h := a3CoverageMass_lower ShorECDLP.order 265 203 12 d 256 order_ne_two hd (by norm_num)
    a3LeftCondition
  have ho : (2:ℝ)^255 ≤ (ShorECDLP.order:ℝ) := by exact_mod_cast order_ge_two_pow_255
  have hinv : 1/(ShorECDLP.order:ℝ) ≤ 1/(2:ℝ)^255 := one_div_le_one_div_of_le (by positivity) ho
  have hnum : (99:ℝ)/100 ≤ 1 - 1/(2:ℝ)^255 - 1/(2*(256:ℝ) - 1) - (1/(2:ℝ)^12 + 1/(2:ℝ)^255) * (6 + 12) / 2 := by
    norm_num
  have hcmp : 1 - 1/(2:ℝ)^255 - 1/(2*(256:ℝ) - 1) - (1/(2:ℝ)^12 + 1/(2:ℝ)^255) * (6 + 12) / 2 ≤
      1 - 1/(ShorECDLP.order:ℝ) - 1/(2*((256:ℕ):ℝ) - 1) -
        (1/(2:ℝ)^12 + 1/(ShorECDLP.order:ℝ)) * (6 + ((12:ℕ):ℝ)) / 2 := by
    push_cast
    linarith
  exact hnum.trans (hcmp.trans h)

end
end ShorECDLP.Paper2607_13816
