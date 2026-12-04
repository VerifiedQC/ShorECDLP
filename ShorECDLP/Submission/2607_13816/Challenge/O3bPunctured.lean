import ShorECDLP.Submission.«2607_13816».Challenge.B1Young
import Mathlib.Algebra.QuadraticDiscriminant

/-!
# B1.10e: the orthogonal punctured bound (O3b note §3)

Layout O3b (`research/notes/B1.10-o3b.md`) is A3's one-round layout with B1's correction-free windows.
The words whose first digit loads the point at infinity (the O-row words) keep the infinity bit, wire 838,
set until measurement, so they do not interfere with the other words. This file proves the abstract half of
that argument: the bound that turns the orthogonality into a success lower bound, and its assembly with
R22's Young inequality (`B1Young.lean`). It is stated for the lab's `State`, `normSq`, `inner` and list
sums, in R22's style. It has no program and no curve.

**Setting.** A list of outcomes `os : List ι`, an acceptance predicate `acc : ι → Bool`, and two families
`G D : ι → State`. In B1.10g, `G` is the exact reference's part on the non-O-row words, `D` its part on the
O-row words, and `E = G + D` the exact reference. Write `Acc(V) = Σ_o [acc o]·‖V_o‖²` and
`Rej(V) = Σ_o [¬acc o]·‖V_o‖²`.

1. **The punctured bound** (`punct_accepted_ge`). From
   - `Σ_o ‖G_o + D_o‖² ≤ 1`,
   - `Σ_o ‖G_o + D_o‖² = Σ_o ‖G_o‖² + Σ_o ‖D_o‖²` (orthogonality in sum: the form that three applications
     of a Parseval identity give), and
   - `Σ_o ‖D_o‖² ≤ ε`,

   it follows that `Acc(G) ≥ Acc − 2ε − 2√((1 − Acc)·ε)`, with `Acc = Acc(G + D)`.
   *Proof* (note §3). Let `E = G + D`, `X_o = Re⟨G_o, D_o⟩ + Re⟨D_o, G_o⟩` and
   `Y_o = Re⟨E_o, D_o⟩ + Re⟨D_o, E_o⟩`.
   - `‖E_o‖² = ‖G_o‖² + ‖D_o‖² + X_o` (`punct_normSq_add`). The orthogonality says `Σ_o X_o = 0`, so the
     accepted cross term is minus the rejected one.
   - `Y_o = X_o + 2‖D_o‖²` (`punct_cross_add`). Hence `Acc(G) = Acc(E) − Σ_o ‖D_o‖² − Rej(D) + Σ_rej Y`.
   - For every real `t`, `0 ≤ Σ_rej ‖t•E_o + D_o‖² = t²·Rej(E) + t·Σ_rej Y + Rej(D)`
     (`punct_normSq_smul_add`). The discriminant is therefore nonpositive (Mathlib's `discrim_le_zero`):
     `(Σ_rej Y)² ≤ 4·Rej(E)·Rej(D)`. This is Cauchy–Schwarz for the rejected part without square roots of
     single terms and without conjugate symmetry of the framework's `inner`.
   - `Rej(E) ≤ 1 − Acc(E)` and `Rej(D) ≤ Σ_o ‖D_o‖² ≤ ε` finish the bound (`punct_core`, real arithmetic).
2. **The monotone form** (`punct_accepted_ge_of_le`): any `L ≤ Acc` may replace `Acc`, because the bound
   increases with `Acc` (`punct_bound_mono`). The conditions `0 ≤ ε` and `L ≤ 1` are not assumed: they
   follow from the hypotheses (`Σ_o ‖D_o‖² ≥ 0`, and `L ≤ Acc ≤ 1`).
3. **The flag split** (for B1.10c). States with disjoint finsupp supports have `inner u v = 0`
   (`punct_inner_eq_zero_of_disjoint`), so `‖u + v‖² = ‖u‖² + ‖v‖²` (`punct_normSq_add_of_disjoint`).
   List-sum corollaries: `punct_sum_normSq_add_of_disjoint` (total), `punct_sum_ite_normSq_add_of_disjoint`
   (accepted) and `punct_sum_ite_le_of_disjoint`. The filter form `‖ψ‖² = ‖ψ.filter P‖² + ‖ψ.filter ¬P‖²`
   is `punct_normSq_filter_add`; `punct_sum_ite_filter_le` bounds an accepted filtered sum.
4. **The assembly** with R22's `list_sum_young_ite` (`punct_assembly`). For `0 < t ≤ 1` and a family `B`
   (the actual round's part on the non-O-row words, `B⁰` in the note) with `Σ_o ‖B_o − G_o‖² ≤ 2ε'`,
   `Acc(B) ≥ (1 − t)·[L − 2ε − 2√((1 − L)·ε)] − (1/t − 1)·2ε'`. Variants:
   - `punct_assembly_filter`: `B⁰_o = (B_o).filter P` for any basis predicate `P` (for O3b, wire 838 clear),
     with the conclusion about the full `Acc(B)`;
   - `punct_assembly_split`: `B_o = B⁰_o + B¹_o` with disjoint supports, conclusion about `Acc(B⁰ + B¹)`;
   - `punct_assembly3`: three nested outcome lists, the `List.map`/`List.sum` shape of R20 and R22, reduced
     to one list over triples by `punct_sum3_flat` (built on `punct_sum_flatMap`, which flattens any depth);
   - `punct_assembly4`: four nested outcome lists, the shape `(bl, br, lp, rp)` of O3b's accepted mass in
     B1.10b (`punct_sum4_flat`).
5. **Numeric instances above `99/100`.** `punct_numeric_oRow`: `(L, ε, ε', t) = (9983/10000, 2^-9, 2^-200, 2^-100)`,
   using `√((1 − L)·2^-9) ≤ 183/100000` (the value is ≈ 0.990749). `punct_numeric_noORow`:
   `(9983/10000, 0, 2^-23, 2^-11)` (≈ 0.997325). The state forms are `punct_success_oRow`,
   `punct_success_noORow` and `punct_success_exact` (no `D`, no total-mass hypothesis).

**Vacuity.** `punct_witness_hyps`: one outcome, `acc = true`, `G = (999/1000)·|s⟩` and `D = (1/50)·|t⟩` with
`s ≠ t` meet every hypothesis of 1 and 4 at `(L, ε, ε', t) = (9983/10000, 2^-9, 2^-200, 2^-100)`, with `B = G`
and `Σ_o ‖D_o‖² = 1/2500 > 0`, so the O-row part is not forced to vanish. `punct_witness_success` applies
`punct_success_oRow` to them. `punct_witness_noORow` and `punct_witness_exact` apply
`punct_success_noORow` (with `D = 0`) and `punct_success_exact` to `G = B = |0…0⟩`, discharging every hypothesis.

The declarations live in `ShorECDLP.Paper2607_13816.ChallengeMigration`, like the other A3 and B1 files.
Every name starts with `punct` or `Punct`.
-/

namespace ShorECDLP.Paper2607_13816.ChallengeMigration
open Quantum
noncomputable section

/-! ## 1. List sums with an acceptance predicate -/

/-- A list sum splits into its accepted and rejected parts. -/
theorem punct_sum_split {ι : Type*} (os : List ι) (acc : ι → Bool) (f : ι → ℝ) :
    (os.map f).sum =
      (os.map fun o => if acc o then f o else 0).sum +
        (os.map fun o => if !acc o then f o else 0).sum := by
  rw [← List.sum_map_add]
  exact congrArg List.sum (List.map_congr_left fun o _ => by by_cases h : acc o <;> simp [h])

/-- An accepted sum of a sum is the sum of the accepted sums. -/
theorem punct_sum_ite_add {ι : Type*} (os : List ι) (p : ι → Bool) (f g : ι → ℝ) :
    (os.map fun o => if p o then f o + g o else 0).sum =
      (os.map fun o => if p o then f o else 0).sum + (os.map fun o => if p o then g o else 0).sum := by
  rw [← List.sum_map_add]
  exact congrArg List.sum (List.map_congr_left fun o _ => by by_cases h : p o <;> simp [h])

/-- A constant factor leaves an accepted sum. -/
theorem punct_sum_ite_mul {ι : Type*} (os : List ι) (p : ι → Bool) (c : ℝ) (f : ι → ℝ) :
    (os.map fun o => if p o then c * f o else 0).sum =
      c * (os.map fun o => if p o then f o else 0).sum := by
  rw [← List.sum_map_mul_left]
  exact congrArg List.sum (List.map_congr_left fun o _ => by by_cases h : p o <;> simp [h])

/-- An accepted sum of nonnegative terms is nonnegative. -/
theorem punct_sum_ite_nonneg {ι : Type*} (os : List ι) (p : ι → Bool) (f : ι → ℝ)
    (h : ∀ o ∈ os, 0 ≤ f o) : 0 ≤ (os.map fun o => if p o then f o else 0).sum := by
  apply List.sum_nonneg
  intro x hx
  obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hx
  by_cases hp : p o
  · rw [if_pos hp]
    exact h o ho
  · rw [if_neg hp]

/-- Squared norms summed over a list are nonnegative. -/
theorem punct_sum_normSq_nonneg {ι : Type*} (os : List ι) (V : ι → State) :
    0 ≤ (os.map fun o => normSq (V o)).sum := by
  apply List.sum_nonneg
  intro x hx
  obtain ⟨o, _, rfl⟩ := List.mem_map.mp hx
  exact state_normSq_nonneg _

/-! ## 2. Pointwise identities -/

/-- `‖u + v‖² = ‖u‖² + ‖v‖² + (Re⟨u, v⟩ + Re⟨v, u⟩)`. -/
theorem punct_normSq_add (u v : State) :
    normSq (u + v) = normSq u + normSq v + ((inner u v).re + (inner v u).re) := by
  unfold normSq
  rw [inner_add_add]
  simp only [Complex.add_re]
  ring

/-- `‖t•u + v‖² = t·t·‖u‖² + ‖v‖² + t·(Re⟨u, v⟩ + Re⟨v, u⟩)` for real `t`. -/
theorem punct_normSq_smul_add (u v : State) (t : ℝ) :
    normSq ((t : ℂ) • u + v) =
      t * t * normSq u + normSq v + t * ((inner u v).re + (inner v u).re) := by
  unfold normSq
  rw [inner_add_add, inner_smul_smul, inner_smul_left, inner_smul_right]
  simp only [Complex.add_re, Complex.conj_ofReal, mul_assoc, Complex.re_ofReal_mul]
  ring

/-- The cross term of `u + v` against `v` is the cross term of `u` and `v` plus `2‖v‖²`. -/
theorem punct_cross_add (u v : State) :
    (inner (u + v) v).re + (inner v (u + v)).re =
      ((inner u v).re + (inner v u).re) + 2 * normSq v := by
  unfold normSq
  rw [inner_add_left, inner_add_right]
  simp only [Complex.add_re]
  ring

/-! ## 3. The punctured bound -/

/-- The real-arithmetic core of the punctured bound (note §3). The variables are the accepted (`A…`) and
rejected (`R…`) parts of `‖E‖²`, `‖D‖²`, the cross term `X` of `G` and `D`, and the cross term `Y` of
`E = G + D` and `D`; `AG` is the accepted part of `‖G‖²`. -/
theorem punct_core {AE RE AD RD AG AX RX RY ε : ℝ}
    (hAG : AE = AG + AD + AX) (hX : AX + RX = 0) (hY : RY = RX + 2 * RD)
    (hD : AD + RD ≤ ε) (hE : AE + RE ≤ 1) (hdisc : RY ^ 2 ≤ 4 * RE * RD)
    (hAD : 0 ≤ AD) (hRE : 0 ≤ RE) (hRD : 0 ≤ RD) :
    AE - 2 * ε - 2 * Real.sqrt ((1 - AE) * ε) ≤ AG := by
  have hprod : RE * RD ≤ (1 - AE) * ε :=
    mul_le_mul (by linarith) (by linarith) hRD (by linarith)
  have habs : |RY| ≤ Real.sqrt (4 * (RE * RD)) := Real.abs_le_sqrt (by linarith)
  have hsq : Real.sqrt (4 * (RE * RD)) = 2 * Real.sqrt (RE * RD) := by
    rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4)]
    congr 1
    rw [show (4:ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 2)]
  have hmono : Real.sqrt (RE * RD) ≤ Real.sqrt ((1 - AE) * ε) := Real.sqrt_le_sqrt hprod
  have hneg : -RY ≤ |RY| := neg_le_abs RY
  linarith

/-- **The punctured bound** (note §3): from `Σ_o ‖G_o + D_o‖² ≤ 1`, the orthogonality in sum
`Σ_o ‖G_o + D_o‖² = Σ_o ‖G_o‖² + Σ_o ‖D_o‖²` and `Σ_o ‖D_o‖² ≤ ε`,
`Σ_o [acc o]·‖G_o‖² ≥ Acc − 2ε − 2√((1 − Acc)·ε)` with `Acc = Σ_o [acc o]·‖G_o + D_o‖²`. -/
theorem punct_accepted_ge {ι : Type*} (os : List ι) (acc : ι → Bool) (G D : ι → State) (ε : ℝ)
    (htot : (os.map fun o => normSq (G o + D o)).sum ≤ 1)
    (horth : (os.map fun o => normSq (G o + D o)).sum =
      (os.map fun o => normSq (G o)).sum + (os.map fun o => normSq (D o)).sum)
    (hD : (os.map fun o => normSq (D o)).sum ≤ ε) :
    (os.map fun o => if acc o then normSq (G o + D o) else 0).sum - 2 * ε -
        2 * Real.sqrt ((1 - (os.map fun o => if acc o then normSq (G o + D o) else 0).sum) * ε) ≤
      (os.map fun o => if acc o then normSq (G o) else 0).sum := by
  let X : ι → ℝ := fun o => (inner (G o) (D o)).re + (inner (D o) (G o)).re
  let Y : ι → ℝ := fun o => (inner (G o + D o) (D o)).re + (inner (D o) (G o + D o)).re
  have hEo : ∀ o, normSq (G o + D o) = normSq (G o) + normSq (D o) + X o :=
    fun o => punct_normSq_add (G o) (D o)
  have hYo : ∀ o, Y o = X o + 2 * normSq (D o) := fun o => punct_cross_add (G o) (D o)
  -- The total cross term vanishes.
  have hXtot : (os.map X).sum = 0 := by
    have h : (os.map fun o => normSq (G o + D o)).sum =
        (os.map fun o => normSq (G o)).sum + (os.map fun o => normSq (D o)).sum + (os.map X).sum := by
      rw [← List.sum_map_add, ← List.sum_map_add]
      exact congrArg List.sum (List.map_congr_left fun o _ => hEo o)
    linarith
  -- The accepted part of `‖E‖²`.
  have hAG : (os.map fun o => if acc o then normSq (G o + D o) else 0).sum =
      (os.map fun o => if acc o then normSq (G o) else 0).sum +
        (os.map fun o => if acc o then normSq (D o) else 0).sum +
        (os.map fun o => if acc o then X o else 0).sum := by
    rw [← punct_sum_ite_add, ← punct_sum_ite_add]
    exact congrArg List.sum (List.map_congr_left fun o _ => by rw [hEo o])
  -- The accepted and rejected cross terms cancel.
  have hX : (os.map fun o => if acc o then X o else 0).sum +
      (os.map fun o => if !acc o then X o else 0).sum = 0 := by
    rw [← punct_sum_split]
    exact hXtot
  -- The rejected cross term of `E` and `D`.
  have hY : (os.map fun o => if !acc o then Y o else 0).sum =
      (os.map fun o => if !acc o then X o else 0).sum +
        2 * (os.map fun o => if !acc o then normSq (D o) else 0).sum := by
    rw [← punct_sum_ite_mul, ← punct_sum_ite_add]
    exact congrArg List.sum (List.map_congr_left fun o _ => by rw [hYo o])
  have hDsplit := punct_sum_split os acc (fun o => normSq (D o))
  have hEsplit := punct_sum_split os acc (fun o => normSq (G o + D o))
  have hAD : 0 ≤ (os.map fun o => if acc o then normSq (D o) else 0).sum :=
    punct_sum_ite_nonneg os acc _ fun o _ => state_normSq_nonneg _
  have hRE : 0 ≤ (os.map fun o => if !acc o then normSq (G o + D o) else 0).sum :=
    punct_sum_ite_nonneg os (fun o => !acc o) _ fun o _ => state_normSq_nonneg _
  have hRD : 0 ≤ (os.map fun o => if !acc o then normSq (D o) else 0).sum :=
    punct_sum_ite_nonneg os (fun o => !acc o) _ fun o _ => state_normSq_nonneg _
  -- The rejected quadratic form `t ↦ Σ_rej ‖t•E_o + D_o‖²` is nonnegative.
  have hquad : ∀ t : ℝ, 0 ≤ (os.map fun o => if !acc o then normSq (G o + D o) else 0).sum * (t * t) +
      (os.map fun o => if !acc o then Y o else 0).sum * t +
      (os.map fun o => if !acc o then normSq (D o) else 0).sum := by
    intro t
    have h0 : 0 ≤ (os.map fun o => if !acc o then normSq ((t : ℂ) • (G o + D o) + D o) else 0).sum :=
      punct_sum_ite_nonneg os (fun o => !acc o) _ fun o _ => state_normSq_nonneg _
    have h1 : (os.map fun o => if !acc o then normSq ((t : ℂ) • (G o + D o) + D o) else 0).sum =
        t * t * (os.map fun o => if !acc o then normSq (G o + D o) else 0).sum +
          (os.map fun o => if !acc o then normSq (D o) else 0).sum +
          t * (os.map fun o => if !acc o then Y o else 0).sum := by
      rw [← punct_sum_ite_mul, ← punct_sum_ite_mul, ← punct_sum_ite_add, ← punct_sum_ite_add]
      exact congrArg List.sum (List.map_congr_left fun o _ => by rw [punct_normSq_smul_add])
    linarith
  have hdisc := discrim_le_zero hquad
  unfold discrim at hdisc
  exact punct_core hAG hX hY (by linarith) (by linarith) (by linarith) hAD hRE hRD

/-- The bound `L − 2ε − 2√((1 − L)·ε)` increases with `L` (for `0 ≤ ε`). -/
theorem punct_bound_mono {L A ε : ℝ} (hLA : L ≤ A) (hε : 0 ≤ ε) :
    L - 2 * ε - 2 * Real.sqrt ((1 - L) * ε) ≤ A - 2 * ε - 2 * Real.sqrt ((1 - A) * ε) := by
  have h : (1 - A) * ε ≤ (1 - L) * ε := mul_le_mul_of_nonneg_right (by linarith) hε
  have := Real.sqrt_le_sqrt h
  linarith

/-- **The monotone form**: any `L ≤ Acc` may replace `Acc` in `punct_accepted_ge`. -/
theorem punct_accepted_ge_of_le {ι : Type*} (os : List ι) (acc : ι → Bool) (G D : ι → State)
    (L ε : ℝ)
    (htot : (os.map fun o => normSq (G o + D o)).sum ≤ 1)
    (horth : (os.map fun o => normSq (G o + D o)).sum =
      (os.map fun o => normSq (G o)).sum + (os.map fun o => normSq (D o)).sum)
    (hD : (os.map fun o => normSq (D o)).sum ≤ ε)
    (hL : L ≤ (os.map fun o => if acc o then normSq (G o + D o) else 0).sum) :
    L - 2 * ε - 2 * Real.sqrt ((1 - L) * ε) ≤
      (os.map fun o => if acc o then normSq (G o) else 0).sum := by
  have hε : 0 ≤ ε := le_trans (punct_sum_normSq_nonneg os D) hD
  exact le_trans (punct_bound_mono hL hε) (punct_accepted_ge os acc G D ε htot horth hD)

/-! ## 4. The flag split (for B1.10c) -/

/-- States with disjoint supports are orthogonal. -/
theorem punct_inner_eq_zero_of_disjoint (u v : State) (h : Disjoint u.support v.support) :
    inner u v = 0 := by
  unfold inner Finsupp.sum
  refine Finset.sum_eq_zero fun s hs => ?_
  have hv : v s = 0 := Finsupp.notMem_support_iff.mp (Finset.disjoint_left.mp h hs)
  simp [hv]

/-- **The flag split**: states with disjoint supports satisfy `‖u + v‖² = ‖u‖² + ‖v‖²`. -/
theorem punct_normSq_add_of_disjoint (u v : State) (h : Disjoint u.support v.support) :
    normSq (u + v) = normSq u + normSq v := by
  rw [punct_normSq_add, punct_inner_eq_zero_of_disjoint u v h,
    punct_inner_eq_zero_of_disjoint v u h.symm]
  simp

/-- A support-disjoint part of a state carries at most the state's mass. -/
theorem punct_normSq_le_of_disjoint (u v : State) (h : Disjoint u.support v.support) :
    normSq u ≤ normSq (u + v) := by
  rw [punct_normSq_add_of_disjoint u v h]
  linarith [state_normSq_nonneg v]

/-- The flag split summed over a list. -/
theorem punct_sum_normSq_add_of_disjoint {ι : Type*} (os : List ι) (u v : ι → State)
    (h : ∀ o ∈ os, Disjoint (u o).support (v o).support) :
    (os.map fun o => normSq (u o + v o)).sum =
      (os.map fun o => normSq (u o)).sum + (os.map fun o => normSq (v o)).sum := by
  rw [← List.sum_map_add]
  exact congrArg List.sum
    (List.map_congr_left fun o ho => punct_normSq_add_of_disjoint _ _ (h o ho))

/-- The flag split summed over the accepted outcomes. -/
theorem punct_sum_ite_normSq_add_of_disjoint {ι : Type*} (os : List ι) (acc : ι → Bool)
    (u v : ι → State) (h : ∀ o ∈ os, Disjoint (u o).support (v o).support) :
    (os.map fun o => if acc o then normSq (u o + v o) else 0).sum =
      (os.map fun o => if acc o then normSq (u o) else 0).sum +
        (os.map fun o => if acc o then normSq (v o) else 0).sum := by
  rw [← punct_sum_ite_add]
  exact congrArg List.sum
    (List.map_congr_left fun o ho => by rw [punct_normSq_add_of_disjoint _ _ (h o ho)])

/-- The accepted mass is at least that of a support-disjoint part (B1.10c's inequality). -/
theorem punct_sum_ite_le_of_disjoint {ι : Type*} (os : List ι) (acc : ι → Bool) (u v : ι → State)
    (h : ∀ o ∈ os, Disjoint (u o).support (v o).support) :
    (os.map fun o => if acc o then normSq (u o) else 0).sum ≤
      (os.map fun o => if acc o then normSq (u o + v o) else 0).sum := by
  rw [punct_sum_ite_normSq_add_of_disjoint os acc u v h]
  linarith [punct_sum_ite_nonneg os acc (fun o => normSq (v o)) fun o _ => state_normSq_nonneg _]

/-- The filter form of the flag split: `‖ψ‖² = ‖ψ.filter P‖² + ‖ψ.filter ¬P‖²`. -/
theorem punct_normSq_filter_add (P : BasisState → Prop) [DecidablePred P] (ψ : State) :
    normSq ψ = normSq (ψ.filter P) + normSq (ψ.filter fun s => ¬ P s) := by
  conv_lhs => rw [← Finsupp.filter_pos_add_filter_neg ψ P]
  apply punct_normSq_add_of_disjoint
  rw [Finsupp.support_filter, Finsupp.support_filter]
  exact Finset.disjoint_filter_filter_not _ _ _

/-- The accepted mass of a filtered family is at most the accepted mass of the family. -/
theorem punct_sum_ite_filter_le {ι : Type*} (os : List ι) (acc : ι → Bool)
    (P : BasisState → Prop) [DecidablePred P] (B : ι → State) :
    (os.map fun o => if acc o then normSq ((B o).filter P) else 0).sum ≤
      (os.map fun o => if acc o then normSq (B o) else 0).sum := by
  apply List.sum_le_sum
  intro o _
  by_cases hp : acc o
  · rw [if_pos hp, if_pos hp]
    exact normSq_filter_le P (B o)
  · rw [if_neg hp, if_neg hp]

/-! ## 5. The assembly with Young's inequality (R22) -/

/-- **The assembly**: for `0 < t ≤ 1`, the punctured bound for the exact non-O-row part `G` and Young's
inequality (R22's `list_sum_young_ite`) for the actual non-O-row part `B` with `Σ_o ‖B_o − G_o‖² ≤ 2ε'`
give `Σ_o [acc o]·‖B_o‖² ≥ (1 − t)·[L − 2ε − 2√((1 − L)·ε)] − (1/t − 1)·2ε'`. -/
theorem punct_assembly {ι : Type*} (os : List ι) (acc : ι → Bool) (G D B : ι → State)
    (L ε ε' t : ℝ) (ht : 0 < t) (ht1 : t ≤ 1)
    (htot : (os.map fun o => normSq (G o + D o)).sum ≤ 1)
    (horth : (os.map fun o => normSq (G o + D o)).sum =
      (os.map fun o => normSq (G o)).sum + (os.map fun o => normSq (D o)).sum)
    (hD : (os.map fun o => normSq (D o)).sum ≤ ε)
    (hL : L ≤ (os.map fun o => if acc o then normSq (G o + D o) else 0).sum)
    (hB : (os.map fun o => normSq (B o - G o)).sum ≤ 2 * ε') :
    (1 - t) * (L - 2 * ε - 2 * Real.sqrt ((1 - L) * ε)) - (1 / t - 1) * (2 * ε') ≤
      (os.map fun o => if acc o then normSq (B o) else 0).sum := by
  have hG := punct_accepted_ge_of_le os acc G D L ε htot horth hD hL
  have hY := list_sum_young_ite os acc G B t ht ht1
  have h1 := mul_le_mul_of_nonneg_left hG (sub_nonneg.mpr ht1)
  have h2 := mul_le_mul_of_nonneg_left hB (young_coeff_nonneg ht ht1)
  linarith

/-- The assembly with the flag split built in: the actual non-O-row part is the filter `(B_o).filter P`
of the actual state `B_o` (for O3b, `P` = wire 838 clear), and the conclusion bounds `Acc(B)`. -/
theorem punct_assembly_filter {ι : Type*} (os : List ι) (acc : ι → Bool) (G D B : ι → State)
    (P : BasisState → Prop) [DecidablePred P] (L ε ε' t : ℝ) (ht : 0 < t) (ht1 : t ≤ 1)
    (htot : (os.map fun o => normSq (G o + D o)).sum ≤ 1)
    (horth : (os.map fun o => normSq (G o + D o)).sum =
      (os.map fun o => normSq (G o)).sum + (os.map fun o => normSq (D o)).sum)
    (hD : (os.map fun o => normSq (D o)).sum ≤ ε)
    (hL : L ≤ (os.map fun o => if acc o then normSq (G o + D o) else 0).sum)
    (hB : (os.map fun o => normSq ((B o).filter P - G o)).sum ≤ 2 * ε') :
    (1 - t) * (L - 2 * ε - 2 * Real.sqrt ((1 - L) * ε)) - (1 / t - 1) * (2 * ε') ≤
      (os.map fun o => if acc o then normSq (B o) else 0).sum :=
  le_trans (punct_assembly os acc G D (fun o => (B o).filter P) L ε ε' t ht ht1 htot horth hD hL hB)
    (punct_sum_ite_filter_le os acc P B)

/-- The assembly with a support-disjoint split `B⁰_o + B¹_o` of the actual state. -/
theorem punct_assembly_split {ι : Type*} (os : List ι) (acc : ι → Bool) (G D B0 B1 : ι → State)
    (L ε ε' t : ℝ) (ht : 0 < t) (ht1 : t ≤ 1)
    (htot : (os.map fun o => normSq (G o + D o)).sum ≤ 1)
    (horth : (os.map fun o => normSq (G o + D o)).sum =
      (os.map fun o => normSq (G o)).sum + (os.map fun o => normSq (D o)).sum)
    (hD : (os.map fun o => normSq (D o)).sum ≤ ε)
    (hL : L ≤ (os.map fun o => if acc o then normSq (G o + D o) else 0).sum)
    (hdisj : ∀ o ∈ os, Disjoint (B0 o).support (B1 o).support)
    (hB : (os.map fun o => normSq (B0 o - G o)).sum ≤ 2 * ε') :
    (1 - t) * (L - 2 * ε - 2 * Real.sqrt ((1 - L) * ε)) - (1 / t - 1) * (2 * ε') ≤
      (os.map fun o => if acc o then normSq (B0 o + B1 o) else 0).sum :=
  le_trans (punct_assembly os acc G D B0 L ε ε' t ht ht1 htot horth hD hL hB)
    (punct_sum_ite_le_of_disjoint os acc B0 B1 hdisj)

/-- One level of a nested list sum, flattened. -/
theorem punct_sum_flatMap {α β : Type*} (xs : List α) (F : α → List β) (g : β → ℝ) :
    (xs.map fun x => ((F x).map g).sum).sum = ((xs.flatMap F).map g).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [List.flatMap_cons, List.map_append, List.sum_append, ih]

/-- A sum over three nested lists is a sum over the list of triples. -/
theorem punct_sum3_flat {α β γ : Type*} (xs : List α) (ys : List β) (zs : List γ)
    (f : α → β → γ → ℝ) :
    (xs.map fun x => (ys.map fun y => (zs.map fun z => f x y z).sum).sum).sum =
      ((xs.flatMap fun x => ys.flatMap fun y => zs.map fun z => (x, y, z)).map
        fun p => f p.1 p.2.1 p.2.2).sum := by
  rw [← punct_sum_flatMap]
  refine congrArg List.sum (List.map_congr_left fun x _ => ?_)
  rw [← punct_sum_flatMap]
  refine congrArg List.sum (List.map_congr_left fun y _ => ?_)
  simp [List.map_map, Function.comp_def]

/-- The assembly over three nested outcome lists (the shape of R20's `b1RoundSource_fixedPair_mass`
and R22's `list_sum3_young_ite`). -/
theorem punct_assembly3 {α β γ : Type*} (xs : List α) (ys : List β) (zs : List γ)
    (acc : α → β → γ → Bool) (G D B : α → β → γ → State) (L ε ε' t : ℝ) (ht : 0 < t) (ht1 : t ≤ 1)
    (htot : (xs.map fun x => (ys.map fun y => (zs.map fun z =>
      normSq (G x y z + D x y z)).sum).sum).sum ≤ 1)
    (horth : (xs.map fun x => (ys.map fun y => (zs.map fun z =>
        normSq (G x y z + D x y z)).sum).sum).sum =
      (xs.map fun x => (ys.map fun y => (zs.map fun z => normSq (G x y z)).sum).sum).sum +
        (xs.map fun x => (ys.map fun y => (zs.map fun z => normSq (D x y z)).sum).sum).sum)
    (hD : (xs.map fun x => (ys.map fun y => (zs.map fun z => normSq (D x y z)).sum).sum).sum ≤ ε)
    (hL : L ≤ (xs.map fun x => (ys.map fun y => (zs.map fun z =>
      if acc x y z then normSq (G x y z + D x y z) else 0).sum).sum).sum)
    (hB : (xs.map fun x => (ys.map fun y => (zs.map fun z =>
      normSq (B x y z - G x y z)).sum).sum).sum ≤ 2 * ε') :
    (1 - t) * (L - 2 * ε - 2 * Real.sqrt ((1 - L) * ε)) - (1 / t - 1) * (2 * ε') ≤
      (xs.map fun x => (ys.map fun y => (zs.map fun z =>
        if acc x y z then normSq (B x y z) else 0).sum).sum).sum := by
  rw [punct_sum3_flat xs ys zs (fun x y z => normSq (G x y z + D x y z))] at htot horth
  rw [punct_sum3_flat xs ys zs (fun x y z => normSq (G x y z)),
    punct_sum3_flat xs ys zs (fun x y z => normSq (D x y z))] at horth
  rw [punct_sum3_flat xs ys zs (fun x y z => normSq (D x y z))] at hD
  rw [punct_sum3_flat xs ys zs
    (fun x y z => if acc x y z then normSq (G x y z + D x y z) else 0)] at hL
  rw [punct_sum3_flat xs ys zs (fun x y z => normSq (B x y z - G x y z))] at hB
  rw [punct_sum3_flat xs ys zs (fun x y z => if acc x y z then normSq (B x y z) else 0)]
  -- Name the list of triples explicitly: leaving it to unification times out in `whnf`.
  have h := punct_assembly (xs.flatMap fun x => ys.flatMap fun y => zs.map fun z => (x, y, z))
    (fun p => acc p.1 p.2.1 p.2.2) (fun p => G p.1 p.2.1 p.2.2) (fun p => D p.1 p.2.1 p.2.2)
    (fun p => B p.1 p.2.1 p.2.2) L ε ε' t ht ht1
  exact h htot horth hD hL hB

/-- A sum over four nested lists is a sum over the list of quadruples. -/
theorem punct_sum4_flat {α β γ δ : Type*} (xs : List α) (ys : List β) (zs : List γ) (ws : List δ)
    (f : α → β → γ → δ → ℝ) :
    (xs.map fun x => (ys.map fun y => (zs.map fun z => (ws.map fun w => f x y z w).sum).sum).sum).sum =
      ((xs.flatMap fun x => ys.flatMap fun y => zs.flatMap fun z => ws.map fun w => (x, y, z, w)).map
        fun p => f p.1 p.2.1 p.2.2.1 p.2.2.2).sum := by
  rw [← punct_sum_flatMap]
  refine congrArg List.sum (List.map_congr_left fun x _ => ?_)
  rw [← punct_sum_flatMap]
  refine congrArg List.sum (List.map_congr_left fun y _ => ?_)
  rw [← punct_sum_flatMap]
  refine congrArg List.sum (List.map_congr_left fun z _ => ?_)
  simp [List.map_map, Function.comp_def]

/-- The assembly over four nested outcome lists: the shape of O3b's accepted mass in B1.10b, with the
outcome `(bl, br, lp, rp)` (the 9-bit and 7-bit first-block words, then the left and right output paths). -/
theorem punct_assembly4 {α β γ δ : Type*} (xs : List α) (ys : List β) (zs : List γ) (ws : List δ)
    (acc : α → β → γ → δ → Bool) (G D B : α → β → γ → δ → State) (L ε ε' t : ℝ) (ht : 0 < t)
    (ht1 : t ≤ 1)
    (htot : (xs.map fun x => (ys.map fun y => (zs.map fun z => (ws.map fun w =>
      normSq (G x y z w + D x y z w)).sum).sum).sum).sum ≤ 1)
    (horth : (xs.map fun x => (ys.map fun y => (zs.map fun z => (ws.map fun w =>
        normSq (G x y z w + D x y z w)).sum).sum).sum).sum =
      (xs.map fun x => (ys.map fun y => (zs.map fun z => (ws.map fun w =>
        normSq (G x y z w)).sum).sum).sum).sum +
      (xs.map fun x => (ys.map fun y => (zs.map fun z => (ws.map fun w =>
        normSq (D x y z w)).sum).sum).sum).sum)
    (hD : (xs.map fun x => (ys.map fun y => (zs.map fun z => (ws.map fun w =>
      normSq (D x y z w)).sum).sum).sum).sum ≤ ε)
    (hL : L ≤ (xs.map fun x => (ys.map fun y => (zs.map fun z => (ws.map fun w =>
      if acc x y z w then normSq (G x y z w + D x y z w) else 0).sum).sum).sum).sum)
    (hB : (xs.map fun x => (ys.map fun y => (zs.map fun z => (ws.map fun w =>
      normSq (B x y z w - G x y z w)).sum).sum).sum).sum ≤ 2 * ε') :
    (1 - t) * (L - 2 * ε - 2 * Real.sqrt ((1 - L) * ε)) - (1 / t - 1) * (2 * ε') ≤
      (xs.map fun x => (ys.map fun y => (zs.map fun z => (ws.map fun w =>
        if acc x y z w then normSq (B x y z w) else 0).sum).sum).sum).sum := by
  rw [punct_sum4_flat xs ys zs ws (fun x y z w => normSq (G x y z w + D x y z w))] at htot horth
  rw [punct_sum4_flat xs ys zs ws (fun x y z w => normSq (G x y z w)),
    punct_sum4_flat xs ys zs ws (fun x y z w => normSq (D x y z w))] at horth
  rw [punct_sum4_flat xs ys zs ws (fun x y z w => normSq (D x y z w))] at hD
  rw [punct_sum4_flat xs ys zs ws
    (fun x y z w => if acc x y z w then normSq (G x y z w + D x y z w) else 0)] at hL
  rw [punct_sum4_flat xs ys zs ws (fun x y z w => normSq (B x y z w - G x y z w))] at hB
  rw [punct_sum4_flat xs ys zs ws (fun x y z w => if acc x y z w then normSq (B x y z w) else 0)]
  have h := punct_assembly
    (xs.flatMap fun x => ys.flatMap fun y => zs.flatMap fun z => ws.map fun w => (x, y, z, w))
    (fun p => acc p.1 p.2.1 p.2.2.1 p.2.2.2) (fun p => G p.1 p.2.1 p.2.2.1 p.2.2.2)
    (fun p => D p.1 p.2.1 p.2.2.1 p.2.2.2) (fun p => B p.1 p.2.1 p.2.2.1 p.2.2.2) L ε ε' t ht ht1
  exact h htot horth hD hL hB

/-! ## 6. Numeric instances -/

/-- `(L, ε, ε', t) = (9983/10000, 2^-9, 2^-200, 2^-100)` gives more than `99/100`
(the value is ≈ 0.990749; `√((1 − L)·2^-9) ≤ 183/100000`). -/
theorem punct_numeric_oRow :
    (99:ℝ) / 100 ≤ (1 - 1 / 2 ^ 100) * ((9983:ℝ) / 10000 - 2 * (1 / 2 ^ 9) -
        2 * Real.sqrt ((1 - (9983:ℝ) / 10000) * (1 / 2 ^ 9))) -
      (1 / (1 / 2 ^ 100) - 1) * (2 * (1 / 2 ^ 200)) := by
  have hs : Real.sqrt ((1 - (9983:ℝ) / 10000) * (1 / 2 ^ 9)) ≤ 183 / 100000 :=
    (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
  generalize Real.sqrt ((1 - (9983:ℝ) / 10000) * (1 / 2 ^ 9)) = s at hs ⊢
  norm_num
  linarith

/-- `(L, ε, ε', t) = (9983/10000, 0, 2^-23, 2^-11)` gives more than `99/100` (≈ 0.997325). -/
theorem punct_numeric_noORow :
    (99:ℝ) / 100 ≤ (1 - 1 / 2 ^ 11) * ((9983:ℝ) / 10000 - 2 * 0 -
        2 * Real.sqrt ((1 - (9983:ℝ) / 10000) * 0)) -
      (1 / (1 / 2 ^ 11) - 1) * (2 * (1 / 2 ^ 23)) := by
  simp only [mul_zero, Real.sqrt_zero]
  norm_num

/-- **The O-row instance**: with `L = 9983/10000`, `ε = 2^-9` and `ε' = 2^-200`, the actual non-O-row part
has accepted mass at least `99/100` (`t = 2^-100`). -/
theorem punct_success_oRow {ι : Type*} (os : List ι) (acc : ι → Bool) (G D B : ι → State)
    (htot : (os.map fun o => normSq (G o + D o)).sum ≤ 1)
    (horth : (os.map fun o => normSq (G o + D o)).sum =
      (os.map fun o => normSq (G o)).sum + (os.map fun o => normSq (D o)).sum)
    (hD : (os.map fun o => normSq (D o)).sum ≤ 1 / 2 ^ 9)
    (hL : (9983:ℝ) / 10000 ≤ (os.map fun o => if acc o then normSq (G o + D o) else 0).sum)
    (hB : (os.map fun o => normSq (B o - G o)).sum ≤ 2 * (1 / 2 ^ 200)) :
    (99:ℝ) / 100 ≤ (os.map fun o => if acc o then normSq (B o) else 0).sum :=
  le_trans punct_numeric_oRow
    (punct_assembly os acc G D B _ _ _ (1 / 2 ^ 100) (by positivity) (by norm_num)
      htot horth hD hL hB)

/-- **The instance without O rows**: with `L = 9983/10000`, `ε = 0` and `ε' = 2^-23`, the actual part has
accepted mass at least `99/100` (`t = 2^-11`). -/
theorem punct_success_noORow {ι : Type*} (os : List ι) (acc : ι → Bool) (G D B : ι → State)
    (htot : (os.map fun o => normSq (G o + D o)).sum ≤ 1)
    (horth : (os.map fun o => normSq (G o + D o)).sum =
      (os.map fun o => normSq (G o)).sum + (os.map fun o => normSq (D o)).sum)
    (hD : (os.map fun o => normSq (D o)).sum ≤ 0)
    (hL : (9983:ℝ) / 10000 ≤ (os.map fun o => if acc o then normSq (G o + D o) else 0).sum)
    (hB : (os.map fun o => normSq (B o - G o)).sum ≤ 2 * (1 / 2 ^ 23)) :
    (99:ℝ) / 100 ≤ (os.map fun o => if acc o then normSq (B o) else 0).sum :=
  le_trans punct_numeric_noORow
    (punct_assembly os acc G D B _ _ _ (1 / 2 ^ 11) (by positivity) (by norm_num)
      htot horth hD hL hB)

/-- The instance without O rows and without a `D` family: Young's inequality alone, with
`L = 9983/10000`, `ε' = 2^-23` and `t = 2^-11`. -/
theorem punct_success_exact {ι : Type*} (os : List ι) (acc : ι → Bool) (G B : ι → State)
    (hL : (9983:ℝ) / 10000 ≤ (os.map fun o => if acc o then normSq (G o) else 0).sum)
    (hB : (os.map fun o => normSq (B o - G o)).sum ≤ 2 * (1 / 2 ^ 23)) :
    (99:ℝ) / 100 ≤ (os.map fun o => if acc o then normSq (B o) else 0).sum := by
  have ht : (0:ℝ) < 1 / 2 ^ 11 := by positivity
  have ht1 : (1:ℝ) / 2 ^ 11 ≤ 1 := by norm_num
  have hY := list_sum_young_ite os acc G B (1 / 2 ^ 11) ht ht1
  have h1 := mul_le_mul_of_nonneg_left hL (sub_nonneg.mpr ht1)
  have h2 := mul_le_mul_of_nonneg_left hB (young_coeff_nonneg ht ht1)
  have hnum : (99:ℝ) / 100 ≤ (1 - 1 / 2 ^ 11) * ((9983:ℝ) / 10000) -
      (1 / (1 / 2 ^ 11) - 1) * (2 * (1 / 2 ^ 23)) := by norm_num
  linarith

/-! ## 7. Non-vacuity witnesses -/

/-- Two distinct basis states. -/
theorem punct_basis_ne : zeroBasisState ≠ zeroBasisState[0 ↦ true] := by
  intro h
  have h0 := congrFun h 0
  simp [zeroBasisState, upd] at h0

/-- `‖a·|s⟩‖² = a·a` for real `a`. -/
theorem punct_normSq_real_smul_ket (a : ℝ) (s : BasisState) :
    normSq ((a : ℂ) • ket s) = a * a := by
  unfold normSq
  rw [inner_smul_smul, inner_ket_self]
  simp

/-- Multiples of distinct kets have disjoint supports. -/
theorem punct_disjoint_smul_ket (a b : ℂ) {s t : BasisState} (h : s ≠ t) :
    Disjoint (a • ket s).support (b • ket t).support := by
  refine Finset.disjoint_of_subset_left (Finsupp.support_smul.trans Finsupp.support_single_subset) ?_
  refine Finset.disjoint_of_subset_right (Finsupp.support_smul.trans Finsupp.support_single_subset) ?_
  exact Finset.disjoint_singleton.mpr h

/-- Witness family `G`: amplitude `999/1000` on `|0…0⟩`. -/
def punctWitnessG : Unit → State := fun _ => ((999 / 1000 : ℝ) : ℂ) • ket zeroBasisState

/-- Witness family `D`: amplitude `1/50` on `|0…0⟩` with wire 0 set. -/
def punctWitnessD : Unit → State := fun _ => ((1 / 50 : ℝ) : ℂ) • ket (zeroBasisState[0 ↦ true])

/-- Witness acceptance predicate: accept everything. -/
def punctWitnessAcc : Unit → Bool := fun _ => true

/-- **Non-vacuity of 1 and 4**: the witness meets every hypothesis of `punct_accepted_ge`,
`punct_assembly` and `punct_success_oRow` at `(L, ε, ε', t) = (9983/10000, 2^-9, 2^-200, 2^-100)` with
`B = G`, and its O-row part has positive mass (`Σ_o ‖D_o‖² = 1/2500`). -/
theorem punct_witness_hyps :
    ([()].map fun o => normSq (punctWitnessG o + punctWitnessD o)).sum ≤ 1 ∧
    ([()].map fun o => normSq (punctWitnessG o + punctWitnessD o)).sum =
      ([()].map fun o => normSq (punctWitnessG o)).sum +
        ([()].map fun o => normSq (punctWitnessD o)).sum ∧
    ([()].map fun o => normSq (punctWitnessD o)).sum ≤ 1 / 2 ^ 9 ∧
    ([()].map fun o => normSq (punctWitnessD o)).sum = 1 / 2500 ∧
    (9983:ℝ) / 10000 ≤ ([()].map fun o =>
      if punctWitnessAcc o then normSq (punctWitnessG o + punctWitnessD o) else 0).sum ∧
    ([()].map fun o => normSq (punctWitnessG o - punctWitnessG o)).sum ≤ 2 * (1 / 2 ^ 200) ∧
    (0:ℝ) < 1 / 2 ^ 100 ∧ (1:ℝ) / 2 ^ 100 ≤ 1 := by
  have hdisj := punct_disjoint_smul_ket ((999 / 1000 : ℝ) : ℂ) ((1 / 50 : ℝ) : ℂ) punct_basis_ne
  have hG : normSq (punctWitnessG ()) = 998001 / 1000000 := by
    rw [punctWitnessG, punct_normSq_real_smul_ket]
    norm_num
  have hDm : normSq (punctWitnessD ()) = 1 / 2500 := by
    rw [punctWitnessD, punct_normSq_real_smul_ket]
    norm_num
  have hGD : normSq (punctWitnessG () + punctWitnessD ()) = 998401 / 1000000 := by
    rw [punctWitnessG, punctWitnessD, punct_normSq_add_of_disjoint _ _ hdisj,
      punct_normSq_real_smul_ket, punct_normSq_real_smul_ket]
    norm_num
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, punctWitnessAcc,
    if_true, sub_self, normSq_zero, hG, hDm, hGD]
  norm_num

/-- `punct_success_oRow` applied to the witness. -/
theorem punct_witness_success :
    (99:ℝ) / 100 ≤ ([()].map fun o =>
      if punctWitnessAcc o then normSq (punctWitnessG o) else 0).sum :=
  punct_success_oRow [()] punctWitnessAcc punctWitnessG punctWitnessD punctWitnessG
    punct_witness_hyps.1 punct_witness_hyps.2.1 punct_witness_hyps.2.2.1
    punct_witness_hyps.2.2.2.2.1 punct_witness_hyps.2.2.2.2.2.1

/-- **Non-vacuity of the instance without O rows**: `punct_success_noORow` applies to one outcome with
`G = B = |0…0⟩`, `D = 0` and `acc = true`; each hypothesis is discharged here. -/
theorem punct_witness_noORow :
    (99:ℝ) / 100 ≤ ([()].map fun _ => if true then normSq (ket zeroBasisState) else 0).sum :=
  punct_success_noORow [()] (fun _ => true) (fun _ => ket zeroBasisState) (fun _ => 0)
    (fun _ => ket zeroBasisState) (by simp) (by simp) (by simp) (by norm_num) (by norm_num)

/-- **Non-vacuity of the form without `D`**: `punct_success_exact` applies to one outcome with
`G = B = |0…0⟩` and `acc = true`; each hypothesis is discharged here. -/
theorem punct_witness_exact :
    (99:ℝ) / 100 ≤ ([()].map fun _ => if true then normSq (ket zeroBasisState) else 0).sum :=
  punct_success_exact [()] (fun _ => true) (fun _ => ket zeroBasisState) (fun _ => ket zeroBasisState)
    (by norm_num) (by norm_num)

end
end ShorECDLP.Paper2607_13816.ChallengeMigration
