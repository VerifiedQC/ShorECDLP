import ShorECDLP.Framework.Quantum.Interference

/-!
# B1.2: Young's inequality for squared norms and Born mass

The framework's `normSq_interference` and `Instrument.bornMass_interference`
(`Framework/Quantum/Interference.lean`, `TerminalInterference.lean`) fix the constants at
`(3/4)·‖u‖² − 3·‖v‖² ≤ ‖u + v‖²`. B1.7 compares B1's round with the exact reference through a
perturbation whose summed squared norm is tiny, so it needs the parametrized form

  `(1 − t)·‖u‖² − (1/t − 1)·‖v‖² ≤ ‖u + v‖²`  for every `t > 0`.

- **The key fact.** `‖t•u + v‖² ≥ 0` reads `0 ≤ t²‖u‖² + ‖v‖² + t·X` with
  `X = Re⟨u, v⟩ + Re⟨v, u⟩`, and `‖u + v‖² = ‖u‖² + ‖v‖² + X`. Dividing by `t > 0` gives
  `−X ≤ t‖u‖² + ‖v‖²/t`, which is the inequality (`normSq_young`). Conjugate symmetry of the
  framework's `inner` is not needed: only the sum `X` enters.
- **Hypotheses.** `normSq_young` and `Instrument.bornMass_young` hold for every `t > 0`. The bound
  `t ≤ 1` enters only where the coefficient `1/t − 1` must be nonnegative (`young_coeff_nonneg`):
  the forms with an acceptance predicate, where a rejected outcome contributes `−(1/t − 1)·‖w − u‖²`.
- **List sums for B1.7.** `list_sum_young` sums any pointwise Young-type inequality over a list; its
  summands are arbitrary functions, so it nests. `list_sum_young_ite` is the one-level form with a
  predicate, and `list_sum3_young_ite` the three-level form in the `List.map`/`List.sum` shape of
  `b1RoundSource_fixedPair_mass` and `b1Round_delta_le_of_count` (`B1Round.lean`).
  `list_sum3_young_ite_of_le` plugs in a bound on the perturbation sum.
- **Vacuity.** `t = 1/2` meets `0 < t` and `t ≤ 1`; `normSq_young_half` is the instance
  `½·‖u‖² − ‖v‖² ≤ ‖u + v‖²`.

The declarations live in `ShorECDLP.Paper2607_13816.ChallengeMigration`, like the other B1 files;
no framework name is added. Inside that namespace `Instrument.bornMass_young I ψ φ t ht` resolves;
the dot form `I.bornMass_young` does not.
-/

namespace ShorECDLP.Paper2607_13816.ChallengeMigration
open Quantum
noncomputable section

/-- Squared norms are nonnegative (the framework's own lemma, `mass_nonneg`, is private). -/
theorem state_normSq_nonneg (ψ : State) : 0 ≤ normSq ψ := by
  have h := (normSq_interference (0 : State) ψ).2
  simp only [zero_add, normSq_zero, mul_zero] at h
  linarith

/-- The Young coefficient `1/t − 1` is nonnegative for `0 < t ≤ 1`. -/
theorem young_coeff_nonneg {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) : 0 ≤ 1 / t - 1 :=
  sub_nonneg.mpr (one_le_one_div ht ht1)

private theorem b1y_normSq_add (u v : State) :
    normSq (u + v) = normSq u + normSq v + ((inner u v).re + (inner v u).re) := by
  unfold normSq
  rw [inner_add_add]
  simp only [Complex.add_re]
  ring

private theorem b1y_normSq_smul_add (u v : State) (t : ℝ) :
    normSq ((t : ℂ) • u + v) =
      t ^ 2 * normSq u + normSq v + t * ((inner u v).re + (inner v u).re) := by
  unfold normSq
  rw [inner_add_add, inner_smul_smul, inner_smul_left, inner_smul_right]
  simp only [Complex.add_re, Complex.conj_ofReal, mul_assoc, Complex.re_ofReal_mul]
  ring

/-- **Young's inequality** for squared norms: `(1 − t)·‖u‖² − (1/t − 1)·‖v‖² ≤ ‖u + v‖²`
for every `t > 0`. -/
theorem normSq_young (u v : State) (t : ℝ) (ht : 0 < t) :
    (1 - t) * normSq u - (1/t - 1) * normSq v ≤ normSq (u + v) := by
  have hT := state_normSq_nonneg ((t : ℂ) • u + v)
  rw [b1y_normSq_smul_add] at hT
  rw [b1y_normSq_add]
  have hdiv := div_nonneg hT ht.le
  have heq : (t ^ 2 * normSq u + normSq v + t * ((inner u v).re + (inner v u).re)) / t =
      t * normSq u + normSq v / t + ((inner u v).re + (inner v u).re) := by
    field_simp
  have hB : (1 / t - 1) * normSq v = normSq v / t - normSq v := by ring
  rw [heq] at hdiv
  rw [hB]
  linarith

/-- A pointwise Young-type inequality sums over a list. The summands are arbitrary functions,
so the lemma nests over `List.map`/`List.sum` sums of any depth. -/
theorem list_sum_young {α : Type*} (xs : List α) (t : ℝ) (a b c : α → ℝ)
    (h : ∀ x ∈ xs, (1 - t) * a x - (1/t - 1) * b x ≤ c x) :
    (1 - t) * (xs.map a).sum - (1/t - 1) * (xs.map b).sum ≤ (xs.map c).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    have hx := h x List.mem_cons_self
    have hxs := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    calc (1 - t) * (a x + (xs.map a).sum) - (1/t - 1) * (b x + (xs.map b).sum)
        = ((1 - t) * a x - (1/t - 1) * b x) +
            ((1 - t) * (xs.map a).sum - (1/t - 1) * (xs.map b).sum) := by ring
      _ ≤ c x + (xs.map c).sum := add_le_add hx hxs

/-- **Young's inequality for Born mass**, branch by branch:
`(1 − t)·b(ψ) − (1/t − 1)·b(φ) ≤ b(ψ + φ)` for every `t > 0`. The parametrized form of
`Instrument.bornMass_interference`. -/
theorem Instrument.bornMass_young (I : Instrument) (ψ φ : State) (t : ℝ) (ht : 0 < t) :
    (1 - t) * I.bornMass ψ - (1/t - 1) * I.bornMass φ ≤ I.bornMass (ψ + φ) :=
  list_sum_young I t _ _ _ fun b _ => by
    rw [map_add]
    exact normSq_young (b.kraus ψ) (b.kraus φ) t ht

/-- The accepted-or-not form at one outcome, with the perturbation written as `w − u`:
`(1 − t)·[p]‖u‖² − (1/t − 1)·‖w − u‖² ≤ [p]‖w‖²` for `0 < t ≤ 1`. -/
theorem normSq_young_ite (p : Bool) (u w : State) (t : ℝ) (ht : 0 < t) (ht1 : t ≤ 1) :
    (1 - t) * (if p then normSq u else 0) - (1/t - 1) * normSq (w - u) ≤
      (if p then normSq w else 0) := by
  by_cases hp : p = true
  · rw [if_pos hp, if_pos hp]
    have h := normSq_young u (w - u) t ht
    rwa [add_comm, sub_add_cancel] at h
  · rw [if_neg hp, if_neg hp, mul_zero, zero_sub, neg_nonpos]
    exact mul_nonneg (young_coeff_nonneg ht ht1) (state_normSq_nonneg _)

/-- **The list-sum form**: over any list,
`(1 − t)·Σ_x [p x]‖u x‖² − (1/t − 1)·Σ_x ‖w x − u x‖² ≤ Σ_x [p x]‖w x‖²` for `0 < t ≤ 1`. -/
theorem list_sum_young_ite {α : Type*} (xs : List α) (p : α → Bool) (u w : α → State)
    (t : ℝ) (ht : 0 < t) (ht1 : t ≤ 1) :
    (1 - t) * (xs.map (fun x => if p x then normSq (u x) else 0)).sum -
        (1/t - 1) * (xs.map (fun x => normSq (w x - u x))).sum ≤
      (xs.map (fun x => if p x then normSq (w x) else 0)).sum :=
  list_sum_young xs t _ _ _ fun x _ => normSq_young_ite (p x) (u x) (w x) t ht ht1

/-- The list-sum form over three nested lists, in the `List.map`/`List.sum` shape of
`b1RoundSource_fixedPair_mass` (outcome `(x, y, z) = (firstOut, lp, rp)`). -/
theorem list_sum3_young_ite {α β γ : Type*} (xs : List α) (ys : List β) (zs : List γ)
    (p : α → β → γ → Bool) (u w : α → β → γ → State) (t : ℝ) (ht : 0 < t) (ht1 : t ≤ 1) :
    (1 - t) * (xs.map (fun x => (ys.map (fun y => (zs.map (fun z =>
          if p x y z then normSq (u x y z) else 0)).sum)).sum)).sum -
        (1/t - 1) * (xs.map (fun x => (ys.map (fun y => (zs.map (fun z =>
          normSq (w x y z - u x y z))).sum)).sum)).sum ≤
      (xs.map (fun x => (ys.map (fun y => (zs.map (fun z =>
          if p x y z then normSq (w x y z) else 0)).sum)).sum)).sum :=
  list_sum_young xs t _ _ _ fun x _ =>
    list_sum_young ys t _ _ _ fun y _ =>
      list_sum_young_ite zs (p x y) (u x y) (w x y) t ht ht1

/-- `list_sum3_young_ite` with a bound `ε` on the perturbation sum (for B1.7, `ε = 2^-236` from
`b1Round_delta_le_of_count`). -/
theorem list_sum3_young_ite_of_le {α β γ : Type*} (xs : List α) (ys : List β) (zs : List γ)
    (p : α → β → γ → Bool) (u w : α → β → γ → State) (t : ℝ) (ht : 0 < t) (ht1 : t ≤ 1)
    (ε : ℝ) (hε : (xs.map (fun x => (ys.map (fun y => (zs.map (fun z =>
          normSq (w x y z - u x y z))).sum)).sum)).sum ≤ ε) :
    (1 - t) * (xs.map (fun x => (ys.map (fun y => (zs.map (fun z =>
          if p x y z then normSq (u x y z) else 0)).sum)).sum)).sum - (1/t - 1) * ε ≤
      (xs.map (fun x => (ys.map (fun y => (zs.map (fun z =>
          if p x y z then normSq (w x y z) else 0)).sum)).sum)).sum := by
  have h := list_sum3_young_ite xs ys zs p u w t ht ht1
  have hc := mul_le_mul_of_nonneg_left hε (young_coeff_nonneg ht ht1)
  linarith

/-- Vacuity witness: `t = 1/2` meets the hypotheses (`0 < t`, and `t ≤ 1` for the predicate
forms), and `normSq_young` then reads `½·‖u‖² − ‖v‖² ≤ ‖u + v‖²`. -/
theorem normSq_young_half (u v : State) :
    (1/2 : ℝ) * normSq u - normSq v ≤ normSq (u + v) := by
  have h := normSq_young u v (1/2) (by norm_num)
  norm_num at h ⊢
  linarith

end
end ShorECDLP.Paper2607_13816.ChallengeMigration
