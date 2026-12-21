import ShorECDLP.Submission.Entrant.CornerWire

set_option Elab.async false

section MergePart_YBlinding
namespace ShorECDLP.Entrant.YBlinding
open Quantum Challenge AndGadget ConditionalCatalyst ApproximatePhase34 LocalFour
open Paper2607_13816 Paper2607_13816.ChallengeMigration
open ECDSAAdd.Arithmetic
noncomputable section

set_option maxHeartbeats 800000
set_option maxRecDepth 20000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unusedVariables false

/-! ## Section 1. Secp256k1 `p = 2^256 - c` Uniformity & Windowed-Add Cardinality Bounds -/

/-- Secp256k1 Solinas complement `c = 2^32 + 977 = 2^256 - p`. -/
def cNat : Nat := 2 ^ 32 + 977

theorem p_add_cNat : ECDSAAdd.p + cNat = 2 ^ 256 := by
  unfold ECDSAAdd.p cNat
  decide

theorem cNat_lt_p : cNat < ECDSAAdd.p := by
  unfold ECDSAAdd.p cNat
  decide

theorem p_lt_two256 : ECDSAAdd.p < 2 ^ 256 := by
  have h := p_add_cNat
  unfold cNat at h
  omega

theorem p_pos : 0 < ECDSAAdd.p := by
  unfold ECDSAAdd.p
  decide

/-- Uniformity of `k ↦ Y + k * X` on `Fp` when `k` is drawn uniformly from `Fin (2^256)`.
    Events with `k ≥ p` contribute at most `cNat = 2^32 + 977` outcomes, and for `k < p`
    multiplication by `X ≠ 0` plus `Y` is a bijection on `Fp`. -/
theorem uniform_blind_bad_card (X Y : ECDSAAdd.Fp) (hX : X ≠ 0)
    (Bad : ECDSAAdd.Fp → Prop) [DecidablePred Bad] :
    (Finset.univ.filter (fun k : Fin (2 ^ 256) =>
      ECDSAAdd.p ≤ k.val ∨ Bad (Y + (k.val : ECDSAAdd.Fp) * X))).card ≤
    cNat + (Finset.univ.filter Bad).card := by
  classical
  have hsub : Finset.univ.filter (fun k : Fin (2 ^ 256) =>
        ECDSAAdd.p ≤ k.val ∨ Bad (Y + (k.val : ECDSAAdd.Fp) * X)) ⊆
      Finset.univ.filter (fun k : Fin (2 ^ 256) => ECDSAAdd.p ≤ k.val) ∪
      Finset.univ.filter (fun k : Fin (2 ^ 256) =>
        k.val < ECDSAAdd.p ∧ Bad (Y + (k.val : ECDSAAdd.Fp) * X)) := by
    intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hk ⊢
    by_cases hge : ECDSAAdd.p ≤ k.val
    · exact Or.inl hge
    · exact Or.inr ⟨Nat.lt_of_not_ge hge, hk.resolve_left hge⟩
  refine (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans ?_)
  apply Nat.add_le_add
  · -- Count `{k : Fin (2^256) | p ≤ k.val}` via injection into `Fin cNat`
    let f : Fin (2 ^ 256) → Fin cNat := fun k =>
      if h : ECDSAAdd.p ≤ k.val then ⟨k.val - ECDSAAdd.p, by have := k.isLt; have := p_add_cNat; omega⟩
      else ⟨0, by unfold cNat; decide⟩
    have hinj : Set.InjOn f (Finset.univ.filter (fun k : Fin (2 ^ 256) => ECDSAAdd.p ≤ k.val) : Set (Fin (2 ^ 256))) := by
      intro a ha b hb heq
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
      simp only [f, ha, hb, ↓reduceDIte, Fin.mk.injEq] at heq
      exact Fin.ext (by omega)
    have hcard := Finset.card_le_card_of_injOn f (fun _ _ => Finset.mem_univ _) hinj
    simpa only [Finset.card_univ, Fintype.card_fin] using hcard
  · -- Count `{k : Fin (2^256) | k.val < p ∧ Bad (Y + k * X)}` via injection `k ↦ Y + k * X` into `Bad`
    let g : Fin (2 ^ 256) → ECDSAAdd.Fp := fun k => Y + (k.val : ECDSAAdd.Fp) * X
    have hmaps : Set.MapsTo g
        (Finset.univ.filter (fun k : Fin (2 ^ 256) =>
          k.val < ECDSAAdd.p ∧ Bad (Y + (k.val : ECDSAAdd.Fp) * X)) : Set (Fin (2 ^ 256)))
        (Finset.univ.filter Bad : Set ECDSAAdd.Fp) := by
      intro k hk
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      exact hk.2
    have hinj : Set.InjOn g
        (Finset.univ.filter (fun k : Fin (2 ^ 256) =>
          k.val < ECDSAAdd.p ∧ Bad (Y + (k.val : ECDSAAdd.Fp) * X)) : Set (Fin (2 ^ 256))) := by
      intro a ha b hb heq
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
      have hmul : (a.val : ECDSAAdd.Fp) * X = (b.val : ECDSAAdd.Fp) * X := add_left_cancel heq
      have hcast : (a.val : ECDSAAdd.Fp) = (b.val : ECDSAAdd.Fp) := mul_right_cancel₀ hX hmul
      have hval := congrArg ZMod.val hcast
      haveI : NeZero ECDSAAdd.p := ⟨Nat.ne_of_gt p_pos⟩
      rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt ha.1, Nat.mod_eq_of_lt hb.1] at hval
      exact Fin.ext hval
    exact Finset.card_le_card_of_injOn g hmaps hinj

/-- Uniformity of `k ↦ Y + k + Δ` on `Fp` when `k` is drawn uniformly from `Fin (2^256)`. -/
theorem uniform_shift_bad_card (Y Δ : ECDSAAdd.Fp)
    (Bad : ECDSAAdd.Fp → Prop) [DecidablePred Bad] :
    (Finset.univ.filter (fun k : Fin (2 ^ 256) =>
      ECDSAAdd.p ≤ k.val ∨ Bad (Y + (k.val : ECDSAAdd.Fp) + Δ))).card ≤
    cNat + (Finset.univ.filter Bad).card := by
  have h := uniform_blind_bad_card (1 : ECDSAAdd.Fp) (Y + Δ) one_ne_zero Bad
  refine le_trans (le_of_eq ?_) h
  apply congrArg Finset.card; ext k
  simp [Finset.mem_filter, mul_one, add_assoc, add_comm, add_left_comm]

/-- Sufficient condition for `(fk, fw)` windowed modular addition `(Y + Tmp) mod p` to match
    exact modular addition and exact carry-out uncomputation via `fk`-bit top compare. -/
def GoodWindowedAdd (fk fw : Nat) (Tmp Y : Nat) : Prop :=
  (Y + Tmp < ECDSAAdd.p ∨ 2 ^ 256 ≤ Y + Tmp) ∧
  cNat ≤ ((Y + Tmp) % ECDSAAdd.p) % 2 ^ fw ∧
  Y + 2 ^ (256 - fk) ≤ ECDSAAdd.p

instance (fk fw Tmp Y : Nat) : Decidable (GoodWindowedAdd fk fw Tmp Y) := by
  unfold GoodWindowedAdd; infer_instance

/-- Pure arithmetic soundness of `windowedModAdd` under `GoodWindowedAdd`. -/
theorem windowedModAdd_arith_exact {fk fw Tmp Y : Nat}
    (hfk : fk ≤ 256) (hfw_lo : 34 ≤ fw) (hfw_hi : fw ≤ 256)
    (hTmp : Tmp < ECDSAAdd.p) (hY : Y < ECDSAAdd.p)
    (hgood : GoodWindowedAdd fk fw Tmp Y) :
    let sum257 := Y + Tmp
    let cout : Bool := decide (2 ^ 256 ≤ sum257)
    let r := sum257 % 2 ^ 256
    let lo_new := (r % 2 ^ fw + if cout then cNat else 0) % 2 ^ fw
    let y_out := (r / 2 ^ fw) * 2 ^ fw + lo_new
    y_out = (Y + Tmp) % ECDSAAdd.p ∧
    decide (y_out / 2 ^ (256 - fk) < Tmp / 2 ^ (256 - fk)) = cout := by
  have hp256 := p_add_cNat
  have hplt := p_lt_two256
  obtain ⟨hgap, hlo, htop⟩ := hgood
  have hcfw : cNat < 2 ^ fw := by
    have h1 : cNat < 2 ^ 34 := by unfold cNat; decide
    have h2 : 2 ^ 34 ≤ 2 ^ fw := Nat.pow_le_pow_right (by decide) hfw_lo
    omega
  have hpow_pos : 0 < 2 ^ fw := Nat.two_pow_pos fw
  have hshift_pos : 0 < 2 ^ (256 - fk) := Nat.two_pow_pos (256 - fk)
  dsimp only
  by_cases hc : 2 ^ 256 ≤ Y + Tmp
  · -- Carry-out = true: `Y + Tmp = 2^256 + r` with `r = (Y + Tmp) - 2^256 < p - cNat`
    have hcout : decide (2 ^ 256 ≤ Y + Tmp) = true := decide_eq_true hc
    simp only [hcout, ↓reduceIte]
    have hr_eq : (Y + Tmp) % 2 ^ 256 = Y + Tmp - 2 ^ 256 := by
      have hlt2 : Y + Tmp < 2 * 2 ^ 256 := by omega
      have hsub : Y + Tmp = (Y + Tmp - 2 ^ 256) + 2 ^ 256 := by omega
      conv_lhs => rw [hsub]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have hmodp : (Y + Tmp) % ECDSAAdd.p = (Y + Tmp - 2 ^ 256) + cNat := by
      have hsub : Y + Tmp = ((Y + Tmp - 2 ^ 256) + cNat) + ECDSAAdd.p := by omega
      conv_lhs => rw [hsub]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    -- Prove `r % 2^fw + cNat < 2^fw` from `cNat ≤ (r + cNat) % 2^fw`
    have hr_lo_lt : ((Y + Tmp) % 2 ^ 256) % 2 ^ fw + cNat < 2 ^ fw := by
      rw [hr_eq]
      rw [hmodp] at hlo
      by_contra hge
      push_neg at hge
      have hlt2 : (Y + Tmp - 2 ^ 256) % 2 ^ fw + cNat < 2 ^ fw + cNat :=
        Nat.add_lt_add_right (Nat.mod_lt _ hpow_pos) cNat
      have hmod_step : ((Y + Tmp - 2 ^ 256) + cNat) % 2 ^ fw =
          (Y + Tmp - 2 ^ 256) % 2 ^ fw + cNat - 2 ^ fw := by
        rw [Nat.add_mod, Nat.mod_eq_of_lt hcfw]
        have heq : (Y + Tmp - 2 ^ 256) % 2 ^ fw + cNat =
            ((Y + Tmp - 2 ^ 256) % 2 ^ fw + cNat - 2 ^ fw) + 2 ^ fw := by omega
        conv_lhs => rw [heq]
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      omega
    have hy_out : ((Y + Tmp) % 2 ^ 256) / 2 ^ fw * 2 ^ fw +
        (((Y + Tmp) % 2 ^ 256) % 2 ^ fw + cNat) % 2 ^ fw = (Y + Tmp) % ECDSAAdd.p := by
      rw [Nat.mod_eq_of_lt hr_lo_lt, hmodp, ← hr_eq, Nat.mul_comm _ (2 ^ fw)]
      have hdiv := Nat.div_add_mod ((Y + Tmp) % 2 ^ 256) (2 ^ fw)
      omega
    refine ⟨hy_out, ?_⟩
    rw [hy_out, decide_eq_true_iff]
    -- Show `y_out / 2^(256-fk) < Tmp / 2^(256-fk)` since `y_out + 2^(256-fk) ≤ Tmp`
    have hdiff : (Y + Tmp) % ECDSAAdd.p + 2 ^ (256 - fk) ≤ Tmp := by
      rw [hmodp]; omega
    have hdiv_le : ((Y + Tmp) % ECDSAAdd.p + 2 ^ (256 - fk)) / 2 ^ (256 - fk) ≤ Tmp / 2 ^ (256 - fk) :=
      Nat.div_le_div_right hdiff
    rw [Nat.add_div_right _ hshift_pos] at hdiv_le
    omega
  · -- Carry-out = false: `Y + Tmp < p`
    have hcout : decide (2 ^ 256 ≤ Y + Tmp) = false := decide_eq_false hc
    simp only [hcout, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    have hltp : Y + Tmp < ECDSAAdd.p := hgap.resolve_right hc
    have hr_eq : (Y + Tmp) % 2 ^ 256 = Y + Tmp := Nat.mod_eq_of_lt (by omega)
    have hmodp : (Y + Tmp) % ECDSAAdd.p = Y + Tmp := Nat.mod_eq_of_lt hltp
    have hy_out : ((Y + Tmp) % 2 ^ 256) / 2 ^ fw * 2 ^ fw +
        ((Y + Tmp) % 2 ^ 256) % 2 ^ fw % 2 ^ fw = (Y + Tmp) % ECDSAAdd.p := by
      rw [hr_eq, hmodp, Nat.mod_mod, Nat.mul_comm _ (2 ^ fw)]
      have hdiv := Nat.div_add_mod (Y + Tmp) (2 ^ fw)
      omega
    refine ⟨hy_out, ?_⟩
    rw [hy_out, hmodp, decide_eq_false_iff_not, Nat.not_lt]
    exact Nat.div_le_div_right (Nat.le_add_left Tmp Y)

/-- Cardinality of bad `Y : Fp` violating `GoodWindowedAdd fk fw Tmp Y.val`. -/
theorem windowedModAdd_bad_card {fk fw Tmp : Nat}
    (hfk : fk ≤ 256) (hfw_hi : fw ≤ 256) (hTmp : Tmp < ECDSAAdd.p) :
    (Finset.univ.filter (fun z : ECDSAAdd.Fp => ¬ GoodWindowedAdd fk fw Tmp z.val)).card ≤
    cNat + cNat * 2 ^ (256 - fw) + 2 ^ (256 - fk) := by
  classical
  have hp256 := p_add_cNat
  have hplt := p_lt_two256
  haveI : NeZero ECDSAAdd.p := ⟨Nat.ne_of_gt p_pos⟩
  let S1 := Finset.univ.filter (fun z : ECDSAAdd.Fp => ECDSAAdd.p ≤ z.val + Tmp ∧ z.val + Tmp < 2 ^ 256)
  let S2 := Finset.univ.filter (fun z : ECDSAAdd.Fp => ((z.val + Tmp) % ECDSAAdd.p) % 2 ^ fw < cNat)
  let S3 := Finset.univ.filter (fun z : ECDSAAdd.Fp => ECDSAAdd.p < z.val + 2 ^ (256 - fk))
  have hsub : Finset.univ.filter (fun z : ECDSAAdd.Fp => ¬ GoodWindowedAdd fk fw Tmp z.val) ⊆
      (S1 ∪ S2) ∪ S3 := by
    intro z hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, GoodWindowedAdd, not_and_or,
      not_or, not_le, not_lt, Finset.mem_union, S1, S2, S3] at hz ⊢
    rcases hz with ⟨h1, h2⟩ | h2 | h3
    · exact Or.inl (Or.inl ⟨h1, h2⟩)
    · exact Or.inl (Or.inr h2)
    · exact Or.inr h3
  refine (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans ?_)
  refine Nat.add_le_add ((Finset.card_union_le _ _).trans (Nat.add_le_add ?_ ?_)) ?_
  · -- `|S1| ≤ cNat`: map `z ↦ z.val + Tmp - p ∈ Fin cNat`
    let f1 : ECDSAAdd.Fp → Fin cNat := fun z =>
      if h : ECDSAAdd.p ≤ z.val + Tmp ∧ z.val + Tmp < 2 ^ 256 then
        ⟨z.val + Tmp - ECDSAAdd.p, by omega⟩
      else ⟨0, by unfold cNat; decide⟩
    have hinj1 : Set.InjOn f1 (S1 : Set ECDSAAdd.Fp) := by
      intro a ha b hb heq
      simp only [Finset.mem_coe, S1, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
      simp only [f1, ha, hb, and_self, ↓reduceDIte, Fin.mk.injEq] at heq
      exact (ZMod.val_injective ECDSAAdd.p) (by omega)
    simpa only [Finset.card_univ, Fintype.card_fin] using
      Finset.card_le_card_of_injOn f1 (fun _ _ => Finset.mem_univ _) hinj1
  · -- `|S2| ≤ cNat * 2^(256 - fw)`: inject `z ↦ (y / 2^fw) * cNat + (y % 2^fw) ∈ Fin (cNat * 2^(256 - fw))`
    let f2 : ECDSAAdd.Fp → Fin (cNat * 2 ^ (256 - fw)) := fun z =>
      let y := (z.val + Tmp) % ECDSAAdd.p
      if h : y % 2 ^ fw < cNat then
        ⟨(y / 2 ^ fw) * cNat + y % 2 ^ fw, by
          have hy_lt : y < 2 ^ 256 := (Nat.mod_lt _ p_pos).trans hplt
          have hpow : 2 ^ fw * 2 ^ (256 - fw) = 2 ^ 256 := by
            rw [← pow_add, Nat.add_sub_of_le hfw_hi]
          have hq : y / 2 ^ fw < 2 ^ (256 - fw) := Nat.div_lt_of_lt_mul (by linarith)
          have hmul : (y / 2 ^ fw + 1) * cNat ≤ 2 ^ (256 - fw) * cNat := Nat.mul_le_mul_right cNat hq
          have hcomm : 2 ^ (256 - fw) * cNat = cNat * 2 ^ (256 - fw) := Nat.mul_comm _ _
          have hadd : (y / 2 ^ fw) * cNat + cNat = (y / 2 ^ fw + 1) * cNat := by ring
          omega⟩
      else ⟨0, Nat.mul_pos (by unfold cNat; decide) (Nat.two_pow_pos _)⟩
    have hinj2 : Set.InjOn f2 (S2 : Set ECDSAAdd.Fp) := by
      intro a ha b hb heq
      simp only [Finset.mem_coe, S2, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
      simp only [f2, ha, hb, ↓reduceDIte, Fin.mk.injEq] at heq
      have hcpos : 0 < cNat := by unfold cNat; decide
      have hdiv_eq : ((a.val + Tmp) % ECDSAAdd.p) / 2 ^ fw = ((b.val + Tmp) % ECDSAAdd.p) / 2 ^ fw := by
        have h1 := congrArg (· / cNat) heq
        dsimp only at h1
        rw [Nat.mul_comm _ cNat, Nat.mul_comm _ cNat, Nat.mul_add_div hcpos, Nat.mul_add_div hcpos,
          Nat.div_eq_of_lt ha, Nat.div_eq_of_lt hb, Nat.add_zero, Nat.add_zero] at h1
        exact h1
      have hmod_eq : ((a.val + Tmp) % ECDSAAdd.p) % 2 ^ fw = ((b.val + Tmp) % ECDSAAdd.p) % 2 ^ fw := by
        rw [hdiv_eq] at heq; omega
      have hy_eq : (a.val + Tmp) % ECDSAAdd.p = (b.val + Tmp) % ECDSAAdd.p := by
        have hda := Nat.div_add_mod ((a.val + Tmp) % ECDSAAdd.p) (2 ^ fw)
        have hdb := Nat.div_add_mod ((b.val + Tmp) % ECDSAAdd.p) (2 ^ fw)
        rw [hdiv_eq, hmod_eq] at hda
        omega
      have hfp : a + (Tmp : ECDSAAdd.Fp) = b + (Tmp : ECDSAAdd.Fp) := by
        apply ZMod.val_injective ECDSAAdd.p
        rw [ZMod.val_add, ZMod.val_add, ZMod.val_natCast, Nat.mod_eq_of_lt hTmp]
        exact hy_eq
      exact add_right_cancel hfp
    have hcard := Finset.card_le_card_of_injOn f2 (fun _ _ => Finset.mem_univ _) hinj2
    simpa only [Finset.card_univ, Fintype.card_fin] using hcard
  · -- `|S3| ≤ 2^(256 - fk)`: map `z ↦ p - 1 - z.val ∈ Fin (2^(256 - fk))`
    let f3 : ECDSAAdd.Fp → Fin (2 ^ (256 - fk)) := fun z =>
      if h : ECDSAAdd.p < z.val + 2 ^ (256 - fk) then
        ⟨ECDSAAdd.p - 1 - z.val, by have := z.val_lt; omega⟩
      else ⟨0, Nat.two_pow_pos _⟩
    have hinj3 : Set.InjOn f3 (S3 : Set ECDSAAdd.Fp) := by
      intro a ha b hb heq
      simp only [Finset.mem_coe, S3, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
      simp only [f3, ha, hb, ↓reduceDIte, Fin.mk.injEq] at heq
      have ha' := a.val_lt; have hb' := b.val_lt
      exact (ZMod.val_injective ECDSAAdd.p) (by omega)
    simpa only [Finset.card_univ, Fintype.card_fin] using
      Finset.card_le_card_of_injOn f3 (fun _ _ => Finset.mem_univ _) hinj3

/-! ## Section 2. Free Coin Sampling & Zero-T Classical Computation in `Straight` -/

/-- Sample `m` independent uniform classical bits into `history` by calling `Straight.measure w`
    `m` times on a clean `|0⟩` wire `w`. Uses `0` T-model gates, `0` gateSlots, and leaves `w = false`. -/
def sampleUniformBits {n : Nat} (w : Wire) : (m : Nat) → (start : Nat) → Straight n start (start + m)
  | 0, _ => .done
  | m + 1, start =>
      .measure w (castFinish (by omega) (sampleUniformBits w m (start + 1)))

theorem sampleUniformBits_wellFormed {n : Nat} (w : Wire) (m start : Nat) :
    (sampleUniformBits (n := n) w m start).WellFormed := by
  induction m generalizing start with
  | zero => trivial
  | succ m ih =>
    simpa only [sampleUniformBits, Straight.WellFormed, castFinish_wellFormed] using ih (start + 1)

theorem sampleUniformBits_tCount {n : Nat} (w : Wire) (m start : Nat)
    (read : ConstantBit n → Bool) (h : Fin start → Bool) :
    ((sampleUniformBits (n := n) w m start).instantiate read h).tCount = 0 := by
  induction m generalizing start with
  | zero => rfl
  | succ m ih =>
    simp only [sampleUniformBits, Straight.instantiate, AdaptiveCircuit.tCount,
      castFinish_instantiate, ih, max_self]

theorem sampleUniformBits_slots {n : Nat} (w : Wire) (m start : Nat) :
    (sampleUniformBits (n := n) w m start).gateSlots = 0 := by
  induction m generalizing start with
  | zero => rfl
  | succ m ih =>
    simpa only [sampleUniformBits, Straight.gateSlots, castFinish_gateSlots] using ih (start + 1)

private def preBranch (outcome : Option Bool) (before : State →ₗ[ℂ] State) (b : InstrumentBranch) :
    InstrumentBranch :=
  ⟨outcome.toList ++ b.history, b.kraus.comp before⟩

theorem castFinish_removed_eq {n s e f : Nat} (cutoff : Nat) (h : e = f) (p : Straight n s e) :
    removed cutoff (castFinish h p) = removed cutoff p := by
  subst h; rfl

theorem castFinish_wires_eq {n s e f : Nat} (h : e = f) (p : Straight n s e) :
    ChallengeMigration.straightWires (castFinish h p) = ChallengeMigration.straightWires p := by
  subst h; rfl

private theorem forall₂_append_mk {α β : Type} {R : α → β → Prop} {l₁ l₂ : List α} {r₁ r₂ : List β}
    (h1 : List.Forall₂ R l₁ r₁) (h2 : List.Forall₂ R l₂ r₂) :
    List.Forall₂ R (l₁ ++ l₂) (r₁ ++ r₂) := by
  induction h1 with
  | nil => exact h2
  | cons ha _ ih => exact List.Forall₂.cons ha ih

theorem applyGate_H_sq (w : Wire) (ψ : State) :
    applyGate (.H w) (applyGate (.H w) ψ) = ψ := by
  classical
  induction ψ using Finsupp.induction_linear with
  | zero => simp
  | add a b iha ihb => simp [iha, ihb]
  | single s c =>
    have hsingle : Finsupp.single s c = c • ket s := by ext u; simp [ket]
    rw [hsingle, map_smul, map_smul]
    congr 1
    rw [applyGate_H_ket, map_add, map_smul, map_smul, applyGate_H_ket, applyGate_H_ket]
    have hupd_ov (a b : Bool) : s[w ↦ a][w ↦ b] = s[w ↦ b] := by
      funext u; by_cases h : u = w
      · subst h; simp
      · simp [upd, h]
    have hinv : ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) = (2 : ℂ)⁻¹ := by
      rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
      push_cast; rfl
    rw [hupd_ov, hupd_ov, hupd_ov, hupd_ov, upd_same, upd_same]
    have hs_eq (b : Bool) (hb : s w = b) : s[w ↦ b] = s := by
      funext u; by_cases h : u = w
      · subst h; simp [hb]
      · simp [upd, h]
    cases hsw : s w with
    | false =>
      rw [hs_eq false hsw]
      ext u
      simp only [Bool.false_eq_true, ↓reduceIte, mul_one, mul_neg, one_mul,
        Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
      linear_combination (ket s u) * hinv + (ket s u) * hinv
    | true =>
      rw [hs_eq true hsw]
      ext u
      simp only [↓reduceIte, Bool.false_eq_true, mul_one, mul_neg, one_mul,
        Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
      linear_combination (ket s u) * hinv + (ket s u) * hinv

theorem applyGate_X_sq (w : Wire) (ψ : State) :
    applyGate (.X w) (applyGate (.X w) ψ) = ψ := by
  classical
  induction ψ using Finsupp.induction_linear with
  | zero => simp
  | add a b iha ihb => simp [iha, ihb]
  | single s c =>
    have hsingle : Finsupp.single s c = c • ket s := by ext u; simp [ket]
    rw [hsingle, map_smul, map_smul, applyGate_X_ket, applyGate_X_ket]
    have hu : (s[w ↦ !s w])[w ↦ !s[w ↦ !s w] w] = s := by
      funext u; by_cases h : u = w
      · subst h; simp
      · simp [upd, h]
    rw [hu]

theorem sampleUniformBits_removed {n : Nat} (cutoff : Nat) (w : Wire) (m start : Nat) :
    removed cutoff (sampleUniformBits (n := n) w m start) = 0 := by
  induction m generalizing start with
  | zero => rfl
  | succ m ih =>
    simpa only [sampleUniformBits, removed, castFinish_removed_eq] using ih (start + 1)

theorem sampleUniformBits_wires {n : Nat} (w : Wire) (m start : Nat) :
    ChallengeMigration.straightWires (sampleUniformBits (n := n) w m start) ⊆ [w] := by
  induction m generalizing start with
  | zero => intro u hu; cases hu
  | succ m ih =>
    intro u hu
    simp only [sampleUniformBits, ChallengeMigration.straightWires, List.mem_cons] at hu
    rcases hu with rfl | hu
    · exact List.mem_singleton_self u
    · rw [castFinish_wires_eq] at hu
      exact ih (start + 1) hu

/-- Exact `xResetKraus` on any state supported on `s w = false`. -/
theorem xResetKraus_on_clean (w : Wire) (out : Bool) (ψ : State)
    (hψ : SupportedOn (fun s => s w = false) ψ) :
    xResetKraus w out ψ = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • ψ := by
  classical
  induction ψ using Finsupp.induction with
  | zero => simp
  | single_add t c g htg hc ih =>
    have ht_supp : (Finsupp.single t c + g) t ≠ 0 := by
      rw [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.notMem_support_iff.mp htg, add_zero]
      exact hc
    have htw : t w = false := hψ t ht_supp
    have hg_supp : SupportedOn (fun s => s w = false) g := by
      intro u hu
      have hut : u ≠ t := fun e => htg (e ▸ Finsupp.mem_support_iff.mpr hu)
      apply hψ u
      rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hut, zero_add]
      exact hu
    have hsingle : Finsupp.single t c = c • ket t := by ext u; simp [ket]
    have hupd : t[w ↦ false] = t := by
      funext u; by_cases hu : u = w
      · subst hu; simp [htw]
      · simp [upd, hu]
    rw [map_add, smul_add, ih hg_supp, hsingle, map_smul, xResetKraus_ket, htw, hupd]
    simp [xResetCoeff, smul_smul, mul_comm]

/-- Exact branch list of `sampleUniformBits w m`: `2^m` branches corresponding to `fourierOutcomes m`,
    each acting as `(1 / √2)^m • Id` on every state supported on `s w = false`. -/
theorem sampleUniformBits_run {n : Nat} (w : Wire) (m start : Nat)
    (read : ConstantBit n → Bool) (h : Fin start → Bool) :
    List.Forall₂
      (fun b bits =>
        b.history = bits ∧
        ∀ ψ : State, SupportedOn (fun s => s w = false) ψ →
          b.kraus ψ = ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ m) • ψ)
      ((sampleUniformBits (n := n) w m start).instantiate read h).run
      (fourierOutcomes m) := by
  induction m generalizing start with
  | zero =>
    simp only [sampleUniformBits, Straight.instantiate, AdaptiveCircuit.run, fourierOutcomes,
      List.forall₂_cons, List.forall₂_nil_left_iff, pow_zero, one_smul, and_true, true_and]
    exact fun _ _ => rfl
  | succ m ih =>
    have h0 := ih (start + 1) (Fin.lastCases false h)
    have h1 := ih (start + 1) (Fin.lastCases true h)
    have hstep (out : Bool) {l : List InstrumentBranch} {os : List (List Bool)}
        (hl : List.Forall₂
          (fun b bits =>
            b.history = bits ∧
            ∀ ψ : State, SupportedOn (fun s => s w = false) ψ →
              b.kraus ψ = ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ m) • ψ) l os) :
        List.Forall₂
          (fun b bits =>
            b.history = bits ∧
            ∀ ψ : State, SupportedOn (fun s => s w = false) ψ →
              b.kraus ψ = ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ (m + 1)) • ψ)
          (l.map (preBranch (some out) (xResetKraus w out)))
          (os.map (out :: ·)) := by
      rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
      refine hl.imp (fun b bits ⟨hhist, hkr⟩ => ⟨?_, ?_⟩)
      · simp [preBranch, hhist]
      · intro ψ hψ
        simp only [preBranch, LinearMap.comp_apply]
        rw [xResetKraus_on_clean w out ψ hψ, map_smul, hkr ψ hψ, smul_smul, pow_succ']
    change List.Forall₂ _
      (((castFinish _ (sampleUniformBits w m (start + 1))).instantiate read (Fin.lastCases false h)).run.map
          (preBranch (some false) (xResetKraus w false)) ++
       ((castFinish _ (sampleUniformBits w m (start + 1))).instantiate read (Fin.lastCases true h)).run.map
          (preBranch (some true) (xResetKraus w true)))
      ((fourierOutcomes m).map (false :: ·) ++ (fourierOutcomes m).map (true :: ·))
    simp only [castFinish_instantiate]
    exact forall₂_append_mk (hstep false h0) (hstep true h1)

/-- Z-basis computational measurement & reset to `|0⟩` via `H w; Straight.measure w`.
    Costs `0` T-model gates, `1` gateSlot, `1` measurement. -/
def zMeasureBit {n : Nat} (w : Wire) (start : Nat) : Straight n start (start + 1) :=
  .gate (.literal (.H w)) (.measure w .done)

theorem zMeasureBit_wellFormed {n : Nat} (w : Wire) (start : Nat) :
    (zMeasureBit (n := n) w start).WellFormed := ⟨trivial, trivial⟩

theorem zMeasureBit_tCount {n : Nat} (w : Wire) (start : Nat)
    (read : ConstantBit n → Bool) (h : Fin start → Bool) :
    ((zMeasureBit (n := n) w start).instantiate read h).tCount = 0 := rfl

theorem zMeasureBit_slots {n : Nat} (w : Wire) (start : Nat) :
    (zMeasureBit (n := n) w start).gateSlots = 1 := rfl

theorem zMeasureBit_removed {n : Nat} (cutoff : Nat) (w : Wire) (start : Nat) :
    removed cutoff (zMeasureBit (n := n) w start) = 0 := rfl

theorem zMeasureBit_wires {n : Nat} (w : Wire) (start : Nat) :
    ChallengeMigration.straightWires (zMeasureBit (n := n) w start) ⊆ [w] := by
  intro u hu
  simp only [zMeasureBit, ChallengeMigration.straightWires, templateGateWires, gateWires,
    List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hu
  rcases hu with rfl | rfl <;> exact List.mem_singleton_self u

/-- Exact action of `H w` followed by `xResetKraus w out` on a ket:
    amplitude `1` when `s w = out`, amplitude `0` otherwise, resetting `w` to `false`. -/
theorem xResetKraus_H_ket (w : Wire) (out : Bool) (s : BasisState) :
    xResetKraus w out (applyGate (.H w) (ket s)) =
      if s w = out then ket (s[w ↦ false]) else 0 := by
  unfold xResetKraus
  simp only [LinearMap.comp_apply]
  rw [applyGate_H_sq w (ket s), projectZ_ket]
  split_ifs with heq
  · cases out with
    | false =>
      have hsf : s w = false := heq
      have hupd : s[w ↦ false] = s := by
        funext u; by_cases hu : u = w
        · subst hu; simp [hsf]
        · simp [upd, hu]
      simp [resetCircuit, hupd]
    | true =>
      have hst : s w = true := heq
      have hupd : s[w ↦ !s w] = s[w ↦ false] := by
        funext u; by_cases hu : u = w
        · subst hu; simp [hst]
        · simp [upd, hu]
      simp [resetCircuit, onKet, hupd]
  · simp

theorem xResetKraus_H_on_supported (w : Wire) (v out : Bool) (ψ : State)
    (hψ : SupportedOn (fun s => s w = v) ψ) :
    xResetKraus w out (applyGate (.H w) ψ) =
      (if v = out then (1 : ℂ) else 0) • Finsupp.lmapDomain ℂ ℂ (fun s => s[w ↦ false]) ψ := by
  classical
  induction ψ using Finsupp.induction with
  | zero => simp
  | single_add t c g htg hc ih =>
    have ht_supp : (Finsupp.single t c + g) t ≠ 0 := by
      rw [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.notMem_support_iff.mp htg, add_zero]
      exact hc
    have htw : t w = v := hψ t ht_supp
    have hg_supp : SupportedOn (fun s => s w = v) g := by
      intro u hu
      have hut : u ≠ t := fun e => htg (e ▸ Finsupp.mem_support_iff.mpr hu)
      apply hψ u
      rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hut, zero_add]
      exact hu
    have hsingle : Finsupp.single t c = c • ket t := by ext u; simp [ket]
    rw [map_add, map_add, map_add, smul_add, ih hg_supp, hsingle, map_smul, map_smul,
      xResetKraus_H_ket, htw, map_smul]
    have hlket : Finsupp.lmapDomain ℂ ℂ (fun s => s[w ↦ false]) (ket t) = ket (t[w ↦ false]) := by
      simp [ket, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
    rw [hlket]
    split_ifs <;> simp

/-- Soundness predicate for a zero-T classical history-extension program `p : Straight n s e`
    using scratch wires `(cl0, cl1)` and extending history deterministically via `eval`. -/
structure ClSound {n s e : Nat} (cl0 cl1 : Wire) (p : Straight n s e)
    (eval : (Fin s → Bool) → (Fin e → Bool)) : Prop where
  wf : p.WellFormed
  t0 : ∀ read h, (p.instantiate read h).tCount = 0
  rem0 : removed 21 p = 0
  wires : ChallengeMigration.straightWires p ⊆ [cl0, cl1]
  run_ok : ∀ read (h : Fin s → Bool),
    ∃ cs : List ℂ,
      List.Forall₂
        (fun b c =>
          (c ≠ 0 → ChallengeMigration.historyAfter e h b.history = eval h) ∧
          ∀ ψ : State, SupportedOn (fun st => st cl0 = false ∧ st cl1 = false) ψ →
            b.kraus ψ = c • ψ)
        (p.instantiate read h).run cs ∧
      (cs.map Complex.normSq).sum = 1

/-- Bundle a zero-T classical history-extension program from cursor `s` to `e` (`s ≤ e`)
    with its deterministic evaluator, prefix preservation, and soundness proof. -/
structure ClOp (n : Nat) (cl0 cl1 : Wire) (s e : Nat) where
  hle : s ≤ e
  prog : Straight n s e
  eval : (Fin s → Bool) → (Fin e → Bool)
  pres : ∀ (h : Fin s → Bool) (i : Fin s), eval h (Fin.castLE hle i) = h i
  sound : ClSound cl0 cl1 prog eval

/-- Cast the endpoint of a `ClOp` along an arithmetic equality `e₁ = e₂`. -/
def ClOp.castEnd {n s e₁ e₂ : Nat} {cl0 cl1 : Wire} (heq : e₁ = e₂)
    (a : ClOp n cl0 cl1 s e₁) : ClOp n cl0 cl1 s e₂ := by
  subst heq; exact a

@[simp] theorem ClOp.castEnd_eval {n s e₁ e₂ : Nat} {cl0 cl1 : Wire} (heq : e₁ = e₂)
    (a : ClOp n cl0 cl1 s e₁) (h : Fin s → Bool) (i : Fin e₂) :
    (a.castEnd heq).eval h i = a.eval h (Fin.cast heq.symm i) := by
  subst heq; rfl

@[simp] theorem lastCases_castLE_succ {k : Nat} (b : Bool) (g : Fin k → Bool) (i : Fin k) :
    Fin.lastCases b g (Fin.castLE (Nat.le_succ k) i) = g i := by
  change Fin.lastCases b g (Fin.castSucc i) = g i
  exact Fin.lastCases_castSucc i

@[simp] theorem lastCases_mk_lt {k : Nat} (b : Bool) (g : Fin k → Bool) (j : Nat) (hj : j < k) :
    Fin.lastCases b g ⟨j, Nat.lt_succ_of_lt hj⟩ = g ⟨j, hj⟩ := by
  change Fin.lastCases b g (Fin.castSucc ⟨j, hj⟩) = g ⟨j, hj⟩
  exact Fin.lastCases_castSucc ⟨j, hj⟩

@[simp] theorem lastCases_mk_eq {k : Nat} (b : Bool) (g : Fin k → Bool) :
    Fin.lastCases b g ⟨k, Nat.lt_succ_self k⟩ = b := by
  change Fin.lastCases b g (Fin.last k) = b
  exact Fin.lastCases_last

theorem lastCases_mk {k : Nat} (b : Bool) (g : Fin k → Bool) (j : Nat) (hjk : j < k + 1) :
    Fin.lastCases b g ⟨j, hjk⟩ = if hj : j < k then g ⟨j, hj⟩ else b := by
  by_cases hj : j < k
  · simp only [hj, ↓reduceDIte]
    exact lastCases_mk_lt b g j hj
  · have heq : j = k := by omega
    subst heq
    simp only [lt_irrefl, ↓reduceDIte]
    exact lastCases_mk_eq b g

theorem historyAfter_append_eq {s m e : Nat} (h : Fin s → Bool) (b1 b2 : List Bool)
    (hb1 : s + b1.length = m) :
    ChallengeMigration.historyAfter e (ChallengeMigration.historyAfter m h b1) b2 =
      ChallengeMigration.historyAfter e h (b1 ++ b2) := by
  funext i
  simp only [ChallengeMigration.historyAfter]
  have hof : List.ofFn (ChallengeMigration.historyAfter m h b1) = List.ofFn h ++ b1 := by
    apply List.ext_getElem
    · simp [hb1]
    · intro k hk1 hk2
      simp only [List.getElem_ofFn, ChallengeMigration.historyAfter, List.getD_eq_getElem?_getD]
      have hlt : k < (List.ofFn h ++ b1).length := by
        simp only [List.length_ofFn] at hk1
        simp [hb1]; exact hk1
      simp [List.getElem?_eq_getElem hlt]
  rw [hof, List.append_assoc]

theorem straight_append_tCount_le {n s m e : Nat} (p : Straight n s m) (q : Straight n m e)
    (read : ConstantBit n → Bool) (h : Fin s → Bool) (B : Nat)
    (hq : ∀ h', (q.instantiate read h').tCount ≤ B) :
    ((p.append q).instantiate read h).tCount ≤ (p.instantiate read h).tCount + B := by
  induction p with
  | done => simpa [Straight.append, Straight.instantiate, AdaptiveCircuit.tCount] using hq h
  | gate g p ih =>
    simp only [Straight.append, Straight.instantiate, AdaptiveCircuit.tCount]
    have := ih q h hq; omega
  | recordGate i v g p ih =>
    simp only [Straight.append, Straight.instantiate, AdaptiveCircuit.tCount]
    have := ih q h hq; omega
  | measure w p ih =>
    simp only [Straight.append, Straight.instantiate, AdaptiveCircuit.tCount]
    exact max_le
      ((ih q (Fin.lastCases false h) hq).trans (Nat.add_le_add_right (le_max_left _ _) B))
      ((ih q (Fin.lastCases true h) hq).trans (Nat.add_le_add_right (le_max_right _ _) B))

theorem straight_append_wf {n s m e : Nat} (p : Straight n s m) (q : Straight n m e)
    (hp : p.WellFormed) (hq : q.WellFormed) : (p.append q).WellFormed := by
  induction p with
  | done => exact hq
  | gate g p ih => exact ⟨hp.1, ih q hp.2 hq⟩
  | recordGate i v g p ih => exact ⟨hp.1, ih q hp.2 hq⟩
  | measure w p ih => exact ih q hp hq

theorem straight_append_removed {n s m e : Nat} (cutoff : Nat) (p : Straight n s m) (q : Straight n m e) :
    removed cutoff (p.append q) = removed cutoff p + removed cutoff q := by
  induction p with
  | done => simp [Straight.append, removed]
  | gate g p ih => cases g <;> simp [Straight.append, removed, ih q, Nat.add_assoc]
  | recordGate i v g p ih => simp [Straight.append, removed, ih q, Nat.add_assoc]
  | measure w p ih => exact ih q

theorem straight_append_wires {n s m e : Nat} (p : Straight n s m) (q : Straight n m e) :
    ChallengeMigration.straightWires (p.append q) =
      ChallengeMigration.straightWires p ++ ChallengeMigration.straightWires q := by
  induction p with
  | done => rfl
  | gate g p ih => simp [Straight.append, ChallengeMigration.straightWires, ih q, List.append_assoc]
  | recordGate i v g p ih => simp [Straight.append, ChallengeMigration.straightWires, ih q, List.append_assoc]
  | measure w p ih => simp [Straight.append, ChallengeMigration.straightWires, ih q]

theorem straight_run_hist_len {n s e : Nat} (p : Straight n s e) (read : ConstantBit n → Bool)
    (h : Fin s → Bool) (b : InstrumentBranch) (hb : b ∈ (p.instantiate read h).run) :
    s + b.history.length = e := by
  induction p generalizing b with
  | done =>
    simp only [Straight.instantiate, AdaptiveCircuit.run, List.mem_singleton] at hb
    subst hb; simp
  | gate g p ih =>
    change b ∈ (p.instantiate read h).run.map (preBranch none (Quantum.run (g.instantiate read))) at hb
    obtain ⟨b', hb', rfl⟩ := List.mem_map.mp hb
    simpa [preBranch] using ih h b' hb'
  | recordGate i v g p ih =>
    change b ∈ (p.instantiate read h).run.map (preBranch none (Quantum.run (if h i = v then [g] else []))) at hb
    obtain ⟨b', hb', rfl⟩ := List.mem_map.mp hb
    simpa [preBranch] using ih h b' hb'
  | measure w p ih =>
    change b ∈ (p.instantiate read (Fin.lastCases false h)).run.map (preBranch (some false) (xResetKraus w false)) ++
               (p.instantiate read (Fin.lastCases true h)).run.map (preBranch (some true) (xResetKraus w true)) at hb
    rw [List.mem_append, List.mem_map, List.mem_map] at hb
    rcases hb with ⟨b', hb', rfl⟩ | ⟨b', hb', rfl⟩
    · have := ih (Fin.lastCases false h) b' hb'
      simp [preBranch] at this ⊢; omega
    · have := ih (Fin.lastCases true h) b' hb'
      simp [preBranch] at this ⊢; omega

/-- Composing two `List.Forall₂` branch-amplitude witnesses via `flatMap`/`map` with membership. -/
theorem forall2_flatMap_seq {α β : Type} {P : α → ℂ → Prop} {Q : α → β → ℂ → Prop}
    {R : α → β → ℂ → Prop}
    (xs : List α) (cs1 : List ℂ) (f : α → List β) (g : α → β → β)
    (h1 : List.Forall₂ P xs cs1)
    (h2 : ∀ x ∈ xs, ∀ c1, P x c1 → ∃ cs2 : List ℂ, List.Forall₂ (Q x) (f x) cs2 ∧
      (cs2.map Complex.normSq).sum = 1 ∧ ∀ y c2, Q x y c2 → R x y (c1 * c2)) :
    ∃ cs : List ℂ,
      List.Forall₂ (fun z c => ∃ x y, z = g x y ∧ R x y c)
        (xs.flatMap (fun x => (f x).map (g x))) cs ∧
      (cs.map Complex.normSq).sum = (cs1.map Complex.normSq).sum := by
  induction h1 with
  | nil => exact ⟨[], List.Forall₂.nil, rfl⟩
  | @cons x c1 xs' cs1' hx _ ih =>
    obtain ⟨cs2, hq2, hsum2, hR⟩ := h2 x List.mem_cons_self c1 hx
    obtain ⟨cs_rest, hrest, hsum_rest⟩ := ih (fun y hy => h2 y (List.mem_cons_of_mem _ hy))
    refine ⟨cs2.map (c1 * ·) ++ cs_rest, ?_, ?_⟩
    · simp only [List.flatMap_cons]
      apply forall₂_append_mk _ hrest
      rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
      exact hq2.imp (fun y c2 hy => ⟨x, y, rfl, hR y c2 hy⟩)
    · rw [List.map_append, List.sum_append, hsum_rest, List.map_cons, List.sum_cons]
      congr 1
      have hmul : (cs2.map (c1 * ·)).map Complex.normSq = cs2.map (fun c2 => Complex.normSq c1 * Complex.normSq c2) := by
        simp [List.map_map, Function.comp_def, map_mul]
      rw [hmul]
      have hpull : ∀ l : List ℂ, (l.map (fun c2 => Complex.normSq c1 * Complex.normSq c2)).sum =
          Complex.normSq c1 * (l.map Complex.normSq).sum := by
        intro l; induction l with
        | nil => simp
        | cons u us ihu => simp [ihu, mul_add]
      rw [hpull, hsum2, mul_one]

/-- Sequential composition of two `ClOp` classical history extensions. -/
def ClOp.seq {n s m e : Nat} {cl0 cl1 : Wire}
    (a : ClOp n cl0 cl1 s m) (b : ClOp n cl0 cl1 m e) : ClOp n cl0 cl1 s e where
  hle := a.hle.trans b.hle
  prog := a.prog.append b.prog
  eval := fun h => b.eval (a.eval h)
  pres := fun h i => by
    have h1 := b.pres (a.eval h) (Fin.castLE a.hle i)
    have h2 := a.pres h i
    simpa only [Fin.castLE_castLE] using h1.trans h2
  sound := by
    refine ⟨straight_append_wf a.prog b.prog a.sound.wf b.sound.wf, ?_, ?_, ?_, ?_⟩
    · intro read h
      have hle := straight_append_tCount_le a.prog b.prog read h 0 (fun h' => le_of_eq (b.sound.t0 read h'))
      rw [a.sound.t0 read h] at hle
      omega
    · rw [straight_append_removed, a.sound.rem0, b.sound.rem0]
    · intro u hu
      rw [straight_append_wires, List.mem_append] at hu
      rcases hu with h1 | h2
      · exact a.sound.wires h1
      · exact b.sound.wires h2
    · intro read h
      rw [ChallengeMigration.straight_append_run_history]
      obtain ⟨cs1, hal1, hsum1⟩ := a.sound.run_ok read h
      obtain ⟨cs, hal, hsum⟩ := forall2_flatMap_seq
        (a.prog.instantiate read h).run cs1
        (fun br => (b.prog.instantiate read (ChallengeMigration.historyAfter m h br.history)).run)
        (fun br d => br.seq d)
        hal1
        (R := fun br d c =>
          (c ≠ 0 → ChallengeMigration.historyAfter e h (br.history ++ d.history) = b.eval (a.eval h)) ∧
          ∀ ψ : State, SupportedOn (fun st => st cl0 = false ∧ st cl1 = false) ψ →
            (br.seq d).kraus ψ = c • ψ)
        (fun br hbr c1 ⟨ha_ev, ha_kr⟩ => by
          obtain ⟨cs2, hal2, hsum2⟩ := b.sound.run_ok read (ChallengeMigration.historyAfter m h br.history)
          have hlen := straight_run_hist_len a.prog read h br hbr
          refine ⟨cs2, hal2, hsum2, fun d c2 ⟨hb_ev, hb_kr⟩ => ⟨?_, ?_⟩⟩
          · intro hne
            have hc1 : c1 ≠ 0 := left_ne_zero_of_mul hne
            have hc2 : c2 ≠ 0 := right_ne_zero_of_mul hne
            rw [← historyAfter_append_eq h br.history d.history hlen, hb_ev hc2, ha_ev hc1]
          · intro ψ hψ
            simp only [InstrumentBranch.seq, LinearMap.comp_apply]
            rw [ha_kr ψ hψ, map_smul, hb_kr ψ hψ, smul_smul, mul_comm c1 c2])
      refine ⟨cs, hal.imp (fun z c ⟨br, d, hz, hR⟩ => ?_), hsum.trans hsum1⟩
      subst hz
      exact hR

@[simp] theorem ClOp.seq_eval {n s m e : Nat} {cl0 cl1 : Wire}
    (a : ClOp n cl0 cl1 s m) (b : ClOp n cl0 cl1 m e) (h : Fin s → Bool) :
    (a.seq b).eval h = b.eval (a.eval h) := rfl

/-- Empty no-op `ClOp`. -/
def clNop {n : Nat} (cl0 cl1 : Wire) (s : Nat) : ClOp n cl0 cl1 s s where
  hle := le_rfl
  prog := .done
  eval := id
  pres := fun _ _ => rfl
  sound := by
    refine ⟨trivial, fun _ _ => rfl, rfl, (fun _ h => by cases h), fun _ h => ?_⟩
    refine ⟨[1], ?_, by simp⟩
    simp only [Straight.instantiate, AdaptiveCircuit.run, List.forall₂_cons, List.forall₂_nil_left_iff,
      and_true]
    exact ⟨fun _ => ChallengeMigration.historyAfter_nil h, fun ψ _ => by simp⟩

/-- Helper: applying a literal single-qubit `X w` flips `w` on supported states. -/
theorem applyGate_X_supported (w : Wire) (v : Bool) (ψ : State)
    (hψ : SupportedOn (fun s => s w = v) ψ) :
    SupportedOn (fun s => s w = !v) (applyGate (.X w) ψ) := by
  classical
  induction ψ using Finsupp.induction with
  | zero => simp
  | single_add t c g htg hc ih =>
    have ht_supp : (Finsupp.single t c + g) t ≠ 0 := by
      rw [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.notMem_support_iff.mp htg, add_zero]; exact hc
    have htw : t w = v := hψ t ht_supp
    have hg_supp : SupportedOn (fun s => s w = v) g := by
      intro u hu
      have hut : u ≠ t := fun e => htg (e ▸ Finsupp.mem_support_iff.mpr hu)
      apply hψ u; rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hut, zero_add]; exact hu
    have hsingle : Finsupp.single t c = c • ket t := by ext u; simp [ket]
    intro u hu
    rw [map_add, Finsupp.add_apply] at hu
    by_cases hg0 : (applyGate (.X w) g) u = 0
    · rw [hg0, add_zero, hsingle, map_smul, applyGate_X_ket, Finsupp.smul_apply] at hu
      have hket : ket (t[w ↦ !t w]) u ≠ 0 := fun e => hu (by simp [e])
      have hueq : u = t[w ↦ !t w] := by
        by_contra hne; exact hket (ket_ne (Ne.symm hne))
      rw [hueq, upd_same, htw]
    · exact ih hg_supp u hg0

theorem lmapDomain_upd_X_cancel (w : Wire) (ψ : State)
    (hψ : SupportedOn (fun s => s w = false) ψ) :
    Finsupp.lmapDomain ℂ ℂ (fun s => s[w ↦ false]) (applyGate (.X w) ψ) = ψ := by
  classical
  induction ψ using Finsupp.induction with
  | zero => simp
  | single_add t c g htg hc ih =>
    have ht_supp : (Finsupp.single t c + g) t ≠ 0 := by
      rw [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.notMem_support_iff.mp htg, add_zero]; exact hc
    have htw : t w = false := hψ t ht_supp
    have hg_supp : SupportedOn (fun s => s w = false) g := by
      intro u hu
      have hut : u ≠ t := fun e => htg (e ▸ Finsupp.mem_support_iff.mpr hu)
      apply hψ u; rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hut, zero_add]; exact hu
    have hsingle : Finsupp.single t c = c • ket t := by ext u; simp [ket]
    rw [map_add, map_add, ih hg_supp, hsingle, map_smul, applyGate_X_ket, map_smul]
    have hlket : Finsupp.lmapDomain ℂ ℂ (fun s => s[w ↦ false]) (ket (t[w ↦ !t w])) = ket t := by
      have hupd : (t[w ↦ !t w])[w ↦ false] = t := by
        funext u; by_cases hu : u = w
        · subst hu; simp [htw]
        · simp [upd, hu]
      simp [ket, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, hupd]
    rw [hlket]

theorem lmapDomain_upd_id (w : Wire) (ψ : State)
    (hψ : SupportedOn (fun s => s w = false) ψ) :
    Finsupp.lmapDomain ℂ ℂ (fun s => s[w ↦ false]) ψ = ψ := by
  classical
  induction ψ using Finsupp.induction with
  | zero => simp
  | single_add t c g htg hc ih =>
    have ht_supp : (Finsupp.single t c + g) t ≠ 0 := by
      rw [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.notMem_support_iff.mp htg, add_zero]; exact hc
    have htw : t w = false := hψ t ht_supp
    have hg_supp : SupportedOn (fun s => s w = false) g := by
      intro u hu
      have hut : u ≠ t := fun e => htg (e ▸ Finsupp.mem_support_iff.mpr hu)
      apply hψ u; rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hut, zero_add]; exact hu
    have hsingle : Finsupp.single t c = c • ket t := by ext u; simp [ket]
    rw [map_add, ih hg_supp, hsingle, map_smul]
    have hlket : Finsupp.lmapDomain ℂ ℂ (fun s => s[w ↦ false]) (ket t) = ket t := by
      have hupd : t[w ↦ false] = t := by
        funext u; by_cases hu : u = w
        · subst hu; simp [htw]
        · simp [upd, hu]
      simp [ket, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, hupd]
    rw [hlket]

/-- Emit a single deterministic classical bit `b : Bool` computed by a `ClSound` prefix on `cl0`?
    Even simpler: direct `clEmitBit` helper for 1-bit `zMeasureBit` preceded by `X cl0` iff `v = true`. -/
private theorem zMeasureBit_after_val {n s : Nat} (cl0 cl1 w : Wire) (hw : w = cl0 ∨ w = cl1)
    (v : Bool) (read : ConstantBit n → Bool) (h : Fin s → Bool)
    (U : State →ₗ[ℂ] State)
    (hU_supp : ∀ ψ, SupportedOn (fun st => st cl0 = false ∧ st cl1 = false) ψ →
      SupportedOn (fun st => st w = v) (U ψ))
    (hU_reset : ∀ ψ, SupportedOn (fun st => st cl0 = false ∧ st cl1 = false) ψ →
      Finsupp.lmapDomain ℂ ℂ (fun st => st[w ↦ false]) (U ψ) = ψ) :
    ∃ cs : List ℂ,
      List.Forall₂
        (fun b c =>
          (c ≠ 0 → ChallengeMigration.historyAfter (s + 1) h b.history = Fin.lastCases v h) ∧
          ∀ ψ : State, SupportedOn (fun st => st cl0 = false ∧ st cl1 = false) ψ →
            b.kraus (U ψ) = c • ψ)
        ((zMeasureBit (n := n) w s).instantiate read h).run cs ∧
      (cs.map Complex.normSq).sum = 1 := by
  refine ⟨[if v then 0 else 1, if v then 1 else 0], ?_, ?_⟩
  · let b0 := preBranch none (Quantum.run [.H w]) (preBranch (some false) (xResetKraus w false) ⟨[], LinearMap.id⟩)
    let b1 := preBranch none (Quantum.run [.H w]) (preBranch (some true) (xResetKraus w true) ⟨[], LinearMap.id⟩)
    have hrun : ((zMeasureBit (n := n) w s).instantiate read h).run = [b0, b1] := rfl
    rw [hrun]
    simp only [List.forall₂_cons, List.forall₂_nil_left_iff, b0, b1, preBranch, Option.toList_none,
      Option.toList_some, List.nil_append, List.singleton_append, and_true]
    constructor
    · refine ⟨fun hne => ?_, fun ψ hψ => ?_⟩
      · cases v with
        | false =>
          rw [← ChallengeMigration.historyAfter_cons, ChallengeMigration.historyAfter_nil]
        | true => simp at hne
      · simp only [LinearMap.comp_apply, LinearMap.id_apply, Quantum.run_singleton]
        rw [xResetKraus_H_on_supported w v false (U ψ) (hU_supp ψ hψ), hU_reset ψ hψ]
        cases v <;> simp
    · refine ⟨fun hne => ?_, fun ψ hψ => ?_⟩
      · cases v with
        | false => simp at hne
        | true =>
          rw [← ChallengeMigration.historyAfter_cons, ChallengeMigration.historyAfter_nil]
      · simp only [LinearMap.comp_apply, LinearMap.id_apply, Quantum.run_singleton]
        rw [xResetKraus_H_on_supported w v true (U ψ) (hU_supp ψ hψ), hU_reset ψ hψ]
  · cases v <;> simp

/-- Emit classical constant bit `b : Bool` into history slot `s` (`0` T-model). -/
def clConst {n : Nat} (cl0 cl1 : Wire) (s : Nat) (b : Bool) : ClOp n cl0 cl1 s (s + 1) where
  hle := Nat.le_succ s
  prog := if b then .gate (.literal (.X cl0)) (zMeasureBit cl0 s) else zMeasureBit cl0 s
  eval := fun h => Fin.lastCases b h
  pres := fun h i => lastCases_castLE_succ b h i
  sound := by
    cases b with
    | false =>
      refine ⟨zMeasureBit_wellFormed cl0 s, fun _ _ => rfl, rfl,
        (zMeasureBit_wires cl0 s).trans (by simp), fun read h => ?_⟩
      simpa using zMeasureBit_after_val cl0 cl1 cl0 (Or.inl rfl) false read h LinearMap.id
        (fun ψ hψ u hu => (hψ u hu).1)
        (fun ψ hψ => lmapDomain_upd_id cl0 ψ (fun u hu => (hψ u hu).1))
    | true =>
      refine ⟨⟨trivial, zMeasureBit_wellFormed cl0 s⟩, fun _ _ => rfl, rfl, ?_, fun read h => ?_⟩
      · intro u hu
        simp only [↓reduceIte, ChallengeMigration.straightWires, templateGateWires, gateWires,
          List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_singleton] at hu
        rcases hu with rfl | hu
        · simp
        · have h' := zMeasureBit_wires cl0 s hu; simp at h'; subst h'; simp
      · change ∃ cs, List.Forall₂ _ (((zMeasureBit (n := n) cl0 s).instantiate read h).run.map
            (preBranch none (Quantum.run [.X cl0]))) cs ∧ _
        obtain ⟨cs, hal, hsum⟩ := zMeasureBit_after_val cl0 cl1 cl0 (Or.inl rfl) true read h
          (applyGate (.X cl0))
          (fun ψ hψ => by simpa using applyGate_X_supported cl0 false ψ (fun u hu => (hψ u hu).1))
          (fun ψ hψ => lmapDomain_upd_X_cancel cl0 ψ (fun u hu => (hψ u hu).1))
        refine ⟨cs, List.forall₂_map_left_iff.mpr (hal.imp (fun br c ⟨hev, hkr⟩ => ⟨?_, ?_⟩)), hsum⟩
        · simpa [preBranch] using hev
        · intro ψ hψ
          simpa [preBranch, LinearMap.comp_apply, Quantum.run_singleton] using hkr ψ hψ

/-- Emit classical negation `!h i` into history slot `s` (`0` T-model). -/
def clNot {n : Nat} (cl0 cl1 : Wire) (s : Nat) (i : Fin s) : ClOp n cl0 cl1 s (s + 1) where
  hle := Nat.le_succ s
  prog := .gate (.literal (.X cl0)) (.recordGate i true (.X cl0) (zMeasureBit cl0 s))
  eval := fun h => Fin.lastCases (!h i) h
  pres := fun h k => lastCases_castLE_succ (!h i) h k
  sound := by
    refine ⟨⟨trivial, ⟨trivial, zMeasureBit_wellFormed cl0 s⟩⟩, ?_, rfl, ?_, fun read h => ?_⟩
    · intro read h
      simp only [Straight.instantiate, TemplateGate.instantiate, AdaptiveCircuit.tCount, zMeasureBit_tCount]
      split_ifs <;> rfl
    · intro u hu
      simp only [ChallengeMigration.straightWires, templateGateWires, gateWires, List.mem_append,
        List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl | hu
      · simp
      · simp
      · have h' := zMeasureBit_wires cl0 s hu; simp at h'; subst h'; simp
    · change ∃ cs, List.Forall₂ _ ((((zMeasureBit (n := n) cl0 s).instantiate read h).run.map
          (preBranch none (Quantum.run (if h i = true then [.X cl0] else [])))).map
            (preBranch none (Quantum.run [.X cl0]))) cs ∧ _
      rw [List.map_map]
      cases hi : h i with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false]
        obtain ⟨cs, hal, hsum⟩ := zMeasureBit_after_val cl0 cl1 cl0 (Or.inl rfl) true read h
          (applyGate (.X cl0))
          (fun ψ hψ => by simpa using applyGate_X_supported cl0 false ψ (fun u hu => (hψ u hu).1))
          (fun ψ hψ => lmapDomain_upd_X_cancel cl0 ψ (fun u hu => (hψ u hu).1))
        refine ⟨cs, List.forall₂_map_left_iff.mpr (hal.imp (fun br c ⟨hev, hkr⟩ => ⟨?_, ?_⟩)), hsum⟩
        · simpa [preBranch] using hev
        · intro ψ hψ
          simpa [preBranch, LinearMap.comp_apply, Quantum.run_nil, Quantum.run_singleton] using hkr ψ hψ
      | true =>
        simp only [↓reduceIte, Bool.not_true]
        obtain ⟨cs, hal, hsum⟩ := zMeasureBit_after_val cl0 cl1 cl0 (Or.inl rfl) false read h
          LinearMap.id
          (fun ψ hψ u hu => (hψ u hu).1)
          (fun ψ hψ => lmapDomain_upd_id cl0 ψ (fun u hu => (hψ u hu).1))
        refine ⟨cs, List.forall₂_map_left_iff.mpr (hal.imp (fun br c ⟨hev, hkr⟩ => ⟨?_, ?_⟩)), hsum⟩
        · simpa [preBranch] using hev
        · intro ψ hψ
          simpa [preBranch, LinearMap.comp_apply, Quantum.run_singleton, applyGate_X_sq] using hkr ψ hψ

/-- Emit classical XOR `h i ^^ h j` into history slot `s` (`0` T-model). -/
def clXor {n : Nat} (cl0 cl1 : Wire) (s : Nat) (i j : Fin s) : ClOp n cl0 cl1 s (s + 1) where
  hle := Nat.le_succ s
  prog := .recordGate i true (.X cl0) (.recordGate j true (.X cl0) (zMeasureBit cl0 s))
  eval := fun h => Fin.lastCases (h i ^^ h j) h
  pres := fun h k => lastCases_castLE_succ (h i ^^ h j) h k
  sound := by
    refine ⟨⟨trivial, ⟨trivial, zMeasureBit_wellFormed cl0 s⟩⟩, ?_, rfl, ?_, fun read h => ?_⟩
    · intro read h
      simp only [Straight.instantiate, AdaptiveCircuit.tCount, zMeasureBit_tCount]
      split_ifs <;> rfl
    · intro u hu
      simp only [ChallengeMigration.straightWires, gateWires, List.mem_append,
        List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl | hu
      · simp
      · simp
      · have h' := zMeasureBit_wires cl0 s hu; simp at h'; subst h'; simp
    · change ∃ cs, List.Forall₂ _ ((((zMeasureBit (n := n) cl0 s).instantiate read h).run.map
          (preBranch none (Quantum.run (if h j = true then [.X cl0] else [])))).map
            (preBranch none (Quantum.run (if h i = true then [.X cl0] else [])))) cs ∧ _
      rw [List.map_map]
      cases hi : h i <;> cases hj : h j
      · simp only [Bool.false_eq_true, ↓reduceIte, Bool.xor_self]
        obtain ⟨cs, hal, hsum⟩ := zMeasureBit_after_val cl0 cl1 cl0 (Or.inl rfl) false read h
          LinearMap.id (fun ψ hψ u hu => (hψ u hu).1) (fun ψ hψ => lmapDomain_upd_id cl0 ψ (fun u hu => (hψ u hu).1))
        exact ⟨cs, List.forall₂_map_left_iff.mpr (hal.imp (fun br c ⟨hev, hkr⟩ => ⟨by simpa [preBranch] using hev,
          fun ψ hψ => by simpa [preBranch, LinearMap.comp_apply, Quantum.run_nil] using hkr ψ hψ⟩)), hsum⟩
      · simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_xor]
        obtain ⟨cs, hal, hsum⟩ := zMeasureBit_after_val cl0 cl1 cl0 (Or.inl rfl) true read h
          (applyGate (.X cl0))
          (fun ψ hψ => by simpa using applyGate_X_supported cl0 false ψ (fun u hu => (hψ u hu).1))
          (fun ψ hψ => lmapDomain_upd_X_cancel cl0 ψ (fun u hu => (hψ u hu).1))
        exact ⟨cs, List.forall₂_map_left_iff.mpr (hal.imp (fun br c ⟨hev, hkr⟩ => ⟨by simpa [preBranch] using hev,
          fun ψ hψ => by simpa [preBranch, LinearMap.comp_apply, Quantum.run_nil, Quantum.run_singleton] using hkr ψ hψ⟩)), hsum⟩
      · simp only [Bool.false_eq_true, ↓reduceIte, Bool.true_xor, Bool.not_false]
        obtain ⟨cs, hal, hsum⟩ := zMeasureBit_after_val cl0 cl1 cl0 (Or.inl rfl) true read h
          (applyGate (.X cl0))
          (fun ψ hψ => by simpa using applyGate_X_supported cl0 false ψ (fun u hu => (hψ u hu).1))
          (fun ψ hψ => lmapDomain_upd_X_cancel cl0 ψ (fun u hu => (hψ u hu).1))
        exact ⟨cs, List.forall₂_map_left_iff.mpr (hal.imp (fun br c ⟨hev, hkr⟩ => ⟨by simpa [preBranch] using hev,
          fun ψ hψ => by simpa [preBranch, LinearMap.comp_apply, Quantum.run_nil, Quantum.run_singleton] using hkr ψ hψ⟩)), hsum⟩
      · simp only [↓reduceIte, Bool.xor_self]
        obtain ⟨cs, hal, hsum⟩ := zMeasureBit_after_val cl0 cl1 cl0 (Or.inl rfl) false read h
          LinearMap.id (fun ψ hψ u hu => (hψ u hu).1) (fun ψ hψ => lmapDomain_upd_id cl0 ψ (fun u hu => (hψ u hu).1))
        refine ⟨cs, List.forall₂_map_left_iff.mpr (hal.imp (fun br c ⟨hev, hkr⟩ => ⟨by simpa [preBranch] using hev,
          fun ψ hψ => ?_⟩)), hsum⟩
        simpa [preBranch, LinearMap.comp_apply, Quantum.run_singleton, applyGate_X_sq] using hkr ψ hψ

/-- Helper: `CX cl0 cl1` on a state with `cl0 = true` acts identically to `X cl1`. -/
theorem applyGate_CX_of_true (cl0 cl1 : Wire) (hne : cl0 ≠ cl1) (ψ : State)
    (hψ : SupportedOn (fun st => st cl0 = true) ψ) :
    applyGate (.CX cl0 cl1) ψ = applyGate (.X cl1) ψ := by
  classical
  induction ψ using Finsupp.induction with
  | zero => simp
  | single_add t c g htg hc ih =>
    have ht_supp : (Finsupp.single t c + g) t ≠ 0 := by
      rw [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.notMem_support_iff.mp htg, add_zero]; exact hc
    have ht0 : t cl0 = true := hψ t ht_supp
    have hg_supp : SupportedOn (fun st => st cl0 = true) g := by
      intro u hu
      have hut : u ≠ t := fun e => htg (e ▸ Finsupp.mem_support_iff.mpr hu)
      apply hψ u; rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hut, zero_add]; exact hu
    have hsingle : Finsupp.single t c = c • ket t := by ext u; simp [ket]
    rw [map_add, map_add, ih hg_supp, hsingle, map_smul, map_smul, applyGate_CX_ket, applyGate_X_ket, ht0]
    simp

/-- Helper: `CX cl0 cl1` on a state with `cl0 = false` acts as the identity. -/
theorem applyGate_CX_of_false (cl0 cl1 : Wire) (ψ : State)
    (hψ : SupportedOn (fun st => st cl0 = false) ψ) :
    applyGate (.CX cl0 cl1) ψ = ψ := by
  classical
  induction ψ using Finsupp.induction with
  | zero => simp
  | single_add t c g htg hc ih =>
    have ht_supp : (Finsupp.single t c + g) t ≠ 0 := by
      rw [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.notMem_support_iff.mp htg, add_zero]; exact hc
    have ht0 : t cl0 = false := hψ t ht_supp
    have hg_supp : SupportedOn (fun st => st cl0 = false) g := by
      intro u hu
      have hut : u ≠ t := fun e => htg (e ▸ Finsupp.mem_support_iff.mpr hu)
      apply hψ u; rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hut, zero_add]; exact hu
    have hsingle : Finsupp.single t c = c • ket t := by ext u; simp [ket]
    rw [map_add, ih hg_supp, hsingle, map_smul, applyGate_CX_ket, ht0]
    have hupd : t[cl1 ↦ t cl1] = t := by
      funext u; by_cases hu : u = cl1
      · subst hu; simp
      · simp [upd, hu]
    simp [hupd]

/-- Emit classical AND `h i && h j` into history slot `s` (`0` T-model, 4 gateSlots, 1 measurement). -/
def clAnd {n : Nat} (cl0 cl1 : Wire) (hne : cl0 ≠ cl1) (s : Nat) (i j : Fin s) : ClOp n cl0 cl1 s (s + 1) where
  hle := Nat.le_succ s
  prog :=
    .recordGate i true (.X cl0)
      (.recordGate j true (.CX cl0 cl1)
        (.recordGate i true (.X cl0) (zMeasureBit cl1 s)))
  eval := fun h => Fin.lastCases (h i && h j) h
  pres := fun h k => lastCases_castLE_succ (h i && h j) h k
  sound := by
    refine ⟨⟨trivial, ⟨hne, ⟨trivial, zMeasureBit_wellFormed cl1 s⟩⟩⟩, ?_, rfl, ?_, fun read h => ?_⟩
    · intro read h
      simp only [Straight.instantiate, AdaptiveCircuit.tCount, zMeasureBit_tCount]
      split_ifs <;> rfl
    · intro u hu
      simp only [ChallengeMigration.straightWires, gateWires, List.mem_append,
        List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | (rfl | rfl) | rfl | hu
      · simp
      · simp
      · simp
      · simp
      · have h' := zMeasureBit_wires cl1 s hu; simp at h'; subst h'; simp
    · change ∃ cs, List.Forall₂ _ (((((zMeasureBit (n := n) cl1 s).instantiate read h).run.map
          (preBranch none (Quantum.run (if h i = true then [.X cl0] else [])))).map
            (preBranch none (Quantum.run (if h j = true then [.CX cl0 cl1] else [])))).map
              (preBranch none (Quantum.run (if h i = true then [.X cl0] else [])))) cs ∧ _
      rw [List.map_map, List.map_map]
      cases hi : h i <;> cases hj : h j
      · simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_and]
        obtain ⟨cs, hal, hsum⟩ := zMeasureBit_after_val cl0 cl1 cl1 (Or.inr rfl) false read h
          LinearMap.id (fun ψ hψ u hu => (hψ u hu).2) (fun ψ hψ => lmapDomain_upd_id cl1 ψ (fun u hu => (hψ u hu).2))
        exact ⟨cs, List.forall₂_map_left_iff.mpr (hal.imp (fun br c ⟨hev, hkr⟩ => ⟨by simpa [preBranch] using hev,
          fun ψ hψ => by simpa [preBranch, LinearMap.comp_apply, Quantum.run_nil] using hkr ψ hψ⟩)), hsum⟩
      · simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_and]
        obtain ⟨cs, hal, hsum⟩ := zMeasureBit_after_val cl0 cl1 cl1 (Or.inr rfl) false read h
          LinearMap.id (fun ψ hψ u hu => (hψ u hu).2) (fun ψ hψ => lmapDomain_upd_id cl1 ψ (fun u hu => (hψ u hu).2))
        refine ⟨cs, List.forall₂_map_left_iff.mpr (hal.imp (fun br c ⟨hev, hkr⟩ => ⟨by simpa [preBranch] using hev,
          fun ψ hψ => ?_⟩)), hsum⟩
        have hcx : applyGate (.CX cl0 cl1) ψ = ψ :=
          applyGate_CX_of_false cl0 cl1 ψ (fun u hu => (hψ u hu).1)
        simpa [preBranch, LinearMap.comp_apply, Quantum.run_nil, Quantum.run_singleton, hcx] using hkr ψ hψ
      · simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_false]
        obtain ⟨cs, hal, hsum⟩ := zMeasureBit_after_val cl0 cl1 cl1 (Or.inr rfl) false read h
          LinearMap.id (fun ψ hψ u hu => (hψ u hu).2) (fun ψ hψ => lmapDomain_upd_id cl1 ψ (fun u hu => (hψ u hu).2))
        refine ⟨cs, List.forall₂_map_left_iff.mpr (hal.imp (fun br c ⟨hev, hkr⟩ => ⟨by simpa [preBranch] using hev,
          fun ψ hψ => ?_⟩)), hsum⟩
        simpa [preBranch, LinearMap.comp_apply, Quantum.run_nil, Quantum.run_singleton, applyGate_X_sq] using hkr ψ hψ
      · simp only [↓reduceIte, Bool.and_self]
        obtain ⟨cs, hal, hsum⟩ := zMeasureBit_after_val cl0 cl1 cl1 (Or.inr rfl) true read h
          (applyGate (.X cl1))
          (fun ψ hψ => by simpa using applyGate_X_supported cl1 false ψ (fun u hu => (hψ u hu).2))
          (fun ψ hψ => lmapDomain_upd_X_cancel cl1 ψ (fun u hu => (hψ u hu).2))
        refine ⟨cs, List.forall₂_map_left_iff.mpr (hal.imp (fun br c ⟨hev, hkr⟩ => ⟨by simpa [preBranch] using hev,
          fun ψ hψ => ?_⟩)), hsum⟩
        have hstep1 : SupportedOn (fun st => st cl0 = true) (applyGate (.X cl0) ψ) := by
          simpa using applyGate_X_supported cl0 false ψ (fun u hu => (hψ u hu).1)
        have hstep2 : applyGate (.CX cl0 cl1) (applyGate (.X cl0) ψ) = applyGate (.X cl1) (applyGate (.X cl0) ψ) :=
          applyGate_CX_of_true cl0 cl1 hne _ hstep1
        have hcomm : applyGate (.X cl0) (applyGate (.X cl1) (applyGate (.X cl0) ψ)) = applyGate (.X cl1) ψ := by
          have hc : applyGate (.X cl0) (applyGate (.X cl1) (applyGate (.X cl0) ψ)) =
              applyGate (.X cl1) (applyGate (.X cl0) (applyGate (.X cl0) ψ)) := by
            have hsw (φ : State) : applyGate (.X cl0) (applyGate (.X cl1) φ) = applyGate (.X cl1) (applyGate (.X cl0) φ) := by
              classical
              induction φ using Finsupp.induction_linear with
              | zero => simp
              | add a b iha ihb => simp [iha, ihb]
              | single t c =>
                have hs : Finsupp.single t c = c • ket t := by ext u; simp [ket]
                rw [hs, map_smul, map_smul, map_smul, map_smul, applyGate_X_ket, applyGate_X_ket,
                  applyGate_X_ket, applyGate_X_ket]
                congr 2; funext u
                by_cases h0 : u = cl0 <;> by_cases h1 : u = cl1
                · exact absurd (h0.symm.trans h1) hne
                · subst h0; simp [upd, hne]
                · subst h1; simp [upd, Ne.symm hne]
                · simp [upd, h0, h1]
            exact hsw _
          rw [hc, applyGate_X_sq]
        simpa [preBranch, LinearMap.comp_apply, Quantum.run_singleton, hstep2, hcomm] using hkr ψ hψ

/-! ## Section 3. `windowedModAdd`: `363`-Toffoli Windowed Modular Addition (`ECDSAAdd.Program`) -/

/-- `windowedModAdd fk fw tmp y carry cout cin zero`:
    Performs `(y, cout) ← y + tmp` (`256` Tof), adds `cout * cNat` into `y.take fw` (`fw - 1` Tof),
    and uncomputes `cout` via `compareLt none (y.drop (256 - fk)) (tmp.drop (256 - fk))` (`fk` Tof).
    Total Toffolis = `256 + (fw - 1) + fk` (`363` at `fk = 38, fw = 70`), reusing `carry` across all 3 stages. -/
def windowedModAdd (fk fw : Nat) (tmp y carry : List Wire) (cout cin zpad : Wire) : ECDSAAdd.Program :=
  addInPlace (tmp ++ [zpad]) (y ++ [cout]) carry cin ++
  maskedAddConst cout ((carry.drop fw).take fw) (y.take fw) (carry.take (fw - 1)) cin cNat ++
  compareLt none (y.drop (256 - fk)) (tmp.drop (256 - fk)) (carry.take fk) cin cout

theorem maskedAddConst_counts (c cin : Wire) (T y carry : List Wire) (K : Nat)
    (hT : T.length = y.length) (hc : carry.length + 1 = y.length) :
    ECDSAAdd.toffoliCount (maskedAddConst c T y carry cin K) = y.length - 1 ∧
    ECDSAAdd.measurementCount (maskedAddConst c T y carry cin K) = carry.length := by
  have h1 := maskedConstant_counts c T K
  have h2 := addInPlace_counts T y carry cin hT hc
  simp only [maskedAddConst, ECDSAAdd.toffoliCount_append, ECDSAAdd.measurementCount_append,
    h1.1, h1.2, h2.1, h2.2]
  omega

theorem windowedModAdd_counts {fk fw : Nat} (tmp y carry : List Wire) (cout cin zpad : Wire)
    (hfk : fk ≤ 256) (hfw_lo : 1 ≤ fw) (hfw_hi : 2 * fw ≤ 256)
    (htmp : tmp.length = 256) (hy : y.length = 256) (hcar : carry.length = 256) :
    ECDSAAdd.toffoliCount (windowedModAdd fk fw tmp y carry cout cin zpad) = 256 + (fw - 1) + fk ∧
    ECDSAAdd.measurementCount (windowedModAdd fk fw tmp y carry cout cin zpad) = 256 + (fw - 1) + fk := by
  have h1 := addInPlace_counts (tmp ++ [zpad]) (y ++ [cout]) carry cin
    (by simp [htmp, hy]) (by simp [hy, hcar])
  have h2 := maskedAddConst_counts cout cin ((carry.drop fw).take fw) (y.take fw) (carry.take (fw - 1)) cNat
    (by simp [hcar, hy]; omega) (by simp [hcar, hy]; omega)
  have h3 := compareLt_counts none (y.drop (256 - fk)) (tmp.drop (256 - fk)) (carry.take fk) cin cout
    (by simp [hy, htmp]) (by simp [hcar, hy]; omega)
  simp only [windowedModAdd, ECDSAAdd.toffoliCount_append, ECDSAAdd.measurementCount_append,
    h1.1, h1.2, h2.1, h2.2, h3.1, h3.2.1, List.length_append, List.length_singleton,
    List.length_take, List.length_drop, hy, hcar, Option.isSome_none, Bool.false_eq_true,
    ↓reduceIte, Nat.add_zero]
  omega

theorem compareChain_physical (control : Option Wire) (x y carry : List Wire) (cin target : Wire)
    (hnd : (target :: cin :: (x ++ y ++ carry)).Nodup)
    (hctl : ∀ c ∈ control, c ∉ target :: cin :: (x ++ y ++ carry)) :
    ECDSAAdd.Arithmetic.GatePhysical (compareChain control x y carry cin target) := by
  induction y generalizing x carry cin with
  | nil =>
    cases x with
    | cons _ _ => simp [compareChain, GatePhysical]
    | nil =>
      cases carry with
      | cons _ _ => simp [compareChain, GatePhysical]
      | nil =>
        have hnt : cin ≠ target := by
          have h := (List.nodup_cons.mp hnd).1; exact fun e => h (by simp [e])
        cases control with
        | none =>
          simp [compareChain, flipBelow, GatePhysical, ECDSAAdd.RecordedQuantum.PhysicalInstr,
            ECDSAAdd.ProperGate, hnt]
        | some c =>
          have hc1 : c ≠ target := fun e => hctl c (by simp) (by simp [e])
          have hc2 : c ≠ cin := fun e => hctl c (by simp) (by simp [e])
          simp [compareChain, flipBelow, GatePhysical, ECDSAAdd.RecordedQuantum.PhysicalInstr,
            ECDSAAdd.ProperGate, hnt, hc1, hc2]
  | cons b bs ih =>
    cases x with
    | nil => simp [compareChain, GatePhysical]
    | cons a as =>
    cases carry with
    | nil => simp [compareChain, GatePhysical]
    | cons k ks =>
      have hcnt := List.nodup_iff_count.mp hnd
      have h4 : [a, b, cin, k].Nodup := by
        apply List.nodup_iff_count.mpr; intro q; have := hcnt q
        simp only [List.count_cons, List.count_append, List.count_nil] at this ⊢; omega
      have hnd' : (target :: k :: (as ++ bs ++ ks)).Nodup := by
        apply List.nodup_iff_count.mpr; intro q; have := hcnt q
        simp only [List.count_cons, List.count_append] at this ⊢; omega
      have hctl' : ∀ c ∈ control, c ∉ target :: k :: (as ++ bs ++ ks) := fun c hc hm =>
        hctl c hc (by simp only [List.mem_cons, List.mem_append] at hm ⊢; tauto)
      simp only [compareChain, gatePhysical_append]
      exact ⟨⟨majority_physical a b cin k h4, ih as ks k hnd' hctl'⟩, eraseCarry_physical a b cin k⟩

theorem compareLt_physical (control : Option Wire) (x y carry : List Wire) (cin target : Wire)
    (hnd : (target :: cin :: (x ++ y ++ carry)).Nodup)
    (hctl : ∀ c ∈ control, c ∉ target :: cin :: (x ++ y ++ carry)) :
    ECDSAAdd.Arithmetic.GatePhysical (compareLt control x y carry cin target) := by
  simp only [compareLt, gatePhysical_append]
  exact ⟨⟨notRegister_physical _, compareChain_physical control x y carry cin target hnd hctl⟩,
    notRegister_physical _⟩

theorem windowedModAdd_physical {fk fw : Nat} (tmp y carry : List Wire) (cout cin zpad : Wire)
    (hnd : (cout :: cin :: zpad :: (tmp ++ y ++ carry)).Nodup)
    (hfw_hi : 2 * fw ≤ 256) (hcar : carry.length = 256) :
    ECDSAAdd.Arithmetic.GatePhysical (windowedModAdd fk fw tmp y carry cout cin zpad) := by
  have hcnt := List.nodup_iff_count.mp hnd
  have h1 : (cin :: (tmp ++ [zpad]) ++ (y ++ [cout]) ++ carry).Nodup := by
    apply List.nodup_iff_count.mpr; intro q; have := hcnt q
    simp only [List.count_cons, List.count_append, List.count_nil] at this ⊢; omega
  have hct_nd : (carry.drop fw).take fw ⊆ carry := fun q hq =>
    List.mem_of_mem_drop (List.mem_of_mem_take hq)
  have hcout_not : cout ∉ (carry.drop fw).take fw := fun hm => by
    have h1 := List.count_pos_iff.mpr (hct_nd hm); have h2 := hcnt cout
    simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at h2; omega
  have h2_nd : (cin :: ((carry.drop fw).take fw) ++ (y.take fw) ++ (carry.take (fw - 1))).Nodup := by
    have hdisj : List.Disjoint ((carry.drop fw).take fw) (carry.take (fw - 1)) := by
      intro q hq1 hq2
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hq1
      obtain ⟨j, hj, heq⟩ := List.mem_iff_getElem.mp hq2
      simp only [List.length_take, List.length_drop, hcar] at hi hj
      simp only [List.getElem_take, List.getElem_drop] at heq
      have hcar_nd : carry.Nodup := by
        apply List.nodup_iff_count.mpr; intro u; have := hcnt u
        simp only [List.count_cons, List.count_append] at this ⊢; omega
      have hidx := (List.Nodup.getElem_inj_iff hcar_nd).mp heq
      omega
    have hc_nd : carry.Nodup := by
      apply List.nodup_iff_count.mpr; intro u; have := hcnt u
      simp only [List.count_cons, List.count_append] at this ⊢; omega
    have hy_nd : y.Nodup := by
      apply List.nodup_iff_count.mpr; intro u; have := hcnt u
      simp only [List.count_cons, List.count_append] at this ⊢; omega
    have hsub1 : (carry.drop fw).take fw ⊆ carry := hct_nd
    have hsub2 : carry.take (fw - 1) ⊆ carry := fun q hq => List.mem_of_mem_take hq
    have hsuby : y.take fw ⊆ y := fun q hq => List.mem_of_mem_take hq
    have hnd_a : ((carry.drop fw).take fw).Nodup := hc_nd.drop.take
    have hnd_b : (y.take fw).Nodup := hy_nd.take
    have hnd_c : (carry.take (fw - 1)).Nodup := hc_nd.take
    have hyc : List.Disjoint y carry := fun q hqy hqc => by
      have h1 := List.count_pos_iff.mpr hqy; have h2 := List.count_pos_iff.mpr hqc; have h3 := hcnt q
      simp only [List.count_cons, List.count_append] at h3; omega
    have hcin_not : ∀ q ∈ ((carry.drop fw).take fw) ++ (y.take fw) ++ (carry.take (fw - 1)), cin ≠ q := by
      intro q hq e; subst e
      have h2 := hcnt cin
      simp only [List.mem_append] at hq
      have hpos : 0 < y.count cin + carry.count cin := by
        rcases hq with (h | h) | h
        · have := List.count_pos_iff.mpr (hsub1 h); omega
        · have := List.count_pos_iff.mpr (hsuby h); omega
        · have := List.count_pos_iff.mpr (hsub2 h); omega
      simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at h2; omega
    refine List.nodup_cons.mpr ⟨fun hm => hcin_not cin hm rfl, ?_⟩
    change (((carry.drop fw).take fw ++ y.take fw) ++ carry.take (fw - 1)).Nodup
    rw [List.nodup_append', List.nodup_append']
    refine ⟨⟨hnd_a, hnd_b, fun q hqa hqy => hyc (hsuby hqy) (hsub1 hqa)⟩, hnd_c, fun q hab hqc => ?_⟩
    rcases List.mem_append.mp hab with hqa | hqy
    · exact hdisj hqa hqc
    · exact hyc (hsuby hqy) (hsub2 hqc)
  have h3_nd : (cout :: cin :: ((y.drop (256 - fk)) ++ (tmp.drop (256 - fk)) ++ (carry.take fk))).Nodup := by
    apply List.nodup_iff_count.mpr; intro q
    have hq := hcnt q
    have hle1 : (y.drop (256 - fk)).count q ≤ y.count q := (List.drop_sublist _ y).count_le q
    have hle2 : (tmp.drop (256 - fk)).count q ≤ tmp.count q := (List.drop_sublist _ tmp).count_le q
    have hle3 : (carry.take fk).count q ≤ carry.count q := (List.take_sublist _ carry).count_le q
    simp only [List.count_cons, List.count_append] at hq ⊢; omega
  simp only [windowedModAdd, maskedAddConst, gatePhysical_append]
  exact ⟨⟨addInPlace_physical _ _ _ _ h1,
    ⟨⟨maskedConstant_physical cout _ cNat hcout_not, addInPlace_physical _ _ _ _ h2_nd⟩,
      maskedConstant_physical cout _ cNat hcout_not⟩⟩,
    compareLt_physical none _ _ _ cin cout h3_nd (by simp)⟩

theorem windowedModAdd_wires {fk fw : Nat} (tmp y carry : List Wire) (cout cin zpad : Wire)
    (hfk : fk ≤ 256) (hfw_lo : 1 ≤ fw) (hfw_hi : 2 * fw ≤ 256)
    (htmp : tmp.length = 256) (hy : y.length = 256) (hcar : carry.length = 256) :
    ECDSAAdd.wires (windowedModAdd fk fw tmp y carry cout cin zpad) ⊆
      (cout :: cin :: zpad :: (tmp ++ y ++ carry)).toFinset := by
  intro w hw
  simp only [windowedModAdd, maskedAddConst, ECDSAAdd.wires_append, Finset.mem_union] at hw
  have h1 := addInPlace_wires (tmp ++ [zpad]) (y ++ [cout]) carry cin
    (by simp [htmp, hy]) (by simp [hy, hcar])
  have h2 := addInPlace_wires ((carry.drop fw).take fw) (y.take fw) (carry.take (fw - 1)) cin
    (by simp [hcar, hy]; omega) (by simp [hcar, hy]; omega)
  have h3 := (compareLt_wires none (y.drop (256 - fk)) (tmp.drop (256 - fk)) (carry.take fk) cin cout
    (by simp [hy, htmp]) (by simp [hcar, hy]; omega)).1
  rcases hw with (ha | ((hm1 | ha2) | hm2)) | hc
  · rw [h1] at ha
    simp only [List.mem_toFinset, List.mem_cons, List.mem_append, List.mem_singleton] at ha ⊢; tauto
  · have hm := maskedConstant_wires_subset cout ((carry.drop fw).take fw) cNat hm1
    simp only [List.mem_toFinset, List.mem_cons, List.mem_append] at hm ⊢
    rcases hm with rfl | hmem
    · left; rfl
    · right; right; right; right; exact List.mem_of_mem_drop (List.mem_of_mem_take hmem)
  · rw [h2] at ha2
    simp only [List.mem_toFinset, List.mem_cons, List.mem_append] at ha2 ⊢
    rcases ha2 with rfl | ((h | h) | h)
    · right; left; rfl
    · right; right; right; right; exact List.mem_of_mem_drop (List.mem_of_mem_take h)
    · right; right; right; left; right; exact List.mem_of_mem_take h
    · right; right; right; right; exact List.mem_of_mem_take h
  · have hm := maskedConstant_wires_subset cout ((carry.drop fw).take fw) cNat hm2
    simp only [List.mem_toFinset, List.mem_cons, List.mem_append] at hm ⊢
    rcases hm with rfl | hmem
    · left; rfl
    · right; right; right; right; exact List.mem_of_mem_drop (List.mem_of_mem_take hmem)
  · rw [h3] at hc
    simp only [Option.toList_none, List.nil_append, List.mem_toFinset, List.mem_cons, List.mem_append] at hc ⊢
    rcases hc with rfl | rfl | ((h | h) | h)
    · left; rfl
    · right; left; rfl
    · right; right; right; left; right; exact List.mem_of_mem_drop h
    · right; right; right; left; left; exact List.mem_of_mem_drop h
    · right; right; right; right; exact List.mem_of_mem_take h

/-- Helper: `regValue (r.take k) b = regValue r b % 2^k` and `regValue (r.drop k) b = regValue r b / 2^k`. -/
theorem regValue_take_drop (r : List Wire) (k : Nat) (b : BasisState) (hk : k ≤ r.length) :
    ECDSAAdd.regValue (r.take k) b = ECDSAAdd.regValue r b % 2 ^ k ∧
    ECDSAAdd.regValue (r.drop k) b = ECDSAAdd.regValue r b / 2 ^ k := by
  have hsp : r = r.take k ++ r.drop k := (List.take_append_drop k r).symm
  have hval : ECDSAAdd.regValue r b =
      ECDSAAdd.regValue (r.take k) b + 2 ^ k * ECDSAAdd.regValue (r.drop k) b := by
    conv_lhs => rw [hsp]
    rw [ECDSAAdd.Arithmetic.regValue_append, List.length_take, Nat.min_eq_left hk]
  have hlt : ECDSAAdd.regValue (r.take k) b < 2 ^ k := by
    have h := ECDSAAdd.Arithmetic.regValue_lt (r.take k) b
    rwa [List.length_take, Nat.min_eq_left hk] at h
  rw [hval]
  constructor
  · rw [Nat.mul_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]
  · rw [Nat.mul_comm, Nat.add_mul_div_right _ _ (Nat.two_pow_pos k), Nat.div_eq_of_lt hlt, Nat.zero_add]

/-- Exact correctness of `windowedModAdd` under `GoodWindowedAdd fk fw Tmp Y`:
    updates `y` to `(Y + Tmp) % p`, preserves `tmp`, resets `cout, cin, zero, carry` to `false`,
    and preserves all wires outside `y` and phase. -/
theorem windowedModAdd_correct {fk fw : Nat} (tmp y carry : List Wire) (cout cin zpad : Wire)
    (hfk : fk ≤ 256) (hfw_lo : 34 ≤ fw) (hfw_hi : 2 * fw ≤ 256)
    (htmp : tmp.length = 256) (hy : y.length = 256) (hcar : carry.length = 256)
    (hnd : (cout :: cin :: zpad :: (tmp ++ y ++ carry)).Nodup)
    (s : ECDSAAdd.State) (m : List Bool)
    (hTmp_lt : ECDSAAdd.regValue tmp s.basis < ECDSAAdd.p)
    (hY_lt : ECDSAAdd.regValue y s.basis < ECDSAAdd.p)
    (hcout0 : s.basis cout = false) (hcin0 : s.basis cin = false) (hzpad0 : s.basis zpad = false)
    (hcar0 : ∀ w ∈ carry, s.basis w = false)
    (hgood : GoodWindowedAdd fk fw (ECDSAAdd.regValue tmp s.basis) (ECDSAAdd.regValue y s.basis)) :
    let res := ECDSAAdd.run (windowedModAdd fk fw tmp y carry cout cin zpad) m s
    res.phase = s.phase ∧
    ECDSAAdd.regValue y res.basis = (ECDSAAdd.regValue y s.basis + ECDSAAdd.regValue tmp s.basis) % ECDSAAdd.p ∧
    (∀ w, w ∉ y → res.basis w = s.basis w) := by
  have hcnt := List.nodup_iff_count.mp hnd
  have hp256 := p_add_cNat
  have hplt := p_lt_two256
  set Tmp := ECDSAAdd.regValue tmp s.basis
  set Y := ECDSAAdd.regValue y s.basis
  -- Step 1: `addInPlace (tmp ++ [zpad]) (y ++ [cout]) carry cin`
  have h1_nd : (cin :: (tmp ++ [zpad]) ++ (y ++ [cout]) ++ carry).Nodup := by
    apply List.nodup_iff_count.mpr; intro q; have := hcnt q
    simp only [List.count_cons, List.count_append, List.count_nil] at this ⊢; omega
  let P1 := addInPlace (tmp ++ [zpad]) (y ++ [cout]) carry cin
  let P2 := maskedAddConst cout ((carry.drop fw).take fw) (y.take fw) (carry.take (fw - 1)) cin cNat
  let P3 := compareLt none (y.drop (256 - fk)) (tmp.drop (256 - fk)) (carry.take fk) cin cout
  let m1 := m.take (ECDSAAdd.measurementCount P1)
  let m23 := m.drop (ECDSAAdd.measurementCount P1)
  let m2 := m23.take (ECDSAAdd.measurementCount P2)
  let m3 := m23.drop (ECDSAAdd.measurementCount P2)
  let s1 := ECDSAAdd.run P1 m1 s
  let s2 := ECDSAAdd.run P2 m2 s1
  let s3 := ECDSAAdd.run P3 m3 s2
  have hrun_eq : ECDSAAdd.run (windowedModAdd fk fw tmp y carry cout cin zpad) m s = s3 := by
    simp only [windowedModAdd, P1, P2, P3, s1, s2, s3, m1, m23, m2, m3,
      ECDSAAdd.run_append, List.append_assoc]
  obtain ⟨hp1, hfr1, hsum1⟩ := addInPlace_correct (tmp ++ [zpad]) (y ++ [cout]) carry cin
    h1_nd (by simp [htmp, hy]) (by simp [hy, hcar]) s m1 hcar0
  have htmp_ext : ECDSAAdd.regValue (tmp ++ [zpad]) s.basis = Tmp := by
    rw [ECDSAAdd.Arithmetic.regValue_append]; simp [ECDSAAdd.regValue, hzpad0, Tmp]
  have hy_ext : ECDSAAdd.regValue (y ++ [cout]) s.basis = Y := by
    rw [ECDSAAdd.Arithmetic.regValue_append]; simp [ECDSAAdd.regValue, hcout0, Y]
  rw [htmp_ext, hy_ext, hcin0, List.length_append, List.length_singleton, hy] at hsum1
  have hsum1_lt : Tmp + Y < 2 ^ (256 + 1) := by
    have h1 : Tmp < ECDSAAdd.p := hTmp_lt
    have h2 : Y < ECDSAAdd.p := hY_lt
    rw [pow_succ]; omega
  rw [Bool.toNat_false, Nat.add_zero, Nat.mod_eq_of_lt hsum1_lt] at hsum1
  have hs1_yc : ECDSAAdd.regValue y s1.basis + 2 ^ 256 * (s1.basis cout).toNat = Y + Tmp := by
    change ECDSAAdd.regValue (y ++ [cout]) s1.basis = Tmp + Y at hsum1
    rw [ECDSAAdd.Arithmetic.regValue_append, hy] at hsum1
    have hlast : ECDSAAdd.regValue [cout] s1.basis = (s1.basis cout).toNat := by
      cases hc : s1.basis cout <;> simp [ECDSAAdd.regValue, hc]
    rw [hlast] at hsum1; omega
  have hs1_y_lt : ECDSAAdd.regValue y s1.basis < 2 ^ 256 := by
    have h := ECDSAAdd.Arithmetic.regValue_lt y s1.basis; rwa [hy] at h
  have hs1_cout : s1.basis cout = decide (2 ^ 256 ≤ Y + Tmp) := by
    cases hc : s1.basis cout
    · simp only [hc, Bool.toNat_false, Nat.mul_zero, Nat.add_zero] at hs1_yc
      exact (decide_eq_false (by omega)).symm
    · simp only [hc, Bool.toNat_true, Nat.mul_one] at hs1_yc
      exact (decide_eq_true (by omega)).symm
  have hs1_y : ECDSAAdd.regValue y s1.basis = (Y + Tmp) % 2 ^ 256 := by
    cases hc : s1.basis cout
    · simp only [hc, Bool.toNat_false, Nat.mul_zero, Nat.add_zero] at hs1_yc
      rw [← hs1_yc, Nat.mod_eq_of_lt hs1_y_lt]
    · simp only [hc, Bool.toNat_true, Nat.mul_one] at hs1_yc
      have : Y + Tmp = ECDSAAdd.regValue y s1.basis + 2 ^ 256 := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hs1_y_lt]
  have hs1_car0 : ∀ w ∈ carry, s1.basis w = false := fun w hw => by
    have hnot : w ∉ y ++ [cout] := fun hm => by
      have h1 := List.count_pos_iff.mpr hw; have h2 := List.count_pos_iff.mpr hm; have h3 := hcnt w
      simp only [List.count_cons, List.count_append, List.count_nil] at h2 h3; omega
    exact (hfr1 w hnot).trans (hcar0 w hw)
  have hs1_cin0 : s1.basis cin = false := by
    have hnot : cin ∉ y ++ [cout] := fun hm => by
      have h1 := List.count_pos_iff.mpr hm; have h2 := hcnt cin
      simp only [List.count_cons, List.count_append, List.count_nil, beq_self_eq_true, if_true] at h1 h2; omega
    exact (hfr1 cin hnot).trans hcin0
  -- Step 2: `maskedAddConst` on `y.take fw`
  have h2_nd : (cout :: cin :: (((carry.drop fw).take fw) ++ (y.take fw) ++ (carry.take (fw - 1)))).Nodup := by
    have hcar_nd : carry.Nodup := by
      apply List.nodup_iff_count.mpr; intro u; have := hcnt u
      simp only [List.count_cons, List.count_append] at this ⊢; omega
    have hy_nd : y.Nodup := by
      apply List.nodup_iff_count.mpr; intro u; have := hcnt u
      simp only [List.count_cons, List.count_append] at this ⊢; omega
    have hdisj : List.Disjoint ((carry.drop fw).take fw) (carry.take (fw - 1)) := by
      intro q hq1 hq2
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hq1
      obtain ⟨j, hj, heq⟩ := List.mem_iff_getElem.mp hq2
      simp only [List.length_take, List.length_drop, hcar] at hi hj
      simp only [List.getElem_take, List.getElem_drop] at heq
      have hidx := (List.Nodup.getElem_inj_iff hcar_nd).mp heq; omega
    have hyc : List.Disjoint y carry := fun q hqy hqc => by
      have h1 := List.count_pos_iff.mpr hqy; have h2 := List.count_pos_iff.mpr hqc; have h3 := hcnt q
      simp only [List.count_cons, List.count_append] at h3; omega
    have hsub1 : (carry.drop fw).take fw ⊆ carry := fun q hq => List.mem_of_mem_drop (List.mem_of_mem_take hq)
    have hsub2 : carry.take (fw - 1) ⊆ carry := fun q hq => List.mem_of_mem_take hq
    have hsuby : y.take fw ⊆ y := fun q hq => List.mem_of_mem_take hq
    have hrest_nd : (((carry.drop fw).take fw) ++ (y.take fw) ++ (carry.take (fw - 1))).Nodup := by
      rw [List.nodup_append', List.nodup_append']
      refine ⟨⟨hcar_nd.drop.take, hy_nd.take, fun q hqa hqy => hyc (hsuby hqy) (hsub1 hqa)⟩, hcar_nd.take,
        fun q hab hqc => ?_⟩
      rcases List.mem_append.mp hab with hqa | hqy
      · exact hdisj hqa hqc
      · exact hyc (hsuby hqy) (hsub2 hqc)
    have hcc : cout ≠ cin := fun e => by
      subst e; have := hcnt cout
      simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at this; omega
    have hnot_mem (z : Wire) (hz : z = cout ∨ z = cin) :
        z ∉ ((carry.drop fw).take fw) ++ (y.take fw) ++ (carry.take (fw - 1)) := by
      intro hm; simp only [List.mem_append] at hm
      have hpos : 0 < y.count z + carry.count z := by
        rcases hm with (h | h) | h
        · have := List.count_pos_iff.mpr (hsub1 h); omega
        · have := List.count_pos_iff.mpr (hsuby h); omega
        · have := List.count_pos_iff.mpr (hsub2 h); omega
      have h2 := hcnt z
      rcases hz with rfl | rfl <;>
        (simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at h2; omega)
    refine List.nodup_cons.mpr ⟨fun hm => ?_, List.nodup_cons.mpr ⟨hnot_mem cin (Or.inr rfl), hrest_nd⟩⟩
    rcases List.mem_cons.mp hm with rfl | hm'
    · exact hcc rfl
    · exact hnot_mem cout (Or.inl rfl) hm'
  have hc_lt_fw : cNat < 2 ^ ((carry.drop fw).take fw).length := by
    have hlen : ((carry.drop fw).take fw).length = fw := by simp [hcar]; omega
    rw [hlen]
    have h1 : cNat < 2 ^ 34 := by unfold cNat; decide
    have h2 : 2 ^ 34 ≤ 2 ^ fw := Nat.pow_le_pow_right (by decide) hfw_lo
    omega
  have h2_spec := maskedAddConst_spec cout cin ((carry.drop fw).take fw) (y.take fw) (carry.take (fw - 1))
    h2_nd (by simp [hcar, hy]; omega) (by simp [hcar, hy]; omega) cNat hc_lt_fw
    (s1.basis cout) (ECDSAAdd.regValue (y.take fw) s1.basis) s1 m2
    ⟨⟨⟨⟨rfl, (regValue_zero _ _).mpr (fun w hw => hs1_car0 w (List.mem_of_mem_drop (List.mem_of_mem_take hw)))⟩,
      rfl⟩, hs1_cin0⟩, (regValue_zero _ _).mpr (fun w hw => hs1_car0 w (List.mem_of_mem_take hw))⟩
  obtain ⟨hp2, hpost2⟩ := h2_spec
  simp only [ECDSAAdd.Holds.holds] at hpost2
  have h2_wires_sub : ECDSAAdd.wires P2 ⊆
      (cout :: cin :: ((carry.drop fw).take fw ++ y.take fw ++ carry.take (fw - 1))).toFinset := by
    intro w hw
    simp only [P2, maskedAddConst, ECDSAAdd.wires_append, Finset.mem_union] at hw
    have ha := addInPlace_wires ((carry.drop fw).take fw) (y.take fw) (carry.take (fw - 1)) cin
      (by simp [hcar, hy]; omega) (by simp [hcar, hy]; omega)
    rcases hw with (h | h) | h
    · have hm := maskedConstant_wires_subset cout _ cNat h
      simp only [List.mem_toFinset, List.mem_cons, List.mem_append] at hm ⊢; tauto
    · rw [ha] at h
      simp only [List.mem_toFinset, List.mem_cons, List.mem_append] at h ⊢; tauto
    · have hm := maskedConstant_wires_subset cout _ cNat h
      simp only [List.mem_toFinset, List.mem_cons, List.mem_append] at hm ⊢; tauto
  have hs2_y_hi : ECDSAAdd.regValue (y.drop fw) s2.basis = ECDSAAdd.regValue (y.drop fw) s1.basis := by
    apply ECDSAAdd.Arithmetic.regValue_congr; intro w hw
    apply ECDSAAdd.run_preserves_outside P2 m2 s1 w
    intro hmem
    have hsub := List.mem_toFinset.mp (h2_wires_sub hmem)
    simp only [List.mem_cons, List.mem_append] at hsub
    have hy_nd : y.Nodup := by
      apply List.nodup_iff_count.mpr; intro u; have := hcnt u
      simp only [List.count_cons, List.count_append] at this ⊢; omega
    have hdisj_y : w ∉ y.take fw := by
      intro htake
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp htake
      obtain ⟨j, hj, heq⟩ := List.mem_iff_getElem.mp hw
      simp only [List.length_take, List.length_drop, hy] at hi hj
      simp only [List.getElem_take, List.getElem_drop] at heq
      have hidx := (List.Nodup.getElem_inj_iff hy_nd).mp heq; omega
    have hwy : w ∈ y := List.mem_of_mem_drop hw
    have h1 := List.count_pos_iff.mpr hwy; have h3 := hcnt w
    rcases hsub with rfl | rfl | ((h | h) | h)
    · simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at h3; omega
    · simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at h3; omega
    · have := List.count_pos_iff.mpr (List.mem_of_mem_drop (List.mem_of_mem_take h))
      simp only [List.count_cons, List.count_append] at h3; omega
    · exact hdisj_y h
    · have := List.count_pos_iff.mpr (List.mem_of_mem_take h)
      simp only [List.count_cons, List.count_append] at h3; omega
  have htd1 := regValue_take_drop y fw s1.basis (by omega)
  have htd2 := regValue_take_drop y fw s2.basis (by omega)
  have hs2_y : ECDSAAdd.regValue y s2.basis = (Y + Tmp) % ECDSAAdd.p ∧
      decide (ECDSAAdd.regValue y s2.basis / 2 ^ (256 - fk) < Tmp / 2 ^ (256 - fk)) = s1.basis cout := by
    have harith := windowedModAdd_arith_exact hfk hfw_lo (by omega) hTmp_lt hY_lt hgood
    have hy2_split : ECDSAAdd.regValue y s2.basis =
        ECDSAAdd.regValue (y.drop fw) s2.basis * 2 ^ fw + ECDSAAdd.regValue (y.take fw) s2.basis := by
      have h := Nat.div_add_mod (ECDSAAdd.regValue y s2.basis) (2 ^ fw)
      rw [← htd2.1, ← htd2.2, Nat.mul_comm] at h; omega
    rw [hy2_split, hs2_y_hi, htd1.2, hpost2.1.1.2, htd1.1, List.length_take, hy,
      Nat.min_eq_left (by omega), hs1_y, hs1_cout]
    exact harith
  have hs2_car0 : ∀ w ∈ carry, s2.basis w = false := fun w hw => by
    by_cases h1 : w ∈ (carry.drop fw).take fw
    · exact (regValue_zero _ _).mp hpost2.1.1.1.2 w h1
    · by_cases h2 : w ∈ carry.take (fw - 1)
      · exact (regValue_zero _ _).mp hpost2.2 w h2
      · apply (ECDSAAdd.run_preserves_outside P2 m2 s1 w ?_).trans (hs1_car0 w hw)
        intro hmem; have hsub := List.mem_toFinset.mp (h2_wires_sub hmem)
        simp only [List.mem_cons, List.mem_append] at hsub
        have hwc := List.count_pos_iff.mpr hw; have h3 := hcnt w
        rcases hsub with rfl | rfl | ((h | h) | h)
        · simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at h3; omega
        · simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at h3; omega
        · exact h1 h
        · have := List.count_pos_iff.mpr (List.mem_of_mem_take h)
          simp only [List.count_cons, List.count_append] at h3; omega
        · exact h2 h
  -- Step 3: `compareLt none` uncomputes `cout`
  have h3_nd : (cout :: cin :: ((y.drop (256 - fk)) ++ (tmp.drop (256 - fk)) ++ (carry.take fk))).Nodup := by
    apply List.nodup_iff_count.mpr; intro q; have hq := hcnt q
    have hle1 : (y.drop (256 - fk)).count q ≤ y.count q := (List.drop_sublist _ y).count_le q
    have hle2 : (tmp.drop (256 - fk)).count q ≤ tmp.count q := (List.drop_sublist _ tmp).count_le q
    have hle3 : (carry.take fk).count q ≤ carry.count q := (List.take_sublist _ carry).count_le q
    simp only [List.count_cons, List.count_append] at hq ⊢; omega
  obtain ⟨hp3, hfr3, hval3⟩ := compareLt_correct none (y.drop (256 - fk)) (tmp.drop (256 - fk))
    (carry.take fk) cin cout h3_nd (by simp) (by simp [hy, htmp]) (by simp [hcar, hy]; omega)
    s2 m3 hpost2.1.2 (fun w hw => hs2_car0 w (List.mem_of_mem_take hw))
  have hs2_tmp : ECDSAAdd.regValue tmp s2.basis = Tmp := by
    apply ECDSAAdd.Arithmetic.regValue_congr; intro w hw
    have hw_not_p2 : w ∉ ECDSAAdd.wires P2 := fun hmem => by
      have hsub := List.mem_toFinset.mp (h2_wires_sub hmem)
      simp only [List.mem_cons, List.mem_append] at hsub
      have h1 := List.count_pos_iff.mpr hw; have h3 := hcnt w
      rcases hsub with rfl | rfl | ((h | h) | h)
      · simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at h3; omega
      · simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at h3; omega
      · have := List.count_pos_iff.mpr (List.mem_of_mem_drop (List.mem_of_mem_take h))
        simp only [List.count_cons, List.count_append] at h3; omega
      · have := List.count_pos_iff.mpr (List.mem_of_mem_take h)
        simp only [List.count_cons, List.count_append] at h3; omega
      · have := List.count_pos_iff.mpr (List.mem_of_mem_take h)
        simp only [List.count_cons, List.count_append] at h3; omega
    have hw_not_yc : w ∉ y ++ [cout] := fun hm => by
      have h1 := List.count_pos_iff.mpr hw; have h2 := List.count_pos_iff.mpr hm; have h3 := hcnt w
      simp only [List.count_cons, List.count_append, List.count_nil] at h2 h3; omega
    exact (ECDSAAdd.run_preserves_outside P2 m2 s1 w hw_not_p2).trans (hfr1 w hw_not_yc)
  rw [hrun_eq]
  refine ⟨hp3.trans (hp2.trans hp1), ?_, ?_⟩
  · have hy3 : ECDSAAdd.regValue y s3.basis = ECDSAAdd.regValue y s2.basis := by
      apply ECDSAAdd.Arithmetic.regValue_congr; intro w hw
      have hne : w ≠ cout := fun e => by
        subst e; have h1 := List.count_pos_iff.mpr hw; have h2 := hcnt w
        simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at h2; omega
      exact hfr3 w hne
    rw [hy3, hs2_y.1]
  · intro w hwy
    by_cases hwc : w = cout
    · subst hwc
      rw [hval3, (regValue_take_drop y (256 - fk) s2.basis (by omega)).2,
        (regValue_take_drop tmp (256 - fk) s2.basis (by omega)).2, hs2_tmp, hs2_y.2,
        hpost2.1.1.1.1]
      simp [controlValue, hcout0]
    · rw [hfr3 w hwc]
      by_cases hwcin : w = cin
      · subst hwcin; exact hpost2.1.2.trans hcin0.symm
      · by_cases hcar_mem : w ∈ carry
        · exact (hs2_car0 w hcar_mem).trans (hcar0 w hcar_mem).symm
        · have hw_not_p2 : w ∉ ECDSAAdd.wires P2 := fun hmem => by
            have hsub := List.mem_toFinset.mp (h2_wires_sub hmem)
            simp only [List.mem_cons, List.mem_append] at hsub
            rcases hsub with rfl | rfl | ((h | h) | h)
            · exact hwc rfl
            · exact hwcin rfl
            · exact hcar_mem (List.mem_of_mem_drop (List.mem_of_mem_take h))
            · exact hwy (List.mem_of_mem_take h)
            · exact hcar_mem (List.mem_of_mem_take h)
          have hw_not_yc : w ∉ y ++ [cout] := fun hm => by
            simp only [List.mem_append, List.mem_singleton] at hm
            rcases hm with h | h
            · exact hwy h
            · exact hwc h
          exact (ECDSAAdd.run_preserves_outside P2 m2 s1 w hw_not_p2).trans (hfr1 w hw_not_yc)

/-! ## Section 4A. Zero-T Classical 256-bit Mod-`p` Arithmetic (`ClVec`, `clAddModP`, `clChunkTable`, `clDotParity`) -/

/-- An `m`-bit LSB-first classical integer stored in history slots `Fin s`. -/
abbrev ClVec (m s : Nat) := Fin m → Fin s

/-- Lift a `ClVec m s` across a monotonic history extension `s ≤ e`. -/
def castVec {m s e : Nat} (hle : s ≤ e) (v : ClVec m s) : ClVec m e :=
  fun i => Fin.castLE hle (v i)

/-- Unsigned integer value of an `m`-bit `ClVec` under history `h`. -/
def clVecVal : {m s : Nat} → ClVec m s → (Fin s → Bool) → Nat
  | 0, _, _, _ => 0
  | _ + 1, _, v, h => (h (v 0)).toNat + 2 * clVecVal (fun i => v i.succ) h

theorem clVecVal_congr {m s : Nat} (u v : ClVec m s) (h1 h2 : Fin s → Bool)
    (heq : ∀ i : Fin m, h1 (u i) = h2 (v i)) :
    clVecVal u h1 = clVecVal v h2 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [clVecVal]
    rw [heq 0, ih (fun i => u i.succ) (fun i => v i.succ) (fun i => heq i.succ)]

theorem clVecVal_congr_end {m s₁ s₂ : Nat} (u : ClVec m s₁) (v : ClVec m s₂)
    (h1 : Fin s₁ → Bool) (h2 : Fin s₂ → Bool)
    (heq : ∀ i : Fin m, h1 (u i) = h2 (v i)) :
    clVecVal u h1 = clVecVal v h2 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [clVecVal]
    rw [heq 0, ih (fun i => u i.succ) (fun i => v i.succ) (fun i => heq i.succ)]

theorem clVecVal_castVec {m s e : Nat} (hle : s ≤ e) (v : ClVec m s)
    (h1 : Fin s → Bool) (h2 : Fin e → Bool)
    (hpres : ∀ i : Fin s, h2 (Fin.castLE hle i) = h1 i) :
    clVecVal (castVec hle v) h2 = clVecVal v h1 :=
  clVecVal_congr_end (castVec hle v) v h2 h1 (fun i => hpres (v i))

theorem clVecVal_lt {m s : Nat} (v : ClVec m s) (h : Fin s → Bool) :
    clVecVal v h < 2 ^ m := by
  induction m with
  | zero => simp [clVecVal]
  | succ m ih =>
    have h1 := ih (fun i => v i.succ)
    simp only [clVecVal, pow_succ']
    cases h (v 0) <;> simp <;> omega

theorem straight_append_gateSlots {n s m e : Nat} (p : Straight n s m) (q : Straight n m e) :
    (p.append q).gateSlots = p.gateSlots + q.gateSlots := by
  induction p with
  | done => simp [Straight.append, Straight.gateSlots]
  | gate g p ih => simp [Straight.append, Straight.gateSlots, ih q]; omega
  | recordGate i v g p ih => simp [Straight.append, Straight.gateSlots, ih q]; omega
  | measure w p ih => exact ih q

/-- Cast endpoint of a `Straight` program along an arithmetic equality `e₁ = e₂`. -/
def castStraight {n s e₁ e₂ : Nat} (heq : e₁ = e₂) (p : Straight n s e₁) : Straight n s e₂ := by
  subst heq; exact p

/-- Existential `Prop`-level specification for a zero-T classical history-extension program.
    Keeping `eval` inside `Prop` prevents the kernel and elaborator from ever unfolding
    `256`-bit compositions when checking specs. -/
structure ClSpec {n s e : Nat} (cl0 cl1 : Wire) (p : Straight n s e)
    (P : (Fin s → Bool) → (Fin e → Bool) → Prop) : Prop where
  hle : s ≤ e
  slots : p.gateSlots ≤ 6 * (e - s)
  exists_eval : ∃ eval : (Fin s → Bool) → (Fin e → Bool),
    ClSound cl0 cl1 p eval ∧ (∀ h i, eval h (Fin.castLE hle i) = h i) ∧ ∀ h, P h (eval h)

theorem ClOp.toSpec {n s e : Nat} {cl0 cl1 : Wire} (a : ClOp n cl0 cl1 s e)
    (hslots : a.prog.gateSlots ≤ 6 * (e - s)) :
    ClSpec cl0 cl1 a.prog (fun h h' => h' = a.eval h) :=
  ⟨a.hle, hslots, a.eval, a.sound, a.pres, fun _ => rfl⟩

theorem ClSpec.weaken {n s e : Nat} {cl0 cl1 : Wire} {p : Straight n s e}
    {P Q : (Fin s → Bool) → (Fin e → Bool) → Prop}
    (hs : ClSpec cl0 cl1 p P)
    (himp : ∀ h h', (∀ i : Fin s, h' (Fin.castLE hs.hle i) = h i) → P h h' → Q h h') :
    ClSpec cl0 cl1 p Q := by
  obtain ⟨ev, hsd, hpr, hP⟩ := hs.exists_eval
  exact ⟨hs.hle, hs.slots, ev, hsd, hpr, fun h => himp h (ev h) (hpr h) (hP h)⟩

theorem ClSpec.seq {n s m e : Nat} {cl0 cl1 : Wire}
    {p : Straight n s m} {q : Straight n m e}
    {P : (Fin s → Bool) → (Fin m → Bool) → Prop}
    {Q : (Fin m → Bool) → (Fin e → Bool) → Prop}
    (hp : ClSpec cl0 cl1 p P) (hq : ClSpec cl0 cl1 q Q) :
    ClSpec cl0 cl1 (p.append q) (fun h h2 => ∃ h1 : Fin m → Bool,
      (∀ i : Fin s, h1 (Fin.castLE hp.hle i) = h i) ∧
      (∀ j : Fin m, h2 (Fin.castLE hq.hle j) = h1 j) ∧
      P h h1 ∧ Q h1 h2) := by
  obtain ⟨ev1, hsd1, hpr1, hP1⟩ := hp.exists_eval
  obtain ⟨ev2, hsd2, hpr2, hQ2⟩ := hq.exists_eval
  let a : ClOp n cl0 cl1 s m := ⟨hp.hle, p, ev1, hpr1, hsd1⟩
  let b : ClOp n cl0 cl1 m e := ⟨hq.hle, q, ev2, hpr2, hsd2⟩
  let ab := a.seq b
  have hslots : (p.append q).gateSlots ≤ 6 * (e - s) := by
    rw [straight_append_gateSlots]; have := hp.hle; have := hq.hle; have := hp.slots; have := hq.slots; omega
  exact ⟨ab.hle, hslots, ab.eval, ab.sound, ab.pres,
    fun h => ⟨ev1 h, hpr1 h, hpr2 (ev1 h), hP1 h, hQ2 (ev1 h)⟩⟩

theorem ClSpec.castEnd {n s e₁ e₂ : Nat} {cl0 cl1 : Wire} {p : Straight n s e₁}
    {P : (Fin s → Bool) → (Fin e₁ → Bool) → Prop} (heq : e₁ = e₂)
    (hs : ClSpec cl0 cl1 p P) :
    ClSpec cl0 cl1 (castStraight heq p) (fun h h' => P h (fun i => h' (Fin.cast heq i))) := by
  subst heq; exact hs

theorem ClSpec.seqCast {n s m e e' : Nat} {cl0 cl1 : Wire}
    {p : Straight n s m} {q : Straight n m e}
    {P : (Fin s → Bool) → (Fin m → Bool) → Prop}
    {Q : (Fin m → Bool) → (Fin e → Bool) → Prop}
    (heq : e = e') (hp : ClSpec cl0 cl1 p P) (hq : ClSpec cl0 cl1 q Q) :
    ClSpec cl0 cl1 (castStraight heq (p.append q)) (fun h h2 => ∃ h1 : Fin m → Bool,
      (∀ i : Fin s, h1 (Fin.castLE hp.hle i) = h i) ∧
      (∀ j : Fin m, h2 (Fin.cast heq (Fin.castLE hq.hle j)) = h1 j) ∧
      P h h1 ∧ Q h1 (fun j => h2 (Fin.cast heq j))) :=
  (hp.seq hq).castEnd heq

/-! ### Pure `Straight` classical primitive wrappers + `ClSpec` theorems -/

def clNopP {n : Nat} (s : Nat) : Straight n s s := .done

def clConstP {n : Nat} (cl0 : Wire) (s : Nat) (b : Bool) : Straight n s (s + 1) :=
  if b then .gate (.literal (.X cl0)) (zMeasureBit cl0 s) else zMeasureBit cl0 s

def clNotP {n : Nat} (cl0 : Wire) (s : Nat) (i : Fin s) : Straight n s (s + 1) :=
  .gate (.literal (.X cl0)) (.recordGate i true (.X cl0) (zMeasureBit cl0 s))

def clXorP {n : Nat} (cl0 : Wire) (s : Nat) (i j : Fin s) : Straight n s (s + 1) :=
  .recordGate i true (.X cl0) (.recordGate j true (.X cl0) (zMeasureBit cl0 s))

def clAndP {n : Nat} (cl0 cl1 : Wire) (s : Nat) (i j : Fin s) : Straight n s (s + 1) :=
  .recordGate i true (.X cl0)
    (.recordGate j true (.CX cl0 cl1)
      (.recordGate i true (.X cl0) (zMeasureBit cl1 s)))

theorem clNopP_spec {n : Nat} (cl0 cl1 : Wire) (s : Nat) :
    ClSpec cl0 cl1 (clNopP (n := n) s) (fun h h' => h' = h) :=
  (clNop (n := n) cl0 cl1 s).toSpec (by simp [clNop, Straight.gateSlots])

theorem clConstP_spec {n : Nat} (cl0 cl1 : Wire) (s : Nat) (b : Bool) :
    ClSpec cl0 cl1 (clConstP (n := n) cl0 s b) (fun _ h' => h' ⟨s, by omega⟩ = b) := by
  have hs : (clConst (n := n) cl0 cl1 s b).prog.gateSlots ≤ 6 * (s + 1 - s) := by
    cases b <;> simp [clConst, zMeasureBit, Straight.gateSlots]
  exact ((clConst (n := n) cl0 cl1 s b).toSpec hs).weaken (fun h h' _ heq => by
    rw [heq]; exact lastCases_mk_eq b h)

theorem clNotP_spec {n : Nat} (cl0 cl1 : Wire) (s : Nat) (i : Fin s) :
    ClSpec cl0 cl1 (clNotP (n := n) cl0 s i) (fun h h' => h' ⟨s, by omega⟩ = !h i) := by
  have hs : (clNot (n := n) cl0 cl1 s i).prog.gateSlots ≤ 6 * (s + 1 - s) := by
    simp [clNot, zMeasureBit, Straight.gateSlots]
  exact ((clNot (n := n) cl0 cl1 s i).toSpec hs).weaken (fun h h' _ heq => by
    rw [heq]; exact lastCases_mk_eq (!h i) h)

theorem clXorP_spec {n : Nat} (cl0 cl1 : Wire) (s : Nat) (i j : Fin s) :
    ClSpec cl0 cl1 (clXorP (n := n) cl0 s i j) (fun h h' => h' ⟨s, by omega⟩ = (h i ^^ h j)) := by
  have hs : (clXor (n := n) cl0 cl1 s i j).prog.gateSlots ≤ 6 * (s + 1 - s) := by
    simp [clXor, zMeasureBit, Straight.gateSlots]
  exact ((clXor (n := n) cl0 cl1 s i j).toSpec hs).weaken (fun h h' _ heq => by
    rw [heq]; exact lastCases_mk_eq (h i ^^ h j) h)

theorem clAndP_spec {n : Nat} (cl0 cl1 : Wire) (hne : cl0 ≠ cl1) (s : Nat) (i j : Fin s) :
    ClSpec cl0 cl1 (clAndP (n := n) cl0 cl1 s i j) (fun h h' => h' ⟨s, by omega⟩ = (h i && h j)) := by
  have hs : (clAnd (n := n) cl0 cl1 hne s i j).prog.gateSlots ≤ 6 * (s + 1 - s) := by
    simp [clAnd, zMeasureBit, Straight.gateSlots]
  exact ((clAnd (n := n) cl0 cl1 hne s i j).toSpec hs).weaken (fun h h' _ heq => by
    rw [heq]; exact lastCases_mk_eq (h i && h j) h)

/-- Classical OR `h i || h j` (`e = s + 3`, result at `s + 2`, `0` T-model). -/
def clOrP {n : Nat} (cl0 cl1 : Wire) (s : Nat) (i j : Fin s) : Straight n s (s + 3) :=
  ((clXorP cl0 s i j).append
    (clAndP cl0 cl1 (s + 1) (Fin.castLE (by omega) i) (Fin.castLE (by omega) j))).append
    (clXorP cl0 (s + 2) ⟨s, by omega⟩ ⟨s + 1, by omega⟩)

theorem clOrP_spec {n : Nat} (cl0 cl1 : Wire) (hne : cl0 ≠ cl1) (s : Nat) (i j : Fin s) :
    ClSpec cl0 cl1 (clOrP (n := n) cl0 cl1 s i j) (fun h h' => h' ⟨s + 2, by omega⟩ = (h i || h j)) := by
  refine (((clXorP_spec cl0 cl1 s i j).seq
    (clAndP_spec cl0 cl1 hne (s + 1) (Fin.castLE (by omega) i) (Fin.castLE (by omega) j))).seq
    (clXorP_spec cl0 cl1 (s + 2) ⟨s, by omega⟩ ⟨s + 1, by omega⟩)).weaken ?_
  intro h h3 _ ⟨h2, _, hp23, ⟨h1, hp01, hp12, hx1, ha2⟩, hx3⟩
  have h2s : h2 ⟨s, by omega⟩ = (h i ^^ h j) := (hp12 ⟨s, by omega⟩).trans hx1
  have h1i : h1 (Fin.castLE (by omega) i) = h i := hp01 i
  have h1j : h1 (Fin.castLE (by omega) j) = h j := hp01 j
  rw [hx3, h2s, ha2, h1i, h1j]
  cases h i <;> cases h j <;> rfl

/-- Classical 2:1 mux `if h sel then h a else h b` (`e = s + 3`, result at `s + 2`, `0` T-model). -/
def clMuxP {n : Nat} (cl0 cl1 : Wire) (s : Nat) (sel a b : Fin s) : Straight n s (s + 3) :=
  ((clXorP cl0 s a b).append
    (clAndP cl0 cl1 (s + 1) (Fin.castLE (by omega) sel) ⟨s, by omega⟩)).append
    (clXorP cl0 (s + 2) (Fin.castLE (by omega) b) ⟨s + 1, by omega⟩)

theorem clMuxP_spec {n : Nat} (cl0 cl1 : Wire) (hne : cl0 ≠ cl1) (s : Nat) (sel a b : Fin s) :
    ClSpec cl0 cl1 (clMuxP (n := n) cl0 cl1 s sel a b)
      (fun h h' => h' ⟨s + 2, by omega⟩ = (if h sel then h a else h b)) := by
  refine (((clXorP_spec cl0 cl1 s a b).seq
    (clAndP_spec cl0 cl1 hne (s + 1) (Fin.castLE (by omega) sel) ⟨s, by omega⟩)).seq
    (clXorP_spec cl0 cl1 (s + 2) (Fin.castLE (by omega) b) ⟨s + 1, by omega⟩)).weaken ?_
  intro h h3 _ ⟨h2, _, _, ⟨h1, hp01, hp12, hx1, ha2⟩, hx3⟩
  have h2b : h2 (Fin.castLE (by omega) b) = h b :=
    (hp12 (Fin.castLE (by omega) b)).trans (hp01 b)
  rw [hx3, h2b, ha2, hp01 sel, hx1]
  cases h sel <;> cases h a <;> cases h b <;> rfl

/-- Classical 1-bit full adder (`e = s + 5`, sum at `s + 1`, cout at `s + 4`, `0` T-model). -/
def clFullAdderP {n : Nat} (cl0 cl1 : Wire) (s : Nat) (a b cin : Fin s) : Straight n s (s + 5) :=
  ((((clXorP cl0 s a b).append
    (clXorP cl0 (s + 1) ⟨s, by omega⟩ (Fin.castLE (by omega) cin))).append
    (clAndP cl0 cl1 (s + 2) (Fin.castLE (by omega) a) (Fin.castLE (by omega) b))).append
    (clAndP cl0 cl1 (s + 3) ⟨s, by omega⟩ (Fin.castLE (by omega) cin))).append
    (clXorP cl0 (s + 4) ⟨s + 2, by omega⟩ ⟨s + 3, by omega⟩)

theorem clFullAdderP_spec {n : Nat} (cl0 cl1 : Wire) (hne : cl0 ≠ cl1) (s : Nat) (a b cin : Fin s) :
    ClSpec cl0 cl1 (clFullAdderP (n := n) cl0 cl1 s a b cin) (fun h h' =>
      (h' ⟨s + 1, by omega⟩).toNat + 2 * (h' ⟨s + 4, by omega⟩).toNat =
        (h a).toNat + (h b).toNat + (h cin).toNat) := by
  refine (((((clXorP_spec cl0 cl1 s a b).seq
    (clXorP_spec cl0 cl1 (s + 1) ⟨s, by omega⟩ (Fin.castLE (by omega) cin))).seq
    (clAndP_spec cl0 cl1 hne (s + 2) (Fin.castLE (by omega) a) (Fin.castLE (by omega) b))).seq
    (clAndP_spec cl0 cl1 hne (s + 3) ⟨s, by omega⟩ (Fin.castLE (by omega) cin))).seq
    (clXorP_spec cl0 cl1 (s + 4) ⟨s + 2, by omega⟩ ⟨s + 3, by omega⟩)).weaken ?_
  intro h h5 _ ⟨h4, _, hp45, ⟨h3, _, hp34, ⟨h2, _, hp23, ⟨h1, hp01, hp12, hx1, hx2⟩, ha3⟩, ha4⟩, hx5⟩
  have h5_1 : h5 ⟨s + 1, by omega⟩ = (h a ^^ h b ^^ h cin) := by
    have p : h5 ⟨s + 1, by omega⟩ = h2 ⟨s + 1, by omega⟩ :=
      (hp45 ⟨s + 1, by omega⟩).trans ((hp34 ⟨s + 1, by omega⟩).trans (hp23 ⟨s + 1, by omega⟩))
    rw [p, hx2, hx1, hp01 cin]
  have h3_s : h3 ⟨s, by omega⟩ = (h a ^^ h b) :=
    ((hp23 ⟨s, by omega⟩).trans (hp12 ⟨s, by omega⟩)).trans hx1
  have h2_a : h2 (Fin.castLE (by omega) a) = h a := (hp12 (Fin.castLE (by omega) a)).trans (hp01 a)
  have h2_b : h2 (Fin.castLE (by omega) b) = h b := (hp12 (Fin.castLE (by omega) b)).trans (hp01 b)
  have h3_c : h3 (Fin.castLE (by omega) cin) = h cin :=
    (hp23 (Fin.castLE (by omega) cin)).trans ((hp12 (Fin.castLE (by omega) cin)).trans (hp01 cin))
  have h4_2 : h4 ⟨s + 2, by omega⟩ = (h a && h b) := by
    have p34 : h4 ⟨s + 2, by omega⟩ = h3 ⟨s + 2, by omega⟩ := hp34 ⟨s + 2, by omega⟩
    rw [p34, ha3, h2_a, h2_b]
  have h4_3 : h4 ⟨s + 3, by omega⟩ = ((h a ^^ h b) && h cin) := by
    rw [ha4, h3_s, h3_c]
  rw [h5_1, hx5, h4_2, h4_3]
  cases h a <;> cases h b <;> cases h cin <;> rfl

/-- History slot vector `s + off + i * stride`. -/
def slotVec (m s off stride e : Nat) (hbound : ∀ i : Fin m, s + off + i.val * stride < e) : ClVec m e :=
  fun i => ⟨s + off + i.val * stride, hbound i⟩

/-- Emit an `m`-bit constant integer `K` into history slots `s .. s + m - 1` (`0` T-model). -/
def clConstVecP {n : Nat} (cl0 : Wire) : (m s : Nat) → (K : Nat) → Straight n s (s + m)
  | 0, s, _ => clNopP s
  | m + 1, s, K =>
    castStraight (by omega) ((clConstP cl0 s (K % 2 == 1)).append (clConstVecP cl0 m (s + 1) (K / 2)))

theorem clConstVecP_spec {n : Nat} (cl0 cl1 : Wire) (m : Nat) :
    ∀ (s K : Nat),
      ClSpec cl0 cl1 (clConstVecP (n := n) cl0 m s K) (fun _ h' =>
        clVecVal (slotVec m s 0 1 (s + m) (fun i => by omega)) h' = K % 2 ^ m) := by
  induction m with
  | zero =>
    intro s K
    exact (clNopP_spec cl0 cl1 s).weaken (fun _ _ _ _ => by simp [clVecVal, Nat.mod_one])
  | succ m ih =>
    intro s K
    refine (ClSpec.seqCast (by omega) (clConstP_spec cl0 cl1 s (K % 2 == 1))
      (ih (s + 1) (K / 2))).weaken ?_
    intro h h' _ ⟨h1, _, hp1, hb0, hrest⟩
    have hv : clVecVal (slotVec (m + 1) s 0 1 (s + (m + 1)) (fun i => by omega)) h' =
        (h' ⟨s, by omega⟩).toNat +
          2 * clVecVal (slotVec m (s + 1) 0 1 (s + 1 + m) (fun i => by omega)) (fun j => h' (Fin.cast (by omega) j)) := by
      simp only [clVecVal]
      congr 1
      congr 1
      apply clVecVal_congr_end; intro i
      exact congrArg h' (Fin.ext (by simp [slotVec]; omega))
    have hbit0 : h' ⟨s, by omega⟩ = (K % 2 == 1) := by
      have p : h' ⟨s, by omega⟩ = h1 ⟨s, by omega⟩ := hp1 ⟨s, by omega⟩
      exact p.trans hb0
    rw [hv, hbit0, hrest]
    have hmod : ((K % 2 == 1) : Bool).toNat = K % 2 := by
      rcases Nat.mod_two_eq_zero_or_one K with h0' | h1'
      · simp [h0']
      · simp [h1']
    rw [hmod, pow_succ']
    have hmod2 : K % (2 * 2 ^ m) = K % 2 + 2 * ((K / 2) % 2 ^ m) := by
      have h1' := Nat.div_add_mod (K % (2 * 2 ^ m)) 2
      rw [Nat.mod_mul_right_div_self, Nat.mod_mul_right_mod] at h1'
      omega
    omega

/-- Classical `m`-bit ripple adder (`e = s + 5 * m`, sum at `slotVec m s 1 5`, cout at `clAddCoutIdx`). -/
def clAddVecP {n : Nat} (cl0 cl1 : Wire) :
    (m s : Nat) → ClVec m s → ClVec m s → Fin s → Straight n s (s + 5 * m)
  | 0, s, _, _, _ => castStraight (by omega) (clNopP s)
  | m + 1, s, a, b, cin =>
    castStraight (by omega)
      ((clFullAdderP cl0 cl1 s (a 0) (b 0) cin).append
        (clAddVecP cl0 cl1 m (s + 5)
          (fun i => Fin.castLE (by omega) (a i.succ))
          (fun i => Fin.castLE (by omega) (b i.succ))
          ⟨s + 4, by omega⟩))

def clAddCoutIdx (m s : Nat) (cin : Fin s) : Fin (s + 5 * m) :=
  if h : m = 0 then Fin.castLE (by omega) cin else ⟨s + 5 * m - 1, by omega⟩

theorem clAddVecP_spec {n : Nat} (cl0 cl1 : Wire) (hne : cl0 ≠ cl1) (m : Nat) :
    ∀ (s : Nat) (a b : ClVec m s) (cin : Fin s),
      ClSpec cl0 cl1 (clAddVecP (n := n) cl0 cl1 m s a b cin) (fun h h' =>
        clVecVal (slotVec m s 1 5 (s + 5 * m) (fun i => by omega)) h' +
          2 ^ m * (h' (clAddCoutIdx m s cin)).toNat =
        clVecVal a h + clVecVal b h + (h cin).toNat) := by
  induction m with
  | zero =>
    intro s a b cin
    exact (ClSpec.castEnd (by omega) (clNopP_spec cl0 cl1 s)).weaken (fun h h' _ heq => by
      have h1 : h' (clAddCoutIdx 0 s cin) = h cin := by
        have := congrFun heq cin; simpa [clAddCoutIdx] using this
      simp [clVecVal, h1])
  | succ m ih =>
    intro s a b cin
    refine (ClSpec.seqCast (by omega)
      (clFullAdderP_spec cl0 cl1 hne s (a 0) (b 0) cin)
      (ih (s + 5) (fun i => Fin.castLE (by omega) (a i.succ))
        (fun i => Fin.castLE (by omega) (b i.succ)) ⟨s + 4, by omega⟩)).weaken ?_
    intro h h' _ ⟨h1, hp01, hp12, hfa, hrest⟩
    have hv : clVecVal (slotVec (m + 1) s 1 5 (s + 5 * (m + 1)) (fun i => by omega)) h' =
        (h1 ⟨s + 1, by omega⟩).toNat +
          2 * clVecVal (slotVec m (s + 5) 1 5 (s + 5 + 5 * m) (fun i => by omega))
            (fun j => h' (Fin.cast (by omega) j)) := by
      simp only [clVecVal]
      congr 1
      · congr 1
        have p : h' ⟨s + 1, by omega⟩ = h1 ⟨s + 1, by omega⟩ := hp12 ⟨s + 1, by omega⟩
        have h0 : slotVec (m + 1) s 1 5 (s + 5 * (m + 1)) (fun i => by omega) 0 = ⟨s + 1, by omega⟩ :=
          Fin.ext (by simp [slotVec])
        rw [h0]; exact p
      · congr 1
        apply clVecVal_congr_end; intro i
        exact congrArg h' (Fin.ext (by simp [slotVec]; omega))
    have hcout : h' (clAddCoutIdx (m + 1) s cin) =
        (fun j => h' (Fin.cast (show s + 5 + 5 * m = s + 5 * (m + 1) by omega) j))
          (clAddCoutIdx m (s + 5) ⟨s + 4, by omega⟩) := by
      apply congrArg h'; apply Fin.ext
      cases m with
      | zero => simp [clAddCoutIdx]
      | succ m' => simp [clAddCoutIdx]; omega
    have ha' : clVecVal (fun i : Fin m => Fin.castLE (show s ≤ s + 5 by omega) (a i.succ)) h1 =
        clVecVal (fun i => a i.succ) h :=
      clVecVal_castVec (show s ≤ s + 5 by omega) (fun i => a i.succ) h h1 hp01
    have hb' : clVecVal (fun i : Fin m => Fin.castLE (show s ≤ s + 5 by omega) (b i.succ)) h1 =
        clVecVal (fun i => b i.succ) h :=
      clVecVal_castVec (show s ≤ s + 5 by omega) (fun i => b i.succ) h h1 hp01
    rw [hv, hcout]
    rw [ha', hb'] at hrest
    simp only [clVecVal, pow_succ', Nat.mul_assoc]
    have hmul : (h1 ⟨s + 1, by omega⟩).toNat +
        2 * clVecVal (slotVec m (s + 5) 1 5 (s + 5 + 5 * m) (fun i => by omega))
          (fun j => h' (Fin.cast (by omega) j)) +
        2 * (2 ^ m * (h' (Fin.cast (show s + 5 + 5 * m = s + 5 * (m + 1) by omega)
          (clAddCoutIdx m (s + 5) ⟨s + 4, by omega⟩))).toNat) =
        (h1 ⟨s + 1, by omega⟩).toNat +
        2 * (clVecVal (fun i => a i.succ) h + clVecVal (fun i => b i.succ) h + (h1 ⟨s + 4, by omega⟩).toNat) := by
      have h' := congrArg (fun x => (h1 ⟨s + 1, by omega⟩).toNat + 2 * x) hrest
      simpa [Nat.mul_add, Nat.add_assoc] using h'
    omega

/-- Classical bitwise `not` on an `m`-bit `ClVec` (`e = s + m`, `0` T-model). -/
def clNotVecP {n : Nat} (cl0 : Wire) : (m s : Nat) → ClVec m s → Straight n s (s + m)
  | 0, s, _ => clNopP s
  | m + 1, s, v =>
    castStraight (by omega)
      ((clNotP cl0 s (v 0)).append (clNotVecP cl0 m (s + 1) (fun i => Fin.castLE (by omega) (v i.succ))))

theorem clNotVecP_spec {n : Nat} (cl0 cl1 : Wire) (m : Nat) :
    ∀ (s : Nat) (v : ClVec m s),
      ClSpec cl0 cl1 (clNotVecP (n := n) cl0 m s v) (fun h h' =>
        clVecVal (slotVec m s 0 1 (s + m) (fun i => by omega)) h' + clVecVal v h = 2 ^ m - 1) := by
  induction m with
  | zero =>
    intro s v
    exact (clNopP_spec cl0 cl1 s).weaken (fun _ _ _ _ => by simp [clVecVal])
  | succ m ih =>
    intro s v
    refine (ClSpec.seqCast (by omega) (clNotP_spec cl0 cl1 s (v 0))
      (ih (s + 1) (fun i => Fin.castLE (by omega) (v i.succ)))).weaken ?_
    intro h h' _ ⟨h1, hp01, hp12, hnot0, hrest⟩
    have hv : clVecVal (slotVec (m + 1) s 0 1 (s + (m + 1)) (fun i => by omega)) h' =
        (!h (v 0)).toNat +
          2 * clVecVal (slotVec m (s + 1) 0 1 (s + 1 + m) (fun i => by omega))
            (fun j => h' (Fin.cast (by omega) j)) := by
      simp only [clVecVal]
      congr 1
      · congr 1
        have p : h' ⟨s, by omega⟩ = h1 ⟨s, by omega⟩ := hp12 ⟨s, by omega⟩
        have h0 : slotVec (m + 1) s 0 1 (s + (m + 1)) (fun i => by omega) 0 = ⟨s, by omega⟩ :=
          Fin.ext (by simp [slotVec])
        rw [h0]; exact p.trans hnot0
      · congr 1
        apply clVecVal_congr_end; intro i
        exact congrArg h' (Fin.ext (by simp [slotVec]; omega))
    have hv' : clVecVal (fun i : Fin m => Fin.castLE (show s ≤ s + 1 by omega) (v i.succ)) h1 =
        clVecVal (fun i => v i.succ) h :=
      clVecVal_castVec (show s ≤ s + 1 by omega) (fun i => v i.succ) h h1 hp01
    rw [hv'] at hrest
    have hpow : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    rw [hv]
    simp only [clVecVal, pow_succ']
    cases hb0 : h (v 0) <;> simp only [hb0, Bool.not_false, Bool.not_true, Bool.toNat_true, Bool.toNat_false] <;> omega

/-- Classical bitwise mux `if h sel then a else b` (`e = s + 3 * m`, result at `slotVec m s 2 3`). -/
def clMuxVecP {n : Nat} (cl0 cl1 : Wire) :
    (m s : Nat) → Fin s → ClVec m s → ClVec m s → Straight n s (s + 3 * m)
  | 0, s, _, _, _ => castStraight (by omega) (clNopP s)
  | m + 1, s, sel, a, b =>
    castStraight (by omega)
      ((clMuxP cl0 cl1 s sel (a 0) (b 0)).append
        (clMuxVecP cl0 cl1 m (s + 3)
          (Fin.castLE (by omega) sel)
          (fun i => Fin.castLE (by omega) (a i.succ))
          (fun i => Fin.castLE (by omega) (b i.succ))))

theorem clMuxVecP_spec {n : Nat} (cl0 cl1 : Wire) (hne : cl0 ≠ cl1) (m : Nat) :
    ∀ (s : Nat) (sel : Fin s) (a b : ClVec m s),
      ClSpec cl0 cl1 (clMuxVecP (n := n) cl0 cl1 m s sel a b) (fun h h' =>
        clVecVal (slotVec m s 2 3 (s + 3 * m) (fun i => by omega)) h' =
          if h sel then clVecVal a h else clVecVal b h) := by
  induction m with
  | zero =>
    intro s sel a b
    exact (ClSpec.castEnd (by omega) (clNopP_spec cl0 cl1 s)).weaken (fun _ _ _ _ => by simp [clVecVal])
  | succ m ih =>
    intro s sel a b
    refine (ClSpec.seqCast (by omega) (clMuxP_spec cl0 cl1 hne s sel (a 0) (b 0))
      (ih (s + 3) (Fin.castLE (by omega) sel)
        (fun i => Fin.castLE (by omega) (a i.succ))
        (fun i => Fin.castLE (by omega) (b i.succ)))).weaken ?_
    intro h h' _ ⟨h1, hp01, hp12, hmux0, hrest⟩
    have hv : clVecVal (slotVec (m + 1) s 2 3 (s + 3 * (m + 1)) (fun i => by omega)) h' =
        (if h sel then h (a 0) else h (b 0)).toNat +
          2 * clVecVal (slotVec m (s + 3) 2 3 (s + 3 + 3 * m) (fun i => by omega))
            (fun j => h' (Fin.cast (by omega) j)) := by
      simp only [clVecVal]
      congr 1
      · congr 1
        have p : h' ⟨s + 2, by omega⟩ = h1 ⟨s + 2, by omega⟩ := hp12 ⟨s + 2, by omega⟩
        have h0 : slotVec (m + 1) s 2 3 (s + 3 * (m + 1)) (fun i => by omega) 0 = ⟨s + 2, by omega⟩ :=
          Fin.ext (by simp [slotVec])
        rw [h0]; exact p.trans hmux0
      · congr 1
        apply clVecVal_congr_end; intro i
        exact congrArg h' (Fin.ext (by simp [slotVec]; omega))
    have ha' : clVecVal (fun i : Fin m => Fin.castLE (show s ≤ s + 3 by omega) (a i.succ)) h1 =
        clVecVal (fun i => a i.succ) h :=
      clVecVal_castVec (show s ≤ s + 3 by omega) (fun i => a i.succ) h h1 hp01
    have hb' : clVecVal (fun i : Fin m => Fin.castLE (show s ≤ s + 3 by omega) (b i.succ)) h1 =
        clVecVal (fun i => b i.succ) h :=
      clVecVal_castVec (show s ≤ s + 3 by omega) (fun i => b i.succ) h h1 hp01
    rw [hv, hrest, hp01 sel, ha', hb']
    simp only [clVecVal]
    cases h sel <;> rfl

/-- Generic `m`-bit modular addition `(a + b) % pMod` for `pMod + cMod = 2 ^ m` (`e = s + 5 + 14 * m`). -/
def clAddModPGen {n : Nat} (cl0 cl1 : Wire) (m cMod s : Nat) (a b : ClVec m s) :
    Straight n s (s + 5 + 14 * m) :=
  let p1 : Straight n s (s + 1 + 5 * m) :=
    (clConstP cl0 s false).append
      (clAddVecP cl0 cl1 m (s + 1) (castVec (by omega) a) (castVec (by omega) b) ⟨s, by omega⟩)
  let p2 : Straight n s (s + 1 + 6 * m) :=
    castStraight (by omega) (p1.append (clConstVecP cl0 m (s + 1 + 5 * m) cMod))
  let p3 : Straight n s (s + 2 + 6 * m) :=
    castStraight (by omega) (p2.append (clConstP cl0 (s + 1 + 6 * m) false))
  let sum1 : ClVec m (s + 2 + 6 * m) := slotVec m (s + 1) 1 5 (s + 2 + 6 * m) (fun i => by omega)
  let cVec : ClVec m (s + 2 + 6 * m) := slotVec m (s + 1 + 5 * m) 0 1 (s + 2 + 6 * m) (fun i => by omega)
  let p4 : Straight n s (s + 2 + 11 * m) :=
    castStraight (by omega) (p3.append (clAddVecP cl0 cl1 m (s + 2 + 6 * m) sum1 cVec ⟨s + 1 + 6 * m, by omega⟩))
  let p5 : Straight n s (s + 5 + 11 * m) :=
    castStraight (by omega) (p4.append (clOrP cl0 cl1 (s + 2 + 11 * m) ⟨s + 5 * m, by omega⟩ ⟨s + 1 + 11 * m, by omega⟩))
  let diff2 : ClVec m (s + 5 + 11 * m) := slotVec m (s + 2 + 6 * m) 1 5 (s + 5 + 11 * m) (fun i => by omega)
  let sum1' : ClVec m (s + 5 + 11 * m) := slotVec m (s + 1) 1 5 (s + 5 + 11 * m) (fun i => by omega)
  castStraight (by omega) (p5.append (clMuxVecP cl0 cl1 m (s + 5 + 11 * m) ⟨s + 4 + 11 * m, by omega⟩ diff2 sum1'))

def clAddModOut (m s : Nat) : ClVec m (s + 5 + 14 * m) :=
  slotVec m (s + 5 + 11 * m) 2 3 (s + 5 + 14 * m) (fun i => by omega)

theorem clAddModPGen_spec {n : Nat} (cl0 cl1 : Wire) (hne : cl0 ≠ cl1) (m : Nat) (hm : 1 ≤ m)
    (pMod cMod : Nat) (hp_pos : 0 < pMod) (hpc : pMod + cMod = 2 ^ m)
    (s : Nat) (a b : ClVec m s) :
    ClSpec cl0 cl1 (clAddModPGen (n := n) cl0 cl1 m cMod s a b) (fun h h' =>
      clVecVal a h < pMod → clVecVal b h < pMod →
      clVecVal (clAddModOut m s) h' = (clVecVal a h + clVecVal b h) % pMod) := by
  have hc_lt : cMod < 2 ^ m := by omega
  let sum1 : ClVec m (s + 2 + 6 * m) := slotVec m (s + 1) 1 5 (s + 2 + 6 * m) (fun i => by omega)
  let cVec : ClVec m (s + 2 + 6 * m) := slotVec m (s + 1 + 5 * m) 0 1 (s + 2 + 6 * m) (fun i => by omega)
  let diff2 : ClVec m (s + 5 + 11 * m) := slotVec m (s + 2 + 6 * m) 1 5 (s + 5 + 11 * m) (fun i => by omega)
  let sum1' : ClVec m (s + 5 + 11 * m) := slotVec m (s + 1) 1 5 (s + 5 + 11 * m) (fun i => by omega)
  have sp1 := (clConstP_spec (n := n) cl0 cl1 s false).seq
    (clAddVecP_spec (n := n) cl0 cl1 hne m (s + 1) (castVec (by omega) a) (castVec (by omega) b) ⟨s, by omega⟩)
  have sp2 := ClSpec.seqCast (show s + 1 + 5 * m + m = s + 1 + 6 * m by omega) sp1
    (clConstVecP_spec (n := n) cl0 cl1 m (s + 1 + 5 * m) cMod)
  have sp3 := ClSpec.seqCast (show s + 1 + 6 * m + 1 = s + 2 + 6 * m by omega) sp2
    (clConstP_spec (n := n) cl0 cl1 (s + 1 + 6 * m) false)
  have sp4 := ClSpec.seqCast (show s + 2 + 6 * m + 5 * m = s + 2 + 11 * m by omega) sp3
    (clAddVecP_spec (n := n) cl0 cl1 hne m (s + 2 + 6 * m) sum1 cVec ⟨s + 1 + 6 * m, by omega⟩)
  have sp5 := ClSpec.seqCast (show s + 2 + 11 * m + 3 = s + 5 + 11 * m by omega) sp4
    (clOrP_spec (n := n) cl0 cl1 hne (s + 2 + 11 * m) ⟨s + 5 * m, by omega⟩ ⟨s + 1 + 11 * m, by omega⟩)
  have sp6 := ClSpec.seqCast (show s + 5 + 11 * m + 3 * m = s + 5 + 14 * m by omega) sp5
    (clMuxVecP_spec (n := n) cl0 cl1 hne m (s + 5 + 11 * m) ⟨s + 4 + 11 * m, by omega⟩ diff2 sum1')
  refine sp6.weaken ?_
  intro h h6 _ ⟨h5, _, hp56, ⟨h4, _, hp45, ⟨h3, _, hp34, ⟨h2, _, hp23, ⟨h1, _, hp12, ⟨h0, hp0, hp01, hz0, hadd1⟩, hcW⟩, hz1⟩, hadd2⟩, hov⟩, hmux⟩ ha_lt hb_lt
  have hpres23 (k : Nat) (hk : k < s + 1 + 6 * m) : h3 ⟨k, by omega⟩ = h2 ⟨k, hk⟩ := hp23 ⟨k, hk⟩
  have hpres12 (k : Nat) (hk : k < s + 1 + 5 * m) : h2 ⟨k, by omega⟩ = h1 ⟨k, hk⟩ := hp12 ⟨k, hk⟩
  have hpres34 (k : Nat) (hk : k < s + 2 + 6 * m) : h4 ⟨k, by omega⟩ = h3 ⟨k, hk⟩ := hp34 ⟨k, hk⟩
  have hpres45 (k : Nat) (hk : k < s + 2 + 11 * m) : h5 ⟨k, by omega⟩ = h4 ⟨k, hk⟩ := hp45 ⟨k, hk⟩
  have ha0 : clVecVal (castVec (show s ≤ s + 1 by omega) a) h0 = clVecVal a h := clVecVal_castVec _ a h h0 hp0
  have hb0 : clVecVal (castVec (show s ≤ s + 1 by omega) b) h0 = clVecVal b h := clVecVal_castVec _ b h h0 hp0
  rw [ha0, hb0, hz0] at hadd1; simp only [Bool.toNat_false, Nat.add_zero] at hadd1
  have hsum1_lt : clVecVal (slotVec m (s + 1) 1 5 (s + 1 + 5 * m) (fun i => by omega)) h1 < 2 ^ m := clVecVal_lt _ h1
  have hsum1_eq : clVecVal sum1 h3 = clVecVal (slotVec m (s + 1) 1 5 (s + 1 + 5 * m) (fun i => by omega)) h1 := by
    apply clVecVal_congr_end; intro i
    exact (hpres23 (s + 1 + 1 + i.val * 5) (by omega)).trans (hpres12 _ (by omega))
  have hcVec_eq : clVecVal cVec h3 = cMod := by
    have hv : clVecVal cVec h3 =
        clVecVal (slotVec m (s + 1 + 5 * m) 0 1 (s + 1 + 5 * m + m) (fun i => by omega))
          (fun j => h2 (Fin.cast (by omega) j)) := by
      apply clVecVal_congr_end; intro i
      exact hpres23 (s + 1 + 5 * m + 0 + i.val * 1) (by omega)
    rw [hv, hcW, Nat.mod_eq_of_lt hc_lt]
  have hz1' : h3 ⟨s + 1 + 6 * m, by omega⟩ = false := hz1
  rw [hsum1_eq, hcVec_eq, hz1'] at hadd2; simp only [Bool.toNat_false, Nat.add_zero] at hadd2
  have hdiff_lt : clVecVal (slotVec m (s + 2 + 6 * m) 1 5 (s + 2 + 6 * m + 5 * m) (fun i => by omega))
      (fun j => h4 (Fin.cast (by omega) j)) < 2 ^ m := clVecVal_lt _ _
  have hc1_idx : (⟨s + 5 * m, by omega⟩ : Fin (s + 1 + 5 * m)) = clAddCoutIdx m (s + 1) ⟨s, by omega⟩ := by
    apply Fin.ext; unfold clAddCoutIdx; rw [dif_neg (by omega)]; dsimp; omega
  have hc2_idx : (⟨s + 1 + 11 * m, by omega⟩ : Fin (s + 2 + 6 * m + 5 * m)) =
      clAddCoutIdx m (s + 2 + 6 * m) ⟨s + 1 + 6 * m, by omega⟩ := by
    apply Fin.ext; unfold clAddCoutIdx; rw [dif_neg (by omega)]; dsimp; omega
  have hc1_pres : h4 ⟨s + 5 * m, by omega⟩ = h1 (clAddCoutIdx m (s + 1) ⟨s, by omega⟩) :=
    ((hpres34 _ (by omega)).trans ((hpres23 _ (by omega)).trans (hpres12 _ (by omega)))).trans (congrArg h1 hc1_idx)
  have hc2_pres : h4 ⟨s + 1 + 11 * m, by omega⟩ =
      (fun j => h4 (Fin.cast (show s + 2 + 6 * m + 5 * m = s + 2 + 11 * m by omega) j))
        (clAddCoutIdx m (s + 2 + 6 * m) ⟨s + 1 + 6 * m, by omega⟩) := by
    rw [← hc2_idx]; rfl
  have hov' : h5 ⟨s + 4 + 11 * m, by omega⟩ =
      (h1 (clAddCoutIdx m (s + 1) ⟨s, by omega⟩) ||
        (fun j => h4 (Fin.cast (show s + 2 + 6 * m + 5 * m = s + 2 + 11 * m by omega) j))
          (clAddCoutIdx m (s + 2 + 6 * m) ⟨s + 1 + 6 * m, by omega⟩)) := by
    have h5e : h5 ⟨s + 4 + 11 * m, by omega⟩ = h5 (Fin.cast (show s + 2 + 11 * m + 3 = s + 5 + 11 * m by omega)
        ⟨(s + 2 + 11 * m) + 2, by omega⟩) := congrArg h5 (Fin.ext (by dsimp; omega))
    have hov'' : h5 (Fin.cast (show s + 2 + 11 * m + 3 = s + 5 + 11 * m by omega)
        ⟨(s + 2 + 11 * m) + 2, by omega⟩) = (h4 ⟨s + 5 * m, by omega⟩ || h4 ⟨s + 1 + 11 * m, by omega⟩) := hov
    rw [h5e, hov'', hc1_pres, hc2_pres]
  have hdiff_pres : clVecVal diff2 h5 =
      clVecVal (slotVec m (s + 2 + 6 * m) 1 5 (s + 2 + 6 * m + 5 * m) (fun i => by omega))
        (fun j => h4 (Fin.cast (by omega) j)) := by
    apply clVecVal_congr_end; intro i
    exact hpres45 (s + 2 + 6 * m + 1 + i.val * 5) (by omega)
  have hsum1_pres : clVecVal sum1' h5 =
      clVecVal (slotVec m (s + 1) 1 5 (s + 1 + 5 * m) (fun i => by omega)) h1 := by
    apply clVecVal_congr_end; intro i
    exact (hpres45 _ (by omega)).trans ((hpres34 _ (by omega)).trans ((hpres23 _ (by omega)).trans (hpres12 _ (by omega))))
  have hout_eq : clVecVal (clAddModOut m s) h6 =
      clVecVal (slotVec m (s + 5 + 11 * m) 2 3 (s + 5 + 11 * m + 3 * m) (fun i => by omega))
        (fun j => h6 (Fin.cast (by omega) j)) :=
    clVecVal_congr_end _ _ h6 _ (fun i => congrArg h6 (Fin.ext (by simp [clAddModOut, slotVec])))
  rw [hout_eq, hmux, hov', hdiff_pres, hsum1_pres]
  cases hc1 : h1 (clAddCoutIdx m (s + 1) ⟨s, by omega⟩) <;>
  cases hc2 : (fun j => h4 (Fin.cast (show s + 2 + 6 * m + 5 * m = s + 2 + 11 * m by omega) j))
      (clAddCoutIdx m (s + 2 + 6 * m) ⟨s + 1 + 6 * m, by omega⟩)
  · simp only [hc1, hc2, Bool.toNat_false, Nat.mul_zero, Nat.add_zero, Bool.or_self,
      Bool.false_eq_true, ↓reduceIte] at hadd1 hadd2 ⊢
    rw [hadd1, Nat.mod_eq_of_lt (by omega)]
  · simp only [hc1, hc2, Bool.toNat_false, Bool.toNat_true, Nat.mul_zero, Nat.mul_one, Nat.add_zero,
      Bool.false_or, ↓reduceIte] at hadd1 hadd2 ⊢
    have hsub : clVecVal a h + clVecVal b h =
        clVecVal (slotVec m (s + 2 + 6 * m) 1 5 (s + 2 + 6 * m + 5 * m) (fun i => by omega))
          (fun j => h4 (Fin.cast (by omega) j)) + pMod := by omega
    rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  · simp only [hc1, hc2, Bool.toNat_true, Bool.toNat_false, Nat.mul_one, Nat.mul_zero, Nat.add_zero,
      Bool.true_or, ↓reduceIte] at hadd1 hadd2 ⊢
    have hsub : clVecVal a h + clVecVal b h =
        clVecVal (slotVec m (s + 2 + 6 * m) 1 5 (s + 2 + 6 * m + 5 * m) (fun i => by omega))
          (fun j => h4 (Fin.cast (by omega) j)) + pMod := by omega
    rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  · simp only [hc1, hc2, Bool.toNat_true, Nat.mul_one] at hadd1 hadd2
    omega

/-- Classical 256-bit modular addition `(a + b) % p` (`e = s + 3589`, `0` T-model). -/
def clAddModP {n : Nat} (cl0 cl1 : Wire) (s : Nat) (a b : ClVec 256 s) : Straight n s (s + 3589) :=
  castStraight (by omega) (clAddModPGen cl0 cl1 256 cNat s a b)

def clAddModPOut (s : Nat) : ClVec 256 (s + 3589) :=
  slotVec 256 (s + 2821) 2 3 (s + 3589) (fun i => by omega)

theorem clAddModP_spec {n : Nat} (cl0 cl1 : Wire) (hne : cl0 ≠ cl1) (s : Nat) (a b : ClVec 256 s) :
    ClSpec cl0 cl1 (clAddModP (n := n) cl0 cl1 s a b) (fun h h' =>
      clVecVal a h < ECDSAAdd.p → clVecVal b h < ECDSAAdd.p →
      clVecVal (clAddModPOut s) h' = (clVecVal a h + clVecVal b h) % ECDSAAdd.p) := by
  refine (ClSpec.castEnd (show s + 5 + 14 * 256 = s + 3589 by omega)
    (clAddModPGen_spec (n := n) cl0 cl1 hne 256 (by decide) ECDSAAdd.p cNat p_pos p_add_cNat s a b)).weaken ?_
  intro h h' _ hp ha hb
  rw [← hp ha hb]
  apply clVecVal_congr_end; intro i
  exact congrArg h' (Fin.ext (by simp [clAddModPOut, clAddModOut, slotVec]))

attribute [local irreducible] clConstVecP clAddVecP clNotVecP clMuxVecP clAddModPGen clAddModP

/-- Classical OR-fold of an `m`-bit `ClVec` (`e = s + 3 * m + 1`, result at `s + 3 * m`). -/
def clAnyBitP {n : Nat} (cl0 cl1 : Wire) : (m s : Nat) → ClVec m s → Straight n s (s + 3 * m + 1)
  | 0, s, _ => castStraight (by omega) (clConstP cl0 s false)
  | m + 1, s, v =>
    castStraight (by omega)
      ((clAnyBitP cl0 cl1 m s (fun i => v i.succ)).append
        (clOrP cl0 cl1 (s + 3 * m + 1) (Fin.castLE (by omega) (v 0)) ⟨s + 3 * m, by omega⟩))

theorem clAnyBitP_spec {n : Nat} (cl0 cl1 : Wire) (hne : cl0 ≠ cl1) (m : Nat) :
    ∀ (s : Nat) (v : ClVec m s),
      ClSpec cl0 cl1 (clAnyBitP (n := n) cl0 cl1 m s v)
        (fun h h' => h' ⟨s + 3 * m, by omega⟩ = decide (clVecVal v h ≠ 0)) := by
  induction m with
  | zero =>
    intro s v
    refine (ClSpec.castEnd (by omega) (clConstP_spec cl0 cl1 s false)).weaken ?_
    intro h h' _ h0
    have he : h' ⟨s + 3 * 0, by omega⟩ = h' (Fin.cast (show s + 1 = s + 3 * 0 + 1 by omega) ⟨s, by omega⟩) :=
      congrArg h' (Fin.ext (by dsimp))
    have h0' : h' (Fin.cast (show s + 1 = s + 3 * 0 + 1 by omega) ⟨s, by omega⟩) = false := h0
    rw [he, h0']; simp [clVecVal]
  | succ m ih =>
    intro s v
    refine (ClSpec.seqCast (by omega) (ih s (fun i => v i.succ))
      (clOrP_spec cl0 cl1 hne (s + 3 * m + 1) (Fin.castLE (by omega) (v 0)) ⟨s + 3 * m, by omega⟩)).weaken ?_
    intro h h' _ ⟨h1, hp01, _, hrest, hor⟩
    have he : h' ⟨s + 3 * (m + 1), by omega⟩ =
        h' (Fin.cast (show s + 3 * m + 1 + 3 = s + 3 * (m + 1) + 1 by omega) ⟨(s + 3 * m + 1) + 2, by omega⟩) :=
      congrArg h' (Fin.ext (by dsimp; omega))
    have hor' : h' (Fin.cast (show s + 3 * m + 1 + 3 = s + 3 * (m + 1) + 1 by omega) ⟨(s + 3 * m + 1) + 2, by omega⟩) =
        (h1 (Fin.castLE (by omega) (v 0)) || h1 ⟨s + 3 * m, by omega⟩) := hor
    rw [he, hor', hp01 (v 0), hrest]
    simp only [clVecVal]
    rcases Bool.eq_false_or_eq_true (h (v 0)) with hb0 | hb0 <;>
      by_cases hz : clVecVal (fun i => v i.succ) h = 0 <;> simp [hb0, hz]

theorem clVecVal_const_false {m s : Nat} (idx : Fin s) (h : Fin s → Bool) (hf : h idx = false) :
    clVecVal (fun _ : Fin m => idx) h = 0 := by
  induction m with
  | zero => rfl
  | succ m ih => simp [clVecVal, hf, ih]

/-- Generic `m`-bit modular negation `(-a) % pMod` (`e = s + 2 + 13 * m`). -/
def clNegModPGen {n : Nat} (cl0 cl1 : Wire) (m pMod s : Nat) (a : ClVec m s) :
    Straight n s (s + 2 + 13 * m) :=
  let p1 : Straight n s (s + 4 * m + 1) :=
    castStraight (by omega)
      ((clAnyBitP cl0 cl1 m s a).append (clNotVecP cl0 m (s + 3 * m + 1) (castVec (by omega) a)))
  let p2 : Straight n s (s + 5 * m + 1) :=
    castStraight (by omega) (p1.append (clConstVecP cl0 m (s + 4 * m + 1) (pMod + 1)))
  let p3 : Straight n s (s + 5 * m + 2) :=
    castStraight (by omega) (p2.append (clConstP cl0 (s + 5 * m + 1) false))
  let na' : ClVec m (s + 5 * m + 2) := slotVec m (s + 3 * m + 1) 0 1 (s + 5 * m + 2) (fun i => by omega)
  let p1' : ClVec m (s + 5 * m + 2) := slotVec m (s + 4 * m + 1) 0 1 (s + 5 * m + 2) (fun i => by omega)
  let p4 : Straight n s (s + 10 * m + 2) :=
    castStraight (by omega) (p3.append (clAddVecP cl0 cl1 m (s + 5 * m + 2) na' p1' ⟨s + 5 * m + 1, by omega⟩))
  let diffW : ClVec m (s + 10 * m + 2) := slotVec m (s + 5 * m + 2) 1 5 (s + 10 * m + 2) (fun i => by omega)
  let zeroW : ClVec m (s + 10 * m + 2) := fun _ => ⟨s + 5 * m + 1, by omega⟩
  castStraight (by omega) (p4.append (clMuxVecP cl0 cl1 m (s + 10 * m + 2) ⟨s + 3 * m, by omega⟩ diffW zeroW))

def clNegModOut (m s : Nat) : ClVec m (s + 2 + 13 * m) :=
  slotVec m (s + 10 * m + 2) 2 3 (s + 2 + 13 * m) (fun i => by omega)

theorem clNegModPGen_spec {n : Nat} (cl0 cl1 : Wire) (hne : cl0 ≠ cl1) (m : Nat) (hm : 1 ≤ m)
    (pMod : Nat) (hp1_lt : pMod + 1 < 2 ^ m) (s : Nat) (a : ClVec m s) :
    ClSpec cl0 cl1 (clNegModPGen (n := n) cl0 cl1 m pMod s a) (fun h h' =>
      clVecVal a h < pMod →
      clVecVal (clNegModOut m s) h' = if clVecVal a h = 0 then 0 else pMod - clVecVal a h) := by
  let na' : ClVec m (s + 5 * m + 2) := slotVec m (s + 3 * m + 1) 0 1 (s + 5 * m + 2) (fun i => by omega)
  let p1' : ClVec m (s + 5 * m + 2) := slotVec m (s + 4 * m + 1) 0 1 (s + 5 * m + 2) (fun i => by omega)
  let diffW : ClVec m (s + 10 * m + 2) := slotVec m (s + 5 * m + 2) 1 5 (s + 10 * m + 2) (fun i => by omega)
  let zeroW : ClVec m (s + 10 * m + 2) := fun _ => ⟨s + 5 * m + 1, by omega⟩
  have sp1 := ClSpec.seqCast (show s + 3 * m + 1 + m = s + 4 * m + 1 by omega)
    (clAnyBitP_spec (n := n) cl0 cl1 hne m s a)
    (clNotVecP_spec (n := n) cl0 cl1 m (s + 3 * m + 1) (castVec (by omega) a))
  have sp2 := ClSpec.seqCast (show s + 4 * m + 1 + m = s + 5 * m + 1 by omega) sp1
    (clConstVecP_spec (n := n) cl0 cl1 m (s + 4 * m + 1) (pMod + 1))
  have sp3 := ClSpec.seqCast (show s + 5 * m + 1 + 1 = s + 5 * m + 2 by omega) sp2
    (clConstP_spec (n := n) cl0 cl1 (s + 5 * m + 1) false)
  have sp4 := ClSpec.seqCast (show s + 5 * m + 2 + 5 * m = s + 10 * m + 2 by omega) sp3
    (clAddVecP_spec (n := n) cl0 cl1 hne m (s + 5 * m + 2) na' p1' ⟨s + 5 * m + 1, by omega⟩)
  have sp5 := ClSpec.seqCast (show s + 10 * m + 2 + 3 * m = s + 2 + 13 * m by omega) sp4
    (clMuxVecP_spec (n := n) cl0 cl1 hne m (s + 10 * m + 2) ⟨s + 3 * m, by omega⟩ diffW zeroW)
  refine sp5.weaken ?_
  intro h h5 _ ⟨h4, _, hp45, ⟨h3, _, hp34, ⟨h2, _, hp23, ⟨h1, _, hp12, ⟨h0, hp0, hp01, hnz, hna⟩, hp1W⟩, hz0⟩, hadd⟩, hmux⟩ ha_lt
  have hpres01 (k : Nat) (hk : k < s + 3 * m + 1) : h1 ⟨k, by omega⟩ = h0 ⟨k, hk⟩ := hp01 ⟨k, hk⟩
  have hpres12 (k : Nat) (hk : k < s + 4 * m + 1) : h2 ⟨k, by omega⟩ = h1 ⟨k, hk⟩ := hp12 ⟨k, hk⟩
  have hpres23 (k : Nat) (hk : k < s + 5 * m + 1) : h3 ⟨k, by omega⟩ = h2 ⟨k, hk⟩ := hp23 ⟨k, hk⟩
  have hpres34 (k : Nat) (hk : k < s + 5 * m + 2) : h4 ⟨k, by omega⟩ = h3 ⟨k, hk⟩ := hp34 ⟨k, hk⟩
  have ha0 : clVecVal (castVec (show s ≤ s + 3 * m + 1 by omega) a) h0 = clVecVal a h := clVecVal_castVec _ a h h0 hp0
  rw [ha0] at hna
  have hna_pres : clVecVal na' h3 =
      clVecVal (slotVec m (s + 3 * m + 1) 0 1 (s + 3 * m + 1 + m) (fun i => by omega))
        (fun j => h1 (Fin.cast (by omega) j)) := by
    apply clVecVal_congr_end; intro i
    exact (hpres23 (s + 3 * m + 1 + 0 + i.val * 1) (by omega)).trans (hpres12 _ (by omega))
  have hp1_pres : clVecVal p1' h3 = pMod + 1 := by
    have hv : clVecVal p1' h3 =
        clVecVal (slotVec m (s + 4 * m + 1) 0 1 (s + 4 * m + 1 + m) (fun i => by omega))
          (fun j => h2 (Fin.cast (by omega) j)) := by
      apply clVecVal_congr_end; intro i
      exact hpres23 (s + 4 * m + 1 + 0 + i.val * 1) (by omega)
    rw [hv, hp1W, Nat.mod_eq_of_lt hp1_lt]
  have hz0' : h3 ⟨s + 5 * m + 1, by omega⟩ = false := hz0
  rw [hna_pres, hp1_pres, hz0'] at hadd; simp only [Bool.toNat_false, Nat.add_zero] at hadd
  have hdiff_lt : clVecVal diffW h4 < 2 ^ m := clVecVal_lt diffW h4
  have hnz_pres : h4 ⟨s + 3 * m, by omega⟩ = decide (clVecVal a h ≠ 0) :=
    ((hpres34 _ (by omega)).trans ((hpres23 _ (by omega)).trans ((hpres12 _ (by omega)).trans (hpres01 _ (by omega))))).trans hnz
  have hzw0 : clVecVal zeroW h4 = 0 :=
    clVecVal_const_false ⟨s + 5 * m + 1, by omega⟩ h4 ((hpres34 _ (by omega)).trans hz0')
  have hout_eq : clVecVal (clNegModOut m s) h5 =
      clVecVal (slotVec m (s + 10 * m + 2) 2 3 (s + 10 * m + 2 + 3 * m) (fun i => by omega))
        (fun j => h5 (Fin.cast (by omega) j)) :=
    clVecVal_congr_end _ _ h5 _ (fun i => congrArg h5 (Fin.ext (by simp [clNegModOut, slotVec])))
  rw [hout_eq, hmux, hnz_pres, hzw0]
  by_cases ha0' : clVecVal a h = 0
  · simp [ha0']
  · simp only [ha0', ne_eq, not_false_eq_true, decide_true, ↓reduceIte]
    have hdiff_eq : clVecVal diffW h4 =
        clVecVal (slotVec m (s + 5 * m + 2) 1 5 (s + 5 * m + 2 + 5 * m) (fun i => by omega))
          (fun j => h4 (Fin.cast (by omega) j)) :=
      clVecVal_congr_end _ _ h4 _ (fun i => congrArg h4 (Fin.ext (by simp [diffW, slotVec])))
    rw [hdiff_eq]
    cases hc : (fun j => h4 (Fin.cast (show s + 5 * m + 2 + 5 * m = s + 10 * m + 2 by omega) j))
        (clAddCoutIdx m (s + 5 * m + 2) ⟨s + 5 * m + 1, by omega⟩) <;>
      simp only [hc, Bool.toNat_false, Bool.toNat_true, Nat.mul_zero, Nat.mul_one, Nat.add_zero] at hadd <;>
      omega

/-- Classical 256-bit modular negation `(-a) % p` (`e = s + 3330`, `0` T-model). -/
def clNegModP {n : Nat} (cl0 cl1 : Wire) (s : Nat) (a : ClVec 256 s) : Straight n s (s + 3330) :=
  castStraight (by omega) (clNegModPGen cl0 cl1 256 ECDSAAdd.p s a)

def clNegModPOut (s : Nat) : ClVec 256 (s + 3330) :=
  slotVec 256 (s + 2562) 2 3 (s + 3330) (fun i => by omega)

theorem clNegModP_spec {n : Nat} (cl0 cl1 : Wire) (hne : cl0 ≠ cl1) (s : Nat) (a : ClVec 256 s) :
    ClSpec cl0 cl1 (clNegModP (n := n) cl0 cl1 s a) (fun h h' =>
      clVecVal a h < ECDSAAdd.p →
      clVecVal (clNegModPOut s) h' = if clVecVal a h = 0 then 0 else ECDSAAdd.p - clVecVal a h) := by
  have hp256 := p_add_cNat
  have hp1_lt : ECDSAAdd.p + 1 < 2 ^ 256 := by unfold cNat at hp256; omega
  refine (ClSpec.castEnd (show s + 2 + 13 * 256 = s + 3330 by omega)
    (clNegModPGen_spec (n := n) cl0 cl1 hne 256 (by decide) ECDSAAdd.p hp1_lt s a)).weaken ?_
  intro h h' _ hp ha
  rw [← hp ha]
  apply clVecVal_congr_end; intro i
  exact congrArg h' (Fin.ext (by simp [clNegModPOut, clNegModOut, slotVec]))

attribute [local irreducible] clVecVal clAnyBitP clNegModPGen clNegModP

/-- Generic `m`-bit iterated classical doubling `(2^k * a) % pMod` (`e = s + (5 + 14 * m) * k`). -/
def clMul2PowModGen {n : Nat} (cl0 cl1 : Wire) (m cMod : Nat) :
    (k s : Nat) → ClVec m s → Straight n s (s + (5 + 14 * m) * k)
  | 0, s, _ => castStraight (by omega) (clNopP s)
  | k + 1, s, a =>
    castStraight (by rw [Nat.mul_succ]; omega)
      ((castStraight (by omega) (clAddModPGen cl0 cl1 m cMod s a a)).append
        (clMul2PowModGen cl0 cl1 m cMod k (s + (5 + 14 * m))
          (fun i => Fin.cast (by omega) (clAddModOut m s i))))

def clMul2PowModGenOut (m k s : Nat) (a : ClVec m s) : ClVec m (s + (5 + 14 * m) * k) :=
  match k with
  | 0 => fun i => Fin.cast (by omega) (a i)
  | k + 1 => fun i => Fin.cast (by rw [Nat.mul_succ]; omega) (clAddModOut m (s + (5 + 14 * m) * k) i)

theorem clMul2PowModGenOut_succ_val (m k s : Nat) (a : ClVec m s) (i : Fin m) :
    (clMul2PowModGenOut m (k + 1) s a i).val =
      (clMul2PowModGenOut m k (s + (5 + 14 * m)) (fun j => Fin.cast (by omega) (clAddModOut m s j)) i).val := by
  cases k with
  | zero => simp [clMul2PowModGenOut, clAddModOut, slotVec]
  | succ k' => simp [clMul2PowModGenOut, clAddModOut, slotVec]; rw [Nat.mul_succ]; omega

theorem clMul2PowModGen_spec {n : Nat} (cl0 cl1 : Wire) (hne : cl0 ≠ cl1) (m : Nat) (hm : 1 ≤ m)
    (pMod cMod : Nat) (hp_pos : 0 < pMod) (hpc : pMod + cMod = 2 ^ m) (k : Nat) :
    ∀ (s : Nat) (a : ClVec m s),
      ClSpec cl0 cl1 (clMul2PowModGen (n := n) cl0 cl1 m cMod k s a) (fun h h' =>
        clVecVal a h < pMod →
        clVecVal (clMul2PowModGenOut m k s a) h' = (2 ^ k * clVecVal a h) % pMod) := by
  induction k with
  | zero =>
    intro s a
    refine (ClSpec.castEnd (by omega) (clNopP_spec cl0 cl1 s)).weaken ?_
    intro h h' _ heq ha
    have hv : clVecVal (clMul2PowModGenOut m 0 s a) h' = clVecVal a h := by
      apply clVecVal_congr_end; intro i; exact congrFun heq (a i)
    rw [hv, pow_zero, Nat.one_mul, Nat.mod_eq_of_lt ha]
  | succ k ih =>
    intro s a
    have hstep := ClSpec.castEnd (show s + 5 + 14 * m = s + (5 + 14 * m) by omega)
      (clAddModPGen_spec (n := n) cl0 cl1 hne m hm pMod cMod hp_pos hpc s a a)
    refine (ClSpec.seqCast (by rw [Nat.mul_succ]; omega) hstep
      (ih (s + (5 + 14 * m)) (fun j => Fin.cast (by omega) (clAddModOut m s j)))).weaken ?_
    intro h h' _ ⟨h1, _, _, hd, hr⟩ ha
    have hd_raw := hd ha ha
    have hd' : clVecVal (fun j => Fin.cast (show s + 5 + 14 * m = s + (5 + 14 * m) by omega) (clAddModOut m s j)) h1 =
        (clVecVal a h + clVecVal a h) % pMod := by
      rw [← hd_raw]
      apply clVecVal_congr_end; intro i; rfl
    have hr' := hr (by rw [hd']; exact Nat.mod_lt _ hp_pos)
    have hout : clVecVal (clMul2PowModGenOut m (k + 1) s a) h' =
        clVecVal (clMul2PowModGenOut m k (s + (5 + 14 * m)) (fun j => Fin.cast (by omega) (clAddModOut m s j)))
          (fun j => h' (Fin.cast (by rw [Nat.mul_succ]; omega) j)) := by
      apply clVecVal_congr_end; intro i
      exact congrArg h' (Fin.ext (clMul2PowModGenOut_succ_val m k s a i))
    rw [hout, hr', hd', Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, pow_succ]
    have hmul : 2 ^ k * (clVecVal a h + clVecVal a h) = 2 ^ k * 2 * clVecVal a h := by
      rw [← Nat.two_mul, ← Nat.mul_assoc]
    rw [hmul]

/-- Generic `m`-bit classical table `T[0..rem-1]` with `T[v] = (cur + v * base) % pMod`. -/
def clTableAuxGen {n : Nat} (cl0 cl1 : Wire) (m cMod : Nat) :
    (rem s : Nat) → ClVec m s → ClVec m s → Straight n s (s + (5 + 14 * m) * rem)
  | 0, s, _, _ => castStraight (by omega) (clNopP s)
  | rem + 1, s, base, cur =>
    castStraight (by rw [Nat.mul_succ]; omega)
      ((castStraight (by omega) (clAddModPGen cl0 cl1 m cMod s cur base)).append
        (clTableAuxGen cl0 cl1 m cMod rem (s + (5 + 14 * m))
          (castVec (by omega) base)
          (fun j => Fin.cast (by omega) (clAddModOut m s j))))

def clTableAuxGenEntry (m rem s : Nat) (cur0 : ClVec m s) (v : Nat) (hv : v < rem) :
    ClVec m (s + (5 + 14 * m) * rem) :=
  match v with
  | 0 => castVec (by omega) cur0
  | v' + 1 =>
    castVec (show s + (5 + 14 * m) * v' + 5 + 14 * m ≤ s + (5 + 14 * m) * rem by
      have hm := Nat.mul_le_mul_left (5 + 14 * m) (Nat.le_of_lt hv)
      rw [Nat.mul_succ] at hm; omega)
      (clAddModOut m (s + (5 + 14 * m) * v'))

theorem clTableAuxGenEntry_succ_val (m rem s : Nat) (cur0 : ClVec m s) (v' : Nat) (hv : v' + 1 < rem + 1)
    (i : Fin m) :
    (clTableAuxGenEntry m (rem + 1) s cur0 (v' + 1) hv i).val =
      (clTableAuxGenEntry m rem (s + (5 + 14 * m)) (fun j => Fin.cast (by omega) (clAddModOut m s j)) v' (by omega) i).val := by
  cases v' with
  | zero => simp [clTableAuxGenEntry, castVec, clAddModOut, slotVec]
  | succ v'' => simp [clTableAuxGenEntry, castVec, clAddModOut, slotVec]; rw [Nat.mul_succ]; omega

theorem clTableAuxGen_spec {n : Nat} (cl0 cl1 : Wire) (hne : cl0 ≠ cl1) (m : Nat) (hm : 1 ≤ m)
    (pMod cMod : Nat) (hp_pos : 0 < pMod) (hpc : pMod + cMod = 2 ^ m) (rem : Nat) :
    ∀ (s : Nat) (base cur : ClVec m s),
      ClSpec cl0 cl1 (clTableAuxGen (n := n) cl0 cl1 m cMod rem s base cur) (fun h h' =>
        clVecVal base h < pMod → clVecVal cur h < pMod →
        ∀ v (hv : v < rem),
          clVecVal (clTableAuxGenEntry m rem s cur v hv) h' = (clVecVal cur h + v * clVecVal base h) % pMod) := by
  induction rem with
  | zero =>
    intro s base cur
    exact (ClSpec.castEnd (by omega) (clNopP_spec cl0 cl1 s)).weaken (fun _ _ _ _ _ _ v hv => by omega)
  | succ rem ih =>
    intro s base cur
    have hstep := ClSpec.castEnd (show s + 5 + 14 * m = s + (5 + 14 * m) by omega)
      (clAddModPGen_spec (n := n) cl0 cl1 hne m hm pMod cMod hp_pos hpc s cur base)
    refine (ClSpec.seqCast (by rw [Nat.mul_succ]; omega) hstep
      (ih (s + (5 + 14 * m)) (castVec (by omega) base)
        (fun j => Fin.cast (by omega) (clAddModOut m s j)))).weaken ?_
    intro h h' hpres ⟨h1, hp01, _, hnxt, hrest⟩ hb_lt hc_lt v hv
    cases v with
    | zero =>
      simp only [clTableAuxGenEntry, Nat.zero_mul, Nat.add_zero]
      rw [clVecVal_castVec _ cur h h' hpres, Nat.mod_eq_of_lt hc_lt]
    | succ v' =>
      have hnxt_raw := hnxt hc_lt hb_lt
      have hnxt' : clVecVal (fun j => Fin.cast (show s + 5 + 14 * m = s + (5 + 14 * m) by omega) (clAddModOut m s j)) h1 =
          (clVecVal cur h + clVecVal base h) % pMod := by
        rw [← hnxt_raw]; apply clVecVal_congr_end; intro i; rfl
      have hb1 : clVecVal (castVec (show s ≤ s + (5 + 14 * m) by omega) base) h1 = clVecVal base h :=
        clVecVal_castVec _ base h h1 hp01
      have hrv := hrest (by rw [hb1]; exact hb_lt) (by rw [hnxt']; exact Nat.mod_lt _ hp_pos) v' (by omega)
      have hentry : clVecVal (clTableAuxGenEntry m (rem + 1) s cur (v' + 1) hv) h' =
          clVecVal (clTableAuxGenEntry m rem (s + (5 + 14 * m))
            (fun j => Fin.cast (by omega) (clAddModOut m s j)) v' (by omega))
            (fun j => h' (Fin.cast (by rw [Nat.mul_succ]; omega) j)) := by
        apply clVecVal_congr_end; intro i
        exact congrArg h' (Fin.ext (clTableAuxGenEntry_succ_val m rem s cur v' hv i))
      rw [hentry, hrv, hnxt', hb1, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have hlin : clVecVal cur h + clVecVal base h + v' * clVecVal base h =
          clVecVal cur h + (v' + 1) * clVecVal base h := by
        rw [Nat.add_mul, Nat.one_mul]; omega
      rw [hlin]

/-- Generic `m`-bit chunk table `T[0..cnt-1]` with `T[v] = (v * base) % pMod`. -/
def clChunkTableGen {n : Nat} (cl0 cl1 : Wire) (m cMod cnt s : Nat) (base : ClVec m s) :
    Straight n s (s + m + (5 + 14 * m) * cnt) :=
  (clConstVecP cl0 m s 0).append
    (clTableAuxGen cl0 cl1 m cMod cnt (s + m) (castVec (by omega) base)
      (slotVec m s 0 1 (s + m) (fun i => by omega)))

def clChunkTableGenEntry (m cnt s : Nat) (v : Nat) (hv : v < cnt) :
    ClVec m (s + m + (5 + 14 * m) * cnt) :=
  clTableAuxGenEntry m cnt (s + m) (slotVec m s 0 1 (s + m) (fun i => by omega)) v hv

theorem clChunkTableGen_spec {n : Nat} (cl0 cl1 : Wire) (hne : cl0 ≠ cl1) (m : Nat) (hm : 1 ≤ m)
    (pMod cMod : Nat) (hp_pos : 0 < pMod) (hpc : pMod + cMod = 2 ^ m) (cnt s : Nat) (base : ClVec m s) :
    ClSpec cl0 cl1 (clChunkTableGen (n := n) cl0 cl1 m cMod cnt s base) (fun h h' =>
      clVecVal base h < pMod →
      ∀ v (hv : v < cnt), clVecVal (clChunkTableGenEntry m cnt s v hv) h' = (v * clVecVal base h) % pMod) := by
  refine ((clConstVecP_spec (n := n) cl0 cl1 m s 0).seq
    (clTableAuxGen_spec (n := n) cl0 cl1 hne m hm pMod cMod hp_pos hpc cnt (s + m) (castVec (by omega) base)
      (slotVec m s 0 1 (s + m) (fun i => by omega)))).weaken ?_
  intro h h' _ ⟨h1, hp01, _, hzw, htbl⟩ hb_lt v hv
  have hb1 : clVecVal (castVec (show s ≤ s + m by omega) base) h1 = clVecVal base h :=
    clVecVal_castVec _ base h h1 hp01
  have hres := htbl (by rw [hb1]; exact hb_lt) (by rw [hzw, Nat.zero_mod]; exact hp_pos) v hv
  rw [clChunkTableGenEntry, hres, hzw, Nat.zero_mod, Nat.zero_add, hb1]

/-- secp256k1 256-bit specializations (1-line non-recursive instantiations, zero kernel unfolding). -/
def clMul2PowModP {n : Nat} (cl0 cl1 : Wire) (k s : Nat) (a : ClVec 256 s) : Straight n s (s + 3589 * k) :=
  castStraight (by omega) (clMul2PowModGen cl0 cl1 256 cNat k s a)

def clMul2PowModPOut (k s : Nat) (a : ClVec 256 s) : ClVec 256 (s + 3589 * k) :=
  fun i => Fin.cast (by omega) (clMul2PowModGenOut 256 k s a i)

theorem clMul2PowModP_spec {n : Nat} (cl0 cl1 : Wire) (hne : cl0 ≠ cl1) (k s : Nat) (a : ClVec 256 s) :
    ClSpec cl0 cl1 (clMul2PowModP (n := n) cl0 cl1 k s a) (fun h h' =>
      clVecVal a h < ECDSAAdd.p →
      clVecVal (clMul2PowModPOut k s a) h' = (2 ^ k * clVecVal a h) % ECDSAAdd.p) := by
  refine (ClSpec.castEnd (show s + (5 + 14 * 256) * k = s + 3589 * k by omega)
    (clMul2PowModGen_spec (n := n) cl0 cl1 hne 256 (by decide) ECDSAAdd.p cNat p_pos p_add_cNat k s a)).weaken ?_
  intro h h' _ hp ha
  rw [← hp ha]; apply clVecVal_congr_end; intro i; rfl

def clChunkTableP {n : Nat} (cl0 cl1 : Wire) (cnt s : Nat) (base : ClVec 256 s) :
    Straight n s (s + 256 + 3589 * cnt) :=
  castStraight (by omega) (clChunkTableGen cl0 cl1 256 cNat cnt s base)

def clChunkTableEntry (cnt s : Nat) (v : Nat) (hv : v < cnt) : ClVec 256 (s + 256 + 3589 * cnt) :=
  fun i => Fin.cast (by omega) (clChunkTableGenEntry 256 cnt s v hv i)

theorem clChunkTableP_spec {n : Nat} (cl0 cl1 : Wire) (hne : cl0 ≠ cl1) (cnt s : Nat) (base : ClVec 256 s) :
    ClSpec cl0 cl1 (clChunkTableP (n := n) cl0 cl1 cnt s base) (fun h h' =>
      clVecVal base h < ECDSAAdd.p →
      ∀ v (hv : v < cnt), clVecVal (clChunkTableEntry cnt s v hv) h' = (v * clVecVal base h) % ECDSAAdd.p) := by
  refine (ClSpec.castEnd (show s + 256 + (5 + 14 * 256) * cnt = s + 256 + 3589 * cnt by omega)
    (clChunkTableGen_spec (n := n) cl0 cl1 hne 256 (by decide) ECDSAAdd.p cNat p_pos p_add_cNat cnt s base)).weaken ?_
  intro h h' _ hp hb v hv
  rw [← hp hb v hv]; apply clVecVal_congr_end; intro i; rfl

attribute [local irreducible] clMul2PowModGen clTableAuxGen clChunkTableGen clMul2PowModP clChunkTableP

/-- Classical GF(2) inner product `⨁_i (a[i] && b[i])` on `m`-bit `ClVec` (`e = s + 2 * m + 1`). -/
def clVecDot {m s : Nat} (a b : ClVec m s) (h : Fin s → Bool) : Bool :=
  match m with
  | 0 => false
  | _ + 1 => (h (a 0) && h (b 0)) ^^ clVecDot (fun i => a i.succ) (fun i => b i.succ) h

theorem clVecDot_castVec {m s e : Nat} (hle : s ≤ e) (a b : ClVec m s)
    (h1 : Fin s → Bool) (h2 : Fin e → Bool)
    (hpres : ∀ i : Fin s, h2 (Fin.castLE hle i) = h1 i) :
    clVecDot (castVec hle a) (castVec hle b) h2 = clVecDot a b h1 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [clVecDot]
    exact congrArg₂ (· ^^ ·) (by simp only [castVec]; rw [hpres (a 0), hpres (b 0)])
      (ih (fun i => a i.succ) (fun i => b i.succ))

def clDotParityP {n : Nat} (cl0 cl1 : Wire) :
    (m s : Nat) → ClVec m s → ClVec m s → Straight n s (s + 2 * m + 1)
  | 0, s, _, _ => castStraight (by omega) (clConstP cl0 s false)
  | m + 1, s, a, b =>
    castStraight (by omega)
      (((clAndP cl0 cl1 s (a 0) (b 0)).append
        (clDotParityP cl0 cl1 m (s + 1)
          (fun i => Fin.castLE (by omega) (a i.succ))
          (fun i => Fin.castLE (by omega) (b i.succ)))).append
        (clXorP cl0 (s + 1 + 2 * m + 1) ⟨s, by omega⟩ ⟨s + 1 + 2 * m, by omega⟩))

theorem clDotParityP_spec {n : Nat} (cl0 cl1 : Wire) (hne : cl0 ≠ cl1) (m : Nat) :
    ∀ (s : Nat) (a b : ClVec m s),
      ClSpec cl0 cl1 (clDotParityP (n := n) cl0 cl1 m s a b)
        (fun h h' => h' ⟨s + 2 * m, by omega⟩ = clVecDot a b h) := by
  induction m with
  | zero =>
    intro s a b
    refine (ClSpec.castEnd (by omega) (clConstP_spec cl0 cl1 s false)).weaken ?_
    intro h h' _ h0
    have he : h' ⟨s + 2 * 0, by omega⟩ = h' (Fin.cast (show s + 1 = s + 2 * 0 + 1 by omega) ⟨s, by omega⟩) :=
      congrArg h' (Fin.ext (by dsimp))
    have h0' : h' (Fin.cast (show s + 1 = s + 2 * 0 + 1 by omega) ⟨s, by omega⟩) = false := h0
    rw [he, h0']; rfl
  | succ m ih =>
    intro s a b
    refine (ClSpec.seqCast (by omega)
      ((clAndP_spec cl0 cl1 hne s (a 0) (b 0)).seq
        (ih (s + 1) (fun i => Fin.castLE (by omega) (a i.succ))
          (fun i => Fin.castLE (by omega) (b i.succ))))
      (clXorP_spec cl0 cl1 (s + 1 + 2 * m + 1) ⟨s, by omega⟩ ⟨s + 1 + 2 * m, by omega⟩)).weaken ?_
    intro h h' _ ⟨h2, _, _, ⟨h1, hp01, hp12, hand, hrest⟩, hxor⟩
    have he : h' ⟨s + 2 * (m + 1), by omega⟩ =
        h' (Fin.cast (show s + 1 + 2 * m + 1 + 1 = s + 2 * (m + 1) + 1 by omega)
          ⟨s + 1 + 2 * m + 1, by omega⟩) := congrArg h' (Fin.ext (by dsimp; omega))
    have hxor' : h' (Fin.cast (show s + 1 + 2 * m + 1 + 1 = s + 2 * (m + 1) + 1 by omega)
        ⟨s + 1 + 2 * m + 1, by omega⟩) = (h2 ⟨s, by omega⟩ ^^ h2 ⟨s + 1 + 2 * m, by omega⟩) := hxor
    have h2s : h2 ⟨s, by omega⟩ = (h (a 0) && h (b 0)) := (hp12 ⟨s, by omega⟩).trans hand
    have hdot : clVecDot (fun i : Fin m => Fin.castLE (show s ≤ s + 1 by omega) (a i.succ))
        (fun i : Fin m => Fin.castLE (show s ≤ s + 1 by omega) (b i.succ)) h1 =
        clVecDot (fun i => a i.succ) (fun i => b i.succ) h :=
      clVecDot_castVec (show s ≤ s + 1 by omega) (fun i => a i.succ) (fun i => b i.succ) h h1 hp01
    rw [he, hxor', h2s, hrest, hdot]; rfl

end
end ShorECDLP.Entrant.YBlinding
end MergePart_YBlinding

section MergePart_YBlindingQrom
/-!
# `YBlindingQrom.lean`: History-Tracked Catalyst Simulation & Classical-Table QROM

Stage 1B-ii of the `Y`-blinding modular-payload architecture for `ShorECDLP`:
1. `CatHistSim`: history-tracked catalyst simulation with `c1 = 0` short-circuiting so
   subsequent steps `q` receive classical `H1 h1` directly in Lean context.
2. `clLoadWord`, `clCXWord`, `msbVal`, and Babbush/Gidney `unaryIterSome` / `unaryIterRoot`
   (`2^w - 2` Toffolis, `w - 1` clean ancillas, parametric over arbitrary `List Wire`).
3. `xMeasureReg`, `clDotTableP`, `clQromLoad` (`2^w - 2` Tof), and `clQromClear`
   (`2^w - 2` Tof, exact phase cancellation `+1`).
-/

namespace ShorECDLP.Entrant.YBlindingQrom

open ShorECDLP Classical Quantum Challenge Secp256k1
open AndGadget ConditionalCatalyst ApproximatePhase34 WEXCredit
open Paper2607_13816 Paper2607_13816.ChallengeMigration
open ShorECDLP.Entrant.LocalFour
open ShorECDLP.Entrant.YBlinding

noncomputable section

set_option maxHeartbeats 1200000
set_option maxRecDepth 20000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unusedVariables false

/-! ## Section 1. History-Tracked Catalyst Simulation (`CatHistSim`) -/

theorem straight_le {n s e : Nat} (p : Straight n s e) : s ≤ e := by
  induction p with
  | done => exact le_rfl
  | gate _ _ ih => exact ih
  | recordGate _ _ _ _ ih => exact ih
  | measure _ _ ih => exact Nat.le_of_succ_le ih

private def preBranchQ (outcome : Option Bool) (before : State →ₗ[ℂ] State) (b : InstrumentBranch) :
    InstrumentBranch :=
  ⟨outcome.toList ++ b.history, b.kraus.comp before⟩

theorem forall₂_append_q {α β : Type*} {R : α → β → Prop} {a₁ a₂ : List α} {b₁ b₂ : List β}
    (h1 : List.Forall₂ R a₁ b₁) (h2 : List.Forall₂ R a₂ b₂) :
    List.Forall₂ R (a₁ ++ a₂) (b₁ ++ b₂) := by
  induction h1 with
  | nil => exact h2
  | cons hd _ ih => exact .cons hd ih

/-- History-tracked catalyst simulation on `Straight n s e`.
    On every nonzero branch `b`, `HPred (historyAfter e h b.history)` holds; on every branch
    (zero or nonzero), `b.kraus (Prep y (ket t)) = c • (-1)^(Phase h' t) • Prep y (ket (F h' t))`
    whenever `V h' t` holds. -/
def CatHistSim {n s e : Nat} (y : Wire) (read : ConstantBit n → Bool)
    (p : Straight n s e) (h : Fin s → Bool)
    (HPred : (Fin e → Bool) → Prop)
    (V : (Fin e → Bool) → BasisState → Prop)
    (F : (Fin e → Bool) → BasisState → BasisState)
    (Phase : (Fin e → Bool) → BasisState → Bool) : Prop :=
  ∃ cs : List ℂ,
    List.Forall₂
      (fun b c =>
        let h' := ChallengeMigration.historyAfter e h b.history
        b.history.length = e - s ∧
        (c ≠ 0 → HPred h') ∧
        ∀ t : BasisState, V h' t →
          b.kraus (Prep y (ket t)) =
            c • ((if Phase h' t then (-1 : ℂ) else 1) • Prep y (ket (F h' t))))
      (p.instantiate read h).run cs ∧
    (cs.map Complex.normSq).sum = 1

theorem straight_run_nonempty {n s e : Nat} (p : Straight n s e)
    (read : ConstantBit n → Bool) (h : Fin s → Bool) :
    (p.instantiate read h).run ≠ [] := by
  induction p with
  | done => simp [Straight.instantiate, AdaptiveCircuit.run]
  | gate g p ih =>
    intro hem
    exact ih h (by simpa [Straight.instantiate, AdaptiveCircuit.run] using hem)
  | recordGate i v g p ih =>
    intro hem
    exact ih h (by simpa [Straight.instantiate, AdaptiveCircuit.run] using hem)
  | measure w p ih =>
    intro hem
    simp only [Straight.instantiate, AdaptiveCircuit.run, List.append_eq_nil_iff,
      List.map_eq_nil_iff] at hem
    exact ih (Fin.lastCases false h) hem.1

theorem historyAfter_castLE {s e : Nat} (hle : s ≤ e) (h : Fin s → Bool) (bits : List Bool)
    (i : Fin s) :
    ChallengeMigration.historyAfter e h bits (Fin.castLE hle i) = h i := by
  simp only [ChallengeMigration.historyAfter, Fin.val_castLE]
  have hlt : i.val < (List.ofFn h).length := by simpa using i.isLt
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt,
    List.getElem?_eq_getElem hlt, List.getElem_ofFn, Option.getD_some]

theorem historyAfter_new {s e : Nat} (h : Fin s → Bool) (bits : List Bool)
    (j : Nat) (hj : j < bits.length) (hje : s + j < e) :
    ChallengeMigration.historyAfter e h bits ⟨s + j, hje⟩ = bits[j] := by
  simp only [ChallengeMigration.historyAfter]
  have hlen : (List.ofFn h).length = s := List.length_ofFn
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hlen,
    show s + j - s = j by omega, List.getElem?_eq_getElem hj, Option.getD_some]

theorem historyAfter_append {s m e : Nat} (h : Fin s → Bool) (b1 b2 : List Bool)
    (hm : s + b1.length = m) :
    ChallengeMigration.historyAfter e (ChallengeMigration.historyAfter m h b1) b2 =
      ChallengeMigration.historyAfter e h (b1 ++ b2) := by
  funext i
  simp only [ChallengeMigration.historyAfter]
  have hof : List.ofFn (ChallengeMigration.historyAfter m h b1) = List.ofFn h ++ b1 := by
    apply List.ext_getElem
    · simp [hm]
    · intro k hk1 hk2
      simp only [List.getElem_ofFn, ChallengeMigration.historyAfter, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem hk2, Option.getD_some]
  rw [hof, List.append_assoc]

theorem straight_branch_history_len {n s e : Nat} (p : Straight n s e)
    (read : ConstantBit n → Bool) (h : Fin s → Bool)
    (b : InstrumentBranch) (hb : b ∈ (p.instantiate read h).run) :
    b.history.length = e - s := by
  induction p generalizing b with
  | done =>
    simp only [Straight.instantiate, AdaptiveCircuit.run, List.mem_singleton] at hb
    subst hb; simp
  | gate g p ih =>
    simp only [Straight.instantiate, AdaptiveCircuit.run, List.mem_map] at hb
    obtain ⟨b0, hb0, rfl⟩ := hb
    exact ih h b0 hb0
  | recordGate i v g p ih =>
    simp only [Straight.instantiate, AdaptiveCircuit.run, List.mem_map] at hb
    obtain ⟨b0, hb0, rfl⟩ := hb
    exact ih h b0 hb0
  | measure w p ih =>
    have hle := straight_le p
    simp only [Straight.instantiate, AdaptiveCircuit.run, List.mem_append, List.mem_map] at hb
    rcases hb with ⟨b0, hb0, rfl⟩ | ⟨b0, hb0, rfl⟩
    · have hl := ih (Fin.lastCases false h) b0 hb0
      change (false :: b0.history).length = _; simp only [List.length_cons]; omega
    · have hl := ih (Fin.lastCases true h) b0 hb0
      change (true :: b0.history).length = _; simp only [List.length_cons]; omega

theorem forall₂_flatMap_norm {α β : Type*}
    {l : List α} {cs : List ℂ} {P : α → ℂ → Prop}
    (hal : List.Forall₂ P l cs)
    (f : α → List β) (Q : β → ℂ → Prop)
    (hstep : ∀ a c, P a c → ∃ cs₂ : List ℂ,
      List.Forall₂ (fun b d => Q b (c * d)) (f a) cs₂ ∧ (cs₂.map Complex.normSq).sum = 1) :
    ∃ cs' : List ℂ,
      List.Forall₂ Q (l.flatMap f) cs' ∧
      (cs'.map Complex.normSq).sum = (cs.map Complex.normSq).sum := by
  induction hal with
  | nil => exact ⟨[], .nil, rfl⟩
  | @cons a c as cs_tl hhead htail ih =>
    obtain ⟨cs2, al2, hm2⟩ := hstep a c hhead
    obtain ⟨cs_rest, al_rest, hm_rest⟩ := ih
    refine ⟨cs2.map (c * ·) ++ cs_rest, ?_, ?_⟩
    · rw [List.flatMap_cons]
      exact forall₂_append_q (List.forall₂_map_right_iff.mpr al2) al_rest
    · simp only [List.map_append, List.sum_append, List.map_map, Function.comp_def,
        List.map_cons, List.sum_cons]
      have hmul : ∀ l : List ℂ, (l.map (fun x => Complex.normSq (c * x))).sum =
          Complex.normSq c * (l.map Complex.normSq).sum := by
        intro l; induction l with
        | nil => simp
        | cons x xs ihx =>
          simp only [List.map_cons, List.sum_cons]
          rw [map_mul, ihx, mul_add]
      rw [hmul cs2, hm2, mul_one, hm_rest]

theorem zero_unit_weights {α : Type*} (l : List α) (hne : l ≠ []) :
    ∃ cs : List ℂ, cs.length = l.length ∧ (cs.map Complex.normSq).sum = 1 := by
  cases l with
  | nil => exact absurd rfl hne
  | cons a tl =>
    refine ⟨(1 : ℂ) :: List.replicate tl.length 0, by simp, ?_⟩
    have hz : ∀ k, ((List.replicate k (0 : ℂ)).map Complex.normSq).sum = 0 := by
      intro k; induction k with
      | zero => simp
      | succ k ih => simp [List.replicate_succ, ih]
    simp [hz]

theorem CatHistSim.weaken {n s e : Nat} {y : Wire} {read : ConstantBit n → Bool}
    {p : Straight n s e} {h : Fin s → Bool}
    {H1 H2 : (Fin e → Bool) → Prop}
    {V1 V2 : (Fin e → Bool) → BasisState → Prop}
    {F1 F2 : (Fin e → Bool) → BasisState → BasisState}
    {P1 P2 : (Fin e → Bool) → BasisState → Bool}
    (hs : CatHistSim y read p h H1 V1 F1 P1)
    (hH : ∀ h', (∀ i : Fin s, h' (Fin.castLE (straight_le p) i) = h i) → H1 h' → H2 h')
    (hV : ∀ h' t, (∀ i : Fin s, h' (Fin.castLE (straight_le p) i) = h i) → V2 h' t → V1 h' t)
    (hF : ∀ h' t, (∀ i : Fin s, h' (Fin.castLE (straight_le p) i) = h i) → H1 h' → V2 h' t →
      F1 h' t = F2 h' t ∧ P1 h' t = P2 h' t) :
    CatHistSim y read p h H2 V2 F2 P2 := by
  obtain ⟨cs, hal, hm⟩ := hs
  refine ⟨cs, hal.imp (fun b c ⟨hlen, hH1, hkr⟩ => ?_), hm⟩
  have hpr := historyAfter_castLE (straight_le p) h b.history
  refine ⟨hlen, fun hc => hH _ hpr (hH1 hc), fun t ht => ?_⟩
  rw [hkr t (hV _ t hpr ht)]
  by_cases hc : c = 0
  · subst hc; simp
  · obtain ⟨hf, hp⟩ := hF _ t hpr (hH1 hc) ht
    rw [hf, hp]

theorem CatHistSim.castEnd {n s e1 e2 : Nat} {y : Wire} {read : ConstantBit n → Bool}
    {p : Straight n s e1} {h : Fin s → Bool} (heq : e1 = e2)
    {H : (Fin e1 → Bool) → Prop} {V : (Fin e1 → Bool) → BasisState → Prop}
    {F : (Fin e1 → Bool) → BasisState → BasisState} {P : (Fin e1 → Bool) → BasisState → Bool}
    (hs : CatHistSim y read p h H V F P) :
    CatHistSim y read (castStraight heq p) h
      (fun h' => H (fun i => h' (Fin.cast heq i)))
      (fun h' t => V (fun i => h' (Fin.cast heq i)) t)
      (fun h' t => F (fun i => h' (Fin.cast heq i)) t)
      (fun h' t => P (fun i => h' (Fin.cast heq i)) t) := by
  subst heq; exact hs

theorem CatHistSim.seq {n s m e : Nat} {y : Wire} {read : ConstantBit n → Bool}
    {p : Straight n s m} {q : Straight n m e} {h : Fin s → Bool}
    {H1 : (Fin m → Bool) → Prop} {V1 : (Fin m → Bool) → BasisState → Prop}
    {F1 : (Fin m → Bool) → BasisState → BasisState} {P1 : (Fin m → Bool) → BasisState → Bool}
    {H2 : (Fin m → Bool) → (Fin e → Bool) → Prop}
    {V2 : (Fin m → Bool) → (Fin e → Bool) → BasisState → Prop}
    {F2 : (Fin m → Bool) → (Fin e → Bool) → BasisState → BasisState}
    {P2 : (Fin m → Bool) → (Fin e → Bool) → BasisState → Bool}
    (hp : CatHistSim y read p h H1 V1 F1 P1)
    (hq : ∀ h1 : Fin m → Bool,
      (∀ i : Fin s, h1 (Fin.castLE (straight_le p) i) = h i) →
      H1 h1 →
      CatHistSim y read q h1 (H2 h1) (V2 h1) (F2 h1) (P2 h1))
    {Hout : (Fin e → Bool) → Prop} {Vout : (Fin e → Bool) → BasisState → Prop}
    {Fout : (Fin e → Bool) → BasisState → BasisState} {Pout : (Fin e → Bool) → BasisState → Bool}
    (hHout : ∀ (h1 : Fin m → Bool) (h2 : Fin e → Bool),
      (∀ i : Fin s, h1 (Fin.castLE (straight_le p) i) = h i) →
      (∀ j : Fin m, h2 (Fin.castLE (straight_le q) j) = h1 j) →
      H1 h1 → H2 h1 h2 → Hout h2)
    (hV1 : ∀ (h1 : Fin m → Bool) (h2 : Fin e → Bool) (t : BasisState),
      (∀ i : Fin s, h1 (Fin.castLE (straight_le p) i) = h i) →
      (∀ j : Fin m, h2 (Fin.castLE (straight_le q) j) = h1 j) →
      Vout h2 t → V1 h1 t)
    (hV2 : ∀ (h1 : Fin m → Bool) (h2 : Fin e → Bool) (t : BasisState),
      (∀ i : Fin s, h1 (Fin.castLE (straight_le p) i) = h i) →
      (∀ j : Fin m, h2 (Fin.castLE (straight_le q) j) = h1 j) →
      H1 h1 → Vout h2 t → V2 h1 h2 (F1 h1 t))
    (hFout : ∀ (h1 : Fin m → Bool) (h2 : Fin e → Bool) (t : BasisState),
      (∀ i : Fin s, h1 (Fin.castLE (straight_le p) i) = h i) →
      (∀ j : Fin m, h2 (Fin.castLE (straight_le q) j) = h1 j) →
      H1 h1 → H2 h1 h2 → Vout h2 t →
      F2 h1 h2 (F1 h1 t) = Fout h2 t ∧ (P1 h1 t ^^ P2 h1 h2 (F1 h1 t)) = Pout h2 t) :
    CatHistSim y read (p.append q) h Hout Vout Fout Pout := by
  have hsm := straight_le p
  have hme := straight_le q
  obtain ⟨cs1, al1, hm1⟩ := hp
  rw [CatHistSim, ChallengeMigration.straight_append_run_history]
  obtain ⟨cs, al, hm⟩ := forall₂_flatMap_norm al1
    (fun a => ((q.instantiate read (ChallengeMigration.historyAfter m h a.history)).run).map a.seq)
    (fun b c =>
      let h' := ChallengeMigration.historyAfter e h b.history
      b.history.length = e - s ∧
      (c ≠ 0 → Hout h') ∧
      ∀ t : BasisState, Vout h' t →
        b.kraus (Prep y (ket t)) =
          c • ((if Pout h' t then (-1 : ℂ) else 1) • Prep y (ket (Fout h' t))))
    (fun a c1 ⟨hlen1, hH1, hkr1⟩ => by
      let h1 := ChallengeMigration.historyAfter m h a.history
      have hpr1 := historyAfter_castLE hsm h a.history
      have hm_eq : s + a.history.length = m := by omega
      by_cases hc1 : c1 = 0
      · subst hc1
        obtain ⟨cs2, hlen_cs2, hsum2⟩ := zero_unit_weights _ (straight_run_nonempty q read h1)
        refine ⟨cs2, List.forall₂_map_left_iff.mpr ?_, hsum2⟩
        refine List.forall₂_iff_get.mpr ⟨hlen_cs2.symm, fun idx hi1 hi2 => ?_⟩
        set b2 := (q.instantiate read h1).run[idx]
        have hb2_mem : b2 ∈ (q.instantiate read h1).run := List.getElem_mem hi1
        have hlen2 := straight_branch_history_len q read h1 b2 hb2_mem
        have hha : ChallengeMigration.historyAfter e h (a.seq b2).history =
            ChallengeMigration.historyAfter e h1 b2.history :=
          (historyAfter_append h a.history b2.history hm_eq).symm
        have hpr2 := historyAfter_castLE hme h1 b2.history
        have hlen_tot : (a.seq b2).history.length = e - s := by
          simp only [InstrumentBranch.seq, List.length_append, hlen1, hlen2]; omega
        change (let h' := ChallengeMigration.historyAfter e h (a.seq b2).history
          (a.seq b2).history.length = e - s ∧ (0 * cs2[idx] ≠ 0 → Hout h') ∧
          ∀ t : BasisState, Vout h' t → (a.seq b2).kraus (Prep y (ket t)) =
            (0 * cs2[idx]) • ((if Pout h' t then (-1 : ℂ) else 1) • Prep y (ket (Fout h' t))))
        refine ⟨hlen_tot, fun hc => absurd (zero_mul _) hc, fun t ht => ?_⟩
        rw [hha] at ht
        have hv1 := hV1 h1 _ t hpr1 hpr2 ht
        simp only [InstrumentBranch.seq, LinearMap.comp_apply, zero_mul, zero_smul]
        rw [hkr1 t hv1, zero_smul, map_zero]
      · obtain ⟨cs2, al2, hsum2⟩ := hq h1 hpr1 (hH1 hc1)
        refine ⟨cs2, List.forall₂_map_left_iff.mpr (al2.imp (fun b2 c2 ⟨hlen2, hH2, hkr2⟩ => ?_)), hsum2⟩
        have hha : ChallengeMigration.historyAfter e h (a.seq b2).history =
            ChallengeMigration.historyAfter e h1 b2.history :=
          (historyAfter_append h a.history b2.history hm_eq).symm
        have hpr2 := historyAfter_castLE hme h1 b2.history
        refine ⟨by simp [InstrumentBranch.seq, hlen1, hlen2]; omega, fun hcm => ?_, fun t ht => ?_⟩
        · have hc2 : c2 ≠ 0 := right_ne_zero_of_mul hcm
          rw [hha]
          exact hHout h1 _ hpr1 hpr2 (hH1 hc1) (hH2 hc2)
        · rw [hha] at ht ⊢
          have hv1 := hV1 h1 _ t hpr1 hpr2 ht
          have hv2 := hV2 h1 _ t hpr1 hpr2 (hH1 hc1) ht
          simp only [InstrumentBranch.seq, LinearMap.comp_apply]
          rw [hkr1 t hv1, map_smul, map_smul, hkr2 (F1 h1 t) hv2]
          by_cases hc2 : c2 = 0
          · subst hc2; simp
          · obtain ⟨hf, hph⟩ := hFout h1 _ t hpr1 hpr2 (hH1 hc1) (hH2 hc2) ht
            rw [hf, ← hph]
            cases P1 h1 t <;> cases P2 h1 (ChallengeMigration.historyAfter e h1 b2.history) (F1 h1 t) <;>
              simp [smul_smul, mul_comm, mul_left_comm, mul_assoc])
  exact ⟨cs, al, hm.trans hm1⟩

/-! ### Lifting Core Primitives into `CatHistSim` -/

theorem CatHistSim.ofDone {n s : Nat} (y : Wire) (read : ConstantBit n → Bool) (h : Fin s → Bool) :
    CatHistSim y read (.done : Straight n s s) h (fun h' => h' = h) (fun _ _ => True)
      (fun _ t => t) (fun _ _ => false) := by
  refine ⟨[1], .cons ?_ .nil, by simp⟩
  refine ⟨by simp, fun _ => ChallengeMigration.historyAfter_nil h, fun t _ => by simp⟩

theorem prep_supportedOn_false (y w : Wire) (hwy : w ≠ y) (t : BasisState) (htw : t w = false) :
    SupportedOn (fun st => st w = false) (Prep y (ket t)) :=
  LocalFour.circuit_frame w (Catalyst.prepare y)
    (by simp [Catalyst.prepare, circuitWires, gateWires, hwy]) (ket t)
    (fun u hu => by
      have heq : t = u := by
        by_contra hne
        exact hu (by simp [ket, Finsupp.single_apply, hne])
      exact heq ▸ htw)

/-- Zero-T Pauli-Z via Clifford identity `H ; X ; H` (`0` T-cost, `3` gateSlots). -/
def clZGate {n s : Nat} (i : Fin s) (ctrl : Wire) : Straight n s s :=
  .recordGate i true (.H ctrl) (.recordGate i true (.X ctrl) (.recordGate i true (.H ctrl) .done))

theorem run_HXH_ket (w : Wire) (t : BasisState) :
    Quantum.run ([Gate.H w, Gate.X w, Gate.H w] : Circuit) (ket t) =
      (if t w then (-1 : ℂ) else 1) • ket t := by
  let s2 : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
  have hs2 : s2 * s2 = (2 : ℂ)⁻¹ := by
    simp only [s2, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
    norm_num
  have h01 : (t[w ↦ false])[w ↦ true] = t[w ↦ true] := by funext u; by_cases hu : u = w <;> simp [upd, hu]
  have h10 : (t[w ↦ true])[w ↦ false] = t[w ↦ false] := by funext u; by_cases hu : u = w <;> simp [upd, hu]
  have h00 : (t[w ↦ false])[w ↦ false] = t[w ↦ false] := by funext u; by_cases hu : u = w <;> simp [upd, hu]
  have h11 : (t[w ↦ true])[w ↦ true] = t[w ↦ true] := by funext u; by_cases hu : u = w <;> simp [upd, hu]
  have h0w : (t[w ↦ false]) w = false := by simp [upd]
  have h1w : (t[w ↦ true]) w = true := by simp [upd]
  have hf_eq (hf : t w = false) : t[w ↦ false] = t := by funext u; by_cases hu : u = w <;> simp [upd, hu, hf]
  have ht_eq (ht : t w = true) : t[w ↦ true] = t := by funext u; by_cases hu : u = w <;> simp [upd, hu, ht]
  have hstep1 : applyGate (.H w) (ket t) =
      s2 • ket (t[w ↦ false]) + (s2 * (if t w then -1 else 1)) • ket (t[w ↦ true]) := applyGate_H_ket w t
  have hstep2 : applyGate (.X w) (applyGate (.H w) (ket t)) =
      s2 • ket (t[w ↦ true]) + (s2 * (if t w then -1 else 1)) • ket (t[w ↦ false]) := by
    rw [hstep1, map_add, map_smul, map_smul, applyGate_X_ket, applyGate_X_ket, h0w, h1w,
      Bool.not_false, Bool.not_true, h01, h10]
  have hstep3 : applyGate (.H w) (applyGate (.X w) (applyGate (.H w) (ket t))) =
      (if t w then (-1 : ℂ) else 1) • ket t := by
    rw [hstep2, map_add, map_smul, map_smul, applyGate_H_ket, applyGate_H_ket, h0w, h1w,
      h00, h01, h10, h11]
    change s2 • (s2 • ket t[w ↦ false] + (s2 * (if true = true then -1 else 1)) • ket t[w ↦ true]) +
      (s2 * (if t w = true then -1 else 1)) •
        (s2 • ket t[w ↦ false] + (s2 * (if false = true then -1 else 1)) • ket t[w ↦ true]) = _
    ext u
    cases htw : t w <;>
      simp only [htw, Bool.false_eq_true, ↓reduceIte, hf_eq, ht_eq,
        Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    · linear_combination (2 * ket t u) * hs2
    · linear_combination (-2 * ket t u) * hs2
  simpa only [Quantum.run_cons, Quantum.run_nil, LinearMap.comp_apply, LinearMap.id_apply] using hstep3

theorem clZGate_tCount {n s : Nat} (i : Fin s) (ctrl : Wire) (read : ConstantBit n → Bool) (h : Fin s → Bool) :
    ((clZGate (n := n) i ctrl).instantiate read h).tCount = 0 := by
  simp only [clZGate, Straight.instantiate, AdaptiveCircuit.tCount]
  cases h i <;> simp [ShorECDLP.tCount, tCost]

theorem clZGate_sim {n s : Nat} (y : Wire) (i : Fin s) (ctrl : Wire) (hcy : y ≠ ctrl)
    (read : ConstantBit n → Bool) (h : Fin s → Bool) :
    CatHistSim y read (clZGate (n := n) i ctrl) h
      (fun h' => h' = h) (fun _ _ => True)
      (fun _ st => st) (fun h' st => if h' i then st ctrl else false) := by
  unfold CatHistSim clZGate
  simp only [Straight.instantiate]
  cases hi : h i with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, AdaptiveCircuit.run, List.map]
    refine ⟨[1], .cons ?_ .nil, by simp⟩
    change (let h' := ChallengeMigration.historyAfter s h ([] : List Bool)
      ([] : List Bool).length = s - s ∧ ((1 : ℂ) ≠ 0 → h' = h) ∧
      ∀ t : BasisState, True →
        (((LinearMap.id.comp (Quantum.run ([] : Circuit))).comp
          (Quantum.run ([] : Circuit))).comp (Quantum.run ([] : Circuit))) (Prep y (ket t)) =
        (1 : ℂ) • ((if (if h' i then t ctrl else false) then (-1 : ℂ) else 1) • Prep y (ket t)))
    refine ⟨by simp, fun _ => ChallengeMigration.historyAfter_nil h, fun t _ => ?_⟩
    rw [ChallengeMigration.historyAfter_nil]
    simp [hi, Quantum.run_nil]
  | true =>
    simp only [↓reduceIte, AdaptiveCircuit.run, List.map]
    refine ⟨[1], .cons ?_ .nil, by simp⟩
    change (let h' := ChallengeMigration.historyAfter s h ([] : List Bool)
      ([] : List Bool).length = s - s ∧ ((1 : ℂ) ≠ 0 → h' = h) ∧
      ∀ t : BasisState, True →
        (((LinearMap.id.comp (Quantum.run ([Gate.H ctrl] : Circuit))).comp
          (Quantum.run ([Gate.X ctrl] : Circuit))).comp (Quantum.run ([Gate.H ctrl] : Circuit))) (Prep y (ket t)) =
        (1 : ℂ) • ((if (if h' i then t ctrl else false) then (-1 : ℂ) else 1) • Prep y (ket t)))
    refine ⟨by simp, fun _ => ChallengeMigration.historyAfter_nil h, fun t _ => ?_⟩
    rw [ChallengeMigration.historyAfter_nil]
    have hnw : y ∉ circuitWires ([Gate.H ctrl, Gate.X ctrl, Gate.H ctrl] : Circuit) := by
      simp [circuitWires, gateWires, hcy]
    have hcomp : ∀ ψ : State,
        (((LinearMap.id.comp (Quantum.run ([Gate.H ctrl] : Circuit))).comp
          (Quantum.run ([Gate.X ctrl] : Circuit))).comp
          (Quantum.run ([Gate.H ctrl] : Circuit))) ψ =
        Quantum.run ([Gate.H ctrl, Gate.X ctrl, Gate.H ctrl] : Circuit) ψ := by
      intro ψ; simp [Quantum.run_cons, Quantum.run_nil]
    simp only [hi, ↓reduceIte, one_smul]
    rw [hcomp, prep_circuit y ([Gate.H ctrl, Gate.X ctrl, Gate.H ctrl] : Circuit) hnw (ket t),
      run_HXH_ket ctrl t, map_smul]

theorem CatHistSim.ofClSpec {n s e : Nat} {cl0 cl1 y : Wire}
    (hcl0y : cl0 ≠ y) (hcl1y : cl1 ≠ y)
    {p : Straight n s e} {P : (Fin s → Bool) → (Fin e → Bool) → Prop}
    (hspec : ClSpec cl0 cl1 p P) (read : ConstantBit n → Bool) (h : Fin s → Bool) :
    CatHistSim y read p h (fun h' => P h h')
      (fun _ t => t cl0 = false ∧ t cl1 = false)
      (fun _ t => t) (fun _ _ => false) := by
  obtain ⟨ev, hsd, hpr, hP⟩ := hspec.exists_eval
  obtain ⟨cs, hal, hsum⟩ := hsd.run_ok read h
  refine ⟨cs, ?_, hsum⟩
  have hmem := List.forall₂_iff_get.mp hal
  refine List.forall₂_iff_get.mpr ⟨hmem.1, fun idx h1 h2 => ?_⟩
  obtain ⟨hev, hkr⟩ := hmem.2 idx h1 h2
  have hlen := straight_branch_history_len p read h _ (List.getElem_mem h1)
  refine ⟨hlen, fun hc => by rw [hev hc]; exact hP h, fun t ⟨ht0, ht1⟩ => ?_⟩
  have hsup : SupportedOn (fun st => st cl0 = false ∧ st cl1 = false) (Prep y (ket t)) :=
    fun u hu => ⟨prep_supportedOn_false y cl0 hcl0y t ht0 u hu,
      prep_supportedOn_false y cl1 hcl1y t ht1 u hu⟩
  simpa using hkr (Prep y (ket t)) hsup

theorem CatHistSim.ofLitGate {n s : Nat} (y : Wire) (g : Gate) (hg : y ∉ gateWires g)
    (read : ConstantBit n → Bool) (h : Fin s → Bool)
    (f : BasisState → BasisState) (ph : BasisState → Bool) (V : BasisState → Prop)
    (hact : ∀ t, V t → applyGate g (ket t) = (if ph t then (-1 : ℂ) else 1) • ket (f t)) :
    CatHistSim y read (.gate (.literal g) .done : Straight n s s) h
      (fun h' => h' = h) (fun _ t => V t) (fun _ t => f t) (fun _ t => ph t) := by
  refine ⟨[1], .cons ?_ .nil, by simp⟩
  let emp : List Bool := []
  change (let h' := ChallengeMigration.historyAfter s h emp
    emp.length = s - s ∧ ((1 : ℂ) ≠ 0 → h' = h) ∧
    ∀ t : BasisState, V t → (LinearMap.id.comp (Quantum.run ([g] : Circuit))) (Prep y (ket t)) =
      (1 : ℂ) • ((if ph t then (-1 : ℂ) else 1) • Prep y (ket (f t))))
  refine ⟨by simp [emp], fun _ => ChallengeMigration.historyAfter_nil h, fun t ht => ?_⟩
  have hprep := prep_circuit y ([g] : Circuit) (by simpa [circuitWires] using hg) (ket t)
  simp only [LinearMap.comp_apply, LinearMap.id_apply, one_smul]
  rw [hprep, Quantum.run_singleton, hact t ht, map_smul]

theorem CatHistSim.ofRecordGate {n s : Nat} (y : Wire) (i : Fin s) (g : Gate) (hg : y ∉ gateWires g)
    (read : ConstantBit n → Bool) (h : Fin s → Bool)
    (f : BasisState → BasisState) (ph : BasisState → Bool) (V : BasisState → Prop)
    (hact : ∀ t, V t → applyGate g (ket t) = (if ph t then (-1 : ℂ) else 1) • ket (f t)) :
    CatHistSim y read (.recordGate i true g .done : Straight n s s) h
      (fun h' => h' = h) (fun _ t => V t)
      (fun h' t => if h' i then f t else t)
      (fun h' t => if h' i then ph t else false) := by
  refine ⟨[1], .cons ?_ .nil, by simp⟩
  let emp : List Bool := []
  change (let h' := ChallengeMigration.historyAfter s h emp
    emp.length = s - s ∧ ((1 : ℂ) ≠ 0 → h' = h) ∧
    ∀ t : BasisState, V t →
      (LinearMap.id.comp (Quantum.run (if h i = true then [g] else []))) (Prep y (ket t)) =
      (1 : ℂ) • ((if (if h' i then ph t else false) then (-1 : ℂ) else 1) •
        Prep y (ket (if h' i then f t else t))))
  refine ⟨by simp [emp], fun _ => ChallengeMigration.historyAfter_nil h, fun t ht => ?_⟩
  rw [ChallengeMigration.historyAfter_nil]
  cases hi : h i with
  | false =>
    simp [Quantum.run_nil]
  | true =>
    have hprep := prep_circuit y ([g] : Circuit) (by simpa [circuitWires] using hg) (ket t)
    simp only [↓reduceIte, LinearMap.comp_apply, LinearMap.id_apply, one_smul]
    rw [hprep, Quantum.run_singleton, hact t ht, map_smul]

theorem CatHistSim.ofCompileProg {n s : Nat} (q y : Wire) (P : ECDSAAdd.Program)
    (hq : q ∉ ECDSAAdd.wires P) (hy : y ∉ ECDSAAdd.wires P) (hqy : q ≠ y)
    (hphys : ECDSAAdd.Arithmetic.GatePhysical P)
    (read : ConstantBit n → Bool) (h : Fin s → Bool)
    (V : BasisState → Prop) (f : BasisState → BasisState) (ph : BasisState → Bool)
    (hspec : ∀ (t : BasisState) (m : List Bool), V t →
      (ECDSAAdd.run P m ⟨false, t⟩).phase = ph t ∧
      (ECDSAAdd.run P m ⟨false, t⟩).basis = f t) :
    CatHistSim y read (CatProg.compileProg (n := n) (start := s) q y P).prog h
      (fun _ => True)
      (fun _ t => t q = false ∧ t y = false ∧ V t)
      (fun _ t => f t) (fun _ t => ph t) := by
  obtain ⟨cs, hal, hsum⟩ := CatProg.compileProg_catLitSim (n := n) (start := s) q y P hq hy hqy hphys read h
  refine ⟨cs, ?_, hsum⟩
  have hmem := List.forall₂_iff_get.mp hal
  refine List.forall₂_iff_get.mpr ⟨hmem.1, fun idx h1 h2 => ?_⟩
  obtain ⟨m, _, hkr⟩ := hmem.2 idx h1 h2
  have hlen := straight_branch_history_len _ read h _ (List.getElem_mem h1)
  refine ⟨hlen, fun _ => trivial, fun t ⟨htq, hty, hvt⟩ => ?_⟩
  have hst := hkr ⟨false, t⟩ ⟨htq, hty⟩
  have h0 : Bridge.signedKet ⟨false, t⟩ = ket t := Bridge.signedKet_false t
  obtain ⟨hph, hbs⟩ := hspec t m hvt
  have h1s : Bridge.signedKet (ECDSAAdd.run P m ⟨false, t⟩) =
      (if ph t then (-1 : ℂ) else 1) • ket (f t) := by
    have hst_eq : ECDSAAdd.run P m ⟨false, t⟩ = ⟨ph t, f t⟩ := by
      cases hr : ECDSAAdd.run P m ⟨false, t⟩
      simp only [hr] at hph hbs; congr
    rw [hst_eq]
    cases ph t <;> simp [Bridge.signedKet, Bridge.signedKet_false]
  rw [h0, h1s, map_smul] at hst
  exact hst

theorem CatHistSim.ofNoT {n s : Nat} (y : Wire) (P : ECDSAAdd.Program)
    (hy : y ∉ ECDSAAdd.wires P) (read : ConstantBit n → Bool) (h : Fin s → Bool)
    (V : BasisState → Prop) (f : BasisState → BasisState) (ph : BasisState → Bool)
    (hspec : ∀ (t : BasisState) (m : List Bool), V t →
      (ECDSAAdd.run P m ⟨false, t⟩).phase = ph t ∧
      (ECDSAAdd.run P m ⟨false, t⟩).basis = f t) :
    CatHistSim y read (CatProg.noT (n := n) (start := s) P).prog h
      (fun _ => True) (fun _ t => V t) (fun _ t => f t) (fun _ t => ph t) := by
  obtain ⟨cs, hal, hsum⟩ := CatProg.noT_catLitSim (n := n) (start := s) y P hy read h
  refine ⟨cs, ?_, hsum⟩
  have hmem := List.forall₂_iff_get.mp hal
  refine List.forall₂_iff_get.mpr ⟨hmem.1, fun idx h1 h2 => ?_⟩
  obtain ⟨m, _, hkr⟩ := hmem.2 idx h1 h2
  have hlen := straight_branch_history_len _ read h _ (List.getElem_mem h1)
  refine ⟨hlen, fun _ => trivial, fun t hvt => ?_⟩
  have hst := hkr ⟨false, t⟩ trivial
  have h0 : Bridge.signedKet ⟨false, t⟩ = ket t := Bridge.signedKet_false t
  obtain ⟨hph, hbs⟩ := hspec t m hvt
  have h1s : Bridge.signedKet (ECDSAAdd.run P m ⟨false, t⟩) =
      (if ph t then (-1 : ℂ) else 1) • ket (f t) := by
    have hst_eq : ECDSAAdd.run P m ⟨false, t⟩ = ⟨ph t, f t⟩ := by
      cases hr : ECDSAAdd.run P m ⟨false, t⟩
      simp only [hr] at hph hbs; congr
    rw [hst_eq]
    cases ph t <;> simp [Bridge.signedKet, Bridge.signedKet_false]
  rw [h0, h1s, map_smul] at hst
  exact hst

theorem CatHistSim.ofSampleUniformBits {n : Nat} (y w : Wire) (hwy : w ≠ y) (m s : Nat)
    (read : ConstantBit n → Bool) (h : Fin s → Bool) :
    CatHistSim y read (sampleUniformBits (n := n) w m s) h
      (fun _ => True) (fun _ t => t w = false) (fun _ t => t) (fun _ _ => false) := by
  have hrun := sampleUniformBits_run (n := n) w m s read h
  let α : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ m
  let cs : List ℂ := (fourierOutcomes m).map (fun _ => α)
  have hsum : (cs.map Complex.normSq).sum = 1 := by
    have hnsq : Complex.normSq α = (1 / 2 : ℝ) ^ m := by
      simp only [α, map_pow, Complex.normSq_ofReal]
      congr 1
      have h2 : Real.sqrt 2 ≠ 0 := by positivity
      field_simp; nlinarith [Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
    have hlen : (fourierOutcomes m).length = 2 ^ m := fourierOutcomes_length m
    have hconst : ∀ (l : List (List Bool)) (r : ℝ), (l.map (fun _ => r)).sum = (l.length : ℝ) * r := by
      intro l r; induction l with
      | nil => simp
      | cons _ tl ih => simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one, ih]; ring
    simp only [cs, List.map_map, Function.comp_def, hnsq, hconst, hlen]
    push_cast; rw [one_div, inv_pow]; exact mul_inv_cancel₀ (by positivity)
  refine ⟨cs, ?_, hsum⟩
  have hmem := List.forall₂_iff_get.mp hrun
  refine List.forall₂_iff_get.mpr ⟨by simp [cs, hmem.1], fun idx h1 h2 => ?_⟩
  have h1' : idx < (fourierOutcomes m).length := by simpa [cs] using h2
  obtain ⟨_, hkr⟩ := hmem.2 idx h1 h1'
  have hlen := straight_branch_history_len _ read h _ (List.getElem_mem h1)
  have hcs_idx : cs.get ⟨idx, h2⟩ = α := by simp [cs]
  dsimp only
  rw [hcs_idx]
  refine ⟨hlen, fun _ => trivial, fun t htw => ?_⟩
  have h1 := hkr (Prep y (ket t)) (prep_supportedOn_false y w hwy t htw)
  simpa [α] using h1

/-! ### `xMeasureReg`: X-basis Register Measurement & Reset into History -/

/-- Measure every wire of `ws` in the X-basis, resetting it to `|0⟩` and recording its
    outcomes into history slots `[s, s + ws.length)`. `0` T-model, `0` gateSlots. -/
def xMeasureReg {n : Nat} : (ws : List Wire) → (s : Nat) → Straight n s (s + ws.length)
  | [], s => .done
  | w :: ws, s =>
    castStraight (by simp only [List.length_cons]; omega) (.measure w (xMeasureReg ws (s + 1)))

theorem xMeasureReg_wf {n : Nat} (ws : List Wire) : ∀ s, (xMeasureReg (n := n) ws s).WellFormed := by
  induction ws with
  | nil => intro s; trivial
  | cons w ws ih =>
    intro s
    have hcast : ∀ {e1 e2} (heq : e1 = e2) (p : Straight n s e1), (castStraight heq p).WellFormed ↔ p.WellFormed := by
      intro e1 e2 heq p; subst heq; rfl
    rw [xMeasureReg, hcast]; exact ih (s + 1)

theorem xMeasureReg_tCount {n : Nat} (ws : List Wire) :
    ∀ s read h, ((xMeasureReg (n := n) ws s).instantiate read h).tCount = 0 := by
  induction ws with
  | nil => intro s read h; rfl
  | cons w ws ih =>
    intro s read h
    have h0 := ih (s + 1) read (Fin.lastCases false h)
    have h1 := ih (s + 1) read (Fin.lastCases true h)
    have hcast : ∀ {e1 e2} (heq : e1 = e2) (p : Straight n s e1),
        ((castStraight heq p).instantiate read h).tCount = (p.instantiate read h).tCount := by
      intro e1 e2 heq p; subst heq; rfl
    rw [xMeasureReg, hcast]
    simp only [Straight.instantiate, AdaptiveCircuit.tCount, h0, h1, max_self]

theorem xMeasureReg_slots {n : Nat} (ws : List Wire) :
    ∀ s, (xMeasureReg (n := n) ws s).gateSlots = 0 := by
  induction ws with
  | nil => intro s; rfl
  | cons w ws ih =>
    intro s
    have hcast : ∀ {e1 e2} (heq : e1 = e2) (p : Straight n s e1),
        (castStraight heq p).gateSlots = p.gateSlots := by
      intro e1 e2 heq p; subst heq; rfl
    rw [xMeasureReg, hcast]; exact ih (s + 1)

theorem xMeasureReg_removed {n : Nat} (cutoff : Nat) (ws : List Wire) :
    ∀ s, removed cutoff (xMeasureReg (n := n) ws s) = 0 := by
  induction ws with
  | nil => intro s; rfl
  | cons w ws ih =>
    intro s
    have hcast : ∀ {e1 e2} (heq : e1 = e2) (p : Straight n s e1),
        removed cutoff (castStraight heq p) = removed cutoff p := by
      intro e1 e2 heq p; subst heq; rfl
    rw [xMeasureReg, hcast]; exact ih (s + 1)

theorem xMeasureReg_wires {n : Nat} (ws : List Wire) :
    ∀ s, ChallengeMigration.straightWires (xMeasureReg (n := n) ws s) ⊆ ws := by
  induction ws with
  | nil => intro s u hu; cases hu
  | cons w ws ih =>
    intro s u hu
    have hcast : ∀ {e1 e2} (heq : e1 = e2) (p : Straight n s e1),
        ChallengeMigration.straightWires (castStraight heq p) = ChallengeMigration.straightWires p := by
      intro e1 e2 heq p; subst heq; rfl
    rw [xMeasureReg, hcast] at hu
    simp only [ChallengeMigration.straightWires, List.mem_cons] at hu ⊢
    rcases hu with rfl | hu
    · exact Or.inl rfl
    · exact Or.inr (ih (s + 1) hu)

/-- Zero out all wires in `ws` on a basis state `t`. -/
def zeroWires : List Wire → BasisState → BasisState
  | [], t => t
  | w :: ws, t => zeroWires ws (t[w ↦ false])

theorem zeroWires_outside (ws : List Wire) (t : BasisState) (u : Wire) (hu : u ∉ ws) :
    zeroWires ws t u = t u := by
  induction ws generalizing t with
  | nil => rfl
  | cons w ws ih =>
    have hne : u ≠ w := fun e => hu (e ▸ List.mem_cons_self)
    rw [zeroWires, ih _ (fun hm => hu (List.mem_cons_of_mem _ hm))]
    simp [upd, hne]

theorem zeroWires_mem (ws : List Wire) (t : BasisState) (u : Wire) (hu : u ∈ ws) :
    zeroWires ws t u = false := by
  induction ws generalizing t with
  | nil => cases hu
  | cons w ws ih =>
    simp only [List.mem_cons] at hu
    rcases hu with rfl | hu
    · by_cases hm : u ∈ ws
      · exact ih _ hm
      · rw [zeroWires, zeroWires_outside ws _ u hm]; simp
    · exact ih _ hu

/-- Parity of `⨁_i (t ws[i] && h' (slot i))` for `xMeasureReg ws s`. -/
def xMeasDot : (ws : List Wire) → (s e : Nat) → (s + ws.length ≤ e) → (Fin e → Bool) → BasisState → Bool
  | [], _, _, _, _, _ => false
  | w :: ws, s, e, hle, h', t =>
    (t w && h' ⟨s, by simp only [List.length_cons] at hle; omega⟩) ^^
      xMeasDot ws (s + 1) e (by simp only [List.length_cons] at hle; omega) h' (t[w ↦ false])

theorem xMeasDot_eq_clVecDot (ws : List Wire) (hnd : ws.Nodup) (s e : Nat) (hle : s + ws.length ≤ e)
    (v : ClVec ws.length e) (h' : Fin e → Bool) (t : BasisState)
    (hmatch : ∀ i : Fin ws.length, t (ws[i.val]) = h' (v i)) :
    xMeasDot ws s e hle h' t =
      clVecDot v (slotVec ws.length s 0 1 e (fun i => by omega)) h' := by
  induction ws generalizing s t with
  | nil => rfl
  | cons w ws ih =>
    obtain ⟨hw_not, hnd'⟩ := List.nodup_cons.mp hnd
    simp only [xMeasDot, clVecDot]
    have h0 : t w = h' (v 0) := hmatch ⟨0, by simp⟩
    have hrest : xMeasDot ws (s + 1) e (by simp only [List.length_cons] at hle; omega) h' (t[w ↦ false]) =
        clVecDot (fun i => v i.succ)
          (slotVec ws.length (s + 1) 0 1 e (fun i => by simp only [List.length_cons] at hle; omega)) h' := by
      apply ih hnd' (s + 1) (by simp only [List.length_cons] at hle; omega) (fun i => v i.succ) (t[w ↦ false])
      intro i
      have hne : ws[i.val] ≠ w := fun e => hw_not (e ▸ List.getElem_mem i.isLt)
      simpa [upd, hne] using hmatch i.succ
    have hslot_eq : clVecDot (fun i => v i.succ)
        (fun i => slotVec (w :: ws).length s 0 1 e (fun j => by omega) i.succ) h' =
        clVecDot (fun i => v i.succ)
          (slotVec ws.length (s + 1) 0 1 e (fun j => by simp only [List.length_cons] at hle; omega)) h' := by
      have hcongr : ∀ {m : Nat} (a b1 b2 : ClVec m e), (∀ i, b1 i = b2 i) → clVecDot a b1 h' = clVecDot a b2 h' := by
        intro m; induction m with
        | zero => intro _ _ _ _; rfl
        | succ m ihm =>
          intro a b1 b2 hb; simp only [clVecDot, hb 0]; exact congrArg _ (ihm _ _ _ (fun i => hb i.succ))
      exact hcongr _ _ _ (fun i => Fin.ext (by simp [slotVec]; omega))
    have hslot0 : h' ⟨s, by simp only [List.length_cons] at hle; omega⟩ =
        h' (slotVec (w :: ws).length s 0 1 e (fun j => by omega) 0) :=
      congrArg h' (Fin.ext (by simp [slotVec]))
    rw [h0, hrest, ← hslot_eq, hslot0]

theorem xResetKraus_prep_ket (y w : Wire) (hwy : w ≠ y) (out : Bool) (t : BasisState) :
    xResetKraus w out (Prep y (ket t)) =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) •
        ((if t w && out then (-1 : ℂ) else 1) • Prep y (ket (t[w ↦ false]))) := by
  have h1 : xResetKraus w out (Prep y (ket t)) = Prep y (xResetKraus w out (ket t)) :=
    Catalyst.prepare_reset y w hwy.symm out (ket t)
  rw [h1, xResetKraus_ket]
  cases tw : t w <;> cases out <;> simp [xResetCoeff, map_smul, smul_smul]

theorem xMeasureReg_sim {n : Nat} (y : Wire) (ws : List Wire) (hy : y ∉ ws)
    (read : ConstantBit n → Bool) :
    ∀ (s : Nat) (h : Fin s → Bool),
      CatHistSim y read (xMeasureReg (n := n) ws s) h
        (fun _ => True) (fun _ _ => True)
        (fun _ t => zeroWires ws t)
        (fun h' t => xMeasDot ws s (s + ws.length) le_rfl h' t) := by
  induction ws with
  | nil =>
    intro s h
    exact (CatHistSim.ofDone y read h).weaken (fun _ _ _ => trivial) (fun _ _ _ _ => trivial) (fun _ _ _ _ _ => ⟨rfl, rfl⟩)
  | cons w ws ih =>
    intro s h
    have hwy : w ≠ y := fun e => hy (e ▸ List.mem_cons_self)
    have hy' : y ∉ ws := fun hm => hy (List.mem_cons_of_mem _ hm)
    let s2 : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
    have hscale : Complex.normSq s2 = 1 / 2 := by
      simp only [s2, Complex.normSq_ofReal]
      have h2 : Real.sqrt 2 ≠ 0 := by positivity
      field_simp; nlinarith [Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
    obtain ⟨cs0, al0, hm0⟩ := ih hy' (s + 1) (Fin.lastCases false h)
    obtain ⟨cs1, al1, hm1⟩ := ih hy' (s + 1) (Fin.lastCases true h)
    have hinner : CatHistSim y read (.measure w (xMeasureReg (n := n) ws (s + 1))) h
        (fun _ => True) (fun _ _ => True)
        (fun _ t => zeroWires (w :: ws) t)
        (fun h' t => xMeasDot (w :: ws) s (s + 1 + ws.length) (by simp; omega) h' t) := by
      refine ⟨cs0.map (s2 * ·) ++ cs1.map (s2 * ·), ?_, ?_⟩
      · have hstep (out : Bool) {cs : List ℂ}
            (hal : List.Forall₂
              (fun b c =>
                let h' := ChallengeMigration.historyAfter (s + 1 + ws.length) (Fin.lastCases out h) b.history
                b.history.length = s + 1 + ws.length - (s + 1) ∧
                (c ≠ 0 → True) ∧
                ∀ t : BasisState, True →
                  b.kraus (Prep y (ket t)) =
                    c • ((if xMeasDot ws (s + 1) (s + 1 + ws.length) le_rfl h' t then (-1 : ℂ) else 1) •
                      Prep y (ket (zeroWires ws t))))
              ((xMeasureReg (n := n) ws (s + 1)).instantiate read (Fin.lastCases out h)).run cs) :
            List.Forall₂
              (fun b c =>
                let h' := ChallengeMigration.historyAfter (s + 1 + ws.length) h b.history
                b.history.length = s + 1 + ws.length - s ∧
                (c ≠ 0 → True) ∧
                ∀ t : BasisState, True →
                  b.kraus (Prep y (ket t)) =
                    c • ((if xMeasDot (w :: ws) s (s + 1 + ws.length) (by simp; omega) h' t then (-1 : ℂ) else 1) •
                      Prep y (ket (zeroWires (w :: ws) t))))
              (((xMeasureReg (n := n) ws (s + 1)).instantiate read (Fin.lastCases out h)).run.map
                (preBranchQ (some out) (xResetKraus w out)))
              (cs.map (s2 * ·)) := by
          rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
          refine hal.imp (fun b c ⟨hlen, _, hkr⟩ => ?_)
          have hha : ChallengeMigration.historyAfter (s + 1 + ws.length) h (out :: b.history) =
              ChallengeMigration.historyAfter (s + 1 + ws.length) (Fin.lastCases out h) b.history :=
            (ChallengeMigration.historyAfter_cons h out b.history).symm
          have hout : ChallengeMigration.historyAfter (s + 1 + ws.length) h (out :: b.history) ⟨s, by omega⟩ = out := by
            have hn := historyAfter_new (e := s + 1 + ws.length) h (out :: b.history) 0 (by simp) (by omega)
            simpa using hn
          dsimp only
          refine ⟨by simp [preBranchQ, hlen]; omega, fun _ => trivial, fun t _ => ?_⟩
          simp only [preBranchQ, Option.toList_some, List.singleton_append,
            LinearMap.comp_apply, zeroWires, xMeasDot]
          rw [xResetKraus_prep_ket y w hwy out t, map_smul, map_smul, hkr (t[w ↦ false]) trivial, ← hha]
          simp only [hout]
          cases hd : xMeasDot ws (s + 1) (s + 1 + ws.length) le_rfl
              (ChallengeMigration.historyAfter (s + 1 + ws.length) h (out :: b.history)) (t[w ↦ false]) <;>
            cases tw : t w <;> cases out <;>
            simp [tw, hd, s2, smul_smul, mul_comm, mul_left_comm, mul_assoc]
        exact forall₂_append_q (hstep false al0) (hstep true al1)
      · have hmul (l : List ℂ) : (l.map (fun x => Complex.normSq (s2 * x))).sum =
            Complex.normSq s2 * (l.map Complex.normSq).sum := by
          induction l with
          | nil => simp
          | cons x xs ihx =>
            simp only [List.map_cons, List.sum_cons]
            rw [map_mul, ihx, mul_add]
        simp only [List.map_append, List.sum_append, List.map_map, Function.comp_def, hmul, hscale, hm0, hm1]
        ring
    refine (CatHistSim.castEnd (show s + 1 + ws.length = s + (w :: ws).length by simp; omega) hinner).weaken
      (fun _ _ _ => trivial) (fun _ _ _ _ => trivial) (fun h' t _ _ _ => ?_)
    have hcast_dot : ∀ (l : List Wire) (s0 e1 e2 : Nat) (h1 : s0 + l.length ≤ e1) (heq : e1 = e2)
        (h' : Fin e2 → Bool) (t0 : BasisState),
        xMeasDot l s0 e1 h1 (fun i => h' (Fin.cast heq i)) t0 =
          xMeasDot l s0 e2 (heq ▸ h1) h' t0 := by
      intro l s0 e1 e2 h1 heq h' t0; subst heq; rfl
    have hne1 : s + 1 + ws.length = s + (w :: ws).length := by simp; omega
    exact ⟨rfl, hcast_dot (w :: ws) s (s + 1 + ws.length) (s + (w :: ws).length) (by simp; omega) hne1 h' t⟩

/-! ## Section 2. Classical-Controlled Word Ops & Babbush/Gidney `unaryIter` -/

/-- Classical-controlled `X` on register `ws` conditioned on `ClVec ws.length s`.
    `0` T-model gates, `ws.length` gateSlots, `0` measurements. -/
def clLoadWord {n s : Nat} : (ws : List Wire) → ClVec ws.length s → Straight n s s
  | [], _ => .done
  | w :: ws, v => .recordGate (v 0) true (.X w) (clLoadWord ws (fun i => v i.succ))

/-- Classical-controlled `CX ctrl w` on register `ws` conditioned on `ClVec ws.length s`.
    `0` T-model gates, `ws.length` gateSlots, `0` measurements. -/
def clCXWord {n s : Nat} (ctrl : Wire) : (ws : List Wire) → ClVec ws.length s → Straight n s s
  | [], _ => .done
  | w :: ws, v => .recordGate (v 0) true (.CX ctrl w) (clCXWord ctrl ws (fun i => v i.succ))

theorem clLoadWord_wf {n s : Nat} (ws : List Wire) (v : ClVec ws.length s) :
    (clLoadWord (n := n) ws v).WellFormed := by
  induction ws with
  | nil => trivial
  | cons w ws ih => exact ⟨trivial, ih _⟩

theorem clLoadWord_tCount {n s : Nat} (ws : List Wire) (v : ClVec ws.length s)
    (read : ConstantBit n → Bool) (h : Fin s → Bool) :
    ((clLoadWord (n := n) ws v).instantiate read h).tCount = 0 := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    simp only [clLoadWord, Straight.instantiate, AdaptiveCircuit.tCount, ih]
    split_ifs <;> rfl

theorem clLoadWord_slots {n s : Nat} (ws : List Wire) (v : ClVec ws.length s) :
    (clLoadWord (n := n) ws v).gateSlots = ws.length := by
  induction ws with
  | nil => rfl
  | cons w ws ih => simp [clLoadWord, Straight.gateSlots, ih]; omega

theorem clLoadWord_removed {n s : Nat} (cutoff : Nat) (ws : List Wire) (v : ClVec ws.length s) :
    removed cutoff (clLoadWord (n := n) ws v) = 0 := by
  induction ws with
  | nil => rfl
  | cons w ws ih => simpa [clLoadWord, removed, largePhase] using ih (fun i => v i.succ)

theorem clLoadWord_wires {n s : Nat} (ws : List Wire) (v : ClVec ws.length s) :
    ChallengeMigration.straightWires (clLoadWord (n := n) ws v) ⊆ ws := by
  induction ws with
  | nil => intro u hu; cases hu
  | cons w ws ih =>
    intro u hu
    simp only [clLoadWord, ChallengeMigration.straightWires, gateWires, List.singleton_append,
      List.mem_cons] at hu ⊢
    rcases hu with rfl | hu
    · exact Or.inl rfl
    · exact Or.inr (ih _ hu)

theorem clCXWord_wf {n s : Nat} (ctrl : Wire) (ws : List Wire) (v : ClVec ws.length s)
    (hc : ctrl ∉ ws) :
    (clCXWord (n := n) ctrl ws v).WellFormed := by
  induction ws with
  | nil => trivial
  | cons w ws ih =>
    have hne : ctrl ≠ w := fun e => hc (e ▸ List.mem_cons_self)
    exact ⟨hne, ih _ (fun hm => hc (List.mem_cons_of_mem _ hm))⟩

theorem clCXWord_tCount {n s : Nat} (ctrl : Wire) (ws : List Wire) (v : ClVec ws.length s)
    (read : ConstantBit n → Bool) (h : Fin s → Bool) :
    ((clCXWord (n := n) ctrl ws v).instantiate read h).tCount = 0 := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    simp only [clCXWord, Straight.instantiate, AdaptiveCircuit.tCount, ih]
    split_ifs <;> rfl

theorem clCXWord_slots {n s : Nat} (ctrl : Wire) (ws : List Wire) (v : ClVec ws.length s) :
    (clCXWord (n := n) ctrl ws v).gateSlots = ws.length := by
  induction ws with
  | nil => rfl
  | cons w ws ih => simp [clCXWord, Straight.gateSlots, ih]; omega

theorem clCXWord_removed {n s : Nat} (cutoff : Nat) (ctrl : Wire) (ws : List Wire) (v : ClVec ws.length s) :
    removed cutoff (clCXWord (n := n) ctrl ws v) = 0 := by
  induction ws with
  | nil => rfl
  | cons w ws ih => simpa [clCXWord, removed, largePhase] using ih (fun i => v i.succ)

theorem clCXWord_wires {n s : Nat} (ctrl : Wire) (ws : List Wire) (v : ClVec ws.length s) :
    ChallengeMigration.straightWires (clCXWord (n := n) ctrl ws v) ⊆ ctrl :: ws := by
  induction ws with
  | nil => intro u hu; cases hu
  | cons w ws ih =>
    intro u hu
    simp only [clCXWord, ChallengeMigration.straightWires, gateWires, List.cons_append,
      List.nil_append, List.mem_cons] at hu ⊢
    rcases hu with rfl | rfl | hu
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · rcases List.mem_cons.mp (ih _ hu) with rfl | hm
      · exact Or.inl rfl
      · exact Or.inr (Or.inr hm)

/-- Bitwise XOR of `ws` with `v` under history `h` (gated by `cond : Bool`). -/
def xorWordBasis (cond : Bool) : {s : Nat} → (ws : List Wire) → ClVec ws.length s → (Fin s → Bool) → BasisState → BasisState
  | _, [], _, _, t => t
  | _, w :: ws, v, h, t =>
    xorWordBasis cond ws (fun i => v i.succ) h (if cond && h (v 0) then t[w ↦ !t w] else t)

theorem xorWordBasis_false {s : Nat} (ws : List Wire) (v : ClVec ws.length s) (h : Fin s → Bool) (t : BasisState) :
    xorWordBasis false ws v h t = t := by
  induction ws generalizing t with
  | nil => rfl
  | cons w ws ih => simpa [xorWordBasis] using ih (fun i => v i.succ) t

theorem xorWordBasis_outside {s : Nat} (cond : Bool) (ws : List Wire) (v : ClVec ws.length s)
    (h : Fin s → Bool) (t : BasisState) (u : Wire) (hu : u ∉ ws) :
    xorWordBasis cond ws v h t u = t u := by
  induction ws generalizing t with
  | nil => rfl
  | cons w ws ih =>
    have hne : u ≠ w := fun e => hu (e ▸ List.mem_cons_self)
    have hu' : u ∉ ws := fun hm => hu (List.mem_cons_of_mem _ hm)
    simp only [xorWordBasis]
    rw [ih (fun i => v i.succ) _ hu']
    split_ifs <;> simp [upd, hne]

theorem xorWordBasis_mem_zero {s : Nat} (ws : List Wire) (hnd : ws.Nodup)
    (v : ClVec ws.length s) (h : Fin s → Bool) (t : BasisState)
    (h0 : ∀ w ∈ ws, t w = false) (i : Fin ws.length) :
    xorWordBasis true ws v h t (ws[i.val]) = h (v i) := by
  induction ws generalizing t with
  | nil => exact Fin.elim0 i
  | cons w ws ih =>
    obtain ⟨hw_not, hnd'⟩ := List.nodup_cons.mp hnd
    cases i using Fin.cases with
    | zero =>
      simp only [xorWordBasis, Bool.true_and, Fin.val_zero, List.getElem_cons_zero]
      rw [xorWordBasis_outside true ws (fun j => v j.succ) h _ w hw_not]
      have htw : t w = false := h0 w List.mem_cons_self
      cases h (v 0) <;> simp [htw]
    | succ j =>
      simp only [xorWordBasis, Bool.true_and, Fin.val_succ, List.getElem_cons_succ]
      apply ih hnd' (fun k => v k.succ)
      intro u hu
      have hne : u ≠ w := fun e => hw_not (e ▸ hu)
      split_ifs <;> simp [upd, hne, h0 u (List.mem_cons_of_mem _ hu)]

theorem ecdsa_regValue_cons (w : Wire) (ws : List Wire) (st : BasisState) :
    ECDSAAdd.regValue (w :: ws) st = (if st w then 1 else 0) + 2 * ECDSAAdd.regValue ws st := rfl

theorem xorWordBasis_regValue_zero {s : Nat} (ws : List Wire) (hnd : ws.Nodup)
    (v : ClVec ws.length s) (h : Fin s → Bool) (t : BasisState)
    (h0 : ∀ w ∈ ws, t w = false) :
    ECDSAAdd.regValue ws (xorWordBasis true ws v h t) = clVecVal v h := by
  induction ws generalizing t with
  | nil => rfl
  | cons w ws ih =>
    obtain ⟨hw_not, hnd'⟩ := List.nodup_cons.mp hnd
    have htw : t w = false := h0 w List.mem_cons_self
    simp only [xorWordBasis, Bool.true_and, ecdsa_regValue_cons, clVecVal]
    have hhead : xorWordBasis true ws (fun i => v i.succ) h (if h (v 0) then t[w ↦ !t w] else t) w = h (v 0) := by
      rw [xorWordBasis_outside true ws (fun i => v i.succ) h _ w hw_not]
      cases h (v 0) <;> simp [htw]
    have htail : ECDSAAdd.regValue ws (xorWordBasis true ws (fun i => v i.succ) h (if h (v 0) then t[w ↦ !t w] else t)) =
        clVecVal (fun i => v i.succ) h := by
      apply ih hnd' (fun i => v i.succ)
      intro u hu
      have hne : u ≠ w := fun e => hw_not (e ▸ hu)
      split_ifs <;> simp [upd, hne, h0 u (List.mem_cons_of_mem _ hu)]
    rw [hhead, htail]
    cases h (v 0) <;> simp

theorem clLoadWord_sim {n s : Nat} (y : Wire) (ws : List Wire) (hy : y ∉ ws)
    (v : ClVec ws.length s) (read : ConstantBit n → Bool) (h : Fin s → Bool) :
    CatHistSim y read (clLoadWord (n := n) ws v) h
      (fun h' => h' = h) (fun _ _ => True)
      (fun h' t => xorWordBasis true ws v h' t) (fun _ _ => false) := by
  induction ws with
  | nil => exact CatHistSim.ofDone y read h
  | cons w ws ih =>
    have hwy : y ≠ w := fun e => hy (e ▸ List.mem_cons_self)
    have hy' : y ∉ ws := fun hm => hy (List.mem_cons_of_mem _ hm)
    have hstep : clLoadWord (n := n) (w :: ws) v =
        (Straight.recordGate (v 0) true (.X w) .done).append (clLoadWord ws (fun i => v i.succ)) := rfl
    rw [hstep]
    refine CatHistSim.seq
      (CatHistSim.ofRecordGate y (v 0) (.X w) (by simp [gateWires, hwy]) read h
        (fun t => t[w ↦ !t w]) (fun _ => false) (fun _ => True)
        (fun t _ => by simp only [applyGate_X_ket, Bool.false_eq_true, ↓reduceIte, one_smul]))
      (fun h1 _ heq => heq ▸ ih hy' (fun i => v i.succ))
      (fun _ h2 _ _ h1eq h2eq => h2eq.trans h1eq)
      (fun _ _ _ _ _ _ => trivial)
      (fun _ _ _ _ _ _ _ => trivial)
      (fun h1 h2 t _ _ h1eq h2eq _ => by
        subst h1eq; subst h2eq
        simp [xorWordBasis])

theorem clCXWord_sim {n s : Nat} (y ctrl : Wire) (hcy : y ≠ ctrl) (ws : List Wire)
    (hy : y ∉ ws) (hc : ctrl ∉ ws)
    (v : ClVec ws.length s) (read : ConstantBit n → Bool) (h : Fin s → Bool) :
    CatHistSim y read (clCXWord (n := n) ctrl ws v) h
      (fun h' => h' = h) (fun _ _ => True)
      (fun h' t => xorWordBasis (t ctrl) ws v h' t) (fun _ _ => false) := by
  induction ws with
  | nil => exact CatHistSim.ofDone y read h
  | cons w ws ih =>
    have hwy : y ≠ w := fun e => hy (e ▸ List.mem_cons_self)
    have hcw : ctrl ≠ w := fun e => hc (e ▸ List.mem_cons_self)
    have hy' : y ∉ ws := fun hm => hy (List.mem_cons_of_mem _ hm)
    have hc' : ctrl ∉ ws := fun hm => hc (List.mem_cons_of_mem _ hm)
    have hstep : clCXWord (n := n) ctrl (w :: ws) v =
        (Straight.recordGate (v 0) true (.CX ctrl w) .done).append (clCXWord ctrl ws (fun i => v i.succ)) := rfl
    rw [hstep]
    refine CatHistSim.seq
      (CatHistSim.ofRecordGate y (v 0) (.CX ctrl w) (by simp [gateWires, hcy, hwy]) read h
        (fun t => if t ctrl then t[w ↦ !t w] else t) (fun _ => false) (fun _ => True)
        (fun t _ => by
          simp only [applyGate_CX_ket, Bool.false_eq_true, ↓reduceIte, one_smul]
          cases hc0 : t ctrl
          · simp only [Bool.false_eq_true, ↓reduceIte, Bool.xor_false]
            have : t[w ↦ t w] = t := by funext u; by_cases hu : u = w <;> simp [upd, hu]
            rw [this]
          · simp))
      (fun h1 _ heq => heq ▸ ih hy' hc' (fun i => v i.succ))
      (fun _ h2 _ _ h1eq h2eq => h2eq.trans h1eq)
      (fun _ _ _ _ _ _ => trivial)
      (fun _ _ _ _ _ _ _ => trivial)
      (fun h1 h2 t _ _ h1eq h2eq _ => by
        rw [h2eq, h1eq]
        have hctrl : (if h (v 0) then if t ctrl then t[w ↦ !t w] else t else t) ctrl = t ctrl := by
          cases hv0 : h (v 0) <;> cases tc0 : t ctrl <;> simp [upd, hcw, tc0]
        rw [hctrl]
        cases tc : t ctrl <;> cases hv : h (v 0) <;> simp [xorWordBasis, tc, hv])

/-! ### Babbush / Gidney Unary QROM Iterator (`unaryIterSome`, `unaryIterRoot`) -/

/-- MSB-first unsigned value of a wire list `addrs`. -/
def msbVal : List Wire → BasisState → Nat
  | [], _ => 0
  | a :: rest, t => (if t a then 2 ^ rest.length else 0) + msbVal rest t

theorem msbVal_lt (addrs : List Wire) (t : BasisState) : msbVal addrs t < 2 ^ addrs.length := by
  induction addrs with
  | nil => simp [msbVal]
  | cons a rest ih =>
    simp only [msbVal, List.length_cons, pow_succ']
    cases t a <;> simp <;> omega

theorem msbVal_congr (addrs : List Wire) (t1 t2 : BasisState)
    (heq : ∀ w ∈ addrs, t1 w = t2 w) : msbVal addrs t1 = msbVal addrs t2 := by
  induction addrs with
  | nil => rfl
  | cons a rest ih =>
    simp only [msbVal, heq a List.mem_cons_self, ih (fun w hw => heq w (List.mem_cons_of_mem _ hw))]

theorem msbVal_reverse (ws : List Wire) (t : BasisState) :
    msbVal ws.reverse t = ECDSAAdd.regValue ws t := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    have happ : ∀ (l : List Wire) (x : Wire),
        msbVal (l ++ [x]) t = 2 * msbVal l t + (if t x then 1 else 0) := by
      intro l x; induction l with
      | nil => simp [msbVal]
      | cons a l ihl =>
        simp only [List.cons_append, msbVal, List.length_append, List.length_singleton, pow_succ', ihl]
        by_cases hta : t a <;> (simp [hta]; try omega)
    simp only [List.reverse_cons, happ, ih, ecdsa_regValue_cons]
    by_cases htw : t w <;> (simp [htw]; try omega)

private theorem funcUpdate_eq_upd (st : BasisState) (w : Wire) (v : Bool) :
    Function.update st w v = st[w ↦ v] := by
  funext u; by_cases hu : u = w <;> simp [upd, Function.update, hu]

def mkAndFwdProg (c a t : Wire) : ECDSAAdd.Program :=
  List.cons (ECDSAAdd.Instr.CCX c a t) List.nil

def mkAndUncompProg (c a t : Wire) : ECDSAAdd.Program :=
  let c0 : List ECDSAAdd.Correction := List.nil
  let c1 : List ECDSAAdd.Correction := List.cons (ECDSAAdd.Correction.CZ c a) List.nil
  List.cons (ECDSAAdd.Instr.measureX t c0 c1) List.nil

/-- Forward Gidney AND `t ← c ∧ a` (`1` Toffoli = `4` T-gates, `1` measurement). -/
def andFwd {n s : Nat} (q y c a t : Wire) : Straight n s (s + 1) :=
  if hca : c = a then
    .measure t .done
  else
    castStraight (by
      have hf := CatProg.compileProg_finish (n := n) (start := s) q y (mkAndFwdProg c a t)
      have hm : ECDSAAdd.measurementCount (mkAndFwdProg c a t) = 0 := rfl
      have ht : ECDSAAdd.toffoliCount (ECDSAAdd.Baselines.normalizeProgram (mkAndFwdProg c a t)) = 1 := by
        simp [mkAndFwdProg, ECDSAAdd.Baselines.normalizeProgram, ECDSAAdd.Baselines.normalizeInstr,
          ECDSAAdd.toffoliCount, hca]
      omega)
      (CatProg.compileProg (n := n) (start := s) q y (mkAndFwdProg c a t)).prog

/-- Measurement-based Gidney AND uncompute (`0` Toffolis, `1` measurement). -/
def andUncomp {n s : Nat} (c a t : Wire) : Straight n s (s + 1) :=
  castStraight (by
    have hf := CatProg.noT_finish (n := n) (start := s) (mkAndUncompProg c a t)
    have hm : ECDSAAdd.measurementCount (mkAndUncompProg c a t) = 1 := rfl
    omega)
    (CatProg.noT (n := n) (start := s) (mkAndUncompProg c a t)).prog

theorem andFwd_wf {n s : Nat} (q y c a t : Wire)
    (hnd : ([q, y, c, a, t] : List Wire).Nodup) : (andFwd (n := n) (s := s) q y c a t).WellFormed := by
  have hmem := List.nodup_cons.mp hnd
  have hmem2 := List.nodup_cons.mp hmem.2
  have hmem3 := List.nodup_cons.mp hmem2.2
  have hmem4 := List.nodup_cons.mp hmem3.2
  have hca : c ≠ a := fun e => hmem3.1 (by simp [e])
  have hcast : ∀ {e1 e2} (heq : e1 = e2) (p : Straight n s e1), (castStraight heq p).WellFormed ↔ p.WellFormed := by
    intro e1 e2 heq p; subst heq; rfl
  rw [andFwd, dif_neg hca, hcast]
  apply CatProg.compileProg_wellFormed
  · intro hm; simp [mkAndFwdProg, ECDSAAdd.wires, ECDSAAdd.Instr.wires] at hm; simp at hmem; tauto
  · intro hm; simp [mkAndFwdProg, ECDSAAdd.wires, ECDSAAdd.Instr.wires] at hm; simp at hmem2; tauto
  · intro he; exact hmem.1 (by simp [he])
  · intro i hi; simp [mkAndFwdProg] at hi; subst hi
    simp only [ECDSAAdd.RecordedQuantum.PhysicalInstr, ECDSAAdd.ProperGate]
    simp at hmem3 hmem4; tauto

theorem andFwd_tCount {n s : Nat} (q y c a t : Wire) (read : ConstantBit n → Bool) (h : Fin s → Bool) :
    ((andFwd (n := n) (s := s) q y c a t).instantiate read h).tCount ≤ 4 := by
  rw [andFwd]; split_ifs with hca
  · simp [Straight.instantiate, AdaptiveCircuit.tCount]
  · have hcast : ∀ {e1 e2} (heq : e1 = e2) (p : Straight n s e1),
        ((castStraight heq p).instantiate read h).tCount = (p.instantiate read h).tCount := by
      intro e1 e2 heq p; subst heq; rfl
    rw [hcast]
    refine (CatProg.compileProg_tCount q y (mkAndFwdProg c a t) read h).trans ?_
    have ht : ECDSAAdd.toffoliCount (ECDSAAdd.Baselines.normalizeProgram (mkAndFwdProg c a t)) = 1 := by
      simp [mkAndFwdProg, ECDSAAdd.Baselines.normalizeProgram, ECDSAAdd.Baselines.normalizeInstr,
        ECDSAAdd.toffoliCount, hca]
    omega

theorem andFwd_slots {n s : Nat} (q y c a t : Wire) :
    (andFwd (n := n) (s := s) q y c a t).gateSlots ≤ 84 := by
  rw [andFwd]; split_ifs with hca
  · simp [Straight.gateSlots]
  · have hcast : ∀ {e1 e2} (heq : e1 = e2) (p : Straight n s e1),
        (castStraight heq p).gateSlots = p.gateSlots := by
      intro e1 e2 heq p; subst heq; rfl
    rw [hcast]
    refine (CatProg.compileProg_slots q y (mkAndFwdProg c a t)).trans ?_
    simp [mkAndFwdProg, ECDSAAdd.Challenge.gateSlots, ECDSAAdd.Challenge.instructionSlots, ECDSAAdd.toffoliCount]

theorem andFwd_removed {n s : Nat} (q y c a t : Wire) :
    removed 21 (andFwd (n := n) (s := s) q y c a t) = 0 := by
  rw [andFwd]; split_ifs with hca
  · rfl
  · have hcast : ∀ {e1 e2} (heq : e1 = e2) (p : Straight n s e1),
        removed 21 (castStraight heq p) = removed 21 p := by
      intro e1 e2 heq p; subst heq; rfl
    rw [hcast]; exact CatProg.compileProg_removed18 q y (mkAndFwdProg c a t)

theorem andFwd_wires {n s : Nat} (q y c a t : Wire) :
    ChallengeMigration.straightWires (andFwd (n := n) (s := s) q y c a t) ⊆ [q, y, c, a, t] := by
  rw [andFwd]; split_ifs with hca
  · intro w hw; simp [ChallengeMigration.straightWires] at hw; simp [hw]
  · have hcast : ∀ {e1 e2} (heq : e1 = e2) (p : Straight n s e1),
        ChallengeMigration.straightWires (castStraight heq p) = ChallengeMigration.straightWires p := by
      intro e1 e2 heq p; subst heq; rfl
    rw [hcast]
    exact CatProg.compileProg_wires q y (mkAndFwdProg c a t) ([q, y, c, a, t] : List Wire)
      (by intro w hw; simp [mkAndFwdProg, ECDSAAdd.wires, ECDSAAdd.Instr.wires] at hw ⊢; tauto)
      (by simp) (by simp)

theorem andFwd_sim {n s : Nat} (q y c a t : Wire)
    (hnd : ([q, y, c, a, t] : List Wire).Nodup)
    (read : ConstantBit n → Bool) (h : Fin s → Bool) :
    CatHistSim y read (andFwd (n := n) (s := s) q y c a t) h
      (fun _ => True)
      (fun _ st => st q = false ∧ st y = false ∧ st t = false)
      (fun _ st => st[t ↦ (st c && st a)]) (fun _ _ => false) := by
  have hmem := List.nodup_cons.mp hnd
  have hmem2 := List.nodup_cons.mp hmem.2
  have hmem3 := List.nodup_cons.mp hmem2.2
  have hmem4 := List.nodup_cons.mp hmem3.2
  have hca : c ≠ a := fun e => hmem3.1 (by simp [e])
  have hphys : ECDSAAdd.Arithmetic.GatePhysical (mkAndFwdProg c a t) := by
    intro i hi; simp [mkAndFwdProg] at hi; subst hi
    simp only [ECDSAAdd.RecordedQuantum.PhysicalInstr, ECDSAAdd.ProperGate]; simp at hmem3 hmem4; tauto
  have hsim := CatHistSim.ofCompileProg (n := n) (s := s) q y (mkAndFwdProg c a t)
    (by intro hm; simp [mkAndFwdProg, ECDSAAdd.wires, ECDSAAdd.Instr.wires] at hm; simp at hmem; tauto)
    (by intro hm; simp [mkAndFwdProg, ECDSAAdd.wires, ECDSAAdd.Instr.wires] at hm; simp at hmem2; tauto)
    (by intro he; exact hmem.1 (by simp [he]))
    hphys read h (fun st => st t = false) (fun st => st[t ↦ (st c && st a)]) (fun _ => false)
    (fun st m hst => by
      simp only [mkAndFwdProg, ECDSAAdd.run, ECDSAAdd.writeBit, hst, Bool.false_xor, funcUpdate_eq_upd]
      exact ⟨trivial, trivial⟩)
  rw [andFwd, dif_neg hca]
  exact (CatHistSim.castEnd _ hsim).weaken (fun _ _ _ => trivial) (fun _ _ _ hv => hv) (fun _ _ _ _ _ => ⟨rfl, rfl⟩)

theorem andUncomp_wf {n s : Nat} (c a t : Wire) (hnd : ([c, a, t] : List Wire).Nodup) :
    (andUncomp (n := n) (s := s) c a t).WellFormed := by
  have hcast : ∀ {e1 e2} (heq : e1 = e2) (p : Straight n s e1), (castStraight heq p).WellFormed ↔ p.WellFormed := by
    intro e1 e2 heq p; subst heq; rfl
  rw [andUncomp, hcast]
  apply CatProg.noT_wellFormed
  intro i hi
  simp only [mkAndUncompProg, List.mem_singleton] at hi
  subst hi; trivial

theorem andUncomp_tCount {n s : Nat} (c a t : Wire) (read : ConstantBit n → Bool) (h : Fin s → Bool) :
    ((andUncomp (n := n) (s := s) c a t).instantiate read h).tCount = 0 := by
  have hcast : ∀ {e1 e2} (heq : e1 = e2) (p : Straight n s e1),
      ((castStraight heq p).instantiate read h).tCount = (p.instantiate read h).tCount := by
    intro e1 e2 heq p; subst heq; rfl
  rw [andUncomp, hcast]
  refine (CatProg.noT_tCount (mkAndUncompProg c a t) read h).trans ?_
  have ht : ECDSAAdd.toffoliCount (ECDSAAdd.Baselines.normalizeProgram (mkAndUncompProg c a t)) = 0 := by
    simp [mkAndUncompProg, ECDSAAdd.Baselines.normalizeProgram, ECDSAAdd.Baselines.normalizeInstr, ECDSAAdd.toffoliCount]
  omega

theorem andUncomp_slots {n s : Nat} (c a t : Wire) :
    (andUncomp (n := n) (s := s) c a t).gateSlots ≤ 12 := by
  have hcast : ∀ {e1 e2} (heq : e1 = e2) (p : Straight n s e1),
      (castStraight heq p).gateSlots = p.gateSlots := by
    intro e1 e2 heq p; subst heq; rfl
  rw [andUncomp, hcast]
  refine (CatProg.noT_slots (mkAndUncompProg c a t)).trans ?_
  have hs : ECDSAAdd.Challenge.gateSlots (mkAndUncompProg c a t) ≤ 4 := by
    simp [mkAndUncompProg, ECDSAAdd.Challenge.gateSlots, ECDSAAdd.Challenge.instructionSlots]
  omega

theorem andUncomp_removed {n s : Nat} (c a t : Wire) :
    removed 21 (andUncomp (n := n) (s := s) c a t) = 0 := by
  have hcast : ∀ {e1 e2} (heq : e1 = e2) (p : Straight n s e1),
      removed 21 (castStraight heq p) = removed 21 p := by
    intro e1 e2 heq p; subst heq; rfl
  rw [andUncomp, hcast]; exact CatProg.noT_removed18 (mkAndUncompProg c a t)

theorem andUncomp_wires {n s : Nat} (c a t : Wire) :
    ChallengeMigration.straightWires (andUncomp (n := n) (s := s) c a t) ⊆ [c, a, t] := by
  have hcast : ∀ {e1 e2} (heq : e1 = e2) (p : Straight n s e1),
      ChallengeMigration.straightWires (castStraight heq p) = ChallengeMigration.straightWires p := by
    intro e1 e2 heq p; subst heq; rfl
  rw [andUncomp, hcast]
  exact CatProg.noT_wires (mkAndUncompProg c a t) ([c, a, t] : List Wire)
    (by intro w hw; simp [mkAndUncompProg, ECDSAAdd.wires, ECDSAAdd.Instr.wires, ECDSAAdd.correctionWires] at hw ⊢; tauto)

theorem andUncomp_sim {n s : Nat} (y c a t : Wire)
    (hnd : ([y, c, a, t] : List Wire).Nodup)
    (read : ConstantBit n → Bool) (h : Fin s → Bool) :
    CatHistSim y read (andUncomp (n := n) (s := s) c a t) h
      (fun _ => True)
      (fun _ st => st t = (st c && st a))
      (fun _ st => st[t ↦ false]) (fun _ _ => false) := by
  have h1 := List.nodup_cons.mp hnd
  have h2 := List.nodup_cons.mp h1.2
  have h3 := List.nodup_cons.mp h2.2
  have hct : c ≠ t := fun e => h2.1 (by simp [e])
  have hat : a ≠ t := fun e => h3.1 (by simp [e])
  have hsim := CatHistSim.ofNoT (n := n) (s := s) y (mkAndUncompProg c a t)
    (by intro hm; simp [mkAndUncompProg, ECDSAAdd.wires, ECDSAAdd.Instr.wires, ECDSAAdd.correctionWires] at hm; simp at h1; tauto)
    read h (fun st => st t = (st c && st a)) (fun st => st[t ↦ false]) (fun _ => false)
    (fun st m hst => by
      cases m with
      | nil =>
        simp only [mkAndUncompProg, ECDSAAdd.run, List.headD, ECDSAAdd.measureAndCorrect,
          Bool.false_eq_true, ↓reduceIte, ECDSAAdd.correct, Bool.false_and, Bool.xor_false,
          ECDSAAdd.writeBit, funcUpdate_eq_upd]
        exact ⟨trivial, trivial⟩
      | cons b bs =>
        cases b with
        | false =>
          simp only [mkAndUncompProg, ECDSAAdd.run, List.headD, ECDSAAdd.measureAndCorrect,
            Bool.false_eq_true, ↓reduceIte, ECDSAAdd.correct, Bool.false_and, Bool.xor_false,
            ECDSAAdd.writeBit, funcUpdate_eq_upd]
          exact ⟨trivial, trivial⟩
        | true =>
          simp only [mkAndUncompProg, ECDSAAdd.run, List.headD, ECDSAAdd.measureAndCorrect,
            ↓reduceIte, ECDSAAdd.correct, Bool.true_and, ECDSAAdd.writeBit,
            funcUpdate_eq_upd, upd, Function.update_of_ne hct, Function.update_of_ne hat,
            hct, hat, hst]
          exact ⟨by cases st c <;> cases st a <;> rfl, trivial⟩)
  exact (CatHistSim.castEnd _ hsim).weaken (fun _ _ _ => trivial) (fun _ _ _ hv => hv) (fun _ _ _ _ _ => ⟨rfl, rfl⟩)

/-- Unary QROM iterator with active control wire `c` (`2^addrs.length - 1` Toffolis,
    `addrs.length` clean ancillas `ancs`). Endpoint is `s + 2 * (2 ^ addrs.length - 1)`. -/
def unaryIterSome {n s0 : Nat} (q y : Wire)
    (leaf : (cur : Nat) → (s0 ≤ cur) → Wire → Nat → Straight n cur cur) :
    (c : Wire) → (addrs ancs : List Wire) → (base s : Nat) → (s0 ≤ s) →
    Straight n s (s + 2 * (2 ^ addrs.length - 1))
  | c, [], _, base, s, hle => castStraight (by simp) (leaf s hle c base)
  | c, a :: rest, t :: ancs, base, s, hle =>
    let d := 2 * (2 ^ rest.length - 1)
    let p1 : Straight n s (s + 1) := .gate (.literal (.X a)) (andFwd q y c a t)
    let p2 : Straight n (s + 1) (s + 1 + d) :=
      unaryIterSome q y leaf t rest ancs base (s + 1) (by omega)
    let p3 : Straight n (s + 1 + d) (s + 1 + d + d) :=
      .gate (.literal (.X a)) (.gate (.literal (.CX c t))
        (unaryIterSome q y leaf t rest ancs (base + 2 ^ rest.length) (s + 1 + d) (by omega)))
    let p4 : Straight n (s + 1 + d + d) (s + 1 + d + d + 1) := andUncomp c a t
    castStraight (by
      have hp : 1 ≤ 2 ^ rest.length := Nat.one_le_pow _ _ (by decide)
      simp only [List.length_cons, pow_succ', d]; omega)
      (((p1.append p2).append p3).append p4)
  | c, _ :: rest, [], base, s, hle =>
    -- Unused degenerate branch (length mismatch); never reached when `ancs.length = addrs.length`.
    sampleUniformBits c (2 * (2 ^ (rest.length + 1) - 1)) s

/-- Root unary QROM iterator (`w = 1 + rest.length ≥ 1` address bits, `2^w - 2` Toffolis,
    `w - 1` clean ancillas `ancs`). -/
def unaryIterRoot {n s0 : Nat} (q y : Wire)
    (leaf : (cur : Nat) → (s0 ≤ cur) → Wire → Nat → Straight n cur cur)
    (a : Wire) (rest ancs : List Wire) (s : Nat) (hle : s0 ≤ s) :
    Straight n s (s + 4 * (2 ^ rest.length - 1)) :=
  let d := 2 * (2 ^ rest.length - 1)
  let pL : Straight n s (s + d) :=
    .gate (.literal (.X a)) (unaryIterSome q y leaf a rest ancs 0 s hle)
  let pR : Straight n (s + d) (s + d + d) :=
    .gate (.literal (.X a)) (unaryIterSome q y leaf a rest ancs (2 ^ rest.length) (s + d) (by omega))
  castStraight (by simp only [d]; omega) (pL.append pR)

/-! ### `unaryIterSome` & `unaryIterRoot` Resource & Simulation Theorems -/

theorem straight_append_wf {n s m e : Nat} {p : Straight n s m} {q : Straight n m e}
    (hp : p.WellFormed) (hq : q.WellFormed) : (p.append q).WellFormed := by
  induction p with
  | done => exact hq
  | gate g p ih => exact ⟨hp.1, ih hp.2 hq⟩
  | recordGate i v g p ih => exact ⟨hp.1, ih hp.2 hq⟩
  | measure w p ih => exact ih hp hq

theorem straight_append_removed {n s m e : Nat} (cutoff : Nat) (p : Straight n s m) (q : Straight n m e) :
    removed cutoff (p.append q) = removed cutoff p + removed cutoff q := by
  induction p with
  | done => simp [Straight.append, removed]
  | gate g p ih =>
    cases g with
    | literal g => simp [Straight.append, removed, ih q]; omega
    | whenBit r v g => simp [Straight.append, removed, ih q]; omega
  | recordGate i v g p ih => simp [Straight.append, removed, ih q]; omega
  | measure w p ih => exact ih q

theorem straight_append_tCount_le {n s m e : Nat} (p : Straight n s m) (q : Straight n m e)
    (read : ConstantBit n → Bool) (h : Fin s → Bool) (tp tq : Nat)
    (hp : (p.instantiate read h).tCount ≤ tp)
    (hq : ∀ h' : Fin m → Bool, (q.instantiate read h').tCount ≤ tq) :
    ((p.append q).instantiate read h).tCount ≤ tp + tq := by
  induction p generalizing tp with
  | done =>
    simp only [Straight.append]; exact (hq h).trans (Nat.le_add_left _ _)
  | gate g p ih =>
    simp only [Straight.append, Straight.instantiate, AdaptiveCircuit.tCount] at hp ⊢
    have hstep := ih q h (tp - ShorECDLP.tCount (g.instantiate read)) (by omega) hq
    omega
  | recordGate i v g p ih =>
    simp only [Straight.append, Straight.instantiate, AdaptiveCircuit.tCount] at hp ⊢
    have hstep := ih q h (tp - ShorECDLP.tCount (if h i = v then [g] else [])) (by omega) hq
    omega
  | measure w p ih =>
    simp only [Straight.append, Straight.instantiate, AdaptiveCircuit.tCount] at hp ⊢
    exact max_le (ih q (Fin.lastCases false h) tp (le_trans (le_max_left _ _) hp) hq)
      (ih q (Fin.lastCases true h) tp (le_trans (le_max_right _ _) hp) hq)

theorem unaryIterSome_tCount {n s0 : Nat} (q y : Wire)
    (leaf : (cur : Nat) → (s0 ≤ cur) → Wire → Nat → Straight n cur cur)
    (hleaf_t : ∀ cur hle c idx read h, ((leaf cur hle c idx).instantiate read h).tCount = 0)
    (read : ConstantBit n → Bool) :
    ∀ (addrs ancs : List Wire) (hlen : ancs.length = addrs.length)
      (c : Wire) (base s : Nat) (hle : s0 ≤ s) (h : Fin s → Bool),
      ((unaryIterSome q y leaf c addrs ancs base s hle).instantiate read h).tCount ≤
        4 * (2 ^ addrs.length - 1) := by
  intro addrs
  induction addrs with
  | nil =>
    intro ancs _ c base s hle h
    have hcast : ∀ {e1 e2} (heq : e1 = e2) (p : Straight n s e1),
        ((castStraight heq p).instantiate read h).tCount = (p.instantiate read h).tCount := by
      intro e1 e2 heq p; subst heq; rfl
    rw [unaryIterSome, hcast, hleaf_t]; simp
  | cons a rest ih =>
    intro ancs hlen c base s hle h
    cases ancs with
    | nil => simp at hlen
    | cons t ancs' =>
      have hlen' : ancs'.length = rest.length := by simpa using hlen
      have hcast : ∀ {e1 e2} (heq : e1 = e2) (p : Straight n s e1),
          ((castStraight heq p).instantiate read h).tCount = (p.instantiate read h).tCount := by
        intro e1 e2 heq p; subst heq; rfl
      rw [unaryIterSome, hcast]
      have hp1 : ((Straight.gate (.literal (.X a)) (andFwd (n := n) (s := s) q y c a t)).instantiate read h).tCount ≤ 4 := by
        simpa [Straight.instantiate, AdaptiveCircuit.tCount, TemplateGate.instantiate, ShorECDLP.tCount, tCost] using
          andFwd_tCount q y c a t read h
      have hp2 : ∀ h1, ((unaryIterSome q y leaf t rest ancs' base (s + 1) (by omega)).instantiate read h1).tCount ≤
          4 * (2 ^ rest.length - 1) := fun h1 => ih ancs' hlen' t base (s + 1) (by omega) h1
      have hp3 : ∀ h2, ((Straight.gate (.literal (.X a)) (.gate (.literal (.CX c t))
          (unaryIterSome q y leaf t rest ancs' (base + 2 ^ rest.length) (s + 1 + 2 * (2 ^ rest.length - 1)) (by omega)))).instantiate read h2).tCount ≤
          4 * (2 ^ rest.length - 1) := fun h2 => by
        simpa [Straight.instantiate, AdaptiveCircuit.tCount, TemplateGate.instantiate, ShorECDLP.tCount, tCost] using
          ih ancs' hlen' t (base + 2 ^ rest.length) (s + 1 + 2 * (2 ^ rest.length - 1)) (by omega) h2
      have hp4 : ∀ h3 : Fin (s + 1 + 2 * (2 ^ rest.length - 1) + 2 * (2 ^ rest.length - 1)) → Bool,
          ((andUncomp (n := n) (s := s + 1 + 2 * (2 ^ rest.length - 1) + 2 * (2 ^ rest.length - 1)) c a t).instantiate read h3).tCount ≤ 0 :=
        fun h3 => by rw [andUncomp_tCount c a t read h3]
      have h12 := straight_append_tCount_le _ _ read h _ _ hp1 hp2
      have h123 := straight_append_tCount_le _ _ read h _ _ h12 hp3
      have h1234 := straight_append_tCount_le _ _ read h _ _ h123 hp4
      have hpow : 1 ≤ 2 ^ rest.length := Nat.one_le_pow _ _ (by decide)
      refine h1234.trans ?_
      have hsub : 2 ^ (a :: rest).length = 2 * 2 ^ rest.length := by simp [pow_succ']
      omega

theorem unaryIterRoot_tCount {n s0 : Nat} (q y : Wire)
    (leaf : (cur : Nat) → (s0 ≤ cur) → Wire → Nat → Straight n cur cur)
    (hleaf_t : ∀ cur hle c idx read h, ((leaf cur hle c idx).instantiate read h).tCount = 0)
    (a : Wire) (rest ancs : List Wire) (hlen : ancs.length = rest.length)
    (s : Nat) (hle : s0 ≤ s) (read : ConstantBit n → Bool) (h : Fin s → Bool) :
    ((unaryIterRoot q y leaf a rest ancs s hle).instantiate read h).tCount ≤
      4 * (2 ^ (rest.length + 1) - 2) := by
  have hcast : ∀ {e1 e2} (heq : e1 = e2) (p : Straight n s e1),
      ((castStraight heq p).instantiate read h).tCount = (p.instantiate read h).tCount := by
    intro e1 e2 heq p; subst heq; rfl
  rw [unaryIterRoot, hcast]
  have hL : ((Straight.gate (.literal (.X a)) (unaryIterSome q y leaf a rest ancs 0 s hle)).instantiate read h).tCount ≤
      4 * (2 ^ rest.length - 1) := by
    simpa [Straight.instantiate, AdaptiveCircuit.tCount, TemplateGate.instantiate, ShorECDLP.tCount, tCost] using
      unaryIterSome_tCount q y leaf hleaf_t read rest ancs hlen a 0 s hle h
  have hR : ∀ h1, ((Straight.gate (.literal (.X a))
      (unaryIterSome q y leaf a rest ancs (2 ^ rest.length) (s + 2 * (2 ^ rest.length - 1)) (by omega))).instantiate read h1).tCount ≤
      4 * (2 ^ rest.length - 1) := fun h1 => by
    simpa [Straight.instantiate, AdaptiveCircuit.tCount, TemplateGate.instantiate, ShorECDLP.tCount, tCost] using
      unaryIterSome_tCount q y leaf hleaf_t read rest ancs hlen a (2 ^ rest.length) _ (by omega) h1
  have hpow : 1 ≤ 2 ^ rest.length := Nat.one_le_pow _ _ (by decide)
  exact (straight_append_tCount_le _ _ read h _ _ hL hR).trans (by rw [pow_succ']; omega)

theorem unaryIterSome_slots {n s0 : Nat} (q y : Wire)
    (leaf : (cur : Nat) → (s0 ≤ cur) → Wire → Nat → Straight n cur cur) (B : Nat)
    (hleaf_s : ∀ cur hle c idx, (leaf cur hle c idx).gateSlots ≤ B) :
    ∀ (addrs ancs : List Wire) (hlen : ancs.length = addrs.length)
      (c : Wire) (base s : Nat) (hle : s0 ≤ s),
      (unaryIterSome q y leaf c addrs ancs base s hle).gateSlots ≤
        2 ^ addrs.length * B + 100 * (2 ^ addrs.length - 1) := by
  intro addrs
  induction addrs with
  | nil =>
    intro ancs _ c base s hle
    have hcast : ∀ {e1 e2} (heq : e1 = e2) (p : Straight n s e1), (castStraight heq p).gateSlots = p.gateSlots := by
      intro e1 e2 heq p; subst heq; rfl
    rw [unaryIterSome, hcast]; simpa using hleaf_s s hle c base
  | cons a rest ih =>
    intro ancs hlen c base s hle
    cases ancs with
    | nil => simp at hlen
    | cons t ancs' =>
      have hlen' : ancs'.length = rest.length := by simpa using hlen
      have hcast : ∀ {e1 e2} (heq : e1 = e2) (p : Straight n s e1), (castStraight heq p).gateSlots = p.gateSlots := by
        intro e1 e2 heq p; subst heq; rfl
      rw [unaryIterSome, hcast, straight_append_gateSlots, straight_append_gateSlots, straight_append_gateSlots]
      have hs1 : (Straight.gate (.literal (.X a)) (andFwd (n := n) (s := s) q y c a t)).gateSlots ≤ 85 := by
        have := andFwd_slots (n := n) (s := s) q y c a t; simp only [Straight.gateSlots]; omega
      have hs2 := ih ancs' hlen' t base (s + 1) (by omega)
      have hs3 : (Straight.gate (.literal (.X a)) (.gate (.literal (.CX c t))
          (unaryIterSome q y leaf t rest ancs' (base + 2 ^ rest.length) (s + 1 + 2 * (2 ^ rest.length - 1)) (by omega)))).gateSlots ≤
          2 + (2 ^ rest.length * B + 100 * (2 ^ rest.length - 1)) := by
        have := ih ancs' hlen' t (base + 2 ^ rest.length) (s + 1 + 2 * (2 ^ rest.length - 1)) (by omega)
        simp only [Straight.gateSlots]; omega
      have hs4 := andUncomp_slots (n := n) (s := s + 1 + 2 * (2 ^ rest.length - 1) + 2 * (2 ^ rest.length - 1)) c a t
      have hpow : 1 ≤ 2 ^ rest.length := Nat.one_le_pow _ _ (by decide)
      simp only [List.length_cons, pow_succ', Nat.mul_assoc]
      have hmul : 2 * 2 ^ rest.length * B = 2 ^ rest.length * B + 2 ^ rest.length * B := by ring
      omega

theorem unaryIterRoot_slots {n s0 : Nat} (q y : Wire)
    (leaf : (cur : Nat) → (s0 ≤ cur) → Wire → Nat → Straight n cur cur) (B : Nat)
    (hleaf_s : ∀ cur hle c idx, (leaf cur hle c idx).gateSlots ≤ B)
    (a : Wire) (rest ancs : List Wire) (hlen : ancs.length = rest.length)
    (s : Nat) (hle : s0 ≤ s) :
    (unaryIterRoot q y leaf a rest ancs s hle).gateSlots ≤
      2 ^ (rest.length + 1) * B + 100 * (2 ^ (rest.length + 1) - 1) := by
  have hcast : ∀ {e1 e2} (heq : e1 = e2) (p : Straight n s e1), (castStraight heq p).gateSlots = p.gateSlots := by
    intro e1 e2 heq p; subst heq; rfl
  rw [unaryIterRoot, hcast, straight_append_gateSlots]
  have h1 := unaryIterSome_slots q y leaf B hleaf_s rest ancs hlen a 0 s hle
  have h2 := unaryIterSome_slots q y leaf B hleaf_s rest ancs hlen a (2 ^ rest.length) (s + 2 * (2 ^ rest.length - 1)) (by omega)
  have hpow : 1 ≤ 2 ^ rest.length := Nat.one_le_pow _ _ (by decide)
  simp only [Straight.gateSlots, pow_succ']
  have hmul : 2 * 2 ^ rest.length * B = 2 ^ rest.length * B + 2 ^ rest.length * B := by ring
  omega

theorem unaryIterSome_removed {n s0 : Nat} (q y : Wire)
    (leaf : (cur : Nat) → (s0 ≤ cur) → Wire → Nat → Straight n cur cur)
    (hleaf_r : ∀ cur hle c idx, removed 21 (leaf cur hle c idx) = 0) :
    ∀ (addrs ancs : List Wire) (hlen : ancs.length = addrs.length)
      (c : Wire) (base s : Nat) (hle : s0 ≤ s),
      removed 21 (unaryIterSome q y leaf c addrs ancs base s hle) = 0 := by
  intro addrs
  induction addrs with
  | nil =>
    intro ancs _ c base s hle
    have hcast : ∀ {e1 e2} (heq : e1 = e2) (p : Straight n s e1), removed 21 (castStraight heq p) = removed 21 p := by
      intro e1 e2 heq p; subst heq; rfl
    rw [unaryIterSome, hcast]; exact hleaf_r s hle c base
  | cons a rest ih =>
    intro ancs hlen c base s hle
    cases ancs with
    | nil => simp at hlen
    | cons t ancs' =>
      have hlen' : ancs'.length = rest.length := by simpa using hlen
      have hcast : ∀ {e1 e2} (heq : e1 = e2) (p : Straight n s e1), removed 21 (castStraight heq p) = removed 21 p := by
        intro e1 e2 heq p; subst heq; rfl
      rw [unaryIterSome, hcast, straight_append_removed, straight_append_removed, straight_append_removed]
      simp only [removed, largePhase, Bool.toNat_false, Nat.zero_add,
        andFwd_removed, andUncomp_removed, ih ancs' hlen']

theorem unaryIterRoot_removed {n s0 : Nat} (q y : Wire)
    (leaf : (cur : Nat) → (s0 ≤ cur) → Wire → Nat → Straight n cur cur)
    (hleaf_r : ∀ cur hle c idx, removed 21 (leaf cur hle c idx) = 0)
    (a : Wire) (rest ancs : List Wire) (hlen : ancs.length = rest.length)
    (s : Nat) (hle : s0 ≤ s) :
    removed 21 (unaryIterRoot q y leaf a rest ancs s hle) = 0 := by
  have hcast : ∀ {e1 e2} (heq : e1 = e2) (p : Straight n s e1), removed 21 (castStraight heq p) = removed 21 p := by
    intro e1 e2 heq p; subst heq; rfl
  rw [unaryIterRoot, hcast, straight_append_removed]
  simp only [removed, largePhase, Bool.toNat_false, Nat.zero_add,
    unaryIterSome_removed q y leaf hleaf_r rest ancs hlen]

theorem unaryIterSome_wf {n s0 : Nat} (q y : Wire) (Cset : List Wire)
    (leaf : (cur : Nat) → (s0 ≤ cur) → Wire → Nat → Straight n cur cur)
    (hleaf_wf : ∀ cur hle c idx, c ∈ Cset → (leaf cur hle c idx).WellFormed) :
    ∀ (addrs ancs : List Wire) (hlen : ancs.length = addrs.length)
      (c : Wire) (hc : c ∈ Cset) (hancC : ancs ⊆ Cset)
      (hnd : (q :: y :: c :: (addrs ++ ancs)).Nodup)
      (base s : Nat) (hle : s0 ≤ s),
      (unaryIterSome q y leaf c addrs ancs base s hle).WellFormed := by
  intro addrs
  induction addrs with
  | nil =>
    intro ancs _ c hc _ _ base s hle
    have hcast : ∀ {e1 e2} (heq : e1 = e2) (p : Straight n s e1), (castStraight heq p).WellFormed ↔ p.WellFormed := by
      intro e1 e2 heq p; subst heq; rfl
    rw [unaryIterSome, hcast]; exact hleaf_wf s hle c base hc
  | cons a rest ih =>
    intro ancs hlen c hc hancC hnd base s hle
    cases ancs with
    | nil => simp at hlen
    | cons t ancs' =>
      have hlen' : ancs'.length = rest.length := by simpa using hlen
      have hcast : ∀ {e1 e2} (heq : e1 = e2) (p : Straight n s e1), (castStraight heq p).WellFormed ↔ p.WellFormed := by
        intro e1 e2 heq p; subst heq; rfl
      rw [unaryIterSome, hcast]
      have hcnt := List.nodup_iff_count.mp hnd
      have h5 : ([q, y, c, a, t] : List Wire).Nodup := by
        apply List.nodup_iff_count.mpr; intro u; have hu := hcnt u
        simp only [List.count_cons, List.count_append, List.count_nil] at hu ⊢; omega
      have h3 : ([c, a, t] : List Wire).Nodup := by
        apply List.nodup_iff_count.mpr; intro u; have hu := hcnt u
        simp only [List.count_cons, List.count_append, List.count_nil] at hu ⊢; omega
      have hsub : (q :: y :: t :: (rest ++ ancs')).Nodup := by
        apply List.nodup_iff_count.mpr; intro u; have hu := hcnt u
        simp only [List.count_cons, List.count_append, List.count_nil] at hu ⊢; omega
      have hct : c ≠ t := by
        intro he; subst he; have hu := hcnt c
        simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at hu; omega
      have htC : t ∈ Cset := hancC List.mem_cons_self
      have hancC' : ancs' ⊆ Cset := fun u hu => hancC (List.mem_cons_of_mem _ hu)
      exact straight_append_wf (straight_append_wf (straight_append_wf
        ⟨trivial, andFwd_wf q y c a t h5⟩
        (ih ancs' hlen' t htC hancC' hsub base (s + 1) (by omega)))
        ⟨trivial, ⟨hct, ih ancs' hlen' t htC hancC' hsub (base + 2 ^ rest.length) _ (by omega)⟩⟩)
        (andUncomp_wf c a t h3)

theorem unaryIterRoot_wf {n s0 : Nat} (q y : Wire)
    (leaf : (cur : Nat) → (s0 ≤ cur) → Wire → Nat → Straight n cur cur)
    (a : Wire) (rest ancs : List Wire) (hlen : ancs.length = rest.length)
    (hleaf_wf : ∀ cur hle c idx, c ∈ a :: ancs → (leaf cur hle c idx).WellFormed)
    (hnd : (q :: y :: a :: (rest ++ ancs)).Nodup) (s : Nat) (hle : s0 ≤ s) :
    (unaryIterRoot q y leaf a rest ancs s hle).WellFormed := by
  have hcast : ∀ {e1 e2} (heq : e1 = e2) (p : Straight n s e1), (castStraight heq p).WellFormed ↔ p.WellFormed := by
    intro e1 e2 heq p; subst heq; rfl
  rw [unaryIterRoot, hcast]
  have hancC : ancs ⊆ a :: ancs := fun u hu => List.mem_cons_of_mem _ hu
  exact straight_append_wf
    ⟨trivial, unaryIterSome_wf q y (a :: ancs) leaf hleaf_wf rest ancs hlen a List.mem_cons_self hancC hnd 0 s hle⟩
    ⟨trivial, unaryIterSome_wf q y (a :: ancs) leaf hleaf_wf rest ancs hlen a List.mem_cons_self hancC hnd (2 ^ rest.length) _ (by omega)⟩

theorem unaryIterSome_wires {n s0 : Nat} (q y : Wire) (S : List Wire)
    (leaf : (cur : Nat) → (s0 ≤ cur) → Wire → Nat → Straight n cur cur)
    (hleaf_w : ∀ cur hle c idx, c ∈ S → ChallengeMigration.straightWires (leaf cur hle c idx) ⊆ S)
    (hq : q ∈ S) (hy : y ∈ S) :
    ∀ (addrs ancs : List Wire) (hlen : ancs.length = addrs.length)
      (c : Wire) (hc : c ∈ S) (ha : addrs ⊆ S) (hanc : ancs ⊆ S)
      (base s : Nat) (hle : s0 ≤ s),
      ChallengeMigration.straightWires (unaryIterSome q y leaf c addrs ancs base s hle) ⊆ S := by
  intro addrs
  induction addrs with
  | nil =>
    intro ancs _ c hc _ _ base s hle
    have hcast : ∀ {e1 e2} (heq : e1 = e2) (p : Straight n s e1),
        ChallengeMigration.straightWires (castStraight heq p) = ChallengeMigration.straightWires p := by
      intro e1 e2 heq p; subst heq; rfl
    rw [unaryIterSome, hcast]; exact hleaf_w s hle c base hc
  | cons a rest ih =>
    intro ancs hlen c hc ha hanc base s hle
    cases ancs with
    | nil => simp at hlen
    | cons t ancs' =>
      have hlen' : ancs'.length = rest.length := by simpa using hlen
      have ha0 : a ∈ S := ha List.mem_cons_self
      have hrest : rest ⊆ S := fun u hu => ha (List.mem_cons_of_mem _ hu)
      have ht0 : t ∈ S := hanc List.mem_cons_self
      have hanc' : ancs' ⊆ S := fun u hu => hanc (List.mem_cons_of_mem _ hu)
      have hcast : ∀ {e1 e2} (heq : e1 = e2) (p : Straight n s e1),
          ChallengeMigration.straightWires (castStraight heq p) = ChallengeMigration.straightWires p := by
        intro e1 e2 heq p; subst heq; rfl
      rw [unaryIterSome, hcast]
      intro u hu
      rw [straightWires_append, List.mem_append] at hu
      rcases hu with hu | hu
      · rw [straightWires_append, List.mem_append] at hu
        rcases hu with hu | hu
        · rw [straightWires_append, List.mem_append] at hu
          rcases hu with hu | hu
          · simp only [ChallengeMigration.straightWires, templateGateWires, gateWires, List.singleton_append,
              List.mem_cons] at hu
            rcases hu with rfl | hu
            · exact ha0
            · have hm := andFwd_wires q y c a t hu
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
              rcases hm with rfl | rfl | rfl | rfl | rfl <;> assumption
          · exact ih ancs' hlen' t ht0 hrest hanc' base (s + 1) (by omega) hu
        · simp only [ChallengeMigration.straightWires, templateGateWires, gateWires, List.singleton_append,
            List.cons_append, List.nil_append, List.mem_cons] at hu
          rcases hu with rfl | rfl | rfl | hu
          · exact ha0
          · exact hc
          · exact ht0
          · exact ih ancs' hlen' t ht0 hrest hanc' (base + 2 ^ rest.length) _ (by omega) hu
      · have hm := andUncomp_wires c a t hu
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl | rfl <;> assumption

theorem unaryIterRoot_wires {n s0 : Nat} (q y : Wire) (S : List Wire)
    (leaf : (cur : Nat) → (s0 ≤ cur) → Wire → Nat → Straight n cur cur)
    (hleaf_w : ∀ cur hle c idx, c ∈ S → ChallengeMigration.straightWires (leaf cur hle c idx) ⊆ S)
    (hq : q ∈ S) (hy : y ∈ S)
    (a : Wire) (ha : a ∈ S) (rest ancs : List Wire) (hlen : ancs.length = rest.length)
    (hrest : rest ⊆ S) (hanc : ancs ⊆ S) (s : Nat) (hle : s0 ≤ s) :
    ChallengeMigration.straightWires (unaryIterRoot q y leaf a rest ancs s hle) ⊆ S := by
  have hcast : ∀ {e1 e2} (heq : e1 = e2) (p : Straight n s e1),
      ChallengeMigration.straightWires (castStraight heq p) = ChallengeMigration.straightWires p := by
    intro e1 e2 heq p; subst heq; rfl
  rw [unaryIterRoot, hcast]
  intro u hu
  rw [straightWires_append, List.mem_append] at hu
  rcases hu with hu | hu <;>
  · simp only [ChallengeMigration.straightWires, templateGateWires, gateWires, List.singleton_append,
      List.mem_cons] at hu
    rcases hu with rfl | hu
    · exact ha
    · exact unaryIterSome_wires q y S leaf hleaf_w hq hy rest ancs hlen a ha hrest hanc _ _ _ hu

/-- Exact simulation of `unaryIterSome`: whenever `leaf` acts as `Id` on `st ctrl = false`
    and applies `(leafF idx, leafPh idx)` (preserving `q, y, addrs, ancs` and `c`) when `st ctrl = true`,
    `unaryIterSome` applies `(leafF (base + msbVal addrs st), leafPh (base + msbVal addrs st))` iff `st c = true`! -/
theorem unaryIterSome_sim {n s0 : Nat} (q y : Wire) (Cset : List Wire)
    (leaf : (cur : Nat) → (s0 ≤ cur) → Wire → Nat → Straight n cur cur)
    (read : ConstantBit n → Bool) (h0 : Fin s0 → Bool)
    (leafF : Nat → BasisState → BasisState)
    (leafPh : Nat → BasisState → Bool)
    (hleaf_sim : ∀ (cur : Nat) (hle : s0 ≤ cur) (c : Wire) (hc : c ∈ Cset) (idx : Nat) (h : Fin cur → Bool),
      (∀ i : Fin s0, h (Fin.castLE hle i) = h0 i) →
      CatHistSim y read (leaf cur hle c idx) h
        (fun h' => h' = h) (fun _ _ => True)
        (fun _ st => if st c then leafF idx st else st)
        (fun _ st => if st c then leafPh idx st else false))
    (hleaf_pres : ∀ (idx : Nat) (st : BasisState) (u : Wire),
      u ∈ [q, y] → leafF idx st u = st u) :
    ∀ (addrs ancs : List Wire) (hlen : ancs.length = addrs.length)
      (c : Wire) (hc : c ∈ Cset) (hancC : ancs ⊆ Cset)
      (hnd : (q :: y :: c :: (addrs ++ ancs)).Nodup)
      (hleaf_away : ∀ idx st u, u ∈ c :: (addrs ++ ancs) → leafF idx st u = st u)
      (hleaf_comm : ∀ idx st w v, w ∈ c :: (addrs ++ ancs) →
        leafF idx (st[w ↦ v]) = (leafF idx st)[w ↦ v] ∧ leafPh idx (st[w ↦ v]) = leafPh idx st)
      (base s : Nat) (hle : s0 ≤ s) (h : Fin s → Bool)
      (hh0 : ∀ i : Fin s0, h (Fin.castLE hle i) = h0 i),
      CatHistSim y read (unaryIterSome q y leaf c addrs ancs base s hle) h
        (fun _ => True)
        (fun _ st => st q = false ∧ st y = false ∧ ∀ w ∈ ancs, st w = false)
        (fun _ st => if st c then leafF (base + msbVal addrs st) st else st)
        (fun _ st => if st c then leafPh (base + msbVal addrs st) st else false) := by
  intro addrs
  induction addrs with
  | nil =>
    intro ancs _ c hc _ _ _ _ base s hle h hh0
    refine (CatHistSim.castEnd (by simp) (hleaf_sim s hle c hc base h hh0)).weaken
      (fun _ _ _ => trivial) (fun _ _ _ _ => trivial) (fun h' st _ _ _ => by simp [msbVal])
  | cons a rest ih =>
    intro ancs hlen c hc hancC hnd haway hcomm base s hle h hh0
    cases ancs with
    | nil => simp at hlen
    | cons t ancs' =>
      have hlen' : ancs'.length = rest.length := by simpa using hlen
      have htC : t ∈ Cset := hancC List.mem_cons_self
      have hancC' : ancs' ⊆ Cset := fun u hu => hancC (List.mem_cons_of_mem _ hu)
      have hcnt := List.nodup_iff_count.mp hnd
      have h5 : ([q, y, c, a, t] : List Wire).Nodup := by
        apply List.nodup_iff_count.mpr; intro u; have hu := hcnt u
        simp only [List.count_cons, List.count_append, List.count_nil] at hu ⊢; omega
      have h4 : ([y, c, a, t] : List Wire).Nodup := by
        apply List.nodup_iff_count.mpr; intro u; have hu := hcnt u
        simp only [List.count_cons, List.count_append, List.count_nil] at hu ⊢; omega
      have hsub : (q :: y :: t :: (rest ++ ancs')).Nodup := by
        apply List.nodup_iff_count.mpr; intro u; have hu := hcnt u
        simp only [List.count_cons, List.count_append, List.count_nil] at hu ⊢; omega
      have hne_pair : ∀ u v : Wire, u ∈ [q, y, c, a, t] → v ∈ [q, y, c, a, t] → u ≠ v → u ≠ v :=
        fun _ _ _ _ h => h
      have hay : y ≠ a := by intro e; subst e; have hu := hcnt y; simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at hu; omega
      have hcy : y ≠ c := by intro e; subst e; have hu := hcnt y; simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at hu; omega
      have hty : y ≠ t := by intro e; subst e; have hu := hcnt y; simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at hu; omega
      have hca : c ≠ a := by intro e; subst e; have hu := hcnt c; simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at hu; omega
      have hct : c ≠ t := by intro e; subst e; have hu := hcnt c; simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at hu; omega
      have hat : a ≠ t := by intro e; subst e; have hu := hcnt a; simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at hu; omega
      have hqa : q ≠ a := by intro e; subst e; have hu := hcnt q; simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at hu; omega
      have hqt : q ≠ t := by intro e; subst e; have hu := hcnt q; simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at hu; omega
      have hmem_sub : ∀ u ∈ t :: (rest ++ ancs'), u ∈ c :: ((a :: rest) ++ (t :: ancs')) := by
        intro u hu; simp only [List.mem_cons, List.mem_append] at hu ⊢; tauto
      have haway' : ∀ idx st u, u ∈ t :: (rest ++ ancs') → leafF idx st u = st u :=
        fun idx st u hu => haway idx st u (hmem_sub u hu)
      have hcomm' : ∀ idx st w v, w ∈ t :: (rest ++ ancs') →
          leafF idx (st[w ↦ v]) = (leafF idx st)[w ↦ v] ∧ leafPh idx (st[w ↦ v]) = leafPh idx st :=
        fun idx st w v hw => hcomm idx st w v (hmem_sub w hw)
      have hrest_not_a : a ∉ rest := by
        intro hm; have h1 := List.count_pos_iff.mpr hm; have hu := hcnt a
        simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at hu; omega
      have hrest_not_t : t ∉ rest := by
        intro hm; have h1 := List.count_pos_iff.mpr hm; have hu := hcnt t
        simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at hu; omega
      have hanc_not_a : a ∉ ancs' := by
        intro hm; have h1 := List.count_pos_iff.mpr hm; have hu := hcnt a
        simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at hu; omega
      have hanc_not_t : t ∉ ancs' := by
        intro hm; have h1 := List.count_pos_iff.mpr hm; have hu := hcnt t
        simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at hu; omega
      -- Step 1: `X a ; andFwd q y c a t`
      have hp1 : CatHistSim y read
          (.gate (.literal (.X a)) (andFwd (n := n) (s := s) q y c a t)) h
          (fun _ => True)
          (fun _ st => st q = false ∧ st y = false ∧ st t = false)
          (fun _ st => (st[a ↦ !st a])[t ↦ (st c && !st a)]) (fun _ _ => false) := by
        have hstep : Straight.gate (.literal (.X a)) (andFwd (n := n) (s := s) q y c a t) =
            (Straight.gate (.literal (.X a)) .done).append (andFwd q y c a t) := rfl
        rw [hstep]
        refine CatHistSim.seq
          (CatHistSim.ofLitGate y (.X a) (by simp [gateWires, hay]) read h
            (fun st => st[a ↦ !st a]) (fun _ => false) (fun _ => True)
            (fun st _ => by simp only [applyGate_X_ket, Bool.false_eq_true, ↓reduceIte, one_smul]))
          (fun h1 _ _ => andFwd_sim q y c a t h5 read h1)
          (fun _ _ _ _ _ _ => trivial)
          (fun _ _ _ _ _ _ => trivial)
          (fun _ _ st _ _ _ ⟨hq0, hy0, ht0⟩ => ⟨by simp [upd, hqa, hq0], by simp [upd, hay, hy0], by simp [upd, hat.symm, ht0]⟩)
          (fun _ _ st _ _ _ _ _ => by simp [upd, hca])
      -- Step 2: first recursive `unaryIterSome` on `(t, rest, ancs', base)`
      let d := 2 * (2 ^ rest.length - 1)
      let f1 (st : BasisState) : BasisState := (st[a ↦ !st a])[t ↦ (st c && !st a)]
      let f2 (st : BasisState) : BasisState :=
        if st c && !st a then leafF (base + msbVal rest st) (f1 st) else f1 st
      let ph2 (st : BasisState) : Bool :=
        if st c && !st a then leafPh (base + msbVal rest st) (f1 st) else false
      have hp12 : CatHistSim y read
          ((Straight.gate (.literal (.X a)) (andFwd (n := n) (s := s) q y c a t)).append
            (unaryIterSome q y leaf t rest ancs' base (s + 1) (by omega))) h
          (fun _ => True)
          (fun _ st => st q = false ∧ st y = false ∧ ∀ w ∈ t :: ancs', st w = false)
          (fun _ st => f2 st) (fun _ st => ph2 st) := by
        refine CatHistSim.seq hp1
          (fun h1 hpr1 _ => ih ancs' hlen' t htC hancC' hsub haway' hcomm' base (s + 1) (by omega) h1
            (fun i => by
              have hcast := hpr1 (Fin.castLE hle i)
              rw [← hh0 i, ← hcast]; exact congrArg h1 (Fin.ext rfl)))
          (fun _ _ _ _ _ _ => trivial)
          (fun _ _ st _ _ ⟨hq0, hy0, hanc0⟩ => ⟨hq0, hy0, hanc0 t List.mem_cons_self⟩)
          (fun _ _ st _ _ _ ⟨hq0, hy0, hanc0⟩ => by
            refine ⟨by simp [upd, hqt, hqa, hq0], by simp [upd, hty, hay, hy0], fun w hw => ?_⟩
            have hwa : w ≠ a := fun e => hanc_not_a (e ▸ hw)
            have hwt : w ≠ t := fun e => hanc_not_t (e ▸ hw)
            simp [upd, hwa, hwt, hanc0 w (List.mem_cons_of_mem _ hw)])
          (fun _ _ st _ _ _ _ _ => by
            have hft : f1 st t = (st c && !st a) := by simp [f1]
            have hmv : msbVal rest (f1 st) = msbVal rest st := by
              apply msbVal_congr; intro w hw
              have hwa : w ≠ a := fun e => hrest_not_a (e ▸ hw)
              have hwt : w ≠ t := fun e => hrest_not_t (e ▸ hw)
              simp [f1, upd, hwa, hwt]
            change (if (f1 st) t = true then leafF (base + msbVal rest (f1 st)) (f1 st) else f1 st) = f2 st ∧
              (false ^^ (if (f1 st) t = true then leafPh (base + msbVal rest (f1 st)) (f1 st) else false)) = ph2 st
            rw [hft, hmv]; exact ⟨rfl, Bool.false_xor _⟩)
      -- Step 3: `X a ; CX c t ; unaryIterSome ... (base + 2^rest.length)`
      have hp3_fn : ∀ (h2 : Fin (s + 1 + d) → Bool),
          (∀ i : Fin s0, h2 (Fin.castLE (by omega) i) = h0 i) →
          CatHistSim y read
            (.gate (.literal (.X a)) (.gate (.literal (.CX c t))
              (unaryIterSome q y leaf t rest ancs' (base + 2 ^ rest.length) (s + 1 + d) (by omega)))) h2
            (fun _ => True)
            (fun _ st => st q = false ∧ st y = false ∧ ∀ w ∈ ancs', st w = false)
            (fun _ st =>
              let st' := (st[a ↦ !st a])[t ↦ (if st c then !st t else st t)]
              if (if st c then !st t else st t) then leafF (base + 2 ^ rest.length + msbVal rest st) st' else st')
            (fun _ st =>
              let st' := (st[a ↦ !st a])[t ↦ (if st c then !st t else st t)]
              if (if st c then !st t else st t) then leafPh (base + 2 ^ rest.length + msbVal rest st) st' else false) := by
        intro h2 hh2
        have hstep1 : Straight.gate (.literal (.X a)) (.gate (.literal (.CX c t))
              (unaryIterSome q y leaf t rest ancs' (base + 2 ^ rest.length) (s + 1 + d) (by omega))) =
            (Straight.gate (.literal (.X a)) .done).append
              ((Straight.gate (.literal (.CX c t)) .done).append
                (unaryIterSome q y leaf t rest ancs' (base + 2 ^ rest.length) (s + 1 + d) (by omega))) := rfl
        rw [hstep1]
        have hp3b : CatHistSim y read
            ((Straight.gate (.literal (.CX c t)) .done).append
              (unaryIterSome q y leaf t rest ancs' (base + 2 ^ rest.length) (s + 1 + d) (by omega))) h2
            (fun _ => True)
            (fun _ st => st q = false ∧ st y = false ∧ ∀ w ∈ ancs', st w = false)
            (fun _ st =>
              let st' := st[t ↦ (if st c then !st t else st t)]
              if (if st c then !st t else st t) then leafF (base + 2 ^ rest.length + msbVal rest st) st' else st')
            (fun _ st =>
              let st' := st[t ↦ (if st c then !st t else st t)]
              if (if st c then !st t else st t) then leafPh (base + 2 ^ rest.length + msbVal rest st) st' else false) := by
          refine CatHistSim.seq
            (CatHistSim.ofLitGate y (.CX c t) (by simp [gateWires, hcy, hty]) read h2
              (fun st => st[t ↦ (if st c then !st t else st t)]) (fun _ => false) (fun _ => True)
              (fun st _ => by
                simp only [applyGate_CX_ket, Bool.false_eq_true, ↓reduceIte, one_smul]
                cases hc : st c <;> simp [hc]))
            (fun h3 hpr3 _ => ih ancs' hlen' t htC hancC' hsub haway' hcomm' (base + 2 ^ rest.length) (s + 1 + d) (by omega) h3
              (fun i => by
                have hcast := hpr3 (Fin.castLE (show s0 ≤ s + 1 + d by omega) i)
                rw [← hh2 i, ← hcast]; exact congrArg h3 (Fin.ext rfl)))
            (fun _ _ _ _ _ _ => trivial)
            (fun _ _ _ _ _ _ => trivial)
            (fun _ _ st _ _ _ ⟨hq0, hy0, hanc0⟩ =>
              ⟨by simp [upd, hqt, hq0], by simp [upd, hty, hy0], fun w hw => by
                have hwt : w ≠ t := fun e => hanc_not_t (e ▸ hw)
                simp [upd, hwt, hanc0 w hw]⟩)
            (fun _ _ st _ _ _ _ _ => by
              have hmv : msbVal rest (st[t ↦ (if st c then !st t else st t)]) = msbVal rest st := by
                apply msbVal_congr; intro w hw
                have hwt : w ≠ t := fun e => hrest_not_t (e ▸ hw)
                simp [upd, hwt]
              simp only [upd, Function.update_self, hmv, Bool.false_xor]
              exact ⟨rfl, rfl⟩)
        refine CatHistSim.seq
          (CatHistSim.ofLitGate y (.X a) (by simp [gateWires, hay]) read h2
            (fun st => st[a ↦ !st a]) (fun _ => false) (fun _ => True)
            (fun st _ => by simp only [applyGate_X_ket, Bool.false_eq_true, ↓reduceIte, one_smul]))
          (fun h3 hpr3 h3eq => h3eq ▸ hp3b)
          (fun _ _ _ _ _ _ => trivial)
          (fun _ _ _ _ _ _ => trivial)
          (fun _ _ st _ _ _ ⟨hq0, hy0, hanc0⟩ =>
            ⟨by simp [upd, hqa, hq0], by simp [upd, hay, hy0], fun w hw => by
              have hwa : w ≠ a := fun e => hanc_not_a (e ▸ hw)
              simp [upd, hwa, hanc0 w hw]⟩)
          (fun _ _ st _ _ _ _ _ => by
            have hmv : msbVal rest (st[a ↦ !st a]) = msbVal rest st := by
              apply msbVal_congr; intro w hw
              have hwa : w ≠ a := fun e => hrest_not_a (e ▸ hw)
              simp [upd, hwa]
            have hc' : (st[a ↦ !st a]) c = st c := by simp [upd, hca]
            have ht' : (st[a ↦ !st a]) t = st t := by simp [upd, hat.symm]
            dsimp only
            rw [hc', ht', hmv, Bool.false_xor]
            exact ⟨rfl, rfl⟩)
      -- Combine Steps 1-2 with Step 3 and Step 4 (`andUncomp c a t`)!
      have hp123 : CatHistSim y read
          (((Straight.gate (.literal (.X a)) (andFwd (n := n) (s := s) q y c a t)).append
            (unaryIterSome q y leaf t rest ancs' base (s + 1) (by omega))).append
            (.gate (.literal (.X a)) (.gate (.literal (.CX c t))
              (unaryIterSome q y leaf t rest ancs' (base + 2 ^ rest.length) (s + 1 + d) (by omega))))) h
          (fun _ => True)
          (fun _ st => st q = false ∧ st y = false ∧ ∀ w ∈ t :: ancs', st w = false)
          (fun _ st => (if st c then leafF (base + msbVal (a :: rest) st) st else st)[t ↦ (st c && st a)])
          (fun _ st => if st c then leafPh (base + msbVal (a :: rest) st) st else false) := by
        refine CatHistSim.seq hp12
          (fun h2 hpr2 _ => hp3_fn h2 (fun i => by
            have hcast := hpr2 (Fin.castLE hle i)
            rw [← hh0 i, ← hcast]; exact congrArg h2 (Fin.ext rfl)))
          (fun _ _ _ _ _ _ => trivial)
          (fun _ _ _ _ _ hv => hv)
          (fun _ _ st _ _ _ ⟨hq0, hy0, hanc0⟩ => by
            have hf1q : f1 st q = false := by simp [f1, upd, hqt, hqa, hq0]
            have hf1y : f1 st y = false := by simp [f1, upd, hty, hay, hy0]
            have hf1a : ∀ w ∈ ancs', f1 st w = false := fun w hw => by
              have hwa : w ≠ a := fun e => hanc_not_a (e ▸ hw)
              have hwt : w ≠ t := fun e => hanc_not_t (e ▸ hw)
              simp [f1, upd, hwa, hwt, hanc0 w (List.mem_cons_of_mem _ hw)]
            dsimp only [f2]
            split_ifs
            · refine ⟨(hleaf_pres _ _ q (by simp)).trans hf1q, (hleaf_pres _ _ y (by simp)).trans hf1y,
                fun w hw => (haway' _ _ w (by simp [hw])).trans (hf1a w hw)⟩
            · exact ⟨hf1q, hf1y, hf1a⟩)
          (fun _ _ st _ _ _ _ ⟨_, _, hanc0⟩ => by
            have hcomm_a := fun idx s0 v => hcomm idx s0 a v (by simp)
            have hcomm_t := fun idx s0 v => hcomm idx s0 t v (by simp)
            have h_st_t : st t = false := hanc0 t List.mem_cons_self
            cases hc : st c with
            | false =>
              have h1 : f2 st = st[a ↦ !st a][t ↦ false] := by simp [f2, f1, hc]
              have h2 : (f2 st) c = false := by simp [h1, upd, hca, hct, hc]
              have h3 : (f2 st) t = false := by simp [h1]
              have hrest_eq : (f2 st)[a ↦ !(f2 st) a][t ↦ false] = st[t ↦ false] := by
                funext u; by_cases hut : u = t
                · rw [hut]; simp
                · by_cases hua : u = a
                  · rw [hua]; simp [h1, upd, hat]
                  · simp [h1, upd, hut, hua]
              dsimp only
              simp only [h2, h3, Bool.false_eq_true, ↓reduceIte, ph2, hc, Bool.false_and, Bool.false_xor]
              exact ⟨hrest_eq, trivial⟩
            | true =>
              cases ha : st a with
              | false =>
                have hmv1 : msbVal (a :: rest) st = msbVal rest st := by simp [msbVal, ha]
                have hf1_simp : f1 st = (st[a ↦ true])[t ↦ true] := by simp [f1, hc, ha]
                have hf2_eq : f2 st = leafF (base + msbVal rest st) ((st[a ↦ true])[t ↦ true]) := by
                  simp [f2, hc, ha, hf1_simp]
                have hph2_eq : ph2 st = leafPh (base + msbVal rest st) ((st[a ↦ true])[t ↦ true]) := by
                  simp [ph2, hc, ha, hf1_simp]
                have hf2_comm : f2 st = ((leafF (base + msbVal rest st) st)[a ↦ true])[t ↦ true] := by
                  rw [hf2_eq, (hcomm_t _ _ true).1, (hcomm_a _ _ true).1]
                have hph2_comm : ph2 st = leafPh (base + msbVal rest st) st := by
                  rw [hph2_eq, (hcomm_t _ _ true).2, (hcomm_a _ _ true).2]
                have hf2c : (f2 st) c = true := by
                  rw [hf2_comm]; simp [upd, hct, hca, haway _ st c (by simp), hc]
                have hf2t : (f2 st) t = true := by rw [hf2_comm]; simp
                dsimp only
                simp only [hf2c, hf2t, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                  hc, ha, Bool.and_false, hmv1, hph2_comm, Bool.xor_false]
                refine ⟨?_, trivial⟩
                funext u; by_cases hut : u = t
                · rw [hut]; simp
                · by_cases hua : u = a
                  · rw [hua]; simp [hf2_comm, upd, hat, haway _ st a (by simp), ha]
                  · simp [hf2_comm, upd, hut, hua]
              | true =>
                have hmv1 : msbVal (a :: rest) st = 2 ^ rest.length + msbVal rest st := by simp [msbVal, ha]
                have hf2_eq : f2 st = (st[a ↦ false])[t ↦ false] := by simp [f2, f1, hc, ha]
                have hph2_eq : ph2 st = false := by simp [ph2, hc, ha]
                have hf2c : (f2 st) c = true := by rw [hf2_eq]; simp [upd, hct, hca, hc]
                have hf2t : (f2 st) t = false := by rw [hf2_eq]; simp
                have hmv2 : msbVal rest (f2 st) = msbVal rest st := by
                  apply msbVal_congr; intro w hw
                  have hwa : w ≠ a := fun e => hrest_not_a (e ▸ hw)
                  have hwt : w ≠ t := fun e => hrest_not_t (e ▸ hw)
                  rw [hf2_eq]; simp [upd, hwa, hwt]
                have hst' : (f2 st)[a ↦ !(f2 st) a][t ↦ true] = st[t ↦ true] := by
                  funext u; by_cases hut : u = t
                  · rw [hut]; simp
                  · by_cases hua : u = a
                    · rw [hua]; simp [hf2_eq, upd, hat, ha]
                    · simp [hf2_eq, upd, hut, hua]
                dsimp only
                simp only [hf2c, hf2t, Bool.not_false, ↓reduceIte, hst', hmv2, hph2_eq,
                  Bool.false_xor, hc, ha, Bool.and_self, hmv1, Nat.add_assoc]
                exact ⟨(hcomm_t _ st true).1, (hcomm_t _ st true).2⟩)
      -- Step 4: `andUncomp c a t` erases `t = st c && st a` back to `false`!
      rw [unaryIterSome]
      refine (CatHistSim.castEnd _ (CatHistSim.seq hp123
        (fun h3 _ _ => andUncomp_sim y c a t h4 read h3)
        (fun _ _ _ _ _ _ => trivial)
        (fun _ _ _ _ _ hv => hv)
        (fun _ _ st _ _ _ _ => by
          have hc' : (if st c then leafF (base + msbVal (a :: rest) st) st else st) c = st c := by
            split_ifs <;> simp [haway _ st c (by simp)]
          have ha' : (if st c then leafF (base + msbVal (a :: rest) st) st else st) a = st a := by
            split_ifs <;> simp [haway _ st a (by simp)]
          simp [upd, hct, hat, hc', ha'])
        (fun _ _ st _ _ _ _ ⟨_, _, hanc0⟩ => by
          have hst_t : st t = false := hanc0 t List.mem_cons_self
          have hupd : ((if st c then leafF (base + msbVal (a :: rest) st) st else st)[t ↦ (st c && st a)])[t ↦ false] =
              (if st c then leafF (base + msbVal (a :: rest) st) st else st) := by
            funext u; by_cases hut : u = t
            · rw [hut]
              simp only [upd, Function.update_self]
              split_ifs
              · exact ((haway _ st t (by simp)).trans hst_t).symm
              · exact hst_t.symm
            · simp [upd, hut]
          exact ⟨hupd, Bool.xor_false _⟩))).weaken
        (fun _ _ _ => trivial) (fun _ _ _ hv => hv) (fun _ _ _ _ _ => ⟨rfl, rfl⟩)

/-- Exact simulation of `unaryIterRoot`: applies `(leafF (msbVal (a :: rest) st), leafPh (msbVal (a :: rest) st))`! -/
theorem unaryIterRoot_sim {n s0 : Nat} (q y : Wire)
    (leaf : (cur : Nat) → (s0 ≤ cur) → Wire → Nat → Straight n cur cur)
    (read : ConstantBit n → Bool) (h0 : Fin s0 → Bool)
    (leafF : Nat → BasisState → BasisState)
    (leafPh : Nat → BasisState → Bool)
    (a : Wire) (rest ancs : List Wire) (hlen : ancs.length = rest.length)
    (hleaf_sim : ∀ (cur : Nat) (hle : s0 ≤ cur) (c : Wire) (hc : c ∈ a :: ancs) (idx : Nat) (h : Fin cur → Bool),
      (∀ i : Fin s0, h (Fin.castLE hle i) = h0 i) →
      CatHistSim y read (leaf cur hle c idx) h
        (fun h' => h' = h) (fun _ _ => True)
        (fun _ st => if st c then leafF idx st else st)
        (fun _ st => if st c then leafPh idx st else false))
    (hleaf_pres : ∀ (idx : Nat) (st : BasisState) (u : Wire), u ∈ [q, y] → leafF idx st u = st u)
    (hnd : (q :: y :: a :: (rest ++ ancs)).Nodup)
    (hleaf_away : ∀ idx st u, u ∈ a :: (rest ++ ancs) → leafF idx st u = st u)
    (hleaf_comm : ∀ idx st w v, w ∈ a :: (rest ++ ancs) →
      leafF idx (st[w ↦ v]) = (leafF idx st)[w ↦ v] ∧ leafPh idx (st[w ↦ v]) = leafPh idx st)
    (s : Nat) (hle : s0 ≤ s) (h : Fin s → Bool)
    (hh0 : ∀ i : Fin s0, h (Fin.castLE hle i) = h0 i) :
    CatHistSim y read (unaryIterRoot q y leaf a rest ancs s hle) h
      (fun _ => True)
      (fun _ st => st q = false ∧ st y = false ∧ ∀ w ∈ ancs, st w = false)
      (fun _ st => leafF (msbVal (a :: rest) st) st)
      (fun _ st => leafPh (msbVal (a :: rest) st) st) := by
  have hcnt := List.nodup_iff_count.mp hnd
  have hay : y ≠ a := by intro e; subst e; have hu := hcnt y; simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at hu; omega
  have hqa : q ≠ a := by intro e; subst e; have hu := hcnt q; simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at hu; omega
  have hrest_not_a : a ∉ rest := by
    intro hm; have h1 := List.count_pos_iff.mpr hm; have hu := hcnt a
    simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at hu; omega
  have hanc_not_a : a ∉ ancs := by
    intro hm; have h1 := List.count_pos_iff.mpr hm; have hu := hcnt a
    simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at hu; omega
  have hancC : ancs ⊆ a :: ancs := fun u hu => List.mem_cons_of_mem _ hu
  have hL : CatHistSim y read
      (.gate (.literal (.X a)) (unaryIterSome q y leaf a rest ancs 0 s hle)) h
      (fun _ => True)
      (fun _ st => st q = false ∧ st y = false ∧ ∀ w ∈ ancs, st w = false)
      (fun _ st => if !st a then (leafF (msbVal rest st) st)[a ↦ true] else st[a ↦ false])
      (fun _ st => if !st a then leafPh (msbVal rest st) st else false) := by
    have hstep : Straight.gate (.literal (.X a)) (unaryIterSome q y leaf a rest ancs 0 s hle) =
        (Straight.gate (.literal (.X a)) .done).append (unaryIterSome q y leaf a rest ancs 0 s hle) := rfl
    rw [hstep]
    refine CatHistSim.seq
      (CatHistSim.ofLitGate y (.X a) (by simp [gateWires, hay]) read h
        (fun st => st[a ↦ !st a]) (fun _ => false) (fun _ => True)
        (fun st _ => by simp only [applyGate_X_ket, Bool.false_eq_true, ↓reduceIte, one_smul]))
      (fun h1 _ h1eq => h1eq ▸ unaryIterSome_sim q y (a :: ancs) leaf read h0 leafF leafPh hleaf_sim hleaf_pres
        rest ancs hlen a List.mem_cons_self hancC hnd hleaf_away hleaf_comm 0 s hle h hh0)
      (fun _ _ _ _ _ _ => trivial)
      (fun _ _ _ _ _ _ => trivial)
      (fun _ _ st _ _ _ ⟨hq0, hy0, hanc0⟩ =>
        ⟨by simp [upd, hqa, hq0], by simp [upd, hay, hy0], fun w hw => by
          have hwa : w ≠ a := fun e => hanc_not_a (e ▸ hw)
          simp [upd, hwa, hanc0 w hw]⟩)
      (fun _ _ st _ _ _ _ _ => by
        have hmv : msbVal rest (st[a ↦ !st a]) = msbVal rest st := by
          apply msbVal_congr; intro w hw; have hwa : w ≠ a := fun e => hrest_not_a (e ▸ hw); simp [upd, hwa]
        simp only [upd, Function.update_self, Nat.zero_add, hmv, Bool.false_xor]
        cases ha : st a
        · simp only [Bool.not_false, ↓reduceIte]
          exact hleaf_comm (msbVal rest st) st a true (by simp)
        · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          exact ⟨trivial, trivial⟩)
  have hR_fn : ∀ (h1 : Fin (s + 2 * (2 ^ rest.length - 1)) → Bool),
      (∀ i : Fin s0, h1 (Fin.castLE (by omega) i) = h0 i) →
      CatHistSim y read
        (.gate (.literal (.X a))
          (unaryIterSome q y leaf a rest ancs (2 ^ rest.length) (s + 2 * (2 ^ rest.length - 1)) (by omega))) h1
        (fun _ => True)
        (fun _ st => st q = false ∧ st y = false ∧ ∀ w ∈ ancs, st w = false)
        (fun _ st => if !st a then leafF (2 ^ rest.length + msbVal rest st) (st[a ↦ true]) else st[a ↦ false])
        (fun _ st => if !st a then leafPh (2 ^ rest.length + msbVal rest st) (st[a ↦ true]) else false) := by
    intro h1 hh1
    have hstep : Straight.gate (.literal (.X a))
          (unaryIterSome q y leaf a rest ancs (2 ^ rest.length) (s + 2 * (2 ^ rest.length - 1)) (by omega)) =
        (Straight.gate (.literal (.X a)) .done).append
          (unaryIterSome q y leaf a rest ancs (2 ^ rest.length) (s + 2 * (2 ^ rest.length - 1)) (by omega)) := rfl
    rw [hstep]
    refine CatHistSim.seq
      (CatHistSim.ofLitGate y (.X a) (by simp [gateWires, hay]) read h1
        (fun st => st[a ↦ !st a]) (fun _ => false) (fun _ => True)
        (fun st _ => by simp only [applyGate_X_ket, Bool.false_eq_true, ↓reduceIte, one_smul]))
      (fun h2 _ h2eq => h2eq ▸ unaryIterSome_sim q y (a :: ancs) leaf read h0 leafF leafPh hleaf_sim hleaf_pres
        rest ancs hlen a List.mem_cons_self hancC hnd hleaf_away hleaf_comm (2 ^ rest.length) (s + 2 * (2 ^ rest.length - 1)) (by omega) h1 hh1)
      (fun _ _ _ _ _ _ => trivial)
      (fun _ _ _ _ _ _ => trivial)
      (fun _ _ st _ _ _ ⟨hq0, hy0, hanc0⟩ =>
        ⟨by simp [upd, hqa, hq0], by simp [upd, hay, hy0], fun w hw => by
          have hwa : w ≠ a := fun e => hanc_not_a (e ▸ hw)
          simp [upd, hwa, hanc0 w hw]⟩)
      (fun _ _ st _ _ _ _ _ => by
        have hmv : msbVal rest (st[a ↦ !st a]) = msbVal rest st := by
          apply msbVal_congr; intro w hw; have hwa : w ≠ a := fun e => hrest_not_a (e ▸ hw); simp [upd, hwa]
        simp only [upd, Function.update_self, hmv, Bool.false_xor]
        cases ha : st a
        · simp only [Bool.not_false, ↓reduceIte]; exact ⟨trivial, trivial⟩
        · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]; exact ⟨trivial, trivial⟩)
  rw [unaryIterRoot]
  have hroot : CatHistSim y read
      ((Straight.gate (.literal (.X a)) (unaryIterSome q y leaf a rest ancs 0 s hle)).append
        (Straight.gate (.literal (.X a))
          (unaryIterSome q y leaf a rest ancs (2 ^ rest.length) (s + 2 * (2 ^ rest.length - 1)) (by omega)))) h
      (fun _ => True)
      (fun _ st => st q = false ∧ st y = false ∧ ∀ w ∈ ancs, st w = false)
      (fun _ st => leafF (msbVal (a :: rest) st) st)
      (fun _ st => leafPh (msbVal (a :: rest) st) st) := CatHistSim.seq hL
    (fun h1 hpr1 _ => hR_fn h1 (fun i => by
      have hcast := hpr1 (Fin.castLE hle i)
      rw [← hh0 i, ← hcast]; exact congrArg h1 (Fin.ext rfl)))
    (fun _ _ _ _ _ _ => trivial)
    (fun _ _ _ _ _ hv => hv)
    (fun _ _ st _ _ _ ⟨hq0, hy0, hanc0⟩ => by
      cases ha : st a <;> simp only [ha, Bool.not_false, Bool.not_true, ↓reduceIte, Bool.false_eq_true]
      · exact ⟨by simp [upd, hqa, hleaf_pres _ _ q (by simp), hq0],
          by simp [upd, hay, hleaf_pres _ _ y (by simp), hy0],
          fun w hw => by
            have hwa : w ≠ a := fun e => hanc_not_a (e ▸ hw)
            simp [upd, hwa, hleaf_away _ _ w (by simp [hw]), hanc0 w hw]⟩
      · exact ⟨by simp [upd, hqa, hq0], by simp [upd, hay, hy0], fun w hw => by
          have hwa : w ≠ a := fun e => hanc_not_a (e ▸ hw)
          simp [upd, hwa, hanc0 w hw]⟩)
    (fun _ _ st _ _ _ _ _ => by
      cases ha : st a with
      | false =>
        have hmv : msbVal (a :: rest) st = msbVal rest st := by simp [msbVal, ha]
        have hupd : ((leafF (msbVal rest st) st)[a ↦ true])[a ↦ false] = leafF (msbVal rest st) st := by
          funext u; by_cases hua : u = a
          · rw [hua]; simp [hleaf_away _ st a (by simp), ha]
          · simp [upd, hua]
        simp only [ha, Bool.not_false, ↓reduceIte, upd, Function.update_self, Bool.not_true,
          Bool.false_eq_true, Bool.xor_false, hmv]
        exact ⟨hupd, trivial⟩
      | true =>
        have hmv : msbVal (a :: rest) st = 2 ^ rest.length + msbVal rest st := by simp [msbVal, ha]
        have hmv_upd : msbVal rest (st[a ↦ false]) = msbVal rest st := by
          apply msbVal_congr; intro w hw; have hwa : w ≠ a := fun e => hrest_not_a (e ▸ hw); simp [upd, hwa]
        have hupd : (st[a ↦ false])[a ↦ true] = st := by
          funext u; by_cases hua : u = a
          · rw [hua]; simp [ha]
          · simp [upd, hua]
        simp only [ha, Bool.not_true, Bool.false_eq_true, ↓reduceIte, upd, Function.update_self,
          Bool.not_false, hupd, hmv_upd, Bool.false_xor, hmv]
        exact ⟨trivial, trivial⟩)
  exact (CatHistSim.castEnd _ hroot).weaken
    (fun _ _ _ => trivial) (fun _ _ _ hv => hv) (fun _ _ _ _ _ => ⟨rfl, rfl⟩)

/-! ## Section 3. Classical-Table QROM Load & Measured-X Clear (`clQromLoad`, `clQromClear`) -/

/-- Compute `cnt` classical dot-product parities `par[v] = clVecDot (tbl v) mask` for `v < cnt`.
    Uses `cnt * (2 * m + 1)` classical measurements (`0` T-model). -/
def clDotTableP {n m : Nat} (cl0 cl1 : Wire) :
    (cnt s : Nat) → (∀ v, v < cnt → ClVec m s) → ClVec m s → Straight n s (s + cnt * (2 * m + 1))
  | 0, s, _, _ => castStraight (by omega) (.done : Straight n s s)
  | cnt + 1, s, tbl, mask =>
    castStraight (by ring)
      ((clDotParityP cl0 cl1 m s (tbl 0 (Nat.zero_lt_succ cnt)) mask).append
        (clDotTableP cl0 cl1 cnt (s + 2 * m + 1)
          (fun v hv => castVec (by omega) (tbl (v + 1) (Nat.succ_lt_succ hv)))
          (castVec (by omega) mask)))

def clDotTableSlot (m cnt s : Nat) (v : Nat) (hv : v < cnt) : Fin (s + cnt * (2 * m + 1)) :=
  ⟨s + v * (2 * m + 1) + 2 * m, by
    have h1 : (v + 1) * (2 * m + 1) ≤ cnt * (2 * m + 1) := Nat.mul_le_mul_right _ hv
    rw [Nat.add_mul, Nat.one_mul] at h1; omega⟩

theorem clDotTableP_spec {n m : Nat} (cl0 cl1 : Wire) (hne : cl0 ≠ cl1) (cnt : Nat) :
    ∀ (s : Nat) (tbl : ∀ v, v < cnt → ClVec m s) (mask : ClVec m s),
      ClSpec cl0 cl1 (clDotTableP (n := n) (m := m) cl0 cl1 cnt s tbl mask)
        (fun h h' => ∀ v (hv : v < cnt), h' (clDotTableSlot m cnt s v hv) = clVecDot (tbl v hv) mask h) := by
  induction cnt with
  | zero =>
    intro s tbl mask
    exact (ClSpec.castEnd (by omega) (clNopP_spec cl0 cl1 s)).weaken (fun _ _ _ _ v hv => by omega)
  | succ cnt ih =>
    intro s tbl mask
    refine (ClSpec.seqCast (by ring)
      (clDotParityP_spec (n := n) cl0 cl1 hne m s (tbl 0 (Nat.zero_lt_succ cnt)) mask)
      (ih (s + 2 * m + 1)
        (fun v hv => castVec (by omega) (tbl (v + 1) (Nat.succ_lt_succ hv)))
        (castVec (by omega) mask))).weaken ?_
    intro h h' _ ⟨h1, hp01, hp12, hd0, hrest⟩ v hv
    cases v with
    | zero =>
      have hcast_eq : h' (clDotTableSlot m (cnt + 1) s 0 hv) =
          h1 ⟨s + 2 * m, by omega⟩ := by
        have hp := hp12 ⟨s + 2 * m, by omega⟩
        rw [← hp]; apply congrArg h'; apply Fin.ext; simp [clDotTableSlot]
      rw [hcast_eq, hd0]
    | succ v' =>
      have hrv := hrest v' (Nat.lt_of_succ_lt_succ hv)
      dsimp only at hrv
      have hcast_eq : h' (clDotTableSlot m (cnt + 1) s (v' + 1) hv) =
          h' (Fin.cast (show s + 2 * m + 1 + cnt * (2 * m + 1) = s + (cnt + 1) * (2 * m + 1) by ring)
            (clDotTableSlot m cnt (s + 2 * m + 1) v' (Nat.lt_of_succ_lt_succ hv))) := by
        apply congrArg h'; apply Fin.ext; simp only [clDotTableSlot, Fin.val_cast]; ring
      rw [hcast_eq, hrv, clVecDot_castVec (show s ≤ s + 2 * m + 1 by omega) _ mask h h1 hp01]

/-- Classical-table QROM Load: given address bits `a :: rest` (MSB-first, `w = 1 + rest.length`)
    and classical table `tbl : ∀ v < 2^w, ClVec tmp.length s`, XORs `tbl[msbVal (a :: rest) st]`
    into `tmp`. Costs `2^w - 2` Toffolis and `w - 1` clean ancillas `ancs`. -/
def clQromLoad {n s : Nat} (q y : Wire) (a : Wire) (rest ancs tmp : List Wire)
    (tbl : ∀ v, v < 2 ^ (rest.length + 1) → ClVec tmp.length s) :
    Straight n s (s + 4 * (2 ^ rest.length - 1)) :=
  unaryIterRoot q y
    (fun cur hle ctrl idx =>
      if hidx : idx < 2 ^ (rest.length + 1) then
        clCXWord ctrl tmp (castVec hle (tbl idx hidx))
      else .done)
    a rest ancs s le_rfl

/-- Classical-table QROM Measured-X Clear: uncomputes `tmp = tbl[msbVal (a :: rest) st]` back
    to `|0⟩` with exact `+1` phase using `xMeasureReg tmp` + `clDotTableP` + `unaryIterRoot` (`Z`).
    Costs `2^w - 2` Toffolis and `w - 1` clean ancillas `ancs`. -/
def clQromClear {n s : Nat} (q y cl0 cl1 : Wire) (a : Wire) (rest ancs tmp : List Wire)
    (tbl : ∀ v, v < 2 ^ (rest.length + 1) → ClVec tmp.length s) :
    Straight n s (s + tmp.length + 2 ^ (rest.length + 1) * (2 * tmp.length + 1) + 4 * (2 ^ rest.length - 1)) :=
  let s1 := s + tmp.length
  let s2 := s1 + 2 ^ (rest.length + 1) * (2 * tmp.length + 1)
  let p1 : Straight n s s1 := xMeasureReg tmp s
  let mVec : ClVec tmp.length s1 := slotVec tmp.length s 0 1 s1 (fun i => by omega)
  let p2 : Straight n s1 s2 :=
    clDotTableP cl0 cl1 (2 ^ (rest.length + 1)) s1
      (fun v hv => castVec (by omega) (tbl v hv)) mVec
  let p3 : Straight n s2 (s2 + 4 * (2 ^ rest.length - 1)) :=
    unaryIterRoot q y
      (fun cur hle ctrl idx =>
        if hidx : idx < 2 ^ (rest.length + 1) then
          clZGate (Fin.castLE hle (clDotTableSlot tmp.length (2 ^ (rest.length + 1)) s1 idx hidx)) ctrl
        else .done)
      a rest ancs s2 le_rfl
  (p1.append p2).append p3

theorem clQromLoad_tCount {n s : Nat} (q y a : Wire) (rest ancs tmp : List Wire)
    (hlen : ancs.length = rest.length)
    (tbl : ∀ v, v < 2 ^ (rest.length + 1) → ClVec tmp.length s)
    (read : ConstantBit n → Bool) (h : Fin s → Bool) :
    ((clQromLoad (n := n) q y a rest ancs tmp tbl).instantiate read h).tCount ≤
      4 * (2 ^ (rest.length + 1) - 2) := by
  unfold clQromLoad
  apply unaryIterRoot_tCount q y _ (fun cur hle ctrl idx r hh => by
    split_ifs with hidx
    · exact clCXWord_tCount ctrl tmp _ r hh
    · rfl) a rest ancs hlen s le_rfl read h

theorem clQromClear_tCount {n s : Nat} (q y cl0 cl1 a : Wire) (hne : cl0 ≠ cl1)
    (rest ancs tmp : List Wire) (hlen : ancs.length = rest.length)
    (tbl : ∀ v, v < 2 ^ (rest.length + 1) → ClVec tmp.length s)
    (read : ConstantBit n → Bool) (h : Fin s → Bool) :
    ((clQromClear (n := n) q y cl0 cl1 a rest ancs tmp tbl).instantiate read h).tCount ≤
      4 * (2 ^ (rest.length + 1) - 2) := by
  unfold clQromClear
  have h1 : ((xMeasureReg (n := n) tmp s).instantiate read h).tCount ≤ 0 := by rw [xMeasureReg_tCount]
  have h2 : ∀ h1, ((clDotTableP (n := n) cl0 cl1 (2 ^ (rest.length + 1)) (s + tmp.length)
      (fun v hv => castVec (by omega) (tbl v hv))
      (slotVec tmp.length s 0 1 (s + tmp.length) (fun i => by omega))).instantiate read h1).tCount ≤ 0 := by
    intro h1
    obtain ⟨_, hsd, _, _⟩ := (clDotTableP_spec (n := n) cl0 cl1 hne (2 ^ (rest.length + 1))
      (s + tmp.length) (fun v hv => castVec (by omega) (tbl v hv))
      (slotVec tmp.length s 0 1 (s + tmp.length) (fun i => by omega))).exists_eval
    rw [hsd.t0]
  have h3 : ∀ h2, ((unaryIterRoot (n := n) q y
      (fun cur hle ctrl idx =>
        if hidx : idx < 2 ^ (rest.length + 1) then
          clZGate (Fin.castLE hle (clDotTableSlot tmp.length (2 ^ (rest.length + 1)) (s + tmp.length) idx hidx)) ctrl
        else .done)
      a rest ancs _ le_rfl).instantiate read h2).tCount ≤ 4 * (2 ^ (rest.length + 1) - 2) := fun h2 =>
    unaryIterRoot_tCount q y _ (fun cur hle ctrl idx r hh => by
      split_ifs with hidx
      · exact clZGate_tCount _ ctrl r hh
      · rfl) a rest ancs hlen _ le_rfl read h2
  have h12 := straight_append_tCount_le _ _ read h 0 0 h1 h2
  exact (straight_append_tCount_le _ _ read h 0 _ h12 h3).trans (by omega)

theorem clQromLoad_sim {n s : Nat} (q y a : Wire) (rest ancs tmp : List Wire)
    (hlen : ancs.length = rest.length)
    (hnd : (q :: y :: a :: (rest ++ ancs ++ tmp)).Nodup)
    (tbl : ∀ v, v < 2 ^ (rest.length + 1) → ClVec tmp.length s)
    (read : ConstantBit n → Bool) (h : Fin s → Bool) :
    CatHistSim y read (clQromLoad (n := n) q y a rest ancs tmp tbl) h
      (fun _ => True)
      (fun _ st => st q = false ∧ st y = false ∧ ∀ w ∈ ancs, st w = false)
      (fun _ st => xorWordBasis true tmp (tbl (msbVal (a :: rest) st) (by simpa using msbVal_lt (a :: rest) st)) h st)
      (fun _ _ => false) := by
  have hcnt := List.nodup_iff_count.mp hnd
  have hnd_sub : (q :: y :: a :: (rest ++ ancs)).Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have hu := hcnt u
    simp only [List.count_cons, List.count_append] at hu ⊢; omega
  have hnot_tmp : ∀ u ∈ q :: y :: a :: (rest ++ ancs), u ∉ tmp := fun u hu hmt => by
    have h1 := List.count_pos_iff.mpr hu; have h2 := List.count_pos_iff.mpr hmt; have h3 := hcnt u
    simp only [List.count_cons, List.count_append] at h1 h3; omega
  have hy_not_tmp : y ∉ tmp := hnot_tmp y (by simp)
  let hleafF : Nat → BasisState → BasisState := fun idx st =>
    if hidx : idx < 2 ^ (rest.length + 1) then xorWordBasis true tmp (tbl idx hidx) h st else st
  have hcast_xor : ∀ (cur : Nat) (hle : s ≤ cur) (hcur : Fin cur → Bool)
      (hh0 : ∀ i : Fin s, hcur (Fin.castLE hle i) = h i)
      (cond : Bool) (ws : List Wire) (v : ClVec ws.length s) (st : BasisState),
      xorWordBasis cond ws (castVec hle v) hcur st = xorWordBasis cond ws v h st := by
    intro cur hle hcur hh0 cond ws
    induction ws with
    | nil => intro _ _; rfl
    | cons w ws ih =>
      intro v st
      simp only [xorWordBasis, castVec, hh0 (v 0)]
      exact ih (fun i => v i.succ) _
  unfold clQromLoad
  refine (unaryIterRoot_sim q y _ read h hleafF (fun _ _ => false) a rest ancs hlen
    (fun cur hle ctrl hctrl idx hcur hh0 => by
      dsimp only; split_ifs with hidx
      · have hcy : y ≠ ctrl := by
          intro e; subst e; have h1 := List.count_pos_iff.mpr hctrl; have h3 := hcnt y
          simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at h1 h3; omega
        have hct : ctrl ∉ tmp := hnot_tmp ctrl (by simp only [List.mem_cons, List.mem_append] at hctrl ⊢; tauto)
        refine (clCXWord_sim y ctrl hcy tmp hy_not_tmp hct (castVec hle (tbl idx hidx)) read hcur).weaken
          (fun _ _ h => h) (fun _ _ _ _ => trivial) (fun h' st _ h'eq _ => ?_)
        rw [h'eq]
        refine ⟨?_, by simp⟩
        cases hc : st ctrl
        · simp [hc, xorWordBasis_false]
        · simp [hc, hleafF, hidx, hcast_xor cur hle hcur hh0 true tmp (tbl idx hidx) st]
      · exact (CatHistSim.ofDone y read hcur).weaken (fun _ _ h => h) (fun _ _ _ _ => trivial)
          (fun _ st _ _ _ => by simp [hleafF, hidx]))
    (fun idx st u hu => by
      dsimp only [hleafF]; split_ifs
      · exact xorWordBasis_outside true tmp _ h st u (hnot_tmp u (by simp at hu; rcases hu with rfl | rfl <;> simp))
      · rfl)
    hnd_sub
    (fun idx st u hu => by
      dsimp only [hleafF]; split_ifs
      · exact xorWordBasis_outside true tmp _ h st u (hnot_tmp u (by simp [hu]))
      · rfl)
    (fun idx st w v hw => by
      have hw_not : w ∉ tmp := hnot_tmp w (by simp [hw])
      refine ⟨?_, rfl⟩
      dsimp only [hleafF]; split_ifs with hidx
      · have hcomm_x : ∀ (ws : List Wire) (hw' : w ∉ ws) (vec : ClVec ws.length s) (s0 : BasisState),
            xorWordBasis true ws vec h (s0[w ↦ v]) = (xorWordBasis true ws vec h s0)[w ↦ v] := by
          intro ws; induction ws with
          | nil => intro _ _ _; rfl
          | cons x xs ihx =>
            intro hw' vec s0
            have hwx : w ≠ x := fun e => hw' (e ▸ List.mem_cons_self)
            have hwxs : w ∉ xs := fun hm => hw' (List.mem_cons_of_mem _ hm)
            simp only [xorWordBasis, Bool.true_and]
            cases h (vec 0) with
            | false => exact ihx hwxs _ s0
            | true =>
              have hsw : (s0[w ↦ v])[x ↦ !(s0[w ↦ v]) x] = (s0[x ↦ !s0 x])[w ↦ v] := by
                funext u; by_cases hux : u = x
                · rw [hux]; simp [upd, hwx.symm]
                · by_cases huw : u = w
                  · rw [huw]; simp [upd, hwx]
                  · simp [upd, hux, huw]
              rw [hsw]; exact ihx hwxs _ _
        exact hcomm_x tmp hw_not (tbl idx hidx) st
      · rfl)
    s le_rfl h (fun _ => rfl)).weaken
    (fun _ _ _ => trivial) (fun _ _ _ hv => hv)
    (fun _ st _ _ _ => by
      have hlt : msbVal (a :: rest) st < 2 ^ (rest.length + 1) := by simpa using msbVal_lt (a :: rest) st
      simp [hleafF, hlt])

theorem clQromLoad_wf {n s : Nat} (q y a : Wire) (rest ancs tmp : List Wire)
    (hlen : ancs.length = rest.length)
    (hnd : (q :: y :: a :: (rest ++ ancs ++ tmp)).Nodup)
    (tbl : ∀ v, v < 2 ^ (rest.length + 1) → ClVec tmp.length s) :
    (clQromLoad (n := n) q y a rest ancs tmp tbl).WellFormed := by
  have hcnt := List.nodup_iff_count.mp hnd
  have hnd_sub : (q :: y :: a :: (rest ++ ancs)).Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have hu := hcnt u
    simp only [List.count_cons, List.count_append] at hu ⊢; omega
  unfold clQromLoad
  refine unaryIterRoot_wf q y _ a rest ancs hlen (fun cur hle ctrl idx hctrl => ?_) hnd_sub s le_rfl
  dsimp only; split_ifs
  · apply clCXWord_wf
    intro hmt
    have h1 := List.count_pos_iff.mpr hctrl; have h2 := List.count_pos_iff.mpr hmt; have h3 := hcnt ctrl
    simp only [List.count_cons, List.count_append] at h1 h3; omega
  · trivial

theorem clQromLoad_slots {n s : Nat} (q y a : Wire) (rest ancs tmp : List Wire)
    (hlen : ancs.length = rest.length)
    (tbl : ∀ v, v < 2 ^ (rest.length + 1) → ClVec tmp.length s) :
    (clQromLoad (n := n) q y a rest ancs tmp tbl).gateSlots ≤
      2 ^ (rest.length + 1) * tmp.length + 100 * (2 ^ (rest.length + 1) - 1) := by
  unfold clQromLoad
  exact unaryIterRoot_slots q y _ tmp.length (fun cur hle ctrl idx => by
    split_ifs
    · exact le_of_eq (clCXWord_slots ctrl tmp _)
    · simp [Straight.gateSlots]) a rest ancs hlen s le_rfl

theorem clQromLoad_removed {n s : Nat} (q y a : Wire) (rest ancs tmp : List Wire)
    (hlen : ancs.length = rest.length)
    (tbl : ∀ v, v < 2 ^ (rest.length + 1) → ClVec tmp.length s) :
    removed 21 (clQromLoad (n := n) q y a rest ancs tmp tbl) = 0 := by
  unfold clQromLoad
  exact unaryIterRoot_removed q y _ (fun cur hle ctrl idx => by
    split_ifs
    · exact clCXWord_removed 21 ctrl tmp _
    · rfl) a rest ancs hlen s le_rfl

theorem clQromLoad_wires {n s : Nat} (q y a : Wire) (rest ancs tmp S : List Wire)
    (hlen : ancs.length = rest.length)
    (hq : q ∈ S) (hy : y ∈ S) (ha : a ∈ S) (hrest : rest ⊆ S) (hanc : ancs ⊆ S) (htmp : tmp ⊆ S)
    (tbl : ∀ v, v < 2 ^ (rest.length + 1) → ClVec tmp.length s) :
    ChallengeMigration.straightWires (clQromLoad (n := n) q y a rest ancs tmp tbl) ⊆ S := by
  unfold clQromLoad
  exact unaryIterRoot_wires q y S _ (fun cur hle ctrl idx hc => by
    split_ifs
    · exact (clCXWord_wires ctrl tmp _).trans (List.cons_subset.mpr ⟨hc, htmp⟩)
    · intro u hu; cases hu) hq hy a ha rest ancs hlen hrest hanc s le_rfl

theorem clQromClear_wf {n s : Nat} (q y cl0 cl1 a : Wire) (hne : cl0 ≠ cl1)
    (rest ancs tmp : List Wire) (hlen : ancs.length = rest.length)
    (hnd : (q :: y :: a :: (rest ++ ancs)).Nodup)
    (tbl : ∀ v, v < 2 ^ (rest.length + 1) → ClVec tmp.length s) :
    (clQromClear (n := n) q y cl0 cl1 a rest ancs tmp tbl).WellFormed := by
  unfold clQromClear
  obtain ⟨_, hsd, _, _⟩ := (clDotTableP_spec (n := n) cl0 cl1 hne (2 ^ (rest.length + 1))
    (s + tmp.length) (fun v hv => castVec (by omega) (tbl v hv))
    (slotVec tmp.length s 0 1 (s + tmp.length) (fun i => by omega))).exists_eval
  exact straight_append_wf (straight_append_wf (xMeasureReg_wf tmp s) hsd.wf)
    (unaryIterRoot_wf q y _ a rest ancs hlen (fun cur hle ctrl idx _ => by
      split_ifs <;> trivial) hnd _ le_rfl)

theorem clQromClear_slots {n s : Nat} (q y cl0 cl1 a : Wire) (hne : cl0 ≠ cl1)
    (rest ancs tmp : List Wire) (hlen : ancs.length = rest.length)
    (tbl : ∀ v, v < 2 ^ (rest.length + 1) → ClVec tmp.length s) :
    (clQromClear (n := n) q y cl0 cl1 a rest ancs tmp tbl).gateSlots ≤
      6 * (2 ^ (rest.length + 1) * (2 * tmp.length + 1)) +
        3 * 2 ^ (rest.length + 1) + 100 * (2 ^ (rest.length + 1) - 1) := by
  unfold clQromClear
  rw [straight_append_gateSlots, straight_append_gateSlots, xMeasureReg_slots]
  have h2 := (clDotTableP_spec (n := n) cl0 cl1 hne (2 ^ (rest.length + 1))
    (s + tmp.length) (fun v hv => castVec (by omega) (tbl v hv))
    (slotVec tmp.length s 0 1 (s + tmp.length) (fun i => by omega))).slots
  have h3 := unaryIterRoot_slots (n := n) q y
    (fun cur hle ctrl idx =>
      if hidx : idx < 2 ^ (rest.length + 1) then
        clZGate (Fin.castLE hle (clDotTableSlot tmp.length (2 ^ (rest.length + 1)) (s + tmp.length) idx hidx)) ctrl
      else (.done : Straight n cur cur))
    3 (fun cur hle ctrl idx => by dsimp only; split_ifs <;> simp [clZGate, Straight.gateSlots])
    a rest ancs hlen _ le_rfl
  omega

theorem clQromClear_removed {n s : Nat} (q y cl0 cl1 a : Wire) (hne : cl0 ≠ cl1)
    (rest ancs tmp : List Wire) (hlen : ancs.length = rest.length)
    (tbl : ∀ v, v < 2 ^ (rest.length + 1) → ClVec tmp.length s) :
    removed 21 (clQromClear (n := n) q y cl0 cl1 a rest ancs tmp tbl) = 0 := by
  unfold clQromClear
  obtain ⟨_, hsd, _, _⟩ := (clDotTableP_spec (n := n) cl0 cl1 hne (2 ^ (rest.length + 1))
    (s + tmp.length) (fun v hv => castVec (by omega) (tbl v hv))
    (slotVec tmp.length s 0 1 (s + tmp.length) (fun i => by omega))).exists_eval
  rw [straight_append_removed, straight_append_removed, xMeasureReg_removed, hsd.rem0,
    unaryIterRoot_removed q y _ (fun cur hle ctrl idx => by
      split_ifs
      · rfl
      · rfl) a rest ancs hlen _ le_rfl]

theorem clQromClear_wires {n s : Nat} (q y cl0 cl1 a : Wire) (hne : cl0 ≠ cl1)
    (rest ancs tmp S : List Wire) (hlen : ancs.length = rest.length)
    (hq : q ∈ S) (hy : y ∈ S) (hcl0 : cl0 ∈ S) (hcl1 : cl1 ∈ S)
    (ha : a ∈ S) (hrest : rest ⊆ S) (hanc : ancs ⊆ S) (htmp : tmp ⊆ S)
    (tbl : ∀ v, v < 2 ^ (rest.length + 1) → ClVec tmp.length s) :
    ChallengeMigration.straightWires (clQromClear (n := n) q y cl0 cl1 a rest ancs tmp tbl) ⊆ S := by
  unfold clQromClear
  obtain ⟨_, hsd, _, _⟩ := (clDotTableP_spec (n := n) cl0 cl1 hne (2 ^ (rest.length + 1))
    (s + tmp.length) (fun v hv => castVec (by omega) (tbl v hv))
    (slotVec tmp.length s 0 1 (s + tmp.length) (fun i => by omega))).exists_eval
  intro u hu
  rw [straightWires_append, List.mem_append] at hu
  rcases hu with hu | hu
  · rw [straightWires_append, List.mem_append] at hu
    rcases hu with hu | hu
    · exact htmp (xMeasureReg_wires tmp s hu)
    · have hm := hsd.wires hu; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl <;> assumption
  · exact unaryIterRoot_wires q y S _ (fun cur hle ctrl idx hc => by
      split_ifs
      · intro w hw; simp [clZGate, ChallengeMigration.straightWires, gateWires] at hw; subst hw; exact hc
      · intro w hw; cases hw) hq hy a ha rest ancs hlen hrest hanc _ le_rfl hu

/-- Exact simulation of `clQromClear`: if `tmp` holds `tbl[msbVal (a :: rest) st]` under `h`,
    uncomputes `tmp` back to `|0⟩` with exact `+1` phase (`Phase = false`)! -/
theorem clQromClear_sim {n s : Nat} (q y cl0 cl1 a : Wire) (hne : cl0 ≠ cl1)
    (hcl0y : cl0 ≠ y) (hcl1y : cl1 ≠ y)
    (rest ancs tmp : List Wire) (hlen : ancs.length = rest.length)
    (hnd : (q :: y :: a :: (rest ++ ancs ++ tmp)).Nodup)
    (hcl0_not_tmp : cl0 ∉ tmp) (hcl1_not_tmp : cl1 ∉ tmp)
    (tbl : ∀ v, v < 2 ^ (rest.length + 1) → ClVec tmp.length s)
    (read : ConstantBit n → Bool) (h : Fin s → Bool) :
    CatHistSim y read (clQromClear (n := n) q y cl0 cl1 a rest ancs tmp tbl) h
      (fun _ => True)
      (fun _ st =>
        st q = false ∧ st y = false ∧ st cl0 = false ∧ st cl1 = false ∧
        (∀ w ∈ ancs, st w = false) ∧
        ∀ i : Fin tmp.length,
          st (tmp[i.val]) = h (tbl (msbVal (a :: rest) st) (by simpa using msbVal_lt (a :: rest) st) i))
      (fun _ st => zeroWires tmp st)
      (fun _ _ => false) := by
  have hcnt := List.nodup_iff_count.mp hnd
  have hnd_sub : (q :: y :: a :: (rest ++ ancs)).Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have hu := hcnt u
    simp only [List.count_cons, List.count_append] at hu ⊢; omega
  have htmp_nd : tmp.Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have hu := hcnt u
    simp only [List.count_cons, List.count_append] at hu ⊢; omega
  have hnot_tmp : ∀ u ∈ q :: y :: a :: (rest ++ ancs), u ∉ tmp := fun u hu hmt => by
    have h1 := List.count_pos_iff.mpr hu; have h2 := List.count_pos_iff.mpr hmt; have h3 := hcnt u
    simp only [List.count_cons, List.count_append] at h1 h3; omega
  have hy_not_tmp : y ∉ tmp := hnot_tmp y (by simp)
  let s1 := s + tmp.length
  let s2 := s1 + 2 ^ (rest.length + 1) * (2 * tmp.length + 1)
  let mVec : ClVec tmp.length s1 := slotVec tmp.length s 0 1 s1 (fun i => by omega)
  let tbl1 : ∀ v, v < 2 ^ (rest.length + 1) → ClVec tmp.length s1 := fun v hv => castVec (by omega) (tbl v hv)
  have hp12 : CatHistSim y read
      ((xMeasureReg (n := n) tmp s).append (clDotTableP cl0 cl1 (2 ^ (rest.length + 1)) s1 tbl1 mVec)) h
      (fun h2 =>
        ∀ v (hv : v < 2 ^ (rest.length + 1)),
          h2 (clDotTableSlot tmp.length (2 ^ (rest.length + 1)) s1 v hv) =
            clVecDot (castVec (by omega) (tbl v hv)) (castVec (by omega) mVec) h2)
      (fun _ st => st cl0 = false ∧ st cl1 = false)
      (fun _ st => zeroWires tmp st)
      (fun h2 st => xMeasDot tmp s s2 (by omega) h2 st) := by
    refine CatHistSim.seq (xMeasureReg_sim y tmp hy_not_tmp read s h)
      (fun h1 _ _ => CatHistSim.ofClSpec hcl0y hcl1y
        (clDotTableP_spec (n := n) cl0 cl1 hne (2 ^ (rest.length + 1)) s1 tbl1 mVec) read h1)
      (fun h1 h2 _ hpr2 _ hdot v hv => by
        rw [hdot v hv]
        exact (clVecDot_castVec (show s1 ≤ s2 by omega) (tbl1 v hv) mVec h1 h2 hpr2).symm)
      (fun _ _ _ _ _ _ => trivial)
      (fun _ _ st _ _ _ ⟨hc0, hc1⟩ =>
        ⟨(zeroWires_outside tmp st cl0 hcl0_not_tmp).trans hc0,
         (zeroWires_outside tmp st cl1 hcl1_not_tmp).trans hc1⟩)
      (fun h1 h2 st _ hpr2 _ _ _ => by
        refine ⟨rfl, ?_⟩
        rw [Bool.xor_false]
        have heq_dot : ∀ (l : List Wire) (s0 e1 e2 : Nat) (h1e : s0 + l.length ≤ e1) (hle : e1 ≤ e2)
            (f1 : Fin e1 → Bool) (f2 : Fin e2 → Bool)
            (hpr : ∀ i : Fin e1, f2 (Fin.castLE hle i) = f1 i) (st0 : BasisState),
            xMeasDot l s0 e1 h1e f1 st0 = xMeasDot l s0 e2 (le_trans h1e hle) f2 st0 := by
          intro l; induction l with
          | nil => intro _ _ _ _ _ _ _ _ _; rfl
          | cons w ws ihw =>
            intro s0 e1 e2 h1e hle f1 f2 hpr st0
            simp only [xMeasDot]
            have h0 : f1 ⟨s0, by simp at h1e; omega⟩ = f2 ⟨s0, by simp at h1e; omega⟩ :=
              (hpr ⟨s0, by simp at h1e; omega⟩).symm
            rw [h0, ihw (s0 + 1) e1 e2 (by simp at h1e; omega) hle f1 f2 hpr (st0[w ↦ false])]
        exact heq_dot tmp s s1 s2 le_rfl (by omega) h1 h2 hpr2 st)
  unfold clQromClear
  refine CatHistSim.seq hp12
    (fun h2 hpr2 hdot =>
      unaryIterRoot_sim q y _ read h2 (fun _ st => st)
        (fun idx _ => if hidx : idx < 2 ^ (rest.length + 1) then
          h2 (clDotTableSlot tmp.length (2 ^ (rest.length + 1)) s1 idx hidx) else false)
        a rest ancs hlen
        (fun cur hle ctrl hctrl idx hcur hh0 => by
          dsimp only; split_ifs with hidx
          · have hcy : y ≠ ctrl := by
              intro e; subst e; have h1 := List.count_pos_iff.mpr hctrl; have h3 := hcnt y
              simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at h1 h3; omega
            refine (clZGate_sim y (Fin.castLE hle (clDotTableSlot tmp.length (2 ^ (rest.length + 1)) s1 idx hidx))
              ctrl hcy read hcur).weaken
              (fun _ _ h => h) (fun _ _ _ _ => trivial) (fun h' st _ h'eq _ => ?_)
            rw [h'eq]
            refine ⟨by split_ifs <;> rfl, ?_⟩
            rw [hh0]; cases st ctrl <;> cases h2 (clDotTableSlot tmp.length (2 ^ (rest.length + 1)) s1 idx hidx) <;> rfl
          · exact (CatHistSim.ofDone y read hcur).weaken (fun _ _ h => h) (fun _ _ _ _ => trivial)
              (fun _ st _ _ _ => by simp))
        (fun _ _ _ _ => rfl) hnd_sub (fun _ _ _ _ => rfl) (fun _ _ _ _ _ => ⟨rfl, rfl⟩)
        s2 le_rfl h2 (fun _ => rfl))
    (fun _ _ _ _ _ _ => trivial)
    (fun _ _ st _ _ ⟨_, _, hc0, hc1, _, _⟩ => ⟨hc0, hc1⟩)
    (fun _ _ st _ _ _ ⟨hq0, hy0, _, _, hanc0, _⟩ =>
      ⟨(zeroWires_outside tmp st q (hnot_tmp q (by simp))).trans hq0,
       (zeroWires_outside tmp st y hy_not_tmp).trans hy0,
       fun w hw => (zeroWires_outside tmp st w (hnot_tmp w (by simp [hw]))).trans (hanc0 w hw)⟩)
    (fun h2 h3 st hpr12 _ hdot _ ⟨_, _, _, _, _, hmatch⟩ => by
      refine ⟨rfl, ?_⟩
      have hmv_eq : msbVal (a :: rest) (zeroWires tmp st) = msbVal (a :: rest) st :=
        msbVal_congr (a :: rest) _ st (fun w hw => zeroWires_outside tmp st w (hnot_tmp w (by
          simp only [List.mem_cons, List.mem_append] at hw ⊢; tauto)))
      have hlt : msbVal (a :: rest) st < 2 ^ (rest.length + 1) := by simpa using msbVal_lt (a :: rest) st
      dsimp only
      rw [hmv_eq, dif_pos hlt, hdot (msbVal (a :: rest) st) hlt]
      have hmatch2 : ∀ i : Fin tmp.length,
          st (tmp[i.val]) = h2 (castVec (show s ≤ s2 by omega) (tbl (msbVal (a :: rest) st) hlt) i) := fun i => by
        rw [hmatch i]; simp only [castVec]; exact (hpr12 (tbl (msbVal (a :: rest) st) hlt i)).symm
      have hxdot := xMeasDot_eq_clVecDot tmp htmp_nd s s2 (by omega)
        (castVec (show s ≤ s2 by omega) (tbl (msbVal (a :: rest) st) hlt)) h2 st hmatch2
      have hvec_eq : clVecDot (castVec (show s1 ≤ s2 by omega) (tbl1 (msbVal (a :: rest) st) hlt))
          (castVec (show s1 ≤ s2 by omega) mVec) h2 =
          clVecDot (castVec (show s ≤ s2 by omega) (tbl (msbVal (a :: rest) st) hlt))
            (slotVec tmp.length s 0 1 s2 (fun i => by omega)) h2 := by
        have hc : ∀ (m : Nat) (a1 a2 b1 b2 : ClVec m s2),
            (∀ i, a1 i = a2 i) → (∀ i, b1 i = b2 i) → clVecDot a1 b1 h2 = clVecDot a2 b2 h2 := by
          intro m; induction m with
          | zero => intro _ _ _ _ _ _; rfl
          | succ m ihm =>
            intro a1 a2 b1 b2 ha hb
            simp only [clVecDot, ha 0, hb 0]
            exact congrArg _ (ihm _ _ _ _ (fun i => ha i.succ) (fun i => hb i.succ))
        exact hc tmp.length _ _ _ _ (fun i => Fin.ext rfl) (fun i => Fin.ext rfl)
      have hvec_eq' : clVecDot (castVec (show s ≤ s2 by omega) (tbl (msbVal (a :: rest) st) hlt))
          (castVec (show s1 ≤ s2 by omega) mVec) h2 =
          clVecDot (castVec (show s ≤ s2 by omega) (tbl (msbVal (a :: rest) st) hlt))
            (slotVec tmp.length s 0 1 s2 (fun i => by omega)) h2 := by
        exact (by
          have : castVec (show s1 ≤ s2 by omega) (tbl1 (msbVal (a :: rest) st) hlt) =
              castVec (show s ≤ s2 by omega) (tbl (msbVal (a :: rest) st) hlt) := rfl
          rw [← this]; exact hvec_eq)
      rw [hxdot, ← hvec_eq', Bool.xor_self])

attribute [local irreducible] clDotTableP clQromLoad clQromClear

end
end ShorECDLP.Entrant.YBlindingQrom
end MergePart_YBlindingQrom

section MergePart_YBlindingMulAdd
namespace ShorECDLP.Entrant.YBlindingMulAdd
open Quantum Challenge AndGadget ConditionalCatalyst ApproximatePhase34 LocalFour
open Paper2607_13816 Paper2607_13816.ChallengeMigration
open ECDSAAdd.Arithmetic
open ShorECDLP.Entrant.YBlinding
open ShorECDLP.Entrant.YBlindingQrom
noncomputable section

attribute [local instance] Classical.propDecidable

set_option maxHeartbeats 1200000
set_option maxRecDepth 20000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unusedVariables false

/-! ## Section 1. `windowedModAdd` Normalization, Gate Slots, and Chunk Partition Helpers -/

theorem toffoliCount_normalizeProgram_le (P : ECDSAAdd.Program) :
    ECDSAAdd.toffoliCount (ECDSAAdd.Baselines.normalizeProgram P) ≤ ECDSAAdd.toffoliCount P := by
  induction P with
  | nil => simp [ECDSAAdd.Baselines.normalizeProgram, ECDSAAdd.toffoliCount]
  | cons i is ih =>
    cases i with
    | X t => simpa [ECDSAAdd.Baselines.normalizeProgram, ECDSAAdd.Baselines.normalizeInstr, ECDSAAdd.toffoliCount] using ih
    | CX c t => simpa [ECDSAAdd.Baselines.normalizeProgram, ECDSAAdd.Baselines.normalizeInstr, ECDSAAdd.toffoliCount] using ih
    | CCX a b t =>
      have hih : ECDSAAdd.toffoliCount (List.map ECDSAAdd.Baselines.normalizeInstr is) ≤ ECDSAAdd.toffoliCount is := ih
      simp only [ECDSAAdd.Baselines.normalizeProgram, List.map_cons, ECDSAAdd.Baselines.normalizeInstr]
      by_cases hab : a = b
      · simp only [hab, ↓reduceIte, ECDSAAdd.toffoliCount, List.countP_cons]; simp; omega
      · simp only [hab, ↓reduceIte, ECDSAAdd.toffoliCount, List.countP_cons]; simp; omega
    | measureX t c0 c1 =>
      simpa [ECDSAAdd.Baselines.normalizeProgram, ECDSAAdd.Baselines.normalizeInstr, ECDSAAdd.toffoliCount] using ih

theorem windowedModAdd_slots {fk fw : Nat} (tmp y carry : List Wire) (cout cin zpad : Wire)
    (hfk : fk ≤ 256) (hfw_hi : 2 * fw ≤ 256)
    (htmp : tmp.length = 256) (hy : y.length = 256) (hcar : carry.length = 256) :
    ECDSAAdd.Challenge.gateSlots (windowedModAdd fk fw tmp y carry cout cin zpad) ≤
      12 * 257 + 14 * fw + 12 * fk + 4 := by
  have h1 := ECDSAAdd.Baselines.addInPlace_gateSlots_le (tmp ++ [zpad]) (y ++ [cout]) carry cin
  have hm := ECDSAAdd.Baselines.maskedConstant_gateSlots_le cout ((carry.drop fw).take fw) cNat
  have h2 := ECDSAAdd.Baselines.addInPlace_gateSlots_le ((carry.drop fw).take fw) (y.take fw) (carry.take (fw - 1)) cin
  have h3 := ECDSAAdd.Baselines.compareLt_gateSlots_le none (y.drop (256 - fk)) (tmp.drop (256 - fk)) (carry.take fk) cin cout
  simp only [windowedModAdd, maskedAddConst, ECDSAAdd.Challenge.gateSlots_append]
  simp only [List.length_append, List.length_singleton, List.length_take, List.length_drop, htmp, hy, hcar] at h1 hm h2 h3
  omega

/-- Endpoint increment of compiling `windowedModAdd` with `CatProg.compileProg`. -/
def winAddMeas (fk fw : Nat) (tmp yReg carry : List Wire) (cout cin zpad : Wire) : Nat :=
  ECDSAAdd.measurementCount (windowedModAdd fk fw tmp yReg carry cout cin zpad) +
    ECDSAAdd.toffoliCount (ECDSAAdd.Baselines.normalizeProgram (windowedModAdd fk fw tmp yReg carry cout cin zpad))

theorem winAddMeas_le {fk fw : Nat} (tmp yReg carry : List Wire) (cout cin zpad : Wire)
    (hfk : fk ≤ 256) (hfw_lo : 1 ≤ fw) (hfw_hi : 2 * fw ≤ 256)
    (htmp : tmp.length = 256) (hy : yReg.length = 256) (hcar : carry.length = 256) :
    winAddMeas fk fw tmp yReg carry cout cin zpad ≤ 2 * (256 + (fw - 1) + fk) := by
  have hc := windowedModAdd_counts (fk := fk) (fw := fw) tmp yReg carry cout cin zpad hfk hfw_lo hfw_hi htmp hy hcar
  have hle := toffoliCount_normalizeProgram_le (windowedModAdd fk fw tmp yReg carry cout cin zpad)
  unfold winAddMeas; omega

attribute [local irreducible] winAddMeas

/-- Compiled `windowedModAdd` wrapped as a `Straight n s (s + winAddMeas ...)`. -/
def winAddProg {n s : Nat} (q y : Wire) (fk fw : Nat) (tmp yReg carry : List Wire)
    (cout cin zpad : Wire) : Straight n s (s + winAddMeas fk fw tmp yReg carry cout cin zpad) :=
  castStraight (by
    have hf := CatProg.compileProg_finish (n := n) (start := s) q y
      (windowedModAdd fk fw tmp yReg carry cout cin zpad)
    unfold winAddMeas; omega)
    (CatProg.compileProg (n := n) (start := s) q y
      (windowedModAdd fk fw tmp yReg carry cout cin zpad)).prog

theorem winAddProg_wf {n s : Nat} (q y : Wire) (fk fw : Nat) (tmp yReg carry : List Wire)
    (cout cin zpad : Wire)
    (hfk : fk ≤ 256) (hfw_lo : 1 ≤ fw) (hfw_hi : 2 * fw ≤ 256)
    (htmp : tmp.length = 256) (hy : yReg.length = 256) (hcar : carry.length = 256)
    (hnd : (q :: y :: cout :: cin :: zpad :: (tmp ++ yReg ++ carry)).Nodup) :
    (winAddProg (n := n) (s := s) q y fk fw tmp yReg carry cout cin zpad).WellFormed := by
  have hcast : ∀ {e1 e2} (heq : e1 = e2) (p : Straight n s e1), (castStraight heq p).WellFormed ↔ p.WellFormed := by
    intro e1 e2 heq p; subst heq; rfl
  rw [winAddProg, hcast]
  have h1 := List.nodup_cons.mp hnd
  have h2 := List.nodup_cons.mp h1.2
  have hw := windowedModAdd_wires tmp yReg carry cout cin zpad hfk hfw_lo hfw_hi htmp hy hcar
  refine CatProg.compileProg_wellFormed q y _ ?_ ?_ (fun e => h1.1 (by simp [e]))
    (windowedModAdd_physical tmp yReg carry cout cin zpad h2.2 hfw_hi hcar)
  · intro hm; have hmem := List.mem_toFinset.mp (hw hm); exact h1.1 (List.mem_cons_of_mem _ hmem)
  · intro hm; have hmem := List.mem_toFinset.mp (hw hm); exact h2.1 hmem

theorem winAddProg_tCount {n s : Nat} (q y : Wire) (fk fw : Nat) (tmp yReg carry : List Wire)
    (cout cin zpad : Wire)
    (hfk : fk ≤ 256) (hfw_lo : 1 ≤ fw) (hfw_hi : 2 * fw ≤ 256)
    (htmp : tmp.length = 256) (hy : yReg.length = 256) (hcar : carry.length = 256)
    (read : ConstantBit n → Bool) (h : Fin s → Bool) :
    ((winAddProg (n := n) (s := s) q y fk fw tmp yReg carry cout cin zpad).instantiate read h).tCount ≤
      4 * (256 + (fw - 1) + fk) := by
  have hcast : ∀ {e1 e2} (heq : e1 = e2) (p : Straight n s e1),
      ((castStraight heq p).instantiate read h).tCount = (p.instantiate read h).tCount := by
    intro e1 e2 heq p; subst heq; rfl
  rw [winAddProg, hcast]
  have h1 := CatProg.compileProg_tCount q y (windowedModAdd fk fw tmp yReg carry cout cin zpad) read h
  have h2 := toffoliCount_normalizeProgram_le (windowedModAdd fk fw tmp yReg carry cout cin zpad)
  have h3 := (windowedModAdd_counts tmp yReg carry cout cin zpad hfk hfw_lo hfw_hi htmp hy hcar).1
  omega

theorem winAddProg_slots {n s : Nat} (q y : Wire) (fk fw : Nat) (tmp yReg carry : List Wire)
    (cout cin zpad : Wire)
    (hfk : fk ≤ 256) (hfw_lo : 1 ≤ fw) (hfw_hi : 2 * fw ≤ 256)
    (htmp : tmp.length = 256) (hy : yReg.length = 256) (hcar : carry.length = 256) :
    (winAddProg (n := n) (s := s) q y fk fw tmp yReg carry cout cin zpad).gateSlots ≤
      12 * (12 * 257 + 14 * fw + 12 * fk + 4) + 72 * (256 + (fw - 1) + fk) := by
  have hcast : ∀ {e1 e2} (heq : e1 = e2) (p : Straight n s e1),
      (castStraight heq p).gateSlots = p.gateSlots := by
    intro e1 e2 heq p; subst heq; rfl
  rw [winAddProg, hcast]
  have h1 := CatProg.compileProg_slots (n := n) (start := s) q y (windowedModAdd fk fw tmp yReg carry cout cin zpad)
  have h2 := windowedModAdd_slots tmp yReg carry cout cin zpad hfk hfw_hi htmp hy hcar
  have h3 := (windowedModAdd_counts (fk := fk) (fw := fw) tmp yReg carry cout cin zpad hfk hfw_lo hfw_hi htmp hy hcar).1
  omega

theorem winAddProg_removed {n s : Nat} (q y : Wire) (fk fw : Nat) (tmp yReg carry : List Wire)
    (cout cin zpad : Wire) :
    removed 21 (winAddProg (n := n) (s := s) q y fk fw tmp yReg carry cout cin zpad) = 0 := by
  have hcast : ∀ {e1 e2} (heq : e1 = e2) (p : Straight n s e1),
      removed 21 (castStraight heq p) = removed 21 p := by
    intro e1 e2 heq p; subst heq; rfl
  rw [winAddProg, hcast]; exact CatProg.compileProg_removed18 q y _

theorem winAddProg_wires {n s : Nat} (q y : Wire) (fk fw : Nat) (tmp yReg carry S : List Wire)
    (cout cin zpad : Wire)
    (hfk : fk ≤ 256) (hfw_lo : 1 ≤ fw) (hfw_hi : 2 * fw ≤ 256)
    (htmp : tmp.length = 256) (hy : yReg.length = 256) (hcar : carry.length = 256)
    (hq : q ∈ S) (hyS : y ∈ S)
    (hsub : (cout :: cin :: zpad :: (tmp ++ yReg ++ carry)) ⊆ S) :
    ChallengeMigration.straightWires (winAddProg (n := n) (s := s) q y fk fw tmp yReg carry cout cin zpad) ⊆ S := by
  have hcast : ∀ {e1 e2} (heq : e1 = e2) (p : Straight n s e1),
      ChallengeMigration.straightWires (castStraight heq p) = ChallengeMigration.straightWires p := by
    intro e1 e2 heq p; subst heq; rfl
  rw [winAddProg, hcast]
  have hw := windowedModAdd_wires tmp yReg carry cout cin zpad hfk hfw_lo hfw_hi htmp hy hcar
  exact CatProg.compileProg_wires q y _ S (fun w hm => List.mem_toFinset.mpr (hsub (List.mem_toFinset.mp (hw hm)))) hq hyS

/-- Write an unsigned `Nat` value `val` into register `ws` on a basis state `st`. -/
def setRegVal (ws : List Wire) (val : Nat) (st : BasisState) : BasisState :=
  match ws with
  | [] => st
  | w :: ws => setRegVal ws (val / 2) (st[w ↦ decide (val % 2 = 1)])

theorem setRegVal_outside (ws : List Wire) (val : Nat) (st : BasisState) (u : Wire) (hu : u ∉ ws) :
    setRegVal ws val st u = st u := by
  induction ws generalizing val st with
  | nil => rfl
  | cons w ws ih =>
    have hne : u ≠ w := fun e => hu (e ▸ List.mem_cons_self)
    rw [setRegVal, ih _ _ (fun hm => hu (List.mem_cons_of_mem _ hm))]
    simp [upd, hne]

theorem setRegVal_regValue (ws : List Wire) (hnd : ws.Nodup) (val : Nat) (st : BasisState) :
    ECDSAAdd.regValue ws (setRegVal ws val st) = val % 2 ^ ws.length := by
  induction ws generalizing val st with
  | nil => simp [ECDSAAdd.regValue, Nat.mod_one]
  | cons w ws ih =>
    obtain ⟨hw_not, hnd'⟩ := List.nodup_cons.mp hnd
    rw [setRegVal, ecdsa_regValue_cons, setRegVal_outside ws _ _ w hw_not, ih hnd']
    simp only [upd, Function.update_self, List.length_cons, pow_succ']
    have hmod : val % (2 * 2 ^ ws.length) = val % 2 + 2 * ((val / 2) % 2 ^ ws.length) := by
      have h1 := Nat.div_add_mod val 2
      have h2 := Nat.div_add_mod (val / 2) (2 ^ ws.length)
      have hlt : val % 2 + 2 * ((val / 2) % 2 ^ ws.length) < 2 * 2 ^ ws.length := by
        have := Nat.mod_lt (val / 2) (Nat.two_pow_pos ws.length); omega
      have hdiv : val = (val % 2 + 2 * ((val / 2) % 2 ^ ws.length)) +
          2 * 2 ^ ws.length * ((val / 2) / 2 ^ ws.length) := by
        calc val = 2 * (val / 2) + val % 2 := h1.symm
          _ = 2 * (2 ^ ws.length * ((val / 2) / 2 ^ ws.length) + (val / 2) % 2 ^ ws.length) + val % 2 := by rw [h2]
          _ = (val % 2 + 2 * ((val / 2) % 2 ^ ws.length)) + 2 * 2 ^ ws.length * ((val / 2) / 2 ^ ws.length) := by ring
      conv_lhs => rw [hdiv]
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
    rw [hmod]
    cases hpar : decide (val % 2 = 1) with
    | false => have : val % 2 = 0 := by simp at hpar; omega
               simp [this]
    | true => have : val % 2 = 1 := by simp at hpar; omega
              simp [this]

theorem setRegVal_eq_of_regValue (ws : List Wire) (hnd : ws.Nodup) (st1 st2 : BasisState)
    (hval : ECDSAAdd.regValue ws st1 = ECDSAAdd.regValue ws st2)
    (hout : ∀ u, u ∉ ws → st1 u = st2 u) : st1 = st2 := by
  induction ws generalizing st1 st2 with
  | nil => funext u; exact hout u (by simp)
  | cons w ws ih =>
    obtain ⟨hw_not, hnd'⟩ := List.nodup_cons.mp hnd
    simp only [ecdsa_regValue_cons] at hval
    have hw_eq : st1 w = st2 w := by
      cases h1 : st1 w <;> cases h2 : st2 w <;> simp [h1, h2] at hval <;> try rfl
      · omega
      · omega
    have htail : ECDSAAdd.regValue ws st1 = ECDSAAdd.regValue ws st2 := by
      rw [hw_eq] at hval; omega
    exact ih hnd' st1 st2 htail (fun u hu => by
      by_cases huw : u = w
      · rw [huw]; exact hw_eq
      · exact hout u (by simp [huw, hu]))

theorem setRegVal_of_basis (ws : List Wire) (hnd : ws.Nodup) (val : Nat) (hval_lt : val < 2 ^ ws.length)
    (st1 st2 : BasisState) (hrv : ECDSAAdd.regValue ws st2 = val)
    (hout : ∀ u, u ∉ ws → st2 u = st1 u) : st2 = setRegVal ws val st1 := by
  apply setRegVal_eq_of_regValue ws hnd
  · rw [hrv, setRegVal_regValue ws hnd, Nat.mod_eq_of_lt hval_lt]
  · intro u hu; rw [hout u hu, setRegVal_outside ws val st1 u hu]

theorem setRegVal_setRegVal (ws : List Wire) (hnd : ws.Nodup) (v1 v2 : Nat) (st : BasisState) :
    setRegVal ws v2 (setRegVal ws v1 st) = setRegVal ws v2 st := by
  apply setRegVal_eq_of_regValue ws hnd
  · rw [setRegVal_regValue ws hnd, setRegVal_regValue ws hnd]
  · intro u hu; rw [setRegVal_outside ws v2 _ u hu, setRegVal_outside ws v1 _ u hu, setRegVal_outside ws v2 _ u hu]

theorem winAddProg_sim {n s : Nat} (q y : Wire) (fk fw : Nat) (tmp yReg carry : List Wire)
    (cout cin zpad : Wire)
    (hfk : fk ≤ 256) (hfw_lo : 34 ≤ fw) (hfw_hi : 2 * fw ≤ 256)
    (htmp : tmp.length = 256) (hy : yReg.length = 256) (hcar : carry.length = 256)
    (hnd : (q :: y :: cout :: cin :: zpad :: (tmp ++ yReg ++ carry)).Nodup)
    (read : ConstantBit n → Bool) (h : Fin s → Bool) :
    CatHistSim y read (winAddProg (n := n) (s := s) q y fk fw tmp yReg carry cout cin zpad) h
      (fun _ => True)
      (fun _ st =>
        st q = false ∧ st y = false ∧
        st cout = false ∧ st cin = false ∧ st zpad = false ∧
        (∀ w ∈ carry, st w = false) ∧
        ECDSAAdd.regValue tmp st < ECDSAAdd.p ∧
        ECDSAAdd.regValue yReg st < ECDSAAdd.p ∧
        GoodWindowedAdd fk fw (ECDSAAdd.regValue tmp st) (ECDSAAdd.regValue yReg st))
      (fun _ st => setRegVal yReg ((ECDSAAdd.regValue yReg st + ECDSAAdd.regValue tmp st) % ECDSAAdd.p) st)
      (fun _ _ => false) := by
  have h1 := List.nodup_cons.mp hnd
  have h2 := List.nodup_cons.mp h1.2
  have hw := windowedModAdd_wires tmp yReg carry cout cin zpad hfk (by omega) hfw_hi htmp hy hcar
  have hcnt := List.nodup_iff_count.mp hnd
  have hy_nd : yReg.Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have hu := hcnt u
    simp only [List.count_cons, List.count_append] at hu ⊢; omega
  have hsim := CatHistSim.ofCompileProg (n := n) (s := s) q y
    (windowedModAdd fk fw tmp yReg carry cout cin zpad)
    (fun hm => h1.1 (List.mem_cons_of_mem _ (List.mem_toFinset.mp (hw hm))))
    (fun hm => h2.1 (List.mem_toFinset.mp (hw hm)))
    (fun e => h1.1 (by simp [e]))
    (windowedModAdd_physical tmp yReg carry cout cin zpad h2.2 hfw_hi hcar)
    read h
    (fun st =>
      st cout = false ∧ st cin = false ∧ st zpad = false ∧
      (∀ w ∈ carry, st w = false) ∧
      ECDSAAdd.regValue tmp st < ECDSAAdd.p ∧
      ECDSAAdd.regValue yReg st < ECDSAAdd.p ∧
      GoodWindowedAdd fk fw (ECDSAAdd.regValue tmp st) (ECDSAAdd.regValue yReg st))
    (fun st => setRegVal yReg ((ECDSAAdd.regValue yReg st + ECDSAAdd.regValue tmp st) % ECDSAAdd.p) st)
    (fun _ => false)
    (fun st m ⟨hco, hci, hzp, hca, hltT, hltY, hgood⟩ => by
      obtain ⟨hph, hval, hout⟩ := windowedModAdd_correct tmp yReg carry cout cin zpad
        hfk hfw_lo hfw_hi htmp hy hcar h2.2 ⟨false, st⟩ m hltT hltY hco hci hzp hca hgood
      refine ⟨hph, setRegVal_of_basis yReg hy_nd _ ?_ st _ hval hout⟩
      rw [hy]; exact (Nat.mod_lt _ p_pos).trans p_lt_two256)
  rw [winAddProg]
  exact (CatHistSim.castEnd _ hsim).weaken (fun _ _ _ => trivial)
    (fun _ _ _ ⟨hq0, hy0, hrest⟩ => ⟨hq0, hy0, hrest⟩) (fun _ _ _ _ _ => ⟨rfl, rfl⟩)

/-- Helper: `xorWordBasis true tmp v h st` loads `clVecVal v h` into clean `tmp`. -/
theorem xorWordBasis_clean_regValue (tmp : List Wire) (hnd : tmp.Nodup) (s : Nat)
    (v : ClVec tmp.length s) (h : Fin s → Bool) (st : BasisState)
    (hclean : ∀ w ∈ tmp, st w = false) :
    ECDSAAdd.regValue tmp (xorWordBasis true tmp v h st) = clVecVal v h := by
  induction tmp generalizing st with
  | nil => simp [xorWordBasis, ECDSAAdd.regValue, clVecVal]
  | cons w ws ih =>
    obtain ⟨hw_not, hnd'⟩ := List.nodup_cons.mp hnd
    have hw0 : st w = false := hclean w List.mem_cons_self
    have hws0 : ∀ u ∈ ws, st u = false := fun u hu => hclean u (List.mem_cons_of_mem _ hu)
    simp only [xorWordBasis, Bool.true_and, clVecVal]
    cases hv0 : h (v 0) with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, ecdsa_regValue_cons, Bool.toNat_false,
        xorWordBasis_outside true ws _ h st w hw_not, hw0, Nat.zero_add,
        ih hnd' (fun i => v i.succ) st hws0]
    | true =>
      have hws0' : ∀ u ∈ ws, (st[w ↦ !st w]) u = false := fun u hu => by
        have hne : u ≠ w := fun e => hw_not (e ▸ hu)
        simp [upd, hne, hws0 u hu]
      have hih := ih hnd' (fun i => v i.succ) (st[w ↦ !st w]) hws0'
      rw [hw0, Bool.not_false] at hih
      simp only [↓reduceIte, ecdsa_regValue_cons, Bool.toNat_true,
        xorWordBasis_outside true ws _ h _ w hw_not, upd, Function.update_self, hw0, Bool.not_false, hih]

theorem xorWordBasis_bit_eq (tmp : List Wire) (hnd : tmp.Nodup) (s : Nat)
    (v : ClVec tmp.length s) (h : Fin s → Bool) (st : BasisState)
    (hclean : ∀ w ∈ tmp, st w = false) :
    ∀ i : Fin tmp.length, (xorWordBasis true tmp v h st) (tmp[i.val]) = h (v i) := by
  induction tmp generalizing st with
  | nil => intro i; exact Fin.elim0 i
  | cons w ws ih =>
    obtain ⟨hw_not, hnd'⟩ := List.nodup_cons.mp hnd
    have hw0 : st w = false := hclean w List.mem_cons_self
    have hws0 : ∀ u ∈ ws, st u = false := fun u hu => hclean u (List.mem_cons_of_mem _ hu)
    intro i
    refine Fin.cases ?_ ?_ i
    · simp only [Fin.val_zero, List.getElem_cons_zero, xorWordBasis, Bool.true_and]
      cases hv0 : h (v 0) with
      | false => simp [xorWordBasis_outside true ws _ h st w hw_not, hw0]
      | true => simp [xorWordBasis_outside true ws _ h _ w hw_not, upd, hw0]
    · intro j
      simp only [Fin.val_succ, List.getElem_cons_succ, xorWordBasis, Bool.true_and]
      cases hv0 : h (v 0) with
      | false => exact ih hnd' (fun k => v k.succ) st hws0 j
      | true =>
        have hws0' : ∀ u ∈ ws, (st[w ↦ !st w]) u = false := fun u hu => by
          have hne : u ≠ w := fun e => hw_not (e ▸ hu)
          simp [upd, hne, hws0 u hu]
        exact ih hnd' (fun k => v k.succ) _ hws0' j

theorem xorWordBasis_involution (tmp : List Wire) (hnd : tmp.Nodup) (s : Nat)
    (v : ClVec tmp.length s) (h : Fin s → Bool) (st : BasisState) :
    xorWordBasis true tmp v h (xorWordBasis true tmp v h st) = st := by
  induction tmp generalizing st with
  | nil => rfl
  | cons w ws ih =>
    obtain ⟨hw_not, hnd'⟩ := List.nodup_cons.mp hnd
    simp only [xorWordBasis, Bool.true_and]
    cases hv0 : h (v 0) with
    | false => exact ih hnd' (fun i => v i.succ) st
    | true =>
      have hcomm : ∀ (l : List Wire) (hwl : w ∉ l) (u : ClVec l.length s) (s0 : BasisState),
          xorWordBasis true l u h (s0[w ↦ !s0 w]) = (xorWordBasis true l u h s0)[w ↦ !(xorWordBasis true l u h s0) w] := by
        intro l; induction l with
        | nil => intro _ _ _; rfl
        | cons x xs ihx =>
          intro hwl u s0
          have hwx : w ≠ x := fun e => hwl (e ▸ List.mem_cons_self)
          have hwxs : w ∉ xs := fun hm => hwl (List.mem_cons_of_mem _ hm)
          simp only [xorWordBasis, Bool.true_and]
          cases h (u 0) with
          | false => exact ihx hwxs _ s0
          | true =>
            have hsw : (s0[w ↦ !s0 w])[x ↦ !(s0[w ↦ !s0 w]) x] = (s0[x ↦ !s0 x])[w ↦ !(s0[x ↦ !s0 x]) w] := by
              funext z; by_cases hzx : z = x
              · rw [hzx]; simp [upd, hwx.symm]
              · by_cases hzw : z = w
                · rw [hzw]; simp [upd, hwx]
                · simp [upd, hzx, hzw]
            rw [hsw]; exact ihx hwxs _ _
      have hflip : ∀ (s0 : BasisState), (s0[w ↦ !s0 w])[w ↦ !(s0[w ↦ !s0 w]) w] = s0 := by
        intro s0; funext z; by_cases hzw : z = w
        · rw [hzw]; simp [upd]
        · simp [upd, hzw]
      have h1 : (xorWordBasis true ws (fun i => v i.succ) h (st[w ↦ !st w]))[w ↦
          !(xorWordBasis true ws (fun i => v i.succ) h (st[w ↦ !st w])) w] =
          xorWordBasis true ws (fun i => v i.succ) h st := by
        rw [hcomm ws hw_not _ st, hflip]
      simp only [↓reduceIte, h1, ih hnd' (fun i => v i.succ) st]

theorem setRegVal_mem_indep (ws : List Wire) (val : Nat) (s1 s2 : BasisState) (u : Wire) (hu : u ∈ ws) :
    setRegVal ws val s1 u = setRegVal ws val s2 u := by
  induction ws generalizing val s1 s2 with
  | nil => cases hu
  | cons w ws ih =>
    simp only [List.mem_cons] at hu
    rcases hu with rfl | hu
    · by_cases hm : u ∈ ws
      · exact ih (val / 2) _ _ hm
      · rw [setRegVal, setRegVal, setRegVal_outside ws _ _ u hm, setRegVal_outside ws _ _ u hm]; simp
    · exact ih (val / 2) _ _ hu

theorem setRegVal_xorWordBasis_comm (tmp yReg : List Wire) (hdisj : ∀ u ∈ yReg, u ∉ tmp)
    (s : Nat) (v : ClVec tmp.length s) (h : Fin s → Bool) (val : Nat) (st : BasisState) :
    xorWordBasis true tmp v h (setRegVal yReg val st) =
    setRegVal yReg val (xorWordBasis true tmp v h st) := by
  funext u
  by_cases huy : u ∈ yReg
  · rw [xorWordBasis_outside true tmp v h _ u (hdisj u huy)]
    exact setRegVal_mem_indep yReg val st (xorWordBasis true tmp v h st) u huy
  · rw [setRegVal_outside yReg val _ u huy]
    have haux : ∀ (ws : List Wire) (hd : ∀ z ∈ ws, z ∉ yReg) (vec : ClVec ws.length s) (s0 : BasisState),
        xorWordBasis true ws vec h (setRegVal yReg val s0) u = xorWordBasis true ws vec h s0 u := by
      intro ws; induction ws with
      | nil => intro _ _ s0; exact setRegVal_outside yReg val s0 u huy
      | cons w ws ih =>
        intro hd vec s0
        simp only [xorWordBasis, Bool.true_and]
        cases h (vec 0) with
        | false => exact ih (fun x hx => hd x (List.mem_cons_of_mem _ hx)) _ s0
        | true =>
          have hwy : w ∉ yReg := hd w List.mem_cons_self
          have hsw : (setRegVal yReg val s0)[w ↦ !(setRegVal yReg val s0) w] = setRegVal yReg val (s0[w ↦ !s0 w]) := by
            funext z; by_cases hzw : z = w
            · rw [hzw, setRegVal_outside yReg val (s0[w ↦ !s0 w]) w hwy]
              simp [upd, setRegVal_outside yReg val s0 w hwy]
            · by_cases hzy : z ∈ yReg
              · rw [show ((setRegVal yReg val s0)[w ↦ !(setRegVal yReg val s0) w]) z = setRegVal yReg val s0 z by simp [upd, hzw]]
                exact setRegVal_mem_indep yReg val s0 (s0[w ↦ !s0 w]) z hzy
              · simp [upd, hzw, setRegVal_outside yReg val _ z hzy]
          rw [hsw]; exact ih (fun x hx => hd x (List.mem_cons_of_mem _ hx)) _ _
    exact haux tmp (fun z hz hzy => hdisj z hzy hz) v st

theorem zeroWires_xorWordBasis_clean (tmp : List Wire) (hnd : tmp.Nodup) (s : Nat)
    (v : ClVec tmp.length s) (h : Fin s → Bool) (st : BasisState)
    (hclean : ∀ w ∈ tmp, st w = false) :
    zeroWires tmp (xorWordBasis true tmp v h st) = st := by
  funext u
  by_cases hu : u ∈ tmp
  · rw [zeroWires_mem tmp _ u hu, hclean u hu]
  · rw [zeroWires_outside tmp _ u hu, xorWordBasis_outside true tmp v h st u hu]

/-! ## Section 2. Exact `rsub` Interface, `yBlindRSubConst`, and `yBlindAddConst` -/

/-- Interface for an exact (`0`-failure) modular reverse-subtract program `y ← (tmp - y) mod p`.
    Instantiated with `CornerWire.rsubProgram` (`766` Toffolis) during integration. -/
structure ExactRSubProg (tmp yReg anc : List Wire) where
  prog : ECDSAAdd.Program
  tMax : Nat
  slotsMax : Nat
  htof : ECDSAAdd.toffoliCount (ECDSAAdd.Baselines.normalizeProgram prog) ≤ tMax
  hslots : ECDSAAdd.Challenge.gateSlots prog ≤ slotsMax
  hphys : ECDSAAdd.Arithmetic.GatePhysical prog
  hwires : ECDSAAdd.wires prog ⊆ (tmp ++ yReg ++ anc).toFinset
  hcorr : ∀ (st : ECDSAAdd.State) (m : List Bool),
    ECDSAAdd.regValue tmp st.basis < ECDSAAdd.p →
    ECDSAAdd.regValue yReg st.basis < ECDSAAdd.p →
    (∀ w ∈ anc, st.basis w = false) →
    let res := ECDSAAdd.run prog m st
    res.phase = st.phase ∧
    ECDSAAdd.regValue yReg res.basis =
      (ECDSAAdd.regValue tmp st.basis + ECDSAAdd.p - ECDSAAdd.regValue yReg st.basis) % ECDSAAdd.p ∧
    (∀ w, w ∉ yReg → res.basis w = st.basis w)

def rsubMeas {tmp yReg anc : List Wire} (R : ExactRSubProg tmp yReg anc) : Nat :=
  ECDSAAdd.measurementCount R.prog + ECDSAAdd.toffoliCount (ECDSAAdd.Baselines.normalizeProgram R.prog)

/-- Exact (`0`-failure) classical-constant reverse subtract: `yReg ← (k - yReg) mod p`.
    Costs `≤ 4 * R.tMax` T-gates (`3,064` T for `rsubProgram`), `0` failure! -/
def yBlindRSubConst {n s : Nat} (q y : Wire) (tmp yReg anc : List Wire)
    (R : ExactRSubProg tmp yReg anc) (kVec : ClVec tmp.length s) :
    Straight n s (s + rsubMeas R) :=
  let p1 : Straight n s s := clLoadWord tmp kVec
  let p2 : Straight n s (s + rsubMeas R) :=
    castStraight (by
      have hf := CatProg.compileProg_finish (n := n) (start := s) q y R.prog
      unfold rsubMeas; omega)
      (CatProg.compileProg (n := n) (start := s) q y R.prog).prog
  let p3 : Straight n (s + rsubMeas R) (s + rsubMeas R) :=
    clLoadWord tmp (castVec (by omega) kVec)
  (p1.append p2).append p3

theorem yBlindRSubConst_wf {n s : Nat} (q y : Wire) (tmp yReg anc : List Wire)
    (R : ExactRSubProg tmp yReg anc) (kVec : ClVec tmp.length s)
    (hq : q ∉ tmp ++ yReg ++ anc) (hy : y ∉ tmp ++ yReg ++ anc) (hqy : q ≠ y) :
    (yBlindRSubConst (n := n) q y tmp yReg anc R kVec).WellFormed := by
  unfold yBlindRSubConst
  have hcast : ∀ {e1 e2} (heq : e1 = e2) (p : Straight n s e1), (castStraight heq p).WellFormed ↔ p.WellFormed := by
    intro e1 e2 heq p; subst heq; rfl
  refine straight_append_wf (straight_append_wf (clLoadWord_wf tmp kVec) ?_) (clLoadWord_wf tmp _)
  rw [hcast]
  exact CatProg.compileProg_wellFormed q y R.prog
    (fun hm => hq (List.mem_toFinset.mp (R.hwires hm)))
    (fun hm => hy (List.mem_toFinset.mp (R.hwires hm))) hqy R.hphys

theorem yBlindRSubConst_tCount {n s : Nat} (q y : Wire) (tmp yReg anc : List Wire)
    (R : ExactRSubProg tmp yReg anc) (kVec : ClVec tmp.length s)
    (read : ConstantBit n → Bool) (h : Fin s → Bool) :
    ((yBlindRSubConst (n := n) q y tmp yReg anc R kVec).instantiate read h).tCount ≤ 4 * R.tMax := by
  unfold yBlindRSubConst
  have hcast : ∀ {e1 e2} (heq : e1 = e2) (p : Straight n s e1) (h0 : Fin s → Bool),
      ((castStraight heq p).instantiate read h0).tCount = (p.instantiate read h0).tCount := by
    intro e1 e2 heq p h0; subst heq; rfl
  have h1 : ((clLoadWord (n := n) tmp kVec).instantiate read h).tCount ≤ 0 := by rw [clLoadWord_tCount]
  have h2 : ∀ h1, ((castStraight (show (CatProg.compileProg (n := n) (start := s) q y R.prog).finish = s + rsubMeas R by
        have hf := CatProg.compileProg_finish (n := n) (start := s) q y R.prog; unfold rsubMeas; omega)
      (CatProg.compileProg (n := n) (start := s) q y R.prog).prog).instantiate read h1).tCount ≤ 4 * R.tMax := fun h1 => by
    rw [hcast]
    have ht := CatProg.compileProg_tCount q y R.prog read h1
    have hr := R.htof; omega
  have h3 : ∀ h2, ((clLoadWord (n := n) tmp (castVec (show s ≤ s + rsubMeas R by omega) kVec)).instantiate read h2).tCount ≤ 0 :=
    fun h2 => by rw [clLoadWord_tCount]
  have h12 := straight_append_tCount_le _ _ read h _ _ h1 h2
  exact (straight_append_tCount_le _ _ read h _ _ h12 h3).trans (by omega)

theorem yBlindRSubConst_slots {n s : Nat} (q y : Wire) (tmp yReg anc : List Wire)
    (R : ExactRSubProg tmp yReg anc) (kVec : ClVec tmp.length s) :
    (yBlindRSubConst (n := n) q y tmp yReg anc R kVec).gateSlots ≤
      2 * tmp.length + 12 * R.slotsMax + 72 * ECDSAAdd.toffoliCount R.prog := by
  unfold yBlindRSubConst
  have hcast : ∀ {e1 e2} (heq : e1 = e2) (p : Straight n s e1), (castStraight heq p).gateSlots = p.gateSlots := by
    intro e1 e2 heq p; subst heq; rfl
  rw [straight_append_gateSlots, straight_append_gateSlots, clLoadWord_slots, clLoadWord_slots, hcast]
  have h2 := CatProg.compileProg_slots (n := n) (start := s) q y R.prog
  have hs := R.hslots; omega

theorem yBlindRSubConst_removed {n s : Nat} (q y : Wire) (tmp yReg anc : List Wire)
    (R : ExactRSubProg tmp yReg anc) (kVec : ClVec tmp.length s) :
    removed 21 (yBlindRSubConst (n := n) q y tmp yReg anc R kVec) = 0 := by
  unfold yBlindRSubConst
  have hcast : ∀ {e1 e2} (heq : e1 = e2) (p : Straight n s e1), removed 21 (castStraight heq p) = removed 21 p := by
    intro e1 e2 heq p; subst heq; rfl
  rw [YBlindingQrom.straight_append_removed, YBlindingQrom.straight_append_removed, clLoadWord_removed, clLoadWord_removed, hcast,
    CatProg.compileProg_removed18]

theorem yBlindRSubConst_wires {n s : Nat} (q y : Wire) (tmp yReg anc S : List Wire)
    (R : ExactRSubProg tmp yReg anc) (kVec : ClVec tmp.length s)
    (hq : q ∈ S) (hyS : y ∈ S) (hsub : (tmp ++ yReg ++ anc) ⊆ S) :
    ChallengeMigration.straightWires (yBlindRSubConst (n := n) q y tmp yReg anc R kVec) ⊆ S := by
  unfold yBlindRSubConst
  have hcast : ∀ {e1 e2} (heq : e1 = e2) (p : Straight n s e1),
      ChallengeMigration.straightWires (castStraight heq p) = ChallengeMigration.straightWires p := by
    intro e1 e2 heq p; subst heq; rfl
  intro u hu
  rw [straightWires_append, List.mem_append] at hu
  rcases hu with hu | hu
  · rw [straightWires_append, List.mem_append] at hu
    rcases hu with hu | hu
    · exact hsub (List.mem_append_left _ (List.mem_append_left _ (clLoadWord_wires tmp kVec hu)))
    · rw [hcast] at hu
      exact CatProg.compileProg_wires q y R.prog S (fun w hw => List.mem_toFinset.mpr (hsub (List.mem_toFinset.mp (R.hwires hw)))) hq hyS hu
  · exact hsub (List.mem_append_left _ (List.mem_append_left _ (clLoadWord_wires tmp _ hu)))

theorem yBlindRSubConst_sim {n s : Nat} (q y : Wire) (tmp yReg anc : List Wire)
    (htmp : tmp.length = 256) (hy : yReg.length = 256)
    (hnd : (q :: y :: (tmp ++ yReg ++ anc)).Nodup)
    (R : ExactRSubProg tmp yReg anc) (kVec : ClVec tmp.length s)
    (read : ConstantBit n → Bool) (h : Fin s → Bool)
    (hk_lt : clVecVal kVec h < ECDSAAdd.p) :
    CatHistSim y read (yBlindRSubConst (n := n) q y tmp yReg anc R kVec) h
      (fun _ => True)
      (fun _ st =>
        st q = false ∧ st y = false ∧
        (∀ w ∈ tmp, st w = false) ∧ (∀ w ∈ anc, st w = false) ∧
        ECDSAAdd.regValue yReg st < ECDSAAdd.p)
      (fun _ st => setRegVal yReg ((clVecVal kVec h + ECDSAAdd.p - ECDSAAdd.regValue yReg st) % ECDSAAdd.p) st)
      (fun _ _ => false) := by
  have hcnt := List.nodup_iff_count.mp hnd
  have hnd1 := List.nodup_cons.mp hnd
  have hnd2 := List.nodup_cons.mp hnd1.2
  have htmp_nd : tmp.Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have := hcnt u
    simp only [List.count_cons, List.count_append] at this ⊢; omega
  have hy_nd : yReg.Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have := hcnt u
    simp only [List.count_cons, List.count_append] at this ⊢; omega
  have hq_not_tmp : q ∉ tmp := fun hm => hnd1.1 (by simp [hm])
  have hy_not_tmp : y ∉ tmp := fun hm => hnd2.1 (by simp [hm])
  have hdisj_yt : ∀ u ∈ yReg, u ∉ tmp := fun u huy hut => by
    have ha := List.count_pos_iff.mpr huy; have hb := List.count_pos_iff.mpr hut; have hc := hcnt u
    simp only [List.count_cons, List.count_append] at hc; omega
  have hdisj_at : ∀ u ∈ anc, u ∉ tmp := fun u hua hut => by
    have ha := List.count_pos_iff.mpr hua; have hb := List.count_pos_iff.mpr hut; have hc := hcnt u
    simp only [List.count_cons, List.count_append] at hc; omega
  have hcast_xor : ∀ (e : Nat) (hle : s ≤ e) (h' : Fin e → Bool)
      (hpr : ∀ i : Fin s, h' (Fin.castLE hle i) = h i) (st : BasisState),
      xorWordBasis true tmp (castVec hle kVec) h' st = xorWordBasis true tmp kVec h st := by
    intro e hle h' hpr st
    have hg : ∀ (ws : List Wire) (v : ClVec ws.length s) (s0 : BasisState),
        xorWordBasis true ws (castVec hle v) h' s0 = xorWordBasis true ws v h s0 := by
      intro ws; induction ws with
      | nil => intro _ _; rfl
      | cons w ws ih => intro v s0; simp only [xorWordBasis, castVec, hpr (v 0)]; exact ih _ _
    exact hg tmp kVec st
  unfold yBlindRSubConst
  have hp2 : ∀ h1 : Fin s → Bool, h1 = h →
      CatHistSim y read
        (castStraight (show (CatProg.compileProg (n := n) (start := s) q y R.prog).finish = s + rsubMeas R by
            have hf := CatProg.compileProg_finish (n := n) (start := s) q y R.prog; unfold rsubMeas; omega)
          (CatProg.compileProg (n := n) (start := s) q y R.prog).prog) h1
        (fun _ => True)
        (fun _ st =>
          st q = false ∧ st y = false ∧
          ECDSAAdd.regValue tmp st < ECDSAAdd.p ∧ ECDSAAdd.regValue yReg st < ECDSAAdd.p ∧
          (∀ w ∈ anc, st w = false))
        (fun _ st => setRegVal yReg ((ECDSAAdd.regValue tmp st + ECDSAAdd.p - ECDSAAdd.regValue yReg st) % ECDSAAdd.p) st)
        (fun _ _ => false) := by
    intro h1 h1eq; subst h1eq
    have hsim := CatHistSim.ofCompileProg (n := n) (s := s) q y R.prog
      (fun hm => hnd1.1 (List.mem_cons_of_mem _ (List.mem_toFinset.mp (R.hwires hm))))
      (fun hm => hnd2.1 (List.mem_toFinset.mp (R.hwires hm)))
      (fun e => hnd1.1 (by simp [e])) R.hphys read h1
      (fun st => ECDSAAdd.regValue tmp st < ECDSAAdd.p ∧ ECDSAAdd.regValue yReg st < ECDSAAdd.p ∧ ∀ w ∈ anc, st w = false)
      (fun st => setRegVal yReg ((ECDSAAdd.regValue tmp st + ECDSAAdd.p - ECDSAAdd.regValue yReg st) % ECDSAAdd.p) st)
      (fun _ => false)
      (fun st m ⟨htl, hyl, han⟩ => by
        obtain ⟨hph, hval, hout⟩ := R.hcorr ⟨false, st⟩ m htl hyl han
        refine ⟨hph, setRegVal_of_basis yReg hy_nd _ ?_ st _ hval hout⟩
        rw [hy]; exact (Nat.mod_lt _ p_pos).trans p_lt_two256)
    exact (CatHistSim.castEnd _ hsim).weaken (fun _ _ _ => trivial) (fun _ _ _ hv => hv) (fun _ _ _ _ _ => ⟨rfl, rfl⟩)
  have hp12 : CatHistSim y read
      ((clLoadWord (n := n) tmp kVec).append
        (castStraight (show (CatProg.compileProg (n := n) (start := s) q y R.prog).finish = s + rsubMeas R by
            have hf := CatProg.compileProg_finish (n := n) (start := s) q y R.prog; unfold rsubMeas; omega)
          (CatProg.compileProg (n := n) (start := s) q y R.prog).prog)) h
      (fun _ => True)
      (fun _ st => st q = false ∧ st y = false ∧ (∀ w ∈ tmp, st w = false) ∧ (∀ w ∈ anc, st w = false) ∧ ECDSAAdd.regValue yReg st < ECDSAAdd.p)
      (fun _ st => setRegVal yReg ((clVecVal kVec h + ECDSAAdd.p - ECDSAAdd.regValue yReg st) % ECDSAAdd.p) (xorWordBasis true tmp kVec h st))
      (fun _ _ => false) :=
    CatHistSim.seq (clLoadWord_sim y tmp hy_not_tmp kVec read h) (fun h1 _ h1eq => hp2 h1 h1eq)
      (fun _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ _ => trivial)
      (fun h1 _ st _ _ h1eq ⟨hq0, hy0, htmp0, hanc0, hylt⟩ => by
        rw [h1eq]
        have hy_same : ECDSAAdd.regValue yReg (xorWordBasis true tmp kVec h st) = ECDSAAdd.regValue yReg st :=
          ECDSAAdd.Arithmetic.regValue_congr yReg _ _ (fun u hu => xorWordBasis_outside true tmp kVec h st u (hdisj_yt u hu))
        refine ⟨(xorWordBasis_outside true tmp kVec h st q hq_not_tmp).trans hq0,
          (xorWordBasis_outside true tmp kVec h st y hy_not_tmp).trans hy0,
          by rw [xorWordBasis_clean_regValue tmp htmp_nd s kVec h st htmp0]; exact hk_lt,
          hy_same.symm ▸ hylt,
          fun w hw => (xorWordBasis_outside true tmp kVec h st w (hdisj_at w hw)).trans (hanc0 w hw)⟩)
      (fun h1 _ st _ _ h1eq _ ⟨_, _, htmp0, _, _⟩ => by
        rw [h1eq]
        have hy_same : ECDSAAdd.regValue yReg (xorWordBasis true tmp kVec h st) = ECDSAAdd.regValue yReg st :=
          ECDSAAdd.Arithmetic.regValue_congr yReg _ _ (fun u hu => xorWordBasis_outside true tmp kVec h st u (hdisj_yt u hu))
        rw [xorWordBasis_clean_regValue tmp htmp_nd s kVec h st htmp0, hy_same]
        exact ⟨rfl, rfl⟩)
  exact CatHistSim.seq hp12 (fun h2 _ _ => clLoadWord_sim y tmp hy_not_tmp (castVec (by omega) kVec) read h2)
    (fun _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ hv => hv) (fun _ _ _ _ _ _ _ => trivial)
    (fun h1 h2 st hpr1 hpr2 _ h2eq _ => by
      rw [h2eq, hcast_xor _ (by omega) h1 hpr1,
        setRegVal_xorWordBasis_comm tmp yReg hdisj_yt s kVec h _ (xorWordBasis true tmp kVec h st),
        xorWordBasis_involution tmp htmp_nd s kVec h st]
      exact ⟨rfl, rfl⟩)

/-- Classical-constant windowed modular add: `yReg ← (yReg + k) mod p`.
    Costs `≤ 4 * (256 + (fw - 1) + fk)` T-gates (`1,452` T for `fk=38, fw=70`). -/
def yBlindAddConst {n s : Nat} (q y : Wire) (fk fw : Nat) (tmp yReg carry : List Wire)
    (cout cin zpad : Wire) (kVec : ClVec tmp.length s) :
    Straight n s (s + winAddMeas fk fw tmp yReg carry cout cin zpad) :=
  let m := winAddMeas fk fw tmp yReg carry cout cin zpad
  ((clLoadWord tmp kVec).append (winAddProg q y fk fw tmp yReg carry cout cin zpad)).append
    (clLoadWord tmp (castVec (by omega) kVec))

theorem yBlindAddConst_wf {n s : Nat} (q y : Wire) (fk fw : Nat) (tmp yReg carry : List Wire)
    (cout cin zpad : Wire) (kVec : ClVec tmp.length s)
    (hfk : fk ≤ 256) (hfw_lo : 1 ≤ fw) (hfw_hi : 2 * fw ≤ 256)
    (htmp : tmp.length = 256) (hy : yReg.length = 256) (hcar : carry.length = 256)
    (hnd : (q :: y :: cout :: cin :: zpad :: (tmp ++ yReg ++ carry)).Nodup) :
    (yBlindAddConst (n := n) q y fk fw tmp yReg carry cout cin zpad kVec).WellFormed := by
  unfold yBlindAddConst
  exact straight_append_wf (straight_append_wf (clLoadWord_wf tmp kVec)
    (winAddProg_wf q y fk fw tmp yReg carry cout cin zpad hfk hfw_lo hfw_hi htmp hy hcar hnd))
    (clLoadWord_wf tmp _)

theorem yBlindAddConst_tCount {n s : Nat} (q y : Wire) (fk fw : Nat) (tmp yReg carry : List Wire)
    (cout cin zpad : Wire) (kVec : ClVec tmp.length s)
    (hfk : fk ≤ 256) (hfw_lo : 1 ≤ fw) (hfw_hi : 2 * fw ≤ 256)
    (htmp : tmp.length = 256) (hy : yReg.length = 256) (hcar : carry.length = 256)
    (read : ConstantBit n → Bool) (h : Fin s → Bool) :
    ((yBlindAddConst (n := n) q y fk fw tmp yReg carry cout cin zpad kVec).instantiate read h).tCount ≤
      4 * (256 + (fw - 1) + fk) := by
  unfold yBlindAddConst
  have h1 : ((clLoadWord (n := n) tmp kVec).instantiate read h).tCount ≤ 0 := by rw [clLoadWord_tCount]
  have h2 : ∀ h1, ((winAddProg (n := n) (s := s) q y fk fw tmp yReg carry cout cin zpad).instantiate read h1).tCount ≤
      4 * (256 + (fw - 1) + fk) := fun h1 => winAddProg_tCount q y fk fw tmp yReg carry cout cin zpad hfk hfw_lo hfw_hi htmp hy hcar read h1
  have h3 : ∀ h2 : Fin (s + winAddMeas fk fw tmp yReg carry cout cin zpad) → Bool,
      ((clLoadWord (n := n) tmp (castVec (show s ≤ s + winAddMeas fk fw tmp yReg carry cout cin zpad by omega) kVec)).instantiate read h2).tCount ≤ 0 :=
    fun h2 => by rw [clLoadWord_tCount]
  have h12 := straight_append_tCount_le _ _ read h _ _ h1 h2
  exact (straight_append_tCount_le _ _ read h _ _ h12 h3).trans (by omega)

theorem yBlindAddConst_slots {n s : Nat} (q y : Wire) (fk fw : Nat) (tmp yReg carry : List Wire)
    (cout cin zpad : Wire) (kVec : ClVec tmp.length s)
    (hfk : fk ≤ 256) (hfw_lo : 1 ≤ fw) (hfw_hi : 2 * fw ≤ 256)
    (htmp : tmp.length = 256) (hy : yReg.length = 256) (hcar : carry.length = 256) :
    (yBlindAddConst (n := n) q y fk fw tmp yReg carry cout cin zpad kVec).gateSlots ≤
      2 * 256 + 12 * (12 * 257 + 14 * fw + 12 * fk + 4) + 72 * (256 + (fw - 1) + fk) := by
  unfold yBlindAddConst
  rw [straight_append_gateSlots, straight_append_gateSlots, clLoadWord_slots, clLoadWord_slots, htmp]
  have h2 := winAddProg_slots (n := n) (s := s) q y fk fw tmp yReg carry cout cin zpad hfk hfw_lo hfw_hi htmp hy hcar
  omega

theorem yBlindAddConst_removed {n s : Nat} (q y : Wire) (fk fw : Nat) (tmp yReg carry : List Wire)
    (cout cin zpad : Wire) (kVec : ClVec tmp.length s) :
    removed 21 (yBlindAddConst (n := n) q y fk fw tmp yReg carry cout cin zpad kVec) = 0 := by
  unfold yBlindAddConst
  rw [YBlindingQrom.straight_append_removed, YBlindingQrom.straight_append_removed, clLoadWord_removed, clLoadWord_removed, winAddProg_removed]

theorem yBlindAddConst_wires {n s : Nat} (q y : Wire) (fk fw : Nat) (tmp yReg carry S : List Wire)
    (cout cin zpad : Wire) (kVec : ClVec tmp.length s)
    (hfk : fk ≤ 256) (hfw_lo : 1 ≤ fw) (hfw_hi : 2 * fw ≤ 256)
    (htmp : tmp.length = 256) (hy : yReg.length = 256) (hcar : carry.length = 256)
    (hq : q ∈ S) (hyS : y ∈ S)
    (hsub : (cout :: cin :: zpad :: (tmp ++ yReg ++ carry)) ⊆ S) :
    ChallengeMigration.straightWires (yBlindAddConst (n := n) q y fk fw tmp yReg carry cout cin zpad kVec) ⊆ S := by
  unfold yBlindAddConst
  intro u hu
  rw [straightWires_append, List.mem_append] at hu
  rcases hu with hu | hu
  · rw [straightWires_append, List.mem_append] at hu
    rcases hu with hu | hu
    · exact hsub (by have := clLoadWord_wires tmp kVec hu; simp [this])
    · exact winAddProg_wires q y fk fw tmp yReg carry S cout cin zpad hfk hfw_lo hfw_hi htmp hy hcar hq hyS hsub hu
  · exact hsub (by have := clLoadWord_wires tmp _ hu; simp [this])

theorem yBlindAddConst_sim {n s : Nat} (q y : Wire) (fk fw : Nat) (tmp yReg carry : List Wire)
    (cout cin zpad : Wire) (kVec : ClVec tmp.length s)
    (hfk : fk ≤ 256) (hfw_lo : 34 ≤ fw) (hfw_hi : 2 * fw ≤ 256)
    (htmp : tmp.length = 256) (hy : yReg.length = 256) (hcar : carry.length = 256)
    (hnd : (q :: y :: cout :: cin :: zpad :: (tmp ++ yReg ++ carry)).Nodup)
    (read : ConstantBit n → Bool) (h : Fin s → Bool)
    (hk_lt : clVecVal kVec h < ECDSAAdd.p) :
    CatHistSim y read (yBlindAddConst (n := n) q y fk fw tmp yReg carry cout cin zpad kVec) h
      (fun _ => True)
      (fun _ st =>
        st q = false ∧ st y = false ∧
        st cout = false ∧ st cin = false ∧ st zpad = false ∧
        (∀ w ∈ tmp, st w = false) ∧ (∀ w ∈ carry, st w = false) ∧
        ECDSAAdd.regValue yReg st < ECDSAAdd.p ∧
        GoodWindowedAdd fk fw (clVecVal kVec h) (ECDSAAdd.regValue yReg st))
      (fun _ st => setRegVal yReg ((ECDSAAdd.regValue yReg st + clVecVal kVec h) % ECDSAAdd.p) st)
      (fun _ _ => false) := by
  have hcnt := List.nodup_iff_count.mp hnd
  have htmp_nd : tmp.Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have := hcnt u
    simp only [List.count_cons, List.count_append] at this ⊢; omega
  have hnot_tmp : ∀ u ∈ q :: y :: cout :: cin :: zpad :: (yReg ++ carry), u ∉ tmp := fun u hu hmt => by
    have h1 := List.count_pos_iff.mpr hu; have h2 := List.count_pos_iff.mpr hmt; have h3 := hcnt u
    simp only [List.count_cons, List.count_append] at h1 h3; omega
  have hy_not_tmp : y ∉ tmp := hnot_tmp y (by simp)
  have hdisj_yt : ∀ u ∈ yReg, u ∉ tmp := fun u hu => hnot_tmp u (by simp [hu])
  have hcast_xor : ∀ (e : Nat) (hle : s ≤ e) (h' : Fin e → Bool)
      (hpr : ∀ i : Fin s, h' (Fin.castLE hle i) = h i) (st : BasisState),
      xorWordBasis true tmp (castVec hle kVec) h' st = xorWordBasis true tmp kVec h st := by
    intro e hle h' hpr st
    have hg : ∀ (ws : List Wire) (v : ClVec ws.length s) (s0 : BasisState),
        xorWordBasis true ws (castVec hle v) h' s0 = xorWordBasis true ws v h s0 := by
      intro ws; induction ws with
      | nil => intro _ _; rfl
      | cons w ws ih => intro v s0; simp only [xorWordBasis, castVec, hpr (v 0)]; exact ih _ _
    exact hg tmp kVec st
  unfold yBlindAddConst
  have hp12 : CatHistSim y read
      ((clLoadWord (n := n) tmp kVec).append (winAddProg q y fk fw tmp yReg carry cout cin zpad)) h
      (fun _ => True)
      (fun _ st =>
        st q = false ∧ st y = false ∧ st cout = false ∧ st cin = false ∧ st zpad = false ∧
        (∀ w ∈ tmp, st w = false) ∧ (∀ w ∈ carry, st w = false) ∧
        ECDSAAdd.regValue yReg st < ECDSAAdd.p ∧
        GoodWindowedAdd fk fw (clVecVal kVec h) (ECDSAAdd.regValue yReg st))
      (fun _ st => setRegVal yReg ((ECDSAAdd.regValue yReg st + clVecVal kVec h) % ECDSAAdd.p) (xorWordBasis true tmp kVec h st))
      (fun _ _ => false) :=
    CatHistSim.seq (clLoadWord_sim y tmp hy_not_tmp kVec read h)
      (fun h1 _ h1eq => h1eq ▸ winAddProg_sim q y fk fw tmp yReg carry cout cin zpad hfk hfw_lo hfw_hi htmp hy hcar hnd read h)
      (fun _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ _ => trivial)
      (fun h1 _ st _ _ h1eq ⟨hq0, hy0, hco, hci, hzp, htmp0, hca, hylt, hgood⟩ => by
        rw [h1eq]
        have hy_same : ECDSAAdd.regValue yReg (xorWordBasis true tmp kVec h st) = ECDSAAdd.regValue yReg st :=
          ECDSAAdd.Arithmetic.regValue_congr yReg _ _ (fun u hu => xorWordBasis_outside true tmp kVec h st u (hdisj_yt u hu))
        refine ⟨(xorWordBasis_outside true tmp kVec h st q (hnot_tmp q (by simp))).trans hq0,
          (xorWordBasis_outside true tmp kVec h st y hy_not_tmp).trans hy0,
          (xorWordBasis_outside true tmp kVec h st cout (hnot_tmp cout (by simp))).trans hco,
          (xorWordBasis_outside true tmp kVec h st cin (hnot_tmp cin (by simp))).trans hci,
          (xorWordBasis_outside true tmp kVec h st zpad (hnot_tmp zpad (by simp))).trans hzp,
          fun w hw => (xorWordBasis_outside true tmp kVec h st w (hnot_tmp w (by simp [hw]))).trans (hca w hw),
          by rw [xorWordBasis_clean_regValue tmp htmp_nd s kVec h st htmp0]; exact hk_lt,
          hy_same.symm ▸ hylt,
          by rw [xorWordBasis_clean_regValue tmp htmp_nd s kVec h st htmp0, hy_same]; exact hgood⟩)
      (fun h1 _ st _ _ h1eq _ ⟨_, _, _, _, _, htmp0, _, _, _⟩ => by
        rw [h1eq]
        have hy_same : ECDSAAdd.regValue yReg (xorWordBasis true tmp kVec h st) = ECDSAAdd.regValue yReg st :=
          ECDSAAdd.Arithmetic.regValue_congr yReg _ _ (fun u hu => xorWordBasis_outside true tmp kVec h st u (hdisj_yt u hu))
        rw [xorWordBasis_clean_regValue tmp htmp_nd s kVec h st htmp0, hy_same]
        exact ⟨rfl, rfl⟩)
  exact CatHistSim.seq hp12 (fun h2 _ _ => clLoadWord_sim y tmp hy_not_tmp (castVec (by omega) kVec) read h2)
    (fun _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ hv => hv) (fun _ _ _ _ _ _ _ => trivial)
    (fun h1 h2 st hpr1 hpr2 _ h2eq _ => by
      rw [h2eq, hcast_xor _ (by omega) h1 hpr1,
        setRegVal_xorWordBasis_comm tmp yReg hdisj_yt s kVec h _ (xorWordBasis true tmp kVec h st),
        xorWordBasis_involution tmp htmp_nd s kVec h st]
      exact ⟨rfl, rfl⟩)

/-! ## Section 3. Chunked Classical-Multiplier Modular Add (`yBlindOneChunk`, `yBlindChunksLoop`) -/

/-- Endpoint increment of one chunk of width `w = rest.length + 1` in `yBlindOneChunk`. -/
def chunkStepLen (fk fw : Nat) (tmp yReg carry : List Wire) (cout cin zpad : Wire) (restLen : Nat) : Nat :=
  let cnt := 2 ^ (restLen + 1)
  (256 + 3589 * cnt) +
  4 * (2 ^ restLen - 1) +
  winAddMeas fk fw tmp yReg carry cout cin zpad +
  (tmp.length + cnt * (2 * tmp.length + 1) + 4 * (2 ^ restLen - 1)) +
  3589 * (restLen + 1)

/-- Single chunk step: computes `tbl[v] = (v * base) % p`, QROM-loads `tbl[msbVal (a :: rest)]` into `tmp`,
    runs `windowedModAdd` (`yReg ← (yReg + tmp) % p`), QROM-clears `tmp`, and advances `base' = (2^w * base) % p`.
    Borrows `ancs = carry.take rest.length` (0 extra qubits beyond `carry`!). -/
def yBlindOneChunk {n s : Nat} (q y cl0 cl1 : Wire) (fk fw : Nat)
    (a : Wire) (rest tmp yReg carry : List Wire) (cout cin zpad : Wire)
    (base : ClVec 256 s) :
    Straight n s (s + chunkStepLen fk fw tmp yReg carry cout cin zpad rest.length) :=
  let cnt := 2 ^ (rest.length + 1)
  let ancs := carry.take rest.length
  let s1 := s + 256 + 3589 * cnt
  let p1 : Straight n s s1 := clChunkTableP cl0 cl1 cnt s base
  let tbl : ∀ v, v < cnt → ClVec tmp.length s1 :=
    fun v hv i => clChunkTableEntry cnt s v hv ⟨i.val % 256, Nat.mod_lt _ (by decide)⟩
  let s2 := s1 + 4 * (2 ^ rest.length - 1)
  let p2 : Straight n s1 s2 := clQromLoad q y a rest ancs tmp tbl
  let s3 := s2 + winAddMeas fk fw tmp yReg carry cout cin zpad
  let p3 : Straight n s2 s3 := winAddProg q y fk fw tmp yReg carry cout cin zpad
  let s4 := s3 + tmp.length + cnt * (2 * tmp.length + 1) + 4 * (2 ^ rest.length - 1)
  let tbl3 : ∀ v, v < cnt → ClVec tmp.length s3 := fun v hv => castVec (by omega) (tbl v hv)
  let p4 : Straight n s3 s4 := clQromClear q y cl0 cl1 a rest ancs tmp tbl3
  let p5 : Straight n s4 (s4 + 3589 * (rest.length + 1)) :=
    clMul2PowModP cl0 cl1 (rest.length + 1) s4 (castVec (by omega) base)
  castStraight (by unfold chunkStepLen; ring) ((((p1.append p2).append p3).append p4).append p5)

/-- Output `ClVec 256` carrying `(2^(rest.length+1) * base) % p` after `yBlindOneChunk`. -/
def yBlindOneChunkBaseOut (fk fw : Nat) (tmp yReg carry : List Wire) (cout cin zpad : Wire)
    (restLen s : Nat) (base : ClVec 256 s) :
    ClVec 256 (s + chunkStepLen fk fw tmp yReg carry cout cin zpad restLen) :=
  let cnt := 2 ^ (restLen + 1)
  let s1 := s + 256 + 3589 * cnt
  let s2 := s1 + 4 * (2 ^ restLen - 1)
  let s3 := s2 + winAddMeas fk fw tmp yReg carry cout cin zpad
  let s4 := s3 + tmp.length + cnt * (2 * tmp.length + 1) + 4 * (2 ^ restLen - 1)
  fun i => Fin.cast (by unfold chunkStepLen; ring)
    (clMul2PowModPOut (restLen + 1) s4 (castVec (by omega) base) i)

/-- Total endpoint increment of `yBlindChunksLoop` across a list of chunks `(a, rest)`. -/
def chunksTotalLen (fk fw : Nat) (tmp yReg carry : List Wire) (cout cin zpad : Wire) :
    List (Wire × List Wire) → Nat
  | [] => 0
  | (_, rest) :: cs =>
    chunkStepLen fk fw tmp yReg carry cout cin zpad rest.length +
      chunksTotalLen fk fw tmp yReg carry cout cin zpad cs

/-- Recursive chunked classical-multiplier modular add across arbitrary MSB-first chunk list `chunks`.
    Never instantiates `256` inside the recursion (Kernel Performance Law 2!). -/
def yBlindChunksLoop {n : Nat} (q y cl0 cl1 : Wire) (fk fw : Nat)
    (tmp yReg carry : List Wire) (cout cin zpad : Wire) :
    (chunks : List (Wire × List Wire)) → (s : Nat) → ClVec 256 s →
    Straight n s (s + chunksTotalLen fk fw tmp yReg carry cout cin zpad chunks)
  | [], s, _ => castStraight (by simp [chunksTotalLen]) (.done : Straight n s s)
  | (a, rest) :: cs, s, base =>
    let step := yBlindOneChunk (n := n) q y cl0 cl1 fk fw a rest tmp yReg carry cout cin zpad base
    let base' := yBlindOneChunkBaseOut fk fw tmp yReg carry cout cin zpad rest.length s base
    let restProg := yBlindChunksLoop q y cl0 cl1 fk fw tmp yReg carry cout cin zpad cs _ base'
    castStraight (by simp only [chunksTotalLen]; omega) (step.append restProg)

/-- Sum of chunk values `∑_j msbVal(chunk_j) * 2^{shift_j}` for a list of MSB-first chunks. -/
def chunksVal : List (Wire × List Wire) → BasisState → Nat
  | [], _ => 0
  | (a, rest) :: cs, st => msbVal (a :: rest) st + 2 ^ (rest.length + 1) * chunksVal cs st

/-- Recursive goodness predicate across all chunks in `yBlindChunksLoop`. -/
def GoodChunks (fk fw : Nat) : List (Wire × List Wire) → Nat → Nat → BasisState → Prop
  | [], _, _, _ => True
  | (a, rest) :: cs, baseVal, yVal, st =>
    let tmpVal := (msbVal (a :: rest) st * baseVal) % ECDSAAdd.p
    GoodWindowedAdd fk fw tmpVal yVal ∧
    GoodChunks fk fw cs ((2 ^ (rest.length + 1) * baseVal) % ECDSAAdd.p) ((yVal + tmpVal) % ECDSAAdd.p) st

/-- Cardinality of `k0 : Fp` violating `GoodChunks` for ANY fixed `chunks`, `baseVal`, `yOff`, `st`!
    Linear in `chunks.length`, ZERO dependence on `X` or `baseVal`! -/
theorem goodChunks_bad_card {fk fw : Nat} (hfk : fk ≤ 256) (hfw_hi : fw ≤ 256)
    (chunks : List (Wire × List Wire)) (st : BasisState) :
    ∀ (baseVal : Nat) (yOff : ECDSAAdd.Fp),
      (Finset.univ.filter (fun k0 : ECDSAAdd.Fp =>
        ¬ GoodChunks fk fw chunks baseVal (yOff + k0).val st)).card ≤
      chunks.length * (cNat + cNat * 2 ^ (256 - fw) + 2 ^ (256 - fk)) := by
  haveI : NeZero ECDSAAdd.p := ⟨Nat.ne_of_gt p_pos⟩
  induction chunks with
  | nil =>
    intro baseVal yOff
    simp [GoodChunks]
  | cons ch cs ih =>
    rcases ch with ⟨a, rest⟩
    intro baseVal yOff
    let tmpVal := (msbVal (a :: rest) st * baseVal) % ECDSAAdd.p
    have hTmp_lt : tmpVal < ECDSAAdd.p := Nat.mod_lt _ p_pos
    let S1 := Finset.univ.filter (fun k0 : ECDSAAdd.Fp => ¬ GoodWindowedAdd fk fw tmpVal (yOff + k0).val)
    let S2 := Finset.univ.filter (fun k0 : ECDSAAdd.Fp =>
      ¬ GoodChunks fk fw cs ((2 ^ (rest.length + 1) * baseVal) % ECDSAAdd.p)
          (((yOff + k0).val + tmpVal) % ECDSAAdd.p) st)
    have hsub : Finset.univ.filter (fun k0 : ECDSAAdd.Fp =>
          ¬ GoodChunks fk fw ((a, rest) :: cs) baseVal (yOff + k0).val st) ⊆ S1 ∪ S2 := by
      intro k0 hk0
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, GoodChunks, not_and_or,
        Finset.mem_union, S1, S2] at hk0 ⊢
      exact hk0
    have hcard1 : S1.card ≤ cNat + cNat * 2 ^ (256 - fw) + 2 ^ (256 - fk) := by
      let e := Equiv.addLeft yOff
      have hbij : S1.card = (Finset.univ.filter (fun z : ECDSAAdd.Fp => ¬ GoodWindowedAdd fk fw tmpVal z.val)).card := by
        refine Finset.card_bij (fun k0 _ => yOff + k0) ?_ ?_ ?_
        · intro k0 hk0; simp only [S1, Finset.mem_filter, Finset.mem_univ, true_and] at hk0 ⊢; exact hk0
        · intro a1 _ a2 _ heq; exact add_left_cancel heq
        · intro z hz; refine ⟨z - yOff, ?_, by ring⟩
          simp only [S1, Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢; simpa using hz
      rw [hbij]
      exact windowedModAdd_bad_card hfk hfw_hi hTmp_lt
    have hval_add : ∀ k0 : ECDSAAdd.Fp,
        (((yOff + k0).val + tmpVal) % ECDSAAdd.p) = ((yOff + (tmpVal : ECDSAAdd.Fp)) + k0).val := by
      intro k0
      have h1 : ((yOff + k0 + (tmpVal : ECDSAAdd.Fp)) : ECDSAAdd.Fp).val = ((yOff + k0).val + tmpVal) % ECDSAAdd.p := by
        rw [ZMod.val_add, ZMod.val_natCast, Nat.add_mod_mod]
      have h2 : (yOff + (tmpVal : ECDSAAdd.Fp)) + k0 = yOff + k0 + (tmpVal : ECDSAAdd.Fp) := by ring
      rw [h2, h1]
    have hS2_eq : S2 = Finset.univ.filter (fun k0 : ECDSAAdd.Fp =>
        ¬ GoodChunks fk fw cs ((2 ^ (rest.length + 1) * baseVal) % ECDSAAdd.p)
            (((yOff + (tmpVal : ECDSAAdd.Fp)) + k0).val) st) := by
      ext k0; simp only [S2, Finset.mem_filter, Finset.mem_univ, true_and, hval_add]
    have hcard2 := ih ((2 ^ (rest.length + 1) * baseVal) % ECDSAAdd.p) (yOff + (tmpVal : ECDSAAdd.Fp))
    rw [← hS2_eq] at hcard2
    have htot := (Finset.card_le_card hsub).trans ((Finset.card_union_le S1 S2).trans (Nat.add_le_add hcard1 hcard2))
    simp only [List.length_cons, Nat.succ_mul]
    omega

/-- Exact T-count bound for `yBlindOneChunk`: `8 * (2^w - 2) + 4 * (256 + (fw - 1) + fk)`. -/
theorem yBlindOneChunk_tCount {n s : Nat} (q y cl0 cl1 : Wire) (hne : cl0 ≠ cl1) (fk fw : Nat)
    (a : Wire) (rest tmp yReg carry : List Wire) (cout cin zpad : Wire)
    (base : ClVec 256 s)
    (hfk : fk ≤ 256) (hfw_lo : 1 ≤ fw) (hfw_hi : 2 * fw ≤ 256)
    (htmp : tmp.length = 256) (hy : yReg.length = 256) (hcar : carry.length = 256)
    (hrlen : rest.length ≤ 256)
    (read : ConstantBit n → Bool) (h : Fin s → Bool) :
    ((yBlindOneChunk (n := n) q y cl0 cl1 fk fw a rest tmp yReg carry cout cin zpad base).instantiate read h).tCount ≤
      8 * (2 ^ (rest.length + 1) - 2) + 4 * (256 + (fw - 1) + fk) := by
  have hcast : ∀ {e1 e2} (heq : e1 = e2) (p : Straight n s e1),
      ((castStraight heq p).instantiate read h).tCount = (p.instantiate read h).tCount := by
    intro e1 e2 heq p; subst heq; rfl
  unfold yBlindOneChunk
  rw [hcast]
  have hanc_len : (carry.take rest.length).length = rest.length := by simp [hcar, hrlen]
  let cnt := 2 ^ (rest.length + 1)
  let ancs := carry.take rest.length
  let s1 := s + 256 + 3589 * cnt
  let tbl : ∀ v, v < cnt → ClVec tmp.length s1 :=
    fun v hv i => clChunkTableEntry cnt s v hv ⟨i.val % 256, Nat.mod_lt _ (by decide)⟩
  let s2 := s1 + 4 * (2 ^ rest.length - 1)
  let s3 := s2 + winAddMeas fk fw tmp yReg carry cout cin zpad
  let tbl3 : ∀ v, v < cnt → ClVec tmp.length s3 := fun v hv => castVec (by omega) (tbl v hv)
  let s4 := s3 + tmp.length + cnt * (2 * tmp.length + 1) + 4 * (2 ^ rest.length - 1)
  have hp1 : ((clChunkTableP (n := n) cl0 cl1 cnt s base).instantiate read h).tCount ≤ 0 := by
    obtain ⟨_, hsd, _, _⟩ := (clChunkTableP_spec (n := n) cl0 cl1 hne cnt s base).exists_eval
    rw [hsd.t0]
  have hp2 : ∀ h1 : Fin s1 → Bool, ((clQromLoad (n := n) q y a rest ancs tmp tbl).instantiate read h1).tCount ≤
      4 * (2 ^ (rest.length + 1) - 2) := fun h1 => clQromLoad_tCount q y a rest ancs tmp hanc_len tbl read h1
  have hp3 : ∀ h2 : Fin s2 → Bool, ((winAddProg (n := n) (s := s2) q y fk fw tmp yReg carry cout cin zpad).instantiate read h2).tCount ≤
      4 * (256 + (fw - 1) + fk) := fun h2 => winAddProg_tCount q y fk fw tmp yReg carry cout cin zpad hfk hfw_lo hfw_hi htmp hy hcar read h2
  have hp4 : ∀ h3 : Fin s3 → Bool, ((clQromClear (n := n) q y cl0 cl1 a rest ancs tmp tbl3).instantiate read h3).tCount ≤
      4 * (2 ^ (rest.length + 1) - 2) := fun h3 => clQromClear_tCount q y cl0 cl1 a hne rest ancs tmp hanc_len tbl3 read h3
  have hp5 : ∀ h4 : Fin s4 → Bool, ((clMul2PowModP (n := n) cl0 cl1 (rest.length + 1) s4 (castVec (by omega) base)).instantiate read h4).tCount ≤ 0 := fun h4 => by
    obtain ⟨_, hsd, _, _⟩ := (clMul2PowModP_spec (n := n) cl0 cl1 hne (rest.length + 1) s4 (castVec (by omega) base)).exists_eval
    rw [hsd.t0]
  have h12 := straight_append_tCount_le _ _ read h _ _ hp1 hp2
  have h123 := straight_append_tCount_le _ _ read h _ _ h12 hp3
  have h1234 := straight_append_tCount_le _ _ read h _ _ h123 hp4
  have h12345 := straight_append_tCount_le _ _ read h _ _ h1234 hp5
  have hpow : 2 ≤ 2 ^ (rest.length + 1) := by
    rw [pow_succ]; have := Nat.one_le_pow rest.length 2 (by decide); omega
  exact h12345.trans (by omega)

theorem yBlindOneChunk_wf {n s : Nat} (q y cl0 cl1 : Wire) (hne : cl0 ≠ cl1) (fk fw : Nat)
    (a : Wire) (rest tmp yReg carry : List Wire) (cout cin zpad : Wire)
    (base : ClVec 256 s)
    (hfk : fk ≤ 256) (hfw_lo : 1 ≤ fw) (hfw_hi : 2 * fw ≤ 256)
    (htmp : tmp.length = 256) (hy : yReg.length = 256) (hcar : carry.length = 256)
    (hrlen : rest.length ≤ 256)
    (hnd : (q :: y :: cout :: cin :: zpad :: a :: (rest ++ tmp ++ yReg ++ carry)).Nodup) :
    (yBlindOneChunk (n := n) q y cl0 cl1 fk fw a rest tmp yReg carry cout cin zpad base).WellFormed := by
  have hcast : ∀ {e1 e2} (heq : e1 = e2) (p : Straight n s e1), (castStraight heq p).WellFormed ↔ p.WellFormed := by
    intro e1 e2 heq p; subst heq; rfl
  unfold yBlindOneChunk
  rw [hcast]
  have hcnt := List.nodup_iff_count.mp hnd
  have hanc_len : (carry.take rest.length).length = rest.length := by simp [hcar, hrlen]
  have hnd_qrom : (q :: y :: a :: (rest ++ carry.take rest.length ++ tmp)).Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have hu := hcnt u
    have hle := (List.take_sublist rest.length carry).count_le u
    simp only [List.count_cons, List.count_append] at hu ⊢; omega
  have hnd_clear : (q :: y :: a :: (rest ++ carry.take rest.length)).Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have hu := hcnt u
    have hle := (List.take_sublist rest.length carry).count_le u
    simp only [List.count_cons, List.count_append] at hu ⊢; omega
  have hnd_win : (q :: y :: cout :: cin :: zpad :: (tmp ++ yReg ++ carry)).Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have hu := hcnt u
    simp only [List.count_cons, List.count_append] at hu ⊢; omega
  obtain ⟨_, hsd1, _, _⟩ := (clChunkTableP_spec (n := n) cl0 cl1 hne (2 ^ (rest.length + 1)) s base).exists_eval
  obtain ⟨_, hsd5, _, _⟩ := (clMul2PowModP_spec (n := n) cl0 cl1 hne (rest.length + 1) _ _).exists_eval
  exact straight_append_wf (straight_append_wf (straight_append_wf (straight_append_wf hsd1.wf
    (clQromLoad_wf q y a rest _ tmp hanc_len hnd_qrom _))
    (winAddProg_wf q y fk fw tmp yReg carry cout cin zpad hfk hfw_lo hfw_hi htmp hy hcar hnd_win))
    (clQromClear_wf q y cl0 cl1 a hne rest _ tmp hanc_len hnd_clear _)) hsd5.wf

theorem yBlindOneChunk_removed {n s : Nat} (q y cl0 cl1 : Wire) (hne : cl0 ≠ cl1) (fk fw : Nat)
    (a : Wire) (rest tmp yReg carry : List Wire) (cout cin zpad : Wire)
    (base : ClVec 256 s) (hcar : carry.length = 256) (hrlen : rest.length ≤ 256) :
    removed 21 (yBlindOneChunk (n := n) q y cl0 cl1 fk fw a rest tmp yReg carry cout cin zpad base) = 0 := by
  have hcast : ∀ {e1 e2} (heq : e1 = e2) (p : Straight n s e1), removed 21 (castStraight heq p) = removed 21 p := by
    intro e1 e2 heq p; subst heq; rfl
  unfold yBlindOneChunk
  rw [hcast]
  have hanc_len : (carry.take rest.length).length = rest.length := by simp [hcar, hrlen]
  obtain ⟨_, hsd1, _, _⟩ := (clChunkTableP_spec (n := n) cl0 cl1 hne (2 ^ (rest.length + 1)) s base).exists_eval
  obtain ⟨_, hsd5, _, _⟩ := (clMul2PowModP_spec (n := n) cl0 cl1 hne (rest.length + 1) _ _).exists_eval
  rw [YBlindingQrom.straight_append_removed, YBlindingQrom.straight_append_removed,
    YBlindingQrom.straight_append_removed, YBlindingQrom.straight_append_removed,
    hsd1.rem0, clQromLoad_removed q y a rest _ tmp hanc_len _, winAddProg_removed,
    clQromClear_removed q y cl0 cl1 a hne rest _ tmp hanc_len _, hsd5.rem0]

theorem yBlindOneChunk_wires {n s : Nat} (q y cl0 cl1 : Wire) (hne : cl0 ≠ cl1) (fk fw : Nat)
    (a : Wire) (rest tmp yReg carry S : List Wire) (cout cin zpad : Wire)
    (base : ClVec 256 s)
    (hfk : fk ≤ 256) (hfw_lo : 1 ≤ fw) (hfw_hi : 2 * fw ≤ 256)
    (htmp : tmp.length = 256) (hy : yReg.length = 256) (hcar : carry.length = 256)
    (hrlen : rest.length ≤ 256)
    (hq : q ∈ S) (hyS : y ∈ S) (hcl0 : cl0 ∈ S) (hcl1 : cl1 ∈ S) (ha : a ∈ S) (hrest : rest ⊆ S)
    (hsub : (cout :: cin :: zpad :: (tmp ++ yReg ++ carry)) ⊆ S) :
    ChallengeMigration.straightWires
      (yBlindOneChunk (n := n) q y cl0 cl1 fk fw a rest tmp yReg carry cout cin zpad base) ⊆ S := by
  have hcast : ∀ {e1 e2} (heq : e1 = e2) (p : Straight n s e1),
      ChallengeMigration.straightWires (castStraight heq p) = ChallengeMigration.straightWires p := by
    intro e1 e2 heq p; subst heq; rfl
  unfold yBlindOneChunk
  rw [hcast]
  have hanc_len : (carry.take rest.length).length = rest.length := by simp [hcar, hrlen]
  have hanc_sub : carry.take rest.length ⊆ S := fun u hu => hsub (by simp [List.mem_of_mem_take hu])
  have htmp_sub : tmp ⊆ S := fun u hu => hsub (by simp [hu])
  obtain ⟨_, hsd1, _, _⟩ := (clChunkTableP_spec (n := n) cl0 cl1 hne (2 ^ (rest.length + 1)) s base).exists_eval
  obtain ⟨_, hsd5, _, _⟩ := (clMul2PowModP_spec (n := n) cl0 cl1 hne (rest.length + 1) _ _).exists_eval
  intro u hu
  rw [straightWires_append, List.mem_append] at hu
  rcases hu with hu | hu
  · rw [straightWires_append, List.mem_append] at hu
    rcases hu with hu | hu
    · rw [straightWires_append, List.mem_append] at hu
      rcases hu with hu | hu
      · rw [straightWires_append, List.mem_append] at hu
        rcases hu with hu | hu
        · have hm := hsd1.wires hu; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
          rcases hm with rfl | rfl <;> assumption
        · exact clQromLoad_wires q y a rest _ tmp S hanc_len hq hyS ha hrest hanc_sub htmp_sub _ hu
      · exact winAddProg_wires q y fk fw tmp yReg carry S cout cin zpad hfk hfw_lo hfw_hi htmp hy hcar hq hyS hsub hu
    · exact clQromClear_wires q y cl0 cl1 a hne rest _ tmp S hanc_len hq hyS hcl0 hcl1 ha hrest hanc_sub htmp_sub _ hu
  · have hm := hsd5.wires hu; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl <;> assumption

theorem yBlindOneChunk_slots {n s : Nat} (q y cl0 cl1 : Wire) (hne : cl0 ≠ cl1) (fk fw : Nat)
    (a : Wire) (rest tmp yReg carry : List Wire) (cout cin zpad : Wire)
    (base : ClVec 256 s)
    (hfk : fk ≤ 256) (hfw_lo : 1 ≤ fw) (hfw_hi : 2 * fw ≤ 256)
    (htmp : tmp.length = 256) (hy : yReg.length = 256) (hcar : carry.length = 256)
    (hrlen : rest.length ≤ 256) :
    (yBlindOneChunk (n := n) q y cl0 cl1 fk fw a rest tmp yReg carry cout cin zpad base).gateSlots ≤
      6 * (256 + 3589 * 2 ^ (rest.length + 1)) +
      (2 ^ (rest.length + 1) * 256 + 100 * (2 ^ (rest.length + 1) - 1)) +
      (12 * (12 * 257 + 14 * fw + 12 * fk + 4) + 72 * (256 + (fw - 1) + fk)) +
      (6 * (2 ^ (rest.length + 1) * 513) + 3 * 2 ^ (rest.length + 1) + 100 * (2 ^ (rest.length + 1) - 1)) +
      6 * (3589 * (rest.length + 1)) := by
  have hcast : ∀ {e1 e2} (heq : e1 = e2) (p : Straight n s e1), (castStraight heq p).gateSlots = p.gateSlots := by
    intro e1 e2 heq p; subst heq; rfl
  unfold yBlindOneChunk
  rw [hcast, straight_append_gateSlots, straight_append_gateSlots, straight_append_gateSlots, straight_append_gateSlots]
  have hanc_len : (carry.take rest.length).length = rest.length := by simp [hcar, hrlen]
  let cnt := 2 ^ (rest.length + 1)
  let ancs := carry.take rest.length
  let s1 := s + 256 + 3589 * cnt
  let tbl : ∀ v, v < cnt → ClVec tmp.length s1 :=
    fun v hv i => clChunkTableEntry cnt s v hv ⟨i.val % 256, Nat.mod_lt _ (by decide)⟩
  let s2 := s1 + 4 * (2 ^ rest.length - 1)
  let s3 := s2 + winAddMeas fk fw tmp yReg carry cout cin zpad
  let tbl3 : ∀ v, v < cnt → ClVec tmp.length s3 := fun v hv => castVec (by omega) (tbl v hv)
  let s4 := s3 + tmp.length + cnt * (2 * tmp.length + 1) + 4 * (2 ^ rest.length - 1)
  have h1 := (clChunkTableP_spec (n := n) cl0 cl1 hne cnt s base).slots
  have h2 := clQromLoad_slots (n := n) q y a rest ancs tmp hanc_len tbl
  have h3 := winAddProg_slots (n := n) (s := s2) q y fk fw tmp yReg carry cout cin zpad hfk hfw_lo hfw_hi htmp hy hcar
  have h4 := clQromClear_slots (n := n) q y cl0 cl1 a hne rest ancs tmp hanc_len tbl3
  have h5 := (clMul2PowModP_spec (n := n) cl0 cl1 hne (rest.length + 1) s4 (castVec (by omega) base)).slots
  simp only [htmp] at h2 h4
  have hpow2 : 2 ^ (rest.length + 1) = 2 * 2 ^ rest.length := by rw [pow_succ']
  have h1le : 1 ≤ 2 ^ rest.length := Nat.one_le_pow _ _ (by decide)
  have hpow : 1 ≤ 2 ^ (rest.length + 1) := Nat.one_le_pow _ _ (by decide)
  have h5' : (clMul2PowModP (n := n) cl0 cl1 (rest.length + 1) s4 (castVec (by omega) base)).gateSlots ≤
      6 * (3589 * (rest.length + 1)) := h5.trans (by omega)
  have h1' : (clChunkTableP (n := n) cl0 cl1 cnt s base).gateSlots ≤ 6 * (256 + 3589 * cnt) :=
    h1.trans (by omega)
  dsimp only [cnt, ancs, s1, s2, s3, s4, tbl, tbl3] at h1' h2 h3 h4 h5' ⊢
  omega

private theorem yBlindStage23_sim {n s s1 : Nat} (q y cl0 cl1 : Wire) (fk fw : Nat)
    (a : Wire) (rest tmp yReg carry : List Wire) (cout cin zpad : Wire)
    (hfk : fk ≤ 256) (hfw_lo : 34 ≤ fw) (hfw_hi : 2 * fw ≤ 256)
    (htmp : tmp.length = 256) (hy : yReg.length = 256) (hcar : carry.length = 256)
    (hrlen : rest.length ≤ 256)
    (hnd : (q :: y :: cl0 :: cl1 :: cout :: cin :: zpad :: a :: (rest ++ tmp ++ yReg ++ carry)).Nodup)
    (read : ConstantBit n → Bool) (h : Fin s → Bool)
    (p1 : Straight n s s1)
    (tbl : ∀ v, v < 2 ^ (rest.length + 1) → ClVec tmp.length s1)
    (tableVal : Nat → Nat) (htval_lt : ∀ v, v < 2 ^ (rest.length + 1) → tableVal v < ECDSAAdd.p)
    (hs1 : CatHistSim y read p1 h
      (fun h1 => ∀ v (hv : v < 2 ^ (rest.length + 1)), clVecVal (tbl v hv) h1 = tableVal v)
      (fun _ st => st cl0 = false ∧ st cl1 = false)
      (fun _ st => st) (fun _ _ => false)) :
    let ancs := carry.take rest.length
    let s2 := s1 + 4 * (2 ^ rest.length - 1)
    let s3 := s2 + winAddMeas fk fw tmp yReg carry cout cin zpad
    let tbl3 : ∀ v, v < 2 ^ (rest.length + 1) → ClVec tmp.length s3 := fun v hv => castVec (by omega) (tbl v hv)
    CatHistSim y read
      ((p1.append (clQromLoad q y a rest ancs tmp tbl)).append
        (winAddProg q y fk fw tmp yReg carry cout cin zpad)) h
      (fun h3 => ∀ v (hv : v < 2 ^ (rest.length + 1)), clVecVal (tbl3 v hv) h3 = tableVal v)
      (fun _ st =>
        st q = false ∧ st y = false ∧ st cl0 = false ∧ st cl1 = false ∧
        st cout = false ∧ st cin = false ∧ st zpad = false ∧
        (∀ w ∈ tmp, st w = false) ∧ (∀ w ∈ carry, st w = false) ∧
        ECDSAAdd.regValue yReg st < ECDSAAdd.p ∧
        GoodWindowedAdd fk fw (tableVal (msbVal (a :: rest) st)) (ECDSAAdd.regValue yReg st))
      (fun h3 st =>
        setRegVal yReg ((ECDSAAdd.regValue yReg st + tableVal (msbVal (a :: rest) st)) % ECDSAAdd.p)
          (xorWordBasis true tmp (tbl3 (msbVal (a :: rest) st) (msbVal_lt (a :: rest) st)) h3 st))
      (fun _ _ => false) := by
  intro ancs s2 s3 tbl3
  have hcnt := List.nodup_iff_count.mp hnd
  have hanc_len : ancs.length = rest.length := by simp [ancs, hcar, hrlen]
  have htmp_nd : tmp.Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have := hcnt u
    simp only [List.count_cons, List.count_append] at this ⊢; omega
  have hnd_qrom : (q :: y :: a :: (rest ++ ancs ++ tmp)).Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have hu := hcnt u
    have hle := (List.take_sublist rest.length carry).count_le u
    simp only [ancs, List.count_cons, List.count_append] at hu ⊢; omega
  have hnd_win : (q :: y :: cout :: cin :: zpad :: (tmp ++ yReg ++ carry)).Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have hu := hcnt u
    simp only [List.count_cons, List.count_append] at hu ⊢; omega
  have hnot_tmp : ∀ u ∈ q :: y :: cl0 :: cl1 :: cout :: cin :: zpad :: a :: (rest ++ yReg ++ carry), u ∉ tmp :=
    fun u hu hmt => by
      have h1 := List.count_pos_iff.mpr hu; have h2 := List.count_pos_iff.mpr hmt; have h3 := hcnt u
      simp only [List.count_cons, List.count_append] at h1 h3; omega
  have hcast_xor_s12 : ∀ (h1 : Fin s1 → Bool) (h2 : Fin s2 → Bool)
      (hpr : ∀ i : Fin s1, h2 (Fin.castLE (show s1 ≤ s2 by omega) i) = h1 i)
      (ws : List Wire) (v : ClVec ws.length s1) (st : BasisState),
      xorWordBasis true ws (castVec (show s1 ≤ s2 by omega) v) h2 st = xorWordBasis true ws v h1 st := by
    intro h1 h2 hpr ws; induction ws with
    | nil => intro _ _; rfl
    | cons w ws ih => intro v st; simp only [xorWordBasis, castVec, hpr (v 0)]; exact ih _ _
  have hs12 : CatHistSim y read
      (p1.append (clQromLoad q y a rest ancs tmp tbl)) h
      (fun h2 => ∀ v (hv : v < 2 ^ (rest.length + 1)), clVecVal (castVec (show s1 ≤ s2 by omega) (tbl v hv)) h2 = tableVal v)
      (fun _ st => st q = false ∧ st y = false ∧ st cl0 = false ∧ st cl1 = false ∧ ∀ w ∈ ancs, st w = false)
      (fun h2 st => xorWordBasis true tmp (castVec (show s1 ≤ s2 by omega) (tbl (msbVal (a :: rest) st) (msbVal_lt (a :: rest) st))) h2 st)
      (fun _ _ => false) :=
    CatHistSim.seq hs1
      (fun h1 _ _ => clQromLoad_sim q y a rest ancs tmp hanc_len hnd_qrom tbl read h1)
      (fun h1 h2 _ hpr2 htbl1 _ v hv => by
        rw [clVecVal_castVec (show s1 ≤ s2 by omega) _ h1 h2 hpr2]; exact htbl1 v hv)
      (fun _ _ st _ _ ⟨_, _, hc0, hc1, _⟩ => ⟨hc0, hc1⟩)
      (fun _ _ st _ _ _ ⟨hq0, hy0, _, _, hanc0⟩ => ⟨hq0, hy0, hanc0⟩)
      (fun h1 h2 st _ hpr2 _ _ _ => ⟨(hcast_xor_s12 h1 h2 hpr2 tmp _ st).symm, rfl⟩)
  have hcast_xor_s23 : ∀ (h2 : Fin s2 → Bool) (h3 : Fin s3 → Bool)
      (hpr : ∀ i : Fin s2, h3 (Fin.castLE (show s2 ≤ s3 by omega) i) = h2 i)
      (ws : List Wire) (v : ClVec ws.length s1) (st : BasisState),
      xorWordBasis true ws (castVec (show s1 ≤ s3 by omega) v) h3 st =
      xorWordBasis true ws (castVec (show s1 ≤ s2 by omega) v) h2 st := by
    intro h2 h3 hpr ws; induction ws with
    | nil => intro _ _; rfl
    | cons w ws ih =>
      intro v st
      have h0 : h3 (castVec (show s1 ≤ s3 by omega) v 0) = h2 (castVec (show s1 ≤ s2 by omega) v 0) :=
        hpr (castVec (show s1 ≤ s2 by omega) v 0)
      simp only [xorWordBasis, h0]; exact ih (fun i => v i.succ) _
  refine CatHistSim.seq hs12
    (fun h2 _ _ => winAddProg_sim q y fk fw tmp yReg carry cout cin zpad hfk hfw_lo hfw_hi htmp hy hcar hnd_win read h2)
    (fun h2 h3 _ hpr3 htbl2 _ v hv => by
      have heq : clVecVal (tbl3 v hv) h3 = clVecVal (castVec (show s1 ≤ s2 by omega) (tbl v hv)) h2 :=
        clVecVal_castVec (show s2 ≤ s3 by omega) (castVec (show s1 ≤ s2 by omega) (tbl v hv)) h2 h3 hpr3
      rw [heq]; exact htbl2 v hv)
    (fun _ _ st _ _ ⟨hq0, hy0, hc0, hc1, _, _, _, _, hca, _, _⟩ =>
      ⟨hq0, hy0, hc0, hc1, fun w hw => hca w (List.mem_of_mem_take hw)⟩)
    (fun h2 _ st _ _ htbl2 ⟨hq0, hy0, _, _, hco, hci, hzp, htmp0, hca, hylt, hgood⟩ => by
      let idx := msbVal (a :: rest) st
      have hidx : idx < 2 ^ (rest.length + 1) := msbVal_lt (a :: rest) st
      have htmp_val : ECDSAAdd.regValue tmp (xorWordBasis true tmp (castVec (show s1 ≤ s2 by omega) (tbl idx hidx)) h2 st) =
          tableVal idx := by
        rw [xorWordBasis_clean_regValue tmp htmp_nd s2 _ h2 st htmp0, htbl2 idx hidx]
      have hy_same : ECDSAAdd.regValue yReg (xorWordBasis true tmp (castVec (show s1 ≤ s2 by omega) (tbl idx hidx)) h2 st) =
          ECDSAAdd.regValue yReg st :=
        ECDSAAdd.Arithmetic.regValue_congr yReg _ _ (fun u hu => xorWordBasis_outside true tmp _ h2 st u (hnot_tmp u (by simp [hu])))
      refine ⟨(xorWordBasis_outside true tmp _ h2 st q (hnot_tmp q (by simp))).trans hq0,
        (xorWordBasis_outside true tmp _ h2 st y (hnot_tmp y (by simp))).trans hy0,
        (xorWordBasis_outside true tmp _ h2 st cout (hnot_tmp cout (by simp))).trans hco,
        (xorWordBasis_outside true tmp _ h2 st cin (hnot_tmp cin (by simp))).trans hci,
        (xorWordBasis_outside true tmp _ h2 st zpad (hnot_tmp zpad (by simp))).trans hzp,
        fun w hw => (xorWordBasis_outside true tmp _ h2 st w (hnot_tmp w (by simp [hw]))).trans (hca w hw),
        by rw [htmp_val]; exact htval_lt idx hidx,
        hy_same.symm ▸ hylt,
        by rw [htmp_val, hy_same]; exact hgood⟩)
    (fun h2 h3 st _ hpr3 htbl2 _ ⟨_, _, _, _, _, _, _, htmp0, _, _, _⟩ => by
      let idx := msbVal (a :: rest) st
      have hidx : idx < 2 ^ (rest.length + 1) := msbVal_lt (a :: rest) st
      have htmp_val : ECDSAAdd.regValue tmp (xorWordBasis true tmp (castVec (show s1 ≤ s2 by omega) (tbl idx hidx)) h2 st) =
          tableVal idx := by
        rw [xorWordBasis_clean_regValue tmp htmp_nd s2 _ h2 st htmp0, htbl2 idx hidx]
      have hy_same : ECDSAAdd.regValue yReg (xorWordBasis true tmp (castVec (show s1 ≤ s2 by omega) (tbl idx hidx)) h2 st) =
          ECDSAAdd.regValue yReg st :=
        ECDSAAdd.Arithmetic.regValue_congr yReg _ _ (fun u hu => xorWordBasis_outside true tmp _ h2 st u (hnot_tmp u (by simp [hu])))
      rw [htmp_val, hy_same, hcast_xor_s23 h2 h3 hpr3 tmp (tbl idx hidx) st]
      exact ⟨rfl, rfl⟩)

private theorem yBlindStage4_sim {n s s3 : Nat} (q y cl0 cl1 : Wire) (hne : cl0 ≠ cl1) (fk fw : Nat)
    (a : Wire) (rest tmp yReg carry : List Wire) (cout cin zpad : Wire)
    (hcar : carry.length = 256) (hrlen : rest.length ≤ 256)
    (hnd : (q :: y :: cl0 :: cl1 :: cout :: cin :: zpad :: a :: (rest ++ tmp ++ yReg ++ carry)).Nodup)
    (read : ConstantBit n → Bool) (h : Fin s → Bool)
    (p123 : Straight n s s3)
    (tbl3 : ∀ v, v < 2 ^ (rest.length + 1) → ClVec tmp.length s3)
    (tableVal : Nat → Nat)
    (H3 : (Fin s3 → Bool) → Prop)
    (hs123 : CatHistSim y read p123 h H3
      (fun _ st =>
        st q = false ∧ st y = false ∧ st cl0 = false ∧ st cl1 = false ∧
        st cout = false ∧ st cin = false ∧ st zpad = false ∧
        (∀ w ∈ tmp, st w = false) ∧ (∀ w ∈ carry, st w = false) ∧
        ECDSAAdd.regValue yReg st < ECDSAAdd.p ∧
        GoodWindowedAdd fk fw (tableVal (msbVal (a :: rest) st)) (ECDSAAdd.regValue yReg st))
      (fun h3 st =>
        setRegVal yReg ((ECDSAAdd.regValue yReg st + tableVal (msbVal (a :: rest) st)) % ECDSAAdd.p)
          (xorWordBasis true tmp (tbl3 (msbVal (a :: rest) st) (msbVal_lt (a :: rest) st)) h3 st))
      (fun _ _ => false)) :
    CatHistSim y read
      (p123.append (clQromClear q y cl0 cl1 a rest (carry.take rest.length) tmp tbl3)) h
      (fun _ => True)
      (fun _ st =>
        st q = false ∧ st y = false ∧ st cl0 = false ∧ st cl1 = false ∧
        st cout = false ∧ st cin = false ∧ st zpad = false ∧
        (∀ w ∈ tmp, st w = false) ∧ (∀ w ∈ carry, st w = false) ∧
        ECDSAAdd.regValue yReg st < ECDSAAdd.p ∧
        GoodWindowedAdd fk fw (tableVal (msbVal (a :: rest) st)) (ECDSAAdd.regValue yReg st))
      (fun _ st =>
        setRegVal yReg ((ECDSAAdd.regValue yReg st + tableVal (msbVal (a :: rest) st)) % ECDSAAdd.p) st)
      (fun _ _ => false) := by
  have hcnt := List.nodup_iff_count.mp hnd
  have hanc_len : (carry.take rest.length).length = rest.length := by simp [hcar, hrlen]
  have hcl0y : cl0 ≠ y := by intro e; subst e; have := hcnt cl0; simp only [List.count_cons, beq_self_eq_true, if_true] at this; omega
  have hcl1y : cl1 ≠ y := by intro e; subst e; have := hcnt cl1; simp only [List.count_cons, beq_self_eq_true, if_true] at this; omega
  have htmp_nd : tmp.Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have := hcnt u
    simp only [List.count_cons, List.count_append] at this ⊢; omega
  have hnd_qrom : (q :: y :: a :: (rest ++ carry.take rest.length ++ tmp)).Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have hu := hcnt u
    have hle := (List.take_sublist rest.length carry).count_le u
    simp only [List.count_cons, List.count_append] at hu ⊢; omega
  have hnot_tmp : ∀ u ∈ q :: y :: cl0 :: cl1 :: cout :: cin :: zpad :: a :: (rest ++ yReg ++ carry), u ∉ tmp :=
    fun u hu hmt => by
      have h1 := List.count_pos_iff.mpr hu; have h2 := List.count_pos_iff.mpr hmt; have h3 := hcnt u
      simp only [List.count_cons, List.count_append] at h1 h3; omega
  have hnot_y : ∀ u ∈ q :: y :: cl0 :: cl1 :: cout :: cin :: zpad :: a :: (rest ++ tmp ++ carry), u ∉ yReg :=
    fun u hu hmy => by
      have h1 := List.count_pos_iff.mpr hu; have h2 := List.count_pos_iff.mpr hmy; have h3 := hcnt u
      simp only [List.count_cons, List.count_append] at h1 h3; omega
  have hcl0_not_tmp : cl0 ∉ tmp := hnot_tmp cl0 (by simp)
  have hcl1_not_tmp : cl1 ∉ tmp := hnot_tmp cl1 (by simp)
  have htmp_not_y : ∀ w ∈ tmp, w ∉ yReg := fun w hw => hnot_y w (by simp [hw])
  have hq_not_y : q ∉ yReg := hnot_y q (by simp)
  have hy_not_y : y ∉ yReg := hnot_y y (by simp)
  have hcl0_not_y : cl0 ∉ yReg := hnot_y cl0 (by simp)
  have hcl1_not_y : cl1 ∉ yReg := hnot_y cl1 (by simp)
  have hcar_not_y : ∀ w ∈ carry, w ∉ yReg := fun w hw => hnot_y w (by simp [hw])
  have hcar_not_tmp : ∀ w ∈ carry, w ∉ tmp := fun w hw => hnot_tmp w (by simp [hw])
  have hq_not_tmp : q ∉ tmp := hnot_tmp q (by simp)
  have hy_not_tmp : y ∉ tmp := hnot_tmp y (by simp)
  have haddr_not_y : ∀ w ∈ a :: rest, w ∉ yReg := fun w hw =>
    hnot_y w (by rcases List.mem_cons.mp hw with rfl | hr; { simp }; { simp [hr] })
  have haddr_not_tmp : ∀ w ∈ a :: rest, w ∉ tmp := fun w hw =>
    hnot_tmp w (by rcases List.mem_cons.mp hw with rfl | hr; { simp }; { simp [hr] })
  refine CatHistSim.seq hs123
    (fun h3 _ _ => clQromClear_sim q y cl0 cl1 a hne hcl0y hcl1y rest (carry.take rest.length) tmp hanc_len hnd_qrom hcl0_not_tmp hcl1_not_tmp tbl3 read h3)
    (fun _ _ _ _ _ _ => trivial)
    (fun _ _ _ _ _ hv => hv)
    (fun h3 _ st _ _ _ ⟨hq0, hy0, hc0, hc1, _, _, _, htmp0, hca, _, _⟩ => by
      let idx := msbVal (a :: rest) st
      have hidx : idx < 2 ^ (rest.length + 1) := msbVal_lt (a :: rest) st
      have hmv_eq : msbVal (a :: rest)
          (setRegVal yReg ((ECDSAAdd.regValue yReg st + tableVal idx) % ECDSAAdd.p)
            (xorWordBasis true tmp (tbl3 idx hidx) h3 st)) = idx := by
        apply msbVal_congr; intro w hw
        rw [setRegVal_outside yReg _ _ w (haddr_not_y w hw),
          xorWordBasis_outside true tmp _ h3 st w (haddr_not_tmp w hw)]
      refine ⟨by rw [setRegVal_outside yReg _ _ q hq_not_y, xorWordBasis_outside true tmp _ h3 st q hq_not_tmp]; exact hq0,
        by rw [setRegVal_outside yReg _ _ y hy_not_y, xorWordBasis_outside true tmp _ h3 st y hy_not_tmp]; exact hy0,
        by rw [setRegVal_outside yReg _ _ cl0 hcl0_not_y, xorWordBasis_outside true tmp _ h3 st cl0 hcl0_not_tmp]; exact hc0,
        by rw [setRegVal_outside yReg _ _ cl1 hcl1_not_y, xorWordBasis_outside true tmp _ h3 st cl1 hcl1_not_tmp]; exact hc1,
        fun w hw => by
          have hwc : w ∈ carry := List.mem_of_mem_take hw
          rw [setRegVal_outside yReg _ _ w (hcar_not_y w hwc), xorWordBasis_outside true tmp _ h3 st w (hcar_not_tmp w hwc)]
          exact hca w hwc,
        fun i => by
          have hti : tmp[i.val] ∉ yReg := htmp_not_y tmp[i.val] (List.getElem_mem i.isLt)
          have htbl3_congr : ∀ (v1 v2 : Nat) (hv1 : v1 < 2 ^ (rest.length + 1)) (hv2 : v2 < 2 ^ (rest.length + 1)),
              v1 = v2 → h3 (tbl3 v1 hv1 i) = h3 (tbl3 v2 hv2 i) := by
            intro v1 v2 hv1 hv2 heq; subst heq; rfl
          rw [setRegVal_outside yReg _ _ _ hti, htbl3_congr _ idx _ hidx hmv_eq]
          exact xorWordBasis_bit_eq tmp htmp_nd s3 (tbl3 idx hidx) h3 st htmp0 i⟩)
    (fun h3 _ st _ _ _ _ ⟨_, _, _, _, _, _, _, htmp0, _, _, _⟩ => by
      refine ⟨?_, rfl⟩
      funext u
      by_cases hut : u ∈ tmp
      · rw [zeroWires_mem tmp _ u hut, setRegVal_outside yReg _ st u (htmp_not_y u hut), htmp0 u hut]
      · rw [zeroWires_outside tmp _ u hut]
        by_cases huy : u ∈ yReg
        · exact setRegVal_mem_indep yReg _ _ st u huy
        · rw [setRegVal_outside yReg _ _ u huy, setRegVal_outside yReg _ _ u huy,
            xorWordBasis_outside true tmp _ h3 st u hut])

/-- Exact simulation of `yBlindOneChunk`: updates `yReg` to `(Y + msbVal(a::rest) * base) % p`,
    preserves `tmp = 0`, `carry = 0`, and records `base' = (2^w * base) % p` in `yBlindOneChunkBaseOut`! -/
theorem yBlindOneChunk_sim {n s : Nat} (q y cl0 cl1 : Wire) (hne : cl0 ≠ cl1) (fk fw : Nat)
    (a : Wire) (rest tmp yReg carry : List Wire) (cout cin zpad : Wire)
    (base : ClVec 256 s)
    (hfk : fk ≤ 256) (hfw_lo : 34 ≤ fw) (hfw_hi : 2 * fw ≤ 256)
    (htmp : tmp.length = 256) (hy : yReg.length = 256) (hcar : carry.length = 256)
    (hrlen : rest.length ≤ 256)
    (hnd : (q :: y :: cl0 :: cl1 :: cout :: cin :: zpad :: a :: (rest ++ tmp ++ yReg ++ carry)).Nodup)
    (read : ConstantBit n → Bool) (h : Fin s → Bool)
    (hbase_lt : clVecVal base h < ECDSAAdd.p) :
    CatHistSim y read
      (yBlindOneChunk (n := n) q y cl0 cl1 fk fw a rest tmp yReg carry cout cin zpad base) h
      (fun h' => clVecVal (yBlindOneChunkBaseOut fk fw tmp yReg carry cout cin zpad rest.length s base) h' =
        (2 ^ (rest.length + 1) * clVecVal base h) % ECDSAAdd.p)
      (fun _ st =>
        st q = false ∧ st y = false ∧ st cl0 = false ∧ st cl1 = false ∧
        st cout = false ∧ st cin = false ∧ st zpad = false ∧
        (∀ w ∈ tmp, st w = false) ∧ (∀ w ∈ carry, st w = false) ∧
        ECDSAAdd.regValue yReg st < ECDSAAdd.p ∧
        GoodWindowedAdd fk fw ((msbVal (a :: rest) st * clVecVal base h) % ECDSAAdd.p) (ECDSAAdd.regValue yReg st))
      (fun _ st =>
        setRegVal yReg ((ECDSAAdd.regValue yReg st + (msbVal (a :: rest) st * clVecVal base h) % ECDSAAdd.p) % ECDSAAdd.p) st)
      (fun _ _ => false) := by
  have hcnt := List.nodup_iff_count.mp hnd
  have hcl0y : cl0 ≠ y := by intro e; subst e; have := hcnt cl0; simp only [List.count_cons, beq_self_eq_true, if_true] at this; omega
  have hcl1y : cl1 ≠ y := by intro e; subst e; have := hcnt cl1; simp only [List.count_cons, beq_self_eq_true, if_true] at this; omega
  have hcl0_not_y : cl0 ∉ yReg := fun hmy => by
    have h1 := List.count_pos_iff.mpr hmy; have h3 := hcnt cl0
    simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at h3; omega
  have hcl1_not_y : cl1 ∉ yReg := fun hmy => by
    have h1 := List.count_pos_iff.mpr hmy; have h3 := hcnt cl1
    simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at h3; omega
  let cnt := 2 ^ (rest.length + 1)
  let s1 := s + 256 + 3589 * cnt
  let tbl : ∀ v, v < cnt → ClVec tmp.length s1 :=
    fun v hv i => clChunkTableEntry cnt s v hv ⟨i.val % 256, Nat.mod_lt _ (by decide)⟩
  let s2 := s1 + 4 * (2 ^ rest.length - 1)
  let s3 := s2 + winAddMeas fk fw tmp yReg carry cout cin zpad
  let s4 := s3 + tmp.length + cnt * (2 * tmp.length + 1) + 4 * (2 ^ rest.length - 1)
  let tbl3 : ∀ v, v < cnt → ClVec tmp.length s3 := fun v hv => castVec (by omega) (tbl v hv)
  let tableVal : Nat → Nat := fun v => (v * clVecVal base h) % ECDSAAdd.p
  have hs1 : CatHistSim y read (clChunkTableP (n := n) cl0 cl1 cnt s base) h
      (fun h1 => ∀ v (hv : v < cnt), clVecVal (tbl v hv) h1 = tableVal v)
      (fun _ st => st cl0 = false ∧ st cl1 = false)
      (fun _ st => st) (fun _ _ => false) :=
    (CatHistSim.ofClSpec hcl0y hcl1y (clChunkTableP_spec (n := n) cl0 cl1 hne cnt s base) read h).weaken
      (fun h1 _ htbl1 v hv => by
        dsimp only [tableVal]
        rw [← htbl1 hbase_lt v hv]
        have hcongr : ∀ (m : Nat) (hm : m = 256) (u : ClVec m s1) (w : ClVec 256 s1),
            (∀ i : Fin m, u i = w ⟨i.val, by omega⟩) → clVecVal u h1 = clVecVal w h1 := by
          intro m hm; subst hm; intro u w hu
          apply clVecVal_congr; intro i; exact congrArg h1 (hu i)
        exact hcongr tmp.length htmp (tbl v hv) (clChunkTableEntry cnt s v hv) (fun i => by
          simp only [tbl, Nat.mod_eq_of_lt (show i.val < 256 by omega)]))
      (fun _ _ _ hv => hv) (fun _ _ _ _ _ => ⟨rfl, rfl⟩)
  have hs123 := yBlindStage23_sim q y cl0 cl1 fk fw a rest tmp yReg carry cout cin zpad
    hfk hfw_lo hfw_hi htmp hy hcar hrlen hnd read h
    (clChunkTableP (n := n) cl0 cl1 cnt s base) tbl tableVal (fun _ _ => Nat.mod_lt _ p_pos) hs1
  have hs1234 := yBlindStage4_sim q y cl0 cl1 hne fk fw a rest tmp yReg carry cout cin zpad
    hcar hrlen hnd read h _ tbl3 tableVal _ hs123
  have hs12345 : CatHistSim y read
      (((((clChunkTableP (n := n) cl0 cl1 cnt s base).append (clQromLoad q y a rest (carry.take rest.length) tmp tbl)).append
        (winAddProg q y fk fw tmp yReg carry cout cin zpad)).append
        (clQromClear q y cl0 cl1 a rest (carry.take rest.length) tmp tbl3)).append
        (clMul2PowModP cl0 cl1 (rest.length + 1) s4 (castVec (by omega) base))) h
      (fun h5 => clVecVal (clMul2PowModPOut (rest.length + 1) s4 (castVec (by omega) base)) h5 =
        (2 ^ (rest.length + 1) * clVecVal base h) % ECDSAAdd.p)
      (fun _ st =>
        st q = false ∧ st y = false ∧ st cl0 = false ∧ st cl1 = false ∧
        st cout = false ∧ st cin = false ∧ st zpad = false ∧
        (∀ w ∈ tmp, st w = false) ∧ (∀ w ∈ carry, st w = false) ∧
        ECDSAAdd.regValue yReg st < ECDSAAdd.p ∧
        GoodWindowedAdd fk fw ((msbVal (a :: rest) st * clVecVal base h) % ECDSAAdd.p) (ECDSAAdd.regValue yReg st))
      (fun _ st =>
        setRegVal yReg ((ECDSAAdd.regValue yReg st + (msbVal (a :: rest) st * clVecVal base h) % ECDSAAdd.p) % ECDSAAdd.p) st)
      (fun _ _ => false) := by
    refine CatHistSim.seq (V2 := fun _ _ st => st cl0 = false ∧ st cl1 = false) hs1234
      (fun h4 _ _ => CatHistSim.ofClSpec hcl0y hcl1y
        (clMul2PowModP_spec (n := n) cl0 cl1 hne (rest.length + 1) s4 (castVec (by omega) base)) read h4)
      (fun h4 h5 hpr4 _ _ hmul => by
        have hb4 : clVecVal (castVec (show s ≤ s4 by omega) base) h4 = clVecVal base h :=
          clVecVal_castVec (show s ≤ s4 by omega) base h h4 hpr4
        rw [← hb4]; exact hmul (hb4.symm ▸ hbase_lt))
      (fun _ _ _ _ _ hv => hv)
      (fun _ _ st _ _ _ ⟨_, _, hc0, hc1, _, _, _, _, _, _, _⟩ =>
        And.intro
          (by rw [setRegVal_outside yReg _ st cl0 hcl0_not_y]; exact hc0)
          (by rw [setRegVal_outside yReg _ st cl1 hcl1_not_y]; exact hc1))
      (fun _ _ _ _ _ _ _ _ => ⟨rfl, rfl⟩)
  unfold yBlindOneChunk
  refine (CatHistSim.castEnd (show s4 + 3589 * (rest.length + 1) = s + chunkStepLen fk fw tmp yReg carry cout cin zpad rest.length by
      unfold chunkStepLen; ring) hs12345).weaken
    (fun h' _ hbase => by
      rw [← hbase]; apply clVecVal_congr_end; intro i; rfl)
    (fun _ _ _ hv => hv) (fun _ _ _ _ _ => ⟨rfl, rfl⟩)

/-- Exact simulation of `yBlindChunksLoop`: updates `yReg` to
    `(Y + chunksVal chunks st * base) % p` under `GoodChunks fk fw chunks base Y st`! -/
theorem yBlindChunksLoop_sim {n : Nat} (q y cl0 cl1 : Wire) (hne : cl0 ≠ cl1) (fk fw : Nat)
    (tmp yReg carry : List Wire) (cout cin zpad : Wire)
    (hfk : fk ≤ 256) (hfw_lo : 34 ≤ fw) (hfw_hi : 2 * fw ≤ 256)
    (htmp : tmp.length = 256) (hy : yReg.length = 256) (hcar : carry.length = 256)
    (hy_nd : yReg.Nodup)
    (chunks : List (Wire × List Wire))
    (hchunks_len : ∀ ch ∈ chunks, ch.2.length ≤ 256)
    (hchunks_nd : ∀ ch ∈ chunks,
      (q :: y :: cl0 :: cl1 :: cout :: cin :: zpad :: ch.1 :: (ch.2 ++ tmp ++ yReg ++ carry)).Nodup)
    (read : ConstantBit n → Bool) :
    ∀ (s : Nat) (base : ClVec 256 s) (h : Fin s → Bool),
      clVecVal base h < ECDSAAdd.p →
      CatHistSim y read
        (yBlindChunksLoop (n := n) q y cl0 cl1 fk fw tmp yReg carry cout cin zpad chunks s base) h
        (fun _ => True)
        (fun _ st =>
          st q = false ∧ st y = false ∧ st cl0 = false ∧ st cl1 = false ∧
          st cout = false ∧ st cin = false ∧ st zpad = false ∧
          (∀ w ∈ tmp, st w = false) ∧ (∀ w ∈ carry, st w = false) ∧
          ECDSAAdd.regValue yReg st < ECDSAAdd.p ∧
          GoodChunks fk fw chunks (clVecVal base h) (ECDSAAdd.regValue yReg st) st)
        (fun _ st =>
          setRegVal yReg ((ECDSAAdd.regValue yReg st + chunksVal chunks st * clVecVal base h) % ECDSAAdd.p) st)
        (fun _ _ => false) := by
  induction chunks with
  | nil =>
    intro s base h _
    unfold yBlindChunksLoop
    refine (CatHistSim.castEnd _ (CatHistSim.ofDone y read h)).weaken (fun _ _ _ => trivial) (fun _ _ _ _ => trivial)
      (fun _ st _ _ ⟨_, _, _, _, _, _, _, _, _, hylt, _⟩ => ?_)
    refine ⟨?_, rfl⟩
    simp only [chunksVal, Nat.zero_mul, Nat.add_zero, Nat.mod_eq_of_lt hylt]
    exact setRegVal_of_basis yReg hy_nd (ECDSAAdd.regValue yReg st) (hy ▸ hylt.trans p_lt_two256) st st rfl (fun _ _ => rfl)
  | cons ch cs ih =>
    rcases ch with ⟨a, rest⟩
    intro s base h hbase_lt
    have hnd_ch := hchunks_nd (a, rest) List.mem_cons_self
    have hrlen := hchunks_len (a, rest) List.mem_cons_self
    have hcnt := List.nodup_iff_count.mp hnd_ch
    have hy_nd : yReg.Nodup := by
      apply List.nodup_iff_count.mpr; intro u; have := hcnt u
      simp only [List.count_cons, List.count_append] at this ⊢; omega
    have hnot_y : ∀ u ∈ q :: y :: cl0 :: cl1 :: cout :: cin :: zpad :: a :: (rest ++ tmp ++ carry), u ∉ yReg :=
      fun u hu hmy => by
        have h1 := List.count_pos_iff.mpr hu; have h2 := List.count_pos_iff.mpr hmy; have h3 := hcnt u
        simp only [List.count_cons, List.count_append] at h1 h3; omega
    have hnot_y_cs : ∀ ch' ∈ cs, ∀ w ∈ ch'.1 :: ch'.2, w ∉ yReg := fun ch' hch' w hw hmy => by
      have hnd' := hchunks_nd ch' (List.mem_cons_of_mem _ hch')
      have hc' := List.nodup_iff_count.mp hnd' w
      have h1 := List.count_pos_iff.mpr hw; have h2 := List.count_pos_iff.mpr hmy
      simp only [List.count_cons, List.count_append] at h1 hc'; omega
    have hstep := yBlindOneChunk_sim (n := n) q y cl0 cl1 hne fk fw a rest tmp yReg carry cout cin zpad base
      hfk hfw_lo hfw_hi htmp hy hcar hrlen hnd_ch read h hbase_lt
    let base' := yBlindOneChunkBaseOut fk fw tmp yReg carry cout cin zpad rest.length s base
    have hrec := fun (h1 : Fin _ → Bool) (hb1 : clVecVal base' h1 = (2 ^ (rest.length + 1) * clVecVal base h) % ECDSAAdd.p) =>
      ih (fun c hc => hchunks_len c (List.mem_cons_of_mem _ hc))
         (fun c hc => hchunks_nd c (List.mem_cons_of_mem _ hc))
         _ base' h1 (hb1.symm ▸ Nat.mod_lt _ p_pos)
    have hgood_cs_congr : ∀ (l : List (Wire × List Wire)) (hdisj : ∀ ch' ∈ l, ∀ w ∈ ch'.1 :: ch'.2, w ∉ yReg)
        (bVal yVal newY : Nat) (st : BasisState),
        GoodChunks fk fw l bVal yVal (setRegVal yReg newY st) ↔ GoodChunks fk fw l bVal yVal st := by
      intro l; induction l with
      | nil => intro _ _ _ _ _; rfl
      | cons c1 l1 ihl =>
        intro hdisj bVal yVal newY st
        have hm1 : msbVal (c1.1 :: c1.2) (setRegVal yReg newY st) = msbVal (c1.1 :: c1.2) st :=
          msbVal_congr (c1.1 :: c1.2) _ st (fun w hw => setRegVal_outside yReg newY st w (hdisj c1 List.mem_cons_self w hw))
        simp only [GoodChunks, hm1]
        exact and_congr_right (fun _ => ihl (fun c hc => hdisj c (List.mem_cons_of_mem _ hc)) _ _ newY st)
    have hval_cs_congr : ∀ (l : List (Wire × List Wire)) (hdisj : ∀ ch' ∈ l, ∀ w ∈ ch'.1 :: ch'.2, w ∉ yReg)
        (newY : Nat) (st : BasisState),
        chunksVal l (setRegVal yReg newY st) = chunksVal l st := by
      intro l; induction l with
      | nil => intro _ _ _; rfl
      | cons c1 l1 ihl =>
        intro hdisj newY st
        have hm1 : msbVal (c1.1 :: c1.2) (setRegVal yReg newY st) = msbVal (c1.1 :: c1.2) st :=
          msbVal_congr (c1.1 :: c1.2) _ st (fun w hw => setRegVal_outside yReg newY st w (hdisj c1 List.mem_cons_self w hw))
        simp only [chunksVal, hm1, ihl (fun c hc => hdisj c (List.mem_cons_of_mem _ hc)) newY st]
    have hcomb : CatHistSim y read
        ((yBlindOneChunk (n := n) q y cl0 cl1 fk fw a rest tmp yReg carry cout cin zpad base).append
          (yBlindChunksLoop (n := n) q y cl0 cl1 fk fw tmp yReg carry cout cin zpad cs
            (s + chunkStepLen fk fw tmp yReg carry cout cin zpad rest.length) base')) h
        (fun _ => True)
        (fun _ st =>
          st q = false ∧ st y = false ∧ st cl0 = false ∧ st cl1 = false ∧
          st cout = false ∧ st cin = false ∧ st zpad = false ∧
          (∀ w ∈ tmp, st w = false) ∧ (∀ w ∈ carry, st w = false) ∧
          ECDSAAdd.regValue yReg st < ECDSAAdd.p ∧
          GoodChunks fk fw ((a, rest) :: cs) (clVecVal base h) (ECDSAAdd.regValue yReg st) st)
        (fun _ st =>
          setRegVal yReg ((ECDSAAdd.regValue yReg st + chunksVal ((a, rest) :: cs) st * clVecVal base h) % ECDSAAdd.p) st)
        (fun _ _ => false) :=
      CatHistSim.seq hstep (fun h1 _ hb1 => hrec h1 hb1)
      (fun _ _ _ _ _ _ => trivial)
      (fun _ _ st _ _ ⟨hq0, hy0, hc0, hc1, hco, hci, hzp, htmp0, hca, hylt, hgc⟩ =>
        ⟨hq0, hy0, hc0, hc1, hco, hci, hzp, htmp0, hca, hylt, hgc.1⟩)
      (fun h1 _ st _ _ hb1 ⟨hq0, hy0, hc0, hc1, hco, hci, hzp, htmp0, hca, hylt, hgc⟩ => by
        let newY := (ECDSAAdd.regValue yReg st + (msbVal (a :: rest) st * clVecVal base h) % ECDSAAdd.p) % ECDSAAdd.p
        have hnewY_lt : newY < ECDSAAdd.p := Nat.mod_lt _ p_pos
        have hry : ECDSAAdd.regValue yReg (setRegVal yReg newY st) = newY := by
          rw [setRegVal_regValue yReg hy_nd, hy, Nat.mod_eq_of_lt (hnewY_lt.trans p_lt_two256)]
        refine ⟨by rw [setRegVal_outside yReg _ st q (hnot_y q (by simp))]; exact hq0,
          by rw [setRegVal_outside yReg _ st y (hnot_y y (by simp))]; exact hy0,
          by rw [setRegVal_outside yReg _ st cl0 (hnot_y cl0 (by simp))]; exact hc0,
          by rw [setRegVal_outside yReg _ st cl1 (hnot_y cl1 (by simp))]; exact hc1,
          by rw [setRegVal_outside yReg _ st cout (hnot_y cout (by simp))]; exact hco,
          by rw [setRegVal_outside yReg _ st cin (hnot_y cin (by simp))]; exact hci,
          by rw [setRegVal_outside yReg _ st zpad (hnot_y zpad (by simp))]; exact hzp,
          fun w hw => by rw [setRegVal_outside yReg _ st w (hnot_y w (by simp [hw]))]; exact htmp0 w hw,
          fun w hw => by rw [setRegVal_outside yReg _ st w (hnot_y w (by simp [hw]))]; exact hca w hw,
          hry.symm ▸ hnewY_lt,
          by rw [hb1, hry, hgood_cs_congr cs hnot_y_cs]; exact hgc.2⟩)
      (fun h1 _ st _ _ hb1 _ _ => by
        let newY := (ECDSAAdd.regValue yReg st + (msbVal (a :: rest) st * clVecVal base h) % ECDSAAdd.p) % ECDSAAdd.p
        have hnewY_lt : newY < ECDSAAdd.p := Nat.mod_lt _ p_pos
        have hry : ECDSAAdd.regValue yReg (setRegVal yReg newY st) = newY := by
          rw [setRegVal_regValue yReg hy_nd, hy, Nat.mod_eq_of_lt (hnewY_lt.trans p_lt_two256)]
        have hmod_arith : (newY + chunksVal cs st * ((2 ^ (rest.length + 1) * clVecVal base h) % ECDSAAdd.p)) % ECDSAAdd.p =
            (ECDSAAdd.regValue yReg st + (msbVal (a :: rest) st + 2 ^ (rest.length + 1) * chunksVal cs st) * clVecVal base h) % ECDSAAdd.p := by
          dsimp only [newY]
          have hcast : (((ECDSAAdd.regValue yReg st + msbVal (a :: rest) st * clVecVal base h % ECDSAAdd.p) % ECDSAAdd.p +
              chunksVal cs st * (2 ^ (rest.length + 1) * clVecVal base h % ECDSAAdd.p) : Nat) : ECDSAAdd.Fp) =
              ((ECDSAAdd.regValue yReg st + (msbVal (a :: rest) st + 2 ^ (rest.length + 1) * chunksVal cs st) * clVecVal base h : Nat) : ECDSAAdd.Fp) := by
            simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_mod]; ring
          have hv := congrArg ZMod.val hcast
          simpa only [ZMod.val_natCast] using hv
        refine ⟨?_, rfl⟩
        rw [setRegVal_setRegVal yReg hy_nd, hry, hval_cs_congr cs hnot_y_cs, hb1, hmod_arith]
        rfl)
    unfold yBlindChunksLoop
    exact (CatHistSim.castEnd _ hcomb).weaken (fun _ _ _ => trivial) (fun _ _ _ hv => hv) (fun _ _ _ _ _ => ⟨rfl, rfl⟩)

/-! ## Section 4. Coin-Averaged Minkowski `ℓ^2` Bridge (`coin_avg_sqrt_upper`) -/

/-- Minkowski triangle inequality on finite lists of nonneg reals. -/
theorem list_sqrt_sum_sq_add_y {α : Type*} (xs : List α) (f g : α → ℝ)
    (hf : ∀ x ∈ xs, 0 ≤ f x) (hg : ∀ x ∈ xs, 0 ≤ g x) :
    Real.sqrt ((xs.map (fun x => (f x + g x) ^ 2)).sum) ≤
      Real.sqrt ((xs.map (fun x => (f x) ^ 2)).sum) +
      Real.sqrt ((xs.map (fun x => (g x) ^ 2)).sum) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    have hfx := hf x List.mem_cons_self
    have hgx := hg x List.mem_cons_self
    have hih := ih (fun z hz => hf z (List.mem_cons_of_mem _ hz)) (fun z hz => hg z (List.mem_cons_of_mem _ hz))
    have hsf : 0 ≤ (xs.map (fun z => (f z) ^ 2)).sum :=
      List.sum_nonneg (fun r hr => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hr; exact sq_nonneg _)
    have hsg : 0 ≤ (xs.map (fun z => (g z) ^ 2)).sum :=
      List.sum_nonneg (fun r hr => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hr; exact sq_nonneg _)
    have hss : 0 ≤ (xs.map (fun z => (f z + g z) ^ 2)).sum :=
      List.sum_nonneg (fun r hr => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hr; exact sq_nonneg _)
    have hsq_tail : (xs.map (fun z => (f z + g z) ^ 2)).sum ≤
        (Real.sqrt ((xs.map (fun z => (f z) ^ 2)).sum) + Real.sqrt ((xs.map (fun z => (g z) ^ 2)).sum)) ^ 2 := by
      have := pow_le_pow_left₀ (Real.sqrt_nonneg _) hih 2
      rwa [Real.sq_sqrt hss] at this
    have h1 : Real.sqrt ((f x + g x) ^ 2 + (xs.map (fun z => (f z + g z) ^ 2)).sum) ≤
        Real.sqrt ((f x + g x) ^ 2 + (Real.sqrt ((xs.map (fun z => (f z) ^ 2)).sum) +
          Real.sqrt ((xs.map (fun z => (g z) ^ 2)).sum)) ^ 2) :=
      Real.sqrt_le_sqrt (add_le_add le_rfl hsq_tail)
    have h2 : ∀ (a b c d : ℝ), 0 ≤ a → 0 ≤ b → 0 ≤ c → 0 ≤ d →
        Real.sqrt ((a + c) ^ 2 + (b + d) ^ 2) ≤ Real.sqrt (a ^ 2 + b ^ 2) + Real.sqrt (c ^ 2 + d ^ 2) := by
      intro a b c d ha hb hc hd
      rw [← Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
      apply Real.sqrt_le_sqrt
      have hcs : a * c + b * d ≤ Real.sqrt (a ^ 2 + b ^ 2) * Real.sqrt (c ^ 2 + d ^ 2) := by
        rw [← Real.sqrt_mul (by positivity)]
        rw [← Real.sqrt_sq (by positivity : 0 ≤ a * c + b * d)]
        apply Real.sqrt_le_sqrt; nlinarith [sq_nonneg (a * d - b * c)]
      have hsq1 := Real.sq_sqrt (show 0 ≤ a ^ 2 + b ^ 2 by positivity)
      have hsq2 := Real.sq_sqrt (show 0 ≤ c ^ 2 + d ^ 2 by positivity)
      nlinarith
    have h3 := h2 (f x) (Real.sqrt ((xs.map (fun z => (f z) ^ 2)).sum))
      (g x) (Real.sqrt ((xs.map (fun z => (g z) ^ 2)).sum))
      hfx (Real.sqrt_nonneg _) hgx (Real.sqrt_nonneg _)
    rw [Real.sq_sqrt hsf, Real.sq_sqrt hsg] at h3
    exact h1.trans h3

/-- Coin-averaged `ℓ^2` Minkowski bound: if `M(coin) ≤ (A + B(coin))^2` for each `coin ∈ coins`
    (with `A ≥ 0`, `B(coin) ≥ 0`, `coins.length = 2^m`), then
    `√((1 / 2^m) * ∑_{coin} M(coin)) ≤ A + √((1 / 2^m) * ∑_{coin} B(coin)^2)`. -/
theorem coin_avg_sqrt_le {α : Type*} (coins : List α) (m : Nat) (hlen : coins.length = 2 ^ m)
    (M B : α → ℝ) (A : ℝ) (hA : 0 ≤ A) (hB : ∀ c ∈ coins, 0 ≤ B c)
    (hM : ∀ c ∈ coins, M c ≤ (A + B c) ^ 2) :
    Real.sqrt ((2 ^ m : ℝ)⁻¹ * (coins.map M).sum) ≤
      A + Real.sqrt ((2 ^ m : ℝ)⁻¹ * (coins.map (fun c => (B c) ^ 2)).sum) := by
  have hpos : (0 : ℝ) < (2 ^ m : ℝ) := by positivity
  have hinv_nn : (0 : ℝ) ≤ (2 ^ m : ℝ)⁻¹ := inv_nonneg.mpr hpos.le
  have hsum_le : (coins.map M).sum ≤ (coins.map (fun c => (A + B c) ^ 2)).sum := by
    have haux : ∀ (l : List α), (∀ c ∈ l, M c ≤ (A + B c) ^ 2) →
        (l.map M).sum ≤ (l.map (fun c => (A + B c) ^ 2)).sum := by
      intro l; induction l with
      | nil => intro _; simp
      | cons x xs ih =>
        intro hl; simp only [List.map_cons, List.sum_cons]
        exact add_le_add (hl x List.mem_cons_self) (ih (fun c hc => hl c (List.mem_cons_of_mem _ hc)))
    exact haux coins hM
  have h1 : Real.sqrt ((2 ^ m : ℝ)⁻¹ * (coins.map M).sum) ≤
      Real.sqrt ((2 ^ m : ℝ)⁻¹) * Real.sqrt ((coins.map (fun c => (A + B c) ^ 2)).sum) := by
    rw [← Real.sqrt_mul hinv_nn]
    exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hsum_le hinv_nn)
  have hmink := list_sqrt_sum_sq_add_y coins (fun _ => A) B (fun _ _ => hA) hB
  have hA_sum : (coins.map (fun _ => A ^ 2)).sum = (2 ^ m : ℝ) * A ^ 2 := by
    have hc : ∀ (l : List α) (r : ℝ), (l.map (fun _ => r)).sum = (l.length : ℝ) * r := by
      intro l r; induction l with
      | nil => simp
      | cons _ tl ih => simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one, ih]; ring
    rw [hc, hlen]; push_cast; rfl
  have h2 : Real.sqrt ((2 ^ m : ℝ)⁻¹) * Real.sqrt ((coins.map (fun c => (A + B c) ^ 2)).sum) ≤
      Real.sqrt ((2 ^ m : ℝ)⁻¹) * (Real.sqrt ((2 ^ m : ℝ) * A ^ 2) +
        Real.sqrt ((coins.map (fun c => (B c) ^ 2)).sum)) := by
    rw [← hA_sum]; exact mul_le_mul_of_nonneg_left hmink (Real.sqrt_nonneg _)
  have hA_term : Real.sqrt ((2 ^ m : ℝ)⁻¹) * Real.sqrt ((2 ^ m : ℝ) * A ^ 2) = A := by
    rw [← Real.sqrt_mul hinv_nn, ← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul, Real.sqrt_sq hA]
  have hB_term : Real.sqrt ((2 ^ m : ℝ)⁻¹) * Real.sqrt ((coins.map (fun c => (B c) ^ 2)).sum) =
      Real.sqrt ((2 ^ m : ℝ)⁻¹ * (coins.map (fun c => (B c) ^ 2)).sum) :=
    (Real.sqrt_mul hinv_nn _).symm
  calc Real.sqrt ((2 ^ m : ℝ)⁻¹ * (coins.map M).sum)
      ≤ Real.sqrt ((2 ^ m : ℝ)⁻¹) * (Real.sqrt ((2 ^ m : ℝ) * A ^ 2) +
          Real.sqrt ((coins.map (fun c => (B c) ^ 2)).sum)) := h1.trans h2
    _ = A + Real.sqrt ((2 ^ m : ℝ)⁻¹ * (coins.map (fun c => (B c) ^ 2)).sum) := by
        rw [mul_add, hA_term, hB_term]

/-- Fubini swap on `normSq (restrictState ...)`: if for every `goodX s`, at most `eps * 2^m`
    coins violate `goodC c s`, then the coin-averaged bad mass of `χ` is
    `≤ normSq (restrictState (¬ goodX) χ) + eps * normSq χ`!
    Parameterized by any `restr` matching `Main.restrictState_apply`. -/
theorem coin_avg_bad_normSq_le {α : Type*} (coins : List α) (m : Nat) (hlen : coins.length = 2 ^ m)
    (restr : (BasisState → Prop) → State → State)
    (hrestr : ∀ (P : BasisState → Prop) [DecidablePred P] (φ : State) (s : BasisState),
      restr P φ s = if P s then φ s else 0)
    (goodX : BasisState → Prop) (goodC : α → BasisState → Prop)
    [DecidablePred goodX] [∀ c, DecidablePred (goodC c)]
    (eps : ℝ) (heps : 0 ≤ eps) (χ : State)
    (havg : ∀ s : BasisState, goodX s →
      (coins.map (fun c => if goodC c s then (0 : ℝ) else 1)).sum ≤ (2 ^ m : ℝ) * eps) :
    (2 ^ m : ℝ)⁻¹ * (coins.map (fun c =>
      normSq (restr (fun s => ¬ (goodX s ∧ goodC c s)) χ))).sum ≤
      normSq (restr (fun s => ¬ goodX s) χ) + eps * normSq χ := by
  have hpos : (0 : ℝ) < (2 ^ m : ℝ) := by positivity
  have hinv_nn : (0 : ℝ) ≤ (2 ^ m : ℝ)⁻¹ := inv_nonneg.mpr hpos.le
  have hnormSq_sum : ∀ (φ : State) (S : Finset BasisState), φ.support ⊆ S →
      normSq φ = ∑ s ∈ S, Complex.normSq (φ s) := by
    intro φ S hsub
    unfold normSq Quantum.inner
    rw [Finsupp.sum_of_support_subset φ hsub _ (fun _ _ => by simp)]
    rw [Complex.re_sum]
    apply Finset.sum_congr rfl; intro s _
    have hre : ((starRingEnd ℂ) (φ s) * φ s).re = Complex.normSq (φ s) := by
      rw [Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    exact hre
  have hrestr_sub : ∀ (P : BasisState → Prop) [DecidablePred P], (restr P χ).support ⊆ χ.support := by
    intro P _ s hs
    simp only [Finsupp.mem_support_iff, hrestr P χ s] at hs ⊢
    intro hz; apply hs; split_ifs <;> simp [hz]
  have hrestr_nsq : ∀ (P : BasisState → Prop) [DecidablePred P],
      normSq (restr P χ) = ∑ s ∈ χ.support, if P s then Complex.normSq (χ s) else 0 := by
    intro P _
    rw [hnormSq_sum _ χ.support (hrestr_sub P)]
    apply Finset.sum_congr rfl; intro s _
    rw [hrestr P χ s]; split_ifs <;> simp
  have hlist_finset : ∀ (l : List α) (f : α → BasisState → ℝ),
      (l.map (fun c => ∑ s ∈ χ.support, f c s)).sum =
        ∑ s ∈ χ.support, (l.map (fun c => f c s)).sum := by
    intro l f; induction l with
    | nil => simp
    | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, ih, Finset.sum_add_distrib]
  have hconst_sum : ∀ (l : List α) (r : ℝ), (l.map (fun _ => r)).sum = (l.length : ℝ) * r := by
    intro l r; induction l with
    | nil => simp
    | cons _ tl ih => simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one, ih]; ring
  have hterm_le : ∀ s ∈ χ.support,
      (coins.map (fun c => if ¬ (goodX s ∧ goodC c s) then Complex.normSq (χ s) else 0)).sum ≤
        (2 ^ m : ℝ) * ((if ¬ goodX s then Complex.normSq (χ s) else 0) + eps * Complex.normSq (χ s)) := by
    intro s _
    have hnn : 0 ≤ Complex.normSq (χ s) := Complex.normSq_nonneg _
    by_cases hgx : goodX s
    · have hmap : (coins.map (fun c => if ¬ (goodX s ∧ goodC c s) then Complex.normSq (χ s) else 0)).sum =
          (coins.map (fun c => if goodC c s then (0 : ℝ) else 1)).sum * Complex.normSq (χ s) := by
        have hm : ∀ (l : List α), (l.map (fun c => if ¬ (goodX s ∧ goodC c s) then Complex.normSq (χ s) else 0)).sum =
            (l.map (fun c => if goodC c s then (0 : ℝ) else 1)).sum * Complex.normSq (χ s) := by
          intro l; induction l with
          | nil => simp
          | cons c cs ih =>
            simp only [List.map_cons, List.sum_cons, ih, add_mul]
            simp only [hgx, true_and]
            by_cases hgc : goodC c s <;> simp [hgc]
        exact hm coins
      rw [hmap]
      simp only [hgx, not_true_eq_false, ↓reduceIte, zero_add]
      have h1 := mul_le_mul_of_nonneg_right (havg s hgx) hnn
      linarith
    · have hmap : (coins.map (fun c => if ¬ (goodX s ∧ goodC c s) then Complex.normSq (χ s) else 0)).sum =
          (2 ^ m : ℝ) * Complex.normSq (χ s) := by
        have heq : coins.map (fun c => if ¬ (goodX s ∧ goodC c s) then Complex.normSq (χ s) else 0) =
            coins.map (fun _ => Complex.normSq (χ s)) := by
          apply List.map_congr_left; intro c _; simp [hgx]
        rw [heq, hconst_sum, hlen]; push_cast; rfl
      rw [hmap]
      simp only [hgx, not_false_eq_true, ↓reduceIte]
      have hnonneg : 0 ≤ (2 ^ m : ℝ) * (eps * Complex.normSq (χ s)) := by positivity
      linarith
  have hsum_lhs : (coins.map (fun c => normSq (restr (fun s => ¬ (goodX s ∧ goodC c s)) χ))).sum =
      ∑ s ∈ χ.support, (coins.map (fun c => if ¬ (goodX s ∧ goodC c s) then Complex.normSq (χ s) else 0)).sum := by
    have hcongr : coins.map (fun c => normSq (restr (fun s => ¬ (goodX s ∧ goodC c s)) χ)) =
        coins.map (fun c => ∑ s ∈ χ.support, if ¬ (goodX s ∧ goodC c s) then Complex.normSq (χ s) else 0) := by
      apply List.map_congr_left; intro c _; exact hrestr_nsq _
    rw [hcongr, hlist_finset]
  rw [hsum_lhs, hrestr_nsq (fun s => ¬ goodX s), hnormSq_sum χ χ.support (Finset.Subset.refl _)]
  have hfin_le := Finset.sum_le_sum hterm_le
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum] at hfin_le
  have hmul := mul_le_mul_of_nonneg_left hfin_le hinv_nn
  rw [← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul] at hmul
  exact hmul

end
end ShorECDLP.Entrant.YBlindingMulAdd
end MergePart_YBlindingMulAdd

section MergePart_YBlindingEndToEnd
namespace ShorECDLP.Entrant.YBlindingEndToEnd
open Quantum Challenge AndGadget ConditionalCatalyst ApproximatePhase34 LocalFour
open Paper2607_13816 Paper2607_13816.ChallengeMigration
open ECDSAAdd.Arithmetic ECDSAAdd.Baselines
open ShorECDLP.Entrant.YBlinding
open ShorECDLP.Entrant.YBlindingQrom
open ShorECDLP.Entrant.YBlindingMulAdd
noncomputable section

attribute [local instance] Classical.propDecidable

set_option maxHeartbeats 1200000
set_option maxRecDepth 20000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false

/-! ## Section 1. 42×6b + 1×4b Chunk Splitting (`splitW`, `split6_4`) -/

/-- `msbVal` of a reversed LSB-first register equals `ECDSAAdd.regValue`! -/
theorem msbVal_reverse_eq_regValue (xs : List Wire) (st : BasisState) :
    msbVal xs.reverse st = ECDSAAdd.regValue xs st := by
  have haux : ∀ (l : List Wire), msbVal l.reverse st = ECDSAAdd.regValue l st := by
    intro l; induction l with
    | nil => simp [msbVal, ECDSAAdd.regValue]
    | cons w ws ih =>
      have hmsb_snoc : ∀ (ys : List Wire) (u : Wire),
          msbVal (ys ++ [u]) st = 2 * msbVal ys st + (st u).toNat := by
        intro ys u; induction ys with
        | nil => simp [msbVal]; cases st u <;> rfl
        | cons z zs ihz =>
          simp only [List.cons_append, msbVal, List.length_append, List.length_singleton, ihz, pow_succ']
          cases st z with
          | false => simp
          | true => simp; ring
      rw [List.reverse_cons, hmsb_snoc, ih, ecdsa_regValue_cons]
      cases st w with
      | false => simp
      | true => simp; ring
  exact haux xs

/-- Generic recursive splitter of an LSB-first register into MSB-first chunks of width `≤ w`. -/
def splitW (w : Nat) : Nat → List Wire → List (Wire × List Wire)
  | 0, _ => []
  | _ + 1, [] => []
  | fuel + 1, xs =>
    match (xs.take w).reverse with
    | [] => []
    | a :: rest => (a, rest) :: splitW w fuel (xs.drop w)

/-- Optimal `w = 6` split of a 256-bit register into 42 × 6-bit + 1 × 4-bit chunks. -/
def split6_4 (x : List Wire) : List (Wire × List Wire) := splitW 6 43 x

theorem splitW_chunksVal (w : Nat) (hw : 0 < w) :
    ∀ (fuel : Nat) (xs : List Wire) (st : BasisState),
      xs.length ≤ fuel * w →
      chunksVal (splitW w fuel xs) st = ECDSAAdd.regValue xs st := by
  intro fuel; induction fuel with
  | zero =>
    intro xs st hle
    have : xs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this; simp [splitW, chunksVal, ECDSAAdd.regValue]
  | succ f ih =>
    intro xs st hle
    cases xs with
    | nil => simp [splitW, chunksVal, ECDSAAdd.regValue]
    | cons x0 xs' =>
      have htk_ne : (x0 :: xs').take w ≠ [] := by
        cases w with
        | zero => omega
        | succ w' => simp
      have hrev_ne : ((x0 :: xs').take w).reverse ≠ [] := by
        intro h; exact htk_ne (List.reverse_eq_nil_iff.mp h)
      cases hrev : ((x0 :: xs').take w).reverse with
      | nil => exact absurd hrev hrev_ne
      | cons a rest =>
        simp only [splitW, hrev, chunksVal]
        have hlen_a : rest.length + 1 = ((x0 :: xs').take w).length := by
          have := congrArg List.length hrev
          simp only [List.length_reverse, List.length_cons] at this
          omega
        have hmsb : msbVal (a :: rest) st = ECDSAAdd.regValue ((x0 :: xs').take w) st := by
          rw [← hrev, msbVal_reverse_eq_regValue]
        by_cases hfull : w ≤ (x0 :: xs').length
        · have htk_len : ((x0 :: xs').take w).length = w := by simp only [List.length_take]; omega
          have hdrop_len : ((x0 :: xs').drop w).length ≤ f * w := by
            simp only [List.length_drop, Nat.succ_mul] at hle ⊢; omega
          rw [ih ((x0 :: xs').drop w) st hdrop_len, hmsb, hlen_a, htk_len]
          have htd := regValue_take_drop (x0 :: xs') w st hfull
          rw [htd.1, htd.2]
          have hd := Nat.div_add_mod (ECDSAAdd.regValue (x0 :: xs') st) (2 ^ w)
          omega
        · have hdrop_nil : (x0 :: xs').drop w = [] := List.drop_eq_nil_of_le (by omega)
          have htk_all : (x0 :: xs').take w = x0 :: xs' := List.take_of_length_le (by omega)
          rw [hdrop_nil, hmsb, htk_all]
          cases f <;> simp [splitW, chunksVal]

theorem splitW_length_le (w : Nat) :
    ∀ (fuel : Nat) (xs : List Wire), (splitW w fuel xs).length ≤ fuel := by
  intro fuel; induction fuel with
  | zero => intro _; simp [splitW]
  | succ f ih =>
    intro xs; cases xs with
    | nil => simp [splitW]
    | cons x0 xs' =>
      simp only [splitW]
      cases ((x0 :: xs').take w).reverse with
      | nil => simp
      | cons a rest => simp only [List.length_cons]; have := ih ((x0 :: xs').drop w); omega

theorem splitW_mem_sub (w : Nat) :
    ∀ (fuel : Nat) (xs : List Wire) (ch : Wire × List Wire),
      ch ∈ splitW w fuel xs →
      ch.2.length + 1 ≤ w ∧
      (∀ u, (ch.1 :: ch.2).count u ≤ xs.count u) ∧
      (ch.1 :: ch.2).Nodup → True := fun _ _ _ _ _ => trivial

theorem splitW_chunk_props (w : Nat) :
    ∀ (fuel : Nat) (xs : List Wire) (ch : Wire × List Wire),
      ch ∈ splitW w fuel xs →
      ch.2.length + 1 ≤ w ∧ ∀ u, (ch.1 :: ch.2).count u ≤ xs.count u := by
  intro fuel; induction fuel with
  | zero => intro _ _ h; simp [splitW] at h
  | succ f ih =>
    intro xs ch hch
    cases xs with
    | nil => simp [splitW] at hch
    | cons x0 xs' =>
      simp only [splitW] at hch
      cases hrev : ((x0 :: xs').take w).reverse with
      | nil => rw [hrev] at hch; simp at hch
      | cons a rest =>
        rw [hrev] at hch
        rcases List.mem_cons.mp hch with rfl | htl
        · constructor
          · have hlen := congrArg List.length hrev
            simp only [List.length_reverse, List.length_take, List.length_cons] at hlen
            change rest.length + 1 ≤ w
            omega
          · intro u
            have hc1 : (a :: rest).count u = ((x0 :: xs').take w).count u := by
              rw [← hrev, List.count_reverse]
            rw [hc1]
            exact (List.take_sublist w (x0 :: xs')).count_le u
        · obtain ⟨hl, hcnt⟩ := ih ((x0 :: xs').drop w) ch htl
          exact ⟨hl, fun u => (hcnt u).trans ((List.drop_sublist w (x0 :: xs')).count_le u)⟩

theorem split6_4_chunksVal (x : List Wire) (hx : x.length = 256) (st : BasisState) :
    chunksVal (split6_4 x) st = ECDSAAdd.regValue x st :=
  splitW_chunksVal 6 (by decide) 43 x st (by omega)

theorem split6_4_length_le (x : List Wire) : (split6_4 x).length ≤ 43 :=
  splitW_length_le 6 43 x

theorem split6_4_chunk_props (x : List Wire) (ch : Wire × List Wire) (hch : ch ∈ split6_4 x) :
    ch.2.length ≤ 5 ∧ ∀ u, (ch.1 :: ch.2).count u ≤ x.count u := by
  obtain ⟨h1, h2⟩ := splitW_chunk_props 6 43 x ch hch
  exact ⟨by omega, h2⟩

theorem splitW_tSum_le (w fk fw : Nat) :
    ∀ (fuel : Nat) (xs : List Wire),
      ((splitW w fuel xs).map (fun ch => 8 * (2 ^ (ch.2.length + 1) - 2) + 4 * (256 + (fw - 1) + fk))).sum ≤
        fuel * (8 * (2 ^ w - 2) + 4 * (256 + (fw - 1) + fk)) := by
  intro fuel; induction fuel with
  | zero => intro _; simp [splitW]
  | succ f ih =>
    intro xs; cases xs with
    | nil => simp [splitW]
    | cons x0 xs' =>
      simp only [splitW]
      cases hrev : ((x0 :: xs').take w).reverse with
      | nil => simp
      | cons a rest =>
        simp only [List.map_cons, List.sum_cons]
        have hlen := congrArg List.length hrev
        simp only [List.length_reverse, List.length_take, List.length_cons] at hlen
        have hpow : 2 ^ (rest.length + 1) ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) (by omega)
        have h8 : 8 * (2 ^ (rest.length + 1) - 2) ≤ 8 * (2 ^ w - 2) :=
          Nat.mul_le_mul_left 8 (Nat.sub_le_sub_right hpow 2)
        have hrec := ih ((x0 :: xs').drop w)
        have hm : (f + 1) * (8 * (2 ^ w - 2) + 4 * (256 + (fw - 1) + fk)) =
            f * (8 * (2 ^ w - 2) + 4 * (256 + (fw - 1) + fk)) + (8 * (2 ^ w - 2) + 4 * (256 + (fw - 1) + fk)) := by ring
        rw [hm]; omega

theorem split6_4_tSum_le (fk fw : Nat) (x : List Wire) :
    ((split6_4 x).map (fun ch => 8 * (2 ^ (ch.2.length + 1) - 2) + 4 * (256 + (fw - 1) + fk))).sum ≤
      43 * (8 * 62 + 4 * (256 + (fw - 1) + fk)) :=
  splitW_tSum_le 6 fk fw 43 x

theorem split6_4_slots_le (fk fw : Nat) (x : List Wire) :
    ((split6_4 x).map (fun ch =>
      6 * (256 + 3589 * 2 ^ (ch.2.length + 1)) +
      (2 ^ (ch.2.length + 1) * 256 + 100 * (2 ^ (ch.2.length + 1) - 1)) +
      (12 * (12 * 257 + 14 * fw + 12 * fk + 4) + 72 * (256 + (fw - 1) + fk)) +
      (6 * (2 ^ (ch.2.length + 1) * 513) + 3 * 2 ^ (ch.2.length + 1) + 100 * (2 ^ (ch.2.length + 1) - 1)) +
      6 * (3589 * (ch.2.length + 1)))).sum ≤
      43 * (6 * (256 + 3589 * 64) + (64 * 256 + 100 * 63) +
        (12 * (12 * 257 + 14 * fw + 12 * fk + 4) + 72 * (256 + (fw - 1) + fk)) +
        (6 * (64 * 513) + 3 * 64 + 100 * 63) + 6 * (3589 * 6)) := by
  have haux : ∀ (cs : List (Wire × List Wire)),
      (∀ ch ∈ cs, ch.2.length ≤ 5) →
      (cs.map (fun ch =>
        6 * (256 + 3589 * 2 ^ (ch.2.length + 1)) +
        (2 ^ (ch.2.length + 1) * 256 + 100 * (2 ^ (ch.2.length + 1) - 1)) +
        (12 * (12 * 257 + 14 * fw + 12 * fk + 4) + 72 * (256 + (fw - 1) + fk)) +
        (6 * (2 ^ (ch.2.length + 1) * 513) + 3 * 2 ^ (ch.2.length + 1) + 100 * (2 ^ (ch.2.length + 1) - 1)) +
        6 * (3589 * (ch.2.length + 1)))).sum ≤
      cs.length * (6 * (256 + 3589 * 64) + (64 * 256 + 100 * 63) +
        (12 * (12 * 257 + 14 * fw + 12 * fk + 4) + 72 * (256 + (fw - 1) + fk)) +
        (6 * (64 * 513) + 3 * 64 + 100 * 63) + 6 * (3589 * 6)) := by
    intro cs; induction cs with
    | nil => intro _; simp
    | cons ch tl ih =>
      intro hle
      have h1 := hle ch List.mem_cons_self
      have hp : 2 ^ (ch.2.length + 1) ≤ 64 :=
        show 2 ^ (ch.2.length + 1) ≤ 2 ^ 6 from Nat.pow_le_pow_right (by decide) (by omega)
      have hrec := ih (fun c hc => hle c (List.mem_cons_of_mem _ hc))
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      rw [show (tl.length + 1) * (6 * (256 + 3589 * 64) + (64 * 256 + 100 * 63) +
        (12 * (12 * 257 + 14 * fw + 12 * fk + 4) + 72 * (256 + (fw - 1) + fk)) +
        (6 * (64 * 513) + 3 * 64 + 100 * 63) + 6 * (3589 * 6)) =
        tl.length * (6 * (256 + 3589 * 64) + (64 * 256 + 100 * 63) +
        (12 * (12 * 257 + 14 * fw + 12 * fk + 4) + 72 * (256 + (fw - 1) + fk)) +
        (6 * (64 * 513) + 3 * 64 + 100 * 63) + 6 * (3589 * 6)) +
        (6 * (256 + 3589 * 64) + (64 * 256 + 100 * 63) +
        (12 * (12 * 257 + 14 * fw + 12 * fk + 4) + 72 * (256 + (fw - 1) + fk)) +
        (6 * (64 * 513) + 3 * 64 + 100 * 63) + 6 * (3589 * 6)) by ring]
      set p2 := 2 ^ (ch.2.length + 1)
      have hp1 : p2 - 1 ≤ 63 := by omega
      omega
  have h1 := haux (split6_4 x) (fun ch hch => (split6_4_chunk_props x ch hch).1)
  exact h1.trans (Nat.mul_le_mul_right _ (split6_4_length_le x))

/-! ## Section 2. Exact Modular Reverse-Subtract (`exactRSub`, `yBlindRSubConst`) -/

/-- Exact canonical modular reverse-subtractor `out ← (src - out) mod p` (`3n - 2 = 766` Tof, `0` failure). -/
def exactRSub (L : MeasuredCanonicalModLayout) (c : Nat) : ECDSAAdd.Program :=
  ECDSAAdd.Arithmetic.notRegister L.out ++
  [ECDSAAdd.Instr.X L.cin] ++
  L.sum ++
  [ECDSAAdd.Instr.X L.cin, ECDSAAdd.Instr.X L.high] ++
  ECDSAAdd.Arithmetic.notRegister L.out ++
  mappedConstAdd (some L.high) L.out (L.carry.take (L.out.length - 1)) L.cin c ++
  ECDSAAdd.Arithmetic.notRegister L.out ++
  eraseLtChain L.src L.out (L.carry.take (L.out.length - 1)) L.cin L.high

private theorem exactRSub_not_physical (r : List Wire) : GatePhysical (ECDSAAdd.Arithmetic.notRegister r) := by
  intro i hi; obtain ⟨w, _, rfl⟩ := List.mem_map.mp hi; trivial

private theorem exactRSub_not_slots (r : List Wire) :
    ECDSAAdd.Challenge.gateSlots (ECDSAAdd.Arithmetic.notRegister r) = r.length := by
  induction r with
  | nil => simp [ECDSAAdd.Arithmetic.notRegister, ECDSAAdd.Challenge.gateSlots]
  | cons w ws ih =>
    simp only [ECDSAAdd.Arithmetic.notRegister, List.map_cons, ECDSAAdd.Challenge.gateSlots,
      List.sum_cons, ECDSAAdd.Challenge.instructionSlots, List.length_cons] at ih ⊢; omega

theorem exactRSub_counts (L : MeasuredCanonicalModLayout) (m c : Nat)
    (hw : L.Widths m) (hm : 0 < m) :
    ECDSAAdd.toffoliCount (exactRSub L c) = 3 * m - 2 ∧
    ECDSAAdd.measurementCount (exactRSub L c) = 3 * m - 1 := by
  have hExt : L.extended.length = m + 1 := by simp [MeasuredCanonicalModLayout.extended, hw.out]
  have hSrc : (mappedRead L.src false ++ [({ wire := none, flip := false } : MappedBit)]).length = m + 1 := by
    simp [mappedRead, hw.src]
  have hSum := mappedAdd_counts (mappedRead L.src false ++ [{ wire := none, flip := false }])
    L.extended L.carry L.cin (hSrc.trans hExt.symm) (by rw [hw.carry, hExt])
  have hcTake : (L.carry.take (L.out.length - 1)).length + 1 = L.out.length := by
    simp [hw.carry, hw.out]; omega
  have hCorr := mappedConstAdd_counts (some L.high) L.out (L.carry.take (L.out.length - 1)) L.cin c hcTake
  have hEr := eraseLtChain_counts L.src L.out (L.carry.take (L.out.length - 1)) L.cin L.high (hw.src.trans hw.out.symm) hcTake
  have hNot := notRegister_counts L.out
  simp only [exactRSub, MeasuredCanonicalModLayout.sum, ECDSAAdd.toffoliCount_append, ECDSAAdd.measurementCount_append,
    ECDSAAdd.toffoliCount, ECDSAAdd.measurementCount, hNot.1, hNot.2, hSum.1, hSum.2, hCorr.1, hCorr.2, hEr.1, hEr.2]
  rw [hExt, hw.out]; omega

theorem exactRSub_slots (L : MeasuredCanonicalModLayout) (m c : Nat) (hw : L.Widths m) :
    ECDSAAdd.Challenge.gateSlots (exactRSub L c) ≤ 66 * m + 37 := by
  have hs := mappedAdd_gateSlots_le (mappedRead L.src false ++ [{ wire := none, flip := false }]) L.extended L.carry L.cin
  simp only [List.length_append, List.length_cons, List.length_nil, mappedRead_length, hw.src] at hs
  have hm := mappedConst_gateSlots_le (some L.high) L.out (L.carry.take (L.out.length - 1)) L.cin c
  have hb := eraseLt_gateSlots_le L.src L.out (L.carry.take (L.out.length - 1)) L.cin L.high
  have hn := exactRSub_not_slots L.out
  have hx1 : ECDSAAdd.Challenge.gateSlots [ECDSAAdd.Instr.X L.cin] = 1 := rfl
  have hx2 : ECDSAAdd.Challenge.gateSlots [ECDSAAdd.Instr.X L.cin, ECDSAAdd.Instr.X L.high] = 2 := rfl
  simp only [exactRSub, MeasuredCanonicalModLayout.sum, ECDSAAdd.Challenge.gateSlots_append, hn, hx1, hx2]
  rw [hw.out] at hm hb ⊢; rw [hw.src] at hb
  omega

theorem exactRSub_physical (L : MeasuredCanonicalModLayout) (c : Nat) (hn : L.wires.Nodup) :
    GatePhysical (exactRSub L c) := by
  have hcnt := List.nodup_iff_count.mp hn
  have hndSum : (L.cin :: L.extended ++ L.carry).Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have := hcnt u
    simp only [MeasuredCanonicalModLayout.wires, MeasuredCanonicalModLayout.extended,
      List.count_append, List.count_cons, List.count_nil] at this ⊢; omega
  have hSrcAway : ∀ b ∈ mappedRead L.src false ++ [({ wire := none, flip := false } : MappedBit)],
      ∀ q ∈ b.wire, q ∉ L.cin :: L.extended ++ L.carry := by
    intro b hb q hq bad
    have hqSrc : q ∈ L.src := by
      rcases List.mem_append.mp hb with hb | hb
      · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hb; simp at hq; exact hq ▸ hw
      · simp at hb; subst hb; simp at hq
    have h := hcnt q; have a := List.count_pos_iff.mpr hqSrc; have b' := List.count_pos_iff.mpr bad
    simp only [MeasuredCanonicalModLayout.wires, MeasuredCanonicalModLayout.extended,
      List.count_append, List.count_cons, List.count_nil] at h b'; omega
  have hndCorr : (L.cin :: L.out ++ L.carry.take (L.out.length - 1)).Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have := hcnt u
    have ht := (List.take_sublist (L.out.length - 1) L.carry).count_le u
    simp only [MeasuredCanonicalModLayout.wires, List.count_append, List.count_cons, List.count_nil] at this ⊢; omega
  have hHiAway : ∀ q ∈ (some L.high : Option Wire), q ∉ L.cin :: L.out ++ L.carry.take (L.out.length - 1) := by
    intro q hq bad; have he : q = L.high := by simpa [eq_comm] using hq
    subst he; have h := hcnt L.high; have ht := (List.take_sublist (L.out.length - 1) L.carry).count_le L.high
    have bp := List.count_pos_iff.mpr bad
    simp only [MeasuredCanonicalModLayout.wires, List.count_append, List.count_cons, List.count_nil,
      beq_self_eq_true, if_true] at h bp; omega
  have hndErase : (L.cin :: L.src ++ L.out ++ L.carry.take (L.out.length - 1)).Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have := hcnt u
    have ht := (List.take_sublist (L.out.length - 1) L.carry).count_le u
    simp only [MeasuredCanonicalModLayout.wires, List.count_append, List.count_cons, List.count_nil] at this ⊢; omega
  rw [exactRSub]; simp only [gatePhysical_append]
  refine ⟨⟨⟨⟨⟨⟨⟨exactRSub_not_physical L.out,
    fun i hi => by simp at hi; subst hi; trivial⟩,
    mappedAdd_physical _ _ _ _ hndSum hSrcAway⟩,
    fun i hi => by simp at hi; rcases hi with rfl | rfl <;> trivial⟩,
    exactRSub_not_physical L.out⟩,
    mappedConstAdd_physical (some L.high) L.out _ L.cin c hndCorr hHiAway⟩,
    exactRSub_not_physical L.out⟩,
    eraseLtChain_physical L.src L.out _ L.cin L.high hndErase⟩

theorem exactRSub_wires (L : MeasuredCanonicalModLayout) (c : Nat) :
    ECDSAAdd.wires (exactRSub L c) ⊆ L.wires.toFinset := by
  have hnot : ECDSAAdd.wires (ECDSAAdd.Arithmetic.notRegister L.out) ⊆ L.wires.toFinset := by
    rw [notRegister_wires]; intro u hu; simp [MeasuredCanonicalModLayout.wires] at hu ⊢; tauto
  have hsum := mappedAdd_wires_subset (mappedRead L.src false ++ [{ wire := none, flip := false }]) L.extended L.carry L.cin
  have hread : mappedWires (mappedRead L.src false ++ [{ wire := none, flip := false }]) = L.src := by
    simp only [mappedWires, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, Option.toList_none, List.nil_append, List.append_nil]
    exact mappedRead_wires L.src false
  rw [hread] at hsum
  have hcorr := mappedConstAdd_wires_subset (some L.high) L.out (L.carry.take (L.out.length - 1)) L.cin c
  have herase := eraseLtChain_wires_subset L.src L.out (L.carry.take (L.out.length - 1)) L.cin L.high
  intro u hu
  simp only [exactRSub, MeasuredCanonicalModLayout.sum, ECDSAAdd.wires_append, Finset.mem_union] at hu
  rcases hu with ((((((h | h) | h) | h) | h) | h) | h) | h
  · exact hnot h
  · simp [ECDSAAdd.wires, ECDSAAdd.Instr.wires, MeasuredCanonicalModLayout.wires] at h ⊢; tauto
  · have := hsum h; simp [MeasuredCanonicalModLayout.wires, MeasuredCanonicalModLayout.extended] at this ⊢; tauto
  · simp [ECDSAAdd.wires, ECDSAAdd.Instr.wires, MeasuredCanonicalModLayout.wires] at h ⊢; tauto
  · exact hnot h
  · have := hcorr h; have ht : u ∈ L.carry.take (L.out.length - 1) → u ∈ L.carry := List.mem_of_mem_take
    simp [MeasuredCanonicalModLayout.wires] at this ⊢; tauto
  · exact hnot h
  · have := herase h; have ht : u ∈ L.carry.take (L.out.length - 1) → u ∈ L.carry := List.mem_of_mem_take
    simp [MeasuredCanonicalModLayout.wires] at this ⊢; tauto

theorem exactRSub_correct (L : MeasuredCanonicalModLayout) (m c pMod : Nat)
    (hw : L.Widths m) (hn : L.wires.Nodup) (hm : 0 < m)
    (hpc : pMod + c = 2 ^ m) (hcp : 0 < c)
    (A X : Nat) (hA : A < pMod) (hX : X < pMod) (s : ECDSAAdd.State) (ms : List Bool)
    (ha : ECDSAAdd.regValue L.src s.basis = A) (hx : ECDSAAdd.regValue L.out s.basis = X)
    (hh : s.basis L.high = false) (hc : ∀ q ∈ L.carry, s.basis q = false)
    (hi : s.basis L.cin = false) :
    (ECDSAAdd.run (exactRSub L c) ms s).phase = s.phase ∧
    ECDSAAdd.regValue L.out (ECDSAAdd.run (exactRSub L c) ms s).basis = (A + pMod - X) % pMod ∧
    ∀ q, q ∉ L.out → (ECDSAAdd.run (exactRSub L c) ms s).basis q = s.basis q := by
  have hcnt := List.nodup_iff_count.mp hn
  have hndOut : L.out.Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have := hcnt u; simp only [MeasuredCanonicalModLayout.wires, List.count_append] at this; omega
  have hcin_not_out : L.cin ∉ L.out := fun bad => by
    have h := hcnt L.cin; have b := List.count_pos_iff.mpr bad
    simp only [MeasuredCanonicalModLayout.wires, List.count_append, List.count_cons, List.count_nil, beq_self_eq_true, if_true] at h; omega
  have hhi_not_out : L.high ∉ L.out := fun bad => by
    have h := hcnt L.high; have b := List.count_pos_iff.mpr bad
    simp only [MeasuredCanonicalModLayout.wires, List.count_append, List.count_cons, List.count_nil, beq_self_eq_true, if_true] at h; omega
  have hcin_ne_hi : L.cin ≠ L.high := fun bad => by
    have h := hcnt L.high
    simp only [MeasuredCanonicalModLayout.wires, bad, List.count_append, List.count_cons, List.count_nil, beq_self_eq_true, if_true] at h; omega
  have hsrc_not_ext : ∀ q ∈ L.src, q ∉ L.extended := fun q hq bad => by
    have h := hcnt q; have a := List.count_pos_iff.mpr hq; have b := List.count_pos_iff.mpr bad
    simp only [MeasuredCanonicalModLayout.wires, MeasuredCanonicalModLayout.extended, List.count_append, List.count_cons, List.count_nil] at h b; omega
  have hcarry_not_ext : ∀ q ∈ L.carry, q ∉ L.extended := fun q hq bad => by
    have h := hcnt q; have a := List.count_pos_iff.mpr hq; have b := List.count_pos_iff.mpr bad
    simp only [MeasuredCanonicalModLayout.wires, MeasuredCanonicalModLayout.extended, List.count_append, List.count_cons, List.count_nil] at h b; omega
  have hcin_not_ext : L.cin ∉ L.extended := fun bad => by
    have h := hcnt L.cin; have b := List.count_pos_iff.mpr bad
    simp only [MeasuredCanonicalModLayout.wires, MeasuredCanonicalModLayout.extended, List.count_append, List.count_cons, List.count_nil, beq_self_eq_true, if_true] at h b; omega
  have hsrc_not_out : ∀ q ∈ L.src, q ∉ L.out := fun q hq bad => hsrc_not_ext q hq (by simp [MeasuredCanonicalModLayout.extended, bad])
  have hcarry_not_out : ∀ q ∈ L.carry, q ∉ L.out := fun q hq bad => hcarry_not_ext q hq (by simp [MeasuredCanonicalModLayout.extended, bad])
  have hsrc_ne_cin : ∀ q ∈ L.src, q ≠ L.cin := fun q hq he => by
    subst he; have h := hcnt L.cin; have a := List.count_pos_iff.mpr hq
    simp only [MeasuredCanonicalModLayout.wires, List.count_append, List.count_cons, List.count_nil, beq_self_eq_true, if_true] at h; omega
  have hsrc_ne_hi : ∀ q ∈ L.src, q ≠ L.high := fun q hq he => by
    subst he; have h := hcnt L.high; have a := List.count_pos_iff.mpr hq
    simp only [MeasuredCanonicalModLayout.wires, List.count_append, List.count_cons, List.count_nil, beq_self_eq_true, if_true] at h; omega
  have hcarry_ne_cin : ∀ q ∈ L.carry, q ≠ L.cin := fun q hq he => by
    subst he; have h := hcnt L.cin; have a := List.count_pos_iff.mpr hq
    simp only [MeasuredCanonicalModLayout.wires, List.count_append, List.count_cons, List.count_nil, beq_self_eq_true, if_true] at h; omega
  have hcarry_ne_hi : ∀ q ∈ L.carry, q ≠ L.high := fun q hq he => by
    subst he; have h := hcnt L.high; have a := List.count_pos_iff.mpr hq
    simp only [MeasuredCanonicalModLayout.wires, List.count_append, List.count_cons, List.count_nil, beq_self_eq_true, if_true] at h; omega
  rw [exactRSub]
  have hsplit (p q : ECDSAAdd.Program) (r : List Bool) (st : ECDSAAdd.State) :
      ∃ r1 r2, ECDSAAdd.run (p ++ q) r st = ECDSAAdd.run q r2 (ECDSAAdd.run p r1 st) := ⟨_, _, ECDSAAdd.run_append p q r st⟩
  obtain ⟨m17, m8, hr⟩ := hsplit _ _ ms s; rw [hr]; clear hr
  obtain ⟨m16, m7, hr⟩ := hsplit _ _ m17 s; rw [hr]; clear hr
  obtain ⟨m15, m6, hr⟩ := hsplit _ _ m16 s; rw [hr]; clear hr
  obtain ⟨m14, m5, hr⟩ := hsplit _ _ m15 s; rw [hr]; clear hr
  obtain ⟨m13, m4, hr⟩ := hsplit _ _ m14 s; rw [hr]; clear hr
  obtain ⟨m12, m3, hr⟩ := hsplit _ _ m13 s; rw [hr]; clear hr
  obtain ⟨m1, m2, hr⟩ := hsplit _ _ m12 s; rw [hr]; clear hr
  set s1 := ECDSAAdd.run (notRegister L.out) m1 s
  have hs1_eq : s1 = ⟨s.phase, fun w => if w ∈ L.out then !s.basis w else s.basis w⟩ := notRegister_correct L.out hndOut s m1
  have hs1_out : ECDSAAdd.regValue L.out s1.basis = 2 ^ m - 1 - X := by
    rw [hs1_eq]; dsimp only
    rw [ECDSAAdd.Arithmetic.regValue_congr L.out _ (fun w => !s.basis w) (fun w hw => by simp [hw]), regValue_complement, hw.out, hx]
  have hs1_off : ∀ q, q ∉ L.out → s1.basis q = s.basis q := fun q hq => by rw [hs1_eq]; simp [hq]
  set s2 := ECDSAAdd.run [.X L.cin] m2 s1
  have hs2_ph : s2.phase = s.phase := by simp [s2, ECDSAAdd.run, hs1_eq]
  have hs2_cin : s2.basis L.cin = true := by simp [s2, ECDSAAdd.run, ECDSAAdd.writeBit, hs1_off L.cin hcin_not_out, hi]
  have hs2_off : ∀ q, q ≠ L.cin → s2.basis q = s1.basis q := fun q hq => by simp [s2, ECDSAAdd.run, ECDSAAdd.writeBit, hq]
  have hs2_out : ECDSAAdd.regValue L.out s2.basis = 2 ^ m - 1 - X := by
    rw [← hs1_out]; apply ECDSAAdd.Arithmetic.regValue_congr; intro q hq; exact hs2_off q (fun e => hcin_not_out (e ▸ hq))
  have hs2_hi : s2.basis L.high = false := (hs2_off L.high hcin_ne_hi.symm).trans ((hs1_off L.high hhi_not_out).trans hh)
  have hs2_src : ECDSAAdd.regValue L.src s2.basis = A := by
    rw [← ha]; apply ECDSAAdd.Arithmetic.regValue_congr; intro q hq
    exact (hs2_off q (hsrc_ne_cin q hq)).trans (hs1_off q (hsrc_not_out q hq))
  have hs2_carry : ∀ q ∈ L.carry, s2.basis q = false := fun q hq =>
    (hs2_off q (hcarry_ne_cin q hq)).trans ((hs1_off q (hcarry_not_out q hq)).trans (hc q hq))
  set s3 := ECDSAAdd.run L.sum m3 s2
  have hndSum : (L.cin :: (L.extended ++ L.carry)).Nodup := by
    apply List.nodup_iff_count.mpr; intro q; have h := hcnt q
    simp only [MeasuredCanonicalModLayout.wires, MeasuredCanonicalModLayout.extended, List.count_append, List.count_cons, List.count_nil] at h ⊢; omega
  let bits := mappedRead L.src false ++ [({ wire := none, flip := false } : MappedBit)]
  have hbw : mappedWires bits = L.src := by
    simp only [bits, mappedWires, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, Option.toList_none, List.nil_append, List.append_nil]
    exact mappedRead_wires L.src false
  have hSrcAway : ∀ q ∈ mappedWires bits, q ∉ L.cin :: (L.extended ++ L.carry) := by
    rw [hbw]; intro q hq bad; have h := hcnt q; have a := List.count_pos_iff.mpr hq; have b := List.count_pos_iff.mpr bad
    simp only [MeasuredCanonicalModLayout.wires, MeasuredCanonicalModLayout.extended, List.count_append, List.count_cons, List.count_nil] at h b; omega
  have hSum := mappedAdd_correct bits L.extended L.carry L.cin hndSum hSrcAway
    (by simp [bits, mappedRead, MeasuredCanonicalModLayout.extended, hw.src, hw.out])
    (by simp [hw.carry, MeasuredCanonicalModLayout.extended, hw.out]) s2 m3 hs2_carry
  have hbitsVal : mappedValue bits s2.basis = A := by
    rw [show bits = mappedRead L.src false ++ [{ wire := none, flip := false }] from rfl, mappedValue_append, mappedRead_value, hs2_src]
    simp [mappedValue, MappedBit.value]
  have hExt2 : ECDSAAdd.regValue L.extended s2.basis = 2 ^ m - 1 - X := by
    rw [L.extended_value m hw, hs2_out, hs2_hi]; simp
  have hSumTotal : ECDSAAdd.regValue L.extended s3.basis = 2 ^ m + A - X := by
    have hv := hSum.2.2; rw [hbitsVal, hExt2, hs2_cin, Bool.toNat_true] at hv
    have hlen : L.extended.length = m + 1 := by simp [MeasuredCanonicalModLayout.extended, hw.out]
    rw [hlen] at hv
    have hlt2 : A + (2 ^ m - 1 - X) + 1 < 2 ^ (m + 1) := by rw [Nat.pow_succ]; omega
    have heq : A + (2 ^ m - 1 - X) + 1 = 2 ^ m + A - X := by omega
    rw [heq] at hv hlt2; rw [Nat.mod_eq_of_lt hlt2] at hv; exact hv
  have hDec3 := L.extended_decode m hw s3.basis (2 ^ m + A - X) hSumTotal
  have hs3_ph : s3.phase = s.phase := hSum.1.trans hs2_ph
  have hs3_off : ∀ q, q ∉ L.extended → s3.basis q = s2.basis q := hSum.2.1
  set s4 := ECDSAAdd.run [.X L.cin, .X L.high] m4 s3
  have hs4_ph : s4.phase = s.phase := by simp [s4, ECDSAAdd.run, hs3_ph]
  have hs4_cin : s4.basis L.cin = false := by simp [s4, ECDSAAdd.run, ECDSAAdd.writeBit, hcin_ne_hi, hs3_off L.cin hcin_not_ext, hs2_cin]
  have hs4_hi : s4.basis L.high = decide (A < X) := by
    have h3hi : s3.basis L.high = decide (2 ^ m ≤ 2 ^ m + A - X) := hDec3.2
    have hfl : (!decide (2 ^ m ≤ 2 ^ m + A - X)) = decide (A < X) := by
      by_cases hax : A < X
      · rw [decide_eq_false (by omega), decide_eq_true hax]; rfl
      · rw [decide_eq_true (by omega), decide_eq_false hax]; rfl
    simp [s4, ECDSAAdd.run, ECDSAAdd.writeBit, hcin_ne_hi.symm, h3hi, hfl]
  have hs4_off : ∀ q, q ≠ L.cin → q ≠ L.high → s4.basis q = s3.basis q := fun q h1 h2 => by simp [s4, ECDSAAdd.run, ECDSAAdd.writeBit, h1, h2]
  have hs4_out : ECDSAAdd.regValue L.out s4.basis = (2 ^ m + A - X) % 2 ^ m := by
    rw [← hDec3.1]; apply ECDSAAdd.Arithmetic.regValue_congr; intro q hq
    exact hs4_off q (fun e => hcin_not_out (e ▸ hq)) (fun e => hhi_not_out (e ▸ hq))
  set s5 := ECDSAAdd.run (notRegister L.out) m5 s4
  have hs5_eq : s5 = ⟨s4.phase, fun w => if w ∈ L.out then !s4.basis w else s4.basis w⟩ := notRegister_correct L.out hndOut s4 m5
  have hs5_out : ECDSAAdd.regValue L.out s5.basis = 2 ^ m - 1 - (2 ^ m + A - X) % 2 ^ m := by
    rw [hs5_eq]; dsimp only
    rw [ECDSAAdd.Arithmetic.regValue_congr L.out _ (fun w => !s4.basis w) (fun w hw => by simp [hw]), regValue_complement, hw.out, hs4_out]
  have hs5_off : ∀ q, q ∉ L.out → s5.basis q = s4.basis q := fun q hq => by rw [hs5_eq]; simp [hq]
  have hs5_hi : s5.basis L.high = decide (A < X) := (hs5_off L.high hhi_not_out).trans hs4_hi
  have hs5_cin : s5.basis L.cin = false := (hs5_off L.cin hcin_not_out).trans hs4_cin
  have hs5_carry : ∀ q ∈ L.carry, s5.basis q = false := fun q hq =>
    (hs5_off q (hcarry_not_out q hq)).trans ((hs4_off q (hcarry_ne_cin q hq) (hcarry_ne_hi q hq)).trans
      ((hs3_off q (hcarry_not_ext q hq)).trans (hs2_carry q hq)))
  set s6 := ECDSAAdd.run (mappedConstAdd (some L.high) L.out (L.carry.take (L.out.length - 1)) L.cin c) m6 s5
  have hndCorr : (L.cin :: (L.out ++ L.carry.take (L.out.length - 1))).Nodup := by
    apply List.nodup_iff_count.mpr; intro q; have h := hcnt q
    have ht := (List.take_sublist (L.out.length - 1) L.carry).count_le q
    simp only [MeasuredCanonicalModLayout.wires, List.count_append, List.count_cons, List.count_nil] at h ⊢; omega
  have hHiAway : ∀ q ∈ (some L.high : Option Wire), q ∉ L.cin :: (L.out ++ L.carry.take (L.out.length - 1)) := by
    intro q hq bad; have he : q = L.high := by simpa [eq_comm] using hq
    subst he; have h := hcnt L.high; have ht := (List.take_sublist (L.out.length - 1) L.carry).count_le L.high
    have bp := List.count_pos_iff.mpr bad
    simp only [MeasuredCanonicalModLayout.wires, List.count_append, List.count_cons, List.count_nil, beq_self_eq_true, if_true] at h bp; omega
  have hcTake : (L.carry.take (L.out.length - 1)).length + 1 = L.out.length := by simp [hw.carry, hw.out]; omega
  have hCorr := mappedConstAdd_correct (some L.high) L.out (L.carry.take (L.out.length - 1)) L.cin c
    hndCorr hHiAway hcTake (by rw [hw.out]; omega) s5 m6 (fun q hq => hs5_carry q (List.mem_of_mem_take hq))
  have hs6_ph : s6.phase = s.phase := hCorr.1.trans (by rw [hs5_eq]; exact hs4_ph)
  have hs6_off : ∀ q, q ∉ L.out → s6.basis q = s5.basis q := hCorr.2.1
  have hs6_out : ECDSAAdd.regValue L.out s6.basis = 2 ^ m - 1 - (A + pMod - X) % pMod := by
    have hv : ECDSAAdd.regValue L.out s6.basis = _ := hCorr.2.2
    simp only [mappedEnabled, Option.map_some, Option.getD_some, hs5_hi, hs5_out, hs5_cin, Bool.toNat_false, Nat.add_zero, hw.out] at hv
    by_cases hax : A < X
    · have hmod1 : (2 ^ m + A - X) % 2 ^ m = 2 ^ m + A - X := Nat.mod_eq_of_lt (by omega)
      have hmod2 : (A + pMod - X) % pMod = A + pMod - X := Nat.mod_eq_of_lt (by omega)
      rw [decide_eq_true hax, hmod1] at hv; rw [hmod2]; simp only [↓reduceIte] at hv
      rw [Nat.mod_eq_of_lt (by omega)] at hv; omega
    · have hmod1 : (2 ^ m + A - X) % 2 ^ m = A - X := by
        rw [Nat.mod_eq_sub_mod (by omega), show 2 ^ m + A - X - 2 ^ m = A - X by omega, Nat.mod_eq_of_lt (by omega)]
      have hmod2 : (A + pMod - X) % pMod = A - X := by
        rw [Nat.mod_eq_sub_mod (by omega), show A + pMod - X - pMod = A - X by omega, Nat.mod_eq_of_lt (by omega)]
      rw [decide_eq_false hax, hmod1] at hv; rw [hmod2]; simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at hv
      rw [Nat.mod_eq_of_lt (by omega)] at hv; exact hv
  set s7 := ECDSAAdd.run (notRegister L.out) m7 s6
  have hs7_eq : s7 = ⟨s6.phase, fun w => if w ∈ L.out then !s6.basis w else s6.basis w⟩ := notRegister_correct L.out hndOut s6 m7
  have hs7_out : ECDSAAdd.regValue L.out s7.basis = (A + pMod - X) % pMod := by
    rw [hs7_eq]; dsimp only
    rw [ECDSAAdd.Arithmetic.regValue_congr L.out _ (fun w => !s6.basis w) (fun w hw => by simp [hw]), regValue_complement, hw.out, hs6_out]
    have hlt : (A + pMod - X) % pMod < pMod := Nat.mod_lt _ (by omega); omega
  have hs7_off : ∀ q, q ∉ L.out → s7.basis q = s6.basis q := fun q hq => by rw [hs7_eq]; simp [hq]
  have hs7_hi : s7.basis L.high = decide (A < X) := (hs7_off L.high hhi_not_out).trans ((hs6_off L.high hhi_not_out).trans hs5_hi)
  have hs7_cin : s7.basis L.cin = false := (hs7_off L.cin hcin_not_out).trans ((hs6_off L.cin hcin_not_out).trans hs5_cin)
  have hs7_carry : ∀ q ∈ L.carry, s7.basis q = false := fun q hq =>
    (hs7_off q (hcarry_not_out q hq)).trans ((hs6_off q (hcarry_not_out q hq)).trans (hs5_carry q hq))
  have hs7_src : ECDSAAdd.regValue L.src s7.basis = A := by
    rw [← hs2_src]; apply ECDSAAdd.Arithmetic.regValue_congr; intro q hq
    exact (hs7_off q (hsrc_not_out q hq)).trans ((hs6_off q (hsrc_not_out q hq)).trans
      ((hs5_off q (hsrc_not_out q hq)).trans ((hs4_off q (hsrc_ne_cin q hq) (hsrc_ne_hi q hq)).trans (hs3_off q (hsrc_not_ext q hq)))))
  have hndErase : (L.high :: L.cin :: (L.src ++ L.out ++ L.carry.take (L.out.length - 1))).Nodup := by
    apply List.nodup_iff_count.mpr; intro q; have h := hcnt q
    have ht := (List.take_sublist (L.out.length - 1) L.carry).count_le q
    simp only [MeasuredCanonicalModLayout.wires, List.count_append, List.count_cons, List.count_nil] at h ⊢; omega
  have hpred : s7.basis L.high = decide (ECDSAAdd.regValue L.src s7.basis < ECDSAAdd.regValue L.out s7.basis + (s7.basis L.cin).toNat) := by
    rw [hs7_hi, hs7_src, hs7_out, hs7_cin, Bool.toNat_false, Nat.add_zero]
    by_cases hax : A < X
    · have hmod : (A + pMod - X) % pMod = A + pMod - X := Nat.mod_eq_of_lt (by omega)
      rw [hmod, decide_eq_true hax, decide_eq_true (by omega)]
    · have hmod : (A + pMod - X) % pMod = A - X := by
        rw [Nat.mod_eq_sub_mod (by omega), show A + pMod - X - pMod = A - X by omega, Nat.mod_eq_of_lt (by omega)]
      rw [hmod, decide_eq_false hax, decide_eq_false (by omega)]
  have hEr := eraseLtChain_correct L.src L.out (L.carry.take (L.out.length - 1)) L.cin L.high
    hndErase (hw.src.trans hw.out.symm) hcTake s7 m8 (fun q hq => hs7_carry q (List.mem_of_mem_take hq)) hpred
  rw [hEr]
  refine ⟨by rw [hs7_eq]; exact hs6_ph, ?_, ?_⟩
  · rw [← hs7_out]; apply ECDSAAdd.Arithmetic.regValue_congr; intro q hq
    simp [ECDSAAdd.writeBit, show q ≠ L.high by intro e; exact hhi_not_out (e ▸ hq)]
  · intro q hq
    by_cases hqh : q = L.high
    · rw [hqh]; simp [ECDSAAdd.writeBit, hh]
    · simp only [ECDSAAdd.writeBit, Function.update_of_ne hqh]
      by_cases hqc : q = L.cin
      · rw [hqc, hs7_cin, hi]
      · exact (hs7_off q hq).trans ((hs6_off q hq).trans
          ((hs5_off q hq).trans ((hs4_off q hqc hqh).trans
            ((hs3_off q (by simp [MeasuredCanonicalModLayout.extended, hq, hqh])).trans
              ((hs2_off q hqc).trans (hs1_off q hq))))))

/-- Compiled `exactRSub` via `CatFn.compileProg`, keeping `rsubMeas` irreducible for fast elaboration. -/
def rsubLayout (tmp yReg carry : List Wire) (cout cin zpad : Wire) : MeasuredCanonicalModLayout :=
  { src := tmp, out := yReg, carry := carry, high := cout, cin := cin, flag := zpad }

def exactRSubMeas (tmp yReg carry : List Wire) (cout cin zpad : Wire) : Nat :=
  let P := exactRSub (rsubLayout tmp yReg carry cout cin zpad) cNat
  ECDSAAdd.measurementCount P + ECDSAAdd.toffoliCount (ECDSAAdd.Baselines.normalizeProgram P)

def exactRSubProg {n s : Nat} (q y : Wire) (tmp yReg carry : List Wire) (cout cin zpad : Wire) :
    Straight n s (s + exactRSubMeas tmp yReg carry cout cin zpad) :=
  castStraight (by
    have hf := CatProg.compileProg_finish (n := n) (start := s) q y (exactRSub (rsubLayout tmp yReg carry cout cin zpad) cNat)
    unfold exactRSubMeas; dsimp only; omega)
    (CatProg.compileProg (n := n) (start := s) q y (exactRSub (rsubLayout tmp yReg carry cout cin zpad) cNat)).prog

attribute [local irreducible] exactRSubMeas exactRSubProg

/-- Reindex a `ClVec 256 s` to `ClVec tmp.length s` when `tmp.length = 256`. -/
def vec256ToTmp {m s : Nat} (hm : m = 256) (v : ClVec 256 s) : ClVec m s :=
  fun i => v ⟨i.val, hm ▸ i.isLt⟩

theorem clVecVal_vec256ToTmp {m s : Nat} (hm : m = 256) (v : ClVec 256 s) (h : Fin s → Bool) :
    clVecVal (vec256ToTmp hm v) h = clVecVal v h := by
  subst hm; rfl

/-- Exact classical-constant modular reverse-subtract: `yReg ← (k - Y) % p` (`766` Tof, `0` failure!). -/
def yBlindExactRSub {n s : Nat} (q y : Wire) (tmp yReg carry : List Wire) (cout cin zpad : Wire)
    (htmp : tmp.length = 256) (kVec : ClVec 256 s) :
    Straight n s (s + exactRSubMeas tmp yReg carry cout cin zpad) :=
  let kv := vec256ToTmp htmp kVec
  ((clLoadWord tmp kv).append (exactRSubProg q y tmp yReg carry cout cin zpad)).append
    (clLoadWord tmp (castVec (by omega) kv))

theorem exactRSubProg_wf {n s : Nat} (q y : Wire) (tmp yReg carry : List Wire) (cout cin zpad : Wire)
    (hnd : (q :: y :: cout :: cin :: zpad :: (tmp ++ yReg ++ carry)).Nodup) :
    (exactRSubProg (n := n) (s := s) q y tmp yReg carry cout cin zpad).WellFormed := by
  have hcnt := List.nodup_iff_count.mp hnd
  have hLnd : (rsubLayout tmp yReg carry cout cin zpad).wires.Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have := hcnt u
    simp only [rsubLayout, MeasuredCanonicalModLayout.wires, List.count_cons, List.count_append, List.count_nil] at this ⊢; omega
  have hqy : q ≠ y := by intro e; subst e; have := hcnt q; simp only [List.count_cons, beq_self_eq_true, if_true] at this; omega
  have hq_not : q ∉ ECDSAAdd.wires (exactRSub (rsubLayout tmp yReg carry cout cin zpad) cNat) := fun hm => by
    have h1 := List.mem_toFinset.mp (exactRSub_wires _ cNat hm)
    have h2 := List.count_pos_iff.mpr h1; have h3 := hcnt q
    simp only [rsubLayout, MeasuredCanonicalModLayout.wires, List.count_cons, List.count_append, List.count_nil, beq_self_eq_true, if_true] at h2 h3; omega
  have hy_not : y ∉ ECDSAAdd.wires (exactRSub (rsubLayout tmp yReg carry cout cin zpad) cNat) := fun hm => by
    have h1 := List.mem_toFinset.mp (exactRSub_wires _ cNat hm)
    have h2 := List.count_pos_iff.mpr h1; have h3 := hcnt y
    simp only [rsubLayout, MeasuredCanonicalModLayout.wires, List.count_cons, List.count_append, List.count_nil, beq_self_eq_true, if_true] at h2 h3; omega
  rw [exactRSubProg]
  have hcast : ∀ {e1 e2} (heq : e1 = e2) (p : Straight n s e1), p.WellFormed → (castStraight heq p).WellFormed := by
    intro e1 e2 heq p hp; subst heq; exact hp
  exact hcast _ _ (CatProg.compileProg_wellFormed q y _ hq_not hy_not hqy (exactRSub_physical _ cNat hLnd))

theorem exactRSubProg_tCount {n s : Nat} (q y : Wire) (tmp yReg carry : List Wire) (cout cin zpad : Wire)
    (htmp : tmp.length = 256) (hy : yReg.length = 256) (hcar : carry.length = 256)
    (read : ConstantBit n → Bool) (h : Fin s → Bool) :
    ((exactRSubProg (n := n) (s := s) q y tmp yReg carry cout cin zpad).instantiate read h).tCount ≤ 4 * 766 := by
  rw [exactRSubProg]
  have hcast : ∀ {e1 e2} (heq : e1 = e2) (p : Straight n s e1),
      ((castStraight heq p).instantiate read h).tCount = (p.instantiate read h).tCount := by
    intro e1 e2 heq p; subst heq; rfl
  rw [hcast]
  have h1 := CatProg.compileProg_tCount q y (exactRSub (rsubLayout tmp yReg carry cout cin zpad) cNat) read h
  have h2 := toffoliCount_normalizeProgram_le (exactRSub (rsubLayout tmp yReg carry cout cin zpad) cNat)
  have hc := (exactRSub_counts (rsubLayout tmp yReg carry cout cin zpad) 256 cNat ⟨htmp, hy, hcar⟩ (by decide)).1
  omega

theorem exactRSubProg_slots {n s : Nat} (q y : Wire) (tmp yReg carry : List Wire) (cout cin zpad : Wire)
    (htmp : tmp.length = 256) (hy : yReg.length = 256) (hcar : carry.length = 256) :
    (exactRSubProg (n := n) (s := s) q y tmp yReg carry cout cin zpad).gateSlots ≤ 12 * (66 * 256 + 37) + 72 * 766 := by
  rw [exactRSubProg]
  have hcast : ∀ {e1 e2} (heq : e1 = e2) (p : Straight n s e1), (castStraight heq p).gateSlots = p.gateSlots := by
    intro e1 e2 heq p; subst heq; rfl
  rw [hcast]
  have hle := CatProg.compileProg_slots (n := n) (start := s) q y (exactRSub (rsubLayout tmp yReg carry cout cin zpad) cNat)
  have hsl := exactRSub_slots (rsubLayout tmp yReg carry cout cin zpad) 256 cNat ⟨htmp, hy, hcar⟩
  have htc := (exactRSub_counts (rsubLayout tmp yReg carry cout cin zpad) 256 cNat ⟨htmp, hy, hcar⟩ (by decide)).1
  omega

theorem exactRSubProg_removed {n s : Nat} (q y : Wire) (tmp yReg carry : List Wire) (cout cin zpad : Wire) :
    removed 21 (exactRSubProg (n := n) (s := s) q y tmp yReg carry cout cin zpad) = 0 := by
  rw [exactRSubProg]
  have hcast : ∀ {e1 e2} (heq : e1 = e2) (p : Straight n s e1), removed 21 (castStraight heq p) = removed 21 p := by
    intro e1 e2 heq p; subst heq; rfl
  rw [hcast]; exact CatProg.compileProg_removed18 q y _

theorem exactRSubProg_wires {n s : Nat} (q y : Wire) (tmp yReg carry S : List Wire) (cout cin zpad : Wire)
    (hq : q ∈ S) (hyS : y ∈ S) (hsub : (cout :: cin :: zpad :: (tmp ++ yReg ++ carry)) ⊆ S) :
    ChallengeMigration.straightWires (exactRSubProg (n := n) (s := s) q y tmp yReg carry cout cin zpad) ⊆ S := by
  rw [exactRSubProg]
  have hcast : ∀ {e1 e2} (heq : e1 = e2) (p : Straight n s e1),
      ChallengeMigration.straightWires (castStraight heq p) = ChallengeMigration.straightWires p := by
    intro e1 e2 heq p; subst heq; rfl
  rw [hcast]
  refine CatProg.compileProg_wires q y _ S ?_ hq hyS
  intro u hu
  have hm := List.mem_toFinset.mp (exactRSub_wires _ cNat hu)
  apply List.mem_toFinset.mpr; apply hsub
  simp [rsubLayout, MeasuredCanonicalModLayout.wires] at hm ⊢; tauto

theorem exactRSubProg_sim {n s : Nat} (q y : Wire) (tmp yReg carry : List Wire) (cout cin zpad : Wire)
    (htmp : tmp.length = 256) (hy : yReg.length = 256) (hcar : carry.length = 256)
    (hnd : (q :: y :: cout :: cin :: zpad :: (tmp ++ yReg ++ carry)).Nodup)
    (read : ConstantBit n → Bool) (h : Fin s → Bool) :
    CatHistSim y read (exactRSubProg (n := n) (s := s) q y tmp yReg carry cout cin zpad) h
      (fun _ => True)
      (fun _ st =>
        st q = false ∧ st y = false ∧ st cout = false ∧ st cin = false ∧
        (∀ w ∈ carry, st w = false) ∧
        ECDSAAdd.regValue tmp st < ECDSAAdd.p ∧ ECDSAAdd.regValue yReg st < ECDSAAdd.p)
      (fun _ st => setRegVal yReg ((ECDSAAdd.regValue tmp st + ECDSAAdd.p - ECDSAAdd.regValue yReg st) % ECDSAAdd.p) st)
      (fun _ _ => false) := by
  have hcnt := List.nodup_iff_count.mp hnd
  have hLnd : (rsubLayout tmp yReg carry cout cin zpad).wires.Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have := hcnt u
    simp only [rsubLayout, MeasuredCanonicalModLayout.wires, List.count_cons, List.count_append, List.count_nil] at this ⊢; omega
  have hy_nd : yReg.Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have := hcnt u; simp only [List.count_cons, List.count_append] at this ⊢; omega
  have hqy : q ≠ y := by intro e; subst e; have := hcnt q; simp only [List.count_cons, beq_self_eq_true, if_true] at this; omega
  have hq_not : q ∉ ECDSAAdd.wires (exactRSub (rsubLayout tmp yReg carry cout cin zpad) cNat) := fun hm => by
    have h1 := List.mem_toFinset.mp (exactRSub_wires _ cNat hm)
    have h2 := List.count_pos_iff.mpr h1; have h3 := hcnt q
    simp only [rsubLayout, MeasuredCanonicalModLayout.wires, List.count_cons, List.count_append, List.count_nil, beq_self_eq_true, if_true] at h2 h3; omega
  have hy_not : y ∉ ECDSAAdd.wires (exactRSub (rsubLayout tmp yReg carry cout cin zpad) cNat) := fun hm => by
    have h1 := List.mem_toFinset.mp (exactRSub_wires _ cNat hm)
    have h2 := List.count_pos_iff.mpr h1; have h3 := hcnt y
    simp only [rsubLayout, MeasuredCanonicalModLayout.wires, List.count_cons, List.count_append, List.count_nil, beq_self_eq_true, if_true] at h2 h3; omega
  have hcomp := CatHistSim.ofCompileProg q y (exactRSub (rsubLayout tmp yReg carry cout cin zpad) cNat)
    hq_not hy_not hqy (exactRSub_physical _ cNat hLnd) read h
    (fun st => st cout = false ∧ st cin = false ∧ (∀ w ∈ carry, st w = false) ∧
      ECDSAAdd.regValue tmp st < ECDSAAdd.p ∧ ECDSAAdd.regValue yReg st < ECDSAAdd.p)
    (fun st => setRegVal yReg ((ECDSAAdd.regValue tmp st + ECDSAAdd.p - ECDSAAdd.regValue yReg st) % ECDSAAdd.p) st)
    (fun _ => false)
    (fun st ms ⟨hco, hci, hca, htm, hyl⟩ => by
      have hc := exactRSub_correct (rsubLayout tmp yReg carry cout cin zpad) 256 cNat ECDSAAdd.p
        ⟨htmp, hy, hcar⟩ hLnd (by decide) p_add_cNat (by unfold cNat; decide)
        (ECDSAAdd.regValue tmp st) (ECDSAAdd.regValue yReg st) htm hyl ⟨false, st⟩ ms rfl rfl hco hca hci
      refine ⟨hc.1, ?_⟩
      exact setRegVal_of_basis yReg hy_nd _ (hy ▸ (Nat.mod_lt _ p_pos).trans p_lt_two256)
        st (ECDSAAdd.run _ ms ⟨false, st⟩).basis hc.2.1 hc.2.2)
  rw [exactRSubProg]
  exact (CatHistSim.castEnd _ hcomp).weaken (fun _ _ _ => trivial)
    (fun _ _ _ ⟨hq0, hy0, hco, hci, hca, htm, hyl⟩ => ⟨hq0, hy0, hco, hci, hca, htm, hyl⟩)
    (fun _ _ _ _ _ => ⟨rfl, rfl⟩)

theorem yBlindExactRSub_wf {n s : Nat} (q y : Wire) (tmp yReg carry : List Wire) (cout cin zpad : Wire)
    (htmp : tmp.length = 256) (kVec : ClVec 256 s)
    (hnd : (q :: y :: cout :: cin :: zpad :: (tmp ++ yReg ++ carry)).Nodup) :
    (yBlindExactRSub (n := n) q y tmp yReg carry cout cin zpad htmp kVec).WellFormed :=
  straight_append_wf
    (straight_append_wf (clLoadWord_wf tmp _) (exactRSubProg_wf q y tmp yReg carry cout cin zpad hnd))
    (clLoadWord_wf tmp _)

theorem yBlindExactRSub_tCount {n s : Nat} (q y : Wire) (tmp yReg carry : List Wire) (cout cin zpad : Wire)
    (htmp : tmp.length = 256) (hy : yReg.length = 256) (hcar : carry.length = 256) (kVec : ClVec 256 s)
    (read : ConstantBit n → Bool) (h : Fin s → Bool) :
    ((yBlindExactRSub (n := n) q y tmp yReg carry cout cin zpad htmp kVec).instantiate read h).tCount ≤ 4 * 766 := by
  unfold yBlindExactRSub
  have h1 : ((clLoadWord (n := n) tmp (vec256ToTmp htmp kVec)).instantiate read h).tCount ≤ 0 := by rw [clLoadWord_tCount]
  have h2 : ∀ h1, ((exactRSubProg (n := n) (s := s) q y tmp yReg carry cout cin zpad).instantiate read h1).tCount ≤ 4 * 766 :=
    fun h1 => exactRSubProg_tCount q y tmp yReg carry cout cin zpad htmp hy hcar read h1
  have h3 : ∀ h2 : Fin (s + exactRSubMeas tmp yReg carry cout cin zpad) → Bool,
      ((clLoadWord (n := n) tmp (castVec (by omega) (vec256ToTmp htmp kVec))).instantiate read h2).tCount ≤ 0 :=
    fun h2 => by rw [clLoadWord_tCount]
  exact (straight_append_tCount_le _ _ read h _ _ (straight_append_tCount_le _ _ read h _ _ h1 h2) h3).trans (by omega)

theorem yBlindExactRSub_slots {n s : Nat} (q y : Wire) (tmp yReg carry : List Wire) (cout cin zpad : Wire)
    (htmp : tmp.length = 256) (hy : yReg.length = 256) (hcar : carry.length = 256) (kVec : ClVec 256 s) :
    (yBlindExactRSub (n := n) q y tmp yReg carry cout cin zpad htmp kVec).gateSlots ≤
      2 * 256 + 12 * (66 * 256 + 37) + 72 * 766 := by
  unfold yBlindExactRSub
  rw [straight_append_gateSlots, straight_append_gateSlots, clLoadWord_slots, clLoadWord_slots, htmp]
  have h2 := exactRSubProg_slots (n := n) (s := s) q y tmp yReg carry cout cin zpad htmp hy hcar; omega

theorem yBlindExactRSub_removed {n s : Nat} (q y : Wire) (tmp yReg carry : List Wire) (cout cin zpad : Wire)
    (htmp : tmp.length = 256) (kVec : ClVec 256 s) :
    removed 21 (yBlindExactRSub (n := n) q y tmp yReg carry cout cin zpad htmp kVec) = 0 := by
  unfold yBlindExactRSub
  rw [YBlindingQrom.straight_append_removed, YBlindingQrom.straight_append_removed,
    clLoadWord_removed, clLoadWord_removed, exactRSubProg_removed]

theorem yBlindExactRSub_wires {n s : Nat} (q y : Wire) (tmp yReg carry S : List Wire) (cout cin zpad : Wire)
    (htmp : tmp.length = 256) (kVec : ClVec 256 s)
    (hq : q ∈ S) (hyS : y ∈ S) (hsub : (cout :: cin :: zpad :: (tmp ++ yReg ++ carry)) ⊆ S) :
    ChallengeMigration.straightWires (yBlindExactRSub (n := n) q y tmp yReg carry cout cin zpad htmp kVec) ⊆ S := by
  unfold yBlindExactRSub; intro u hu
  rw [straightWires_append, List.mem_append] at hu
  rcases hu with hu | hu
  · rw [straightWires_append, List.mem_append] at hu
    rcases hu with hu | hu
    · exact hsub (by have := clLoadWord_wires tmp _ hu; simp [this])
    · exact exactRSubProg_wires q y tmp yReg carry S cout cin zpad hq hyS hsub hu
  · exact hsub (by have := clLoadWord_wires tmp _ hu; simp [this])

theorem yBlindExactRSub_sim {n s : Nat} (q y : Wire) (tmp yReg carry : List Wire) (cout cin zpad : Wire)
    (htmp : tmp.length = 256) (hy : yReg.length = 256) (hcar : carry.length = 256) (kVec : ClVec 256 s)
    (hnd : (q :: y :: cout :: cin :: zpad :: (tmp ++ yReg ++ carry)).Nodup)
    (read : ConstantBit n → Bool) (h : Fin s → Bool) (hk_lt : clVecVal kVec h < ECDSAAdd.p) :
    CatHistSim y read (yBlindExactRSub (n := n) q y tmp yReg carry cout cin zpad htmp kVec) h
      (fun _ => True)
      (fun _ st =>
        st q = false ∧ st y = false ∧ st cout = false ∧ st cin = false ∧
        (∀ w ∈ tmp, st w = false) ∧ (∀ w ∈ carry, st w = false) ∧
        ECDSAAdd.regValue yReg st < ECDSAAdd.p)
      (fun _ st => setRegVal yReg ((clVecVal kVec h + ECDSAAdd.p - ECDSAAdd.regValue yReg st) % ECDSAAdd.p) st)
      (fun _ _ => false) := by
  have hcnt := List.nodup_iff_count.mp hnd
  have htmp_nd : tmp.Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have := hcnt u; simp only [List.count_cons, List.count_append] at this ⊢; omega
  have hnot_tmp : ∀ u ∈ q :: y :: cout :: cin :: zpad :: (yReg ++ carry), u ∉ tmp := fun u hu hmt => by
    have h1 := List.count_pos_iff.mpr hu; have h2 := List.count_pos_iff.mpr hmt; have h3 := hcnt u
    simp only [List.count_cons, List.count_append] at h1 h3; omega
  have hdisj_yt : ∀ u ∈ yReg, u ∉ tmp := fun u hu => hnot_tmp u (by simp [hu])
  have hy_not_tmp : y ∉ tmp := hnot_tmp y (by simp)
  let kv := vec256ToTmp htmp kVec
  have hkv_val : clVecVal kv h = clVecVal kVec h := clVecVal_vec256ToTmp htmp kVec h
  have hcast_xor : ∀ (e : Nat) (hle : s ≤ e) (h' : Fin e → Bool)
      (hpr : ∀ i : Fin s, h' (Fin.castLE hle i) = h i) (st : BasisState),
      xorWordBasis true tmp (castVec hle kv) h' st = xorWordBasis true tmp kv h st := by
    intro e hle h' hpr st
    have hg : ∀ (ws : List Wire) (v : ClVec ws.length s) (s0 : BasisState),
        xorWordBasis true ws (castVec hle v) h' s0 = xorWordBasis true ws v h s0 := by
      intro ws; induction ws with
      | nil => intro _ _; rfl
      | cons w ws ih => intro v s0; simp only [xorWordBasis, castVec, hpr (v 0)]; exact ih _ _
    exact hg tmp kv st
  unfold yBlindExactRSub
  have hp12 : CatHistSim y read ((clLoadWord (n := n) tmp kv).append (exactRSubProg q y tmp yReg carry cout cin zpad)) h
      (fun _ => True)
      (fun _ st =>
        st q = false ∧ st y = false ∧ st cout = false ∧ st cin = false ∧
        (∀ w ∈ tmp, st w = false) ∧ (∀ w ∈ carry, st w = false) ∧
        ECDSAAdd.regValue yReg st < ECDSAAdd.p)
      (fun _ st => setRegVal yReg ((clVecVal kVec h + ECDSAAdd.p - ECDSAAdd.regValue yReg st) % ECDSAAdd.p) (xorWordBasis true tmp kv h st))
      (fun _ _ => false) := by
    refine CatHistSim.seq (clLoadWord_sim y tmp hy_not_tmp kv read h)
      (fun h1 _ h1eq => h1eq ▸ exactRSubProg_sim q y tmp yReg carry cout cin zpad htmp hy hcar hnd read h)
      (fun _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ _ => trivial)
      (fun h1 _ st _ _ h1eq ⟨hq0, hy0, hco, hci, htmp0, hca, hylt⟩ => by
        rw [h1eq]
        have hy_same : ECDSAAdd.regValue yReg (xorWordBasis true tmp kv h st) = ECDSAAdd.regValue yReg st :=
          ECDSAAdd.Arithmetic.regValue_congr yReg _ _ (fun u hu => xorWordBasis_outside true tmp kv h st u (hdisj_yt u hu))
        refine ⟨(xorWordBasis_outside true tmp kv h st q (hnot_tmp q (by simp))).trans hq0,
          (xorWordBasis_outside true tmp kv h st y hy_not_tmp).trans hy0,
          (xorWordBasis_outside true tmp kv h st cout (hnot_tmp cout (by simp))).trans hco,
          (xorWordBasis_outside true tmp kv h st cin (hnot_tmp cin (by simp))).trans hci,
          fun w hw => (xorWordBasis_outside true tmp kv h st w (hnot_tmp w (by simp [hw]))).trans (hca w hw),
          by rw [xorWordBasis_clean_regValue tmp htmp_nd s kv h st htmp0, hkv_val]; exact hk_lt,
          hy_same.symm ▸ hylt⟩)
      (fun h1 _ st _ _ h1eq _ ⟨_, _, _, _, htmp0, _, _⟩ => by
        rw [h1eq]
        have hy_same : ECDSAAdd.regValue yReg (xorWordBasis true tmp kv h st) = ECDSAAdd.regValue yReg st :=
          ECDSAAdd.Arithmetic.regValue_congr yReg _ _ (fun u hu => xorWordBasis_outside true tmp kv h st u (hdisj_yt u hu))
        rw [xorWordBasis_clean_regValue tmp htmp_nd s kv h st htmp0, hkv_val, hy_same]
        exact ⟨rfl, rfl⟩)
  exact CatHistSim.seq hp12 (fun h2 _ _ => clLoadWord_sim y tmp hy_not_tmp (castVec (by omega) kv) read h2)
    (fun _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ hv => hv) (fun _ _ _ _ _ _ _ => trivial)
    (fun h1 h2 st hpr1 _ _ h2eq _ => by
      rw [h2eq, hcast_xor _ (by omega) h1 hpr1,
        setRegVal_xorWordBasis_comm tmp yReg hdisj_yt s kv h _ (xorWordBasis true tmp kv h st),
        xorWordBasis_involution tmp htmp_nd s kv h st]
      exact ⟨rfl, rfl⟩)

/-! ## Section 3. Loop Lemmas & Zero-`negateY` Pre/Post Y-Blinding (`yBlindDivPre`, `yBlindMulPost`) -/

theorem yBlindChunksLoop_wf {n : Nat} (q y cl0 cl1 : Wire) (hne : cl0 ≠ cl1) (fk fw : Nat)
    (tmp yReg carry : List Wire) (cout cin zpad : Wire)
    (hfk : fk ≤ 256) (hfw_lo : 1 ≤ fw) (hfw_hi : 2 * fw ≤ 256)
    (htmp : tmp.length = 256) (hy : yReg.length = 256) (hcar : carry.length = 256)
    (chunks : List (Wire × List Wire))
    (hchunks_len : ∀ ch ∈ chunks, ch.2.length ≤ 256)
    (hchunks_nd : ∀ ch ∈ chunks,
      (q :: y :: cl0 :: cl1 :: cout :: cin :: zpad :: ch.1 :: (ch.2 ++ tmp ++ yReg ++ carry)).Nodup) :
    ∀ (s : Nat) (base : ClVec 256 s),
      (yBlindChunksLoop (n := n) q y cl0 cl1 fk fw tmp yReg carry cout cin zpad chunks s base).WellFormed := by
  induction chunks with
  | nil => intro s base; simp [yBlindChunksLoop, castStraight, Straight.WellFormed]
  | cons ch tl ih =>
    intro s base
    have hcast : ∀ {e1 e2} (heq : e1 = e2) (p : Straight n s e1), (castStraight heq p).WellFormed ↔ p.WellFormed := by
      intro e1 e2 heq p; subst heq; rfl
    simp only [yBlindChunksLoop, hcast]
    have hnd_one : (q :: y :: cout :: cin :: zpad :: ch.1 :: (ch.2 ++ tmp ++ yReg ++ carry)).Nodup := by
      have hcnt := List.nodup_iff_count.mp (hchunks_nd ch List.mem_cons_self)
      apply List.nodup_iff_count.mpr; intro u; have := hcnt u
      simp only [List.count_cons, List.count_append] at this ⊢; omega
    exact straight_append_wf
      (yBlindOneChunk_wf q y cl0 cl1 hne fk fw ch.1 ch.2 tmp yReg carry cout cin zpad base
        hfk hfw_lo hfw_hi htmp hy hcar (hchunks_len ch List.mem_cons_self) hnd_one)
      (ih (fun c hc => hchunks_len c (List.mem_cons_of_mem _ hc))
          (fun c hc => hchunks_nd c (List.mem_cons_of_mem _ hc)) _ _)

theorem yBlindChunksLoop_tCount {n : Nat} (q y cl0 cl1 : Wire) (hne : cl0 ≠ cl1) (fk fw : Nat)
    (tmp yReg carry : List Wire) (cout cin zpad : Wire)
    (hfk : fk ≤ 256) (hfw_lo : 1 ≤ fw) (hfw_hi : 2 * fw ≤ 256)
    (htmp : tmp.length = 256) (hy : yReg.length = 256) (hcar : carry.length = 256)
    (chunks : List (Wire × List Wire))
    (hchunks_len : ∀ ch ∈ chunks, ch.2.length ≤ 256)
    (read : ConstantBit n → Bool) :
    ∀ (s : Nat) (base : ClVec 256 s) (h : Fin s → Bool),
      ((yBlindChunksLoop (n := n) q y cl0 cl1 fk fw tmp yReg carry cout cin zpad chunks s base).instantiate read h).tCount ≤
        (chunks.map (fun ch => 8 * (2 ^ (ch.2.length + 1) - 2) + 4 * (256 + (fw - 1) + fk))).sum := by
  induction chunks with
  | nil => intro s base h; simp [yBlindChunksLoop, castStraight, Straight.instantiate, AdaptiveCircuit.tCount]
  | cons ch tl ih =>
    intro s base h
    have hcast : ∀ {e1 e2} (heq : e1 = e2) (p : Straight n s e1),
        ((castStraight heq p).instantiate read h).tCount = (p.instantiate read h).tCount := by
      intro e1 e2 heq p; subst heq; rfl
    simp only [yBlindChunksLoop, hcast, List.map_cons, List.sum_cons]
    exact straight_append_tCount_le _ _ read h _ _
      (yBlindOneChunk_tCount q y cl0 cl1 hne fk fw ch.1 ch.2 tmp yReg carry cout cin zpad base
        hfk hfw_lo hfw_hi htmp hy hcar (hchunks_len ch List.mem_cons_self) read h)
      (fun h1 => ih (fun c hc => hchunks_len c (List.mem_cons_of_mem _ hc)) _ _ h1)

theorem yBlindChunksLoop_removed {n : Nat} (q y cl0 cl1 : Wire) (hne : cl0 ≠ cl1) (fk fw : Nat)
    (tmp yReg carry : List Wire) (cout cin zpad : Wire)
    (hcar : carry.length = 256)
    (chunks : List (Wire × List Wire))
    (hchunks_len : ∀ ch ∈ chunks, ch.2.length ≤ 256) :
    ∀ (s : Nat) (base : ClVec 256 s),
      removed 21 (yBlindChunksLoop (n := n) q y cl0 cl1 fk fw tmp yReg carry cout cin zpad chunks s base) = 0 := by
  induction chunks with
  | nil => intro s base; rfl
  | cons ch tl ih =>
    intro s base
    have hcast : ∀ {e1 e2} (heq : e1 = e2) (p : Straight n s e1), removed 21 (castStraight heq p) = removed 21 p := by
      intro e1 e2 heq p; subst heq; rfl
    simp only [yBlindChunksLoop, hcast]
    rw [YBlindingQrom.straight_append_removed,
      yBlindOneChunk_removed q y cl0 cl1 hne fk fw ch.1 ch.2 tmp yReg carry cout cin zpad base hcar (hchunks_len ch List.mem_cons_self),
      ih (fun c hc => hchunks_len c (List.mem_cons_of_mem _ hc)) _ _]

theorem yBlindChunksLoop_wires {n : Nat} (q y cl0 cl1 : Wire) (hne : cl0 ≠ cl1) (fk fw : Nat)
    (tmp yReg carry S : List Wire) (cout cin zpad : Wire)
    (hfk : fk ≤ 256) (hfw_lo : 1 ≤ fw) (hfw_hi : 2 * fw ≤ 256)
    (htmp : tmp.length = 256) (hy : yReg.length = 256) (hcar : carry.length = 256)
    (hq : q ∈ S) (hyS : y ∈ S) (hcl0 : cl0 ∈ S) (hcl1 : cl1 ∈ S)
    (hsub : (cout :: cin :: zpad :: (tmp ++ yReg ++ carry)) ⊆ S)
    (chunks : List (Wire × List Wire))
    (hchunks_len : ∀ ch ∈ chunks, ch.2.length ≤ 256)
    (hchunks_sub : ∀ ch ∈ chunks, ch.1 ∈ S ∧ ch.2 ⊆ S) :
    ∀ (s : Nat) (base : ClVec 256 s),
      ChallengeMigration.straightWires
        (yBlindChunksLoop (n := n) q y cl0 cl1 fk fw tmp yReg carry cout cin zpad chunks s base) ⊆ S := by
  induction chunks with
  | nil => intro s base u hu; simp [yBlindChunksLoop, castStraight, ChallengeMigration.straightWires] at hu
  | cons ch tl ih =>
    intro s base u hu
    have hcast : ∀ {e1 e2} (heq : e1 = e2) (p : Straight n s e1),
        ChallengeMigration.straightWires (castStraight heq p) = ChallengeMigration.straightWires p := by
      intro e1 e2 heq p; subst heq; rfl
    simp only [yBlindChunksLoop, hcast] at hu
    rw [straightWires_append, List.mem_append] at hu
    rcases hu with hu | hu
    · exact yBlindOneChunk_wires q y cl0 cl1 hne fk fw ch.1 ch.2 tmp yReg carry S cout cin zpad base
        hfk hfw_lo hfw_hi htmp hy hcar (hchunks_len ch List.mem_cons_self) hq hyS hcl0 hcl1
        (hchunks_sub ch List.mem_cons_self).1 (hchunks_sub ch List.mem_cons_self).2 hsub hu
    · exact ih (fun c hc => hchunks_len c (List.mem_cons_of_mem _ hc))
        (fun c hc => hchunks_sub c (List.mem_cons_of_mem _ hc)) _ _ hu

theorem yBlindChunksLoop_slots {n : Nat} (q y cl0 cl1 : Wire) (hne : cl0 ≠ cl1) (fk fw : Nat)
    (tmp yReg carry : List Wire) (cout cin zpad : Wire)
    (hfk : fk ≤ 256) (hfw_lo : 1 ≤ fw) (hfw_hi : 2 * fw ≤ 256)
    (htmp : tmp.length = 256) (hy : yReg.length = 256) (hcar : carry.length = 256)
    (chunks : List (Wire × List Wire))
    (hchunks_len : ∀ ch ∈ chunks, ch.2.length ≤ 256) :
    ∀ (s : Nat) (base : ClVec 256 s),
      (yBlindChunksLoop (n := n) q y cl0 cl1 fk fw tmp yReg carry cout cin zpad chunks s base).gateSlots ≤
        (chunks.map (fun ch =>
          6 * (256 + 3589 * 2 ^ (ch.2.length + 1)) +
          (2 ^ (ch.2.length + 1) * 256 + 100 * (2 ^ (ch.2.length + 1) - 1)) +
          (12 * (12 * 257 + 14 * fw + 12 * fk + 4) + 72 * (256 + (fw - 1) + fk)) +
          (6 * (2 ^ (ch.2.length + 1) * 513) + 3 * 2 ^ (ch.2.length + 1) + 100 * (2 ^ (ch.2.length + 1) - 1)) +
          6 * (3589 * (ch.2.length + 1)))).sum := by
  induction chunks with
  | nil => intro s base; simp [yBlindChunksLoop, castStraight, Straight.gateSlots]
  | cons ch tl ih =>
    intro s base
    have hcast : ∀ {e1 e2} (heq : e1 = e2) (p : Straight n s e1), (castStraight heq p).gateSlots = p.gateSlots := by
      intro e1 e2 heq p; subst heq; rfl
    simp only [yBlindChunksLoop, hcast, straight_append_gateSlots, List.map_cons, List.sum_cons]
    have h1 := yBlindOneChunk_slots (n := n) q y cl0 cl1 hne fk fw ch.1 ch.2 tmp yReg carry cout cin zpad base
      hfk hfw_lo hfw_hi htmp hy hcar (hchunks_len ch List.mem_cons_self)
    exact Nat.add_le_add h1 (ih (fun c hc => hchunks_len c (List.mem_cons_of_mem _ hc)) _ _)

attribute [local irreducible] split6_4 chunksTotalLen yBlindChunksLoop clNegModP clNegModPOut yBlindAddConst yBlindExactRSub

/-- Endpoint increment of `yBlindDivPre`: `rsub(k0) ; chunks(+k) ; negModP(k0) ; addConst(-k0)`. -/
def yBlindDivPreLen (fk fw : Nat) (xReg tmp yReg carry : List Wire) (cout cin zpad : Wire) : Nat :=
  exactRSubMeas tmp yReg carry cout cin zpad +
  chunksTotalLen fk fw tmp yReg carry cout cin zpad (split6_4 xReg) +
  3330 +
  winAddMeas fk fw tmp yReg carry cout cin zpad

attribute [local irreducible] yBlindDivPreLen

/-- Pre-DIV Y-blinding: transforms `(X, Y) ↦ (X, (k * X - Y) % p)` using coins `(k, k0)`.
    Stage 1: `Y ← (k0 - Y) % p` (exact `rsub`, `766` Tof, `0` failure).
    Stage 2: `Y ← (k0 - Y + k * X) % p` (43 chunked QROM windowed adds, `~20.8K` Tof).
    Stage 3: `negK0 ← (-k0) % p` (classical `ClSpec`, `0` Tof).
    Stage 4: `Y ← (k * X - Y) % p` (`yBlindAddConst negK0`, `~361` Tof). -/
def yBlindDivPre {n s : Nat} (q y cl0 cl1 : Wire) (fk fw : Nat)
    (xReg tmp yReg carry : List Wire) (cout cin zpad : Wire)
    (htmp : tmp.length = 256) (kVec k0Vec : ClVec 256 s) :
    Straight n s (s + yBlindDivPreLen fk fw xReg tmp yReg carry cout cin zpad) :=
  let s1 := s + exactRSubMeas tmp yReg carry cout cin zpad
  let p1 : Straight n s s1 := yBlindExactRSub q y tmp yReg carry cout cin zpad htmp k0Vec
  let s2 := s1 + chunksTotalLen fk fw tmp yReg carry cout cin zpad (split6_4 xReg)
  let p2 : Straight n s1 s2 := yBlindChunksLoop q y cl0 cl1 fk fw tmp yReg carry cout cin zpad (split6_4 xReg) s1 (castVec (by omega) kVec)
  let s3 := s2 + 3330
  let p3 : Straight n s2 s3 := clNegModP cl0 cl1 s2 (castVec (by omega) k0Vec)
  let p4 : Straight n s3 (s3 + winAddMeas fk fw tmp yReg carry cout cin zpad) :=
    yBlindAddConst q y fk fw tmp yReg carry cout cin zpad (vec256ToTmp htmp (clNegModPOut s2))
  castStraight (by unfold yBlindDivPreLen; omega) (((p1.append p2).append p3).append p4)

/-- Goodness predicate for `yBlindDivPre`: depends on `(k, k0)` for fixed `(X, Y)`. -/
def GoodYBlindDivPre (fk fw : Nat) (xReg : List Wire) (kVal k0Val yVal : Nat) (st : BasisState) : Prop :=
  let y1 := (k0Val + ECDSAAdd.p - yVal) % ECDSAAdd.p
  let y2 := (y1 + ECDSAAdd.regValue xReg st * kVal) % ECDSAAdd.p
  let negK0 := if k0Val = 0 then 0 else ECDSAAdd.p - k0Val
  GoodChunks fk fw (split6_4 xReg) kVal y1 st ∧
  GoodWindowedAdd fk fw negK0 y2

theorem yBlindDivPre_wf {n s : Nat} (q y cl0 cl1 : Wire) (hne : cl0 ≠ cl1) (fk fw : Nat)
    (xReg tmp yReg carry : List Wire) (cout cin zpad : Wire)
    (hfk : fk ≤ 256) (hfw_lo : 1 ≤ fw) (hfw_hi : 2 * fw ≤ 256)
    (htmp : tmp.length = 256) (hy : yReg.length = 256) (hcar : carry.length = 256)
    (hnd : (q :: y :: cl0 :: cl1 :: cout :: cin :: zpad :: (xReg ++ tmp ++ yReg ++ carry)).Nodup)
    (kVec k0Vec : ClVec 256 s) :
    (yBlindDivPre (n := n) q y cl0 cl1 fk fw xReg tmp yReg carry cout cin zpad htmp kVec k0Vec).WellFormed := by
  have hcnt := List.nodup_iff_count.mp hnd
  have hnd_win : (q :: y :: cout :: cin :: zpad :: (tmp ++ yReg ++ carry)).Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have := hcnt u
    simp only [List.count_cons, List.count_append] at this ⊢; omega
  have hch_len : ∀ ch ∈ split6_4 xReg, ch.2.length ≤ 256 := fun ch hch =>
    (split6_4_chunk_props xReg ch hch).1.trans (by decide)
  have hch_nd : ∀ ch ∈ split6_4 xReg,
      (q :: y :: cl0 :: cl1 :: cout :: cin :: zpad :: ch.1 :: (ch.2 ++ tmp ++ yReg ++ carry)).Nodup := by
    intro ch hch; apply List.nodup_iff_count.mpr; intro u
    have h1 := (split6_4_chunk_props xReg ch hch).2 u; have h2 := hcnt u
    simp only [List.count_cons, List.count_append] at h1 h2 ⊢; omega
  unfold yBlindDivPre
  have hcast : ∀ {e1 e2} (heq : e1 = e2) (p : Straight n s e1), p.WellFormed → (castStraight heq p).WellFormed := by
    intro e1 e2 heq p hp; subst heq; exact hp
  obtain ⟨_, hsd3, _, _⟩ := (clNegModP_spec (n := n) cl0 cl1 hne
    (s + exactRSubMeas tmp yReg carry cout cin zpad + chunksTotalLen fk fw tmp yReg carry cout cin zpad (split6_4 xReg))
    (castVec (by omega) k0Vec)).exists_eval
  exact hcast _ _ (straight_append_wf
    (straight_append_wf
      (straight_append_wf
        (yBlindExactRSub_wf q y tmp yReg carry cout cin zpad htmp k0Vec hnd_win)
        (yBlindChunksLoop_wf q y cl0 cl1 hne fk fw tmp yReg carry cout cin zpad hfk hfw_lo hfw_hi htmp hy hcar _ hch_len hch_nd _ _))
      hsd3.wf)
    (yBlindAddConst_wf q y fk fw tmp yReg carry cout cin zpad _ hfk hfw_lo hfw_hi htmp hy hcar hnd_win))

theorem yBlindDivPre_tCount {n s : Nat} (q y cl0 cl1 : Wire) (hne : cl0 ≠ cl1) (fk fw : Nat)
    (xReg tmp yReg carry : List Wire) (cout cin zpad : Wire)
    (hfk : fk ≤ 256) (hfw_lo : 1 ≤ fw) (hfw_hi : 2 * fw ≤ 256)
    (htmp : tmp.length = 256) (hy : yReg.length = 256) (hcar : carry.length = 256)
    (kVec k0Vec : ClVec 256 s) (read : ConstantBit n → Bool) (h : Fin s → Bool) :
    ((yBlindDivPre (n := n) q y cl0 cl1 fk fw xReg tmp yReg carry cout cin zpad htmp kVec k0Vec).instantiate read h).tCount ≤
      4 * 766 + 43 * (8 * 62 + 4 * (256 + (fw - 1) + fk)) + 4 * (256 + (fw - 1) + fk) := by
  have hcast : ∀ {e1 e2} (heq : e1 = e2) (p : Straight n s e1),
      ((castStraight heq p).instantiate read h).tCount = (p.instantiate read h).tCount := by
    intro e1 e2 heq p; subst heq; rfl
  unfold yBlindDivPre; rw [hcast]
  have hch_len : ∀ ch ∈ split6_4 xReg, ch.2.length ≤ 256 := fun ch hch =>
    (split6_4_chunk_props xReg ch hch).1.trans (by decide)
  let s1 := s + exactRSubMeas tmp yReg carry cout cin zpad
  let s2 := s1 + chunksTotalLen fk fw tmp yReg carry cout cin zpad (split6_4 xReg)
  let s3 := s2 + 3330
  have h1 := yBlindExactRSub_tCount (n := n) q y tmp yReg carry cout cin zpad htmp hy hcar k0Vec read h
  have h2 : ∀ h1 : Fin s1 → Bool,
      ((yBlindChunksLoop (n := n) q y cl0 cl1 fk fw tmp yReg carry cout cin zpad (split6_4 xReg) s1 (castVec (by omega) kVec)).instantiate read h1).tCount ≤
      43 * (8 * 62 + 4 * (256 + (fw - 1) + fk)) := fun h1 =>
    (yBlindChunksLoop_tCount q y cl0 cl1 hne fk fw tmp yReg carry cout cin zpad hfk hfw_lo hfw_hi htmp hy hcar (split6_4 xReg) hch_len read s1 (castVec (by omega) kVec) h1).trans
      (split6_4_tSum_le fk fw xReg)
  have h3 : ∀ h2 : Fin s2 → Bool,
      ((clNegModP (n := n) cl0 cl1 s2 (castVec (by omega) k0Vec)).instantiate read h2).tCount ≤ 0 := fun h2 => by
    obtain ⟨_, hsd, _, _⟩ := (clNegModP_spec (n := n) cl0 cl1 hne s2 (castVec (by omega) k0Vec)).exists_eval; rw [hsd.t0]
  have h4 : ∀ h3 : Fin s3 → Bool,
      ((yBlindAddConst (n := n) q y fk fw tmp yReg carry cout cin zpad (vec256ToTmp htmp (clNegModPOut s2))).instantiate read h3).tCount ≤
      4 * (256 + (fw - 1) + fk) := fun h3 =>
    yBlindAddConst_tCount q y fk fw tmp yReg carry cout cin zpad _ hfk hfw_lo hfw_hi htmp hy hcar read h3
  have h12 := straight_append_tCount_le _ _ read h _ _ h1 h2
  have h123 := straight_append_tCount_le _ _ read h _ _ h12 h3
  exact (straight_append_tCount_le _ _ read h _ _ h123 h4).trans (by omega)

theorem yBlindDivPre_removed {n s : Nat} (q y cl0 cl1 : Wire) (hne : cl0 ≠ cl1) (fk fw : Nat)
    (xReg tmp yReg carry : List Wire) (cout cin zpad : Wire)
    (htmp : tmp.length = 256) (hcar : carry.length = 256) (kVec k0Vec : ClVec 256 s) :
    removed 21 (yBlindDivPre (n := n) q y cl0 cl1 fk fw xReg tmp yReg carry cout cin zpad htmp kVec k0Vec) = 0 := by
  have hcast : ∀ {e1 e2} (heq : e1 = e2) (p : Straight n s e1), removed 21 (castStraight heq p) = removed 21 p := by
    intro e1 e2 heq p; subst heq; rfl
  unfold yBlindDivPre; rw [hcast]
  have hch_len : ∀ ch ∈ split6_4 xReg, ch.2.length ≤ 256 := fun ch hch =>
    (split6_4_chunk_props xReg ch hch).1.trans (by decide)
  obtain ⟨_, hsd3, _, _⟩ := (clNegModP_spec (n := n) cl0 cl1 hne _ _).exists_eval
  rw [YBlindingQrom.straight_append_removed, YBlindingQrom.straight_append_removed, YBlindingQrom.straight_append_removed,
    yBlindExactRSub_removed, yBlindChunksLoop_removed q y cl0 cl1 hne fk fw tmp yReg carry cout cin zpad hcar _ hch_len _ _,
    hsd3.rem0, yBlindAddConst_removed]

theorem yBlindDivPre_wires {n s : Nat} (q y cl0 cl1 : Wire) (hne : cl0 ≠ cl1) (fk fw : Nat)
    (xReg tmp yReg carry S : List Wire) (cout cin zpad : Wire)
    (hfk : fk ≤ 256) (hfw_lo : 1 ≤ fw) (hfw_hi : 2 * fw ≤ 256)
    (htmp : tmp.length = 256) (hy : yReg.length = 256) (hcar : carry.length = 256)
    (kVec k0Vec : ClVec 256 s)
    (hq : q ∈ S) (hyS : y ∈ S) (hcl0 : cl0 ∈ S) (hcl1 : cl1 ∈ S) (hx : xReg ⊆ S)
    (hsub : (cout :: cin :: zpad :: (tmp ++ yReg ++ carry)) ⊆ S) :
    ChallengeMigration.straightWires
      (yBlindDivPre (n := n) q y cl0 cl1 fk fw xReg tmp yReg carry cout cin zpad htmp kVec k0Vec) ⊆ S := by
  have hcast : ∀ {e1 e2} (heq : e1 = e2) (p : Straight n s e1),
      ChallengeMigration.straightWires (castStraight heq p) = ChallengeMigration.straightWires p := by
    intro e1 e2 heq p; subst heq; rfl
  unfold yBlindDivPre; rw [hcast]
  have hch_len : ∀ ch ∈ split6_4 xReg, ch.2.length ≤ 256 := fun ch hch =>
    (split6_4_chunk_props xReg ch hch).1.trans (by decide)
  have hch_sub : ∀ ch ∈ split6_4 xReg, ch.1 ∈ S ∧ ch.2 ⊆ S := by
    intro ch hch
    have hcnt := (split6_4_chunk_props xReg ch hch).2
    constructor
    · apply hx; apply List.count_pos_iff.mp
      have := hcnt ch.1; simp only [List.count_cons, beq_self_eq_true, if_true] at this; omega
    · intro u hu; apply hx; apply List.count_pos_iff.mp
      have h1 := List.count_pos_iff.mpr hu; have h2 := hcnt u; simp only [List.count_cons] at h2; omega
  obtain ⟨_, hsd3, _, _⟩ := (clNegModP_spec (n := n) cl0 cl1 hne _ _).exists_eval
  intro u hu
  rw [straightWires_append, List.mem_append] at hu
  rcases hu with hu | hu
  · rw [straightWires_append, List.mem_append] at hu
    rcases hu with hu | hu
    · rw [straightWires_append, List.mem_append] at hu
      rcases hu with hu | hu
      · exact yBlindExactRSub_wires q y tmp yReg carry S cout cin zpad htmp k0Vec hq hyS hsub hu
      · exact yBlindChunksLoop_wires q y cl0 cl1 hne fk fw tmp yReg carry S cout cin zpad hfk hfw_lo hfw_hi htmp hy hcar hq hyS hcl0 hcl1 hsub _ hch_len hch_sub _ _ hu
    · have hm := hsd3.wires hu; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm; rcases hm with rfl | rfl <;> assumption
  · exact yBlindAddConst_wires q y fk fw tmp yReg carry S cout cin zpad _ hfk hfw_lo hfw_hi htmp hy hcar hq hyS hsub hu

theorem yBlindDivPre_slots {n s : Nat} (q y cl0 cl1 : Wire) (hne : cl0 ≠ cl1) (fk fw : Nat)
    (xReg tmp yReg carry : List Wire) (cout cin zpad : Wire)
    (hfk : fk ≤ 256) (hfw_lo : 1 ≤ fw) (hfw_hi : 2 * fw ≤ 256)
    (htmp : tmp.length = 256) (hy : yReg.length = 256) (hcar : carry.length = 256)
    (kVec k0Vec : ClVec 256 s) :
    (yBlindDivPre (n := n) q y cl0 cl1 fk fw xReg tmp yReg carry cout cin zpad htmp kVec k0Vec).gateSlots ≤
      (2 * 256 + 12 * (66 * 256 + 37) + 72 * 766) +
      43 * (6 * (256 + 3589 * 64) + (64 * 256 + 100 * 63) +
        (12 * (12 * 257 + 14 * fw + 12 * fk + 4) + 72 * (256 + (fw - 1) + fk)) +
        (6 * (64 * 513) + 3 * 64 + 100 * 63) + 6 * (3589 * 6)) +
      6 * 3330 +
      (2 * 256 + 12 * (12 * 257 + 14 * fw + 12 * fk + 4) + 72 * (256 + (fw - 1) + fk)) := by
  have hcast : ∀ {e1 e2} (heq : e1 = e2) (p : Straight n s e1), (castStraight heq p).gateSlots = p.gateSlots := by
    intro e1 e2 heq p; subst heq; rfl
  unfold yBlindDivPre; rw [hcast, straight_append_gateSlots, straight_append_gateSlots, straight_append_gateSlots]
  have hch_len : ∀ ch ∈ split6_4 xReg, ch.2.length ≤ 256 := fun ch hch =>
    (split6_4_chunk_props xReg ch hch).1.trans (by decide)
  let s1 := s + exactRSubMeas tmp yReg carry cout cin zpad
  let s2 := s1 + chunksTotalLen fk fw tmp yReg carry cout cin zpad (split6_4 xReg)
  have h1 := yBlindExactRSub_slots (n := n) q y tmp yReg carry cout cin zpad htmp hy hcar k0Vec
  have h2 := (yBlindChunksLoop_slots (n := n) q y cl0 cl1 hne fk fw tmp yReg carry cout cin zpad hfk hfw_lo hfw_hi htmp hy hcar (split6_4 xReg) hch_len s1 (castVec (by omega) kVec)).trans
    (split6_4_slots_le fk fw xReg)
  have h3 := (clNegModP_spec (n := n) cl0 cl1 hne s2 (castVec (by omega) k0Vec)).slots
  have h4 := yBlindAddConst_slots (n := n) q y fk fw tmp yReg carry cout cin zpad (vec256ToTmp htmp (clNegModPOut s2)) hfk hfw_lo hfw_hi htmp hy hcar
  dsimp only [s1, s2] at h2 h3 h4
  omega

/-- Abstract modular arithmetic helper (parametric in `pMod`) to avoid `ZMod ECDSAAdd.p` numeral reduction! -/
private theorem mod_divPre_arith (pMod : Nat) [NeZero pMod] (X Y k k0 : Nat) (hY : Y < pMod) (hk0 : k0 < pMod) :
    ((((k0 + pMod - Y) % pMod + X * k) % pMod) + (if k0 = 0 then 0 else pMod - k0)) % pMod =
      (X * k + pMod - Y) % pMod := by
  have hcast : (((((k0 + pMod - Y) % pMod + X * k) % pMod + (if k0 = 0 then 0 else pMod - k0) : Nat) : ZMod pMod)) =
      ((X * k + pMod - Y : Nat) : ZMod pMod) := by
    have hsub1 : ((k0 + pMod - Y : Nat) : ZMod pMod) = (k0 : ZMod pMod) - (Y : ZMod pMod) := by
      rw [Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_self]; ring
    have hsub2 : ((X * k + pMod - Y : Nat) : ZMod pMod) = (X : ZMod pMod) * (k : ZMod pMod) - (Y : ZMod pMod) := by
      rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_mul, ZMod.natCast_self]; ring
    have hneg : ((if k0 = 0 then 0 else pMod - k0 : Nat) : ZMod pMod) = -(k0 : ZMod pMod) := by
      split_ifs with h0
      · simp [h0]
      · rw [Nat.cast_sub (by omega), ZMod.natCast_self]; ring
    rw [Nat.cast_add, ZMod.natCast_mod, Nat.cast_add, ZMod.natCast_mod, Nat.cast_mul, hsub1, hsub2, hneg]; ring
  have hv := congrArg ZMod.val hcast
  simpa only [ZMod.val_natCast] using hv

private theorem mod_mulPost_arith (pMod : Nat) [NeZero pMod] (X Y k k0 : Nat) (hY : Y < pMod) (hk : k < pMod) :
    (k0 + pMod - (((Y + k0) % pMod + X * (if k = 0 then 0 else pMod - k)) % pMod)) % pMod =
      (X * k + pMod - Y) % pMod := by
  have hp_pos : 0 < pMod := NeZero.pos pMod
  let y2 := ((Y + k0) % pMod + X * (if k = 0 then 0 else pMod - k)) % pMod
  have hy2 : y2 < pMod := Nat.mod_lt _ hp_pos
  have hcast : ((k0 + pMod - y2 : Nat) : ZMod pMod) = ((X * k + pMod - Y : Nat) : ZMod pMod) := by
    have hsub1 : ((k0 + pMod - y2 : Nat) : ZMod pMod) = (k0 : ZMod pMod) - (y2 : ZMod pMod) := by
      rw [Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_self]; ring
    have hsub2 : ((X * k + pMod - Y : Nat) : ZMod pMod) = (X : ZMod pMod) * (k : ZMod pMod) - (Y : ZMod pMod) := by
      rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_mul, ZMod.natCast_self]; ring
    have hneg : ((if k = 0 then 0 else pMod - k : Nat) : ZMod pMod) = -(k : ZMod pMod) := by
      split_ifs with h0
      · simp [h0]
      · rw [Nat.cast_sub (by omega), ZMod.natCast_self]; ring
    rw [hsub1, hsub2]; dsimp only [y2]
    rw [ZMod.natCast_mod, Nat.cast_add, ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul, hneg]; ring
  have hv := congrArg ZMod.val hcast
  simpa only [ZMod.val_natCast] using hv

/-- Exact simulation of `yBlindDivPre`: maps `yReg` from `Y` to `(k * X + p - Y) % p` (`k * X - Y mod p`)! -/
theorem yBlindDivPre_sim {n s : Nat} (q y cl0 cl1 : Wire) (hne : cl0 ≠ cl1) (fk fw : Nat)
    (xReg tmp yReg carry : List Wire) (cout cin zpad : Wire)
    (hfk : fk ≤ 256) (hfw_lo : 34 ≤ fw) (hfw_hi : 2 * fw ≤ 256)
    (hx : xReg.length = 256) (htmp : tmp.length = 256) (hy : yReg.length = 256) (hcar : carry.length = 256)
    (hnd : (q :: y :: cl0 :: cl1 :: cout :: cin :: zpad :: (xReg ++ tmp ++ yReg ++ carry)).Nodup)
    (kVec k0Vec : ClVec 256 s) (read : ConstantBit n → Bool) (h : Fin s → Bool)
    (hk_lt : clVecVal kVec h < ECDSAAdd.p) (hk0_lt : clVecVal k0Vec h < ECDSAAdd.p) :
    CatHistSim y read (yBlindDivPre (n := n) q y cl0 cl1 fk fw xReg tmp yReg carry cout cin zpad htmp kVec k0Vec) h
      (fun _ => True)
      (fun _ st =>
        st q = false ∧ st y = false ∧ st cl0 = false ∧ st cl1 = false ∧
        st cout = false ∧ st cin = false ∧ st zpad = false ∧
        (∀ w ∈ tmp, st w = false) ∧ (∀ w ∈ carry, st w = false) ∧
        ECDSAAdd.regValue yReg st < ECDSAAdd.p ∧
        GoodYBlindDivPre fk fw xReg (clVecVal kVec h) (clVecVal k0Vec h) (ECDSAAdd.regValue yReg st) st)
      (fun _ st =>
        setRegVal yReg ((ECDSAAdd.regValue xReg st * clVecVal kVec h + ECDSAAdd.p - ECDSAAdd.regValue yReg st) % ECDSAAdd.p) st)
      (fun _ _ => false) := by
  have hcnt := List.nodup_iff_count.mp hnd
  have hy_nd : yReg.Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have := hcnt u; simp only [List.count_cons, List.count_append] at this ⊢; omega
  have hcl0y : cl0 ≠ y := by intro e; subst e; have := hcnt cl0; simp only [List.count_cons, beq_self_eq_true, if_true] at this; omega
  have hcl1y : cl1 ≠ y := by intro e; subst e; have := hcnt cl1; simp only [List.count_cons, beq_self_eq_true, if_true] at this; omega
  have hnd_win : (q :: y :: cout :: cin :: zpad :: (tmp ++ yReg ++ carry)).Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have := hcnt u; simp only [List.count_cons, List.count_append] at this ⊢; omega
  have hnot_y : ∀ u ∈ q :: y :: cl0 :: cl1 :: cout :: cin :: zpad :: (xReg ++ tmp ++ carry), u ∉ yReg := fun u hu hmy => by
    have h1 := List.count_pos_iff.mpr hu; have h2 := List.count_pos_iff.mpr hmy; have h3 := hcnt u
    simp only [List.count_cons, List.count_append] at h1 h3; omega
  have hch_len : ∀ ch ∈ split6_4 xReg, ch.2.length ≤ 256 := fun ch hch =>
    (split6_4_chunk_props xReg ch hch).1.trans (by decide)
  have hch_nd : ∀ ch ∈ split6_4 xReg,
      (q :: y :: cl0 :: cl1 :: cout :: cin :: zpad :: ch.1 :: (ch.2 ++ tmp ++ yReg ++ carry)).Nodup := by
    intro ch hch; apply List.nodup_iff_count.mpr; intro u
    have h1 := (split6_4_chunk_props xReg ch hch).2 u; have h2 := hcnt u
    simp only [List.count_cons, List.count_append] at h1 h2 ⊢; omega
  have hx_congr : ∀ (v : Nat) (st : BasisState), ECDSAAdd.regValue xReg (setRegVal yReg v st) = ECDSAAdd.regValue xReg st :=
    fun v st => ECDSAAdd.Arithmetic.regValue_congr xReg _ _ (fun u hu => setRegVal_outside yReg v st u (hnot_y u (by simp [hu])))
  have hgc_congr : ∀ (bVal yVal newY : Nat) (st : BasisState),
      GoodChunks fk fw (split6_4 xReg) bVal yVal (setRegVal yReg newY st) ↔
      GoodChunks fk fw (split6_4 xReg) bVal yVal st := by
    have haux : ∀ (l : List (Wire × List Wire)), (∀ ch ∈ l, ∀ w ∈ ch.1 :: ch.2, w ∉ yReg) →
        ∀ (bVal yVal newY : Nat) (st : BasisState),
          GoodChunks fk fw l bVal yVal (setRegVal yReg newY st) ↔ GoodChunks fk fw l bVal yVal st := by
      intro l; induction l with
      | nil => intro _ _ _ _ _; rfl
      | cons ch tl ih =>
        intro hdisj bVal yVal newY st
        have hm := msbVal_congr (ch.1 :: ch.2) _ st (fun w hw => setRegVal_outside yReg newY st w (hdisj ch List.mem_cons_self w hw))
        simp only [GoodChunks, hm]
        exact and_congr_right (fun _ => ih (fun c hc => hdisj c (List.mem_cons_of_mem _ hc)) _ _ newY st)
    refine haux (split6_4 xReg) (fun ch hch w hw => ?_)
    have h1 := (split6_4_chunk_props xReg ch hch).2 w; have h2 := List.count_pos_iff.mpr hw
    exact hnot_y w (by simp [List.count_pos_iff.mp (show 0 < xReg.count w by omega)])
  let s1 := s + exactRSubMeas tmp yReg carry cout cin zpad
  let s2 := s1 + chunksTotalLen fk fw tmp yReg carry cout cin zpad (split6_4 xReg)
  let s3 := s2 + 3330
  have hp1 := yBlindExactRSub_sim (n := n) q y tmp yReg carry cout cin zpad htmp hy hcar k0Vec hnd_win read h hk0_lt
  have hp12 : CatHistSim y read
      ((yBlindExactRSub q y tmp yReg carry cout cin zpad htmp k0Vec).append
        (yBlindChunksLoop q y cl0 cl1 fk fw tmp yReg carry cout cin zpad (split6_4 xReg) s1 (castVec (by omega) kVec))) h
      (fun _ => True)
      (fun _ st =>
        st q = false ∧ st y = false ∧ st cl0 = false ∧ st cl1 = false ∧
        st cout = false ∧ st cin = false ∧ st zpad = false ∧
        (∀ w ∈ tmp, st w = false) ∧ (∀ w ∈ carry, st w = false) ∧
        ECDSAAdd.regValue yReg st < ECDSAAdd.p ∧
        GoodYBlindDivPre fk fw xReg (clVecVal kVec h) (clVecVal k0Vec h) (ECDSAAdd.regValue yReg st) st)
      (fun _ st =>
        setRegVal yReg (((clVecVal k0Vec h + ECDSAAdd.p - ECDSAAdd.regValue yReg st) % ECDSAAdd.p +
          ECDSAAdd.regValue xReg st * clVecVal kVec h) % ECDSAAdd.p) st)
      (fun _ _ => false) := by
    refine CatHistSim.seq hp1
      (fun h1 hpr1 _ => yBlindChunksLoop_sim q y cl0 cl1 hne fk fw tmp yReg carry cout cin zpad
        hfk hfw_lo hfw_hi htmp hy hcar hy_nd (split6_4 xReg) hch_len hch_nd read s1 (castVec (by omega) kVec) h1
        (by rw [clVecVal_castVec (show s ≤ s1 by omega) kVec h h1 hpr1]; exact hk_lt))
      (fun _ _ _ _ _ _ => trivial)
      (fun _ _ st _ _ ⟨hq0, hy0, _, _, hco, hci, _, htmp0, hca, hylt, _⟩ => ⟨hq0, hy0, hco, hci, htmp0, hca, hylt⟩)
      (fun h1 _ st hpr1 _ _ ⟨hq0, hy0, hc0, hc1, hco, hci, hzp, htmp0, hca, hylt, hgood⟩ => by
        have hk1 : clVecVal (castVec (show s ≤ s1 by omega) kVec) h1 = clVecVal kVec h :=
          clVecVal_castVec (show s ≤ s1 by omega) kVec h h1 hpr1
        let y1 := (clVecVal k0Vec h + ECDSAAdd.p - ECDSAAdd.regValue yReg st) % ECDSAAdd.p
        have hy1_lt : y1 < ECDSAAdd.p := Nat.mod_lt _ p_pos
        have hry : ECDSAAdd.regValue yReg (setRegVal yReg y1 st) = y1 := by
          rw [setRegVal_regValue yReg hy_nd, hy, Nat.mod_eq_of_lt (hy1_lt.trans p_lt_two256)]
        refine ⟨by rw [setRegVal_outside yReg _ st q (hnot_y q (by simp))]; exact hq0,
          by rw [setRegVal_outside yReg _ st y (hnot_y y (by simp))]; exact hy0,
          by rw [setRegVal_outside yReg _ st cl0 (hnot_y cl0 (by simp))]; exact hc0,
          by rw [setRegVal_outside yReg _ st cl1 (hnot_y cl1 (by simp))]; exact hc1,
          by rw [setRegVal_outside yReg _ st cout (hnot_y cout (by simp))]; exact hco,
          by rw [setRegVal_outside yReg _ st cin (hnot_y cin (by simp))]; exact hci,
          by rw [setRegVal_outside yReg _ st zpad (hnot_y zpad (by simp))]; exact hzp,
          fun w hw => by rw [setRegVal_outside yReg _ st w (hnot_y w (by simp [hw]))]; exact htmp0 w hw,
          fun w hw => by rw [setRegVal_outside yReg _ st w (hnot_y w (by simp [hw]))]; exact hca w hw,
          hry.symm ▸ hy1_lt,
          by rw [hk1, hry, hgc_congr]; exact hgood.1⟩)
      (fun h1 _ st hpr1 _ _ _ _ => by
        have hk1 : clVecVal (castVec (show s ≤ s1 by omega) kVec) h1 = clVecVal kVec h :=
          clVecVal_castVec (show s ≤ s1 by omega) kVec h h1 hpr1
        let y1 := (clVecVal k0Vec h + ECDSAAdd.p - ECDSAAdd.regValue yReg st) % ECDSAAdd.p
        have hy1_lt : y1 < ECDSAAdd.p := Nat.mod_lt _ p_pos
        have hry : ECDSAAdd.regValue yReg (setRegVal yReg y1 st) = y1 := by
          rw [setRegVal_regValue yReg hy_nd, hy, Nat.mod_eq_of_lt (hy1_lt.trans p_lt_two256)]
        refine ⟨?_, rfl⟩
        rw [setRegVal_setRegVal yReg hy_nd, hry, hk1, split6_4_chunksVal xReg hx, hx_congr])
  have hp123 : CatHistSim y read
      (((yBlindExactRSub q y tmp yReg carry cout cin zpad htmp k0Vec).append
        (yBlindChunksLoop q y cl0 cl1 fk fw tmp yReg carry cout cin zpad (split6_4 xReg) s1 (castVec (by omega) kVec))).append
        (clNegModP cl0 cl1 s2 (castVec (by omega) k0Vec))) h
      (fun h3 => clVecVal (clNegModPOut s2) h3 = if clVecVal k0Vec h = 0 then 0 else ECDSAAdd.p - clVecVal k0Vec h)
      (fun _ st =>
        st q = false ∧ st y = false ∧ st cl0 = false ∧ st cl1 = false ∧
        st cout = false ∧ st cin = false ∧ st zpad = false ∧
        (∀ w ∈ tmp, st w = false) ∧ (∀ w ∈ carry, st w = false) ∧
        ECDSAAdd.regValue yReg st < ECDSAAdd.p ∧
        GoodYBlindDivPre fk fw xReg (clVecVal kVec h) (clVecVal k0Vec h) (ECDSAAdd.regValue yReg st) st)
      (fun _ st =>
        setRegVal yReg (((clVecVal k0Vec h + ECDSAAdd.p - ECDSAAdd.regValue yReg st) % ECDSAAdd.p +
          ECDSAAdd.regValue xReg st * clVecVal kVec h) % ECDSAAdd.p) st)
      (fun _ _ => false) := by
    refine CatHistSim.seq (V2 := fun _ _ st => st cl0 = false ∧ st cl1 = false) hp12
      (fun h2 _ _ => CatHistSim.ofClSpec hcl0y hcl1y (clNegModP_spec (n := n) cl0 cl1 hne s2 (castVec (by omega) k0Vec)) read h2)
      (fun h2 h3 hpr2 _ _ hneg => by
        have hk2 : clVecVal (castVec (show s ≤ s2 by omega) k0Vec) h2 = clVecVal k0Vec h :=
          clVecVal_castVec (show s ≤ s2 by omega) k0Vec h h2 hpr2
        rw [← hk2]; exact hneg (hk2.symm ▸ hk0_lt))
      (fun _ _ _ _ _ hv => hv)
      (fun _ _ st _ _ _ ⟨_, _, hc0, hc1, _, _, _, _, _, _, _⟩ =>
        And.intro
          (by rw [setRegVal_outside yReg _ st cl0 (hnot_y cl0 (by simp))]; exact hc0)
          (by rw [setRegVal_outside yReg _ st cl1 (hnot_y cl1 (by simp))]; exact hc1))
      (fun _ _ _ _ _ _ _ _ => ⟨rfl, rfl⟩)
  have hp1234 : CatHistSim y read
      ((((yBlindExactRSub q y tmp yReg carry cout cin zpad htmp k0Vec).append
        (yBlindChunksLoop q y cl0 cl1 fk fw tmp yReg carry cout cin zpad (split6_4 xReg) s1 (castVec (by omega) kVec))).append
        (clNegModP cl0 cl1 s2 (castVec (by omega) k0Vec))).append
        (yBlindAddConst q y fk fw tmp yReg carry cout cin zpad (vec256ToTmp htmp (clNegModPOut s2)))) h
      (fun _ => True)
      (fun _ st =>
        st q = false ∧ st y = false ∧ st cl0 = false ∧ st cl1 = false ∧
        st cout = false ∧ st cin = false ∧ st zpad = false ∧
        (∀ w ∈ tmp, st w = false) ∧ (∀ w ∈ carry, st w = false) ∧
        ECDSAAdd.regValue yReg st < ECDSAAdd.p ∧
        GoodYBlindDivPre fk fw xReg (clVecVal kVec h) (clVecVal k0Vec h) (ECDSAAdd.regValue yReg st) st)
      (fun _ st =>
        setRegVal yReg ((ECDSAAdd.regValue xReg st * clVecVal kVec h + ECDSAAdd.p - ECDSAAdd.regValue yReg st) % ECDSAAdd.p) st)
      (fun _ _ => false) := by
    have hneg_lt : (if clVecVal k0Vec h = 0 then 0 else ECDSAAdd.p - clVecVal k0Vec h) < ECDSAAdd.p := by
      split_ifs with h0
      · exact p_pos
      · omega
    refine CatHistSim.seq hp123
      (fun h3 _ hneg => yBlindAddConst_sim q y fk fw tmp yReg carry cout cin zpad
        (vec256ToTmp htmp (clNegModPOut s2)) hfk hfw_lo hfw_hi htmp hy hcar hnd_win read h3
        (by rw [clVecVal_vec256ToTmp, hneg]; exact hneg_lt))
      (fun _ _ _ _ _ _ => trivial)
      (fun _ _ _ _ _ hv => hv)
      (fun h3 _ st _ _ hneg ⟨hq0, hy0, _, _, hco, hci, hzp, htmp0, hca, _, hgood⟩ => by
        let y2 := ((clVecVal k0Vec h + ECDSAAdd.p - ECDSAAdd.regValue yReg st) % ECDSAAdd.p +
          ECDSAAdd.regValue xReg st * clVecVal kVec h) % ECDSAAdd.p
        have hy2_lt : y2 < ECDSAAdd.p := Nat.mod_lt _ p_pos
        have hry : ECDSAAdd.regValue yReg (setRegVal yReg y2 st) = y2 := by
          rw [setRegVal_regValue yReg hy_nd, hy, Nat.mod_eq_of_lt (hy2_lt.trans p_lt_two256)]
        refine ⟨by rw [setRegVal_outside yReg _ st q (hnot_y q (by simp))]; exact hq0,
          by rw [setRegVal_outside yReg _ st y (hnot_y y (by simp))]; exact hy0,
          by rw [setRegVal_outside yReg _ st cout (hnot_y cout (by simp))]; exact hco,
          by rw [setRegVal_outside yReg _ st cin (hnot_y cin (by simp))]; exact hci,
          by rw [setRegVal_outside yReg _ st zpad (hnot_y zpad (by simp))]; exact hzp,
          fun w hw => by rw [setRegVal_outside yReg _ st w (hnot_y w (by simp [hw]))]; exact htmp0 w hw,
          fun w hw => by rw [setRegVal_outside yReg _ st w (hnot_y w (by simp [hw]))]; exact hca w hw,
          hry.symm ▸ hy2_lt,
          by rw [clVecVal_vec256ToTmp, hneg, hry]; exact hgood.2⟩)
      (fun h3 _ st _ _ hneg _ ⟨_, _, _, _, _, _, _, _, _, hylt, _⟩ => by
        let y2 := ((clVecVal k0Vec h + ECDSAAdd.p - ECDSAAdd.regValue yReg st) % ECDSAAdd.p +
          ECDSAAdd.regValue xReg st * clVecVal kVec h) % ECDSAAdd.p
        have hy2_lt : y2 < ECDSAAdd.p := Nat.mod_lt _ p_pos
        have hry : ECDSAAdd.regValue yReg (setRegVal yReg y2 st) = y2 := by
          rw [setRegVal_regValue yReg hy_nd, hy, Nat.mod_eq_of_lt (hy2_lt.trans p_lt_two256)]
        haveI : NeZero ECDSAAdd.p := ⟨Nat.ne_of_gt p_pos⟩
        have hmod := mod_divPre_arith ECDSAAdd.p (ECDSAAdd.regValue xReg st) (ECDSAAdd.regValue yReg st)
          (clVecVal kVec h) (clVecVal k0Vec h) hylt hk0_lt
        refine ⟨?_, rfl⟩
        rw [setRegVal_setRegVal yReg hy_nd, hry, clVecVal_vec256ToTmp, hneg]; exact congrArg (setRegVal yReg · st) hmod)
  unfold yBlindDivPre
  exact (CatHistSim.castEnd _ hp1234).weaken (fun _ _ _ => trivial) (fun _ _ _ hv => hv) (fun _ _ _ _ _ => ⟨rfl, rfl⟩)

/-- Endpoint increment of `yBlindMulPost`: `addConst(k0) ; negModP(k) ; chunks(-k) ; rsub(k0)`. -/
def yBlindMulPostLen (fk fw : Nat) (xReg tmp yReg carry : List Wire) (cout cin zpad : Wire) : Nat :=
  winAddMeas fk fw tmp yReg carry cout cin zpad +
  3330 +
  chunksTotalLen fk fw tmp yReg carry cout cin zpad (split6_4 xReg) +
  exactRSubMeas tmp yReg carry cout cin zpad

attribute [local irreducible] yBlindMulPostLen

/-- Post-MUL Y-unblinding: exact inverse of `yBlindDivPre`!
    Transforms `(X, (k * X - Y) % p) ↦ (X, Y)` using coins `(k, k0)`.
    Stage 1: `Y' ← (k * X - Y + k0) % p` (`yBlindAddConst k0`).
    Stage 2: `negK ← (-k) % p` (`clNegModP`, `0` Tof).
    Stage 3: `Y' ← (k0 - Y) % p` (`yBlindChunksLoop negK`).
    Stage 4: `Y' ← Y` (exact `yBlindExactRSub k0`, `0` failure!). -/
def yBlindMulPost {n s : Nat} (q y cl0 cl1 : Wire) (fk fw : Nat)
    (xReg tmp yReg carry : List Wire) (cout cin zpad : Wire)
    (htmp : tmp.length = 256) (kVec k0Vec : ClVec 256 s) :
    Straight n s (s + yBlindMulPostLen fk fw xReg tmp yReg carry cout cin zpad) :=
  let s1 := s + winAddMeas fk fw tmp yReg carry cout cin zpad
  let p1 : Straight n s s1 := yBlindAddConst q y fk fw tmp yReg carry cout cin zpad (vec256ToTmp htmp k0Vec)
  let s2 := s1 + 3330
  let p2 : Straight n s1 s2 := clNegModP cl0 cl1 s1 (castVec (by omega) kVec)
  let s3 := s2 + chunksTotalLen fk fw tmp yReg carry cout cin zpad (split6_4 xReg)
  let p3 : Straight n s2 s3 := yBlindChunksLoop q y cl0 cl1 fk fw tmp yReg carry cout cin zpad (split6_4 xReg) s2 (clNegModPOut s1)
  let p4 : Straight n s3 (s3 + exactRSubMeas tmp yReg carry cout cin zpad) :=
    yBlindExactRSub q y tmp yReg carry cout cin zpad htmp (castVec (by omega) k0Vec)
  castStraight (by unfold yBlindMulPostLen; omega) (((p1.append p2).append p3).append p4)

/-- Goodness predicate for `yBlindMulPost` on input `yIn = (k * X - Y) % p`. -/
def GoodYBlindMulPost (fk fw : Nat) (xReg : List Wire) (kVal k0Val yIn : Nat) (st : BasisState) : Prop :=
  let y1 := (yIn + k0Val) % ECDSAAdd.p
  let negK := if kVal = 0 then 0 else ECDSAAdd.p - kVal
  GoodWindowedAdd fk fw k0Val yIn ∧
  GoodChunks fk fw (split6_4 xReg) negK y1 st

theorem yBlindMulPost_wf {n s : Nat} (q y cl0 cl1 : Wire) (hne : cl0 ≠ cl1) (fk fw : Nat)
    (xReg tmp yReg carry : List Wire) (cout cin zpad : Wire)
    (hfk : fk ≤ 256) (hfw_lo : 1 ≤ fw) (hfw_hi : 2 * fw ≤ 256)
    (htmp : tmp.length = 256) (hy : yReg.length = 256) (hcar : carry.length = 256)
    (hnd : (q :: y :: cl0 :: cl1 :: cout :: cin :: zpad :: (xReg ++ tmp ++ yReg ++ carry)).Nodup)
    (kVec k0Vec : ClVec 256 s) :
    (yBlindMulPost (n := n) q y cl0 cl1 fk fw xReg tmp yReg carry cout cin zpad htmp kVec k0Vec).WellFormed := by
  have hcnt := List.nodup_iff_count.mp hnd
  have hnd_win : (q :: y :: cout :: cin :: zpad :: (tmp ++ yReg ++ carry)).Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have := hcnt u
    simp only [List.count_cons, List.count_append] at this ⊢; omega
  have hch_len : ∀ ch ∈ split6_4 xReg, ch.2.length ≤ 256 := fun ch hch =>
    (split6_4_chunk_props xReg ch hch).1.trans (by decide)
  have hch_nd : ∀ ch ∈ split6_4 xReg,
      (q :: y :: cl0 :: cl1 :: cout :: cin :: zpad :: ch.1 :: (ch.2 ++ tmp ++ yReg ++ carry)).Nodup := by
    intro ch hch; apply List.nodup_iff_count.mpr; intro u
    have h1 := (split6_4_chunk_props xReg ch hch).2 u; have h2 := hcnt u
    simp only [List.count_cons, List.count_append] at h1 h2 ⊢; omega
  unfold yBlindMulPost
  have hcast : ∀ {e1 e2} (heq : e1 = e2) (p : Straight n s e1), p.WellFormed → (castStraight heq p).WellFormed := by
    intro e1 e2 heq p hp; subst heq; exact hp
  obtain ⟨_, hsd2, _, _⟩ := (clNegModP_spec (n := n) cl0 cl1 hne
    (s + winAddMeas fk fw tmp yReg carry cout cin zpad) (castVec (by omega) kVec)).exists_eval
  exact hcast _ _ (straight_append_wf
    (straight_append_wf
      (straight_append_wf
        (yBlindAddConst_wf q y fk fw tmp yReg carry cout cin zpad _ hfk hfw_lo hfw_hi htmp hy hcar hnd_win)
        hsd2.wf)
      (yBlindChunksLoop_wf q y cl0 cl1 hne fk fw tmp yReg carry cout cin zpad hfk hfw_lo hfw_hi htmp hy hcar _ hch_len hch_nd _ _))
    (yBlindExactRSub_wf q y tmp yReg carry cout cin zpad htmp _ hnd_win))

theorem yBlindMulPost_tCount {n s : Nat} (q y cl0 cl1 : Wire) (hne : cl0 ≠ cl1) (fk fw : Nat)
    (xReg tmp yReg carry : List Wire) (cout cin zpad : Wire)
    (hfk : fk ≤ 256) (hfw_lo : 1 ≤ fw) (hfw_hi : 2 * fw ≤ 256)
    (htmp : tmp.length = 256) (hy : yReg.length = 256) (hcar : carry.length = 256)
    (kVec k0Vec : ClVec 256 s) (read : ConstantBit n → Bool) (h : Fin s → Bool) :
    ((yBlindMulPost (n := n) q y cl0 cl1 fk fw xReg tmp yReg carry cout cin zpad htmp kVec k0Vec).instantiate read h).tCount ≤
      4 * (256 + (fw - 1) + fk) + 43 * (8 * 62 + 4 * (256 + (fw - 1) + fk)) + 4 * 766 := by
  have hcast : ∀ {e1 e2} (heq : e1 = e2) (p : Straight n s e1),
      ((castStraight heq p).instantiate read h).tCount = (p.instantiate read h).tCount := by
    intro e1 e2 heq p; subst heq; rfl
  unfold yBlindMulPost; rw [hcast]
  have hch_len : ∀ ch ∈ split6_4 xReg, ch.2.length ≤ 256 := fun ch hch =>
    (split6_4_chunk_props xReg ch hch).1.trans (by decide)
  let s1 := s + winAddMeas fk fw tmp yReg carry cout cin zpad
  let s2 := s1 + 3330
  let s3 := s2 + chunksTotalLen fk fw tmp yReg carry cout cin zpad (split6_4 xReg)
  have h1 := yBlindAddConst_tCount (n := n) q y fk fw tmp yReg carry cout cin zpad (vec256ToTmp htmp k0Vec) hfk hfw_lo hfw_hi htmp hy hcar read h
  have h2 : ∀ h1 : Fin s1 → Bool,
      ((clNegModP (n := n) cl0 cl1 s1 (castVec (by omega) kVec)).instantiate read h1).tCount ≤ 0 := fun h1 => by
    obtain ⟨_, hsd, _, _⟩ := (clNegModP_spec (n := n) cl0 cl1 hne s1 (castVec (by omega) kVec)).exists_eval; rw [hsd.t0]
  have h3 : ∀ h2 : Fin s2 → Bool,
      ((yBlindChunksLoop (n := n) q y cl0 cl1 fk fw tmp yReg carry cout cin zpad (split6_4 xReg) s2 (clNegModPOut s1)).instantiate read h2).tCount ≤
      43 * (8 * 62 + 4 * (256 + (fw - 1) + fk)) := fun h2 =>
    (yBlindChunksLoop_tCount q y cl0 cl1 hne fk fw tmp yReg carry cout cin zpad hfk hfw_lo hfw_hi htmp hy hcar (split6_4 xReg) hch_len read s2 (clNegModPOut s1) h2).trans
      (split6_4_tSum_le fk fw xReg)
  have h4 : ∀ h3 : Fin s3 → Bool,
      ((yBlindExactRSub (n := n) q y tmp yReg carry cout cin zpad htmp (castVec (by omega) k0Vec)).instantiate read h3).tCount ≤ 4 * 766 :=
    fun h3 => yBlindExactRSub_tCount q y tmp yReg carry cout cin zpad htmp hy hcar _ read h3
  have h12 := straight_append_tCount_le _ _ read h _ _ h1 h2
  have h123 := straight_append_tCount_le _ _ read h _ _ h12 h3
  exact (straight_append_tCount_le _ _ read h _ _ h123 h4).trans (by omega)

theorem yBlindMulPost_removed {n s : Nat} (q y cl0 cl1 : Wire) (hne : cl0 ≠ cl1) (fk fw : Nat)
    (xReg tmp yReg carry : List Wire) (cout cin zpad : Wire)
    (htmp : tmp.length = 256) (hcar : carry.length = 256) (kVec k0Vec : ClVec 256 s) :
    removed 21 (yBlindMulPost (n := n) q y cl0 cl1 fk fw xReg tmp yReg carry cout cin zpad htmp kVec k0Vec) = 0 := by
  have hcast : ∀ {e1 e2} (heq : e1 = e2) (p : Straight n s e1), removed 21 (castStraight heq p) = removed 21 p := by
    intro e1 e2 heq p; subst heq; rfl
  unfold yBlindMulPost; rw [hcast]
  have hch_len : ∀ ch ∈ split6_4 xReg, ch.2.length ≤ 256 := fun ch hch =>
    (split6_4_chunk_props xReg ch hch).1.trans (by decide)
  obtain ⟨_, hsd2, _, _⟩ := (clNegModP_spec (n := n) cl0 cl1 hne _ _).exists_eval
  rw [YBlindingQrom.straight_append_removed, YBlindingQrom.straight_append_removed, YBlindingQrom.straight_append_removed,
    yBlindAddConst_removed, hsd2.rem0,
    yBlindChunksLoop_removed q y cl0 cl1 hne fk fw tmp yReg carry cout cin zpad hcar _ hch_len _ _,
    yBlindExactRSub_removed]

theorem yBlindMulPost_wires {n s : Nat} (q y cl0 cl1 : Wire) (hne : cl0 ≠ cl1) (fk fw : Nat)
    (xReg tmp yReg carry S : List Wire) (cout cin zpad : Wire)
    (hfk : fk ≤ 256) (hfw_lo : 1 ≤ fw) (hfw_hi : 2 * fw ≤ 256)
    (htmp : tmp.length = 256) (hy : yReg.length = 256) (hcar : carry.length = 256)
    (kVec k0Vec : ClVec 256 s)
    (hq : q ∈ S) (hyS : y ∈ S) (hcl0 : cl0 ∈ S) (hcl1 : cl1 ∈ S) (hx : xReg ⊆ S)
    (hsub : (cout :: cin :: zpad :: (tmp ++ yReg ++ carry)) ⊆ S) :
    ChallengeMigration.straightWires
      (yBlindMulPost (n := n) q y cl0 cl1 fk fw xReg tmp yReg carry cout cin zpad htmp kVec k0Vec) ⊆ S := by
  have hcast : ∀ {e1 e2} (heq : e1 = e2) (p : Straight n s e1),
      ChallengeMigration.straightWires (castStraight heq p) = ChallengeMigration.straightWires p := by
    intro e1 e2 heq p; subst heq; rfl
  unfold yBlindMulPost; rw [hcast]
  have hch_len : ∀ ch ∈ split6_4 xReg, ch.2.length ≤ 256 := fun ch hch =>
    (split6_4_chunk_props xReg ch hch).1.trans (by decide)
  have hch_sub : ∀ ch ∈ split6_4 xReg, ch.1 ∈ S ∧ ch.2 ⊆ S := by
    intro ch hch; have hcnt := (split6_4_chunk_props xReg ch hch).2
    constructor
    · apply hx; apply List.count_pos_iff.mp
      have := hcnt ch.1; simp only [List.count_cons, beq_self_eq_true, if_true] at this; omega
    · intro u hu; apply hx; apply List.count_pos_iff.mp
      have h1 := List.count_pos_iff.mpr hu; have h2 := hcnt u; simp only [List.count_cons] at h2; omega
  obtain ⟨_, hsd2, _, _⟩ := (clNegModP_spec (n := n) cl0 cl1 hne _ _).exists_eval
  intro u hu
  rw [straightWires_append, List.mem_append] at hu
  rcases hu with hu | hu
  · rw [straightWires_append, List.mem_append] at hu
    rcases hu with hu | hu
    · rw [straightWires_append, List.mem_append] at hu
      rcases hu with hu | hu
      · exact yBlindAddConst_wires q y fk fw tmp yReg carry S cout cin zpad _ hfk hfw_lo hfw_hi htmp hy hcar hq hyS hsub hu
      · have hm := hsd2.wires hu; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm; rcases hm with rfl | rfl <;> assumption
    · exact yBlindChunksLoop_wires q y cl0 cl1 hne fk fw tmp yReg carry S cout cin zpad hfk hfw_lo hfw_hi htmp hy hcar hq hyS hcl0 hcl1 hsub _ hch_len hch_sub _ _ hu
  · exact yBlindExactRSub_wires q y tmp yReg carry S cout cin zpad htmp _ hq hyS hsub hu

theorem yBlindMulPost_slots {n s : Nat} (q y cl0 cl1 : Wire) (hne : cl0 ≠ cl1) (fk fw : Nat)
    (xReg tmp yReg carry : List Wire) (cout cin zpad : Wire)
    (hfk : fk ≤ 256) (hfw_lo : 1 ≤ fw) (hfw_hi : 2 * fw ≤ 256)
    (htmp : tmp.length = 256) (hy : yReg.length = 256) (hcar : carry.length = 256)
    (kVec k0Vec : ClVec 256 s) :
    (yBlindMulPost (n := n) q y cl0 cl1 fk fw xReg tmp yReg carry cout cin zpad htmp kVec k0Vec).gateSlots ≤
      (2 * 256 + 12 * (12 * 257 + 14 * fw + 12 * fk + 4) + 72 * (256 + (fw - 1) + fk)) +
      6 * 3330 +
      43 * (6 * (256 + 3589 * 64) + (64 * 256 + 100 * 63) +
        (12 * (12 * 257 + 14 * fw + 12 * fk + 4) + 72 * (256 + (fw - 1) + fk)) +
        (6 * (64 * 513) + 3 * 64 + 100 * 63) + 6 * (3589 * 6)) +
      (2 * 256 + 12 * (66 * 256 + 37) + 72 * 766) := by
  have hcast : ∀ {e1 e2} (heq : e1 = e2) (p : Straight n s e1), (castStraight heq p).gateSlots = p.gateSlots := by
    intro e1 e2 heq p; subst heq; rfl
  unfold yBlindMulPost; rw [hcast, straight_append_gateSlots, straight_append_gateSlots, straight_append_gateSlots]
  have hch_len : ∀ ch ∈ split6_4 xReg, ch.2.length ≤ 256 := fun ch hch =>
    (split6_4_chunk_props xReg ch hch).1.trans (by decide)
  let s1 := s + winAddMeas fk fw tmp yReg carry cout cin zpad
  let s2 := s1 + 3330
  have h1 := yBlindAddConst_slots (n := n) q y fk fw tmp yReg carry cout cin zpad (vec256ToTmp htmp k0Vec) hfk hfw_lo hfw_hi htmp hy hcar
  have h2 := (clNegModP_spec (n := n) cl0 cl1 hne s1 (castVec (by omega) kVec)).slots
  have h3 := (yBlindChunksLoop_slots (n := n) q y cl0 cl1 hne fk fw tmp yReg carry cout cin zpad hfk hfw_lo hfw_hi htmp hy hcar (split6_4 xReg) hch_len s2 (clNegModPOut s1)).trans
    (split6_4_slots_le fk fw xReg)
  have h4 := yBlindExactRSub_slots (n := n) (s := s2 + chunksTotalLen fk fw tmp yReg carry cout cin zpad (split6_4 xReg))
    q y tmp yReg carry cout cin zpad htmp hy hcar (castVec (by omega) k0Vec)
  dsimp only [s1, s2] at h2 h3 h4
  omega

/-- Exact simulation of `yBlindMulPost`: maps `yReg` from `yIn` to `(k * X + p - yIn) % p`!
    In particular, when `yIn = (k * X + p - Y) % p`, the output is EXACTLY `Y`! -/
theorem yBlindMulPost_sim {n s : Nat} (q y cl0 cl1 : Wire) (hne : cl0 ≠ cl1) (fk fw : Nat)
    (xReg tmp yReg carry : List Wire) (cout cin zpad : Wire)
    (hfk : fk ≤ 256) (hfw_lo : 34 ≤ fw) (hfw_hi : 2 * fw ≤ 256)
    (hx : xReg.length = 256) (htmp : tmp.length = 256) (hy : yReg.length = 256) (hcar : carry.length = 256)
    (hnd : (q :: y :: cl0 :: cl1 :: cout :: cin :: zpad :: (xReg ++ tmp ++ yReg ++ carry)).Nodup)
    (kVec k0Vec : ClVec 256 s) (read : ConstantBit n → Bool) (h : Fin s → Bool)
    (hk_lt : clVecVal kVec h < ECDSAAdd.p) (hk0_lt : clVecVal k0Vec h < ECDSAAdd.p) :
    CatHistSim y read (yBlindMulPost (n := n) q y cl0 cl1 fk fw xReg tmp yReg carry cout cin zpad htmp kVec k0Vec) h
      (fun _ => True)
      (fun _ st =>
        st q = false ∧ st y = false ∧ st cl0 = false ∧ st cl1 = false ∧
        st cout = false ∧ st cin = false ∧ st zpad = false ∧
        (∀ w ∈ tmp, st w = false) ∧ (∀ w ∈ carry, st w = false) ∧
        ECDSAAdd.regValue yReg st < ECDSAAdd.p ∧
        GoodYBlindMulPost fk fw xReg (clVecVal kVec h) (clVecVal k0Vec h) (ECDSAAdd.regValue yReg st) st)
      (fun _ st =>
        setRegVal yReg ((ECDSAAdd.regValue xReg st * clVecVal kVec h + ECDSAAdd.p - ECDSAAdd.regValue yReg st) % ECDSAAdd.p) st)
      (fun _ _ => false) := by
  have hcnt := List.nodup_iff_count.mp hnd
  have hy_nd : yReg.Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have := hcnt u; simp only [List.count_cons, List.count_append] at this ⊢; omega
  have hcl0y : cl0 ≠ y := by intro e; subst e; have := hcnt cl0; simp only [List.count_cons, beq_self_eq_true, if_true] at this; omega
  have hcl1y : cl1 ≠ y := by intro e; subst e; have := hcnt cl1; simp only [List.count_cons, beq_self_eq_true, if_true] at this; omega
  have hnd_win : (q :: y :: cout :: cin :: zpad :: (tmp ++ yReg ++ carry)).Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have := hcnt u; simp only [List.count_cons, List.count_append] at this ⊢; omega
  have hnot_y : ∀ u ∈ q :: y :: cl0 :: cl1 :: cout :: cin :: zpad :: (xReg ++ tmp ++ carry), u ∉ yReg := fun u hu hmy => by
    have h1 := List.count_pos_iff.mpr hu; have h2 := List.count_pos_iff.mpr hmy; have h3 := hcnt u
    simp only [List.count_cons, List.count_append] at h1 h3; omega
  have hch_len : ∀ ch ∈ split6_4 xReg, ch.2.length ≤ 256 := fun ch hch =>
    (split6_4_chunk_props xReg ch hch).1.trans (by decide)
  have hch_nd : ∀ ch ∈ split6_4 xReg,
      (q :: y :: cl0 :: cl1 :: cout :: cin :: zpad :: ch.1 :: (ch.2 ++ tmp ++ yReg ++ carry)).Nodup := by
    intro ch hch; apply List.nodup_iff_count.mpr; intro u
    have h1 := (split6_4_chunk_props xReg ch hch).2 u; have h2 := hcnt u
    simp only [List.count_cons, List.count_append] at h1 h2 ⊢; omega
  have hx_congr : ∀ (v : Nat) (st : BasisState), ECDSAAdd.regValue xReg (setRegVal yReg v st) = ECDSAAdd.regValue xReg st :=
    fun v st => ECDSAAdd.Arithmetic.regValue_congr xReg _ _ (fun u hu => setRegVal_outside yReg v st u (hnot_y u (by simp [hu])))
  have hgc_congr : ∀ (bVal yVal newY : Nat) (st : BasisState),
      GoodChunks fk fw (split6_4 xReg) bVal yVal (setRegVal yReg newY st) ↔
      GoodChunks fk fw (split6_4 xReg) bVal yVal st := by
    have haux : ∀ (l : List (Wire × List Wire)), (∀ ch ∈ l, ∀ w ∈ ch.1 :: ch.2, w ∉ yReg) →
        ∀ (bVal yVal newY : Nat) (st : BasisState),
          GoodChunks fk fw l bVal yVal (setRegVal yReg newY st) ↔ GoodChunks fk fw l bVal yVal st := by
      intro l; induction l with
      | nil => intro _ _ _ _ _; rfl
      | cons ch tl ih =>
        intro hdisj bVal yVal newY st
        have hm := msbVal_congr (ch.1 :: ch.2) _ st (fun w hw => setRegVal_outside yReg newY st w (hdisj ch List.mem_cons_self w hw))
        simp only [GoodChunks, hm]
        exact and_congr_right (fun _ => ih (fun c hc => hdisj c (List.mem_cons_of_mem _ hc)) _ _ newY st)
    refine haux (split6_4 xReg) (fun ch hch w hw => ?_)
    have h1 := (split6_4_chunk_props xReg ch hch).2 w; have h2 := List.count_pos_iff.mpr hw
    exact hnot_y w (by simp [List.count_pos_iff.mp (show 0 < xReg.count w by omega)])
  let s1 := s + winAddMeas fk fw tmp yReg carry cout cin zpad
  let s2 := s1 + 3330
  let s3 := s2 + chunksTotalLen fk fw tmp yReg carry cout cin zpad (split6_4 xReg)
  let negK := if clVecVal kVec h = 0 then 0 else ECDSAAdd.p - clVecVal kVec h
  have hnegK_lt : negK < ECDSAAdd.p := by dsimp only [negK]; split_ifs with h0; exact p_pos; omega
  have hp1 := yBlindAddConst_sim (n := n) q y fk fw tmp yReg carry cout cin zpad
    (vec256ToTmp htmp k0Vec) hfk hfw_lo hfw_hi htmp hy hcar hnd_win read h (by rw [clVecVal_vec256ToTmp]; exact hk0_lt)
  have hp12 : CatHistSim y read
      ((yBlindAddConst q y fk fw tmp yReg carry cout cin zpad (vec256ToTmp htmp k0Vec)).append
        (clNegModP cl0 cl1 s1 (castVec (by omega) kVec))) h
      (fun h2 => clVecVal (clNegModPOut s1) h2 = negK)
      (fun _ st =>
        st q = false ∧ st y = false ∧ st cl0 = false ∧ st cl1 = false ∧
        st cout = false ∧ st cin = false ∧ st zpad = false ∧
        (∀ w ∈ tmp, st w = false) ∧ (∀ w ∈ carry, st w = false) ∧
        ECDSAAdd.regValue yReg st < ECDSAAdd.p ∧
        GoodYBlindMulPost fk fw xReg (clVecVal kVec h) (clVecVal k0Vec h) (ECDSAAdd.regValue yReg st) st)
      (fun _ st => setRegVal yReg ((ECDSAAdd.regValue yReg st + clVecVal k0Vec h) % ECDSAAdd.p) st)
      (fun _ _ => false) := by
    refine CatHistSim.seq (V2 := fun _ _ st => st cl0 = false ∧ st cl1 = false) hp1
      (fun h1 _ _ => CatHistSim.ofClSpec hcl0y hcl1y (clNegModP_spec (n := n) cl0 cl1 hne s1 (castVec (by omega) kVec)) read h1)
      (fun h1 h2 hpr1 _ _ hneg => by
        have hk1 : clVecVal (castVec (show s ≤ s1 by omega) kVec) h1 = clVecVal kVec h :=
          clVecVal_castVec (show s ≤ s1 by omega) kVec h h1 hpr1
        rw [← hk1] at hk_lt; exact (hneg hk_lt).trans (by rw [hk1]))
      (fun _ _ st _ _ ⟨hq0, hy0, _, _, hco, hci, hzp, htmp0, hca, hylt, hgood⟩ =>
        ⟨hq0, hy0, hco, hci, hzp, htmp0, hca, hylt, by rw [clVecVal_vec256ToTmp]; exact hgood.1⟩)
      (fun _ _ st _ _ _ ⟨_, _, hc0, hc1, _, _, _, _, _, _, _⟩ =>
        And.intro
          (by rw [setRegVal_outside yReg _ st cl0 (hnot_y cl0 (by simp))]; exact hc0)
          (by rw [setRegVal_outside yReg _ st cl1 (hnot_y cl1 (by simp))]; exact hc1))
      (fun _ _ _ _ _ _ _ _ => by rw [clVecVal_vec256ToTmp]; exact ⟨rfl, rfl⟩)
  have hp123 : CatHistSim y read
      (((yBlindAddConst q y fk fw tmp yReg carry cout cin zpad (vec256ToTmp htmp k0Vec)).append
        (clNegModP cl0 cl1 s1 (castVec (by omega) kVec))).append
        (yBlindChunksLoop q y cl0 cl1 fk fw tmp yReg carry cout cin zpad (split6_4 xReg) s2 (clNegModPOut s1))) h
      (fun _ => True)
      (fun _ st =>
        st q = false ∧ st y = false ∧ st cl0 = false ∧ st cl1 = false ∧
        st cout = false ∧ st cin = false ∧ st zpad = false ∧
        (∀ w ∈ tmp, st w = false) ∧ (∀ w ∈ carry, st w = false) ∧
        ECDSAAdd.regValue yReg st < ECDSAAdd.p ∧
        GoodYBlindMulPost fk fw xReg (clVecVal kVec h) (clVecVal k0Vec h) (ECDSAAdd.regValue yReg st) st)
      (fun _ st =>
        setRegVal yReg (((ECDSAAdd.regValue yReg st + clVecVal k0Vec h) % ECDSAAdd.p +
          ECDSAAdd.regValue xReg st * negK) % ECDSAAdd.p) st)
      (fun _ _ => false) := by
    refine CatHistSim.seq hp12
      (fun h2 _ hneg => yBlindChunksLoop_sim q y cl0 cl1 hne fk fw tmp yReg carry cout cin zpad
        hfk hfw_lo hfw_hi htmp hy hcar hy_nd (split6_4 xReg) hch_len hch_nd read s2 (clNegModPOut s1) h2
        (hneg.symm ▸ hnegK_lt))
      (fun _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ hv => hv)
      (fun h2 _ st _ _ hneg ⟨hq0, hy0, hc0, hc1, hco, hci, hzp, htmp0, hca, _, hgood⟩ => by
        let y1 := (ECDSAAdd.regValue yReg st + clVecVal k0Vec h) % ECDSAAdd.p
        have hy1_lt : y1 < ECDSAAdd.p := Nat.mod_lt _ p_pos
        have hry : ECDSAAdd.regValue yReg (setRegVal yReg y1 st) = y1 := by
          rw [setRegVal_regValue yReg hy_nd, hy, Nat.mod_eq_of_lt (hy1_lt.trans p_lt_two256)]
        refine ⟨by rw [setRegVal_outside yReg _ st q (hnot_y q (by simp))]; exact hq0,
          by rw [setRegVal_outside yReg _ st y (hnot_y y (by simp))]; exact hy0,
          by rw [setRegVal_outside yReg _ st cl0 (hnot_y cl0 (by simp))]; exact hc0,
          by rw [setRegVal_outside yReg _ st cl1 (hnot_y cl1 (by simp))]; exact hc1,
          by rw [setRegVal_outside yReg _ st cout (hnot_y cout (by simp))]; exact hco,
          by rw [setRegVal_outside yReg _ st cin (hnot_y cin (by simp))]; exact hci,
          by rw [setRegVal_outside yReg _ st zpad (hnot_y zpad (by simp))]; exact hzp,
          fun w hw => by rw [setRegVal_outside yReg _ st w (hnot_y w (by simp [hw]))]; exact htmp0 w hw,
          fun w hw => by rw [setRegVal_outside yReg _ st w (hnot_y w (by simp [hw]))]; exact hca w hw,
          hry.symm ▸ hy1_lt,
          by rw [hneg, hry, hgc_congr]; exact hgood.2⟩)
      (fun h2 _ st _ _ hneg _ _ => by
        let y1 := (ECDSAAdd.regValue yReg st + clVecVal k0Vec h) % ECDSAAdd.p
        have hy1_lt : y1 < ECDSAAdd.p := Nat.mod_lt _ p_pos
        have hry : ECDSAAdd.regValue yReg (setRegVal yReg y1 st) = y1 := by
          rw [setRegVal_regValue yReg hy_nd, hy, Nat.mod_eq_of_lt (hy1_lt.trans p_lt_two256)]
        refine ⟨?_, rfl⟩
        rw [setRegVal_setRegVal yReg hy_nd, hry, hneg, split6_4_chunksVal xReg hx, hx_congr])
  have hp1234 : CatHistSim y read
      ((((yBlindAddConst q y fk fw tmp yReg carry cout cin zpad (vec256ToTmp htmp k0Vec)).append
        (clNegModP cl0 cl1 s1 (castVec (by omega) kVec))).append
        (yBlindChunksLoop q y cl0 cl1 fk fw tmp yReg carry cout cin zpad (split6_4 xReg) s2 (clNegModPOut s1))).append
        (yBlindExactRSub q y tmp yReg carry cout cin zpad htmp (castVec (by omega) k0Vec))) h
      (fun _ => True)
      (fun _ st =>
        st q = false ∧ st y = false ∧ st cl0 = false ∧ st cl1 = false ∧
        st cout = false ∧ st cin = false ∧ st zpad = false ∧
        (∀ w ∈ tmp, st w = false) ∧ (∀ w ∈ carry, st w = false) ∧
        ECDSAAdd.regValue yReg st < ECDSAAdd.p ∧
        GoodYBlindMulPost fk fw xReg (clVecVal kVec h) (clVecVal k0Vec h) (ECDSAAdd.regValue yReg st) st)
      (fun _ st =>
        setRegVal yReg ((ECDSAAdd.regValue xReg st * clVecVal kVec h + ECDSAAdd.p - ECDSAAdd.regValue yReg st) % ECDSAAdd.p) st)
      (fun _ _ => false) := by
    refine CatHistSim.seq hp123
      (fun h3 hpr3 _ => yBlindExactRSub_sim q y tmp yReg carry cout cin zpad htmp hy hcar
        (castVec (by omega) k0Vec) hnd_win read h3
        (by rw [clVecVal_castVec (show s ≤ s3 by omega) k0Vec h h3 hpr3]; exact hk0_lt))
      (fun _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ hv => hv)
      (fun _ _ st _ _ _ ⟨hq0, hy0, _, _, hco, hci, _, htmp0, hca, _, _⟩ => by
        let y2 := ((ECDSAAdd.regValue yReg st + clVecVal k0Vec h) % ECDSAAdd.p +
          ECDSAAdd.regValue xReg st * negK) % ECDSAAdd.p
        have hy2_lt : y2 < ECDSAAdd.p := Nat.mod_lt _ p_pos
        have hry : ECDSAAdd.regValue yReg (setRegVal yReg y2 st) = y2 := by
          rw [setRegVal_regValue yReg hy_nd, hy, Nat.mod_eq_of_lt (hy2_lt.trans p_lt_two256)]
        refine ⟨by rw [setRegVal_outside yReg _ st q (hnot_y q (by simp))]; exact hq0,
          by rw [setRegVal_outside yReg _ st y (hnot_y y (by simp))]; exact hy0,
          by rw [setRegVal_outside yReg _ st cout (hnot_y cout (by simp))]; exact hco,
          by rw [setRegVal_outside yReg _ st cin (hnot_y cin (by simp))]; exact hci,
          fun w hw => by rw [setRegVal_outside yReg _ st w (hnot_y w (by simp [hw]))]; exact htmp0 w hw,
          fun w hw => by rw [setRegVal_outside yReg _ st w (hnot_y w (by simp [hw]))]; exact hca w hw,
          hry.symm ▸ hy2_lt⟩)
      (fun h3 _ st hpr3 _ _ _ ⟨_, _, _, _, _, _, _, _, _, hylt, _⟩ => by
        have hk03 : clVecVal (castVec (show s ≤ s3 by omega) k0Vec) h3 = clVecVal k0Vec h :=
          clVecVal_castVec (show s ≤ s3 by omega) k0Vec h h3 hpr3
        let y2 := ((ECDSAAdd.regValue yReg st + clVecVal k0Vec h) % ECDSAAdd.p +
          ECDSAAdd.regValue xReg st * negK) % ECDSAAdd.p
        have hy2_lt : y2 < ECDSAAdd.p := Nat.mod_lt _ p_pos
        have hry : ECDSAAdd.regValue yReg (setRegVal yReg y2 st) = y2 := by
          rw [setRegVal_regValue yReg hy_nd, hy, Nat.mod_eq_of_lt (hy2_lt.trans p_lt_two256)]
        haveI : NeZero ECDSAAdd.p := ⟨Nat.ne_of_gt p_pos⟩
        have hmod := mod_mulPost_arith ECDSAAdd.p (ECDSAAdd.regValue xReg st) (ECDSAAdd.regValue yReg st)
          (clVecVal kVec h) (clVecVal k0Vec h) hylt hk_lt
        refine ⟨?_, rfl⟩
        rw [setRegVal_setRegVal yReg hy_nd, hry, hk03]; exact congrArg (setRegVal yReg · st) hmod)
  unfold yBlindMulPost
  exact (CatHistSim.castEnd _ hp1234).weaken (fun _ _ _ => trivial) (fun _ _ _ hv => hv) (fun _ _ _ _ _ => ⟨rfl, rfl⟩)

/-! ## Section 4. Exact `(k, k0) ∈ Fin (2^256) × Fin (2^256)` Failure-Cardinality Theorems -/

/-- For ANY fixed `X ≢ 0 (mod p)` and ANY `Y < p`, the number of coin pairs `(k, k0) ∈ Fin(2^256)^2`
    where `k ≥ p ∨ k0 ≥ p ∨ ¬ GoodYBlindDivPre fk fw xReg k k0 Y st` is at most
    `(2 * cNat + 44 * (cNat + cNat * 2^(256 - fw) + 2^(256 - fk))) * 2^256`! -/
theorem yBlindDivPre_bad_card {fk fw : Nat} (hfk : fk ≤ 256) (hfw_hi : fw ≤ 256)
    (xReg : List Wire) (Y : Nat) (hY : Y < ECDSAAdd.p) (st : BasisState)
    (hx_nz : (ECDSAAdd.regValue xReg st : ECDSAAdd.Fp) ≠ 0) :
    (Finset.univ.filter (fun p : Fin (2 ^ 256) × Fin (2 ^ 256) =>
      ¬ (p.1.val < ECDSAAdd.p ∧ p.2.val < ECDSAAdd.p ∧
         GoodYBlindDivPre fk fw xReg p.1.val p.2.val Y st))).card ≤
      (2 * cNat + 44 * (cNat + cNat * 2 ^ (256 - fw) + 2 ^ (256 - fk))) * 2 ^ 256 := by
  haveI : NeZero ECDSAAdd.p := ⟨Nat.ne_of_gt p_pos⟩
  haveI : Fact (Nat.Prime ECDSAAdd.p) := ⟨ECDSAAdd.Secp256k1.p_prime⟩
  let S_hi1 := Finset.univ.filter (fun p : Fin (2 ^ 256) × Fin (2 ^ 256) => ECDSAAdd.p ≤ p.1.val)
  let S_hi2 := Finset.univ.filter (fun p : Fin (2 ^ 256) × Fin (2 ^ 256) => ECDSAAdd.p ≤ p.2.val)
  let S_c := Finset.univ.filter (fun p : Fin (2 ^ 256) × Fin (2 ^ 256) =>
    p.1.val < ECDSAAdd.p ∧ p.2.val < ECDSAAdd.p ∧
    ¬ GoodChunks fk fw (split6_4 xReg) p.1.val ((p.2.val + ECDSAAdd.p - Y) % ECDSAAdd.p) st)
  let S_w := Finset.univ.filter (fun p : Fin (2 ^ 256) × Fin (2 ^ 256) =>
    p.1.val < ECDSAAdd.p ∧ p.2.val < ECDSAAdd.p ∧
    ¬ GoodWindowedAdd fk fw (if p.2.val = 0 then 0 else ECDSAAdd.p - p.2.val)
        (((p.2.val + ECDSAAdd.p - Y) % ECDSAAdd.p + ECDSAAdd.regValue xReg st * p.1.val) % ECDSAAdd.p))
  have hsub : Finset.univ.filter (fun p : Fin (2 ^ 256) × Fin (2 ^ 256) =>
      ¬ (p.1.val < ECDSAAdd.p ∧ p.2.val < ECDSAAdd.p ∧ GoodYBlindDivPre fk fw xReg p.1.val p.2.val Y st)) ⊆
      S_hi1 ∪ S_hi2 ∪ S_c ∪ S_w := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, GoodYBlindDivPre, Finset.mem_union,
      S_hi1, S_hi2, S_c, S_w] at hp ⊢
    by_cases h1 : p.1.val < ECDSAAdd.p
    · by_cases h2 : p.2.val < ECDSAAdd.p
      · by_cases h3 : GoodChunks fk fw (split6_4 xReg) p.1.val ((p.2.val + ECDSAAdd.p - Y) % ECDSAAdd.p) st
        · right; exact ⟨h1, h2, fun h4 => hp ⟨h1, h2, h3, h4⟩⟩
        · left; right; exact ⟨h1, h2, h3⟩
      · left; left; right; omega
    · left; left; left; omega
  have hcard_hi : (Finset.univ.filter (fun x : Fin (2 ^ 256) => ECDSAAdd.p ≤ x.val)).card = cNat := by
    have h1 := Finset.card_bij (fun (x : Fin (2 ^ 256)) (hx : x ∈ Finset.univ.filter (fun x : Fin (2 ^ 256) => ECDSAAdd.p ≤ x.val)) =>
        (⟨x.val - ECDSAAdd.p, by have hge := (Finset.mem_filter.mp hx).2; have := x.isLt; have := p_add_cNat; omega⟩ : Fin cNat))
      (s := Finset.univ.filter (fun x : Fin (2 ^ 256) => ECDSAAdd.p ≤ x.val)) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)
      (fun a ha b hb heq => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
        simp only [Fin.mk.injEq] at heq; exact Fin.ext (by omega))
      (fun j _ => ⟨⟨ECDSAAdd.p + j.val, by have := j.isLt; have := p_add_cNat; omega⟩,
        by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega, Fin.ext (by simp)⟩)
    simpa [Fintype.card_fin] using h1
  have h1_le : S_hi1.card ≤ cNat * 2 ^ 256 := by
    have heq : S_hi1 = (Finset.univ.filter (fun x : Fin (2 ^ 256) => ECDSAAdd.p ≤ x.val)) ×ˢ (Finset.univ : Finset (Fin (2 ^ 256))) := by
      ext ⟨a, b⟩; simp [S_hi1]
    rw [heq, Finset.card_product, hcard_hi, Finset.card_univ, Fintype.card_fin]
  have h2_le : S_hi2.card ≤ cNat * 2 ^ 256 := by
    have heq : S_hi2 = (Finset.univ : Finset (Fin (2 ^ 256))) ×ˢ (Finset.univ.filter (fun x : Fin (2 ^ 256) => ECDSAAdd.p ≤ x.val)) := by
      ext ⟨a, b⟩; simp [S_hi2]
    rw [heq, Finset.card_product, hcard_hi, Finset.card_univ, Fintype.card_fin, Nat.mul_comm]
  -- Slice `S_c` by first coordinate `k`: for each fixed `k`, `k0` varies over `Fp` -> `≤ 43 * B`!
  have hc_le : S_c.card ≤ 43 * (cNat + cNat * 2 ^ (256 - fw) + 2 ^ (256 - fk)) * 2 ^ 256 := by
    have hsum : S_c.card = ∑ k : Fin (2 ^ 256), (Finset.univ.filter (fun k0 : Fin (2 ^ 256) =>
        k.val < ECDSAAdd.p ∧ k0.val < ECDSAAdd.p ∧
        ¬ GoodChunks fk fw (split6_4 xReg) k.val ((k0.val + ECDSAAdd.p - Y) % ECDSAAdd.p) st)).card := by
      rw [← Finset.card_sigma]
      refine Finset.card_bij (fun p _ => ⟨p.1, p.2⟩) ?_ ?_ ?_
      · intro p hp; simp only [S_c, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sigma] at hp ⊢; exact hp
      · intro a _ b _ heq; cases a; cases b; simp at heq; exact Prod.ext heq.1 heq.2
      · intro ⟨k, k0⟩ h; refine ⟨(k, k0), ?_, rfl⟩
        simp only [S_c, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sigma] at h ⊢; exact h
    rw [hsum]
    refine (Finset.sum_le_card_nsmul _ _ (43 * (cNat + cNat * 2 ^ (256 - fw) + 2 ^ (256 - fk))) (fun k _ => ?_)).trans ?_
    · let f : Fin (2 ^ 256) → ECDSAAdd.Fp := fun k0 => (k0.val : ECDSAAdd.Fp)
      have hinj : Set.InjOn f (Finset.univ.filter (fun k0 : Fin (2 ^ 256) =>
          k.val < ECDSAAdd.p ∧ k0.val < ECDSAAdd.p ∧
          ¬ GoodChunks fk fw (split6_4 xReg) k.val ((k0.val + ECDSAAdd.p - Y) % ECDSAAdd.p) st) : Set (Fin (2 ^ 256))) := by
        intro a ha b hb heq
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
        have hv := congrArg ZMod.val heq
        simp only [f, ZMod.val_natCast, Nat.mod_eq_of_lt ha.2.1, Nat.mod_eq_of_lt hb.2.1] at hv
        exact Fin.ext hv
      have hmaps : Set.MapsTo f (Finset.univ.filter (fun k0 : Fin (2 ^ 256) =>
          k.val < ECDSAAdd.p ∧ k0.val < ECDSAAdd.p ∧
          ¬ GoodChunks fk fw (split6_4 xReg) k.val ((k0.val + ECDSAAdd.p - Y) % ECDSAAdd.p) st) : Set (Fin (2 ^ 256)))
          (Finset.univ.filter (fun z : ECDSAAdd.Fp =>
            ¬ GoodChunks fk fw (split6_4 xReg) k.val ((-(Y : ECDSAAdd.Fp)) + z).val st) : Set ECDSAAdd.Fp) := by
        intro k0 hk0
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hk0 ⊢
        have hval : ((-(Y : ECDSAAdd.Fp)) + (k0.val : ECDSAAdd.Fp)).val = (k0.val + ECDSAAdd.p - Y) % ECDSAAdd.p := by
          have h1 : ((-(Y : ECDSAAdd.Fp)) + (k0.val : ECDSAAdd.Fp)) = ((k0.val + ECDSAAdd.p - Y : Nat) : ECDSAAdd.Fp) := by
            rw [Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_self]; ring
          rw [h1, ZMod.val_natCast]
        rw [hval]; exact hk0.2.2
      exact (Finset.card_le_card_of_injOn f hmaps hinj).trans
        ((goodChunks_bad_card hfk hfw_hi (split6_4 xReg) st k.val (-(Y : ECDSAAdd.Fp))).trans
          (Nat.mul_le_mul_right _ (split6_4_length_le xReg)))
    · simp only [Finset.card_univ, Fintype.card_fin, smul_eq_mul, Nat.mul_comm]
      exact le_rfl
  -- Slice `S_w` by second coordinate `k0`: for each fixed `k0`, `k ↦ (y1 + X * k) mod p` is a bijection on `Fp`!
  have hw_le : S_w.card ≤ (cNat + cNat * 2 ^ (256 - fw) + 2 ^ (256 - fk)) * 2 ^ 256 := by
    have hsum : S_w.card = ∑ k0 : Fin (2 ^ 256), (Finset.univ.filter (fun k : Fin (2 ^ 256) =>
        k.val < ECDSAAdd.p ∧ k0.val < ECDSAAdd.p ∧
        ¬ GoodWindowedAdd fk fw (if k0.val = 0 then 0 else ECDSAAdd.p - k0.val)
            (((k0.val + ECDSAAdd.p - Y) % ECDSAAdd.p + ECDSAAdd.regValue xReg st * k.val) % ECDSAAdd.p))).card := by
      rw [← Finset.card_sigma]
      refine Finset.card_bij (fun p _ => ⟨p.2, p.1⟩) ?_ ?_ ?_
      · intro p hp; simp only [S_w, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sigma] at hp ⊢; exact hp
      · intro a _ b _ heq; cases a; cases b; simp at heq; exact Prod.ext heq.2 heq.1
      · intro ⟨k0, k⟩ h; refine ⟨(k, k0), ?_, rfl⟩
        simp only [S_w, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sigma] at h ⊢; exact h
    rw [hsum]
    refine (Finset.sum_le_card_nsmul _ _ (cNat + cNat * 2 ^ (256 - fw) + 2 ^ (256 - fk)) (fun k0 _ => ?_)).trans ?_
    · by_cases hk0_lt : k0.val < ECDSAAdd.p
      · let y1 : ECDSAAdd.Fp := (((k0.val + ECDSAAdd.p - Y) % ECDSAAdd.p : Nat) : ECDSAAdd.Fp)
        let f : Fin (2 ^ 256) → ECDSAAdd.Fp := fun k => y1 + (ECDSAAdd.regValue xReg st : ECDSAAdd.Fp) * (k.val : ECDSAAdd.Fp)
        have hinj : Set.InjOn f (Finset.univ.filter (fun k : Fin (2 ^ 256) =>
            k.val < ECDSAAdd.p ∧ k0.val < ECDSAAdd.p ∧
            ¬ GoodWindowedAdd fk fw (if k0.val = 0 then 0 else ECDSAAdd.p - k0.val)
                (((k0.val + ECDSAAdd.p - Y) % ECDSAAdd.p + ECDSAAdd.regValue xReg st * k.val) % ECDSAAdd.p)) : Set (Fin (2 ^ 256))) := by
          intro a ha b hb heq
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
          have h1 : (ECDSAAdd.regValue xReg st : ECDSAAdd.Fp) * (a.val : ECDSAAdd.Fp) =
              (ECDSAAdd.regValue xReg st : ECDSAAdd.Fp) * (b.val : ECDSAAdd.Fp) := add_left_cancel heq
          have h2 : (a.val : ECDSAAdd.Fp) = (b.val : ECDSAAdd.Fp) := mul_left_cancel₀ hx_nz h1
          have hv := congrArg ZMod.val h2
          simp only [ZMod.val_natCast, Nat.mod_eq_of_lt ha.1, Nat.mod_eq_of_lt hb.1] at hv
          exact Fin.ext hv
        have hmaps : Set.MapsTo f (Finset.univ.filter (fun k : Fin (2 ^ 256) =>
            k.val < ECDSAAdd.p ∧ k0.val < ECDSAAdd.p ∧
            ¬ GoodWindowedAdd fk fw (if k0.val = 0 then 0 else ECDSAAdd.p - k0.val)
                (((k0.val + ECDSAAdd.p - Y) % ECDSAAdd.p + ECDSAAdd.regValue xReg st * k.val) % ECDSAAdd.p)) : Set (Fin (2 ^ 256)))
            (Finset.univ.filter (fun z : ECDSAAdd.Fp =>
              ¬ GoodWindowedAdd fk fw (if k0.val = 0 then 0 else ECDSAAdd.p - k0.val) z.val) : Set ECDSAAdd.Fp) := by
          intro k hk
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
          have hval : (f k).val = ((k0.val + ECDSAAdd.p - Y) % ECDSAAdd.p + ECDSAAdd.regValue xReg st * k.val) % ECDSAAdd.p := by
            have h1 : f k = (((k0.val + ECDSAAdd.p - Y) % ECDSAAdd.p + ECDSAAdd.regValue xReg st * k.val : Nat) : ECDSAAdd.Fp) := by
              simp only [f, y1, Nat.cast_add, Nat.cast_mul]
            rw [h1, ZMod.val_natCast]
          rw [hval]; exact hk.2.2
        have hneg_lt : (if k0.val = 0 then 0 else ECDSAAdd.p - k0.val) < ECDSAAdd.p := by
          split_ifs with h0; exact p_pos; omega
        exact (Finset.card_le_card_of_injOn f hmaps hinj).trans (windowedModAdd_bad_card hfk hfw_hi hneg_lt)
      · have hempty : Finset.univ.filter (fun k : Fin (2 ^ 256) =>
            k.val < ECDSAAdd.p ∧ k0.val < ECDSAAdd.p ∧
            ¬ GoodWindowedAdd fk fw (if k0.val = 0 then 0 else ECDSAAdd.p - k0.val)
                (((k0.val + ECDSAAdd.p - Y) % ECDSAAdd.p + ECDSAAdd.regValue xReg st * k.val) % ECDSAAdd.p)) = ∅ := by
          ext k; simp [hk0_lt]
        rw [hempty, Finset.card_empty]; exact Nat.zero_le _
    · simp only [Finset.card_univ, Fintype.card_fin, smul_eq_mul, Nat.mul_comm]; exact le_rfl
  have htot := (Finset.card_le_card hsub).trans
    ((Finset.card_union_le _ _).trans (Nat.add_le_add
      ((Finset.card_union_le _ _).trans (Nat.add_le_add
        ((Finset.card_union_le _ _).trans (Nat.add_le_add h1_le h2_le)) hc_le)) hw_le))
  omega

/-- Identical `(2 * cNat + 44 * B) * 2^256` failure-cardinality theorem for `yBlindMulPost` on `yIn = (k * X - Y) % p`! -/
theorem yBlindMulPost_bad_card {fk fw : Nat} (hfk : fk ≤ 256) (hfw_hi : fw ≤ 256)
    (xReg : List Wire) (Y : Nat) (hY : Y < ECDSAAdd.p) (st : BasisState)
    (hx_nz : (ECDSAAdd.regValue xReg st : ECDSAAdd.Fp) ≠ 0) :
    (Finset.univ.filter (fun p : Fin (2 ^ 256) × Fin (2 ^ 256) =>
      ¬ (p.1.val < ECDSAAdd.p ∧ p.2.val < ECDSAAdd.p ∧
         GoodYBlindMulPost fk fw xReg p.1.val p.2.val
           ((ECDSAAdd.regValue xReg st * p.1.val + ECDSAAdd.p - Y) % ECDSAAdd.p) st))).card ≤
      (2 * cNat + 44 * (cNat + cNat * 2 ^ (256 - fw) + 2 ^ (256 - fk))) * 2 ^ 256 := by
  haveI : NeZero ECDSAAdd.p := ⟨Nat.ne_of_gt p_pos⟩
  haveI : Fact (Nat.Prime ECDSAAdd.p) := ⟨ECDSAAdd.Secp256k1.p_prime⟩
  let yIn (k : Nat) := (ECDSAAdd.regValue xReg st * k + ECDSAAdd.p - Y) % ECDSAAdd.p
  let S_hi1 := Finset.univ.filter (fun p : Fin (2 ^ 256) × Fin (2 ^ 256) => ECDSAAdd.p ≤ p.1.val)
  let S_hi2 := Finset.univ.filter (fun p : Fin (2 ^ 256) × Fin (2 ^ 256) => ECDSAAdd.p ≤ p.2.val)
  let S_w := Finset.univ.filter (fun p : Fin (2 ^ 256) × Fin (2 ^ 256) =>
    p.1.val < ECDSAAdd.p ∧ p.2.val < ECDSAAdd.p ∧ ¬ GoodWindowedAdd fk fw p.2.val (yIn p.1.val))
  let S_c := Finset.univ.filter (fun p : Fin (2 ^ 256) × Fin (2 ^ 256) =>
    p.1.val < ECDSAAdd.p ∧ p.2.val < ECDSAAdd.p ∧
    ¬ GoodChunks fk fw (split6_4 xReg) (if p.1.val = 0 then 0 else ECDSAAdd.p - p.1.val)
        ((yIn p.1.val + p.2.val) % ECDSAAdd.p) st)
  have hsub : Finset.univ.filter (fun p : Fin (2 ^ 256) × Fin (2 ^ 256) =>
      ¬ (p.1.val < ECDSAAdd.p ∧ p.2.val < ECDSAAdd.p ∧
         GoodYBlindMulPost fk fw xReg p.1.val p.2.val (yIn p.1.val) st)) ⊆
      S_hi1 ∪ S_hi2 ∪ S_w ∪ S_c := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, GoodYBlindMulPost, Finset.mem_union,
      S_hi1, S_hi2, S_w, S_c] at hp ⊢
    by_cases h1 : p.1.val < ECDSAAdd.p
    · by_cases h2 : p.2.val < ECDSAAdd.p
      · by_cases h3 : GoodWindowedAdd fk fw p.2.val (yIn p.1.val)
        · right; exact ⟨h1, h2, fun h4 => hp ⟨h1, h2, h3, h4⟩⟩
        · left; right; exact ⟨h1, h2, h3⟩
      · left; left; right; omega
    · left; left; left; omega
  have hcard_hi : (Finset.univ.filter (fun x : Fin (2 ^ 256) => ECDSAAdd.p ≤ x.val)).card = cNat := by
    have h1 := Finset.card_bij (fun (x : Fin (2 ^ 256)) (hx : x ∈ Finset.univ.filter (fun x : Fin (2 ^ 256) => ECDSAAdd.p ≤ x.val)) =>
        (⟨x.val - ECDSAAdd.p, by have hge := (Finset.mem_filter.mp hx).2; have := x.isLt; have := p_add_cNat; omega⟩ : Fin cNat))
      (s := Finset.univ.filter (fun x : Fin (2 ^ 256) => ECDSAAdd.p ≤ x.val)) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)
      (fun a ha b hb heq => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
        simp only [Fin.mk.injEq] at heq; exact Fin.ext (by omega))
      (fun j _ => ⟨⟨ECDSAAdd.p + j.val, by have := j.isLt; have := p_add_cNat; omega⟩,
        by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega, Fin.ext (by simp)⟩)
    simpa [Fintype.card_fin] using h1
  have h1_le : S_hi1.card ≤ cNat * 2 ^ 256 := by
    have heq : S_hi1 = (Finset.univ.filter (fun x : Fin (2 ^ 256) => ECDSAAdd.p ≤ x.val)) ×ˢ (Finset.univ : Finset (Fin (2 ^ 256))) := by
      ext ⟨a, b⟩; simp [S_hi1]
    rw [heq, Finset.card_product, hcard_hi, Finset.card_univ, Fintype.card_fin]
  have h2_le : S_hi2.card ≤ cNat * 2 ^ 256 := by
    have heq : S_hi2 = (Finset.univ : Finset (Fin (2 ^ 256))) ×ˢ (Finset.univ.filter (fun x : Fin (2 ^ 256) => ECDSAAdd.p ≤ x.val)) := by
      ext ⟨a, b⟩; simp [S_hi2]
    rw [heq, Finset.card_product, hcard_hi, Finset.card_univ, Fintype.card_fin, Nat.mul_comm]
  -- Slice `S_w` by `k0`: for fixed `k0 < p`, `k ↦ (X * k - Y) mod p` is a bijection on `Fp`!
  have hw_le : S_w.card ≤ (cNat + cNat * 2 ^ (256 - fw) + 2 ^ (256 - fk)) * 2 ^ 256 := by
    have hsum : S_w.card = ∑ k0 : Fin (2 ^ 256), (Finset.univ.filter (fun k : Fin (2 ^ 256) =>
        k.val < ECDSAAdd.p ∧ k0.val < ECDSAAdd.p ∧ ¬ GoodWindowedAdd fk fw k0.val (yIn k.val))).card := by
      rw [← Finset.card_sigma]
      refine Finset.card_bij (fun p _ => ⟨p.2, p.1⟩) ?_ ?_ ?_
      · intro p hp; simp only [S_w, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sigma] at hp ⊢; exact hp
      · intro a _ b _ heq; cases a; cases b; simp at heq; exact Prod.ext heq.2 heq.1
      · intro ⟨k0, k⟩ h; refine ⟨(k, k0), ?_, rfl⟩
        simp only [S_w, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sigma] at h ⊢; exact h
    rw [hsum]
    refine (Finset.sum_le_card_nsmul _ _ (cNat + cNat * 2 ^ (256 - fw) + 2 ^ (256 - fk)) (fun k0 _ => ?_)).trans ?_
    · by_cases hk0_lt : k0.val < ECDSAAdd.p
      · let f : Fin (2 ^ 256) → ECDSAAdd.Fp := fun k => (ECDSAAdd.regValue xReg st : ECDSAAdd.Fp) * (k.val : ECDSAAdd.Fp) - (Y : ECDSAAdd.Fp)
        have hinj : Set.InjOn f (Finset.univ.filter (fun k : Fin (2 ^ 256) =>
            k.val < ECDSAAdd.p ∧ k0.val < ECDSAAdd.p ∧ ¬ GoodWindowedAdd fk fw k0.val (yIn k.val)) : Set (Fin (2 ^ 256))) := by
          intro a ha b hb heq
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
          have h1 : (ECDSAAdd.regValue xReg st : ECDSAAdd.Fp) * (a.val : ECDSAAdd.Fp) =
              (ECDSAAdd.regValue xReg st : ECDSAAdd.Fp) * (b.val : ECDSAAdd.Fp) := sub_left_inj.mp heq
          have hv := congrArg ZMod.val (mul_left_cancel₀ hx_nz h1)
          simp only [ZMod.val_natCast, Nat.mod_eq_of_lt ha.1, Nat.mod_eq_of_lt hb.1] at hv
          exact Fin.ext hv
        have hmaps : Set.MapsTo f (Finset.univ.filter (fun k : Fin (2 ^ 256) =>
            k.val < ECDSAAdd.p ∧ k0.val < ECDSAAdd.p ∧ ¬ GoodWindowedAdd fk fw k0.val (yIn k.val)) : Set (Fin (2 ^ 256)))
            (Finset.univ.filter (fun z : ECDSAAdd.Fp => ¬ GoodWindowedAdd fk fw k0.val z.val) : Set ECDSAAdd.Fp) := by
          intro k hk
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
          have hval : (f k).val = yIn k.val := by
            have h1 : f k = ((ECDSAAdd.regValue xReg st * k.val + ECDSAAdd.p - Y : Nat) : ECDSAAdd.Fp) := by
              rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_mul, ZMod.natCast_self]; simp only [f]; ring
            rw [h1, ZMod.val_natCast]
          rw [hval]; exact hk.2.2
        exact (Finset.card_le_card_of_injOn f hmaps hinj).trans (windowedModAdd_bad_card hfk hfw_hi hk0_lt)
      · have hempty : Finset.univ.filter (fun k : Fin (2 ^ 256) =>
            k.val < ECDSAAdd.p ∧ k0.val < ECDSAAdd.p ∧ ¬ GoodWindowedAdd fk fw k0.val (yIn k.val)) = ∅ := by
          ext k; simp [hk0_lt]
        rw [hempty, Finset.card_empty]; exact Nat.zero_le _
    · simp only [Finset.card_univ, Fintype.card_fin, smul_eq_mul, Nat.mul_comm]; exact le_rfl
  -- Slice `S_c` by `k`: for fixed `k < p`, `k0` varies over `Fp` -> `≤ 43 * B`!
  have hc_le : S_c.card ≤ 43 * (cNat + cNat * 2 ^ (256 - fw) + 2 ^ (256 - fk)) * 2 ^ 256 := by
    have hsum : S_c.card = ∑ k : Fin (2 ^ 256), (Finset.univ.filter (fun k0 : Fin (2 ^ 256) =>
        k.val < ECDSAAdd.p ∧ k0.val < ECDSAAdd.p ∧
        ¬ GoodChunks fk fw (split6_4 xReg) (if k.val = 0 then 0 else ECDSAAdd.p - k.val)
            ((yIn k.val + k0.val) % ECDSAAdd.p) st)).card := by
      rw [← Finset.card_sigma]
      refine Finset.card_bij (fun p _ => ⟨p.1, p.2⟩) ?_ ?_ ?_
      · intro p hp; simp only [S_c, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sigma] at hp ⊢; exact hp
      · intro a _ b _ heq; cases a; cases b; simp at heq; exact Prod.ext heq.1 heq.2
      · intro ⟨k, k0⟩ h; refine ⟨(k, k0), ?_, rfl⟩
        simp only [S_c, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sigma] at h ⊢; exact h
    rw [hsum]
    refine (Finset.sum_le_card_nsmul _ _ (43 * (cNat + cNat * 2 ^ (256 - fw) + 2 ^ (256 - fk))) (fun k _ => ?_)).trans ?_
    · let f : Fin (2 ^ 256) → ECDSAAdd.Fp := fun k0 => (k0.val : ECDSAAdd.Fp)
      have hinj : Set.InjOn f (Finset.univ.filter (fun k0 : Fin (2 ^ 256) =>
          k.val < ECDSAAdd.p ∧ k0.val < ECDSAAdd.p ∧
          ¬ GoodChunks fk fw (split6_4 xReg) (if k.val = 0 then 0 else ECDSAAdd.p - k.val)
              ((yIn k.val + k0.val) % ECDSAAdd.p) st) : Set (Fin (2 ^ 256))) := by
        intro a ha b hb heq
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
        have hv := congrArg ZMod.val heq
        simp only [f, ZMod.val_natCast, Nat.mod_eq_of_lt ha.2.1, Nat.mod_eq_of_lt hb.2.1] at hv
        exact Fin.ext hv
      have hmaps : Set.MapsTo f (Finset.univ.filter (fun k0 : Fin (2 ^ 256) =>
          k.val < ECDSAAdd.p ∧ k0.val < ECDSAAdd.p ∧
          ¬ GoodChunks fk fw (split6_4 xReg) (if k.val = 0 then 0 else ECDSAAdd.p - k.val)
              ((yIn k.val + k0.val) % ECDSAAdd.p) st) : Set (Fin (2 ^ 256)))
          (Finset.univ.filter (fun z : ECDSAAdd.Fp =>
            ¬ GoodChunks fk fw (split6_4 xReg) (if k.val = 0 then 0 else ECDSAAdd.p - k.val)
                (((yIn k.val : ECDSAAdd.Fp) + z).val) st) : Set ECDSAAdd.Fp) := by
        intro k0 hk0
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hk0 ⊢
        have hval : ((yIn k.val : ECDSAAdd.Fp) + (k0.val : ECDSAAdd.Fp)).val = (yIn k.val + k0.val) % ECDSAAdd.p := by
          rw [← Nat.cast_add, ZMod.val_natCast]
        rw [hval]; exact hk0.2.2
      exact (Finset.card_le_card_of_injOn f hmaps hinj).trans
        ((goodChunks_bad_card hfk hfw_hi (split6_4 xReg) st _ (yIn k.val : ECDSAAdd.Fp)).trans
          (Nat.mul_le_mul_right _ (split6_4_length_le xReg)))
    · simp only [Finset.card_univ, Fintype.card_fin, smul_eq_mul, Nat.mul_comm]; exact le_rfl
  have htot := (Finset.card_le_card hsub).trans
    ((Finset.card_union_le _ _).trans (Nat.add_le_add
      ((Finset.card_union_le _ _).trans (Nat.add_le_add
        ((Finset.card_union_le _ _).trans (Nat.add_le_add h1_le h2_le)) hw_le)) hc_le))
  exact htot.trans (by ring_nf; exact le_rfl)

end
end ShorECDLP.Entrant.YBlindingEndToEnd
end MergePart_YBlindingEndToEnd
