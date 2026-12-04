import ShorECDLP.Submission.«2607_13816».Challenge.A3IdealMass

/-!
# A3.3d, part 8: the end point of an A3 branch

Along the bank inputs, the accumulator of the A3 round ends at

    a • G + b • Q + T,   T = (1 − 2^265) • h_G + (1 − 2^215) • h_Q,

with `a` (`b`) the MSB-first value of the 265 left (215 right) inputs and `h_P = signedWindowHalfPoint P order`
(`a3_endpoint`). The signed odd digits telescope (`blockDigitSum_eq`). The translation `T` is the table constant
that layout O3 drops (A3-design §2.5); with `Q = d • G` it is some `c • G` (`a3_translation_exists`), and the
character mass of `Challenge/A3CharacterMass.lean` does not see it.
-/

namespace ShorECDLP.Paper2607_13816.ChallengeMigration
open ShorECDLP Quantum ShorECDLP.Challenge ShorECDLP.Secp256k1

noncomputable section

attribute [local irreducible] fourierOutcomes

/-! ## Telescoping signed digits -/

/-- Signed odd digits of MSB-first bit blocks, each at the weight of the bits after it. -/
noncomputable def blockDigitSum {A : Type} [AddCommGroup A] (h : A) : List (List Bool) → A
  | [] => 0
  | b :: bs => signedTableOdd (2^(b.length - 1)) (fourierWordMSB b) • ((2^bs.flatten.length) • h) +
      blockDigitSum h bs

theorem blockDigitSum_eq {A : Type} [AddCommGroup A] (h : A) (blocks : List (List Bool))
    (hb : ∀ b ∈ blocks, 0 < b.length) :
    blockDigitSum h blocks =
      (2 * (fourierWordMSB blocks.flatten : ℤ) + 1 - 2^blocks.flatten.length) • h := by
  induction blocks with
  | nil => simp [blockDigitSum, fourierWordMSB]
  | cons b bs ih =>
    have hpos := hb b (by simp)
    rw [blockDigitSum, ih (fun c hc => hb c (List.mem_cons_of_mem b hc)), List.flatten_cons,
      fourierWordMSB_append, List.length_append, signedTableOdd_value, ← natCast_zsmul, smul_smul,
      ← add_zsmul]
    congr 1
    obtain ⟨k, hk⟩ : ∃ k, b.length = k + 1 := ⟨b.length - 1, by omega⟩
    rw [hk, show k + 1 - 1 = k by omega]
    push_cast
    ring

/-! ## Digits along an output path -/

/-- The window at position `k` of a family of `n` windows adds `signedTableOdd 32768 v • 2^(16·(n−1−k)) • h`. -/
def DescendingDigits {ι : Type} (digit : ι → Nat → Point) (h : Point) (ws : List ι) : Prop :=
  ∀ k (hk : k < ws.length) (v : Nat),
    digit ws[k] v = signedTableOdd 32768 v • ((2^(16 * (ws.length - 1 - k))) • h)

theorem descendingDigits_tail {ι : Type} (digit : ι → Nat → Point) (h : Point) (w : ι) (ws : List ι)
    (hd : DescendingDigits digit h (w :: ws)) : DescendingDigits digit h ws := by
  intro k hk v
  have := hd (k+1) (by simp; omega) v
  simp only [List.getElem_cons_succ, List.length_cons] at this
  rw [show ws.length + 1 - 1 - (k + 1) = ws.length - 1 - k by omega] at this
  exact this

theorem path_digit_sum {ι : Type} (digit : ι → Nat → Point) (h : Point) (lp : List (ι × List Bool))
    (hd : DescendingDigits digit h (lp.map Prod.fst)) (inputs : List (List Bool))
    (hl : inputs.length = lp.length) (hb : ∀ i ∈ inputs, i.length = 16) :
    ((lp.zip inputs).map (fun p => digit p.1.1 (boolWordToNat p.2))).sum =
      blockDigitSum h (inputs.map List.reverse) := by
  induction lp generalizing inputs with
  | nil =>
    have he : inputs = [] := List.length_eq_zero_iff.mp (by simpa using hl)
    subst inputs
    rfl
  | cons p lp ih =>
    cases inputs with
    | nil => simp at hl
    | cons i is =>
      have hi : i.length = 16 := hb i (by simp)
      have his : ∀ j ∈ is, j.length = 16 := fun j hj => hb j (List.mem_cons_of_mem i hj)
      have hlen : is.length = lp.length := by simpa using hl
      have h0 := hd 0 (by simp) (boolWordToNat i)
      simp only [List.map_cons, List.getElem_cons_zero, List.length_cons, List.length_map] at h0
      rw [List.zip_cons_cons, List.map_cons, List.sum_cons, List.map_cons, blockDigitSum,
        ih (descendingDigits_tail digit h _ _ (by simpa only [List.map_cons] using hd)) is hlen his, h0,
        fourierWordMSB_reverse, List.length_reverse, hi,
        fixed_windows_flatten_length 16 _ (fun j hj => by
          obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hj
          simpa only [List.length_reverse] using his x hx)]
      simp only [List.length_map, hlen, show lp.length + 1 - 1 - 0 = lp.length by omega,
        show (2:Nat)^(16 - 1) = 32768 by norm_num]

theorem outputPaths_fst {ι : Type} (ws : List ι) (path : List (ι × List Bool)) (hp : path ∈ outputPaths ws) :
    path.map Prod.fst = ws ∧ ∀ q ∈ path, q.2.length = 16 := by
  induction ws generalizing path with
  | nil =>
    simp only [outputPaths, List.mem_singleton] at hp
    subst hp
    simp
  | cons w ws ih =>
    simp only [outputPaths, List.mem_flatMap, List.mem_map] at hp
    obtain ⟨bits, hbits, rest, hrest, rfl⟩ := hp
    obtain ⟨h1, h2⟩ := ih rest hrest
    refine ⟨by simp [h1], ?_⟩
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact (fourierOutcomes_mem 16 bits).mp hbits
    · exact h2 q hq

/-! ## The two A3 families -/

theorem a3LeftDigits (Q : Point) :
    DescendingDigits (a3LeftDigit Q) (signedWindowHalfPoint G order) a3LeftAdditionOrder := by
  intro k hk v
  have hlen : a3LeftAdditionOrder.length = 16 := by simp [a3LeftAdditionOrder]
  rw [hlen]
  rw [hlen] at hk
  cases k with
  | zero =>
    simp only [a3LeftAdditionOrder, List.getElem_cons_zero, a3LeftDigit, A3AddWindow.key,
      A3AddWindow.template, windowDigitPoint, Fin.val_zero, Nat.mul_zero, pow_zero, one_smul, a3Left15Key,
      signedWindowHalfPoint]
    rw [smul_comm ((order + 1) / 2) (2^240) G]
  | succ k =>
    simp only [a3LeftAdditionOrder, List.getElem_cons_succ, List.getElem_ofFn, a3LeftDigit,
      A3AddWindow.template, windowDigitPoint]
    rw [show 14 - k = 16 - 1 - (k + 1) by omega]

theorem a3RightDigits (Q : Point) :
    DescendingDigits (a3RightDigit Q) (signedWindowHalfPoint Q order) (List.finRange 13) := by
  intro k hk v
  simp only [List.length_finRange] at hk ⊢
  simp only [List.getElem_finRange, a3RightDigit, a3RightTemplate, windowDigitPoint, Fin.val_cast]

/-! ## The end point -/

theorem a3FirstTable_blocks (Q : Point) (input : List Bool) (hi : input.length = 16) :
    a3FirstTable Q (boolWordToNat input) =
      signedTableOdd (2^(9-1)) (fourierWordMSB (input.reverse.take 9)) • ((2^256) • signedWindowHalfPoint G order) +
      signedTableOdd (2^(7-1)) (fourierWordMSB (input.reverse.drop 9)) • ((2^208) • signedWindowHalfPoint Q order) := by
  have hsplit : input.reverse = input.reverse.take 9 ++ input.reverse.drop 9 := (List.take_append_drop 9 _).symm
  have hdl : (input.reverse.drop 9).length = 7 := by simp [hi]
  have hv : boolWordToNat input = fourierWordMSB (input.reverse.take 9) * 2^7 + fourierWordMSB (input.reverse.drop 9) := by
    rw [← fourierWordMSB_reverse]
    conv_lhs => rw [hsplit]
    rw [fourierWordMSB_append, hdl]
  have hlt := fourierWordMSB_lt (input.reverse.drop 9)
  rw [hdl] at hlt
  rw [a3FirstTable, hv, show (2:Nat)^(9-1) = 256 by norm_num, show (2:Nat)^(7-1) = 64 by norm_num]
  congr 3
  · omega
  · omega

theorem twice_half_zsmul (P : Point) (hP : order • P = 0) (a : Nat) :
    ((2 * (a : ℤ)) • signedWindowHalfPoint P order) = a • P := by
  have hd := signedWindowHalfPoint_double P order (by decide +kernel) hP
  rw [mul_comm, mul_zsmul, two_zsmul, hd, natCast_zsmul]

/-- The end point of an A3 branch along its bank inputs. -/
theorem a3_endpoint (Q : Point) (hQ : order • Q = 0) (input : List Bool) (hi : input.length = 16)
    (lp : List (A3AddWindow × List Bool)) (rp : List (Fin 13 × List Bool))
    (hlp : lp.map Prod.fst = a3LeftAdditionOrder) (hrp : rp.map Prod.fst = List.finRange 13)
    (iL iR : List (List Bool)) (hlL : iL.length = lp.length) (hlR : iR.length = rp.length)
    (hbL : ∀ i ∈ iL, i.length = 16) (hbR : ∀ i ∈ iR, i.length = 16) :
    a3InputEnd (a3RightDigit Q) rp iR (a3InputEnd (a3LeftDigit Q) lp iL (a3FirstTable Q (boolWordToNat input))) =
      fourierWordMSB (input.reverse.take 9 ++ (iL.map List.reverse).flatten) • G +
        fourierWordMSB (input.reverse.drop 9 ++ (iR.map List.reverse).flatten) • Q +
        (((1:ℤ) - 2^265) • signedWindowHalfPoint G order + ((1:ℤ) - 2^215) • signedWindowHalfPoint Q order) := by
  rw [a3InputEnd_sum, a3InputEnd_sum, a3FirstTable_blocks Q input hi,
    path_digit_sum _ _ lp (by rw [hlp]; exact a3LeftDigits Q) iL hlL hbL,
    path_digit_sum _ _ rp (by rw [hrp]; exact a3RightDigits Q) iR hlR hbR]
  have hfl (is : List (List Bool)) (hb : ∀ i ∈ is, i.length = 16) (n : Nat) (hn : is.length = n) :
      (is.map List.reverse).flatten.length = 16 * n := by
    rw [fixed_windows_flatten_length 16 _ (fun j hj => by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hj
      simpa only [List.length_reverse] using hb x hx), List.length_map, hn]
  have hlpl : lp.length = 16 := by rw [← List.length_map, hlp]; simp [a3LeftAdditionOrder]
  have hrpl : rp.length = 13 := by rw [← List.length_map, hrp]; simp
  have ht9 : (input.reverse.take 9).length = 9 := by simp [hi]
  have hd7 : (input.reverse.drop 9).length = 7 := by simp [hi]
  have hLb : ∀ b ∈ input.reverse.take 9 :: iL.map List.reverse, 0 < b.length := by
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · rw [ht9]; norm_num
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hb
      simp [hbL x hx]
  have hRb : ∀ b ∈ input.reverse.drop 9 :: iR.map List.reverse, 0 < b.length := by
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · rw [hd7]; norm_num
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hb
      simp [hbR x hx]
  have hunL : blockDigitSum (signedWindowHalfPoint G order) (input.reverse.take 9 :: iL.map List.reverse) =
      signedTableOdd (2^(9-1)) (fourierWordMSB (input.reverse.take 9)) • ((2^256) • signedWindowHalfPoint G order) +
        blockDigitSum (signedWindowHalfPoint G order) (iL.map List.reverse) := by
    rw [blockDigitSum, ht9, hfl iL hbL 16 (hlL.trans hlpl)]
  have hunR : blockDigitSum (signedWindowHalfPoint Q order) (input.reverse.drop 9 :: iR.map List.reverse) =
      signedTableOdd (2^(7-1)) (fourierWordMSB (input.reverse.drop 9)) • ((2^208) • signedWindowHalfPoint Q order) +
        blockDigitSum (signedWindowHalfPoint Q order) (iR.map List.reverse) := by
    rw [blockDigitSum, hd7, hfl iR hbR 13 (hlR.trans hrpl)]
  have hlenL : (input.reverse.take 9 :: iL.map List.reverse).flatten.length = 265 := by
    rw [List.flatten_cons, List.length_append, ht9, hfl iL hbL 16 (hlL.trans hlpl)]
  have hlenR : (input.reverse.drop 9 :: iR.map List.reverse).flatten.length = 215 := by
    rw [List.flatten_cons, List.length_append, hd7, hfl iR hbR 13 (hlR.trans hrpl)]
  have hEL := blockDigitSum_eq (signedWindowHalfPoint G order) _ hLb
  have hER := blockDigitSum_eq (signedWindowHalfPoint Q order) _ hRb
  rw [hlenL, List.flatten_cons] at hEL
  rw [hlenR, List.flatten_cons] at hER
  have hG2 := twice_half_zsmul G generator_nsmul_eq_zero
    (fourierWordMSB (input.reverse.take 9 ++ (iL.map List.reverse).flatten))
  have hQ2 := twice_half_zsmul Q hQ (fourierWordMSB (input.reverse.drop 9 ++ (iR.map List.reverse).flatten))
  calc _ = blockDigitSum (signedWindowHalfPoint G order) (input.reverse.take 9 :: iL.map List.reverse) +
        blockDigitSum (signedWindowHalfPoint Q order) (input.reverse.drop 9 :: iR.map List.reverse) := by
        rw [hunL, hunR]; abel
    _ = _ := by
      rw [hEL, hER, add_sub_assoc, add_sub_assoc, add_zsmul, add_zsmul, hG2, hQ2]
      abel

/-! ## The dropped constant is a multiple of `G` -/

theorem zsmul_mod_order (P : Point) (hP : order • P = 0) (z : ℤ) : ∃ c : Nat, z • P = c • P := by
  have hne : (order : ℤ) ≠ 0 := by exact_mod_cast (show order ≠ 0 by decide +kernel)
  refine ⟨(z % order).toNat, ?_⟩
  have hnn : 0 ≤ z % order := Int.emod_nonneg _ hne
  have h1 : z • P = (z % order) • P := by
    conv_lhs => rw [← Int.emod_add_mul_ediv z order]
    rw [add_zsmul, mul_comm, mul_smul, natCast_zsmul, hP, zsmul_zero, add_zero]
  rw [h1, ← natCast_zsmul, Int.toNat_of_nonneg hnn]

theorem translation_exists (u v : ℤ) (d : Nat) :
    ∃ c : Nat, u • signedWindowHalfPoint G order + v • signedWindowHalfPoint (d • G) order = c • G := by
  obtain ⟨c, hc⟩ := zsmul_mod_order G generator_nsmul_eq_zero ((u + d * v) * (((order + 1) / 2 : ℕ) : ℤ))
  refine ⟨c, ?_⟩
  rw [← hc]
  unfold signedWindowHalfPoint
  rw [smul_comm ((order+1)/2) d G, ← natCast_zsmul G ((order+1)/2), ← natCast_zsmul _ d, smul_smul, smul_smul,
    smul_smul, ← add_zsmul]
  congr 1
  ring

/-- With `Q = d • G`, the end point of every A3 branch is `(a + d·b + c) • G` for one `c`. -/
theorem a3_translation_exists (Q : Point) (d : Nat) (hd : Q = d • G) :
    ∃ c : Nat, ∀ a b : Nat,
      a • G + b • Q + (((1:ℤ) - 2^265) • signedWindowHalfPoint G order +
        ((1:ℤ) - 2^215) • signedWindowHalfPoint Q order) = (a + d * b + c) • G := by
  obtain ⟨c, hc⟩ := translation_exists ((1:ℤ) - 2^265) ((1:ℤ) - 2^215) d
  refine ⟨c, fun a b => ?_⟩
  rw [hd, hc, smul_smul, add_nsmul, add_nsmul, Nat.mul_comm b d]

end
end ShorECDLP.Paper2607_13816.ChallengeMigration
