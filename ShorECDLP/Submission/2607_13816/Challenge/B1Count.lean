import ShorECDLP.Submission.«2607_13816».Challenge.B1Round

/-!
# B1.1: B1's bad-word count (B1-design §4, in Lean)

B1.5 (`B1Round.lean`, R20) bounds B1's loss by the number of bad well-formed input words and
takes the count `B1BadCountBound Q := b1BadCount Q leftOddIndices rightOddIndices ≤ 2^227` as a
named hypothesis. This file proves it for **every** `Q` (`b1BadCountBound_holds`), with the
sharper `b1BadCount_le`: at most `2^226 + 104·2^208` of the `2^464` words are bad.

- **Scalar form (B1.1a).** On a point `B` of order `order`, `a·B ∈ fig14ExceptionalPoints (c·B)`
  iff `order ∣ a − e·c` for some `e ∈ {0, 1, −1, −2}` (`zsmul_mem_fig14ExceptionalPoints_iff`).
- **The left axis (B1.1b, §4.1).** With `H = ((order+1)/2)·G`, B1's first point is
  `o(x₁₅)·65536^15·H` (`b1FirstPoint_eq`), every left addend is `o(x)·65536^k·H` (R0's
  `left_labels_weights`), and the point before a window is `65536·V·B` with `V` odd and
  `|V| < 2^224`. A parity and size argument (`b1c_early_not_dvd`) shows that left windows 14..1
  are never exceptional (`not_walkExceptional_early`). Left 0 is exceptional only if the 256-bit
  left word value `X` satisfies `b1LeftZeroBad X` (`b1LeftZeroBad_of_walkExceptional`).
- **The counts (B1.1c, §4.2–4.3).** At most `4·2^16` values `X < 2^256` satisfy `b1LeftZeroBad`
  (`b1LeftZeroBad_card`: one per residue mod `2^16` and `e`). The left end point is
  `(2X + 1 − 2^256)·H` (`b1_left_end_eq`), each point has at most two such preimages
  (`b1_endPoint_fiber_card`), and a right walk of 13 windows has at most 52 bad starting points
  (`walkBadList`, `mem_walkBadList_of_walkExceptional`, `walkBadList_length_le`), whatever `Q` is.
- **Assembly (B1.1d, §4.4).** `b1BadCount_le` and `b1BadCountBound_holds`. B1.5's loss is then
  unconditional (`b1Round_delta_le_unconditional`, `b1Round_deferred_unconditional`), and a good
  word exists for every `Q` (`b1_exists_good_word`, the non-vacuity of `b1_good_endState`).

No hypothesis on `Q` is needed: the right-axis argument only uses the fibres of the left end
point, so it holds even for `Q = 0`.
-/

namespace ShorECDLP.Paper2607_13816.ChallengeMigration
open Quantum ShorECDLP.Challenge Secp256k1

noncomputable section

attribute [local irreducible] fourierOutcomes axisInputWords
attribute [local instance 10] _root_.Classical.propDecidable

local instance b1c_order_fact : Fact (Nat.Prime order) := ⟨order_prime⟩

/-! ## 1. Arithmetic on the group order -/

theorem b1c_order_int : (order : ℤ) =
    115792089237316195423570985008687907852837564279074904382605163141518161494337 := by
  simp [order]

theorem b1c_order_prime_int : Prime (order : ℤ) := Nat.prime_iff_prime_int.mp order_prime

/-- A nonzero integer of absolute value below `order` is not a multiple of it. -/
theorem b1c_not_dvd (Z : ℤ) (h0 : Z ≠ 0) (hlt : |Z| < order) : ¬ (order : ℤ) ∣ Z :=
  fun h => h0 (Int.eq_zero_of_abs_lt_dvd h hlt)

/-- `order ∣ 2·z` forces `order ∣ z`. -/
theorem b1c_dvd_of_dvd_two_mul (z : ℤ) (h : (order : ℤ) ∣ 2 * z) : (order : ℤ) ∣ z := by
  rcases b1c_order_prime_int.dvd_or_dvd h with h2 | h2
  · have := Int.le_of_dvd (by norm_num) h2
    rw [b1c_order_int] at this
    norm_num at this
  · exact h2

/-- The arithmetic core of B1-design §4.1: for `V` odd with `|V| < N ≤ 2^224` and `o` odd with
`|o| ≤ 65535`, none of `65536·V − e·o` (`e ∈ {0, 1, −1, −2}`) is a multiple of `order`. -/
theorem b1c_early_not_dvd (V o N : ℤ) (hV : V % 2 = 1) (ho : o % 2 = 1) (ho1 : -65535 ≤ o)
    (ho2 : o ≤ 65535) (hVN : |V| < N) (hN : N ≤ 2 ^ 224) :
    ∀ e ∈ ([0, 1, -1, -2] : List ℤ), ¬ (order : ℤ) ∣ 65536 * V - e * o := by
  have hV' := abs_lt.mp hVN
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  apply b1c_not_dvd
  · rcases he with rfl | rfl | rfl | rfl <;> omega
  · rw [abs_lt, b1c_order_int]
    rcases he with rfl | rfl | rfl | rfl <;> constructor <;> nlinarith

/-- Two values below `2^256` with equal residues mod `65536` and mod `order` are equal. -/
theorem b1c_eq_of_dvd_of_mod (X X' : ℕ) (hX : X < 2 ^ 256) (hX' : X' < 2 ^ 256)
    (hd : (order : ℤ) ∣ (X' : ℤ) - X) (hm : X % 65536 = X' % 65536) : X = X' := by
  have h1 : X ≡ X' [MOD order] := Nat.modEq_iff_dvd.mpr hd
  have hc : Nat.Coprime 65536 order := by norm_num [order]
  have h2 : X ≡ X' [MOD 65536 * order] := (Nat.modEq_and_modEq_iff_modEq_mul hc).mp ⟨hm, h1⟩
  have hb : (2:ℕ) ^ 256 ≤ 65536 * order := by norm_num [order]
  exact h2.eq_of_lt_of_lt (lt_of_lt_of_le hX hb) (lt_of_lt_of_le hX' hb)

/-- Two values with equal quotients by `order` and equal residues mod `order` are equal. -/
theorem b1c_eq_of_dvd_of_div (X X' : ℕ) (hd : (order : ℤ) ∣ (X' : ℤ) - X)
    (hq : X / order = X' / order) : X = X' := by
  have h1 : X ≡ X' [MOD order] := Nat.modEq_iff_dvd.mpr hd
  rw [← Nat.div_add_mod X order, ← Nat.div_add_mod X' order, hq, h1]

/-! ## 2. Points of prime order and the scalar form of the event (B1.1a) -/

/-- On a nonzero point killed by `order`, integer multiples vanish exactly on multiples of `order`. -/
theorem zsmul_eq_zero_iff_order_dvd (B : Point) (hB : order • B = 0) (hB0 : B ≠ 0) (a : ℤ) :
    a • B = 0 ↔ (order : ℤ) ∣ a := by
  rw [← addOrderOf_eq_prime hB hB0]
  exact addOrderOf_dvd_iff_zsmul_eq_zero.symm

/-- **B1.1a.** The exceptional event in scalar form: on a point `B` of order `order`,
`a·B ∈ {0, C, −C, −2C}` for `C = c·B` iff `order ∣ a − e·c` for some `e ∈ {0, 1, −1, −2}`. -/
theorem zsmul_mem_fig14ExceptionalPoints_iff (B : Point) (hB : order • B = 0) (hB0 : B ≠ 0)
    (a c : ℤ) :
    a • B ∈ fig14ExceptionalPoints (c • B) ↔
      ∃ e ∈ ([0, 1, -1, -2] : List ℤ), (order : ℤ) ∣ a - e * c := by
  have key := zsmul_eq_zero_iff_order_dvd B hB hB0
  have h0 : a • B = 0 ↔ (order : ℤ) ∣ a - 0 * c := by
    rw [zero_mul, sub_zero, key]
  have h1 : a • B = c • B ↔ (order : ℤ) ∣ a - 1 * c := by
    rw [one_mul, ← key, sub_zsmul]
    exact sub_eq_zero.symm
  have h2 : a • B = -(c • B) ↔ (order : ℤ) ∣ a - (-1) * c := by
    rw [show a - (-1) * c = a + c by ring, ← key, add_zsmul, add_eq_zero_iff_eq_neg]
  have h3 : a • B = -(c • B + c • B) ↔ (order : ℤ) ∣ a - (-2) * c := by
    rw [show a - (-2) * c = a + (c + c) by ring, ← key, add_zsmul, add_zsmul,
      add_eq_zero_iff_eq_neg]
  have hmem : a • B ∈ fig14ExceptionalPoints (c • B) ↔
      a • B = 0 ∨ a • B = c • B ∨ a • B = -(c • B) ∨ a • B = -(c • B + c • B) := by
    unfold fig14ExceptionalPoints
    simp only [Finset.mem_insert, Finset.mem_singleton]
  rw [hmem, h0, h1, h2, h3]
  simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left]

/-- A point of order `order` stays nonzero under `65536^k`. -/
theorem pow_nsmul_ne_zero_of_order (B : Point) (hB : order • B = 0) (hB0 : B ≠ 0) (k : ℕ) :
    65536 ^ k • B ≠ 0 := by
  intro h
  have hd := addOrderOf_dvd_of_nsmul_eq_zero h
  rw [addOrderOf_eq_prime hB hB0, show (65536:ℕ) ^ k = 2 ^ (16 * k) by rw [pow_mul]; norm_num] at hd
  have h2 := (Nat.prime_dvd_prime_iff_eq order_prime Nat.prime_two).mp
    (order_prime.dvd_of_dvd_pow hd)
  rw [order] at h2
  norm_num at h2

theorem pow_nsmul_order (B : Point) (hB : order • B = 0) (k : ℕ) : order • (65536 ^ k • B) = 0 := by
  rw [smul_comm, hB, nsmul_zero]

/-- The half point `((order+1)/2) • G` of R0's signed tables. -/
abbrev b1H : Point := signedWindowHalfPoint G order

theorem b1H_order : order • b1H = 0 := by
  simp only [b1H, signedWindowHalfPoint]
  rw [smul_comm, generator_nsmul_eq_zero, nsmul_zero]

theorem b1H_ne_zero : b1H ≠ 0 := by
  have h := oddWindowPoint_ne_zero G G_ne_zero generator_nsmul_eq_zero 0 0
  simpa [oddWindowPoint] using h


/-! ## 3. The window-only walks in scalar form -/

theorem descendingLabelWeights_map (Q P : Point) :
    ∀ windows : List OddWindow, DescendingLabelWeights Q P windows →
      DescendingAxisWeights Q P (windows.map (fun w => (w, List.nil)))
  | [], _ => by simp [DescendingAxisWeights]
  | w :: windows, hw => by
      simp only [List.map_cons, DescendingAxisWeights, List.length_map]
      exact ⟨hw.1, descendingLabelWeights_map Q P windows hw.2⟩

theorem signedWindowHalfPoint_nsmul (P : Point) (k : ℕ) :
    signedWindowHalfPoint (k • P) order = k • signedWindowHalfPoint P order := by
  unfold signedWindowHalfPoint
  exact smul_comm _ _ _

/-- Dropping the last window multiplies the remaining weights' base point by `65536`. -/
theorem descendingLabelWeights_shift (Q P : Point) (w : OddWindow) :
    ∀ windows : List OddWindow, DescendingLabelWeights Q P (windows ++ [w]) →
      DescendingLabelWeights Q (65536 • P) windows
  | [], _ => by simp [DescendingLabelWeights]
  | w' :: windows, hw => by
      refine ⟨fun digit => ?_, descendingLabelWeights_shift Q P w windows hw.2⟩
      rw [hw.1 digit, signedWindowHalfPoint_nsmul]
      simp only [List.append_eq, List.length_append, List.length_singleton]
      rw [pow_succ, mul_smul]

/-- B1's first point is the top signed digit on the half point: `o(x₁₅)·65536^15·H`. -/
theorem b1FirstPoint_eq (firstIn : List Bool) :
    b1FirstPoint firstIn = signedTableOdd 32768 (boolWordToNat firstIn) • (65536 ^ 15 • b1H) := by
  have hP : order • ((2 ^ (16 * 15)) • G) = 0 := by
    rw [smul_comm, generator_nsmul_eq_zero, nsmul_zero]
  have h := signedTable16_point ((2 ^ (16 * 15)) • G) order (boolWordToNat firstIn)
    (by decide +kernel) hP
  have hh : signedWindowHalfPoint ((2 ^ (16 * 15)) • G) order = 65536 ^ 15 • b1H := by
    rw [signedWindowHalfPoint_nsmul]
    norm_num
  unfold b1FirstPoint firstWindowTable
  rw [zero_add, ← h, sub_add_cancel, hh]
  norm_num

/-- **B1.1b** (B1-design §4.1). Along a walk with descending weights `65536^k • B` (B of order
`order`), from `V • 65536^n • B` with `V` odd and `|V| < 65536^(15−n)`, no window is exceptional. -/
theorem not_walkExceptional_early (Q P : Point) (hB : order • signedWindowHalfPoint P order = 0)
    (hB0 : signedWindowHalfPoint P order ≠ 0) :
    ∀ (windows : List (OddWindow × List Bool)) (inputs : List (List Bool)) (V : ℤ),
      DescendingAxisWeights Q P windows → inputs.length = windows.length →
      (∀ x ∈ inputs, boolWordToNat x < 65536) → V % 2 = 1 →
      |V| < (65536 : ℤ) ^ (15 - windows.length) →
      ¬ walkExceptional Q windows inputs
          (V • (65536 ^ windows.length • signedWindowHalfPoint P order))
  | [], _, _, _, _, _, _, _ => by simp [walkExceptional]
  | (_, _) :: _, [], _, _, hl, _, _, _ => by simp at hl
  | (w, o) :: windows, x :: inputs, V, hw, hl, hx, hV, hVb => by
      have hxl : boolWordToNat x < 65536 := hx x List.mem_cons_self
      have hov : signedTableOdd 32768 (boolWordToNat x) = 2 * (boolWordToNat x : ℤ) - 65535 := by
        rw [signedTableOdd_value]; push_cast; ring
      set B := signedWindowHalfPoint P order with hBdef
      set n := windows.length with hn
      set o' := signedTableOdd 32768 (boolWordToNat x) with ho'
      have hBk : order • (65536 ^ n • B) = 0 := pow_nsmul_order B hB n
      have hBk0 : 65536 ^ n • B ≠ 0 := pow_nsmul_ne_zero_of_order B hB hB0 n
      have hC : windowDigitPoint Q w (boolWordToNat x) = o' • (65536 ^ n • B) := hw.1 _
      have hlen : ((w, o) :: windows).length = n + 1 := rfl
      have hPt : V • (65536 ^ (n + 1) • B) = (65536 * V) • (65536 ^ n • B) := by
        rw [pow_succ', mul_smul, mul_comm, mul_zsmul, ← natCast_zsmul]
        norm_num
      rw [hlen] at hVb ⊢
      have ho1 : o' % 2 = 1 := by rw [hov]; omega
      have hob1 : -65535 ≤ o' := by rw [hov]; omega
      have hob2 : o' ≤ 65535 := by rw [hov]; omega
      set N : ℤ := (65536 : ℤ) ^ (15 - (n + 1)) with hN
      have hN1 : 1 ≤ N := one_le_pow₀ (by norm_num)
      have hN2 : N ≤ 2 ^ 224 := by
        rw [hN, show (2:ℤ) ^ 224 = 65536 ^ 14 by norm_num]
        exact pow_le_pow_right₀ (by norm_num) (by omega)
      simp only [walkExceptional, not_or]
      constructor
      · rw [hPt, hC, zsmul_mem_fig14ExceptionalPoints_iff _ hBk hBk0]
        rintro ⟨e, he, hd⟩
        exact b1c_early_not_dvd V o' N hV ho1 hob1 hob2 hVb hN2 e he hd
      · have hsum : V • (65536 ^ (n + 1) • B) + windowDigitPoint Q w (boolWordToNat x) =
            (65536 * V + o') • (65536 ^ n • B) := by
          rw [hPt, hC, add_zsmul]
        rw [hsum]
        apply not_walkExceptional_early Q P hB hB0 windows inputs (65536 * V + o') hw.2
          (by simpa using hl) (fun y hy => hx y (List.mem_cons_of_mem _ hy)) (by omega)
        have hV' := abs_lt.mp hVb
        rw [abs_lt]
        by_cases hn15 : n ≤ 14
        · have hpow : (65536 : ℤ) ^ (15 - n) = 65536 * N := by
            have h15 : 15 - n = (15 - (n + 1)) + 1 := by omega
            rw [hN, h15, pow_succ']
          rw [hpow]
          constructor <;> omega
        · exfalso
          have h0 : 15 - (n + 1) = 0 := by omega
          rw [hN, h0, pow_zero] at hV'
          omega

/-! ## 4. Bad starting points of a walk -/

/-- The starting points from which a walk meets an exceptional point (at most four per window). -/
def walkBadList (Q : Point) : List (OddWindow × List Bool) → List (List Bool) → List Point
  | (w, _) :: windows, input :: inputs =>
      [0, windowDigitPoint Q w (boolWordToNat input), -windowDigitPoint Q w (boolWordToNat input),
        -(windowDigitPoint Q w (boolWordToNat input) + windowDigitPoint Q w (boolWordToNat input))] ++
      (walkBadList Q windows inputs).map (· - windowDigitPoint Q w (boolWordToNat input))
  | _, _ => []

theorem mem_walkBadList_of_walkExceptional (Q : Point) :
    ∀ (windows : List (OddWindow × List Bool)) (inputs : List (List Bool)) (P : Point),
      walkExceptional Q windows inputs P → P ∈ walkBadList Q windows inputs
  | [], _, _, h => by simp [walkExceptional] at h
  | (_, _) :: _, [], _, h => by simp [walkExceptional] at h
  | (w, o) :: windows, input :: inputs, P, h => by
      simp only [walkExceptional] at h
      simp only [walkBadList, List.mem_append, List.mem_cons, List.mem_map, List.not_mem_nil,
        or_false]
      rcases h with h | h
      · left
        unfold fig14ExceptionalPoints at h
        simpa only [Finset.mem_insert, Finset.mem_singleton] using h
      · right
        exact ⟨_, mem_walkBadList_of_walkExceptional Q windows inputs _ h, by abel⟩

theorem walkBadList_length_le (Q : Point) :
    ∀ (windows : List (OddWindow × List Bool)) (inputs : List (List Bool)),
      (walkBadList Q windows inputs).length ≤ 4 * windows.length
  | [], _ => by simp [walkBadList]
  | (_, _) :: _, [] => by simp [walkBadList]
  | (w, o) :: windows, input :: inputs => by
      have ih := walkBadList_length_le Q windows inputs
      simp only [walkBadList, List.length_append, List.length_cons, List.length_nil, List.length_map]
      omega

/-! ## 5. Walk algebra -/

theorem axisInputEnd_append (Q : Point) :
    ∀ (ws1 ws2 : List (OddWindow × List Bool)) (in1 in2 : List (List Bool)) (P : Point),
      in1.length = ws1.length →
      axisInputEnd Q (ws1 ++ ws2) (in1 ++ in2) P = axisInputEnd Q ws2 in2 (axisInputEnd Q ws1 in1 P)
  | [], _, [], _, _, _ => by simp [axisInputEnd]
  | [], _, _ :: _, _, _, h => by simp at h
  | _ :: _, _, [], _, _, h => by simp at h
  | (w, o) :: ws1, ws2, x :: in1, in2, P, h => by
      simp only [List.cons_append, axisInputEnd]
      exact axisInputEnd_append Q ws1 ws2 in1 in2 _ (by simpa using h)

theorem walkExceptional_append (Q : Point) :
    ∀ (ws1 ws2 : List (OddWindow × List Bool)) (in1 in2 : List (List Bool)) (P : Point),
      in1.length = ws1.length →
      (walkExceptional Q (ws1 ++ ws2) (in1 ++ in2) P ↔
        walkExceptional Q ws1 in1 P ∨ walkExceptional Q ws2 in2 (axisInputEnd Q ws1 in1 P))
  | [], _, [], _, _, _ => by simp [walkExceptional, axisInputEnd]
  | [], _, _ :: _, _, _, h => by simp at h
  | _ :: _, _, [], _, _, h => by simp at h
  | (w, o) :: ws1, ws2, x :: in1, in2, P, h => by
      simp only [List.cons_append, walkExceptional, axisInputEnd]
      rw [walkExceptional_append Q ws1 ws2 in1 in2 _ (by simpa using h), or_assoc]

private theorem b1c_windowValue_append (base : ℕ) (xs ys : List ℕ) :
    windowValue base (xs ++ ys) = windowValue base xs + base ^ xs.length * windowValue base ys := by
  induction xs with
  | nil => simp [windowValue]
  | cons x xs ih =>
    simp only [List.cons_append, windowValue, ih, List.length_cons, pow_succ]
    ring

/-- `descendingOddValue` in closed form: `2·W + 1 − 65536^n` for the big-endian value `W`. -/
theorem descendingOddValue_eq (ds : List ℕ) :
    descendingOddValue ds = 2 * (windowValue 65536 ds.reverse : ℤ) + 1 - 65536 ^ ds.length := by
  induction ds with
  | nil => simp [descendingOddValue, windowValue]
  | cons d ds ih =>
    rw [descendingOddValue, ih, signedTableOdd_value, List.reverse_cons, b1c_windowValue_append]
    simp only [List.length_reverse, windowValue, List.length_cons]
    push_cast
    ring


/-! ## 6. The left axis: its end point and its only exceptional window (B1.1b) -/

/-- The fourteen left windows before left 0. -/
def b1LeftHigh : List OddWindow := List.ofFn (fun k : Fin 14 => OddWindow.left ⟨14 - k.val, by omega⟩)

theorem b1LeftHigh_length : b1LeftHigh.length = 14 := List.length_ofFn

theorem leftOddIndices_split : leftOddIndices = b1LeftHigh ++ [OddWindow.left ⟨0, by omega⟩] := by
  simp [leftOddIndices, b1LeftHigh, List.ofFn_succ]

/-- The value of the 256-bit left word: the first digit is the most significant. -/
abbrev b1LeftValue (firstIn : List Bool) (inputsL : List (List Bool)) : ℕ :=
  boolWordToNat (inputScalarWord (firstIn :: inputsL))

theorem b1LeftValue_eq (firstIn : List Bool) (inputsL : List (List Bool))
    (hf : firstIn ∈ fourierOutcomes 16) (hl : inputsL ∈ axisInputWords 15) :
    b1LeftValue firstIn inputsL = windowValue 65536 ((firstIn :: inputsL).map boolWordToNat).reverse := by
  have hf' := (fourierOutcomes_mem 16 firstIn).mp hf
  obtain ⟨_, hbits⟩ := (axisInputWords_mem 15 inputsL).mp hl
  apply inputScalarWord_value
  intro bits hb
  rcases List.mem_cons.mp hb with rfl | hb
  · exact hf'
  · exact hbits bits hb

theorem b1_word_lt (bits : List Bool) (h : bits.length = 16) : boolWordToNat bits < 65536 := by
  have := boolWordToNat_lt_pow_two bits
  rw [h] at this
  simpa using this

/-- **The left end point** of B1's exact walk is `(2X + 1 − 2^256)·H`, with `X` the left word value. -/
theorem b1_left_end_eq (Q : Point) (firstIn : List Bool) (inputsL : List (List Bool))
    (hf : firstIn ∈ fourierOutcomes 16) (hl : inputsL ∈ axisInputWords 15) :
    axisInputEnd Q (leftOddIndices.map (fun w => (w, List.nil))) inputsL (b1FirstPoint firstIn) =
      (2 * (b1LeftValue firstIn inputsL : ℤ) + 1 - 2 ^ 256) • b1H := by
  obtain ⟨hlen, _⟩ := (axisInputWords_mem 15 inputsL).mp hl
  have hw := descendingLabelWeights_map Q G leftOddIndices (left_labels_weights Q)
  rw [axisInputEnd_weighted Q G _ hw inputsL (by simp [hlen, leftOddIndices_length]),
    b1FirstPoint_eq, b1LeftValue_eq firstIn inputsL hf hl]
  have hd := descendingOddValue_eq (boolWordToNat firstIn :: inputsL.map boolWordToNat)
  simp only [descendingOddValue, List.length_map, hlen, List.length_cons] at hd
  rw [show (65536 ^ 15 • b1H) = ((65536 ^ 15 : ℕ) : ℤ) • b1H from (natCast_zsmul _ _).symm,
    ← mul_zsmul, ← add_zsmul]
  congr 1

/-- The left-0 condition on the left word value `X` (B1-design §4.2): the point before left 0,
`(2X + 1 − 2^256 − c)·H` with `c = 2(X mod 65536) − 65535`, is exceptional for the addend `c·H`. -/
def b1LeftZeroResidue (X : ℕ) : ℤ := 2 * ((X % 65536 : ℕ) : ℤ) - 65535

def b1LeftZeroBad (X : ℕ) : Prop :=
  ∃ e ∈ ([0, 1, -1, -2] : List ℤ), (order : ℤ) ∣
    (2 * (X : ℤ) + 1 - 2 ^ 256 - b1LeftZeroResidue X) - e * b1LeftZeroResidue X

/-- **B1.1b, assembled.** On a well-formed left word, the left walk can be exceptional only at
left 0, and then the left word value satisfies `b1LeftZeroBad`. -/
theorem b1LeftZeroBad_of_walkExceptional (Q : Point) (firstIn : List Bool) (inputsL : List (List Bool))
    (hf : firstIn ∈ fourierOutcomes 16) (hl : inputsL ∈ axisInputWords 15)
    (h : walkExceptional Q (leftOddIndices.map (fun w => (w, List.nil))) inputsL
      (b1FirstPoint firstIn)) :
    b1LeftZeroBad (b1LeftValue firstIn inputsL) := by
  have hf' := (fourierOutcomes_mem 16 firstIn).mp hf
  have hend := b1_left_end_eq Q firstIn inputsL hf hl
  have hXv := b1LeftValue_eq firstIn inputsL hf hl
  obtain ⟨hlen, hbits⟩ := (axisInputWords_mem 15 inputsL).mp hl
  rcases List.eq_nil_or_concat inputsL with h0 | ⟨i14, x0, rfl⟩
  · rw [h0] at hlen
    simp at hlen
  simp only [List.concat_eq_append] at hl h hend hXv hlen hbits ⊢
  have hi14 : i14.length = 14 := by simpa using hlen
  have hx0 : x0.length = 16 := hbits x0 (by simp)
  have hws : leftOddIndices.map (fun w => (w, (List.nil : List Bool))) =
      b1LeftHigh.map (fun w => (w, (List.nil : List Bool))) ++
        [(OddWindow.left ⟨0, by omega⟩, (List.nil : List Bool))] := by
    rw [leftOddIndices_split, List.map_append]
    rfl
  have hlenH : i14.length = (b1LeftHigh.map (fun w => (w, (List.nil : List Bool)))).length := by
    simp [hi14, b1LeftHigh_length]
  -- the end point and the walk split at left 0
  rw [hws, axisInputEnd_append Q _ _ _ _ _ hlenH] at hend
  simp only [axisInputEnd] at hend
  rw [hws, walkExceptional_append Q _ _ _ _ _ hlenH] at h
  set P14 := axisInputEnd Q (b1LeftHigh.map (fun w => (w, (List.nil : List Bool)))) i14
    (b1FirstPoint firstIn) with hP14
  have hC0 : windowDigitPoint Q (OddWindow.left ⟨0, by omega⟩) (boolWordToNat x0) =
      signedTableOdd 32768 (boolWordToNat x0) • b1H := by
    simp [windowDigitPoint]
  rcases h with h | h
  · -- left windows 14..1: never exceptional
    exfalso
    have hB : signedWindowHalfPoint (65536 • G) order = 65536 ^ 1 • b1H := by
      rw [signedWindowHalfPoint_nsmul, pow_one]
    have hwH : DescendingAxisWeights Q (65536 • G)
        (b1LeftHigh.map (fun w => (w, (List.nil : List Bool)))) :=
      descendingLabelWeights_map Q (65536 • G) b1LeftHigh
        (descendingLabelWeights_shift Q G _ b1LeftHigh
          (by rw [← leftOddIndices_split]; exact left_labels_weights Q))
    have hstart : b1FirstPoint firstIn = signedTableOdd 32768 (boolWordToNat firstIn) •
        (65536 ^ (b1LeftHigh.map (fun w => (w, (List.nil : List Bool)))).length •
          signedWindowHalfPoint (65536 • G) order) := by
      rw [b1FirstPoint_eq, hB, List.length_map, b1LeftHigh_length, ← mul_smul, ← pow_add]
    have hov : signedTableOdd 32768 (boolWordToNat firstIn) =
        2 * (boolWordToNat firstIn : ℤ) - 65535 := by
      rw [signedTableOdd_value]; push_cast; ring
    have hfl := b1_word_lt firstIn hf'
    rw [hstart] at h
    refine not_walkExceptional_early Q (65536 • G) (by rw [hB]; exact pow_nsmul_order _ b1H_order 1)
      (by rw [hB]; exact pow_nsmul_ne_zero_of_order _ b1H_order b1H_ne_zero 1) _ i14 _ hwH hlenH
      (fun y hy => b1_word_lt y (hbits y (List.mem_append_left _ hy))) (by rw [hov]; omega) ?_ h
    rw [List.length_map, b1LeftHigh_length, hov, abs_lt]
    constructor <;> omega
  · -- left 0
    simp only [walkExceptional, or_false] at h
    rw [hC0] at h hend
    have hX : b1LeftValue firstIn (i14 ++ [x0]) % 65536 = boolWordToNat x0 := by
      rw [hXv]
      simp only [List.map_cons, List.map_append, List.map_nil, List.reverse_cons, List.reverse_append,
        List.reverse_nil, List.nil_append, List.cons_append, windowValue]
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (b1_word_lt x0 hx0)]
    have hP : P14 = (2 * (b1LeftValue firstIn (i14 ++ [x0]) : ℤ) + 1 - 2 ^ 256 -
        signedTableOdd 32768 (boolWordToNat x0)) • b1H := by
      rw [sub_zsmul, ← hend]
      exact (add_neg_cancel_right _ _).symm
    rw [hP, zsmul_mem_fig14ExceptionalPoints_iff b1H b1H_order b1H_ne_zero] at h
    have hov : signedTableOdd 32768 (boolWordToNat x0) =
        b1LeftZeroResidue (b1LeftValue firstIn (i14 ++ [x0])) := by
      rw [signedTableOdd_value, b1LeftZeroResidue, hX]; push_cast; ring
    rw [hov] at h
    exact h

/-! ## 7. Counting (B1.1c–d) -/

private theorem b1c_sum_const {α : Type} (xs : List α) (c : ℕ) :
    (xs.map (fun _ => c)).sum = xs.length * c := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, ih, List.length_cons]
    ring

private theorem b1c_sum_comm {α β : Type} (xs : List α) (ys : List β) (f : α → β → ℕ) :
    (xs.map (fun x => (ys.map (fun y => f x y)).sum)).sum =
      (ys.map (fun y => (xs.map (fun x => f x y)).sum)).sum := by
  induction xs with
  | nil =>
    simp only [List.map_nil, List.sum_nil]
    rw [b1c_sum_const]
    simp
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih, ← List.sum_map_add]

theorem b1c_list_range_count (N : ℕ) (p : ℕ → Prop) [DecidablePred p] :
    ((List.range N).map (fun X => if p X then 1 else 0)).sum = ((Finset.range N).filter p).card := by
  rw [Finset.card_filter, ← List.toFinset_range, List.sum_toFinset _ List.nodup_range]

/-- The values `X < 2^256` with residue `x` mod `65536` that meet the left-0 condition for `e`. -/
def b1LeftZeroFiber (p : ℕ × ℤ) : Finset ℕ := (Finset.range (2 ^ 256)).filter
  (fun X => X % 65536 = p.1 ∧
    (order : ℤ) ∣ (2 * (X : ℤ) + 1 - 2 ^ 256 - b1LeftZeroResidue X) - p.2 * b1LeftZeroResidue X)

theorem b1LeftZeroFiber_card (p : ℕ × ℤ) : (b1LeftZeroFiber p).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro X hX X' hX'
  simp only [b1LeftZeroFiber, Finset.mem_filter, Finset.mem_range] at hX hX'
  have hm : X % 65536 = X' % 65536 := hX.2.1.trans hX'.2.1.symm
  have hcc : b1LeftZeroResidue X = b1LeftZeroResidue X' := by simp only [b1LeftZeroResidue, hm]
  have hd := dvd_sub hX'.2.2 hX.2.2
  rw [show (2 * (X' : ℤ) + 1 - 2 ^ 256 - b1LeftZeroResidue X' - p.2 * b1LeftZeroResidue X') -
      (2 * (X : ℤ) + 1 - 2 ^ 256 - b1LeftZeroResidue X - p.2 * b1LeftZeroResidue X) =
        2 * ((X' : ℤ) - X) by rw [hcc]; ring] at hd
  exact b1c_eq_of_dvd_of_mod X X' hX.1 hX'.1 (b1c_dvd_of_dvd_two_mul _ hd) hm

theorem b1LeftZeroBad_mem_fiber (X : ℕ) (hX : X < 2 ^ 256) (e : ℤ)
    (hd : (order : ℤ) ∣ (2 * (X : ℤ) + 1 - 2 ^ 256 - b1LeftZeroResidue X) - e * b1LeftZeroResidue X) :
    X ∈ b1LeftZeroFiber (X % 65536, e) := by
  rw [b1LeftZeroFiber, Finset.mem_filter, Finset.mem_range]
  exact ⟨hX, rfl, hd⟩

theorem b1LeftZeroBad_subset :
    (Finset.range (2 ^ 256)).filter b1LeftZeroBad ⊆
      (Finset.range 65536 ×ˢ ({0, 1, -1, -2} : Finset ℤ)).biUnion b1LeftZeroFiber := by
  intro X hX
  rw [Finset.mem_filter, Finset.mem_range] at hX
  rw [Finset.mem_biUnion]
  have hb := hX.2
  unfold b1LeftZeroBad at hb
  obtain ⟨e, he, hd⟩ := hb
  refine ⟨(X % 65536, e), ?_, b1LeftZeroBad_mem_fiber X hX.1 e hd⟩
  rw [Finset.mem_product, Finset.mem_range]
  refine ⟨Nat.mod_lt _ (by norm_num), ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  simp only [Finset.mem_insert, Finset.mem_singleton]
  exact he

theorem b1c_card_E : ({0, 1, -1, -2} : Finset ℤ).card = 4 := by decide

/-- **B1.1c, left 0** (B1-design §4.2): at most `4·2^16` left word values satisfy `b1LeftZeroBad`. -/
theorem b1LeftZeroBad_card : ((Finset.range (2 ^ 256)).filter b1LeftZeroBad).card ≤ 4 * 65536 := by
  calc ((Finset.range (2 ^ 256)).filter b1LeftZeroBad).card
      ≤ ((Finset.range 65536 ×ˢ ({0, 1, -1, -2} : Finset ℤ)).biUnion b1LeftZeroFiber).card :=
        Finset.card_le_card b1LeftZeroBad_subset
    _ ≤ ∑ p ∈ Finset.range 65536 ×ˢ ({0, 1, -1, -2} : Finset ℤ), (b1LeftZeroFiber p).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ p ∈ Finset.range 65536 ×ˢ ({0, 1, -1, -2} : Finset ℤ), 1 :=
        Finset.sum_le_sum (fun p _ => b1LeftZeroFiber_card p)
    _ = 4 * 65536 := by
        rw [← Finset.card_eq_sum_ones, Finset.card_product, Finset.card_range, b1c_card_E]

/-- Each point has at most two preimages `X < 2^256` under `X ↦ (2X + 1 − 2^256)·H`. -/
theorem b1_endPoint_fiber_card (T : Point) :
    ((Finset.range (2 ^ 256)).filter
      (fun X : ℕ => (2 * (X : ℤ) + 1 - 2 ^ 256) • b1H = T)).card ≤ 2 := by
  calc _ ≤ (Finset.range 2).card := by
        apply Finset.card_le_card_of_injOn (fun X => X / order)
        · intro X hX
          simp only [Finset.coe_filter, Finset.mem_range, Set.mem_setOf_eq] at hX
          simp only [Finset.coe_range, Set.mem_Iio]
          rw [Nat.div_lt_iff_lt_mul (by norm_num [order])]
          calc X < 2 ^ 256 := hX.1
            _ ≤ 2 * order := by norm_num [order]
        · intro X hX X' hX' hq
          simp only [Finset.coe_filter, Finset.mem_range, Set.mem_setOf_eq] at hX hX'
          have h0 : ((2 * (X' : ℤ) + 1 - 2 ^ 256) - (2 * (X : ℤ) + 1 - 2 ^ 256)) • b1H = 0 := by
            rw [sub_zsmul, hX.2, hX'.2]
            exact add_neg_cancel T
          rw [zsmul_eq_zero_iff_order_dvd b1H b1H_order b1H_ne_zero,
            show (2 * (X' : ℤ) + 1 - 2 ^ 256) - (2 * (X : ℤ) + 1 - 2 ^ 256) = 2 * ((X' : ℤ) - X) by
              ring] at h0
          exact b1c_eq_of_dvd_of_div X X' (b1c_dvd_of_dvd_two_mul _ h0) hq
    _ = 2 := Finset.card_range 2

/-- **B1.1c, the right axis** (B1-design §4.3): at most `2k` left word values end on one of `k`
given points. -/
theorem b1_endPoint_count_le (S : List Point) :
    ((List.range (2 ^ 256)).map (fun X : ℕ =>
      if (2 * (X : ℤ) + 1 - 2 ^ 256) • b1H ∈ S then 1 else 0)).sum ≤ 2 * S.length := by
  induction S with
  | nil =>
    simp only [List.not_mem_nil, if_false, b1c_sum_const]
    simp
  | cons T S ih =>
    have hle : ∀ X ∈ List.range (2 ^ 256),
        (if (2 * (X : ℤ) + 1 - 2 ^ 256) • b1H ∈ T :: S then 1 else 0) ≤
          (if (2 * (X : ℤ) + 1 - 2 ^ 256) • b1H = T then 1 else 0) +
          (if (2 * (X : ℤ) + 1 - 2 ^ 256) • b1H ∈ S then 1 else 0) := by
      intro X _
      by_cases h1 : (2 * (X : ℤ) + 1 - 2 ^ 256) • b1H = T
      · rw [if_pos (List.mem_cons.mpr (Or.inl h1)), if_pos h1]
        omega
      · by_cases h2 : (2 * (X : ℤ) + 1 - 2 ^ 256) • b1H ∈ S
        · rw [if_pos (List.mem_cons_of_mem _ h2), if_neg h1, if_pos h2]
        · rw [if_neg (fun h => (List.mem_cons.mp h).elim h1 h2), if_neg h1, if_neg h2]
    calc _ ≤ _ := List.sum_le_sum hle
      _ = _ := List.sum_map_add
      _ ≤ 2 + 2 * S.length := by
          apply add_le_add _ ih
          rw [b1c_list_range_count]
          exact b1_endPoint_fiber_card T
      _ = 2 * (T :: S).length := by
          simp only [List.length_cons]
          ring

theorem fourierOutcomes_map_boolWordToNat_perm (n : ℕ) :
    ((fourierOutcomes n).map boolWordToNat).Perm (List.range (2 ^ n)) := by
  refine (List.perm_ext_iff_of_nodup ?_ List.nodup_range).mpr ?_
  · refine List.Nodup.map_on ?_ (fourierOutcomes_nodup n)
    intro a ha b hb hab
    exact boolWordToNat_injective_of_length
      (by rw [(fourierOutcomes_mem n a).mp ha, (fourierOutcomes_mem n b).mp hb]) hab
  · intro X
    simp only [List.mem_map, List.mem_range, fourierOutcomes_mem]
    constructor
    · rintro ⟨bits, hb, rfl⟩
      have := boolWordToNat_lt_pow_two bits
      rwa [hb] at this
    · intro hX
      exact ⟨constantBits n X, constantBits_length n X, by
        rw [boolWordToNat_constantBits, Nat.mod_eq_of_lt hX]⟩

/-- Sums over the well-formed left words of a function of their value are sums over `X < 2^256`. -/
theorem b1_leftWords_sum (g : ℕ → ℕ) :
    ((fourierOutcomes 16).map (fun firstIn => ((axisInputWords 15).map (fun inputsL =>
        g (b1LeftValue firstIn inputsL))).sum)).sum = ((List.range (2 ^ 256)).map g).sum := by
  have h1 := axisInputWords_sum_succ 15 (fun ws => g (boolWordToNat (inputScalarWord ws)))
  have h2 := inputScalarWord_sum 16 (fun bits => g (boolWordToNat bits))
  have h3 := ((fourierOutcomes_map_boolWordToNat_perm (16 * 16)).map g).sum_eq
  rw [show (15 + 1 : ℕ) = 16 from rfl] at h1
  rw [show (16 * 16 : ℕ) = 256 from rfl] at h2 h3
  simp only [List.map_map, Function.comp_def] at h3
  simp only [b1LeftValue]
  rw [← h1, h2, h3]

/-- One bad word costs at most one left-0 hit or one right-axis hit (B1-design §4.4). -/
theorem b1Bad_le_split (Q : Point) (firstIn : List Bool) (inputsL inputsR : List (List Bool))
    (hf : firstIn ∈ fourierOutcomes 16) (hl : inputsL ∈ axisInputWords 15)
    (hr : inputsR ∈ axisInputWords 13) :
    (if b1Bad Q leftOddIndices rightOddIndices firstIn inputsL inputsR then 1 else 0) ≤
      (if b1LeftZeroBad (b1LeftValue firstIn inputsL) then 1 else 0) +
      (if (2 * (b1LeftValue firstIn inputsL : ℤ) + 1 - 2 ^ 256) • b1H ∈
          walkBadList Q (rightOddIndices.map (fun w => (w, List.nil))) inputsR then 1 else 0) := by
  by_cases hb : b1Bad Q leftOddIndices rightOddIndices firstIn inputsL inputsR = true
  · have hw : B1BadWord Q leftOddIndices rightOddIndices firstIn inputsL inputsR := by
      by_contra hn
      rw [← b1Bad_eq_false_iff] at hn
      rw [hn] at hb
      exact Bool.false_ne_true hb
    rw [if_pos hb]
    rcases hw with hw | hw | hw
    · exfalso
      apply hw
      refine ⟨hf, ?_, ?_⟩
      · rwa [leftOddIndices_length]
      · rwa [rightOddIndices_length]
    · rw [if_pos (b1LeftZeroBad_of_walkExceptional Q firstIn inputsL hf hl hw)]
      omega
    · rw [b1_left_end_eq Q firstIn inputsL hf hl] at hw
      rw [if_pos (mem_walkBadList_of_walkExceptional Q _ _ _ hw)]
      omega
  · rw [if_neg hb]
    omega

/-- **B1.1d.** For every `Q`, at most `2^226 + 104·2^208` well-formed input words are bad. -/
theorem b1BadCount_le (Q : Point) :
    b1BadCount Q leftOddIndices rightOddIndices ≤ 2 ^ 226 + 104 * 2 ^ 208 := by
  set R := rightOddIndices.map (fun w => (w, (List.nil : List Bool))) with hR
  set LZ : ℕ → ℕ := fun X => if b1LeftZeroBad X then 1 else 0 with hLZ
  set M : ℕ → List (List Bool) → ℕ := fun X inputsR =>
    if (2 * (X : ℤ) + 1 - 2 ^ 256) • b1H ∈ walkBadList Q R inputsR then 1 else 0 with hM
  have hstep1 : b1BadCount Q leftOddIndices rightOddIndices ≤
      ((fourierOutcomes 16).map (fun firstIn => ((axisInputWords 15).map (fun inputsL =>
        ((axisInputWords 13).map (fun inputsR =>
          LZ (b1LeftValue firstIn inputsL) + M (b1LeftValue firstIn inputsL) inputsR)).sum)).sum)).sum := by
    unfold b1BadCount
    rw [leftOddIndices_length, rightOddIndices_length]
    apply List.sum_le_sum
    intro firstIn hf
    apply List.sum_le_sum
    intro inputsL hl
    apply List.sum_le_sum
    intro inputsR hr
    exact b1Bad_le_split Q firstIn inputsL inputsR hf hl hr
  have hswap : ((fourierOutcomes 16).map (fun firstIn => ((axisInputWords 15).map (fun inputsL =>
        ((axisInputWords 13).map (fun inputsR => M (b1LeftValue firstIn inputsL) inputsR)).sum)).sum)).sum =
      ((axisInputWords 13).map (fun inputsR => ((List.range (2 ^ 256)).map
        (fun X => M X inputsR)).sum)).sum := by
    rw [← List.map_congr_left (fun inputsR _ => b1_leftWords_sum (fun X => M X inputsR))]
    rw [← b1c_sum_comm (fourierOutcomes 16) (axisInputWords 13)
      (fun firstIn inputsR => ((axisInputWords 15).map
        (fun inputsL => M (b1LeftValue firstIn inputsL) inputsR)).sum)]
    congr 1
    apply List.map_congr_left
    intro firstIn _
    exact b1c_sum_comm (axisInputWords 15) (axisInputWords 13)
      (fun inputsL inputsR => M (b1LeftValue firstIn inputsL) inputsR)
  have hstep2 : ((fourierOutcomes 16).map (fun firstIn => ((axisInputWords 15).map (fun inputsL =>
        ((axisInputWords 13).map (fun inputsR =>
          LZ (b1LeftValue firstIn inputsL) + M (b1LeftValue firstIn inputsL) inputsR)).sum)).sum)).sum =
      2 ^ 208 * ((List.range (2 ^ 256)).map LZ).sum +
        ((axisInputWords 13).map (fun inputsR => ((List.range (2 ^ 256)).map
          (fun X => M X inputsR)).sum)).sum := by
    rw [← hswap, ← b1_leftWords_sum LZ]
    simp only [List.sum_map_add, b1c_sum_const, axisInputWords_length, List.sum_map_mul_left]
  have hstep3 : ((axisInputWords 13).map (fun inputsR => ((List.range (2 ^ 256)).map
      (fun X => M X inputsR)).sum)).sum ≤ 104 * 2 ^ 208 := by
    calc _ ≤ ((axisInputWords 13).map (fun _ => 104)).sum := by
          apply List.sum_le_sum
          intro inputsR _
          calc _ ≤ 2 * (walkBadList Q R inputsR).length := b1_endPoint_count_le _
            _ ≤ 2 * (4 * R.length) := Nat.mul_le_mul_left _ (walkBadList_length_le Q R inputsR)
            _ = 104 := by simp [hR, rightOddIndices_length]
      _ = 104 * 2 ^ 208 := by rw [b1c_sum_const, axisInputWords_length]; ring
  have hLZ' : ((List.range (2 ^ 256)).map LZ).sum ≤ 4 * 65536 := by
    rw [hLZ, b1c_list_range_count]
    exact b1LeftZeroBad_card
  calc b1BadCount Q leftOddIndices rightOddIndices ≤ _ := hstep1
    _ = _ := hstep2
    _ ≤ 2 ^ 208 * (4 * 65536) + 104 * 2 ^ 208 := add_le_add (Nat.mul_le_mul_left _ hLZ') hstep3
    _ = 2 ^ 226 + 104 * 2 ^ 208 := by norm_num

/-- **B1.1: B1.5's count hypothesis holds for every `Q`** (B1-design §4.4, in Lean). -/
theorem b1BadCountBound_holds (Q : Point) : B1BadCountBound Q := by
  unfold B1BadCountBound
  calc _ ≤ 2 ^ 226 + 104 * 2 ^ 208 := b1BadCount_le Q
    _ ≤ 2 ^ 227 := by norm_num

/-! ## 8. Consequences for B1.5 -/

/-- **B1.5's loss, unconditional**: `Σ_o normSq (B_o − E_o) ≤ 2^-236` on R0's layout, for every
`Q ≠ 0` with `order • Q = 0` (R20's `b1Round_delta_le_of_count` with B1.1's count). -/
theorem b1Round_delta_le_unconditional (Q : Point) (hQ : order • Q = 0) (hn : Q ≠ 0) :
    ((fourierOutcomes 16).map (fun firstOut =>
      ((windowOutputPaths leftOddIndices).map (fun lp =>
        ((windowOutputPaths rightOddIndices).map (fun rp =>
          normSq (twoAxesBasisState b1FirstWindowState (b1WindowState Q) firstOut lp rp
              (zeroBasisState[836 ↦ true]) -
            twoAxesBasisState b1FirstWindowState (actualBatchedWindowState Q) firstOut lp rp
              (zeroBasisState[836 ↦ true])))).sum)).sum)).sum ≤ ((1:ℝ)/2) ^ 236 :=
  b1Round_delta_le_of_count Q hQ hn (b1BadCountBound_holds Q)

/-- **B1.5, unconditional summary** (R20's `b1Round_deferred` with B1.1's count). -/
theorem b1Round_deferred_unconditional (Q : Point) (hQ : order • Q = 0) (hn : Q ≠ 0)
    (accept : Nat → Nat → Bool) :
    Instrument.bornMass ((b1RoundSource Q).run.filter
      (fun b => b1RoundFixedAccept accept b.history)) (ket zeroBasisState) =
      ((fourierOutcomes 16).map (fun firstOut =>
        ((windowOutputPaths leftOddIndices).map (fun lp =>
          ((windowOutputPaths rightOddIndices).map (fun rp =>
            if accept (fourierWordLSB ((lp.map Prod.snd).flatten.reverse ++ firstOut.reverse).reverse)
                (fourierWordLSB ((rp.map Prod.snd).flatten.reverse).reverse) then
              normSq (twoAxesBasisState b1FirstWindowState (b1WindowState Q) firstOut lp rp
                (zeroBasisState[836 ↦ true]))
            else 0)).sum)).sum)).sum ∧
    ((fourierOutcomes 16).map (fun firstOut =>
      ((windowOutputPaths leftOddIndices).map (fun lp =>
        ((windowOutputPaths rightOddIndices).map (fun rp =>
          normSq (twoAxesBasisState b1FirstWindowState (b1WindowState Q) firstOut lp rp
              (zeroBasisState[836 ↦ true]) -
            twoAxesBasisState b1FirstWindowState (actualBatchedWindowState Q) firstOut lp rp
              (zeroBasisState[836 ↦ true])))).sum)).sum)).sum ≤ ((1:ℝ)/2) ^ 236 :=
  b1Round_deferred Q hQ hn (b1BadCountBound_holds Q) accept

/-- Non-vacuity of B1.5's good-word hypothesis (`b1_good_endState`'s `hb`, R20 §4): for every `Q`,
some well-formed word is good, since at most `2^227` of the `2^464` words are bad. -/
theorem b1_exists_good_word (Q : Point) :
    ∃ firstIn ∈ fourierOutcomes 16, ∃ inputsL ∈ axisInputWords 15, ∃ inputsR ∈ axisInputWords 13,
      b1Bad Q leftOddIndices rightOddIndices firstIn inputsL inputsR = false := by
  by_contra hall
  push_neg at hall
  have hsum : b1BadCount Q leftOddIndices rightOddIndices =
      ((fourierOutcomes 16).map (fun _ => ((axisInputWords 15).map (fun _ =>
        ((axisInputWords 13).map (fun _ => 1)).sum)).sum)).sum := by
    unfold b1BadCount
    rw [leftOddIndices_length, rightOddIndices_length]
    congr 1
    apply List.map_congr_left
    intro firstIn hf
    congr 1
    apply List.map_congr_left
    intro inputsL hl
    congr 1
    apply List.map_congr_left
    intro inputsR hr
    rw [if_pos (Bool.not_eq_false _ ▸ hall firstIn hf inputsL hl inputsR hr)]
  have hcount := b1BadCountBound_holds Q
  unfold B1BadCountBound at hcount
  rw [hsum] at hcount
  simp only [b1c_sum_const, fourierOutcomes_length, axisInputWords_length] at hcount
  norm_num at hcount

end
end ShorECDLP.Paper2607_13816.ChallengeMigration
